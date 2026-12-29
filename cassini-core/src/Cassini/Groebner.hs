-- | Gröbner bases by Buchberger's algorithm, and reduction modulo a list of
-- polynomials (DESIGN.md §6.1).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- ch. 10 (Algorithm 10.1, full reduction with the first available reducer;
-- Algorithm 10.3, the reduced basis; Algorithm 10.4, Buchberger's algorithm
-- and the normal selection strategy);
-- @references/papers/textbooks/cohen2003_*.pdf@ ch. 8 (Figure 8.1, reduction
-- with its quotients; Figure 8.2, the pairs taken first in, first out;
-- simplification with side relations, §8.3);
-- @references/papers/textbooks/giovini1991_*.pdf@ §2 (the sugar strategy)
-- and its appendix (the pairs' sugar, and the "fussy" form of criterion B);
-- @references/papers/textbooks/gebauer_moller1988_*.pdf@ §3.4 (the criteria
-- M, F and B on pairs); and
-- @references/papers/textbooks/becker_weispfenning1993_*.pdf@ §5.5 (Table
-- 5.7, the subalgorithm UPDATE, which applies them as an element joins).
--
-- The sugar strategy is the default because the normal strategy is not fit
-- for lex: on katsura-4 it passed 266 basis elements and two minutes, where
-- the sugar strategy finishes in 0.12 s (§8.5).
--
-- Every function takes the variable order as a 'Vars', which lex and
-- degree orders depend on: its inputs are aligned to it once, at entry,
-- followed by every other variable that occurs, in order of first
-- occurrence (§5.2). From there the work is positional on
-- "Cassini.Poly.Multi.Internal"'s terms.
--
-- Exponents are 'Word's with no check of their own, and reduction raises
-- them: @x^(2^63) y@ modulo @y - x^(2^63)@ is @x^(2^64)@. So the core stops
-- where a monomial's total degree could pass @maxBound :: Word@, which
-- bounds its every exponent and keeps the degree orders' sums exact. For
-- input whose exponents are not known to be small, use
-- 'groebnerBasisChecked' and 'divideChecked', which then give 'Nothing'.
--
-- A basis is returned reduced and monic, ascending by leading monomial, so
-- that an ideal has one basis for one order (Geddes, Theorem 10.8). The
-- ideal of no polynomial, or of zeros only, has the empty basis; an
-- inconsistent one, @{1}@ (Cohen, Theorem 8.53).
module Cassini.Groebner
  ( Selection (..),
    groebnerBasis,
    groebnerBasisBy,
    groebnerBasisChecked,
    groebnerBasisWithin,
    reduce,
    divide,
    divideChecked,
    sPolynomial,
    isGroebnerBasis,
  )
where

import Cassini.Poly.Multi (Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Multi.Internal (Monomial (..), MonomialOrder (..), Terms, addTerms, divMonomial, scaleTerms, shiftTerms)
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Field qualified as F
import Data.IntMap.Strict qualified as IntMap
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Traversable (mapAccumM)
import Data.Vector.Unboxed qualified as U

-- $setup
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> import Cassini.Poly.Multi (GRevLex, Lex)
-- >>> import Data.Semiring qualified as S
-- >>> let x = Multi.variable 'x' :: Multi Char Lex Q
-- >>> let y = Multi.variable 'y' :: Multi Char Lex Q
-- >>> let c = Multi.constant :: Q -> Multi Char Lex Q
-- >>> let xy = Multi.vars "xy"

-- | Which S-pair Buchberger's algorithm reduces next.
data Selection
  = -- | The pair with the least LCM of leading monomials, the oldest first
    -- among equals: Buchberger's normal strategy, Geddes (10.17).
    Normal
  | -- | The pair of least sugar, then by the normal strategy: the sugar
    -- strategy, which follows the normal strategy in a degree order and
    -- keeps lex from taking pairs of high degree early. An input's sugar is
    -- its total degree, and a pair's is the greater of its sides', each
    -- raised by the degree of the monomial it is multiplied by. A
    -- remainder keeps its pair's sugar, where Giovini et al. §2 would raise
    -- it at a reduction step that passes it; that changed no time measured
    -- (DESIGN.md §6.1).
    Sugar
  | -- | The oldest pair: Cohen's Figure 8.2.
    Oldest
  deriving stock (Eq, Show, Enum, Bounded)

-- | The reduced Gröbner basis of the ideal the polynomials generate, by the
-- sugar strategy.
--
-- Cohen's Example 8.32, @<x y − 1, x² + y² − 4>@ in lex order with
-- @x > y@:
--
-- >>> map Multi.toTerms (groebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4])
-- [[([],1 % 1),([('y',2)],(-4) % 1),([('y',4)],1 % 1)],[([('y',1)],(-4) % 1),([('y',3)],1 % 1),([('x',1)],1 % 1)]]
groebnerBasis :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> [Multi v ord a] -> [Multi v ord a]
groebnerBasis = groebnerBasisBy Sugar

-- | 'groebnerBasis' by the given selection strategy. The basis does not
-- depend on it, only the work done. Where a degree could pass a 'Word' the
-- inputs are returned as they are ('groebnerBasisChecked').
groebnerBasisBy :: (Field a, Eq a, MonomialOrder ord, Ord v) => Selection -> Vars v -> [Multi v ord a] -> [Multi v ord a]
groebnerBasisBy selection vs ps = fromMaybe ps (checkedBy selection unlimited vs ps)

-- | 'groebnerBasis'; 'Nothing' if a monomial's total degree could pass
-- @maxBound :: Word@ on the way, where an exponent could wrap.
groebnerBasisChecked :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> [Multi v ord a] -> Maybe [Multi v ord a]
groebnerBasisChecked = checkedBy Sugar unlimited

-- | 'groebnerBasisChecked'; 'Nothing' too if the reductions add up more than
-- the given number of terms, so that a caller with another way to the basis
-- can try this one first.
groebnerBasisWithin :: (Field a, Eq a, MonomialOrder ord, Ord v) => Int -> Vars v -> [Multi v ord a] -> Maybe [Multi v ord a]
groebnerBasisWithin = checkedBy Sugar

checkedBy :: (Field a, Eq a, MonomialOrder ord, Ord v) => Selection -> Int -> Vars v -> [Multi v ord a] -> Maybe [Multi v ord a]
checkedBy selection budget vs ps = do
  let (layout, ts) = alignAll vs ps
  guard (all degreesFit ts)
  map (Multi.fromAligned layout . (.eTerms)) <$> buchberger selection budget (mapMaybe element ts)

-- | The remainder of the polynomial modulo the list, by 'divide'. Modulo a
-- Gröbner basis it is the normal form, 0 exactly on the ideal.
--
-- >>> Multi.toTerms (reduce xy (x S.* x S.+ y S.* y S.+ x) [x S.* x S.+ y S.* y S.- c 1])
-- [([],1 % 1),([('x',1)],1 % 1)]
reduce :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> [Multi v ord a] -> Multi v ord a
reduce vs p fs = snd (divide vs p fs)

-- | The quotients, one per divisor, and the remainder of Cohen's Figure 8.1:
-- the leading term of what is left is reduced by the first divisor whose
-- leading monomial divides it, or else moves to the remainder. So
-- @p = Σ qᵢ fᵢ + r@ and no term of @r@ is divisible by a divisor's leading
-- monomial. A zero divisor has the quotient 0. Where a degree could pass a
-- 'Word' nothing is divided: the quotients are 0 and the remainder @p@
-- ('divideChecked').
--
-- Cohen's Example 8.5, @u@ divided by @[x y − 1, x² + y² − 4]@, which gives
-- the quotients @2 x − y@ and @x@ and the remainder @x + y³ − 4 y@:
--
-- >>> let u = x S.^ (3 :: Int) S.+ c 2 S.* x S.* x S.* y S.- c 5 S.* x S.+ y S.^ (3 :: Int) S.- c 3 S.* y
-- >>> let (qs, r) = divide xy u [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4]
-- >>> (map Multi.toTerms qs, Multi.toTerms r)
-- ([[([('y',1)],(-1) % 1),([('x',1)],2 % 1)],[([('x',1)],1 % 1)]],[([('y',1)],(-4) % 1),([('y',3)],1 % 1),([('x',1)],1 % 1)])
divide :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> [Multi v ord a] -> ([Multi v ord a], Multi v ord a)
divide vs p fs = fromMaybe (S.zero <$ fs, p) (divideChecked vs p fs)

-- | 'divide'; 'Nothing' if a monomial's total degree could pass
-- @maxBound :: Word@ on the way, where an exponent could wrap.
--
-- >>> let h = x S.^ (2 ^ (63 :: Int) :: Integer)
-- >>> isNothing (divideChecked (Multi.vars "yx") (h S.* y) [y S.- h])
-- True
divideChecked :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> [Multi v ord a] -> Maybe ([Multi v ord a], Multi v ord a)
divideChecked vs p fs = do
  let (layout, ts) = alignAll vs (p : fs)
      quotient i t k = Just . IntMap.insertWith addTerms i (Map.singleton t k)
  guard (all degreesFit ts)
  (u, ds) <- uncons ts
  (qs, r) <- divideWith quotient IntMap.empty [(i, e) | (i, Just e) <- zip [0 ..] (map element ds)] u
  pure ([Multi.fromAligned layout (IntMap.findWithDefault Map.empty i qs) | (i, _) <- zip [0 ..] ds], Multi.fromAligned layout r)

-- | The S-polynomial: each multiplied up to the LCM of the leading
-- monomials and divided by its leading coefficient, the first minus the
-- second; 0 if either is, or if a degree could pass a 'Word'.
--
-- >>> Multi.toTerms (sPolynomial xy (x S.* y S.- c 1) (x S.* x S.+ y S.* y S.- c 4))
-- [([('y',1)],4 % 1),([('y',3)],(-1) % 1),([('x',1)],(-1) % 1)]
sPolynomial :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> Multi v ord a -> Multi v ord a
sPolynomial vs f g =
  let (layout, ts) = alignAll vs [f, g]
   in Multi.fromAligned layout $ case mapMaybe element ts of
        [ef, eg] | all degreesFit ts -> fromMaybe Map.empty (sPoly ef eg)
        _ -> Map.empty

-- | Whether the polynomials are a Gröbner basis of the ideal they generate:
-- every S-polynomial of two of them reduces to 0 modulo them (Buchberger's
-- criterion, Cohen's Theorem 8.42). A pair of coprime leading monomials is
-- not reduced, since it always does (Geddes, Theorem 10.9). 'False' too if
-- a degree could pass a 'Word', where the criterion was not checked.
--
-- >>> isGroebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4]
-- False
-- >>> isGroebnerBasis xy (groebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4])
-- True
isGroebnerBasis :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> [Multi v ord a] -> Bool
isGroebnerBasis vs ps =
  let (_, ts) = alignAll vs ps
      es = mapMaybe element ts
   in all degreesFit ts && and [maybe False (Map.null . fst) (remainder es unlimited =<< sPoly f g) | f : rest <- tails es, g <- rest, not (coprime f.eLead g.eLead)]

-- * The positional core

-- | Every polynomial on one layout: the given variables, then the others
-- that occur, in order of first occurrence.
alignAll :: (Ord v, MonomialOrder ord) => Vars v -> [Multi v ord a] -> (Vars v, [Terms ord a])
alignAll vs ps =
  let layout = Multi.vars (Multi.varList vs <> concatMap (Multi.varList . Multi.multiVars) ps)
   in (layout, map (Multi.terms . Multi.withVars layout) ps)

-- | Whether every monomial's total degree is within a 'Word', so that
-- 'degree' and the degree orders do not wrap on it.
degreesFit :: Terms ord a -> Bool
degreesFit = all (\(Monomial m) -> U.foldl' (\d e -> d + toInteger e) 0 m <= toInteger (maxBound :: Word)) . Map.keys

-- | A non-zero polynomial with its leading term and its total degree at
-- hand.
data Element ord a = Element
  { eLead :: !(Monomial ord),
    eCoefficient :: !a,
    eDegree :: !Word,
    eTerms :: !(Terms ord a)
  }

-- | The polynomial as an 'Element'; 'Nothing' for zero.
element :: Terms ord a -> Maybe (Element ord a)
element ts = (\(m, c) -> Element m c (foldl' max 0 (map degree (Map.keys ts))) ts) <$> Map.lookupMax ts

-- | The polynomial divided by its leading coefficient.
monic :: (Field a, Eq a) => Element ord a -> Element ord a
monic e
  | e.eCoefficient == S.one = e
  | otherwise = Element e.eLead S.one e.eDegree (scaleTerms (F.recip e.eCoefficient) e.eTerms)

-- | Cohen's Figure 8.1 on aligned terms, which is Geddes's Algorithm 10.1
-- with the first available reducer: each quotient term handed to @step@
-- with its divisor's index, and the remainder. 'remainder' passes a @step@
-- that only counts, so Buchberger's algorithm builds no quotients.
-- 'Nothing' if a step's product could pass a 'Word' ('fits'), or @step@
-- gives it.
divideWith :: (Field a, Eq a, MonomialOrder ord) => (i -> Monomial ord -> a -> q -> Maybe q) -> q -> [(i, Element ord a)] -> Terms ord a -> Maybe (q, Terms ord a)
divideWith step q0 divisors = go q0 Map.empty
  where
    go !q acc r = case Map.lookupMax r of
      Nothing -> Just (q, acc)
      -- in a field the step cancels the leading term exactly; it is
      -- deleted besides, so that the descent does not rest on that
      Just (m, c) -> case [(i, e, t) | (i, e) <- divisors, Just t <- [divMonomial m e.eLead]] of
        (i, e, t) : _
          | not (fits t e) -> Nothing
          | otherwise ->
              let k = c `E.quot` e.eCoefficient
               in step i t k q >>= \q' -> go q' acc (Map.delete m (addTerms r (shiftTerms t (S.negate k) e.eTerms)))
        [] -> go q (Map.insert m c acc) (Map.delete m r)
{-# INLINE divideWith #-}

-- | Whether a monomial times a polynomial keeps every total degree within a
-- 'Word'.
fits :: Monomial ord -> Element ord a -> Bool
fits t e = degree t <= maxBound - e.eDegree

-- | The remainder alone, and what is left of a budget of terms: the
-- dividend's and each step's divisor's are taken from it, and it is 'Nothing'
-- if they pass it.
remainder :: (Field a, Eq a, MonomialOrder ord) => [Element ord a] -> Int -> Terms ord a -> Maybe (Terms ord a, Int)
remainder gs budget p = do
  left <- spend (Map.size p) budget
  swap <$> divideWith (\size _ _ -> spend size) left [(Map.size e.eTerms, e) | e <- gs] p
  where
    spend n left = if n > left then Nothing else Just (left - n)

-- | A budget no computation spends.
unlimited :: Int
unlimited = maxBound

-- | The S-polynomial of two non-zero polynomials on one layout; 'Nothing' if
-- a side's degree could pass a 'Word'.
sPoly :: (Field a, Eq a, MonomialOrder ord) => Element ord a -> Element ord a -> Maybe (Terms ord a)
sPoly f g = do
  let l = lcmMonomial f.eLead g.eLead
      side e = do
        t <- divMonomial l e.eLead
        guard (fits t e)
        Just (shiftTerms t (F.recip e.eCoefficient) e.eTerms)
  sf <- side f
  sg <- side g
  Just (Map.delete l (addTerms sf (Map.map S.negate sg)))

-- | The least common multiple of two monomials of one layout.
lcmMonomial :: Monomial ord -> Monomial ord -> Monomial ord
lcmMonomial (Monomial a) (Monomial b) = Monomial (U.zipWith max a b)

-- | Whether two monomials share no variable, so that their LCM is their
-- product: Geddes's @criterion1@ fails, and the pair reduces to 0
-- (Theorem 10.9).
coprime :: Monomial ord -> Monomial ord -> Bool
coprime (Monomial a) (Monomial b) = U.and (U.zipWith (\i j -> i == 0 || j == 0) a b)

-- | The total degree of a monomial.
degree :: Monomial ord -> Word
degree (Monomial m) = U.sum m

-- | Whether the first monomial divides the second.
divides :: Monomial ord -> Monomial ord -> Bool
divides a b = isJust (divMonomial b a)

-- | A pair waiting for its S-polynomial: the LCM of the leading monomials,
-- and its sugar.
data Pair ord = Pair {pLcm :: !(Monomial ord), pSugar :: !Word}

-- | Geddes's Algorithm 10.4, with Gebauer and Möller's criteria on a new
-- element's pairs in place of its two: each element joins the basis
-- through 'update', which keeps only the pairs the criteria cannot show to
-- reduce to 0, and each pair, taken by the selection strategy, is reduced,
-- a non-zero remainder joining the basis monic; then the reduced basis
-- (Algorithm 10.3). 'Nothing' if a degree could pass a 'Word', or the
-- remainders pass the budget between them. A pair's LCM and sugar may wrap
-- before that, which only changes the pair taken next.
--
-- A pair of the @i@th and @j@th elements, @i < j@, is keyed @(j, i)@: an
-- element joins with the next index, and its pairs ascend by the other, so
-- the keys ascend in the order the pairs were made, and the oldest is the
-- least.
buchberger :: forall ord a. (Field a, Eq a, MonomialOrder ord) => Selection -> Int -> [Element ord a] -> Maybe [Element ord a]
buchberger selection budget inputs = do
  (g, left) <- final
  reducedBasis left (map fst (IntMap.elems g))
  where
    final = uncurry (loop budget) (foldl' (\(g, pairs) e -> update g pairs (monic e, e.eDegree)) (IntMap.empty, Map.empty) inputs)

    loop :: Int -> IntMap (Element ord a, Word) -> Map (Int, Int) (Pair ord) -> Maybe (IntMap (Element ord a, Word), Int)
    loop left g pairs = case select pairs of
      Nothing -> Just (g, left)
      Just ((j, i), p) ->
        let rest = Map.delete (j, i) pairs
         in case (IntMap.lookup i g, IntMap.lookup j g) of
              (Just (f, _), Just (h, _)) -> case remainder (map fst (IntMap.elems g)) left =<< sPoly f h of
                Nothing -> Nothing
                Just (s, left') -> case element s of
                  Nothing -> loop left' g rest
                  Just r -> uncurry (loop left') (update g rest (monic r, p.pSugar))
              _ -> loop left g rest

    -- the next pair, by the strategy; ties go to the oldest
    select :: Map (Int, Int) (Pair ord) -> Maybe ((Int, Int), Pair ord)
    select = case selection of
      Oldest -> Map.lookupMin
      Normal -> least (comparing (.pLcm))
      Sugar -> least (comparing (.pSugar) <> comparing (.pLcm))
    least order =
      Map.foldlWithKey'
        ( \best k p -> case best of
            Just (_, q) | order p q /= LT -> best
            _ -> Just (k, p)
        )
        Nothing

-- | Becker and Weispfenning's UPDATE (Table 5.7), with two differences: a
-- new element @h@ joins the basis, with the pairs of it that Gebauer and
-- Möller's criteria keep. Of @h@'s pairs, one whose LCM
-- another's LCM divides is dropped (of two with one LCM, one is kept), and
-- then one whose leading monomials are coprime, which reduces to 0
-- (Buchberger's first criterion, Geddes's Theorem 10.9). A coprime pair is
-- dropped only after it has served to drop others.
--
-- Criterion B drops a waiting pair @(f, g)@ when @h@'s leading monomial
-- divides its LCM, and that LCM differs from those of @(f, h)@ and
-- @(g, h)@. The first difference is that it does so only when neither of
-- those two has the greater sugar, the "fussy" variant of Giovini et al.'s
-- appendix: UPDATE's own test trades a pair of low sugar for two of higher,
-- which in lex made katsura-4 25 times slower (DESIGN.md §6.1). The second
-- is that no element leaves the basis when @h@'s leading monomial divides
-- its own, as in that appendix; 'reducedBasis' drops it at the end.
update ::
  IntMap (Element ord a, Word) ->
  Map (Int, Int) (Pair ord) ->
  (Element ord a, Word) ->
  (IntMap (Element ord a, Word), Map (Int, Int) (Pair ord))
update g pairs new@(h, _) = (IntMap.insert k new g, Map.union (Map.filterWithKey waits pairs) (Map.fromList [((k, m), p) | (m, p, False) <- kept]))
  where
    k = IntMap.size g
    candidates = [(m, pairOf old new, coprime e.eLead h.eLead) | (m, old@(e, _)) <- IntMap.toList g]
    kept = sieve [] candidates
    -- the fussy criterion B, on the waiting pair of the ith and jth elements
    waits (j, i) p = not (divides h.eLead p.pLcm && all (replaces p) [i, j])
    replaces p m = maybe False (\q -> q.pLcm /= p.pLcm && q.pSugar <= p.pSugar) (IntMap.lookup m newPairs)
    newPairs = IntMap.fromList [(m, p) | (m, p, _) <- candidates]
    -- Gebauer and Möller's M and F: a pair stays unless the LCM of another
    -- of h's pairs, still to be looked at or kept, divides its own
    sieve done = \case
      [] -> done
      c@(_, p, isCoprime) : cs
        | isCoprime || not (any (\(_, q, _) -> divides q.pLcm p.pLcm) (cs <> done)) -> sieve (c : done) cs
        | otherwise -> sieve done cs

-- | A pair of two elements of the basis, with their sugars: its sugar is the
-- greater of its two sides', each raised by the degree its side is
-- multiplied by.
pairOf :: (Element ord a, Word) -> (Element ord a, Word) -> Pair ord
pairOf (f, sf) (h, sh) =
  let l = lcmMonomial f.eLead h.eLead
   in Pair l (max (sf + degree l - degree f.eLead) (sh + degree l - degree h.eLead))

-- | Geddes's Algorithm 10.3 on a monic Gröbner basis: an element whose
-- leading monomial another's divides is dropped (the earlier of two equal
-- ones is kept), and each of the rest is reduced modulo the others, which
-- changes no leading monomial. A divisor's leading monomial is never the
-- greater, so ascending by leading monomial, a stable sort, the kept
-- elements before an element are the only ones to test it against. The
-- remainders share the budget.
reducedBasis :: (Field a, Eq a, MonomialOrder ord) => Int -> [Element ord a] -> Maybe [Element ord a]
reducedBasis budget gs =
  let keep ks e = if any (\f -> divides f.eLead e.eLead) ks then ks else e : ks
      kept = reverse (foldl' keep [] (sortOn (.eLead) gs))
      tidy left (pre, e, post) = do
        (r, left') <- remainder (pre <> post) left (Map.delete e.eLead e.eTerms)
        pure (left', e {eTerms = Map.insert e.eLead e.eCoefficient r})
   in snd <$> mapAccumM tidy budget [(pre, e, post) | (pre, e : post) <- zip (inits kept) (tails kept)]
