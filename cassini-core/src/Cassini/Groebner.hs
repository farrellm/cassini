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
-- @references/papers/haskell/ishii2018_*.pdf@ §4.4 (Buchberger's algorithm
-- with the sugar strategy, from Giovini, Mora, Niesi, Robbiano and
-- Traverso, ISSAC '91, which it cites and this corpus does not hold); and
-- Gebauer and Möller, "On an installation of Buchberger's algorithm",
-- J. Symbolic Comput. 6 (1988), for the criteria on a new element's pairs,
-- in the form of Becker and Weispfenning's procedure UPDATE (/Gröbner
-- Bases/, 1993, §5.5), neither of which this corpus holds.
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
-- A basis is returned reduced and monic, ascending by leading monomial, so
-- that an ideal has one basis for one order (Geddes, Theorem 10.8). The
-- ideal of no polynomial, or of zeros only, has the empty basis; an
-- inconsistent one, @{1}@ (Cohen, Theorem 8.53).
module Cassini.Groebner
  ( Selection (..),
    groebnerBasis,
    groebnerBasisBy,
    reduce,
    divide,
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
    -- raised by the degree of the monomial it is multiplied by.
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
-- depend on it, only the work done.
groebnerBasisBy :: (Field a, Eq a, MonomialOrder ord, Ord v) => Selection -> Vars v -> [Multi v ord a] -> [Multi v ord a]
groebnerBasisBy selection vs ps =
  let (layout, ts) = alignAll vs ps
   in map (Multi.fromAligned layout . (.eTerms)) (buchberger selection (mapMaybe element ts))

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
-- monomial. A zero divisor has the quotient 0.
--
-- Cohen's Example 8.5, @u@ divided by @[x y − 1, x² + y² − 4]@, which gives
-- the quotients @2 x − y@ and @x@ and the remainder @x + y³ − 4 y@:
--
-- >>> let u = x S.^ (3 :: Int) S.+ c 2 S.* x S.* x S.* y S.- c 5 S.* x S.+ y S.^ (3 :: Int) S.- c 3 S.* y
-- >>> let (qs, r) = divide xy u [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4]
-- >>> (map Multi.toTerms qs, Multi.toTerms r)
-- ([[([('y',1)],(-1) % 1),([('x',1)],2 % 1)],[([('x',1)],1 % 1)]],[([('y',1)],(-4) % 1),([('y',3)],1 % 1),([('x',1)],1 % 1)])
divide :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> [Multi v ord a] -> ([Multi v ord a], Multi v ord a)
divide vs p fs =
  let (layout, ts) = alignAll vs (p : fs)
      (u, ds) = fromMaybe (Map.empty, []) (uncons ts)
      quotient i t k = IntMap.insertWith addTerms i (Map.singleton t k)
      (qs, r) = divideWith quotient IntMap.empty [(i, e) | (i, Just e) <- zip [0 ..] (map element ds)] u
   in ([Multi.fromAligned layout (IntMap.findWithDefault Map.empty i qs) | (i, _) <- zip [0 ..] ds], Multi.fromAligned layout r)

-- | The S-polynomial: each multiplied up to the LCM of the leading
-- monomials and divided by its leading coefficient, the first minus the
-- second; 0 if either is.
--
-- >>> Multi.toTerms (sPolynomial xy (x S.* y S.- c 1) (x S.* x S.+ y S.* y S.- c 4))
-- [([('y',1)],4 % 1),([('y',3)],(-1) % 1),([('x',1)],(-1) % 1)]
sPolynomial :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> Multi v ord a -> Multi v ord a -> Multi v ord a
sPolynomial vs f g =
  let (layout, ts) = alignAll vs [f, g]
   in Multi.fromAligned layout $ case mapMaybe element ts of
        [ef, eg] -> sPoly ef eg
        _ -> Map.empty

-- | Whether the polynomials are a Gröbner basis of the ideal they generate:
-- every S-polynomial of two of them reduces to 0 modulo them (Buchberger's
-- criterion, Cohen's Theorem 8.42). A pair of coprime leading monomials is
-- not reduced, since it always does (Geddes, Theorem 10.9).
--
-- >>> isGroebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4]
-- False
-- >>> isGroebnerBasis xy (groebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4])
-- True
isGroebnerBasis :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> [Multi v ord a] -> Bool
isGroebnerBasis vs ps =
  let (_, ts) = alignAll vs ps
      es = mapMaybe element ts
   in and [Map.null (remainder es (sPoly f g)) | f : rest <- tails es, g <- rest, not (coprime f.eLead g.eLead)]

-- * The positional core

-- | Every polynomial on one layout: the given variables, then the others
-- that occur, in order of first occurrence.
alignAll :: (Ord v, MonomialOrder ord) => Vars v -> [Multi v ord a] -> (Vars v, [Terms ord a])
alignAll vs ps =
  let layout = Multi.vars (Multi.varList vs <> concatMap (Multi.varList . Multi.multiVars) ps)
   in (layout, map (Multi.terms . Multi.withVars layout) ps)

-- | A non-zero polynomial with its leading term at hand.
data Element ord a = Element
  { eLead :: !(Monomial ord),
    eCoefficient :: !a,
    eTerms :: !(Terms ord a)
  }

-- | The polynomial as an 'Element'; 'Nothing' for zero.
element :: Terms ord a -> Maybe (Element ord a)
element ts = (\(m, c) -> Element m c ts) <$> Map.lookupMax ts

-- | The polynomial divided by its leading coefficient.
monic :: (Field a, Eq a) => Element ord a -> Element ord a
monic e
  | e.eCoefficient == S.one = e
  | otherwise = Element e.eLead S.one (scaleTerms (F.recip e.eCoefficient) e.eTerms)

-- | Cohen's Figure 8.1 on aligned terms, which is Geddes's Algorithm 10.1
-- with the first available reducer: each quotient term handed to @step@
-- with its divisor's index, and the remainder. 'remainder' passes a @step@
-- that keeps nothing, so Buchberger's algorithm builds no quotients.
divideWith :: (Field a, Eq a, MonomialOrder ord) => (i -> Monomial ord -> a -> q -> q) -> q -> [(i, Element ord a)] -> Terms ord a -> (q, Terms ord a)
divideWith step q0 divisors = go q0 Map.empty
  where
    go !q acc r = case Map.lookupMax r of
      Nothing -> (q, acc)
      -- in a field the step cancels the leading term exactly; it is
      -- deleted besides, so that the descent does not rest on that
      Just (m, c) -> case [(i, e, t) | (i, e) <- divisors, Just t <- [divMonomial m e.eLead]] of
        (i, e, t) : _ ->
          let k = c `E.quot` e.eCoefficient
           in go (step i t k q) acc (Map.delete m (addTerms r (shiftTerms t (S.negate k) e.eTerms)))
        [] -> go q (Map.insert m c acc) (Map.delete m r)
{-# INLINE divideWith #-}

-- | The remainder alone.
remainder :: (Field a, Eq a, MonomialOrder ord) => [Element ord a] -> Terms ord a -> Terms ord a
remainder gs = snd . divideWith (\_ _ _ q -> q) () [((), e) | e <- gs]

-- | The S-polynomial of two non-zero polynomials on one layout.
sPoly :: (Field a, Eq a, MonomialOrder ord) => Element ord a -> Element ord a -> Terms ord a
sPoly f g =
  let l = lcmMonomial f.eLead g.eLead
      side e = case divMonomial l e.eLead of
        Just t -> shiftTerms t (F.recip e.eCoefficient) e.eTerms
        Nothing -> Map.empty
   in Map.delete l (addTerms (side f) (Map.map S.negate (side g)))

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

-- | An input's sugar: its total degree.
sugarOf :: Element ord a -> Word
sugarOf e = foldl' max 0 (map degree (Map.keys e.eTerms))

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
-- (Algorithm 10.3).
--
-- A pair of the @i@th and @j@th elements, @i < j@, is keyed @(j, i)@: an
-- element joins with the next index, and its pairs ascend by the other, so
-- the keys ascend in the order the pairs were made, and the oldest is the
-- least.
buchberger :: forall ord a. (Field a, Eq a, MonomialOrder ord) => Selection -> [Element ord a] -> [Element ord a]
buchberger selection inputs = reducedBasis (map fst (IntMap.elems final))
  where
    final = uncurry loop (foldl' (\(g, pairs) e -> update g pairs (monic e, sugarOf e)) (IntMap.empty, Map.empty) inputs)

    loop :: IntMap (Element ord a, Word) -> Map (Int, Int) (Pair ord) -> IntMap (Element ord a, Word)
    loop g pairs = case select pairs of
      Nothing -> g
      Just ((j, i), p) ->
        let rest = Map.delete (j, i) pairs
         in case (IntMap.lookup i g, IntMap.lookup j g) of
              (Just (f, _), Just (h, _)) -> case element (remainder (map fst (IntMap.elems g)) (sPoly f h)) of
                Nothing -> loop g rest
                Just r -> uncurry loop (update g rest (monic r, p.pSugar))
              _ -> loop g rest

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

-- | Becker and Weispfenning's UPDATE without its criterion on the waiting
-- pairs: a new element @h@ joins the basis, with the pairs of it that
-- Gebauer and Möller's criteria keep. Of @h@'s pairs, one whose LCM
-- another's LCM divides is dropped (of two with one LCM, one is kept), and
-- then one whose leading monomials are coprime, which reduces to 0
-- (Buchberger's first criterion, Geddes's Theorem 10.9). A coprime pair is
-- dropped only after it has served to drop others.
--
-- Their criterion B, which drops a waiting pair @(f, g)@ when @h@'s
-- leading monomial divides its LCM and differs from those of @(f, h)@ and
-- @(g, h)@, is left out: it trades a pair of low sugar for two of higher,
-- which in lex made katsura-4 25 times slower (DESIGN.md §6.1).
update ::
  IntMap (Element ord a, Word) ->
  Map (Int, Int) (Pair ord) ->
  (Element ord a, Word) ->
  (IntMap (Element ord a, Word), Map (Int, Int) (Pair ord))
update g pairs new@(h, _) = (IntMap.insert k new g, Map.union pairs (Map.fromList [((k, m), p) | (m, p, False) <- kept]))
  where
    k = IntMap.size g
    candidates = [(m, pairOf old new, coprime e.eLead h.eLead) | (m, old@(e, _)) <- IntMap.toList g]
    kept = sieve [] candidates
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
-- elements before an element are the only ones to test it against.
reducedBasis :: (Field a, Eq a, MonomialOrder ord) => [Element ord a] -> [Element ord a]
reducedBasis gs =
  let keep ks e = if any (\f -> divides f.eLead e.eLead) ks then ks else e : ks
      kept = reverse (foldl' keep [] (sortOn (.eLead) gs))
   in [ e {eTerms = Map.insert e.eLead e.eCoefficient (remainder (pre <> post) (Map.delete e.eLead e.eTerms))}
      | (pre, e : post) <- zip (inits kept) (tails kept)
      ]
