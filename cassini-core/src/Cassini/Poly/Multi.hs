-- | Sparse distributed multivariate polynomials that carry their variables
-- (DESIGN.md §5.2, D13).
--
-- Source: @references/papers/haskell/ishii2018_*.pdf@ §2.3 (reindexing to a
-- merged layout, the runtime @canonicalMap@).
--
-- Every binary operation aligns its operands: equal 'Vars' are the fast
-- path, and otherwise the result's variables are the left operand's
-- followed by the right operand's extras, in the right operand's order. So
-- ℚ[x,y] and ℚ[y,z] combine in ℚ[x,y,z], never by position, and the left
-- operand's order survives. 'Eq' aligns before comparing. @zero@ and the
-- constants have no variables and align with anything.
--
-- The positional core is "Cassini.Poly.Multi.Internal".
module Cassini.Poly.Multi
  ( Multi,
    Vars,
    Monomial,
    MonomialOrder (..),
    Lex,
    GrLex,
    GRevLex,
    vars,
    varList,
    multiVars,
    exponents,
    constant,
    variable,
    fromTerms,
    toTerms,
    terms,
    fromAligned,
    coefficients,
    termCount,
    withVars,
    align,
    alignAll,
    isZero,
    constantValue,
    occurring,
    evaluate,
    degreeIn,
    leadingTerm,
    leadingCoefficient,
    scale,
    timesChecked,
    powerChecked,
    productChecked,
    mapCoefficients,
    derivative,
    asRecursive,
    fromRecursive,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import {-# SOURCE #-} Cassini.Poly.GCD (gcdMulti)
import Cassini.Poly.Multi.Internal (GRevLex, GrLex, Lex, Monomial (..), MonomialOrder (..), Terms, Vars (..), addTerms, divMonomial, mulMonomial, mulTerms, negateTerms, scaleTerms)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (GcdDomain)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring (Ring, Semiring)
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Unboxed qualified as U
import Text.Show (Show (showsPrec), showParen, showString)

-- $setup
-- >>> import Data.Semiring qualified as S
-- >>> let x = variable 'x' :: Multi Char Lex Rational
-- >>> let y = variable 'y' :: Multi Char Lex Rational
-- >>> let z = variable 'z' :: Multi Char Lex Rational

-- | A polynomial: its variables, and its terms by monomial, with no zero
-- coefficient. Two polynomials with different 'Vars' are combined only
-- after they are aligned.
data Multi v (ord :: Type) a = Multi
  { mVars :: !(Vars v),
    mTerms :: !(Terms ord a)
  }
  deriving stock (Generic)

instance (NFData v, NFData a) => NFData (Multi v ord a)

-- | Variables in the given order, duplicates dropped after their first
-- occurrence.
vars :: (Ord v) => [v] -> Vars v
vars = Vars . V.fromList . ordNub

-- | The variables, in order.
varList :: Vars v -> [v]
varList (Vars vs) = V.toList vs

-- | The polynomial's variables: its exponent layout, which may include
-- variables that do not occur.
multiVars :: Multi v ord a -> Vars v
multiVars = mVars

-- | A monomial's exponents, positionally per the polynomial's 'Vars'.
exponents :: Monomial ord -> [Word]
exponents (Monomial m) = U.toList m

-- | A constant, with no variables.
constant :: (Eq a, Semiring a) => a -> Multi v ord a
constant c = Multi (Vars V.empty) (if c == S.zero then Map.empty else Map.singleton (Monomial U.empty) c)

-- | One variable.
variable :: (Semiring a) => v -> Multi v ord a
variable v = Multi (Vars (V.singleton v)) (Map.singleton (Monomial (U.singleton 1)) S.one)

-- | From terms, each a list of variables with their exponents and a
-- coefficient. The variables are laid out in order of first occurrence; a
-- variable repeated in one term has its exponents added.
--
-- >>> toTerms (fromTerms [([('y', 1)], 2), ([('x', 2), ('y', 0)], 1)] :: Multi Char Lex Rational)
-- [([('x',2)],1 % 1),([('y',1)],2 % 1)]
fromTerms :: (Ord v, MonomialOrder ord, Eq a, Semiring a) => [([(v, Word)], a)] -> Multi v ord a
fromTerms ts = Multi layout (foldl' (\acc t -> addTerms acc (term t)) Map.empty ts)
  where
    layout@(Vars vs) = vars [v | (ps, _) <- ts, (v, _) <- ps]
    index = Map.fromList (zip (V.toList vs) [0 ..])
    term (ps, c)
      | c == S.zero = Map.empty
      | otherwise = Map.singleton (Monomial (U.accum (+) (U.replicate (V.length vs) 0) [(i, e) | (v, e) <- ps, Just i <- [Map.lookup v index]])) c

-- | The terms, in ascending monomial order, each with the variables that
-- occur in it and their exponents.
toTerms :: Multi v ord a -> [([(v, Word)], a)]
toTerms (Multi (Vars vs) ts) =
  [([(v, e) | (v, e) <- zip (V.toList vs) (U.toList m), e > 0], c) | (Monomial m, c) <- Map.toAscList ts]

-- | The terms by monomial, positionally per the polynomial's 'Vars': the
-- positional core's representation, for an algorithm module that has
-- aligned its operands once (§5.2).
terms :: Multi v ord a -> Terms ord a
terms = mTerms

-- | A polynomial from terms laid out positionally per the given variables,
-- every monomial one exponent per variable, none of them a zero
-- coefficient: 'terms'' inverse.
fromAligned :: Vars v -> Terms ord a -> Multi v ord a
fromAligned = Multi

-- | The coefficients, in ascending monomial order.
coefficients :: Multi v ord a -> [a]
coefficients = Map.elems . mTerms

-- | The number of terms.
termCount :: Multi v ord a -> Int
termCount = Map.size . mTerms

-- | Relaid to the given variables, followed by the polynomial's own that are
-- not among them.
withVars :: (Ord v, MonomialOrder ord) => Vars v -> Multi v ord a -> Multi v ord a
withVars target p
  | p.mVars == target = p
  | otherwise = let (layout, ts) = alignTo target p in Multi layout ts

-- | Both operands' terms on one layout: the left's variables, then the
-- right's extras in the right's order. Equal layouts are not reindexed.
align :: (Ord v, MonomialOrder ord) => Multi v ord a -> Multi v ord b -> (Vars v, Terms ord a, Terms ord b)
align p q
  | p.mVars == q.mVars = (p.mVars, p.mTerms, q.mTerms)
  | otherwise =
      let (layout, tq) = alignTo p.mVars q
       in (layout, snd (alignTo layout p), tq)

-- | Every polynomial on one layout: the given variables, then the others
-- that occur, in order of first occurrence.
alignAll :: (Ord v, MonomialOrder ord) => Vars v -> [Multi v ord a] -> (Vars v, [Terms ord a])
alignAll vs ps =
  let layout = vars (varList vs <> concatMap (varList . multiVars) ps)
   in (layout, map (terms . withVars layout) ps)

-- | The layout @target ++ extras@, and the polynomial's terms reindexed to
-- it.
alignTo :: (Ord v, MonomialOrder ord) => Vars v -> Multi v ord a -> (Vars v, Terms ord a)
alignTo (Vars target) (Multi (Vars own) ts) = (Vars layout, reindexed)
  where
    extras = V.filter (`V.notElem` target) own
    layout = target V.++ extras
    position = Map.fromList (zip (V.toList layout) [0 :: Int ..])
    -- where each of the polynomial's own variables goes in the layout
    destination = U.fromList [Map.findWithDefault 0 v position | v <- V.toList own]
    n = V.length layout
    move (Monomial m) = Monomial (U.accumulate (+) (U.replicate n 0) (U.zip destination m))
    reindexed
      | own == target = ts
      | V.toList own == V.toList (V.take (V.length own) layout) = Map.mapKeysMonotonic pad ts
      | otherwise = Map.mapKeys move ts
    pad (Monomial m) = Monomial (m U.++ U.replicate (n - U.length m) 0)

-- | The exponent at a position of the layout; zero past its end.
exponentAt :: Int -> U.Vector Word -> Word
exponentAt i m = fromMaybe 0 (m U.!? i)
{-# INLINE exponentAt #-}

-- | Whether the polynomial is zero.
isZero :: Multi v ord a -> Bool
isZero = Map.null . mTerms

-- | The value of a constant polynomial; 'Nothing' if a variable occurs.
--
-- >>> constantValue (x S.- x S.+ constant 3)
-- Just (3 % 1)
constantValue :: (Semiring a) => Multi v ord a -> Maybe a
constantValue (Multi _ ts) = case Map.toList ts of
  [] -> Just S.zero
  [(Monomial m, c)] | U.all (== 0) m -> Just c
  _ -> Nothing

-- | The variables that occur, in layout order.
occurring :: Multi v ord a -> [v]
occurring (Multi (Vars vs) ts) =
  [v | (i, v) <- zip [0 ..] (V.toList vs), any (\(Monomial m) -> exponentAt i m > 0) (Map.keys ts)]

-- | The value at a point, each variable given its value by the map; a
-- variable the map omits is zero. Each variable is looked up once, not once
-- per term.
--
-- >>> import Data.Map.Strict qualified as Map
-- >>> evaluate (Map.fromList [('x', 2), ('y', 3)]) (x S.* y S.+ x S.+ constant 1)
-- 9 % 1
--
-- >>> evaluate (Map.fromList [('y', 3)]) (x S.* y S.+ constant 1)
-- 1 % 1
evaluate :: (Ord v, Semiring a) => Map v a -> Multi v ord a -> a
evaluate pt (Multi (Vars vs) ts) =
  let values = V.toList (V.map (\v -> Map.findWithDefault S.zero v pt) vs)
      term (Monomial m) c = c S.* S.product [x S.^ e | (x, e) <- zip values (U.toList m), e > 0]
   in foldl' (S.+) S.zero (Map.mapWithKey term ts)

-- | The degree in one variable; 'Nothing' for zero.
--
-- >>> degreeIn 'y' (x S.* y S.* y S.+ x)
-- Just 2
degreeIn :: (Eq v) => v -> Multi v ord a -> Maybe Word
degreeIn v (Multi (Vars vs) ts)
  | Map.null ts = Nothing
  | otherwise = Just $ case V.elemIndex v vs of
      Nothing -> 0
      Just i -> foldl' max 0 [exponentAt i m | Monomial m <- Map.keys ts]

-- | The leading term in the monomial order; 'Nothing' for zero.
leadingTerm :: Multi v ord a -> Maybe (Monomial ord, a)
leadingTerm = Map.lookupMax . mTerms

-- | The leading coefficient; zero for zero.
leadingCoefficient :: (Semiring a) => Multi v ord a -> a
leadingCoefficient = maybe S.zero snd . leadingTerm

-- | Every coefficient times @c@.
scale :: (Eq a, Semiring a) => a -> Multi v ord a -> Multi v ord a
scale c (Multi vs ts) = Multi vs (scaleTerms c ts)

-- | The product; 'Nothing' if an exponent would pass @maxBound :: Word@,
-- where it would wrap. Exponents are 'Word's with no check of their own, so
-- a product or power of polynomials read from input, whose exponents the
-- input chooses, goes through here or 'powerChecked'.
--
-- >>> let h = fromTerms [([('x', 2 ^ (63 :: Int))], 1)] :: Multi Char Lex Rational
-- >>> isNothing (timesChecked h h)
-- True
timesChecked :: (Ord v, MonomialOrder ord, Eq a, Semiring a) => Multi v ord a -> Multi v ord a -> Maybe (Multi v ord a)
timesChecked p q = do
  let (l@(Vars vs), tp, tq) = align p q
      n = V.length vs
  guard (U.and (U.zipWith (\a b -> a <= maxBound - b) (topExponents n tp) (topExponents n tq)))
  Just (Multi l (mulTerms tp tq))

-- | @p^n@; 'Nothing' if an exponent would pass @maxBound :: Word@, or for a
-- negative @n@.
--
-- >>> isNothing (powerChecked x (2 ^ (64 :: Int)))
-- True
-- >>> isJust (powerChecked (constant 1 `asTypeOf` x) (2 ^ (64 :: Int)))
-- True
powerChecked :: (Ord v, MonomialOrder ord, Eq a, Semiring a) => Multi v ord a -> Integer -> Maybe (Multi v ord a)
powerChecked p k = do
  guard (k >= 0)
  guard (U.all (\d -> toInteger d * k <= toInteger (maxBound :: Word)) (topExponents (V.length vs) p.mTerms))
  -- the powers repeated squaring builds divide p^k, so none of them wraps
  Just (p S.^ k)
  where
    Vars vs = p.mVars

-- | The product of the polynomials to their powers, through 'timesChecked'
-- and 'powerChecked'.
productChecked :: (Ord v, MonomialOrder ord, Eq a, Semiring a) => [(Multi v ord a, Integer)] -> Maybe (Multi v ord a)
productChecked = foldlM (\acc (p, k) -> timesChecked acc =<< powerChecked p k) S.one

-- | Each variable's greatest exponent in the terms, positionally; zeros for
-- none.
topExponents :: Int -> Terms ord a -> U.Vector Word
topExponents n = Map.foldlWithKey' (\acc (Monomial m) _ -> U.zipWith max acc m) (U.replicate n 0)

-- | Apply a function to every coefficient; zeros it makes are dropped.
mapCoefficients :: (Eq b, Semiring b) => (a -> b) -> Multi v ord a -> Multi v ord b
mapCoefficients f (Multi vs ts) = Multi vs (Map.mapMaybe (\c -> let d = f c in if d == S.zero then Nothing else Just d) ts)

-- | The partial derivative in one variable.
--
-- >>> derivative 'x' (x S.* x S.* y S.+ y) == scale 2 (x S.* y)
-- True
derivative :: (Eq v, MonomialOrder ord, Semiring a) => v -> Multi v ord a -> Multi v ord a
derivative v p@(Multi l@(Vars vs) ts) = case V.elemIndex v vs of
  Nothing -> Multi p.mVars Map.empty
  Just i ->
    Multi l . Map.fromListWith (S.+) $
      [ (Monomial (m U.// [(i, e - 1)]), S.fromNatural (fromIntegral e) S.* c)
      | (Monomial m, c) <- Map.toList ts,
        let e = exponentAt i m,
        e > 0
      ]

-- | The recursive view (§5.2): univariate in the named variable, over
-- polynomials in the rest. The coefficients keep the layout, with the
-- variable's exponent zero. 'fromRecursive' restores the polynomial but
-- lays it out with the variable first; 'withVars' restores the layout.
--
-- >>> map toTerms (Uni.coefficients (asRecursive 'x' (x S.* x S.* y S.+ y S.+ x)))
-- [[([('y',1)],1 % 1)],[([],1 % 1)],[([('y',1)],1 % 1)]]
asRecursive :: (Ord v, MonomialOrder ord, Eq a, Semiring a) => v -> Multi v ord a -> Uni (Multi v ord a)
asRecursive v p@(Multi l@(Vars vs) ts) = case V.elemIndex v vs of
  Nothing -> Uni.fromCoefficients [p]
  Just i ->
    let byDegree = Map.fromListWith (Map.unionWith (S.+)) [(exponentAt i m, Map.singleton (Monomial (m U.// [(i, 0)])) c) | (Monomial m, c) <- Map.toList ts]
        top = maybe 0 fst (Map.lookupMax byDegree)
     in Uni.fromCoefficients [Multi l (Map.findWithDefault Map.empty k byDegree) | k <- [0 .. top]]

-- | The inverse of 'asRecursive': @Σ cₖ vᵏ@. A coefficient must not contain
-- the variable.
fromRecursive :: (Ord v, MonomialOrder ord, Semiring a) => v -> Uni (Multi v ord a) -> Multi v ord a
fromRecursive v u = Multi layout (Map.unionsWith (S.+) (zipWith place [0 ..] cs))
  where
    cs = Uni.coefficients u
    layout@(Vars lv) = foldl' (\acc c -> fst (alignTo acc c)) (Vars (V.singleton v)) cs
    i = fromMaybe 0 (V.elemIndex v lv)
    place k c = let (_, ts) = alignTo layout c in Map.mapKeys (\(Monomial m) -> Monomial (m U.// [(i, k)])) ts

instance (Ord v, MonomialOrder ord, Eq a, Semiring a) => Eq (Multi v ord a) where
  p == q = let (_, tp, tq) = align p q in tp == tq

instance (Show v, Show a) => Show (Multi v ord a) where
  showsPrec d p = showParen (d > 10) (showString "fromTerms " . showsPrec 11 (toTerms p))

instance (Ord v, MonomialOrder ord, Eq a, Semiring a) => Semiring (Multi v ord a) where
  zero = Multi (Vars V.empty) Map.empty
  one = constant S.one
  plus p q = let (l, tp, tq) = align p q in Multi l (addTerms tp tq)
  times p q = let (l, tp, tq) = align p q in Multi l (mulTerms tp tq)
  fromNatural = constant . S.fromNatural

instance (Ord v, MonomialOrder ord, Eq a, Ring a) => Ring (Multi v ord a) where
  negate (Multi l ts) = Multi l (negateTerms ts)

-- | 'E.divide' is exact division by leading terms, which is exact because
-- @lt(q b) = lt(q) lt(b)@ in a monomial order. 'E.gcd' is the GCD ladder's
-- default rung ("Cassini.Poly.GCD").
instance (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => GcdDomain (Multi v ord a) where
  divide p q = let (l, tp, tq) = align p q in Multi l <$> divideTerms tp tq
  gcd = gcdMulti
  lcm p q
    | isZero p || isZero q = S.zero
    | otherwise = normal (maybe p (S.* q) (E.divide p (gcdMulti p q)))
  coprime p q = isJust (constantValue (gcdMulti p q))

-- | The unit of the leading coefficient in the monomial order: normal
-- polynomials have a normal leading coefficient. Which term leads depends
-- on the layout, so two layouts of one polynomial can normalize to
-- different associates.
instance (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => UnitNormal (Multi v ord a) where
  unit = constant . unit . leadingCoefficient
  normal p =
    let u = unit (leadingCoefficient p)
     in if u == S.one then p else mapCoefficients (`divideExactly` u) p

-- | Exact division of aligned terms; 'Nothing' if the divisor does not
-- divide, or is zero.
divideTerms :: (MonomialOrder ord, Eq a, Ring a, GcdDomain a) => Terms ord a -> Terms ord a -> Maybe (Terms ord a)
divideTerms a b = do
  (n, d) <- Map.lookupMax b
  let go q r = case Map.lookupMax r of
        Nothing -> Just q
        Just (m, c) -> do
          t <- divMonomial m n
          k <- E.divide c d
          -- a monomial order is compatible with multiplication: still ascending
          let r' = addTerms r (Map.fromDistinctAscList [(mulMonomial t mb, S.negate (k S.* cb)) | (mb, cb) <- Map.toAscList b])
          go (addTerms q (Map.singleton t k)) r'
  go Map.empty a
