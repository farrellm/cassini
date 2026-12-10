-- | Dense univariate polynomials over a coefficient ring (DESIGN.md §5.2):
-- coefficients ascending, no trailing zeros.
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §2.3 (pseudo-division, @prem@ and @pquo@).
--
-- A newtype over @poly@'s 'VPoly', not a re-export (§5.3), so replacing
-- @poly@ means rewriting this module and nothing above it. 'Uni' carries no
-- variable: the caller of "Cassini.Poly.Multi"'s recursive view knows which
-- variable it is univariate in.
--
-- Element-strict (§5.3): @poly@'s boxed vector would hold each coefficient
-- as a thunk over its operands, so the ring and Euclidean operations, the
-- constructors, 'shifted' and 'derivative' evaluate every coefficient of
-- what they return. An algorithm that updates a polynomial step by step
-- then does not hold every earlier step.
module Cassini.Poly.Uni
  ( Uni,
    fromCoefficients,
    fromTerms,
    coefficients,
    coefficient,
    constant,
    monomial,
    isZero,
    degree,
    deg,
    leadingCoefficient,
    evaluate,
    derivative,
    extendedGcd,
    gcdMonic,
    monic,
    squarefreePart,
    lowestTerms,
    scale,
    shifted,
    translate,
    mapCoefficients,
    pseudoQuotRem,
    pseudoRemainder,
    divideBy,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Control.Monad.ST (runST)
import Data.Euclidean (Euclidean, Field, GcdDomain)
import Data.Euclidean qualified as E
import Data.Poly.Semiring (VPoly)
import Data.Poly.Semiring qualified as P
import Data.Semiring (Ring, Semiring)
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import Data.Vector.Unboxed.Mutable qualified as MU
import Text.Show (Show (showsPrec), showParen, showString)

-- $setup
-- >>> import Data.Semiring (plus, times)

-- | A univariate polynomial with coefficients in @a@.
newtype Uni a = Uni (VPoly a)
  deriving newtype (Eq, NFData)

instance (Eq a, Semiring a) => Semiring (Uni a) where
  zero = Uni S.zero
  one = Uni S.one
  plus (Uni p) (Uni q) = forcing (S.plus p q)
  times (Uni p) (Uni q) = forcing (S.times p q)
  fromNatural = Uni . S.fromNatural

instance (Eq a, Ring a) => Ring (Uni a) where
  negate (Uni p) = forcing (S.negate p)

-- | The polynomial with every coefficient evaluated.
forcing :: VPoly a -> Uni a
forcing p = V.foldr seq () (P.unPoly p) `seq` Uni p

-- | @poly@'s GCD, the reference §8.5 measures the ladder against. The
-- ladder itself is "Cassini.Poly.GCD".
deriving newtype instance (Eq a, Ring a, GcdDomain a) => GcdDomain (Uni a)

instance (Eq a, Field a) => Euclidean (Uni a) where
  degree (Uni p) = E.degree p
  quotRem (Uni p) (Uni q) = let (u, r) = E.quotRem p q in (forcing u, forcing r)
  quot (Uni p) (Uni q) = forcing (E.quot p q)
  rem (Uni p) (Uni q) = forcing (E.rem p q)

instance (Show a) => Show (Uni a) where
  showsPrec d p = showParen (d > 10) (showString "fromCoefficients " . showsPrec 11 (coefficients p))

-- | The unit part of the leading coefficient: the normal polynomial has a
-- normal leading coefficient (Geddes et al. §2.3).
instance (Eq a, UnitNormal a) => UnitNormal (Uni a) where
  unit p = constant (unit (leadingCoefficient p))
  normal p = case leadingCoefficient p of
    c | c == S.zero -> p
    c -> divideBy (unit c) p

-- | From coefficients, lowest degree first; trailing zeros are dropped.
--
-- >>> coefficients (fromCoefficients [1, 2, 0, 0 :: Integer])
-- [1,2]
fromCoefficients :: (Eq a, Semiring a) => [a] -> Uni a
fromCoefficients = forcing . P.toPoly . V.fromList

-- | From terms, each an exponent with its coefficient, in any order; the
-- coefficients of equal exponents are added. One dense vector is built,
-- where a sum of 'monomial's allocates one per term.
--
-- >>> coefficients (fromTerms [(2, 1), (0, 3), (2, 1 :: Integer)])
-- [3,0,2]
fromTerms :: (Eq a, Semiring a) => [(Word, a)] -> Uni a
fromTerms ts =
  let n = foldl' (\acc (e, _) -> max acc (fromIntegral e + 1)) 0 ts
   in forcing (P.toPoly (V.accum (S.+) (V.replicate n S.zero) [(fromIntegral e, c) | (e, c) <- ts]))

-- | The coefficients, lowest degree first, with no trailing zeros.
coefficients :: Uni a -> [a]
coefficients (Uni p) = V.toList (P.unPoly p)

-- | The coefficient of @x^i@; zero above the degree.
--
-- >>> coefficient 1 (fromCoefficients [1, 2 :: Integer])
-- 2
coefficient :: (Semiring a) => Word -> Uni a -> a
coefficient i (Uni p) = fromMaybe S.zero (P.unPoly p V.!? fromIntegral i)

-- | A constant.
constant :: (Eq a, Semiring a) => a -> Uni a
constant c = fromCoefficients [c]

-- | @c x^k@.
monomial :: (Eq a, Semiring a) => Word -> a -> Uni a
monomial k c = Uni (P.monomial k c)

-- | Whether the polynomial is zero.
isZero :: Uni a -> Bool
isZero (Uni p) = V.null (P.unPoly p)

-- | The degree; 'Nothing' for zero.
degree :: Uni a -> Maybe Word
degree (Uni p) = fst <$> P.leading p

-- | The degree, with zero's taken as zero: the univariate algorithms
-- compare degrees of non-zero polynomials, and a constant's is zero.
deg :: Uni a -> Int
deg = maybe 0 fromIntegral . degree

-- | The leading coefficient; zero for zero.
leadingCoefficient :: (Semiring a) => Uni a -> a
leadingCoefficient (Uni p) = maybe S.zero snd (P.leading p)

-- | The value at a point, by Horner's rule. @poly@'s 'P.eval' is the same,
-- but through it the modular GCD benchmarks, which evaluate at every
-- interpolation point, allocated up to 8% more.
--
-- >>> evaluate 2 (fromCoefficients [1, 0, 3 :: Integer])
-- 13
evaluate :: (Semiring a) => a -> Uni a -> a
evaluate x = foldr (\c acc -> c S.+ x S.* acc) S.zero . coefficients

-- | The formal derivative.
--
-- >>> coefficients (derivative (fromCoefficients [1, 2, 3 :: Integer]))
-- [2,6]
derivative :: (Eq a, Semiring a) => Uni a -> Uni a
derivative (Uni p) = forcing (P.deriv p)

-- | @s@ and @t@ with @s a + t b = gcd(a, b)@, the GCD monic, by the
-- extended Euclidean algorithm over a field.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> let (s, t) = extendedGcd (fromCoefficients [-1, 0, 1 :: Q]) (fromCoefficients [1, 1])
-- >>> map coefficients [s, t]
-- [[],[1 % 1]]
extendedGcd :: (Eq a, Field a) => Uni a -> Uni a -> (Uni a, Uni a)
extendedGcd a0 b0 = go a0 b0 S.one S.zero S.zero S.one
  where
    go r0 r1 s0 s1 t0 t1
      | isZero r1 =
          let c = E.quot S.one (leadingCoefficient r0)
           in (scale c s0, scale c t0)
      | otherwise =
          let (q, r2) = E.quotRem r0 r1
           in go r1 r2 s1 (s0 S.- q S.* s1) t1 (t0 S.- q S.* t1)

-- | The monic GCD over a field, by Euclid's algorithm; zero for two zeros.
-- 'extendedGcd' runs the same loop, carrying the cofactors this does not
-- build.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> coefficients (gcdMonic (fromCoefficients [-2, 0, 2 :: Q]) (fromCoefficients [3, 3]))
-- [1 % 1,1 % 1]
gcdMonic :: (Eq a, Field a) => Uni a -> Uni a -> Uni a
gcdMonic a b
  | isZero b = monic a
  | otherwise = gcdMonic b (E.rem a b)

-- | @f / gcd(f, f′)@ over a field of characteristic zero: the product of
-- @f@'s distinct irreducible factors. Not "Cassini.Poly.Factor"'s
-- @squarefree@, which is Yun's algorithm on a 'Cassini.Poly.Multi.Multi'
-- and returns each factor with its multiplicity. Zero for zero.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> coefficients (squarefreePart (fromCoefficients [1, 2, 1 :: Q]))
-- [1 % 1,1 % 1]
squarefreePart :: (Eq a, Field a) => Uni a -> Uni a
squarefreePart f
  | isZero f = f
  | otherwise = E.quot f (gcdMonic f (derivative f))

-- | @n / d@ over a field in lowest terms, @d@ non-zero: their GCD divided
-- out and @d@ made monic.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> let (n, d) = lowestTerms (fromCoefficients [-1, 0, 1 :: Q]) (fromCoefficients [2, 2])
-- >>> map coefficients [n, d]
-- [[(-1) % 2,1 % 2],[1 % 1]]
lowestTerms :: (Eq a, Field a) => Uni a -> Uni a -> (Uni a, Uni a)
lowestTerms n d =
  let g = gcdMonic n d
      n' = E.quot n g
      d' = E.quot d g
      c = leadingCoefficient d'
   in (dividedBy c n', dividedBy c d')

-- | Divided by its leading coefficient; zero stays zero.
monic :: (Eq a, Field a) => Uni a -> Uni a
monic p
  | isZero p = p
  | otherwise = dividedBy (leadingCoefficient p) p

-- | Every coefficient divided by @c@, non-zero. Not 'scale' by its inverse:
-- over rational functions each product would reduce larger operands.
dividedBy :: (Eq a, Field a) => a -> Uni a -> Uni a
dividedBy c = mapCoefficients (`E.quot` c)

-- | Every coefficient times @c@.
scale :: (Eq a, Semiring a) => a -> Uni a -> Uni a
scale c = mapCoefficients (S.times c)

-- | Apply a function to every coefficient; zeros it makes are dropped.
mapCoefficients :: (Eq b, Semiring b) => (a -> b) -> Uni a -> Uni b
mapCoefficients f = fromCoefficients . map f . coefficients

-- | Every coefficient divided exactly by a non-zero element known to divide
-- it ('divideExactly').
divideBy :: (Eq a, GcdDomain a) => a -> Uni a -> Uni a
divideBy d = mapCoefficients (`divideExactly` d)

-- | Pseudo-division (Geddes et al. §2.3): for @b ≠ 0@ of degree @n@ and @a@
-- of degree @m@, @(q, r)@ with @lc(b)^(m−n+1) a = q b + r@ and
-- @deg r < n@. When @m < n@ it is @(0, a)@, with no scaling.
--
-- >>> pseudoQuotRem (fromCoefficients [1, 0, 1 :: Integer]) (fromCoefficients [1, 2])
-- (fromCoefficients [-1,2],fromCoefficients [5])
pseudoQuotRem :: (Eq a, Ring a) => Uni a -> Uni a -> (Uni a, Uni a)
pseudoQuotRem a b = case (degree a, degree b) of
  (Just m, Just n) | m >= n -> go (m - n + 1) S.zero a
  _ -> (S.zero, a)
  where
    n0 = fromMaybe 0 (degree b)
    lb = leadingCoefficient b
    go e q r = case degree r of
      Just dr
        | dr >= n0 ->
            let c = leadingCoefficient r
             in go (e - 1 :: Word) (scale lb q `S.plus` monomial (dr - n0) c) (scale lb r `S.minus` shifted (dr - n0) c b)
      _ ->
        let f = lb S.^ e
         in (scale f q, scale f r)

-- | The pseudo-remainder, @prem(a, b) = lc(b)^(deg a - deg b + 1) rem(a, b)@:
-- 'pseudoQuotRem'\'s, without building the quotient.
--
-- One pass over @a@'s coefficients from the top, in O(deg a · deg b) ring
-- operations and O(deg a) space. Each step of the textbook loop
-- @r := lc(b) r - c x^k b@ changes only the @deg b@ coefficients below
-- the one it cancels; the factor @lc(b)@ it applies to all the others is
-- deferred. Each coefficient records the step it was last brought up to
-- date at, and catches up by a power of @lc(b)@ when it is next read. The
-- textbook loop copied and rescaled the whole remainder at every step, so
-- dividing by a linear @b@ was quadratic in @deg a@, and its lazy
-- coefficients held a chain of thunks per step: @1 + x^16384@ by @1 + x@
-- exhausted memory.
--
-- >>> coefficients (pseudoRemainder (fromCoefficients [1, 0, 0, 1 :: Integer]) (fromCoefficients [1, 2]))
-- [7]
pseudoRemainder :: (Eq a, Ring a) => Uni a -> Uni a -> Uni a
pseudoRemainder a@(Uni pa) b@(Uni pb) = case (degree a, degree b) of
  (Just m, Just n) | m >= n -> Uni (P.toPoly (onePass (fromIntegral m) (fromIntegral n)))
  _ -> a
  where
    lb = leadingCoefficient b
    bs = P.unPoly pb
    -- lc(b)^k, by squaring: k is 1 for a coefficient read at every step
    scaleBy k c
      | k == 0 = c
      | k == 1 = lb S.* c
      | otherwise = (lb S.^ k) S.* c
    onePass m n = runST $ do
      r <- V.thaw (P.unPoly pa)
      -- the step each coefficient was last brought up to date at
      stamp <- MU.replicate (m + 1) (0 :: Int)
      -- coefficient j as it stands after t steps
      let at t j = do
            s <- MU.read stamp j
            scaleBy (t - s) <$> MV.read r j
      forM_ [0 .. m - n] $ \t -> do
        let k = m - t
        -- the coefficient this step cancels
        q <- at t k
        -- a zero leaves every coefficient to the deferred factor alone
        -- b's coefficient i meets coefficient k - n + i, for i below deg b;
        -- the index is always in bounds, and !? keeps it total
        when (q /= S.zero) $ forM_ [k - n .. k - 1] $ \j ->
          for_ (bs V.!? (j - (k - n))) $ \bc -> do
            c <- at (t + 1) j
            MV.write r j $! c S.- q S.* bc
            MU.write stamp j (t + 1)
      -- the m - n + 1 steps applied to what is left, below deg b
      V.fromList <$> forM [0 .. n - 1] (at (m - n + 1))

-- | @p(x + s)@, by Horner's rule: a Taylor shift, not 'shifted'.
--
-- >>> coefficients (translate 1 (fromCoefficients [0, 0, 1 :: Integer]))
-- [1,2,1]
translate :: (Eq a, Ring a) => a -> Uni a -> Uni a
translate s p = foldr (\c acc -> constant c S.+ acc S.* linear) S.zero (coefficients p)
  where
    linear = fromCoefficients [s, S.one]

-- | @c x^k b@, by shifting and scaling @b@: a product with the dense
-- monomial would multiply its @k@ zeros too.
shifted :: (Eq a, Semiring a) => Word -> a -> Uni a -> Uni a
shifted k c (Uni b) = forcing (P.scale k c b)
