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
module Cassini.Poly.Uni
  ( Uni,
    fromCoefficients,
    coefficients,
    fromVPoly,
    toVPoly,
    constant,
    monomial,
    isZero,
    degree,
    leadingCoefficient,
    coefficient,
    scale,
    mapCoefficients,
    derivative,
    evaluateAt,
    pseudoQuotRem,
    pseudoRemainder,
    exactQuotient,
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

deriving newtype instance (Eq a, Semiring a) => Semiring (Uni a)

deriving newtype instance (Eq a, Ring a) => Ring (Uni a)

-- | @poly@'s GCD, the reference §8.5 measures the ladder against. The
-- ladder itself is "Cassini.Poly.GCD".
deriving newtype instance (Eq a, Ring a, GcdDomain a) => GcdDomain (Uni a)

deriving newtype instance (Eq a, Field a) => Euclidean (Uni a)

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
fromCoefficients = Uni . P.toPoly . V.fromList

-- | The coefficients, lowest degree first, with no trailing zeros.
coefficients :: Uni a -> [a]
coefficients (Uni p) = V.toList (P.unPoly p)

-- | From @poly@'s representation.
fromVPoly :: VPoly a -> Uni a
fromVPoly = Uni

-- | To @poly@'s representation, for the benchmark's reference operations.
toVPoly :: Uni a -> VPoly a
toVPoly (Uni p) = p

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

-- | The leading coefficient; zero for zero.
leadingCoefficient :: (Semiring a) => Uni a -> a
leadingCoefficient (Uni p) = maybe S.zero snd (P.leading p)

-- | The coefficient of @x^k@.
coefficient :: (Semiring a) => Word -> Uni a -> a
coefficient k (Uni p) = fromMaybe S.zero (P.unPoly p V.!? fromIntegral k)

-- | Every coefficient times @c@.
scale :: (Eq a, Semiring a) => a -> Uni a -> Uni a
scale c = mapCoefficients (S.times c)

-- | Apply a function to every coefficient; zeros it makes are dropped.
mapCoefficients :: (Eq b, Semiring b) => (a -> b) -> Uni a -> Uni b
mapCoefficients f = fromCoefficients . map f . coefficients

-- | The derivative.
--
-- >>> coefficients (derivative (fromCoefficients [1, 2, 3 :: Integer]))
-- [2,6]
derivative :: (Eq a, Semiring a) => Uni a -> Uni a
derivative (Uni p) = Uni (P.deriv p)

-- | The value at a point, by Horner's rule.
evaluateAt :: (Semiring a) => a -> Uni a -> a
evaluateAt x = foldr (\c acc -> c `S.plus` (x `S.times` acc)) S.zero . coefficients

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
        when (q /= S.zero) $ forM_ [k - n .. k - 1] $ \j -> do
          c <- at (t + 1) j
          MV.write r j $! c S.- q S.* (bs V.! (j - (k - n)))
          MU.write stamp j (t + 1)
      -- the m - n + 1 steps applied to what is left, below deg b
      V.fromList <$> forM [0 .. n - 1] (at (m - n + 1))

-- | @c x^k b@, by shifting and scaling @b@: a product with the dense
-- monomial would multiply its @k@ zeros too.
shifted :: (Eq a, Semiring a) => Word -> a -> Uni a -> Uni a
shifted k c (Uni b) = Uni (P.scale k c b)

-- | @a / b@ when @b@ divides @a@ exactly; 'Nothing' otherwise, and for
-- @b = 0@.
--
-- >>> exactQuotient (fromCoefficients [-1, 0, 1 :: Integer]) (fromCoefficients [1, 1])
-- Just (fromCoefficients [-1,1])
exactQuotient :: (Eq a, Ring a, GcdDomain a) => Uni a -> Uni a -> Maybe (Uni a)
exactQuotient a b
  | isZero b = Nothing
  | isZero a = Just S.zero
  | otherwise = go S.zero a
  where
    n = fromMaybe 0 (degree b)
    lb = leadingCoefficient b
    go q r = case degree r of
      Nothing -> Just q
      Just dr
        | dr < n -> Nothing
        | otherwise -> do
            c <- E.divide (leadingCoefficient r) lb
            let r' = r `S.minus` shifted (dr - n) c b
            -- a division that does not lower the degree is not exact
            guard (maybe True (< dr) (degree r'))
            go (q `S.plus` monomial (dr - n) c) r'
