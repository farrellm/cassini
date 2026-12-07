-- | Integer roots and the dispersion set of univariate polynomials: the
-- shifts @h ∈ ℕ@ at which @f(n)@ and @g(n+h)@ share a factor (DESIGN.md
-- §6.3, Step 2 of Gosper's algorithm).
--
-- Source: @references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf@
-- §5.3: the shifts as the non-negative integer roots of
-- @Resultantₙ(f(n), g(n+h))@, and over ℚ, at the section's end, from the
-- irreducible factors of @f@ and @g@ instead.
--
-- Over ℚ the factors are the fast way: the resultant has degree
-- @deg f · deg g@, and finding its integer roots factors it. The resultant
-- is here for a field with no factorizer, which supplies its own integer
-- roots.
module Cassini.Poly.Dispersion
  ( integerRoots,
    dispersion,
    resultantShifts,
  )
where

import Cassini.Algebra.Class (UnitNormal)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.Factor (factorUni)
import Cassini.Poly.Resultant (resultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (Field)
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients)

-- | The distinct integer roots of a non-zero polynomial over ℚ, ascending:
-- its linear factors over ℤ with a root in ℤ.
--
-- >>> integerRoots (fromCoefficients [6, -5, 1])
-- [2,3]
integerRoots :: Uni Q -> [Integer]
integerRoots p =
  sortNub [r | f <- factorsOverZ p, [b, a] <- [Uni.coefficients f], (r, 0) <- [negate b `divMod` a]]

-- | The dispersion set over ℚ: the @h ∈ ℕ@ at which @f(n)@ and @g(n+h)@
-- share a factor, ascending, for @f@ and @g@ non-zero. From the factors of
-- @f@ and @g@ over ℤ, not their resultant: an irreducible @u@ of degree @m@
-- is @v(n+h)@ only if their leading coefficients agree and
-- @h = (u_{m−1} − v_{m−1})/(m v_m)@, which leaves one shift to check per
-- pair. Over ℤ, primitive with positive leading coefficients, the two are
-- then equal.
--
-- >>> dispersion (fromCoefficients [0, 1]) (fromCoefficients [-3, 0, 1])
-- []
--
-- >>> dispersion (fromCoefficients [2, 3, 1]) (fromCoefficients [-2, 1])
-- [3,4]
dispersion :: Uni Q -> Uni Q -> [Integer]
dispersion f g =
  let fs = factorsOverZ f
      gs = factorsOverZ g
   in sortNub [h | u <- fs, v <- gs, Just h <- [shiftBetween u v]]
  where
    shiftBetween u v = do
      m <- Uni.degree u
      guard (m > 0 && Uni.degree v == Just m && Uni.leadingCoefficient u == Uni.leadingCoefficient v)
      let (h, r) = (Uni.coefficient (m - 1) u - Uni.coefficient (m - 1) v) `divMod` (toInteger m * Uni.leadingCoefficient v)
      guard (r == 0 && h >= 0 && Uni.translate h v == u)
      pure h

-- | The irreducible factors over ℤ, without multiplicities, of the
-- polynomial with the same roots: scaled by the LCM of the denominators.
factorsOverZ :: Uni Q -> [Uni Integer]
factorsOverZ p =
  let cs = Uni.coefficients p
      d = foldl' lcm 1 [denominator c | Q c <- cs]
   in map fst (snd (factorUni (Uni.fromCoefficients [numerator (c * fromInteger d) | Q c <- cs])))

-- | The dispersion set as §5.3 gives it, over any field given its integer
-- roots: the non-negative integer roots of @Resultantₙ(f(n), g(n+h))@,
-- ascending, with @f@ and @g@ replaced by their squarefree parts, which have
-- the same irreducible factors. Empty when either is constant.
--
-- >>> resultantShifts integerRoots (fromCoefficients [2, 3, 1]) (fromCoefficients [-2, 1])
-- [3,4]
resultantShifts :: (Eq k, Field k, UnitNormal k) => (Uni k -> [Integer]) -> Uni k -> Uni k -> [Integer]
resultantShifts roots f g
  | Uni.degree f == Just 0 || Uni.degree g == Just 0 = []
  | otherwise =
      let overH = Uni.mapCoefficients Uni.constant
          h = Uni.monomial 1 S.one
          r = resultant (overH (Uni.squarefreePart f)) (Uni.translate h (overH (Uni.squarefreePart g)))
       in filter (>= 0) (roots r)
