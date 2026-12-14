-- | A sum over the roots of a polynomial over ℚ, @Σ_{R(α) = 0} F(α)@ with
-- each root counted with its multiplicity, for @F@ a rational function of
-- the root over a field @K@ ⊇ ℚ: the trace of @F@ from @K[t]/(R)@ to @K@.
--
-- Source: @references/papers/textbooks/bronstein2005_*.pdf@ §2.5, where a
-- logarithmic part @Σ_{R(α) = 0} α log S(α, x)@ is a sum over roots, and
-- Newton's identities for the power sums. @F = N/D@ is written as one
-- polynomial in @t@ by inverting @D@ modulo @R@, which needs @D@ prime to
-- @R@: every term of the sum defined. The characteristic polynomial of
-- multiplication by @t@ on @K[t]/(R)@ is @R@ made monic, so the trace of
-- @tʲ@ is the power sum @pⱼ@ of @R@'s roots. No algebraic number is built.
module Cassini.Poly.Trace (rootSum, powerSums) where

import Cassini.Algebra.Rational (Q)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- | @Σ_{R(α) = 0} N(α)/D(α)@, given @R@ over ℚ of degree at least 1, a
-- map of ℚ into @K@, and @N@ and @D@ over @K@; 'Nothing' when @D@ is not
-- prime to @R@, so that some term is undefined.
rootSum :: (Eq k, Field k) => (Q -> k) -> Uni Q -> Uni k -> Uni k -> Maybe k
rootSum embed r n d
  | Uni.deg r < 1 = Nothing
  | otherwise = do
      let rK = Uni.mapCoefficients embed r
          dR = E.rem d rK
          inverse = fst (Uni.extendedGcd dR rK)
      -- extendedGcd's GCD is monic, so 1 exactly when D is prime to R
      guard (E.rem (inverse S.* dR) rK == S.one)
      let e = E.rem (n S.* inverse) rK
      pure (foldl' (S.+) S.zero [c S.* embed p | (c, p) <- zip (Uni.coefficients e) (powerSums r)])

-- | The power sums @p₀, p₁, …, p_(n−1)@ of the roots of a polynomial of
-- degree @n@, with multiplicity, by Newton's identities.
powerSums :: Uni Q -> [Q]
powerSums q0 =
  let q = Uni.monic q0
      n = Uni.deg q
      -- a(n − i), the coefficient i below the leading one
      below i = Uni.coefficient (fromIntegral (n - i)) q
      go ps k
        | k >= n = ps
        | otherwise =
            let pk = negate (fromIntegral k * below k + sum [below i * p | (i, p) <- zip [1 .. k - 1] (reverse (drop 1 ps))])
             in go (ps <> [pk]) (k + 1)
   in go [fromIntegral n] 1
