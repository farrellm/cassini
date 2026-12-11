-- | @D ∘ ∫ ≡ id@, exactly, for "Cassini.Integrate.Rational"'s answers: §7.3's
-- @Integrate@ row, which @cassini-test@ runs over generated rational
-- functions, and the check @cassini-corpus@ and @cassini-slow@ apply to an
-- answer holding a @RootSum@ (DESIGN.md §7.8), which 'Cassini.Zero.isZero'
-- cannot see through.
--
-- The rational part is differentiated as a quotient. A logarithmic term
-- @Σ_{R(α) = 0} α log S(α, x)@ differentiates to the sum over the roots of
-- @R@ of @α S_x(α, x)/S(α, x)@, which is the trace from ℚ(x)[t]/(R) to
-- ℚ(x) of @t S_x/S@: @S@ is inverted modulo @R@ over ℚ(x), the product
-- reduced, and the trace of each power @tʲ@ is the power sum @pⱼ@ of
-- @R@'s roots, by Newton's identities. No algebraic number is built.
module Test.Integrate
  ( F,
    derivativeOf,
    frac,
    rationalOf,
    differentiatesBackExactly,
  )
where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr)
import Cassini.Integrate.Rational (Result (..), integrateRational)
import Cassini.Poly.Convert (rationalVariables, toRationalFunction)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- | ℚ(x).
type F = Frac Char

-- | The derivative of an antiderivative, in ℚ(x).
derivativeOf :: Result -> F
derivativeOf r =
  let (n, d) = r.rationalPart
      rational = Frac.fraction (inX (Uni.derivative n S.* d S.- n S.* Uni.derivative d)) (inX (d S.* d))
   in foldl' (S.+) rational (map logDerivative r.logPart)

-- | Whether 'integrateRational' of a numerator and denominator
-- differentiates back to their quotient.
differentiatesBackExactly :: (Uni Q, Uni Q) -> Bool
differentiatesBackExactly nd = derivativeOf (uncurry integrateRational nd) == frac nd

-- | @Σ_{R(α) = 0} α S_x(α, x)/S(α, x)@, as the trace of @t S_x/S@ from
-- ℚ(x)[t]/(R) to ℚ(x).
logDerivative :: (Uni Q, Uni (Uni Q)) -> F
logDerivative (q, s) =
  let qT = Uni.mapCoefficients constantF q
      -- S and S_x as polynomials in t over ℚ(x)
      inT p = foldl' (S.+) S.zero [Uni.scale (xF S.^ k) (Uni.mapCoefficients constantF c) | (k, c) <- zip [0 :: Word ..] (Uni.coefficients p)]
      sT = inT s
      sxT = inT (Uni.derivative s)
      inverse = fst (Uni.extendedGcd (E.rem sT qT) qT)
      e = E.rem (Uni.monomial 1 S.one S.* sxT S.* inverse) qT
   in foldl' (S.+) S.zero [c S.* constantF p | (c, p) <- zip (Uni.coefficients e) (powerSums q)]

-- | The power sums @p₀, p₁, …, p_(n−1)@ of the roots of a polynomial of
-- degree @n@, by Newton's identities.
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

-- | A rational as an element of ℚ(x).
constantF :: Q -> F
constantF c = Frac.fromPolynomial (Multi.constant c)

-- | @x@.
xF :: F
xF = Frac.variable 'x'

-- | A polynomial in @x@ over ℚ as a polynomial of 'Multi'.
inX :: Uni Q -> Multi.Multi Char Lex Q
inX = Multi.fromRecursive 'x' . Uni.mapCoefficients Multi.constant

-- | A numerator and denominator as an element of ℚ(x).
frac :: (Uni Q, Uni Q) -> F
frac (n, d) = Frac.fraction (inX n) (inX d)

-- | An expression as a rational function of @x@ alone over ℚ, or of no
-- variable at all.
rationalOf :: Expr -> Expr -> Maybe (Uni Q, Uni Q)
rationalOf x f = do
  let vs = rationalVariables f
  guard (varList vs `elem` [[], [x]])
  (n, d) <- toRationalFunction @Lex vs f
  let toUni p = Uni.fromCoefficients <$> traverse Multi.constantValue (Uni.coefficients (Multi.asRecursive x p))
  (,) <$> toUni n <*> toUni d
