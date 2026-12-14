-- | @D ∘ ∫ ≡ id@, exactly, for "Cassini.Integrate.Rational"'s answers:
-- §7.3's @Integrate@ row, which @cassini-test@ runs over generated rational
-- functions and the Rubi suite's rational integrands (DESIGN.md §7.8).
--
-- The rational part is differentiated as a quotient. A logarithmic term
-- @Σ_{R(α) = 0} α log S(α, x)@ differentiates to the sum over the roots of
-- @R@ of @α S_x(α, x)/S(α, x)@, which is the trace from ℚ(x)[t]/(R) to
-- ℚ(x) of @t S_x/S@ ("Cassini.Poly.Trace"). No algebraic number is built.
module Test.Integrate
  ( F,
    derivativeOf,
    frac,
    rationalOf,
  )
where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Builtins.Polynomial.RationalTerm (toUniQ)
import Cassini.Core.Expr (Expr)
import Cassini.Integrate.Rational (Result (..))
import Cassini.Poly.Convert (rationalVariables, toRationalFunction)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Trace (rootSum)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Semiring qualified as S

-- | ℚ(x).
type F = Frac Char

-- | The derivative of an antiderivative, in ℚ(x).
derivativeOf :: Result -> F
derivativeOf r =
  let (n, d) = r.rationalPart
      rational = Frac.fraction (inX (Uni.derivative n S.* d S.- n S.* Uni.derivative d)) (inX (d S.* d))
   in foldl' (S.+) rational (map logDerivative r.logPart)

-- | @Σ_{R(α) = 0} α S_x(α, x)/S(α, x)@, as the trace of @t S_x/S@ from
-- ℚ(x)[t]/(R) to ℚ(x). @S@ is prime to @R@ by Lazard–Rioboo–Trager's
-- construction, so the trace is defined; a 'Nothing' would be that
-- construction's bug, and is 0 here, which the check then fails.
logDerivative :: (Uni Q, Uni (Uni Q)) -> F
logDerivative (q, s) =
  let -- S and S_x as polynomials in t over ℚ(x)
      inT p = foldl' (S.+) S.zero [Uni.scale (xF S.^ k) (Uni.mapCoefficients constantF c) | (k, c) <- zip [0 :: Word ..] (Uni.coefficients p)]
   in fromMaybe S.zero (rootSum constantF q (Uni.monomial 1 S.one S.* inT (Uni.derivative s)) (inT s))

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
  (,) <$> toUniQ x n <*> toUniQ x d
