-- | The integration of rational functions over ℚ (DESIGN.md §6.2 tier 2,
-- §8.5): Hermite reduction on a repeated denominator, and the
-- Lazard–Rioboo–Trager algorithm on squarefree ones, where the subresultant
-- PRS over ℚ[t] is the cost. Built by polynomial arithmetic rather than
-- parsed, since the benchmark suite has no kernel; 'Test.Cassini.Integrate'
-- checks the answer of the same integrands, by name or by its property
-- that the derivative of every antiderivative is the integrand.
module Bench.Integrate (benchmarks) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Integrate.Rational (integrateRational)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Semiring qualified as S
import Test.Tasty.Bench (Benchmark, bench, bgroup, env, nf)

benchmarks :: Benchmark
benchmarks =
  bgroup
    "Integrate"
    [ -- Bronstein's Example 2.5.1: one logarithmic sum of degree 2, each
      -- residue taken at three zeros
      env (pure (q [6, 0, -3, 0, 1], q [4, 0, 5, 0, -5, 0, 1])) $ \r ->
        bench "Bronstein 2.5.1, (x⁴ − 3x² + 6)/(x⁶ − 5x⁴ + 5x² + 4)" (nf (uncurry integrateRational) r),
      -- a resultant of degree 8 in t, and a PRS that skips degrees
      env (pure (q [1], q [1, 0, 0, 0, 0, 0, 0, 0, 1])) $ \r ->
        bench "1/(x⁸ + 1)" (nf (uncurry integrateRational) r),
      -- a dense squarefree denominator of degree 10
      env (pure (q [0, 0, 1], q [1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1])) $ \r ->
        bench "x²/(x¹⁰ + x³ − x + 1)" (nf (uncurry integrateRational) r),
      -- Hermite reduction over five deflations
      env (pure (q [1], q [1, 0, 1] S.^ (6 :: Word))) $ \r ->
        bench "1/(x² + 1)⁶" (nf (uncurry integrateRational) r)
    ]

q :: [Rational] -> Uni Q
q = Uni.fromCoefficients . map Q
