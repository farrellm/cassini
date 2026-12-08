-- | Gosper's algorithm (DESIGN.md §6.3, §8.5): one row per step that has
-- had a cost worth guarding, over ℚ and over rational functions of
-- parameters. Each input is a case 'Test.Cassini.Summation' checks the
-- answer of, built here by polynomial arithmetic rather than parsed, since
-- the benchmark suite has no kernel.
module Bench.Summation (benchmarks) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Summation.Field (SummationField (..))
import Cassini.Summation.Gosper (gosper)
import Data.Semiring qualified as S
import Test.Tasty.Bench (Benchmark, bench, bgroup, env, nf)

benchmarks :: Benchmark
benchmarks =
  bgroup
    "Summation"
    [ bgroup
        "Gosper over ℚ"
        [ -- Step 3: Case 2b with candidates 0 and 299, x a constant
          env (pure (q [1, 1], q [301, 1])) $ \r ->
            bench "Σ 1/((k + 1)⋯(k + 300))" (nf (uncurry gosper) r),
          -- Step 3: Case 2b with (B − A)/λ about 40, x of degree 3
          env (pure wideGap) $ \r ->
            bench "wide gap, K = 40" (nf (uncurry gosper) r)
        ],
      -- Step 2: the resultant has degree 324
      env (pure (nineQuadratics, Uni.translate (-7) nineQuadratics)) $ \fg ->
        bench "dispersion over ℚ, nine quadratics shifted by 7" (nf (uncurry (dispersionSet @Q)) fg),
      bgroup
        "Gosper over ℚ(v)"
        [ env (pure giambrunoRegev) $ \r ->
            bench "Giambruno and Regev's sum over ℚ(n)" (nf (uncurry gosper) r),
          env (pure parametric) $ \r ->
            bench "two factors each over ℚ(a)" (nf (uncurry gosper) r),
          env (pure gosperOut17) $ \r ->
            bench "Gosper's sum over ℚ(b, c, d, e)" (nf (uncurry gosper) r),
          env (pure twoParameters) $ \r ->
            bench "two factors in P over ℚ(a, b)" (nf (uncurry gosper) r)
        ]
    ]

-- * Over ℚ

q :: [Rational] -> Uni Q
q = Uni.fromCoefficients . map Q

-- | @ρ = (n + 1)/(n + 41)@ and @R = (n + 1)(2n + 3)(n − 2)@, as
-- 'Test.Cassini.Summation''s @genWideGap@ builds them.
wideGap :: (Uni Q, Uni Q)
wideGap = summable (q [1, 1]) (q [41, 1]) (S.product [q [1, 1], q [3, 2], q [-2, 1]])

-- | Nine irreducible quadratics, @n² + j n + j² + 3j + 1@.
nineQuadratics :: Uni Q
nineQuadratics = S.product [q [fromInteger (j * j + 3 * j + 1), fromInteger j, 1] | j <- [1 .. 9]]

-- * Over ℚ(v)

type F = Frac Text

-- | A polynomial in the summation variable with coefficients in ℚ(v).
type UF = Uni F

-- | The summation variable.
var :: UF
var = Uni.monomial 1 S.one

-- | A parameter, as a constant in the summation variable.
param :: Text -> UF
param = Uni.constant . Frac.variable

-- | A rational number, as a constant.
num :: Rational -> UF
num = Uni.constant . Frac.fromPolynomial . Multi.constant . Q

pow :: UF -> Word -> UF
pow = (S.^)

-- | Giambruno and Regev's sum, in @i@ over ℚ(n).
giambrunoRegev :: (UF, UF)
giambrunoRegev =
  let i = var
      n = param "n"
      p j = pow n 3 S.- num 2 S.* j S.* pow n 2 S.- num 3 S.* pow n 2 S.+ pow j 2 S.* n S.+ j S.* n S.- num 4 S.* n S.+ pow j 2 S.+ num 5 S.* j S.+ num 6
      top = S.negate (n S.- i S.- num 5) S.* p (i S.+ S.one) S.* (num 2 S.* n S.- i S.- num 3) S.* (i S.+ num 2) S.* (num 2 S.* n S.- i S.- num 2)
      bottom = (n S.- i S.- num 4) S.* p i S.* (i S.+ S.one) S.* (i S.+ num 4) S.* (num 2 S.* n S.- i S.- num 3)
   in (top, bottom)

-- | Summable by construction, with two linear factors in each of @P@, @D@
-- and @R@, where the ℚ(a) property draws at most one.
parametric :: (UF, UF)
parametric =
  let n = var
      a = param "a"
   in summable
        ((n S.+ a) S.* (num 2 S.* n S.+ S.one))
        ((n S.+ a S.+ num (3 / 2)) S.* (n S.- S.one))
        ((n S.- a) S.* (n S.+ num 2))

-- | Gosper's sum, PWZ §5.5 Out[17]:
-- @(b n² + c n + d)/(b (n + 1)² + c (n + 1) + e)@. Its GCDs are small, and
-- 'Frac' takes them by the subresultant PRS (§5.3).
gosperOut17 :: (UF, UF)
gosperOut17 =
  let n = var
      quad m k = param "b" S.* pow m 2 S.+ param "c" S.* m S.+ param k
   in (quad n "d", quad (n S.+ S.one) "e")

-- | Summable by construction over ℚ(a, b), with two linear factors in @P@
-- and one in each of @D@ and @R@. Its GCDs are large enough that 'Frac'
-- takes them by Zippel's rung (§5.3): by the subresultant PRS it took over
-- 120 s.
twoParameters :: (UF, UF)
twoParameters =
  let n = var
      a = param "a"
      b = param "b"
   in summable
        ((n S.+ a) S.* (num 2 S.* n S.+ b))
        (n S.+ a S.+ b)
        (n S.- a)

-- | The ratio @P(n) S(n+1) / (D(n+1) S(n))@ with @S = P R(n+1) − D R(n)@,
-- whose antidifference is @T(n)@ with @T(n+1)/T(n) = P R(n+1)/(D R(n))@;
-- every input here has a non-zero @S@.
summable :: (SummationField k) => Uni k -> Uni k -> Uni k -> (Uni k, Uni k)
summable p d r =
  let s = p S.* Uni.translate S.one r S.- d S.* r
   in (p S.* Uni.translate S.one s, Uni.translate S.one d S.* s)
