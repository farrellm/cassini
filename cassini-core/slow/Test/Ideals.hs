-- | Gröbner bases at size (DESIGN.md §6.1, §8.5): a small fixed set of
-- ideals, each basis checked by Buchberger's criterion and against WL
-- 15.0.1's number of elements and greatest total degree, under the suite's
-- timeout. Double-exponential worst cases are why the set is small and the
-- timeout is there: katsura-5 in lex and cyclic-7 in degrevlex each ran
-- past it, and are left to F4. Each case prints its time, which §8.5
-- records, and which F4 is to be compared with.
module Test.Ideals (tests) where

import Cassini.Algebra.Rational (Q)
import Cassini.Groebner (groebnerBasis, isGroebnerBasis, reduce)
import Cassini.Poly.Multi (GRevLex, Lex, MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Data.Semiring qualified as S
import GHC.Clock (getMonotonicTime)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, testCaseSteps, (@?=))
import Text.Printf (printf)

tests :: TestTree
tests =
  testGroup
    "Gröbner bases (§6.1, §8.5)"
    [ ideal (Proxy @GRevLex) "cyclic-4, degrevlex" "abcd" cyclic4 (7, 6),
      ideal (Proxy @Lex) "cyclic-4, lex" "abcd" cyclic4 (6, 8),
      ideal (Proxy @Lex) "katsura-3, lex" "abcd" katsura3 (4, 8),
      ideal (Proxy @GRevLex) "katsura-4, degrevlex" "abcde" katsura4 (13, 5),
      ideal (Proxy @Lex) "Cohen's Example 8.47, lex" "xy" cohen847 (2, 8),
      ideal (Proxy @GRevLex) "cyclic-5, degrevlex" "abcde" cyclic5 (20, 8),
      ideal (Proxy @Lex) "cyclic-5, lex" "abcde" cyclic5 (11, 15),
      ideal (Proxy @Lex) "katsura-4, lex" "abcde" katsura4 (5, 16),
      ideal (Proxy @GRevLex) "katsura-5, degrevlex" "abcdef" (katsura "abcdef") (22, 6),
      ideal (Proxy @GRevLex) "katsura-6, degrevlex" "abcdefg" (katsura "abcdefg") (41, 7),
      ideal (Proxy @GRevLex) "cyclic-6, degrevlex" "abcdef" (cyclic "abcdef") (45, 9)
    ]

-- | The reduced basis, which satisfies Buchberger's criterion, in which
-- every input reduces to 0, and which has WL 15.0.1's number of elements
-- and greatest total degree.
ideal :: forall ord. (MonomialOrder ord) => Proxy ord -> String -> [Char] -> (forall o. (MonomialOrder o) => [Multi Char o Q]) -> (Int, Word) -> TestTree
ideal _ name vs fs (size, degree) = testCaseSteps name $ \step -> do
  let layout = Multi.vars vs
  (g, t) <- timed (groebnerBasis layout (fs @ord))
  step (printf "%.3f s" t)
  (length g, foldl' max 0 (map totalDegree g)) @?= (size, degree)
  assertBool "every S-polynomial reduces to 0" (isGroebnerBasis layout g)
  assertBool "every input reduces to 0" (all (\f -> Multi.isZero (reduce layout f g)) (fs @ord))

-- | The value, forced, and the seconds it took.
timed :: (NFData a) => a -> IO (a, Double)
timed x = do
  t0 <- getMonotonicTime
  y <- evaluateNF x
  t1 <- getMonotonicTime
  pure (y, t1 - t0)

totalDegree :: Multi Char ord Q -> Word
totalDegree p = foldl' max 0 [sum (map snd ps) | (ps, _) <- Multi.toTerms p]

-- | A polynomial from its terms.
poly :: (MonomialOrder ord) => [([(Char, Word)], Q)] -> Multi Char ord Q
poly = Multi.fromTerms

v :: Char -> Multi Char ord Q
v = Multi.variable

-- | The cyclic n-roots problem: the elementary symmetric sums of n
-- variables taken cyclically, and their product minus 1.
cyclic :: (MonomialOrder ord) => [Char] -> [Multi Char ord Q]
cyclic xs =
  [ foldl' (S.+) S.zero [S.product (take k (drop i (cycle (map v xs)))) | i <- [0 .. n - 1]]
  | k <- [1 .. n - 1]
  ]
    <> [S.product (map v xs) S.- S.one]
  where
    n = length xs

cyclic4, cyclic5 :: (MonomialOrder ord) => [Multi Char ord Q]
cyclic4 = cyclic "abcd"
cyclic5 = cyclic "abcde"

-- | The Katsura system in n + 1 variables @u₀ … uₙ@, @u₋ᵢ = uᵢ@ and
-- @uᵢ = 0@ past @n@: @Σ u_l u_{m−l} = u_m@ for @m < n@, and
-- @Σ u_l = 1@ over @−n … n@.
katsura :: (MonomialOrder ord) => [Char] -> [Multi Char ord Q]
katsura xs =
  [ foldl' (S.+) S.zero [u l S.* u (m - l) | l <- [negate n .. n]] S.- u m
  | m <- [0 .. n - 1]
  ]
    <> [foldl' (S.+) S.zero [u l | l <- [negate n .. n]] S.- S.one]
  where
    n = length xs - 1
    u i = case drop (abs i) xs of
      x : _ | abs i <= n -> v x
      _ -> S.zero

katsura3, katsura4 :: (MonomialOrder ord) => [Multi Char ord Q]
katsura3 = katsura "abcd"
katsura4 = katsura "abcde"

-- | @<2 x³ y + 3 x² + 6, 5 x² + x + 3 y² + y + 1>@, whose basis
-- @references/papers/textbooks/cohen2003_*.pdf@ Example 8.47 shows growing
-- to coefficients of nine digits.
cohen847 :: (MonomialOrder ord) => [Multi Char ord Q]
cohen847 =
  [ poly [([('x', 3), ('y', 1)], 2), ([('x', 2)], 3), ([], 6)],
    poly [([('x', 2)], 5), ([('x', 1)], 1), ([('y', 2)], 3), ([('y', 1)], 1), ([], 1)]
  ]
