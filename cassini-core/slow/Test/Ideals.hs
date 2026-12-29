-- | Gröbner bases at size (DESIGN.md §6.1, §8.5): a small fixed set of
-- ideals, each basis checked by Buchberger's criterion and against WL
-- 15.0.1's number of elements and greatest total degree, under the suite's
-- timeout. Double-exponential worst cases are why the set is small and the
-- timeout is there: cyclic-7 in degrevlex ran past it, and is left to F4. In
-- lex, katsura-5 did too; it and cyclic-6 are found by conversion from
-- degrevlex ('converted'). Each case prints its time, which §8.5
-- records, and which F4 is to be compared with.
module Test.Ideals (tests) where

import Cassini.Algebra.Rational (Q)
import Cassini.Groebner (groebnerBasis, isGroebnerBasis, reduce)
import Cassini.Groebner.Convert (convertBasis)
import Cassini.Poly.Multi (GRevLex, Lex, MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import GHC.Clock (getMonotonicTime)
import Test.Inputs (cyclic, katsura)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCaseSteps, (@?=))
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
      ideal (Proxy @GRevLex) "cyclic-6, degrevlex" "abcdef" (cyclic "abcdef") (45, 9),
      converted "katsura-5, lex by conversion" "abcdef" (katsura "abcdef") (6, 32) 32,
      converted "cyclic-6, lex by conversion" "abcdef" (cyclic "abcdef") (17, 48) 156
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

-- | The reduced basis in lex, converted from degrevlex. Buchberger's
-- criterion is out of reach on its coefficients, so it is checked by its
-- definition: every element is in the ideal, and its leading monomials leave
-- as many monomials undivided as the quotient's dimension, so they generate
-- all the ideal's. The number of elements, the greatest total degree and
-- the dimension are Singular 4.4.1's, by its own @fglm@.
converted :: String -> [Char] -> (forall o. (MonomialOrder o) => [Multi Char o Q]) -> (Int, Word) -> Int -> TestTree
converted name vs fs (size, degree) dimension = testCaseSteps name $ \step -> do
  let layout = Multi.vars vs
  (g, t) <- timed (groebnerBasis layout (fs @GRevLex))
  (h, u) <- timed (convertBasis dimension layout g :: Maybe [Multi Char Lex Q])
  step (printf "%.3f s, and %.3f s to convert" t u)
  basis <- maybe (assertFailure "not converted") pure h
  (length basis, foldl' max 0 (map totalDegree basis)) @?= (size, degree)
  assertBool "every element is in the ideal" (all (\p -> Multi.isZero (reduce layout (Multi.fromTerms (Multi.toTerms p)) g)) basis)
  undivided layout basis @?= dimension

-- | The number of monomials that no leading monomial of the basis divides,
-- for an ideal of dimension zero.
undivided :: Multi.Vars Char -> [Multi Char Lex Q] -> Int
undivided layout basis = go (map Multi.exponents leads) (length (Multi.varList layout))
  where
    leads = mapMaybe (fmap fst . Multi.leadingTerm . Multi.withVars layout) basis
    -- by the first variable's exponent: the leading monomials it admits,
    -- less that variable
    go ms n
      | any (all (== 0)) ms = 0
      | n == 0 = 1
      | otherwise = sum (takeWhile (> 0) [go [es | e : es <- ms, e <= i] (n - 1) | i <- [0 ..]])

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

cyclic4, cyclic5 :: (MonomialOrder ord) => [Multi Char ord Q]
cyclic4 = cyclic "abcd"
cyclic5 = cyclic "abcde"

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
