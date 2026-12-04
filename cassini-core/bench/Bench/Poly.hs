{-# LANGUAGE PatternSynonyms #-}

-- | The polynomial benchmarks (DESIGN.md §8.5): GCD across the ladder's
-- five rungs and multiplication, measured against @poly@'s own operations as
-- the reference, so that "our GCD is slow" can be told apart from
-- "polynomial GCD is slow".
--
-- Each univariate pair has a common factor of a third of its degree, so the
-- PRS runs to a non-trivial GCD. Rung 1, the Euclidean PRS, grows its
-- coefficients exponentially, and runs only at the smallest size. The
-- multivariate pairs run over the recursive view (§5.2), the modular rungs
-- 4 and 5 over ℤ only, since over ℚ they clear denominators and run the
-- same. The sizes run past the point where the modular rungs overtake the
-- subresultant one, which §8.5 records.
module Bench.Poly (benchmarks) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr, apply, mkSymbol, pattern Int_)
import Cassini.Core.Symbol (globalSymbol, sPlus, sPower, sTimes)
import Cassini.Poly.Convert (toPolynomial)
import Cassini.Poly.GCD (Rung (..), gcdUni, gcdWith)
import Cassini.Poly.Multi (Lex, Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Simplify.Rational (algebraicExpand)
import Data.Euclidean qualified as E
import Data.Semiring qualified as S
import Data.Text qualified as T
import Test.Tasty.Bench (Benchmark, bench, bgroup, nf)

benchmarks :: Benchmark
benchmarks =
  bgroup
    "Poly"
    [ bgroup
        "gcd ℤ[x]"
        [ bgroup
            ("degree " <> show n)
            ( [bench (show r) (nf (uncurry (gcdUni r)) (pair n)) | r <- rungsAt n]
                <> [bench "poly" (nf (uncurry E.gcd) (pair n))]
            )
        | n <- [6, 12, 24, 48, 96]
        ],
      bgroup
        "multiply ℤ[x]"
        [ bgroup
            ("degree " <> show n)
            [ bench "Uni" (nf (uncurry (S.*)) (dense n 1, dense n 2)),
              bench "Multi" (nf (uncurry (S.*)) (asMulti (dense n 1), asMulti (dense n 2)))
            ]
        | n <- [16, 64]
        ],
      bgroup
        "gcd ℚ[x, y, z]"
        [ bgroup
            ("total degree " <> show n)
            [bench (show r) (nf (uncurry (gcdWith r)) (multiPair n)) | r <- [Primitive, Subresultant]]
        | n <- [2, 3]
        ],
      -- The same inputs over ℤ: D1's question, whether Integer arithmetic
      -- or ℚ's normalization is the cost (§11.2).
      bgroup
        "gcd ℤ[x, y, z]"
        [ bgroup
            ("total degree " <> show n)
            [bench (show r) (nf (uncurry (gcdWith r)) (bimap integral integral (multiPair n))) | r <- [Primitive, Subresultant, Brown, Zippel]]
        | n <- [2, 3]
        ],
      -- Past total degree 3 the primitive rung is left out: at 4 it runs
      -- for seconds.
      bgroup
        "gcd ℤ[x, y, z] large"
        [ bgroup
            ("total degree " <> show n)
            [bench (show r) (nf (uncurry (gcdWith r)) (bimap integral integral (multiPair n))) | r <- [Subresultant, Brown, Zippel]]
        | n <- [4, 5]
        ],
      -- Reading an expression as a polynomial in given variables (§5.1):
      -- an expanded sum of many terms, and a product of powers of sums.
      bgroup
        "toPolynomial"
        ( [ bench ("expanded (a + b + c + d + 1)^" <> show n) (nf (toPolynomial @Lex abcd) (expanded n))
          | n <- [6, 10 :: Integer]
          ]
            <> [bench "(a + b)^4 (b + c)^4 (c + d + 1)^4" (nf (toPolynomial @Lex abcd) unexpanded)]
        )
    ]
  where
    rungsAt n
      | n <= 6 = [Euclidean, Primitive, Subresultant, Brown, Zippel]
      | n <= 24 = [Primitive, Subresultant, Brown, Zippel]
      | otherwise = [Subresultant, Brown, Zippel]

-- | The variables a, b, c and d.
abcd :: Vars Expr
abcd = Multi.vars (map letter "abcd")

letter :: Char -> Expr
letter ch = mkSymbol (globalSymbol (T.singleton ch))

-- | @(a + b + c + d + 1)^n@, expanded; the unexpanded sum if expanding is
-- undefined, which it is not.
expanded :: Integer -> Expr
expanded n = fromRight sumOf (algebraicExpand (apply sPower [sumOf, Int_ n]))
  where
    sumOf = apply sPlus (Int_ 1 : map letter "abcd")

unexpanded :: Expr
unexpanded =
  apply
    sTimes
    [ apply sPower [apply sPlus [letter 'a', letter 'b'], Int_ 4],
      apply sPower [apply sPlus [letter 'b', letter 'c'], Int_ 4],
      apply sPower [apply sPlus [Int_ 1, letter 'c', letter 'd'], Int_ 4]
    ]

-- | A dense polynomial of degree @n@ with small pseudo-random coefficients
-- from a seed, so that every run measures the same inputs.
dense :: Int -> Integer -> Uni Integer
dense n seed = Uni.fromCoefficients (take n (coefficients seed) <> [1])

coefficients :: Integer -> [Integer]
coefficients seed = map (\v -> v `mod` 19 - 9) (drop 1 (iterate (\v -> (v * 1103515245 + 12345) `mod` 2147483648) seed))

-- | Two polynomials of degree @n@ with a common factor of degree @n/3@.
pair :: Int -> (Uni Integer, Uni Integer)
pair n =
  let k = n `div` 3
      c = dense k 7
   in (c S.* dense (n - k) 3, c S.* dense (n - k) 5)

-- | A polynomial over ℚ with integer coefficients, over ℤ.
integral :: Multi Char Lex Q -> Multi Char Lex Integer
integral = Multi.mapCoefficients (numerator . unQ)

asMulti :: Uni Integer -> Multi Char Lex Integer
asMulti p = Multi.fromTerms [([('x', fromIntegral i)], c) | (i, c) <- zip [0 :: Int ..] (Uni.coefficients p)]

-- | Two polynomials in x, y, z with a common factor, each factor dense of
-- total degree @n@.
multiPair :: Int -> (Multi Char Lex Q, Multi Char Lex Q)
multiPair n = (c S.* a, c S.* b)
  where
    c = trivariate n 11
    a = trivariate n 13
    b = trivariate n 17
    trivariate d seed =
      Multi.fromTerms
        [ (filter ((> 0) . snd) [('x', fromIntegral i), ('y', fromIntegral j), ('z', fromIntegral k)], fromInteger v)
        | ((i, j, k), v) <- zip [(i, j, k) | i <- [0 .. d], j <- [0 .. d - i], k <- [0 .. d - i - j]] (coefficients seed)
        ]
