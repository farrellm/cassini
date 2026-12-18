-- | @cassini-slow@ (DESIGN.md §7.1, §8.5): factorization and the modular
-- GCD rungs at sizes too large for every commit, milestone 3d's Gröbner
-- bases on a fixed set of ideals, and milestone 3c's
-- tier-1 integration problem list (§6.2), each under a timeout, run
-- nightly (D45). A case here checks an answer, as @cassini-test@ does, and
-- fails if it runs past its timeout: a superlinear algorithm without one
-- eventually becomes a hang no one sees.
module Main (main) where

import Cassini.Algebra.Modular (Fp, toFp)
import Cassini.Algebra.Rational (Q)
import Cassini.Poly.Factor (factorFp, factorRational, factorUni)
import Cassini.Poly.GCD (Rung (..), gcdWith)
import Cassini.Poly.Multi (Lex, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Semiring qualified as S
import Test.Ideals qualified as Ideals
import Test.Inputs (coefficients, dense, multiPair)
import Test.Tasty (defaultMain, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tier1 qualified as Tier1

main :: IO ()
main =
  defaultMain $
    localOption (mkTimeout 120_000_000) $
      testGroup
        "cassini-slow"
        [ testGroup
            "factorization over ℤ[x] (§5.5)"
            [ testCase "x¹⁴⁴ − 1 is the product of its fifteen cyclotomic factors" $
                let f = binomial 144
                    (u, gs) = factorUni f
                 in (length gs, Uni.constant u S.* expandPowers gs) @?= (15, f),
              -- Its 2⁴ conjugates make it the product of eight quadratics
              -- modulo every prime, the worst case for recombination.
              testCase "the Swinnerton-Dyer polynomial of 2, 3, 5 and 7 is irreducible" $
                let f = Uni.fromCoefficients [46225, 0, -5596840, 0, 13950764, 0, -7453176, 0, 1513334, 0, -141912, 0, 6476, 0, -136, 0, 1]
                 in factorUni f @?= (1, [(f, 1)]),
              testCase "a product of three dense factors of degree 20, one squared" $
                let a = dense 20 3
                    b = dense 20 5
                    c = dense 20 7
                    f = a S.* b S.* b S.* c
                    (u, gs) = factorUni f
                 in (sort (map snd gs), Uni.constant u S.* expandPowers gs) @?= ([1, 1, 2], f)
            ],
          testGroup
            "factorization over 𝔽ₚ (§5.5)"
            [ testCase "a dense polynomial of degree 300 modulo 10007 multiplies back" $
                let f = Uni.fromCoefficients (map toFp (take 300 (coefficients 11) <> [1])) :: Uni (Fp 10007)
                    (u, gs) = factorFp f
                 in Uni.constant u S.* expandPowers gs @?= f,
              testCase "x²⁵⁶ − x modulo 2 is the product of every irreducible of degree dividing 8" $
                let f = Uni.fromCoefficients (map toFp ([0, -1] <> replicate 254 0 <> [1])) :: Uni (Fp 2)
                 in length (snd (factorFp f)) @?= 2 + 1 + 3 + 30
            ],
          testGroup
            "factorization in several variables (§5.5)"
            [ -- Its Kronecker image is t²⁵⁵ − 1, whose factors' constant terms are
              -- all ±1: recombination's test at 2, not its constant-term test,
              -- keeps most candidates from a trial division. 15.7 s without it.
              testCase "x¹⁵y¹⁵ − 1 is the product of its four cyclotomic factors in x y" $
                let f = Multi.fromTerms [([('x', 15), ('y', 15)], 1), ([], -1)] :: Multi Char Lex Q
                    (u, gs) = factorRational f
                 in (length gs, Multi.constant u S.* expandPowers gs) @?= (4, f),
              testCase "x⁶⁰ − y⁶⁰ is the product of its twelve homogenized cyclotomic factors" $
                let f = Multi.fromTerms [([('x', 60)], 1), ([('y', 60)], -1)] :: Multi Char Lex Q
                    (u, gs) = factorRational f
                 in (length gs, Multi.constant u S.* expandPowers gs) @?= (12, f)
            ],
          testGroup
            "the modular GCD rungs (§5.4)"
            [ testCase "Brown's and Zippel's agree at total degree 7 in x, y, z" $
                let (p, q) = multiPair @Integer 7 in gcdWith Brown p q @?= gcdWith Zippel p q,
              testCase "Brown's, Zippel's and the subresultant rung's agree at total degree 4" $
                let (p, q) = multiPair @Integer 4
                    g = gcdWith Subresultant p q
                 in (gcdWith Brown p q, gcdWith Zippel p q) @?= (g, g)
            ],
          Ideals.tests,
          Tier1.tests
        ]

-- | The product of each factor to its power.
expandPowers :: (S.Semiring a) => [(a, Word)] -> a
expandPowers gs = foldl' (S.*) S.one [g S.^ k | (g, k) <- gs]

-- | @x^n − 1@.
binomial :: Int -> Uni Integer
binomial n = Uni.fromCoefficients ([-1] <> replicate (n - 1) 0 <> [1])
