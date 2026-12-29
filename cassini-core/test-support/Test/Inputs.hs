-- | Pseudo-random polynomials from fixed seeds, and two families of ideals,
-- shared by @cassini-bench@ and @cassini-slow@ so that both measure the same
-- inputs, and every run the same ones.
module Test.Inputs (dense, coefficients, multiPair, cyclic, katsura) where

import Cassini.Algebra.Rational (Q)
import Cassini.Poly.Multi (Lex, MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Semiring qualified as S

-- | A monic polynomial of degree @n@ with small pseudo-random coefficients
-- from a seed.
dense :: Int -> Integer -> Uni Integer
dense n seed = Uni.fromCoefficients (take n (coefficients seed) <> [1])

-- | Integers in @[−9, 9]@ from a linear congruential generator.
coefficients :: Integer -> [Integer]
coefficients seed = map (\v -> v `mod` 19 - 9) (drop 1 (iterate (\v -> (v * 1103515245 + 12345) `mod` 2147483648) seed))

-- | Two polynomials in x, y, z with a common factor, each factor dense of
-- total degree @n@.
multiPair :: (Eq a, Num a, S.Semiring a) => Int -> (Multi Char Lex a, Multi Char Lex a)
multiPair n = (c S.* a, c S.* b)
  where
    c = trivariate 11
    a = trivariate 13
    b = trivariate 17
    trivariate seed =
      Multi.fromTerms
        [ (filter ((> 0) . snd) [('x', fromIntegral i), ('y', fromIntegral j), ('z', fromIntegral k)], fromInteger v)
        | ((i, j, k), v) <- zip [(i, j, k) | i <- [0 .. n], j <- [0 .. n - i], k <- [0 .. n - i - j]] (coefficients seed)
        ]

-- | The cyclic n-roots problem: the elementary symmetric sums of n
-- variables taken cyclically, and their product minus 1.
cyclic :: (MonomialOrder ord) => [Char] -> [Multi Char ord Q]
cyclic xs =
  [ S.sum [S.product (take k (drop i (cycle (map Multi.variable xs)))) | i <- [0 .. n - 1]]
  | k <- [1 .. n - 1]
  ]
    <> [S.product (map Multi.variable xs) S.- S.one]
  where
    n = length xs

-- | The Katsura system in n + 1 variables @u₀ … uₙ@, @u₋ᵢ = uᵢ@ and
-- @uᵢ = 0@ past @n@: @Σ u_l u_{m−l} = u_m@ for @m < n@, and
-- @Σ u_l = 1@ over @−n … n@.
katsura :: (MonomialOrder ord) => [Char] -> [Multi Char ord Q]
katsura xs =
  [ S.sum [u l S.* u (m - l) | l <- [negate n .. n]] S.- u m
  | m <- [0 .. n - 1]
  ]
    <> [S.sum [u l | l <- [negate n .. n]] S.- S.one]
  where
    n = length xs - 1
    u i = case drop (abs i) xs of
      x : _ | abs i <= n -> Multi.variable x
      _ -> S.zero
