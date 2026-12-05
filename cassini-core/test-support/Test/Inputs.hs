-- | Pseudo-random polynomials from fixed seeds, shared by @cassini-bench@
-- and @cassini-slow@ so that both measure the same inputs, and every run
-- the same ones.
module Test.Inputs (dense, coefficients, multiPair) where

import Cassini.Poly.Multi (Lex, Multi)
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
