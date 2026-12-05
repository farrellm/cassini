-- | Univariate polynomials over 𝔽ₚ (DESIGN.md §5.4–§5.5): the Euclidean
-- operations that "Cassini.Poly.Factor" and the modular GCD rungs of
-- "Cassini.Poly.GCD.Modular" share, written over the residues for speed,
-- and the seeded generator both pick their pseudo-random points from.
--
-- Source: @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@
-- §3.2 (Algorithm 3.6, the extended Euclidean algorithm).
module Cassini.Poly.Fp
  ( UF,
    deg,
    xF,
    monic,
    gcdF,
    remF,
    mulF,
    extendedGcdF,
    next,
    mix,
  )
where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Algebra.Modular (Fp, modulusOf, residue, toFp)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Control.Monad.ST (runST)
import Data.Bits (shiftR)
import Data.Euclidean qualified as E
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV

-- | A univariate polynomial over 𝔽ₚ.
type UF p = Uni (Fp p)

-- | The degree, with zero's taken as zero: the univariate algorithms
-- compare degrees of non-zero polynomials, and a constant's is zero.
deg :: Uni a -> Int
deg = maybe 0 fromIntegral . Uni.degree

-- | The variable.
xF :: (KnownNat p) => UF p
xF = Uni.monomial 1 S.one

-- | Made monic; zero stays zero.
monic :: (KnownNat p) => UF p -> UF p
monic = normal

-- | The monic GCD, by Euclid's algorithm over the field.
gcdF :: (KnownNat p) => UF p -> UF p -> UF p
gcdF a b
  | Uni.isZero b = monic a
  | otherwise = gcdF b (remF a b)

-- | The remainder of @a@ by non-zero @b@, in place over the residues with
-- one reduction a coefficient. @poly@'s, through 'E.rem', reduces after
-- every operation on 'Fp', and Euclid's algorithm on two polynomials of
-- degree 300 took a twentieth of a second by it.
remF :: forall p. (KnownNat p) => UF p -> UF p -> UF p
remF a b
  | Uni.isZero a || da < db = a
  | otherwise = runST $ do
      r <- V.thaw (V.fromList (map residue (Uni.coefficients a)))
      forM_ [da, da - 1 .. db] $ \i -> do
        c <- (\x -> x * inv `mod` q) <$> MV.read r i
        when (c /= 0) $ forM_ (zip [i - db ..] bs) $ \(j, bj) ->
          -- strictly: a lazy update leaves a chain of thunks in each cell
          MV.modifyM r (\x -> pure $! (x - c * bj) `mod` q) j
      rs <- forM [0 .. db - 1] (MV.read r)
      pure (Uni.fromCoefficients (map toFp rs))
  where
    q = modulusOf (Proxy @p)
    da = deg a
    db = deg b
    bs = map residue (Uni.coefficients b)
    inv = residue (E.quot S.one (Uni.leadingCoefficient b))

-- | The product, each coefficient one dot product of residues reduced
-- once. @poly@'s, over 'Fp''s reducing multiplication, took a hundredth
-- of a second at degree 300, and a Frobenius matrix needs one such
-- product for each row.
mulF :: forall p. (KnownNat p) => UF p -> UF p -> UF p
mulF a b
  | Uni.isZero a || Uni.isZero b = S.zero
  | otherwise =
      Uni.fromCoefficients
        [ toFp (V.sum (V.zipWith (*) (V.take len (V.drop lo av)) (V.reverse (V.take len (V.drop (k - hi) bv)))))
        | k <- [0 .. da + db],
          let lo = max 0 (k - db)
              hi = min k da
              len = hi - lo + 1
        ]
  where
    av = V.fromList (map residue (Uni.coefficients a))
    bv = V.fromList (map residue (Uni.coefficients b))
    da = deg a
    db = deg b

-- | @s@ and @t@ with @s a + t b = gcd(a, b)@, the GCD monic, by the
-- extended Euclidean algorithm over the field.
extendedGcdF :: (KnownNat p) => UF p -> UF p -> (UF p, UF p)
extendedGcdF a0 b0 = go a0 b0 S.one S.zero S.zero S.one
  where
    go r0 r1 s0 s1 t0 t1
      | Uni.isZero r1 =
          let c = E.quot S.one (Uni.leadingCoefficient r0)
           in (Uni.scale c s0, Uni.scale c t0)
      | otherwise =
          let (q, r2) = E.quotRem r0 r1
           in go r1 r2 s1 (s0 S.- q S.* s1) t1 (t0 S.- q S.* t1)

-- | The generator's step: a 64-bit linear congruential generator.
next :: Word64 -> Word64
next s = s * 6364136223846793005 + 1442695040888963407

-- | A mixing of the generator's state into its output (splitmix64's).
mix :: Word64 -> Word64
mix z0 =
  let z1 = (z0 `xor` (z0 `shiftR` 30)) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
   in z2 `xor` (z2 `shiftR` 31)
