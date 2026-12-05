-- | 𝔽ₚ as a coefficient (DESIGN.md §5.3, §5.5): the integers modulo a prime
-- that is a type-level natural, so that "Cassini.Poly.Uni" and
-- "Cassini.Poly.Multi" over it get @poly@'s 'Data.Euclidean.Euclidean' and
-- the GCD ladder for nothing, and two moduli cannot be mixed.
--
-- Source: @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@
-- §4.2 (modular inverses by the extended Euclidean algorithm).
--
-- A modulus chosen at run time, a prime a factorization or a modular GCD
-- picks, is brought to the type by 'withPrime'. The modulus must be prime:
-- 'Fp' is a field only then, and nothing here checks it, since every caller
-- picks its primes from a list of primes or has tested one.
module Cassini.Algebra.Modular (Fp, residue, symmetric, toFp, modulusOf, withPrime, smallPrimes, largePrimes, inverseMod, symmetricMod) where

import Cassini.Algebra.Class (UnitNormal (..))
import Data.Euclidean (Euclidean (..), Field, GcdDomain (..))
import Data.Semiring (Ring (..), Semiring (..))
import Text.Show (Show (showsPrec))

-- $setup
-- >>> :set -XDataKinds

-- | An integer modulo the prime @p@, kept in @[0, p)@.
newtype Fp (p :: Nat) = Fp Integer
  deriving newtype (Eq, Ord, NFData)

instance Show (Fp p) where
  showsPrec d (Fp a) = showsPrec d a

-- | The modulus, as an 'Integer'.
modulusOf :: forall p. (KnownNat p) => Proxy p -> Integer
modulusOf _ = toInteger (natVal (Proxy @p))
{-# INLINE modulusOf #-}

-- | The residue class of an integer.
--
-- >>> residue (toFp (-1) :: Fp 7)
-- 6
toFp :: forall p. (KnownNat p) => Integer -> Fp p
toFp a = Fp (a `mod` modulusOf (Proxy @p))
{-# INLINE toFp #-}

-- | The representative in @[0, p)@.
residue :: Fp p -> Integer
residue (Fp a) = a

-- | The representative in @(−p/2, p/2]@, which is the integer when one of
-- smaller absolute value has been reduced.
--
-- >>> symmetric (toFp (-1) :: Fp 7)
-- -1
symmetric :: forall p. (KnownNat p) => Fp p -> Integer
symmetric (Fp a) = symmetricMod (modulusOf (Proxy @p)) a

-- | An integer reduced modulo @m@ to the representative in @(−m/2, m/2]@.
--
-- >>> symmetricMod 7 13
-- -1
symmetricMod :: Integer -> Integer -> Integer
symmetricMod m c = let r = c `mod` m in if 2 * r > m then r - m else r

-- | The inverse of @a@ modulo @m@, in @[0, m)@, for @a@ coprime to @m@, by
-- the extended Euclidean algorithm on @a@ and the modulus.
--
-- >>> inverseMod 3 7
-- 5
inverseMod :: Integer -> Integer -> Integer
inverseMod a m = go (a `mod` m) m 1 0 `mod` m
  where
    -- invariant: s a ≡ r₀ and t a ≡ r₁ (mod m)
    go r0 r1 s t
      | r1 == 0 = s
      | otherwise = let (q, r2) = r0 `Prelude.quotRem` r1 in go r1 r2 t (s - q * t)

-- | A computation at a prime modulus chosen at run time. The argument must
-- be a prime greater than one.
withPrime :: Integer -> (forall p. (KnownNat p) => Proxy p -> r) -> r
withPrime m k = case someNatVal (fromInteger m) of
  SomeNat proxy -> k proxy

-- | The odd primes, ascending: the moduli a factorization tries (§5.5).
--
-- >>> take 5 smallPrimes
-- [3,5,7,11,13]
smallPrimes :: [Integer]
smallPrimes = filter isPrime [3, 5 ..]

-- | The primes below 2³¹, descending: the moduli of the modular GCD rungs
-- (§5.4), large enough that a prime dividing a leading coefficient, or an
-- unlucky one, is rare, and small enough that a product of residues is
-- one machine word.
--
-- >>> take 2 largePrimes
-- [2147483647,2147483629]
largePrimes :: [Integer]
largePrimes = filter isPrime [2 ^ (31 :: Int) - 1, 2 ^ (31 :: Int) - 3 ..]

-- | Primality by trial division: for the moduli above, whose square roots
-- are below 2¹⁶.
isPrime :: Integer -> Bool
isPrime n = n >= 2 && all (\d -> n `mod` d /= 0) (takeWhile (\d -> d * d <= n) (2 : [3, 5 ..]))

instance (KnownNat p) => Semiring (Fp p) where
  zero = Fp 0
  one = toFp 1
  plus (Fp a) (Fp b) = let s = a + b; m = modulusOf (Proxy @p) in Fp (if s >= m then s - m else s)
  times (Fp a) (Fp b) = toFp (a * b)
  fromNatural n = toFp (toInteger n)
  {-# INLINE plus #-}
  {-# INLINE times #-}

instance (KnownNat p) => Ring (Fp p) where
  negate (Fp a) = if a == 0 then Fp 0 else Fp (modulusOf (Proxy @p) - a)
  {-# INLINE negate #-}

-- | A field: 'divide' by zero is 'Nothing', and every 'gcd' of a non-zero
-- pair is one.
instance (KnownNat p) => GcdDomain (Fp p) where
  divide a b = if b == Fp 0 then Nothing else Just (times a (inverse b))
  gcd a b = if a == Fp 0 && b == Fp 0 then Fp 0 else one
  lcm a b = if a == Fp 0 || b == Fp 0 then Fp 0 else one
  coprime a b = a /= Fp 0 || b /= Fp 0

-- | Total, as 'Cassini.Algebra.Rational.Q''s is: by zero the quotient is
-- zero and the remainder the dividend.
instance (KnownNat p) => Euclidean (Fp p) where
  degree _ = 0
  quotRem a b = if b == Fp 0 then (Fp 0, a) else (times a (inverse b), Fp 0)
  quot a b = if b == Fp 0 then Fp 0 else times a (inverse b)
  rem a b = if b == Fp 0 then a else Fp 0

instance (KnownNat p) => Field (Fp p)

-- | Every non-zero residue is a unit, so its normal is one.
instance (KnownNat p) => UnitNormal (Fp p) where
  unit x = if x == Fp 0 then one else x
  normal x = if x == Fp 0 then Fp 0 else one

-- | The inverse of a non-zero residue.
--
-- >>> (toFp 3 :: Fp 7) `times` inverse (toFp 3)
-- 1
inverse :: forall p. (KnownNat p) => Fp p -> Fp p
inverse (Fp a) = Fp (inverseMod a (modulusOf (Proxy @p)))
