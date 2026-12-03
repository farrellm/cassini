-- | ℚ as a polynomial coefficient (DESIGN.md §5.3).
--
-- 'Q' is 'Rational' with its own @semirings@ instances. @semirings@' instances
-- for @Ratio a@ are polymorphic in @a@, and only 'Data.Semiring.Semiring' is
-- specialised at 'Integer'. Code that reaches a product through a 'Ring' or
-- 'UnitNormal' dictionary gets the unspecialised one, which reduces with
-- base's generic 'gcd', Euclid one 'rem' at a time, not GMP's. Every
-- algorithm in the substrate is constrained that way. 'Q''s instances apply
-- 'Rational''s operations at the concrete type, which base specialises.
module Cassini.Algebra.Rational (Q (..)) where

import Cassini.Algebra.Class (UnitNormal (..))
import Data.Euclidean (Euclidean (..), Field, GcdDomain (..))
import Data.Semiring (Ring (..), Semiring (..))
import Text.Show (Show (showsPrec))

-- | A rational number as a coefficient. 'Show' is 'Rational''s.
newtype Q = Q {unQ :: Rational}
  deriving newtype (Eq, Ord, Num, Fractional, NFData)

instance Show Q where
  showsPrec d (Q r) = showsPrec d r

instance Semiring Q where
  zero = Q 0
  one = Q 1
  plus (Q a) (Q b) = Q (a + b)
  times (Q a) (Q b) = Q (a * b)
  fromNatural n = Q (fromIntegral n)
  {-# INLINE zero #-}
  {-# INLINE one #-}
  {-# INLINE plus #-}
  {-# INLINE times #-}

instance Ring Q where
  negate (Q a) = Q (Prelude.negate a)
  {-# INLINE negate #-}

-- | A field: 'divide' by zero is 'Nothing', and every 'gcd' is one.
instance GcdDomain Q where
  divide (Q a) (Q b) = if b == 0 then Nothing else Just (Q (a / b))
  gcd _ _ = Q 1
  lcm _ _ = Q 1
  coprime _ _ = True

-- | Total: by zero the quotient is zero and the remainder the dividend,
-- @a = 0 · 0 + a@, where 'Rational''s own would throw.
instance Euclidean Q where
  degree _ = 0
  quotRem (Q a) (Q b) = if b == 0 then (Q 0, Q a) else (Q (a / b), Q 0)
  quot (Q a) (Q b) = if b == 0 then Q 0 else Q (a / b)
  rem (Q a) (Q b) = if b == 0 then Q a else Q 0

instance Field Q

-- | Every non-zero rational is a unit, so its normal is one.
instance UnitNormal Q where
  unit x = if x == 0 then 1 else x
  normal x = if x == 0 then 0 else 1
