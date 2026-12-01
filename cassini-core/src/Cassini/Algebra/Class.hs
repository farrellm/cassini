-- | The coefficient-tower classes @semirings@ does not supply (DESIGN.md
-- §5.3, D5).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §2.3 (unit normal elements; the GCD made unique by them).
--
-- @semirings@ gives 'Data.Semiring.Semiring', 'Data.Semiring.Ring',
-- 'Data.Euclidean.GcdDomain', 'Data.Euclidean.Euclidean' and
-- 'Data.Euclidean.Field'. What it lacks is a canonical associate: its 'gcd'
-- is defined only up to a unit, so two correct GCD algorithms can disagree
-- by a sign, or over ℚ by any non-zero factor. 'UnitNormal' fixes the
-- choice, which is what lets the GCD ladder's rungs be compared (§7.3) and
-- a content be divided out exactly.
module Cassini.Algebra.Class (UnitNormal (..), divideExactly) where

import Data.Euclidean (GcdDomain)
import Data.Euclidean qualified as E
import Data.Semiring (Ring)

-- | An integral domain whose elements have a chosen associate.
--
-- Laws, checked in the @Algebra@ row of §7.3:
--
-- * @'unit' x * 'normal' x == x@;
-- * @'unit' x@ is a unit: it divides one;
-- * @'normal' ('normal' x) == 'normal' x@, and @'normal' 0 == 0@ with
--   @'unit' 0 == 1@;
-- * associates have one normal: @'normal' (u * x) == 'normal' x@ for a unit
--   @u@.
class (Ring a, GcdDomain a) => UnitNormal a where
  -- | The unit part.
  unit :: a -> a

  -- | The normal part, the chosen associate.
  normal :: a -> a

-- | @a / b@ for a @b@ known to divide @a@ exactly. Where it does not, @a@ is
-- returned as it is, which no caller reaches: each divides by a GCD, a
-- content or a unit of what it divides.
divideExactly :: (GcdDomain a) => a -> a -> a
divideExactly a b = fromMaybe a (E.divide a b)

-- | The sign is the unit: normal integers are non-negative.
instance UnitNormal Integer where
  unit x = if x < 0 then -1 else 1
  normal = abs

-- | Every non-zero rational is a unit, so its normal is one.
instance UnitNormal Rational where
  unit x = if x == 0 then 1 else x
  normal x = if x == 0 then 0 else 1
