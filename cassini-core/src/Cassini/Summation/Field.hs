-- | The coefficient fields the summation algorithms run over (DESIGN.md
-- §6.3): a field of characteristic zero in which the integer roots of a
-- polynomial can be found, with ℚ and ℚ(v₁, …, vₖ) as instances.
--
-- Source: @references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf@
-- §5.3: the dispersion set as the non-negative integer roots of a
-- resultant, from the factors over ℚ at the section's end, and the integer
-- roots over ℚ(v₁, …, vₖ) as the common roots of the coefficients of each
-- monomial in the vᵢ, after Example 5.3.1's argument for a transcendental α.
module Cassini.Summation.Field
  ( SummationField (..),
    shiftFactorsByGcd,
    evaluationPoints,
  )
where

import Cassini.Algebra.Class (UnitNormal, divideExactly)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.Dispersion qualified as Dispersion
import Cassini.Poly.Fraction (Frac, constantValue, denominatorOf, numeratorOf)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S

-- | A coefficient field the summation algorithms can run over: a field of
-- characteristic zero in which the integer roots of a polynomial can be
-- found.
class (Eq k, Field k, UnitNormal k) => SummationField k where
  -- | The distinct integer roots of a non-zero polynomial, ascending.
  integerRoots :: Uni k -> [Integer]

  -- | The element, if it is an integer.
  asInteger :: k -> Maybe Integer

  -- | Step 2.1, the dispersion set: the @h ∈ ℕ@ at which @f(n)@ and
  -- @g(n+h)@ have a common factor, ascending, for @f@ and @g@ non-zero. By
  -- default §5.3's, from the resultant ('Dispersion.resultantShifts').
  dispersionSet :: Uni k -> Uni k -> [Integer]
  dispersionSet = Dispersion.resultantShifts integerRoots

  -- | Step 2.2: for each @h@ of the dispersion set, ascending, the monic
  -- @s_h = gcd(p_h(n), q_h(n+h))@, with @p_h@ and @q_h@ what the smaller
  -- shifts left of @f@ and @g@ ('Dispersion.shiftFactors'); and what the
  -- last left, @f@ over the product of the @s_h@ and @g@ over the product
  -- of the @s_h(n−h)@. By default by those GCDs ('shiftFactorsByGcd'),
  -- whose quotients are the leftovers.
  shiftFactors :: Uni k -> Uni k -> ([(Integer, Uni k)], Uni k, Uni k)
  shiftFactors = shiftFactorsByGcd

-- | 'shiftFactors' by a GCD at each shift of the dispersion set, dividing
-- each out of @p_h@, and its back-shift out of @q_h@, before the next.
shiftFactorsByGcd :: (SummationField k) => Uni k -> Uni k -> ([(Integer, Uni k)], Uni k, Uni k)
shiftFactorsByGcd f g =
  let ((p, q), ss) = mapAccumL step (f, g) (dispersionSet f g)
   in (ss, p, q)
  where
    step (p, q) h =
      let s = Uni.gcdMonic p (Uni.translate (S.fromIntegral h) q)
       in ((E.quot p s, E.quot q (back h s)), (h, s))

-- | @s(n−h)@.
back :: (Eq k, Field k) => Integer -> Uni k -> Uni k
back h = Uni.translate (S.fromIntegral (negate h))

-- | By factoring over ℤ ("Cassini.Poly.Dispersion"): the integer roots are
-- the linear factors with a root in ℤ, and the dispersion set and the
-- @s_h@ come from the factors of @f@ and @g@, not their resultant or GCDs
-- (§5.3's end).
instance SummationField Q where
  integerRoots = Dispersion.integerRoots
  asInteger (Q r) = if denominator r == 1 then Just (numerator r) else Nothing
  dispersionSet = Dispersion.dispersion
  shiftFactors f g =
    let ss = Dispersion.shiftFactors f g
     in (ss, E.quot f (S.product (map snd ss)), E.quot g (S.product [back h s | (h, s) <- ss]))

-- | An integer root of @Σᵢ cᵢ hⁱ@, with the @cᵢ@ rational functions of the
-- parameters, is a root of the numerator over their common denominator,
-- a polynomial in the parameters with coefficients in ℚ[h]; and a rational
-- @h@ makes it vanish identically only if it is a root of every one of
-- those coefficients, so of their GCD.
--
-- The dispersion set is not taken from the resultant over ℚ(v₁, …, vₖ),
-- which is slow, but from @f@ and @g@ with the parameters given rational
-- values, at a point where no denominator and neither leading coefficient
-- in @n@ vanishes. There the resultant's value is the resultant of the
-- values, so a shift of @f@ and @g@ is a shift of theirs, and 'Q''s
-- dispersion set is a superset of theirs. A shift it adds is harmless:
-- Gosper's Step 2 takes the GCD at each shift, and at that one it is 1. The
-- sets at two points are intersected, which drops most of those. The points
-- are 'evaluationPoints'; if all twenty fail, the resultant is used.
instance (Ord v) => SummationField (Frac v) where
  dispersionSet f g = case mapMaybe atPoint points of
    (f1, g1) : (f2, g2) : _ -> let s2 = dispersionSet f2 g2 in filter (`elem` s2) (dispersionSet f1 g1)
    _ -> Dispersion.resultantShifts integerRoots f g
    where
      parameters = sortNub (concatMap Frac.parameters (Uni.coefficients f <> Uni.coefficients g))
      points = evaluationPoints parameters
      atPoint pt = (,) <$> valueAt pt f <*> valueAt pt g
      valueAt pt p = do
        cs <- traverse (Frac.evaluate pt) (Uni.coefficients p)
        let q = Uni.fromCoefficients cs
        q <$ guard (Uni.degree q == Uni.degree p)
  integerRoots p =
    let cs = Uni.coefficients p
        l = foldl' (\acc c -> Frac.polynomialLcm acc (denominatorOf c)) S.one cs
        numerators = [numeratorOf c S.* divideExactly l (denominatorOf c) | c <- cs]
        byMonomial =
          Map.fromListWith
            (<>)
            [(Map.fromList m, [(i, q)]) | (i, n) <- zip [0 :: Word ..] numerators, (m, q) <- Multi.toTerms n]
     in integerRoots (foldl' Uni.gcdMonic S.zero [Uni.fromTerms ts | ts <- Map.elems byMonomial])
  asInteger x = constantValue x >>= asInteger

-- | Twenty points, fixed so that the dispersion set is deterministic. The
-- first parameter takes @2 + 37j@ at the @j@th; each other a value from
-- @2@ to @1010@ by a quadratic modulo the prime 1009 in @j@ and its
-- position. Values affine in @j@, as each parameter had once, put all
-- twenty on one line, so that a leading coefficient such as @a − 2b + c@
-- vanished at every one and the resultant was taken.
evaluationPoints :: (Ord v) => [v] -> [Map v Q]
evaluationPoints vs = [Map.fromList (zip vs (map (fromInteger . value j) [0 ..])) | j <- [0 .. 19]]
  where
    value :: Integer -> Integer -> Integer
    value j 0 = 2 + 37 * j
    value j m = let i = 20 * m + j in 2 + (7919 * i * i + 104729 * i + 13) `mod` 1009
