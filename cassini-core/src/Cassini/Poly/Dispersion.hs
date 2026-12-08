-- | Integer roots and the dispersion set of univariate polynomials: the
-- shifts @h ∈ ℕ@ at which @f(n)@ and @g(n+h)@ share a factor (DESIGN.md
-- §6.3, Step 2 of Gosper's algorithm).
--
-- Source: @references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf@
-- §5.3: the shifts as the non-negative integer roots of
-- @Resultantₙ(f(n), g(n+h))@, and over ℚ, at the section's end, from the
-- irreducible factors of @f@ and @g@ instead.
--
-- Over ℚ the factors are the fast way: the resultant has degree
-- @deg f · deg g@, and finding its integer roots factors it. The resultant
-- is here for a field with no factorizer, which supplies its own integer
-- roots.
module Cassini.Poly.Dispersion
  ( integerRoots,
    dispersion,
    shiftFactors,
    resultantShifts,
  )
where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.Factor (factorUni)
import Cassini.Poly.Resultant (resultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (Field)
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (coefficients, fromCoefficients)

-- | The distinct integer roots of a non-zero polynomial over ℚ, ascending:
-- its linear factors over ℤ with a root in ℤ.
--
-- >>> integerRoots (fromCoefficients [6, -5, 1])
-- [2,3]
integerRoots :: Uni Q -> [Integer]
integerRoots p =
  sortNub [r | (f, _) <- factorsOverZ p, [b, a] <- [Uni.coefficients f], (r, 0) <- [negate b `divMod` a]]

-- | The dispersion set over ℚ: the @h ∈ ℕ@ at which @f(n)@ and @g(n+h)@
-- share a factor, ascending, for @f@ and @g@ non-zero. From the factors of
-- @f@ and @g@ over ℤ, not their resultant: an irreducible @u@ of degree @m@
-- is @v(n+h)@ only if their leading coefficients agree and
-- @h = (u_{m−1} − v_{m−1})/(m v_m)@, which leaves one shift to check per
-- pair. Over ℤ, primitive with positive leading coefficients, the two are
-- then equal.
--
-- >>> dispersion (fromCoefficients [0, 1]) (fromCoefficients [-3, 0, 1])
-- []
--
-- >>> dispersion (fromCoefficients [2, 3, 1]) (fromCoefficients [-2, 1])
-- [3,4]
dispersion :: Uni Q -> Uni Q -> [Integer]
dispersion f g = Map.keys (matches (factorsOverZ f) (factorsOverZ g))

-- | Gosper's Step 2.2 over ℚ: for each @h@ of the dispersion set,
-- ascending, the monic @s_h = gcd(p_h(n), q_h(n+h))@, where @p_h@ and @q_h@
-- are @f@ and @g@ with the factors of the smaller shifts divided out:
-- @p_{h'} = p_h / s_h@ and @q_{h'} = q_h / s_h(n−h)@. It may be 1, when
-- those smaller shifts took every factor of @f@ or @g@ that @h@ pairs.
--
-- Taken from the factors of @f@ and @g@, with their multiplicities, and
-- no GCD. Each irreducible @u@ of @f@ is @v(n+h)@ for at most one factor
-- @v@ of @g@ at a given @h@, and the reverse, so @s_h@ is the product over
-- those pairs of @u^min(eᵤ, eᵥ)@, with @eᵤ@ and @eᵥ@ the multiplicities
-- that the smaller shifts left. Taking @h@ ascending and lowering both by
-- the exponent taken, as the peeling does, gives the same @s_h@ as the
-- GCDs.
--
-- @f = (n + 1)(n + 2)@ and @g = n − 2@ pair at 3 and at 4, but 3 takes
-- @g@'s one factor:
--
-- >>> map (fmap coefficients) (shiftFactors (fromCoefficients [2, 3, 1]) (fromCoefficients [-2, 1]))
-- [(3,[1 % 1,1 % 1]),(4,[1 % 1])]
shiftFactors :: Uni Q -> Uni Q -> [(Integer, Uni Q)]
shiftFactors f g =
  let fs = factorsOverZ f
      gs = factorsOverZ g
      start = (Map.fromList [(i, e) | (i, (_, e)) <- zip [0 :: Int ..] fs], Map.fromList [(j, e) | (j, (_, e)) <- zip [0 :: Int ..] gs])
   in snd (mapAccumL atShift start (Map.toAscList (matches fs gs)))
  where
    atShift counts (h, pairs) = second ((h,) . S.product) (mapAccumL peel counts pairs)
    peel (cu, cv) (i, u, j) =
      let k = min (Map.findWithDefault 0 i cu) (Map.findWithDefault 0 j cv)
       in ((Map.adjust (subtract k) i cu, Map.adjust (subtract k) j cv), normal (Uni.mapCoefficients fromInteger u) S.^ k)

-- | The pairs of factors @u@ of @f@ and @v@ of @g@, by index, with
-- @u = v(n+h)@, keyed by @h@: an irreducible @u@ of degree @m@ is
-- @v(n+h)@ only if their leading coefficients agree and
-- @h = (u_{m−1} − v_{m−1})/(m v_m)@, which leaves one shift to check per
-- pair.
matches :: [(Uni Integer, Word)] -> [(Uni Integer, Word)] -> Map Integer [(Int, Uni Integer, Int)]
matches fs gs =
  Map.fromListWith
    (flip (<>))
    [(h, [(i, u, j)]) | (i, (u, _)) <- zip [0 ..] fs, (j, (v, _)) <- zip [0 ..] gs, Just h <- [shiftBetween u v]]
  where
    shiftBetween u v = do
      m <- Uni.degree u
      guard (m > 0 && Uni.degree v == Just m && Uni.leadingCoefficient u == Uni.leadingCoefficient v)
      let (h, r) = (Uni.coefficient (m - 1) u - Uni.coefficient (m - 1) v) `divMod` (toInteger m * Uni.leadingCoefficient v)
      guard (r == 0 && h >= 0 && Uni.translate h v == u)
      pure h

-- | The irreducible factors over ℤ, with their multiplicities, of the
-- polynomial with the same roots: scaled by the LCM of the denominators.
factorsOverZ :: Uni Q -> [(Uni Integer, Word)]
factorsOverZ p =
  let cs = Uni.coefficients p
      d = foldl' lcm 1 [denominator c | Q c <- cs]
   in snd (factorUni (Uni.fromCoefficients [numerator (c * fromInteger d) | Q c <- cs]))

-- | The dispersion set as §5.3 gives it, over any field given its integer
-- roots: the non-negative integer roots of @Resultantₙ(f(n), g(n+h))@,
-- ascending, with @f@ and @g@ replaced by their squarefree parts, which have
-- the same irreducible factors. Empty when either is constant, zero
-- included.
--
-- >>> resultantShifts integerRoots (fromCoefficients [2, 3, 1]) (fromCoefficients [-2, 1])
-- [3,4]
resultantShifts :: (Eq k, Field k, UnitNormal k) => (Uni k -> [Integer]) -> Uni k -> Uni k -> [Integer]
resultantShifts roots f g
  | constantOrZero f || constantOrZero g = []
  | otherwise =
      let overH = Uni.mapCoefficients Uni.constant
          h = Uni.monomial 1 S.one
          r = resultant (overH (Uni.squarefreePart f)) (Uni.translate h (overH (Uni.squarefreePart g)))
       in filter (>= 0) (roots r)
  where
    constantOrZero p = maybe True (== 0) (Uni.degree p)
