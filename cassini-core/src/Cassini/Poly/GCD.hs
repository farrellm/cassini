-- | The GCD ladder, rungs 1–3, with content and primitive part (DESIGN.md
-- §5.4).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §7.2: Definition 7.1 (the PRS, and the GCD as the primitive part of its
-- last member), Example 7.3 (the Euclidean PRS), Example 7.4 (the primitive
-- PRS) and Example 7.6 (the subresultant PRS, in "Cassini.Poly.Resultant");
-- §2.3 for content, primitive part and the unit normal GCD.
--
-- Each rung is univariate, with one signature, so a dispatcher can choose.
-- Multivariate inputs run over "Cassini.Poly.Multi"'s recursive view: the
-- GCD of the contents in the main variable, computed recursively, times
-- the rung's GCD of the primitive parts. Every result is unit normal, so the
-- rungs return not just associates but one polynomial (§7.3).
--
-- Rung 1 is the Euclidean PRS of Example 7.3, pseudo-remainders with no
-- content removed: in ℚ[x] it is Euclid's algorithm up to units, and in
-- ℤ[x] or over polynomial coefficients it is the PRS that grows fastest.
-- That is its use here, as the reference the other rungs agree with.
module Cassini.Poly.GCD
  ( Rung (..),
    rungs,
    prsEuclidean,
    prsPrimitive,
    prsSubresultant,
    gcdUni,
    gcdWith,
    gcdMulti,
    gcdRational,
    overIntegers,
    content,
    primitivePart,
    contentIn,
    primitivePartIn,
    rationalContent,
  )
where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (content, divideBy, primitivePart, prsSubresultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)

-- | The rungs built at milestone 2a. Rungs 4 and 5, the modular ones, are
-- milestone 2b's.
data Rung
  = -- | The Euclidean PRS (Example 7.3).
    Euclidean
  | -- | The primitive PRS (Example 7.4).
    Primitive
  | -- | The subresultant PRS (Example 7.6), the default.
    Subresultant
  deriving stock (Eq, Show, Enum, Bounded)

-- | Every rung, cheapest first.
rungs :: [Rung]
rungs = [minBound .. maxBound]

-- | The Euclidean PRS: @rᵢ₊₁ = prem(rᵢ₋₁, rᵢ)@, from the operands (the one
-- of higher degree first) to the last non-zero member.
--
-- >>> let a = fromCoefficients [-5, 2, 8, -3, -3, 0, 1, 0, 1 :: Integer]
-- >>> let b = fromCoefficients [21, -9, -4, 0, 5, 0, 3 :: Integer]
-- >>> map coefficients (drop 2 (prsEuclidean a b))
-- [[-9,0,3,0,-15],[-59535,30375,15795],[-1654608338437500,1254542875143750],[12593338795500743100931141992187500]]
prsEuclidean :: (Eq r, UnitNormal r) => Uni r -> Uni r -> [Uni r]
prsEuclidean = prsBy id

-- | The primitive PRS: @rᵢ₊₁ = pp(prem(rᵢ₋₁, rᵢ))@.
--
-- >>> let a = fromCoefficients [-5, 2, 8, -3, -3, 0, 1, 0, 1 :: Integer]
-- >>> let b = fromCoefficients [21, -9, -4, 0, 5, 0, 3 :: Integer]
-- >>> map coefficients (drop 2 (prsPrimitive a b))
-- [[3,0,-1,0,5],[-49,25,13],[-6150,4663],[1]]
prsPrimitive :: (Eq r, UnitNormal r) => Uni r -> Uni r -> [Uni r]
prsPrimitive = prsBy primitivePart

-- | A PRS whose update is @rᵢ₊₁ = f(prem(rᵢ₋₁, rᵢ))@.
prsBy :: (Eq r, UnitNormal r) => (Uni r -> Uni r) -> Uni r -> Uni r -> [Uni r]
prsBy f a0 b0
  | Uni.isZero b = [a | not (Uni.isZero a)]
  | otherwise = a : b : go a b
  where
    (a, b) = if Uni.degree a0 >= Uni.degree b0 then (a0, b0) else (b0, a0)
    go r0 r1 =
      let r2 = f (Uni.pseudoRemainder r0 r1)
       in if Uni.isZero r2 then [] else r2 : go r1 r2

-- | The univariate GCD by one rung: the normal GCD of the contents times the
-- normal primitive part of the last member of the rung's PRS over the
-- primitive parts (Definition 7.1).
--
-- >>> coefficients (gcdUni Subresultant (fromCoefficients [-1, 0, 1 :: Integer]) (fromCoefficients [1, 2, 1]))
-- [1,1]
gcdUni :: (Eq r, UnitNormal r) => Rung -> Uni r -> Uni r -> Uni r
gcdUni rung a b
  | Uni.isZero a = normal b
  | Uni.isZero b = normal a
  | otherwise =
      let c = normal (E.gcd (content a) (content b))
          final = foldl' (\_ r -> r) S.one (prs rung (primitivePart a) (primitivePart b))
          g = if Uni.degree final == Just 0 then S.one else primitivePart final
       in normal (Uni.scale c g)
  where
    prs = \case
      Euclidean -> prsEuclidean
      Primitive -> prsPrimitive
      Subresultant -> prsSubresultant

-- | The multivariate GCD by one rung, over the recursive view in the
-- occurring variable of least degree in the two operands, the first in the
-- aligned layout on a tie. The GCDs of the coefficients, one variable down,
-- are the default rung's. The main variable changes the cost, not the
-- answer: the result is made unit normal on the aligned layout. A PRS in a
-- variable of high degree is long, and its coefficients grow with every
-- step; on a trivariate squarefree decomposition's GCD, degree 12 in the
-- first variable and 8 in the others, the first variable cost ten to twenty
-- times as much.
gcdWith :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Rung -> Multi v ord a -> Multi v ord a -> Multi v ord a
gcdWith rung p q
  | Multi.isZero p = normal q
  | Multi.isZero q = normal p
  | otherwise =
      let (layout, _, _) = Multi.align p q
          p' = Multi.withVars layout p
          q' = Multi.withVars layout q
          occurring = [v | v <- Multi.varList layout, v `elem` Multi.occurring p' || v `elem` Multi.occurring q']
          degree v = max (fromMaybe 0 (Multi.degreeIn v p')) (fromMaybe 0 (Multi.degreeIn v q'))
       in case viaNonEmpty (minimumOn1 degree) occurring of
            Nothing -> Multi.constant (normal (E.gcd (Multi.leadingCoefficient p) (Multi.leadingCoefficient q)))
            Just v ->
              normal . Multi.withVars layout . Multi.fromRecursive v $
                gcdUni rung (Multi.asRecursive v p') (Multi.asRecursive v q')
  where
    -- the first of least degree, so that ties keep the layout's order
    minimumOn1 f (x :| xs) = foldl' (\a b -> if f b < f a then b else a) x xs

-- | The default rung's multivariate GCD, which is 'E.gcd' on 'Multi'.
gcdMulti :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Multi v ord a -> Multi v ord a -> Multi v ord a
gcdMulti = gcdWith Subresultant

-- | The GCD over ℚ by one rung, computed over ℤ: each operand's
-- denominators cleared, the rung run on the integer polynomials, and the
-- result made unit normal over ℚ, so that it is @gcdWith@'s answer. Over ℚ
-- every coefficient operation reduces a fraction by an integer GCD; over ℤ
-- none does, and §8.5's trivariate GCDs run ten times faster.
gcdRational :: (Ord v, MonomialOrder ord) => Rung -> Multi v ord Rational -> Multi v ord Rational -> Multi v ord Rational
gcdRational rung p q = normal (Multi.mapCoefficients fromInteger (gcdWith rung (overIntegers p) (overIntegers q)))

-- | A polynomial over ℚ times the LCM of its denominators, over ℤ.
overIntegers :: Multi v ord Rational -> Multi v ord Integer
overIntegers p =
  let d = foldl' lcm 1 [denominator c | (_, c) <- Multi.toTerms p]
   in Multi.mapCoefficients (\c -> numerator (c * fromInteger d)) p

-- | The content with respect to a variable: the GCD of the coefficients of
-- its powers, a polynomial in the others.
contentIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a
contentIn v = content . Multi.asRecursive v

-- | The primitive part with respect to a variable.
primitivePartIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a
primitivePartIn v p = Multi.withVars (Multi.multiVars p) (Multi.fromRecursive v (divideBy (contentIn v p) (Multi.asRecursive v p)))

-- | The rational content of a polynomial over ℚ: the GCD of the numerators
-- over the LCM of the denominators, signed so that the quotient's leading
-- coefficient is positive, which makes the quotient a primitive polynomial
-- over ℤ. Zero for zero.
rationalContent :: Multi v ord Rational -> Rational
rationalContent p = case map snd (Multi.toTerms p) of
  [] -> 0
  cs ->
    let c = fromInteger (foldl' gcd 0 (map numerator cs)) / fromInteger (foldl' lcm 1 (map denominator cs))
     in if Multi.leadingCoefficient p < 0 then negate c else c
