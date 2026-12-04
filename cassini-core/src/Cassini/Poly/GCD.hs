-- | The GCD ladder, rungs 1–5, with content and primitive part (DESIGN.md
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
--
-- Rungs 4 and 5, Brown's and Zippel's modular algorithms, are
-- "Cassini.Poly.GCD.Modular"'s, and run over ℤ: a coefficient domain
-- reaches them through 'ModularCoefficient', which ℤ and ℚ are.
module Cassini.Poly.GCD
  ( Rung (..),
    rungs,
    prsRungs,
    ModularCoefficient (..),
    prsEuclidean,
    prsPrimitive,
    prsSubresultant,
    gcdUni,
    gcdWith,
    gcdMulti,
    gcdRational,
    dispatch,
    denseDegreeLimit,
    withinDenseLimit,
    gcdFits,
    overIntegers,
    clearDenominators,
    content,
    primitivePart,
    contentIn,
    primitivePartIn,
    contentAndPrimitivePartIn,
    rationalContent,
    rationalGcd,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.GCD.Modular (Strategy (..), gcdModular)
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (content, primitivePart, prsSubresultant)
import Cassini.Poly.Uni (Uni, divideBy)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)

-- | The rungs: the three PRSs of milestone 2a and the two modular
-- algorithms of milestone 2b.
data Rung
  = -- | The Euclidean PRS (Example 7.3).
    Euclidean
  | -- | The primitive PRS (Example 7.4).
    Primitive
  | -- | The subresultant PRS (Example 7.6), the default.
    Subresultant
  | -- | Brown's dense modular algorithm (Algorithms 7.1–7.2).
    Brown
  | -- | Zippel's sparse interpolation.
    Zippel
  deriving stock (Eq, Show, Enum, Bounded)

-- | Every rung, cheapest first.
rungs :: [Rung]
rungs = [minBound .. maxBound]

-- | The PRS rungs, which run over any 'UnitNormal' coefficient domain.
prsRungs :: [Rung]
prsRungs = [Euclidean, Primitive, Subresultant]

-- | A coefficient domain the modular rungs reach through ℤ: a polynomial
-- has an integer associate over the domain's field of fractions, and the
-- GCD of two associates is an associate of the GCD.
class (Eq a, UnitNormal a) => ModularCoefficient a where
  -- | An associate with integer coefficients.
  integerAssociate :: Multi v ord a -> Multi v ord Integer

  -- | An integer as a coefficient.
  fromIntegerCoefficient :: Integer -> a

instance ModularCoefficient Integer where
  integerAssociate = id
  fromIntegerCoefficient = id

-- | Denominators cleared.
instance ModularCoefficient Q where
  integerAssociate = overIntegers
  fromIntegerCoefficient = fromInteger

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
-- >>> coefficients (gcdUni Brown (fromCoefficients [-1, 0, 1 :: Integer]) (fromCoefficients [1, 2, 1]))
-- [1,1]
gcdUni :: forall r. (ModularCoefficient r) => Rung -> Uni r -> Uni r -> Uni r
gcdUni rung a b
  | rung `elem` [Brown, Zippel] =
      let asMulti :: Uni r -> Multi () Multi.Lex r
          asMulti u = Multi.fromTerms [([((), i)], c) | (i, c) <- zip [0 ..] (Uni.coefficients u)]
       in normal (toUni (gcdWith rung (asMulti a) (asMulti b)))
  | otherwise = gcdUniPrs rung a b

-- | 'gcdUni' by a PRS rung, over any coefficient domain: the recursive
-- view's coefficients are polynomials, which reach no modular rung.
gcdUniPrs :: (Eq r, UnitNormal r) => Rung -> Uni r -> Uni r -> Uni r
gcdUniPrs rung a b
  | Uni.isZero a = normal b
  | Uni.isZero b = normal a
  | otherwise =
      let ca = content a
          cb = content b
          c = normal (E.gcd ca cb)
          -- the primitive parts, from the contents already in hand
          pp x cx = normal (divideBy cx x)
          final = foldl' (\_ r -> r) S.one (prs rung (pp a ca) (pp b cb))
          g = if Uni.degree final == Just 0 then S.one else primitivePart final
       in normal (Uni.scale c g)
  where
    prs = \case
      Euclidean -> prsEuclidean
      Primitive -> prsPrimitive
      _ -> prsSubresultant

-- | The multivariate GCD by one rung, over the recursive view in the
-- occurring variable of least degree in the two operands, the first in the
-- aligned layout on a tie. The GCDs of the coefficients, one variable down,
-- are the default rung's. The main variable changes the cost, not the
-- answer: the result is made unit normal on the aligned layout. A PRS in a
-- variable of high degree is long, and its coefficients grow with every
-- step; on a trivariate squarefree decomposition's GCD, degree 12 in the
-- first variable and 8 in the others, the first variable cost ten to twenty
-- times as much.
--
-- By a modular rung, the GCD of the operands' integer associates, mapped
-- back and made unit normal.
gcdWith :: (Ord v, MonomialOrder ord, ModularCoefficient a) => Rung -> Multi v ord a -> Multi v ord a -> Multi v ord a
gcdWith rung p q
  | rung == Brown = viaIntegers Dense
  | rung == Zippel = viaIntegers Sparse
  | otherwise = gcdPrs rung p q
  where
    viaIntegers strategy = normal (Multi.mapCoefficients fromIntegerCoefficient (gcdIntegers strategy (integerAssociate p) (integerAssociate q)))

-- | 'gcdWith' over ℤ by a modular rung: the monomial contents and the
-- integer contents divided out, as 'gcdPrs' divides out the monomial
-- contents, and their GCDs multiplied back.
gcdIntegers :: (Ord v, MonomialOrder ord) => Strategy -> Multi v ord Integer -> Multi v ord Integer -> Multi v ord Integer
gcdIntegers strategy p q
  | Multi.isZero p = normal q
  | Multi.isZero q = normal p
  | otherwise =
      let q' = Multi.withVars (Multi.multiVars p) q
          layout = Multi.multiVars q'
          p' = Multi.withVars layout p
          vs = Multi.varList layout
          mp = leastExponents vs p'
          mq = leastExponents vs q'
          shared = monomial (zip vs (zipWith min mp mq))
          primitive r m =
            let r' = divideExactly r (monomial (zip vs m))
                c = foldl' gcd 0 (Multi.coefficients r')
             in (c, Multi.mapCoefficients (`div` c) r')
          (cp, pp) = primitive p' mp
          (cq, qq) = primitive q' mq
       in normal . Multi.withVars layout $
            Multi.scale (gcd cp cq) shared S.* gcdModular strategy pp qq

-- | 'gcdWith' by a PRS rung, over any coefficient domain.
gcdPrs :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Rung -> Multi v ord a -> Multi v ord a -> Multi v ord a
gcdPrs rung p q
  | Multi.isZero p = normal q
  | Multi.isZero q = normal p
  | otherwise =
      let -- each reindexed once: q to p's variables and its extras, p to that
          q' = Multi.withVars (Multi.multiVars p) q
          layout = Multi.multiVars q'
          p' = Multi.withVars layout p
          vs = Multi.varList layout
          -- each operand's monomial content, x^μ, and the GCD's, x^min(μp, μq)
          mp = leastExponents vs p'
          mq = leastExponents vs q'
          shared = monomial (zip vs (zipWith min mp mq))
       in if all (== 0) mp && all (== 0) mq
            then gcdPrimitive rung layout p' q'
            else
              normal . Multi.withVars layout $
                shared S.* gcdPrimitive rung layout (divideExactly p' (monomial (zip vs mp))) (divideExactly q' (monomial (zip vs mq)))

-- | 'gcdWith' of aligned operands. With their monomial contents divided out,
-- as 'gcdWith' does, no variable divides both, and a degree is a length of
-- the recursive view: @x^(2^40) (1 + x)@ is not 2^40 coefficients long.
gcdPrimitive :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Rung -> Multi.Vars v -> Multi v ord a -> Multi v ord a -> Multi v ord a
gcdPrimitive rung layout p q =
  let degree v = max (fromMaybe 0 (Multi.degreeIn v p)) (fromMaybe 0 (Multi.degreeIn v q))
      -- the occurring variables, each with its degree
      occurring = [(d, v) | v <- Multi.varList layout, let d = degree v, d > 0]
   in case viaNonEmpty (minimumOn1 fst) occurring of
        Nothing -> Multi.constant (normal (E.gcd (Multi.leadingCoefficient p) (Multi.leadingCoefficient q)))
        _
          -- a constant against anything: the GCD of the coefficients
          | Multi.termCount p == 1 || Multi.termCount q == 1 ->
              Multi.constant (normal (foldl' E.gcd S.zero (Multi.coefficients p <> Multi.coefficients q)))
        Just (_, v)
          -- one variable: a PRS over the coefficients themselves, not over
          -- constant polynomials, each operation on which allocates a map
          | [_] <- occurring ->
              normal . Multi.withVars layout . fromUni v $ gcdUniPrs rung (toUni p) (toUni q)
          | otherwise ->
              normal . Multi.withVars layout . Multi.fromRecursive v $
                gcdUniPrs rung (Multi.asRecursive v p) (Multi.asRecursive v q)
  where
    -- the first of least degree, so that ties keep the layout's order
    minimumOn1 f (x :| xs) = foldl' (\a b -> if f b < f a then b else a) x xs

-- | A polynomial in one variable as its dense coefficients. 'Multi.toTerms'
-- lists the terms by ascending exponent, the gaps between them zeros.
toUni :: (Eq a, S.Semiring a) => Multi v ord a -> Uni a
toUni p = Uni.fromCoefficients (go 0 [(sum (snd <$> es), c) | (es, c) <- Multi.toTerms p])
  where
    go _ [] = []
    go i ts@((e, c) : rest)
      | i == e = c : go (i + 1) rest
      | otherwise = S.zero : go (i + 1) ts

-- | 'toUni''s inverse, in the variable @v@.
fromUni :: (Ord v, MonomialOrder ord, Eq a, S.Semiring a) => v -> Uni a -> Multi v ord a
fromUni v u = Multi.fromTerms [([(v, i)], c) | (i, c) <- zip [0 ..] (Uni.coefficients u)]

-- | Each variable's least exponent over a polynomial's terms: the exponents
-- of its monomial content. Zero for the zero polynomial.
leastExponents :: (Eq v) => [v] -> Multi v ord a -> [Word]
leastExponents vs p = case Multi.toTerms p of
  [] -> 0 <$ vs
  ts -> [foldl' min maxBound [sum [e | (w, e) <- es, w == v] | (es, _) <- ts] | v <- vs]

-- | A monomial with coefficient one.
monomial :: (Ord v, MonomialOrder ord, Eq a, S.Semiring a) => [(v, Word)] -> Multi v ord a
monomial es = Multi.fromTerms [(es, S.one)]

-- | The exclusive bound on a polynomial's degree in any one variable, its
-- monomial content divided out, that the builtins give 'gcdWith' and the
-- other algorithms over the recursive view: WL 15.0.1's, past which
-- @PolynomialGCD@ issues @PolynomialGCD::lrgexp@ and @Cancel@ and
-- @Together@ stay unevaluated (§5.4). The recursive view is dense in its
-- variable, so it is also a bound on a length.
denseDegreeLimit :: Word
denseDegreeLimit = 2 ^ (20 :: Int)

-- | Whether every variable's degree is below 'denseDegreeLimit', as it
-- stands: for an algorithm over the recursive view that does not divide out
-- a monomial content, as a resultant's or Yun's do not.
withinDenseLimit :: (Eq v) => Multi v ord a -> Bool
withinDenseLimit p = all (\v -> fromMaybe 0 (Multi.degreeIn v p) < denseDegreeLimit) (Multi.varList (Multi.multiVars p))

-- | Whether 'gcdWith' takes these operands within 'denseDegreeLimit': each
-- one's degrees, its monomial content divided out, below it.
-- @PolynomialGCD[x^2 + x^(2^20 + 1), x^3]@ does, and
-- @PolynomialGCD[1 + x^(2^20), x]@ does not, as in WL.
gcdFits :: (Eq v) => Multi v ord a -> Multi v ord a -> Bool
gcdFits p q = fits p && fits q
  where
    fits r =
      let vs = Multi.varList (Multi.multiVars r)
       in and (zipWith (\v m -> fromMaybe 0 (Multi.degreeIn v r) - m < denseDegreeLimit) vs (leastExponents vs r))

-- | The default rung's multivariate GCD, which is 'E.gcd' on 'Multi'.
gcdMulti :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Multi v ord a -> Multi v ord a -> Multi v ord a
gcdMulti = gcdPrs Subresultant

-- | The rung the builtins take for two operands (§5.4, §8.5): Zippel's when
-- two or more variables occur in them, the subresultant PRS's in one. §8.5
-- measured the modular rungs 4–5× faster at total degree 3 in three
-- variables and 75× at 5, and even at 2; in ℤ[x] the subresultant rung
-- is 2–5× faster at every degree to 96, its sequence short and its
-- coefficients small.
dispatch :: (Ord v) => Multi v ord a -> Multi v ord a -> Rung
dispatch p q = if length (ordNub (Multi.occurring p <> Multi.occurring q)) >= 2 then Zippel else Subresultant

-- | The GCD over ℚ by one rung, computed over ℤ: each operand's
-- denominators cleared, the rung run on the integer polynomials, and the
-- result made unit normal over ℚ, so that it is @gcdWith@'s answer. Over ℚ
-- every coefficient operation reduces a fraction by an integer GCD; over ℤ
-- none does, and §8.5's trivariate GCDs run ten times faster.
gcdRational :: (Ord v, MonomialOrder ord) => Rung -> Multi v ord Q -> Multi v ord Q -> Multi v ord Q
gcdRational rung p q = normal (Multi.mapCoefficients fromInteger (gcdWith rung (overIntegers p) (overIntegers q)))

-- | A polynomial over ℚ times the LCM of its denominators, over ℤ.
overIntegers :: Multi v ord Q -> Multi v ord Integer
overIntegers = snd . clearDenominators

-- | The LCM of a polynomial's denominators, and the polynomial times it, over
-- ℤ.
clearDenominators :: Multi v ord Q -> (Integer, Multi v ord Integer)
clearDenominators p =
  let d = foldl' lcm 1 [denominator c | Q c <- Multi.coefficients p]
   in (d, Multi.mapCoefficients (\(Q c) -> numerator (c * fromInteger d)) p)

-- | The content with respect to a variable: the GCD of the coefficients of
-- its powers, a polynomial in the others.
contentIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a
contentIn v = content . Multi.asRecursive v

-- | The primitive part with respect to a variable.
primitivePartIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a
primitivePartIn v = snd . contentAndPrimitivePartIn v

-- | 'contentIn' and 'primitivePartIn' together, the recursive view and the
-- content computed once.
contentAndPrimitivePartIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> (Multi v ord a, Multi v ord a)
contentAndPrimitivePartIn v p =
  let r = Multi.asRecursive v p
      c = content r
   in (c, Multi.withVars (Multi.multiVars p) (Multi.fromRecursive v (divideBy c r)))

-- | The rational content of a polynomial over ℚ: the GCD of the numerators
-- over the LCM of the denominators, signed so that the quotient's leading
-- coefficient is positive, which makes the quotient a primitive polynomial
-- over ℤ. Zero for zero.
rationalContent :: Multi v ord Q -> Q
rationalContent p =
  let c = rationalGcd (Multi.coefficients p)
   in if Multi.leadingCoefficient p < 0 then negate c else c

-- | The non-negative GCD of rationals: the GCD of the numerators over the LCM
-- of the denominators. Zero for none.
rationalGcd :: [Q] -> Q
rationalGcd = \case
  [] -> 0
  cs -> fromInteger (foldl' gcd 0 [numerator c | Q c <- cs]) / fromInteger (foldl' lcm 1 [denominator c | Q c <- cs])
