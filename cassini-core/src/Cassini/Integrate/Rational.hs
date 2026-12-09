-- | The integration of rational functions over ℚ (DESIGN.md §6.2, tier 2):
-- Hermite reduction for the rational part, then the Lazard–Rioboo–Trager
-- algorithm for the logarithmic part.
--
-- Source: @references/papers/textbooks/bronstein2005_*.pdf@ ch. 2: §2.2
-- (@HermiteReduce@, Mack's linear version), §2.5 (Theorem 2.5.1 and
-- @IntRationalLogPart@, the Lazard–Rioboo–Trager algorithm) and
-- @IntegrateRationalFunction@ after it, which this module's
-- 'integrateRational' is.
--
-- The answer is total. Every rational function has an antiderivative that
-- is a rational function plus a sum of logarithms with algebraic constant
-- coefficients, and the logarithmic part is returned as formal sums over
-- the roots of polynomials over ℚ, so no algebraic number is ever
-- constructed: @(R(t), S(t, x))@ stands for
-- @Σ_{α : R(α) = 0} α log S(α, x)@.
module Cassini.Integrate.Rational
  ( Result (..),
    integrateRational,
    hermiteReduce,
    logPartOf,
    squarefreeDecomposition,
  )
where

import Cassini.Algebra.Rational (Q)
import Cassini.Poly.Resultant (prsSubresultant, resultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)

-- | An antiderivative: a rational part, plus a logarithmic part.
data Result = Result
  { -- | The rational part, numerator and denominator: coprime, the
    -- denominator monic.
    rationalPart :: (Uni Q, Uni Q),
    -- | The logarithmic part: each @(R(t), S(t, x))@ is
    -- @Σ_{α : R(α) = 0} α log S(α, x)@, @R@ squarefree and monic, and @S@ a
    -- polynomial in @x@, monic, whose coefficients are polynomials in @t@ of
    -- degree below @R@'s: the outer 'Uni' is in @x@, the inner in @t@. The
    -- roots of distinct @R@s are distinct.
    logPart :: [(Uni Q, Uni (Uni Q))]
  }
  deriving stock (Eq, Show)

-- | @∫ A/D dx@ for @D ≠ 0@ (Bronstein, @IntegrateRationalFunction@): the
-- polynomial part integrated term by term, the proper part reduced by
-- 'hermiteReduce', and the squarefree remainder's logarithms by
-- 'logPartOf'. A zero denominator is read as one, so the function is total.
--
-- Bronstein's Example 2.5.2: @∫ 36/(x⁵ − 2x⁴ − 2x³ + 4x² + x − 2)@ has
-- rational part @(12x + 6)/(x² − 1)@ and the logarithms over the roots of
-- @t² − 16@, of @x − 1/2 − 3t/8@:
--
-- >>> let r = integrateRational (fromCoefficients [36]) (fromCoefficients [-2, 1, 4, -2, -2, 1])
-- >>> let (n, d) = rationalPart r
-- >>> (coefficients n, coefficients d)
-- ([6 % 1,12 % 1],[(-1) % 1,0 % 1,1 % 1])
-- >>> [(coefficients q, map coefficients (coefficients s)) | (q, s) <- logPart r]
-- [([(-16) % 1,0 % 1,1 % 1],[[(-1) % 2,(-3) % 8],[1 % 1]])]
integrateRational :: Uni Q -> Uni Q -> Result
integrateRational a0 d0 =
  let d1 = if Uni.isZero d0 then S.one else d0
      (a, d) = Uni.lowestTerms a0 d1
      (p, a') = E.quotRem a d
      ((gn, gd), (hn, hd)) = hermiteReduce a' d
      -- h's numerator is already below its denominator in degree: the
      -- reduction keeps the integrand proper
      (q, r) = E.quotRem hn hd
      polynomial = antiderivative (p S.+ q)
      rational = Uni.lowestTerms (gn S.+ polynomial S.* gd) gd
   in Result {rationalPart = rational, logPart = if Uni.isZero r then [] else logPartOf r hd}

-- | The antiderivative of a polynomial with no constant term.
antiderivative :: Uni Q -> Uni Q
antiderivative p = Uni.fromCoefficients (0 : [c / fromIntegral k | (k, c) <- zip [1 :: Integer ..] (Uni.coefficients p)])

-- | Hermite reduction, Mack's linear version (Bronstein §2.2): for @D ≠ 0@
-- coprime to @A@, @(g, h)@ with @A/D = g′ + h@ and @h@'s denominator
-- squarefree, each a numerator and a monic denominator, in lowest terms.
-- The squarefree factorization of @D@ is computed along the way, one
-- deflation of @D⁻ = gcd(D, D′)@ per step: @D⁻@ loses a power of each
-- factor at each step, and @D* = D/D⁻@ is the squarefree part throughout.
--
-- Bronstein's Example 2.2.3:
--
-- >>> let ((gn, gd), (hn, hd)) = hermiteReduce (fromCoefficients [-8, 8, -4, 0, -24, 0, 0, 1]) (fromCoefficients [0, 0, 8, 0, 12, 0, 6, 0, 1])
-- >>> map coefficients [gn, gd, hn, hd]
-- [[4 % 1,6 % 1,8 % 1,3 % 1],[0 % 1,4 % 1,0 % 1,4 % 1,0 % 1,1 % 1],[1 % 1],[0 % 1,1 % 1]]
hermiteReduce :: Uni Q -> Uni Q -> ((Uni Q, Uni Q), (Uni Q, Uni Q))
hermiteReduce a0 d0 = go (Uni.scale (recip (Uni.leadingCoefficient d0)) a0) dMinus0 []
  where
    -- A/D is (A/lc D)/(D/lc D): the deflations take monic GCDs
    d = monic d0
    dMinus0 = Uni.gcdMonic d (Uni.derivative d)
    dStar = E.quot d dMinus0
    -- each step's B over its D⁻, collected; every D⁻ divides the first
    go a dMinus acc
      | degreeOf dMinus == 0 = (sumOver dMinus0 acc, Uni.lowestTerms a dStar)
      | otherwise =
          let dMinus2 = Uni.gcdMonic dMinus (Uni.derivative dMinus)
              dMinusStar = E.quot dMinus dMinus2
              (b, c) = diophantine (S.negate (E.quot (dStar S.* Uni.derivative dMinus) dMinus)) dMinusStar a
              a' = c S.- E.quot (Uni.derivative b S.* dStar) dMinusStar
           in go a' dMinus2 ((b, dMinus) : acc)
    sumOver common fs =
      Uni.lowestTerms (foldl' (S.+) S.zero [b S.* E.quot common den | (b, den) <- fs]) common

-- | @(s, t)@ with @s a + t b = c@ and @deg s < deg b@, for @a@ and @b@
-- coprime and @b@ non-constant (Bronstein's @ExtendedEuclidean@ in its
-- three-argument form, §1.3).
diophantine :: Uni Q -> Uni Q -> Uni Q -> (Uni Q, Uni Q)
diophantine a b c =
  let (s0, _) = Uni.extendedGcd a b
      s = E.rem (s0 S.* c) b
   in (s, E.quot (c S.- s S.* a) b)

-- | The logarithmic part of @∫ A/D@, for @D@ squarefree, @A@ coprime to it
-- and of lower degree (Bronstein §2.5, @IntRationalLogPart@, the
-- Lazard–Rioboo–Trager algorithm). The resultant
-- @R(t) = resultant_x(D, A − tD′)@ is decomposed into squarefree factors
-- @Qᵢ@, whose roots are the residues each taken at exactly @i@ zeros of
-- @D@. For @i = deg D@ the logarithm's argument is @D@; otherwise it is the
-- member of degree @i@ in @x@ of the subresultant PRS of @D@ and @A − tD′@,
-- made primitive in @x@ over ℚ[t] as Theorem 2.5.1 has it, and then
-- reduced modulo @Qᵢ@ and made monic there, its leading coefficient
-- being invertible modulo @Qᵢ@ (Bronstein, Exercise 2.7).
--
-- Bronstein's Example 2.5.1: the residues are the roots of @4t² + 1@, and
-- the argument @x³ + 2tx² − 3x − 4t@:
--
-- >>> let ls = logPartOf (fromCoefficients [6, 0, -3, 0, 1]) (fromCoefficients [4, 0, 5, 0, -5, 0, 1])
-- >>> [(coefficients q, map coefficients (coefficients s)) | (q, s) <- ls]
-- [([1 % 4,0 % 1,1 % 1],[[0 % 1,(-4) % 1],[(-3) % 1],[0 % 1,2 % 1],[1 % 1]])]
logPartOf :: Uni Q -> Uni Q -> [(Uni Q, Uni (Uni Q))]
logPartOf a d =
  [ (qi, s)
  | (i, qi) <- zip [1 ..] (squarefreeDecomposition r),
    degreeOf qi > 0,
    s <- argument i qi
  ]
  where
    t = Uni.monomial 1 S.one :: Uni Q
    overT = Uni.mapCoefficients Uni.constant :: Uni Q -> Uni (Uni Q)
    dT = overT d
    -- A − t D′, a polynomial in x over ℚ[t]
    aT = overT a S.- Uni.mapCoefficients (S.* t) (overT (Uni.derivative d))
    r = monic (resultant dT aT)
    prs = prsSubresultant dT aT
    -- Exactly one argument for each Qᵢ. For i < deg D, the proof of
    -- Theorem 2.5.1 shows that the i-th subresultant Sᵢ has degree exactly
    -- i in x, being a GCD of D and A − αD′ at each root α of Qᵢ, and so is
    -- similar to a unique member Rₘ, m ≥ 1, of degree i: a degree the PRS
    -- skips is never one at which R has a root. That is why there is no
    -- fallback here; one would be a wrong logarithm. pp_x(Rₘ) is Mulders'
    -- correction, the source's footnote to the theorem: Rₘ itself may vanish
    -- at α where Sᵢ does not.
    argument i qi
      | i == degreeOf d = [Uni.mapCoefficients Uni.constant (monic d)]
      | otherwise =
          [monicModulo qi (primitiveInX m) | m <- take 1 (filter (\m -> Uni.degree m == Just (fromIntegral i)) (drop 1 prs))]

-- | Over ℚ[t], a polynomial in @x@ divided by the GCD of its coefficients.
primitiveInX :: Uni (Uni Q) -> Uni (Uni Q)
primitiveInX s =
  let g = foldl' Uni.gcdMonic S.zero (Uni.coefficients s)
   in if Uni.isZero g then s else Uni.mapCoefficients (`E.quot` g) s

-- | Each coefficient reduced modulo @q@, then the polynomial made monic in
-- @x@ by the inverse of its leading coefficient modulo @q@.
monicModulo :: Uni Q -> Uni (Uni Q) -> Uni (Uni Q)
monicModulo q s =
  let reduced = Uni.mapCoefficients (`E.rem` q) s
      inverse = fst (Uni.extendedGcd (Uni.leadingCoefficient reduced) q)
   in Uni.mapCoefficients (\c -> E.rem (c S.* inverse) q) reduced

-- | The squarefree decomposition of a polynomial over ℚ by Yun's algorithm:
-- @[Q₁, Q₂, …, Qₖ]@, monic, pairwise coprime and squarefree, with
-- @p = lc(p) Q₁ Q₂² ⋯ Qₖᵏ@ and @Qₖ@ non-constant; empty for a constant.
--
-- >>> map coefficients (squarefreeDecomposition (fromCoefficients [0, 0, 1, 1]))
-- [[1 % 1,1 % 1],[0 % 1,1 % 1]]
squarefreeDecomposition :: Uni Q -> [Uni Q]
squarefreeDecomposition p
  | degreeOf p == 0 = []
  | otherwise =
      let p' = Uni.derivative p
          g = Uni.gcdMonic p p'
          c = E.quot p g
          dd = E.quot p' g S.- Uni.derivative c
       in dropTrailing (yun c dd)
  where
    yun c dd
      | degreeOf c == 0 = []
      | otherwise =
          let a = Uni.gcdMonic c dd
              c' = E.quot c a
              dd' = E.quot dd a S.- Uni.derivative c'
           in a : yun c' dd'
    dropTrailing = reverse . dropWhile ((== 0) . degreeOf) . reverse

-- | Divided by its leading coefficient; zero stays zero.
monic :: Uni Q -> Uni Q
monic p
  | Uni.isZero p = p
  | otherwise = Uni.scale (recip (Uni.leadingCoefficient p)) p

-- | The degree, zero for zero.
degreeOf :: Uni a -> Int
degreeOf = maybe 0 fromIntegral . Uni.degree
