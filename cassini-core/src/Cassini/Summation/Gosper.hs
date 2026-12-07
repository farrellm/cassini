-- | Gosper's algorithm: indefinite hypergeometric summation (DESIGN.md
-- §6.3).
--
-- Source: @references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf@
-- ch. 5: §5.2 (the reduction of @z(n+1) − z(n) = t(n)@ to
-- @r(n) y(n+1) − y(n) = 1@ (5.2.2) and to the polynomial equation (5.2.6),
-- Theorem 5.2.1), §5.3 (Step 2, the factorization (5.2.3) under (5.2.4), by
-- resultant, Theorem 5.3.1, and over ℚ by the factorization of §5.3's end,
-- which ℚ(v₁, …, vₖ) reaches at points)
-- and §5.4 (Step 3, the degree candidates and undetermined coefficients).
--
-- A hypergeometric term @t(n)@ enters as its ratio @r(n) = t(n+1)/t(n)@, a
-- rational function of @n@ over a field @k@ of characteristic zero, given by
-- numerator and denominator. The answer is the rational function
-- @y(n) = b(n−1) x(n) / c(n)@, so that @z(n) = y(n) t(n)@ satisfies
-- @z(n+1) − z(n) = t(n)@; 'Nothing' proves that no hypergeometric @z@ does.
-- The algorithm needs one thing of @k@ beyond its field operations, the
-- integer roots of a polynomial over it ('SummationField'): ℚ has them by
-- factoring over ℤ, and ℚ(v₁, …, vₖ) as the common roots of the
-- coefficients of each monomial in the vᵢ (§5.3, after Example 5.3.1's
-- argument, for a transcendental α).
--
-- No 'Expr' here (§1.2): writing @y(n) t(n)@ as a closed form is the
-- builtin's job, and needs @Pochhammer@ and @Gamma@ (D21).
module Cassini.Summation.Gosper
  ( SummationField (..),
    resultantShifts,
    GosperForm (..),
    gosperForm,
    degreeCandidates,
    polynomialSolution,
    solveUpTo,
    gosper,
    shift,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Fraction (Frac, constantValue, denominatorOf, numeratorOf)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Poly.Factor (factorUni)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (resultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)
-- >>> import Cassini.Algebra.Rational (Q)

-- | A coefficient field Gosper's algorithm can run over: a field of
-- characteristic zero in which the integer roots of a polynomial can be
-- found.
class (Eq k, Field k, UnitNormal k) => SummationField k where
  -- | The distinct integer roots of a non-zero polynomial, ascending.
  integerRoots :: Uni k -> [Integer]

  -- | The element, if it is an integer.
  asInteger :: k -> Maybe Integer

  -- | Step 2.1, the dispersion set: the @h ∈ ℕ@ at which @f(n)@ and
  -- @g(n+h)@ have a common factor, ascending, for @f@ and @g@ non-zero. By
  -- default 'resultantShifts'.
  dispersionSet :: Uni k -> Uni k -> [Integer]
  dispersionSet = resultantShifts

-- | The integer roots are the linear factors over ℤ with a root in ℤ. The
-- dispersion set is found from the factors of @f@ and @g@ over ℤ, not their
-- resultant (§5.3's end): an irreducible @u@ of degree @m@ is @v(n+h)@ only
-- if their leading coefficients agree and
-- @h = (u_{m−1} − v_{m−1})/(m v_m)@, which leaves one shift to check per
-- pair. Over ℤ, primitive with positive leading coefficients, the two are
-- then equal.
--
-- >>> integerRoots (fromCoefficients [6, -5, 1 :: Q])
-- [2,3]
--
-- >>> dispersionSet (fromCoefficients [0, 1 :: Q]) (fromCoefficients [-3, 0, 1])
-- []
--
-- >>> dispersionSet (fromCoefficients [2, 3, 1 :: Q]) (fromCoefficients [-2, 1])
-- [3,4]
instance SummationField Q where
  integerRoots p =
    sortNub [r | (f, _) <- snd (factorUni (clearDenominators p)), [b, a] <- [Uni.coefficients f], (r, 0) <- [negate b `divMod` a]]
  asInteger (Q r) = if denominator r == 1 then Just (numerator r) else Nothing
  dispersionSet f g =
    let factors p = [u | (u, _) <- snd (factorUni (clearDenominators p))]
     in sortNub [h | u <- factors f, v <- factors g, Just h <- [shiftBetween u v]]
    where
      shiftBetween u v = do
        m <- toInteger <$> Uni.degree u
        guard (m > 0 && Uni.degree u == Uni.degree v && Uni.leadingCoefficient u == Uni.leadingCoefficient v)
        let (h, r) = (coefficientAt (m - 1) u - coefficientAt (m - 1) v) `divMod` (m * Uni.leadingCoefficient v)
        guard (r == 0 && h >= 0 && shift h v == u)
        pure h

-- | The polynomial over ℤ with the same roots: scaled by the LCM of the
-- denominators.
clearDenominators :: Uni Q -> Uni Integer
clearDenominators p =
  let cs = Uni.coefficients p
      d = foldl' lcm 1 [denominator c | Q c <- cs]
   in Uni.fromCoefficients [numerator (c * fromInteger d) | Q c <- cs]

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
-- 'gosperForm' takes the GCD at each shift, and at that one it is 1. The
-- sets at two points are intersected, which drops most of those. The points
-- are a fixed sequence; if twenty fail, the resultant is used.
instance (Ord v) => SummationField (Frac v) where
  dispersionSet f g = case mapMaybe atPoint points of
    (f1, g1) : (f2, g2) : _ -> let s2 = dispersionSet f2 g2 in filter (`elem` s2) (dispersionSet f1 g1)
    _ -> resultantShifts f g
    where
      parameters = sortNub [x | c <- Uni.coefficients f <> Uni.coefficients g, m <- [numeratorOf c, denominatorOf c], (xs, _) <- Multi.toTerms m, (x, _) <- xs]
      points = [Map.fromList (zip parameters [fromInteger (2 + 37 * j + 101 * m) | m <- [0 ..]]) | j <- [0 .. 19]]
      atPoint pt = (,) <$> valueAt pt f <*> valueAt pt g
      valueAt pt p = do
        cs <- traverse (fractionAt pt) (Uni.coefficients p)
        let q = Uni.fromCoefficients cs
        q <$ guard (Uni.degree q == Uni.degree p)
      fractionAt pt c = do
        let d = polynomialAt pt (denominatorOf c)
        guard (d /= 0)
        pure (polynomialAt pt (numeratorOf c) / d)
      polynomialAt pt m = sum [q * product [Map.findWithDefault 0 x pt ^ e | (x, e) <- xs] | (xs, q) <- Multi.toTerms m]
  integerRoots p =
    let cs = Uni.coefficients p
        l = foldl' (\acc c -> E.lcm acc (denominatorOf c)) S.one cs
        numerators = [numeratorOf c S.* divideExactly l (denominatorOf c) | c <- cs]
        byMonomial =
          Map.fromListWith
            (<>)
            [(Map.fromList m, [(i, q)]) | (i, n) <- zip [0 :: Word ..] numerators, (m, q) <- Multi.toTerms n]
     in integerRoots (foldl' gcdField S.zero [Uni.fromTerms ts | ts <- Map.elems byMonomial])
  asInteger x = constantValue x >>= asInteger

-- | The canonical factorization (5.2.3) of a ratio, @r(n) = a(n) c(n+1) /
-- (b(n) c(n))@, with @gcd(a(n), b(n+h)) = 1@ for every @h ∈ ℕ@ and @b@, @c@
-- monic (Theorem 5.3.1).
data GosperForm k = GosperForm
  { formA :: Uni k,
    formB :: Uni k,
    formC :: Uni k
  }
  deriving stock (Eq, Show)

-- | @p(n + s)@, by Horner's rule.
--
-- >>> coefficients (shift 1 (fromCoefficients [0, 0, 1 :: Q]))
-- [1 % 1,2 % 1,1 % 1]
shift :: (Eq k, S.Ring k) => k -> Uni k -> Uni k
shift s p = foldr (\c acc -> Uni.constant c S.+ acc S.* linear) S.zero (Uni.coefficients p)
  where
    linear = Uni.fromCoefficients [s, S.one]

-- | Step 2: the factorization of the ratio @num / den@, both non-zero.
--
-- Example 5.3.2:
--
-- >>> let GosperForm a b c = gosperForm (fromCoefficients [3, 1 :: Q]) (fromCoefficients [0, 1, 1])
-- >>> map coefficients [a, b, c]
-- [[1 % 1],[0 % 1,1 % 1],[2 % 1,3 % 1,1 % 1]]
gosperForm :: (SummationField k) => Uni k -> Uni k -> GosperForm k
gosperForm num den =
  let g = gcdField num den
      f0 = E.quot num g
      g0 = E.quot den g
      z = Uni.leadingCoefficient f0 `E.quot` Uni.leadingCoefficient g0
      (p, q, ss) = foldl' step (normal f0, normal g0, []) (dispersionSet (normal f0) (normal g0))
      step (pj, qj, acc) h =
        let s = gcdField pj (shift (fromInteger' h) qj)
         in (E.quot pj s, E.quot qj (shift (fromInteger' (negate h)) s), (s, h) : acc)
      c = S.product [shift (fromInteger' (negate j)) s | (s, h) <- ss, j <- [1 .. h]]
   in GosperForm (Uni.scale z p) q c

-- | Step 2.1 as §5.3 gives it, the default 'dispersionSet': the
-- non-negative integer roots of @Resultantₙ(f(n), g(n+h))@, ascending, with
-- @f@ and @g@ replaced by their squarefree parts, which have the same
-- irreducible factors.
--
-- >>> resultantShifts (fromCoefficients [2, 3, 1 :: Q]) (fromCoefficients [-2, 1])
-- [3,4]
resultantShifts :: (SummationField k) => Uni k -> Uni k -> [Integer]
resultantShifts f g
  | degree f == 0 || degree g == 0 = []
  | otherwise =
      let overH = Uni.mapCoefficients Uni.constant
          h = Uni.monomial 1 S.one
          r = resultant (overH (squarefreePart f)) (shift h (overH (squarefreePart g)))
       in filter (>= 0) (integerRoots r)

-- | Step 3.1: the candidates for the degree of a polynomial solution of
-- (5.2.6), @a(n) x(n+1) − b(n−1) x(n) = c(n)@, that are in ℕ, ascending.
--
-- Example 5.4.1, @a = n@, @b = n + 2@, @c = 1@: both of Case 2's.
--
-- >>> degreeCandidates (GosperForm (fromCoefficients [0, 1 :: Q]) (fromCoefficients [2, 1]) (fromCoefficients [1]))
-- [0,1]
degreeCandidates :: (SummationField k) => GosperForm k -> [Integer]
degreeCandidates (GosperForm a b c)
  | degree a /= degree b || Uni.leadingCoefficient a /= Uni.leadingCoefficient b =
      [d | let d = degree c - max (degree a) (degree b), d >= 0]
  | otherwise =
      let k = degree a
          lambda = Uni.leadingCoefficient a
          bigA = coefficientAt (k - 1) a
          bigB = coefficientAt (k - 1) (shift (S.negate S.one) b)
       in sortNub (filter (>= 0) (degree c - k + 1 : maybeToList (asInteger ((bigB S.- bigA) `E.quot` lambda))))

-- | Step 3.2: a polynomial solution of (5.2.6) of degree at most the largest
-- candidate, by undetermined coefficients; the unknown a solution leaves
-- free is zero. 'Nothing' when there is none. Any solution is non-zero,
-- since @c@ is.
--
-- The candidates are tried ascending, the first solution taken: Case 2b's
-- @(B − A)/λ@ can be large when the solution's degree is the other
-- candidate. The answer is the one the largest bound gives: with that bound,
-- the unknowns above a smaller one have non-zero pivots, so a solution
-- within the smaller bound is the one that forces them to zero, and the
-- free unknown, if within it, is treated alike.
--
-- The system is triangular, so it is solved from the top degree down, in
-- @O(d²)@ operations rather than Gauss–Jordan's @O(d³)@. With
-- @L(x) = a(n) x(n+1) − b(n−1) x(n)@, every @L(nⁱ)@ has its top coefficient
-- in row @i + s@: @s = max(deg a, deg b)@ in Cases 1 and 2a, where that
-- coefficient is never zero, and @s = k − 1@ in Case 2b, where it is
-- @λ(i − (B − A)/λ)@ and vanishes at one @i@ at most. That unknown is carried
-- as a parameter @t@, the residual @c − L(x)@ as @R₀ + t R₁@; what is left of
-- it after the last column is the rows no column has a pivot in, and must
-- vanish, which fixes @t@ or leaves it free, and then zero.
polynomialSolution :: (SummationField k) => GosperForm k -> Maybe (Uni k)
polynomialSolution form = asum [solveUpTo form d | d <- degreeCandidates form]

-- | A solution of (5.2.6) of degree at most @d@, by the triangular solve
-- 'polynomialSolution' describes; 'Nothing' when there is none.
solveUpTo :: (SummationField k) => GosperForm k -> Integer -> Maybe (Uni k)
solveUpTo (GosperForm a b c) d = do
  let b1 = shift (S.negate S.one) b
      s
        | degree a /= degree b || Uni.leadingCoefficient a /= Uni.leadingCoefficient b = max (degree a) (degree b)
        | otherwise = degree a - 1
      column i = a S.* binomialRow i S.- b1 S.* Uni.monomial (fromInteger i) S.one
      step (!r0, !r1, xs, free) i
        | pivot /= S.zero =
            let !u0 = coefficientAt (i + s) r0 `E.quot` pivot
                !u1 = coefficientAt (i + s) r1 `E.quot` pivot
             in (strict (r0 S.- Uni.scale u0 col), strict (r1 S.- Uni.scale u1 col), (u0, u1) : xs, free)
        | free = (r0, r1, (S.zero, S.zero) : xs, free)
        | otherwise = (r0, strict (r1 S.- col), (S.zero, S.one) : xs, True)
        where
          col = column i
          pivot = coefficientAt (i + s) col
      (rest0, rest1, unknowns, _) = foldl' step (c, S.zero, [], False) [d, d - 1 .. 0]
  t <-
    if Uni.isZero rest1
      then S.zero <$ guard (Uni.isZero rest0)
      else
        let t = S.negate (coefficientAt (degree rest1) rest0) `E.quot` Uni.leadingCoefficient rest1
         in t <$ guard (Uni.isZero (rest0 S.+ Uni.scale t rest1))
  pure (Uni.fromCoefficients [u0 S.+ t S.* u1 | (u0, u1) <- unknowns])

-- | The polynomial with every coefficient evaluated, so that a residual
-- built step by step does not hold each earlier one through a thunk.
strict :: Uni k -> Uni k
strict p = foldr seq () (Uni.coefficients p) `seq` p

-- | @(n + 1)ⁱ@, its coefficients the binomial coefficients.
binomialRow :: (Eq k, S.Ring k) => Integer -> Uni k
binomialRow i = Uni.fromCoefficients (map fromInteger' (scanl (\acc j -> acc * (i - j) `div` (j + 1)) 1 [0 .. i - 1]))

-- | Gosper's algorithm: for the ratio @r(n) = num / den@ of a hypergeometric
-- term @t(n)@, the rational function @y(n) = b(n−1) x(n) / c(n)@ as
-- numerator and monic denominator, coprime, such that @z(n) = y(n) t(n)@
-- satisfies @z(n+1) − z(n) = t(n)@; 'Nothing' if no hypergeometric term
-- does, or if @num@ or @den@ is zero.
--
-- Example 5.5.2, @t(n) = n · n!@ with @r(n) = (n + 1)² / n@: @y(n) = 1/n@,
-- so @z(n) = n!@.
--
-- >>> fmap (\(p, q) -> (coefficients p, coefficients q)) (gosper (fromCoefficients [1, 2, 1 :: Q]) (fromCoefficients [0, 1]))
-- Just ([1 % 1],[0 % 1,1 % 1])
--
-- Example 5.5.1, @t(n) = n!@: no hypergeometric antidifference.
--
-- >>> gosper (fromCoefficients [1, 1 :: Q]) (fromCoefficients [1])
-- Nothing
gosper :: (SummationField k) => Uni k -> Uni k -> Maybe (Uni k, Uni k)
gosper num den
  | Uni.isZero num || Uni.isZero den = Nothing
  | otherwise = do
      let form = gosperForm num den
      x <- polynomialSolution form
      pure (lowestTerms (shift (S.negate S.one) form.formB S.* x) form.formC)

-- * Over a field

-- | @n / d@ with the GCD divided out and @d@ monic.
lowestTerms :: (Eq k, Field k, UnitNormal k) => Uni k -> Uni k -> (Uni k, Uni k)
lowestTerms n d =
  let g = gcdField n d
      n' = E.quot n g
      d' = E.quot d g
      u = Uni.leadingCoefficient d'
   in (Uni.scale (S.one `E.quot` u) n', Uni.scale (S.one `E.quot` u) d')

-- | The monic GCD, by Euclid's algorithm; zero for two zeros.
gcdField :: (Eq k, Field k, UnitNormal k) => Uni k -> Uni k -> Uni k
gcdField a b
  | Uni.isZero b = normal a
  | otherwise = gcdField b (E.rem a b)

-- | @f / gcd(f, f′)@, with the same irreducible factors as @f@.
squarefreePart :: (Eq k, Field k, UnitNormal k) => Uni k -> Uni k
squarefreePart f = E.quot f (gcdField f (Uni.derivative f))

-- | The degree, @−1@ for zero, which no caller passes.
degree :: Uni k -> Integer
degree = maybe (-1) toInteger . Uni.degree

-- | The coefficient of @nʲ@; zero below zero and above the degree.
coefficientAt :: (S.Semiring k) => Integer -> Uni k -> k
coefficientAt j p
  | j < 0 = S.zero
  | otherwise = fromMaybe S.zero (listToMaybe (drop (fromInteger j) (Uni.coefficients p)))

-- | An integer in the field.
fromInteger' :: (S.Ring k) => Integer -> k
fromInteger' = S.fromIntegral
