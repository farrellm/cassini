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
-- integer roots of a polynomial over it: 'SummationField', in
-- "Cassini.Summation.Field".
--
-- No 'Expr' here (§1.2): writing @y(n) t(n)@ as a closed form is the
-- builtin's job, and needs @Pochhammer@ and @Gamma@ (D21).
module Cassini.Summation.Gosper
  ( GosperForm (..),
    gosperForm,
    degreeCandidates,
    polynomialSolution,
    solveUpTo,
    gosper,
  )
where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Summation.Field (SummationField (..))
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)
-- >>> import Cassini.Algebra.Rational (Q)

-- | The canonical factorization (5.2.3) of a ratio, @r(n) = a(n) c(n+1) /
-- (b(n) c(n))@, with @gcd(a(n), b(n+h)) = 1@ for every @h ∈ ℕ@ and @b@, @c@
-- monic (Theorem 5.3.1).
data GosperForm k = GosperForm
  { formA :: Uni k,
    formB :: Uni k,
    formC :: Uni k
  }
  deriving stock (Eq, Show)

-- | Step 2: the factorization of the ratio @num / den@, both non-zero.
--
-- Example 5.3.2:
--
-- >>> let GosperForm a b c = gosperForm (fromCoefficients [3, 1 :: Q]) (fromCoefficients [0, 1, 1])
-- >>> map coefficients [a, b, c]
-- [[1 % 1],[0 % 1,1 % 1],[2 % 1,3 % 1,1 % 1]]
gosperForm :: (SummationField k) => Uni k -> Uni k -> GosperForm k
gosperForm num den =
  let g = Uni.gcdMonic num den
      f0 = E.quot num g
      g0 = E.quot den g
      f1 = normal f0
      g1 = normal g0
      z = Uni.leadingCoefficient f0 `E.quot` Uni.leadingCoefficient g0
      (ss, p, q) = shiftFactors f1 g1
      c = S.product [Uni.translate (S.fromIntegral (negate j)) s | (h, s) <- ss, j <- [1 .. h]]
   in GosperForm (Uni.scale z p) q c

-- | Step 3.1: the candidates for the degree of a polynomial solution of
-- (5.2.6), @a(n) x(n+1) − b(n−1) x(n) = c(n)@, that are in ℕ, ascending.
--
-- Example 5.4.1, @a = n@, @b = n + 2@, @c = 1@: both of Case 2's.
--
-- >>> degreeCandidates (GosperForm (fromCoefficients [0, 1 :: Q]) (fromCoefficients [2, 1]) (fromCoefficients [1]))
-- [0,1]
degreeCandidates :: (SummationField k) => GosperForm k -> [Integer]
degreeCandidates (GosperForm a b c)
  | not (caseTwo a b) =
      [d | let d = degree c - max (degree a) (degree b), d >= 0]
  | otherwise =
      let k = degree a
          lambda = Uni.leadingCoefficient a
          bigA = coefficientAt (k - 1) a
          -- the coefficient of nᵏ⁻¹ in b(n − 1)
          bigB = coefficientAt (k - 1) b S.- S.fromIntegral k S.* lambda
       in sortNub (filter (>= 0) (degree c - k + 1 : maybeToList (asInteger ((bigB S.- bigA) `E.quot` lambda))))

-- | Case 2 of §5.4: @a@ and @b@ of one degree with one leading coefficient.
caseTwo :: (Eq k, S.Semiring k) => Uni k -> Uni k -> Bool
caseTwo a b = degree a == degree b && Uni.leadingCoefficient a == Uni.leadingCoefficient b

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
-- @O(d²)@ operations. With
-- @L(x) = a(n) x(n+1) − b(n−1) x(n)@, every @L(nⁱ)@ has its top coefficient
-- in row @i + s@: @s = max(deg a, deg b)@ in Cases 1 and 2a, where that
-- coefficient is never zero, and @s = k − 1@ in Case 2b, where it is
-- @λ(i − (B − A)/λ)@ and vanishes at one @i@ at most. That unknown is carried
-- as a parameter @t@, the residual @c − L(x)@ as @R₀ + t R₁@; what is left of
-- it after the last column is the rows no column has a pivot in, and must
-- vanish, which fixes @t@ or leaves it free, and then zero.
polynomialSolution :: (SummationField k) => GosperForm k -> Maybe (Uni k)
polynomialSolution form = solveFrom (shiftedB form) form

-- | 'polynomialSolution' given @b(n−1)@, which 'gosper' shares.
solveFrom :: (SummationField k) => Uni k -> GosperForm k -> Maybe (Uni k)
solveFrom b1 form = asum [solveWith b1 form d | d <- degreeCandidates form]

-- | A solution of (5.2.6) of degree at most @d@, by the triangular solve
-- 'polynomialSolution' describes; 'Nothing' when there is none.
solveUpTo :: (SummationField k) => GosperForm k -> Integer -> Maybe (Uni k)
solveUpTo form = solveWith (shiftedB form) form

-- | @b(n−1)@.
shiftedB :: (Eq k, S.Ring k) => GosperForm k -> Uni k
shiftedB form = Uni.translate (S.negate S.one) form.formB

-- | The triangular solve for degree at most @d@, given @b(n−1)@. Each
-- column @L(nⁱ) = a(n) (n + 1)ⁱ − b(n−1) nⁱ@ is built when its step needs
-- it, and is garbage after: candidates do not share them, which at degree
-- 60 cost more in retention than it saved.
solveWith :: (SummationField k) => Uni k -> GosperForm k -> Integer -> Maybe (Uni k)
solveWith b1 (GosperForm a b c) d = do
  let s
        | caseTwo a b = degree a - 1
        | otherwise = max (degree a) (degree b)
      column i = a S.* binomialRow i S.- Uni.shifted (fromInteger i) S.one b1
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
binomialRow i = Uni.fromCoefficients (map S.fromIntegral (scanl (\acc j -> acc * (i - j) `div` (j + 1)) 1 [0 .. i - 1]))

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
          b1 = shiftedB form
      x <- solveFrom b1 form
      pure (Uni.lowestTerms (b1 S.* x) form.formC)

-- * Degrees and coefficients

-- | The degree, @−1@ for zero, which no caller passes.
degree :: Uni k -> Integer
degree = maybe (-1) toInteger . Uni.degree

-- | The coefficient of @nʲ@; zero below zero and above the degree.
coefficientAt :: (S.Semiring k) => Integer -> Uni k -> k
coefficientAt j p
  | j < 0 = S.zero
  | otherwise = Uni.coefficient (fromInteger j) p
