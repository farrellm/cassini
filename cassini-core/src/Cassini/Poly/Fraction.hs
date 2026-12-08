-- | ℚ(v₁, …, vₖ), rational functions in named variables as a coefficient
-- field (DESIGN.md §5.3, §6.3).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §2.3 (the field of quotients of an integral domain, and the canonical
-- form of its elements by a unit normal GCD).
--
-- A 'Frac' is a numerator and a denominator in @'Multi' v 'Lex' 'Q'@,
-- reduced by their GCD and scaled so that the denominator's leading
-- coefficient is one. Which term leads depends on the layout (§5.2), so the
-- leading term is taken with the denominator's variables in ascending
-- order, whatever its own layout: one function has one numerator and one
-- denominator, and 'Eq' compares them.
--
-- Every operation reduces by a multivariate GCD, so this is a field for
-- the parameters of an algorithm, not for heavy arithmetic: it is what
-- Gosper's algorithm (§6.3) needs for a summand such as @Binomial[n, k]@,
-- hypergeometric in @k@ over ℚ(n).
module Cassini.Poly.Fraction
  ( Frac,
    fraction,
    fromPolynomial,
    variable,
    numeratorOf,
    denominatorOf,
    constantValue,
    parameters,
    evaluate,
    polynomialLcm,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Rational (Q)
import Cassini.Poly.GCD (Rung (..), dispatch, gcdFits, gcdRational)
import Cassini.Poly.Multi (Lex, Multi)
import Cassini.Poly.Multi qualified as Multi
import Data.Euclidean (Euclidean (..), Field, GcdDomain (..))
import Data.Semiring (Ring (..), Semiring (..))
import Data.Semiring qualified as S
import Text.Show (Show (showsPrec), showParen, showString)

-- | A rational function over ℚ: numerator and denominator coprime, the
-- denominator non-zero with leading coefficient one in lex order on its
-- variables ascending, and zero as @0/1@. Each keeps whatever layout it was
-- computed in; 'Multi''s 'Eq' aligns.
data Frac v = Frac !(Multi v Lex Q) !(Multi v Lex Q)
  deriving stock (Generic)

instance (NFData v) => NFData (Frac v)

-- | @n / d@ in lowest terms; zero when @d@ is, so that the function is total.
-- Nothing here divides by zero: 'divide' refuses it first.
fraction :: (Ord v) => Multi v Lex Q -> Multi v Lex Q -> Frac v
fraction n d
  | Multi.isZero n || Multi.isZero d = Frac S.zero S.one
  | Just c <- Multi.constantValue d = Frac (Multi.scale (recip c) n) S.one
  | otherwise =
      let g = gcdRational (rung n d) n d
          n' = divideExactly n g
          d' = divideExactly d g
          -- A variable that occurs only in the numerator has exponent zero
          -- in every term of the denominator, so it cannot change which leads.
          u = recip (Multi.leadingCoefficient (Multi.withVars (Multi.vars (sort (Multi.occurring d'))) d'))
       in Frac (Multi.scale u n') (Multi.scale u d')

-- | The GCD rung for a fraction's reduction: the dispatcher's (§5.4) for
-- operands of 16 terms or more between them, and the subresultant PRS's
-- below that, and for exponents past the dense limit, which it handles.
-- Small reductions are most of them, and Zippel's rung pays its primes and
-- interpolation on each: Gosper's sum over ℚ(b, c, d, e) took half as long
-- again by the dispatcher. At two factors over ℚ(a, b), the subresultant
-- PRS took over 120 s, and Zippel's 0.5 s.
rung :: (Ord v) => Multi v Lex Q -> Multi v Lex Q -> Rung
rung n d
  | Multi.termCount n + Multi.termCount d < 16 = Subresultant
  | otherwise = case dispatch n d of
      Subresultant -> Subresultant
      r -> if gcdFits n d then r else Subresultant

-- | The LCM of two polynomials over ℚ, up to a constant factor, by the GCD
-- rung 'fraction' takes for them; zero when either is. 'Multi''s own
-- 'lcm' always takes the subresultant PRS, which in two parameters can
-- take minutes where Zippel's rung takes a second (§5.3).
polynomialLcm :: (Ord v) => Multi v Lex Q -> Multi v Lex Q -> Multi v Lex Q
polynomialLcm p q
  | Multi.isZero p || Multi.isZero q = S.zero
  | otherwise = p S.* divideExactly q (gcdRational (rung p q) p q)

-- | A polynomial as a rational function.
fromPolynomial :: (Ord v) => Multi v Lex Q -> Frac v
fromPolynomial p = Frac p S.one

-- | One variable.
variable :: (Ord v) => v -> Frac v
variable v = Frac (Multi.variable v) S.one

-- | The numerator.
numeratorOf :: Frac v -> Multi v Lex Q
numeratorOf (Frac n _) = n

-- | The denominator, never zero.
denominatorOf :: Frac v -> Multi v Lex Q
denominatorOf (Frac _ d) = d

-- | The value, if the function is a constant.
constantValue :: Frac v -> Maybe Q
constantValue (Frac n d) = (/) <$> Multi.constantValue n <*> Multi.constantValue d

-- | The variables that occur in the numerator or the denominator,
-- ascending.
parameters :: (Ord v) => Frac v -> [v]
parameters (Frac n d) = sortNub (Multi.occurring n <> Multi.occurring d)

-- | The value at a point, each variable given a rational value, one the map
-- omits zero; 'Nothing' where the denominator vanishes.
evaluate :: (Ord v) => Map v Q -> Frac v -> Maybe Q
evaluate pt (Frac n d) =
  let dv = Multi.evaluate pt d
   in if dv == S.zero then Nothing else Just (Multi.evaluate pt n / dv)

-- | Equal as functions, which in the canonical form is equal numerators and
-- denominators.
instance (Ord v) => Eq (Frac v) where
  Frac n1 d1 == Frac n2 d2
    | Multi.isZero n1 || Multi.isZero n2 = Multi.isZero n1 && Multi.isZero n2
    | otherwise = n1 == n2 && d1 == d2

instance (Show v) => Show (Frac v) where
  showsPrec d (Frac n m) =
    showParen (d > 10) (showString "fraction " . showsPrec 11 n . showString " " . showsPrec 11 m)

instance (Ord v) => Semiring (Frac v) where
  zero = Frac S.zero S.one
  one = Frac S.one S.one
  plus (Frac n1 d1) (Frac n2 d2)
    | d1 == d2 = fraction (n1 S.+ n2) d1
    | otherwise = fraction (n1 S.* d2 S.+ n2 S.* d1) (d1 S.* d2)
  times (Frac n1 d1) (Frac n2 d2) = fraction (n1 S.* n2) (d1 S.* d2)
  fromNatural k = Frac (Multi.constant (S.fromNatural k)) S.one

instance (Ord v) => Ring (Frac v) where
  negate (Frac n d) = Frac (S.negate n) d

-- | A field: 'divide' by zero is 'Nothing', and every 'gcd' is one.
instance (Ord v) => GcdDomain (Frac v) where
  divide (Frac n1 d1) (Frac n2 d2)
    | Multi.isZero n2 = Nothing
    | otherwise = Just (fraction (n1 S.* d2) (d1 S.* n2))
  gcd _ _ = S.one
  lcm _ _ = S.one
  coprime _ _ = True

-- | Total, as 'Q''s is: by zero the quotient is zero and the remainder the
-- dividend.
instance (Ord v) => Euclidean (Frac v) where
  degree _ = 0
  quotRem a b = case divide a b of
    Nothing -> (S.zero, a)
    Just q -> (q, S.zero)
  quot a b = fromMaybe S.zero (divide a b)
  rem a b = maybe a (const S.zero) (divide a b)

instance (Ord v) => Field (Frac v)

-- | Every non-zero element is a unit, so its normal is one.
instance (Ord v) => UnitNormal (Frac v) where
  unit x = if Multi.isZero (numeratorOf x) then S.one else x
  normal x = if Multi.isZero (numeratorOf x) then S.zero else S.one
