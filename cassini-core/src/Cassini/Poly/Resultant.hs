-- | The subresultant polynomial remainder sequence, resultants and
-- discriminants (DESIGN.md §5.4 rung 3, §6.5).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §7.2 (Definition 7.1, the PRS; Example 7.6, the subresultant PRS, (7.3)
-- and (7.4)), §7.3 (the Sylvester matrix and subresultants) and §9.5
-- (resultants). The discriminant is the classical
-- @(−1)^(n(n−1)/2) res(p, p′) / lc(p)@, which WL 15.0.1's @Discriminant@
-- computes; von zur Gathen & Gerhard
-- (@references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ §15.2)
-- drop the sign and the division. The resultant by the subresultant
-- algorithm is Cohen's Algorithm 3.3.7 (H. Cohen, /A
-- Course in Computational Algebraic Number Theory/, not in the corpus),
-- which computes in the coefficient domain throughout.
--
-- A resultant names the variable it eliminates: 'resultantIn' takes it, and
-- nothing here takes "the first" variable.
module Cassini.Poly.Resultant
  ( prsSubresultant,
    resultant,
    resultantIn,
    discriminantIn,
    content,
    primitivePart,
    divideBy,
  )
where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)

-- | The content: the normal GCD of the coefficients; zero for zero.
content :: (UnitNormal r) => Uni r -> r
content p = case Uni.coefficients p of
  [] -> S.zero
  c : cs -> normal (foldl' E.gcd c cs)

-- | The primitive part, @p / content p@ made unit normal (Geddes et al.
-- §2.3); zero for zero.
primitivePart :: (Eq r, UnitNormal r) => Uni r -> Uni r
primitivePart p
  | Uni.isZero p = p
  | otherwise = normal (divideBy (content p) p)

-- | Every coefficient divided exactly by a non-zero element known to divide
-- it. A coefficient it does not divide is left as it is, which no caller
-- here can reach.
divideBy :: (Eq r, UnitNormal r) => r -> Uni r -> Uni r
divideBy d = Uni.mapCoefficients (\c -> fromMaybe c (E.divide c d))

-- | The subresultant PRS of @a@ and @b@ (Geddes et al. Example 7.6), from
-- @a@ and @b@ themselves to the last non-zero member, for
-- @deg a ≥ deg b@ (the operands are swapped otherwise) and @b ≠ 0@.
--
-- With @dᵢ = deg rᵢ₋₁ − deg rᵢ@ and @γᵢ = lc(rᵢ)@:
-- @rᵢ₊₁ = prem(rᵢ₋₁, rᵢ) / βᵢ@, where @β₁ = (−1)^(d₁+1)@, @ψ₁ = −1@,
-- @ψᵢ = (−γᵢ₋₁)^dᵢ₋₁ / ψᵢ₋₁^(dᵢ₋₁−1)@ and @βᵢ = −γᵢ₋₁ ψᵢ^dᵢ@.
--
-- Knuth's example, Geddes et al. Example 7.6, where the book prints the
-- third member with the opposite sign; its own formulas, and WL 15.0.1's
-- @Subresultants@, give this one:
--
-- >>> let a = fromCoefficients [-5, 2, 8, -3, -3, 0, 1, 0, 1 :: Integer]
-- >>> let b = fromCoefficients [21, -9, -4, 0, 5, 0, 3 :: Integer]
-- >>> map coefficients (drop 2 (prsSubresultant a b))
-- [[9,0,-3,0,15],[-245,125,65],[-12300,9326],[260708]]
prsSubresultant :: (Eq r, UnitNormal r) => Uni r -> Uni r -> [Uni r]
prsSubresultant a0 b0
  | Uni.isZero b = [a | not (Uni.isZero a)]
  | otherwise = a : b : go a b d1 (S.negate S.one) beta1
  where
    (a, b) = if Uni.degree a0 >= Uni.degree b0 then (a0, b0) else (b0, a0)
    d1 = degreeDifference a b
    beta1 = if even d1 then S.negate S.one else S.one
    -- rᵢ₋₁, rᵢ, dᵢ, ψᵢ, βᵢ: the next member is prem(rᵢ₋₁, rᵢ) / βᵢ
    go r0 r1 d psi beta =
      let r2 = divideBy beta (Uni.pseudoRemainder r0 r1)
       in if Uni.isZero r2
            then []
            else
              let g = Uni.leadingCoefficient r1
                  d' = degreeDifference r1 r2
                  psi' = if d == 0 then psi else fromMaybe psi (E.divide (S.negate g S.^ d) (psi S.^ (d - 1)))
                  beta' = S.negate g S.* (psi' S.^ d')
               in r2 : go r1 r2 d' psi' beta'

degreeDifference :: Uni r -> Uni r -> Word
degreeDifference p q = fromMaybe 0 (Uni.degree p) - fromMaybe 0 (Uni.degree q)

-- | The resultant, computed in the coefficient domain by the subresultant
-- algorithm. Zero if either operand is; @1@ if both are non-zero
-- constants, as WL's @Resultant[5, 7, x]@ is.
--
-- >>> resultant (fromCoefficients [1, 0, 1 :: Integer]) (fromCoefficients [-1, 0, 1])
-- 4
resultant :: (Eq r, UnitNormal r) => Uni r -> Uni r -> r
resultant a0 b0
  | Uni.isZero a0 || Uni.isZero b0 = S.zero
  | otherwise =
      let (a1, b1, s0) =
            if deg a0 < deg b0
              then (b0, a0, if odd (deg a0) && odd (deg b0) then S.negate S.one else S.one)
              else (a0, b0, S.one)
          ca = content a1
          cb = content b1
          t = (ca S.^ deg b1) S.* (cb S.^ deg a1)
       in -- the content divided out and no unit: a = ca · (a / ca) exactly
          s0 S.* t S.* loop (divideBy ca a1) (divideBy cb b1) S.one S.one S.one
  where
    deg = fromMaybe 0 . Uni.degree
    loop a b g h s
      | Uni.isZero b = S.zero
      | deg b == 0 =
          -- h^(1 − deg a) lc(b)^(deg a)
          let n = deg a
              lb = Uni.leadingCoefficient b
              h' = if n == 0 then h else fromMaybe h (E.divide (lb S.^ n) (h S.^ (n - 1)))
           in s S.* h'
      | otherwise =
          let delta = deg a - deg b
              s' = if odd (deg a) && odd (deg b) then S.negate s else s
              r = Uni.pseudoRemainder a b
              b' = divideBy (g S.* (h S.^ delta)) r
              g' = Uni.leadingCoefficient b
              h' = if delta == 0 then h else fromMaybe h (E.divide (g' S.^ delta) (h S.^ (delta - 1)))
           in loop b b' g' h' s'

-- | The resultant with respect to the named variable: a polynomial in the
-- others.
resultantIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a -> Multi v ord a
resultantIn v p q = resultant (Multi.asRecursive v p) (Multi.asRecursive v q)

-- | The discriminant with respect to the named variable,
-- @(−1)^(n(n−1)/2) res(p, ∂p/∂v) / lc(p)@ for @p@ of degree @n ≥ 1@ in it;
-- 'Nothing' when the degree is below one, which WL answers outside the
-- polynomial ring (@Discriminant[5, x]@ is @1/25@).
discriminantIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Maybe (Multi v ord a)
discriminantIn v p = do
  n <- Multi.degreeIn v p
  guard (n >= 1)
  let u = Multi.asRecursive v p
      r = resultant u (Multi.asRecursive v (Multi.derivative v p))
      sign = if even ((n * (n - 1)) `div` 2) then S.one else S.negate S.one
  E.divide (sign S.* r) (Uni.leadingCoefficient u)
