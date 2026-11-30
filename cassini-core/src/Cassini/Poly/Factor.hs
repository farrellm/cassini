-- | Factorization (DESIGN.md §5.5). At milestone 2a, step 1 alone:
-- squarefree decomposition, which everything downstream needs, integration
-- (§6.2) included.
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §8.2 (Yun's algorithm, characteristic zero) and
-- @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ §14.6
-- (Algorithm 14.21, Yun's squarefree factorization).
--
-- Multivariate input is decomposed in its first occurring variable after
-- splitting off the content in that variable, which is decomposed
-- recursively in the others; Yun's algorithm runs over the coefficient
-- domain of the remaining variables with "Cassini.Poly.GCD"'s GCD and
-- exact division throughout. The coefficient domain must have
-- characteristic zero: over 𝔽ₚ a derivative can vanish on a non-constant
-- polynomial, which is §5.5 step 2's variant, at 2b.
module Cassini.Poly.Factor (squarefree, squarefreeRational, squarefreeIn) where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Poly.GCD (contentIn, gcdMulti, overIntegers, primitivePartIn)
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Data.Euclidean qualified as E
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Multi (Lex, constant, variable)
-- >>> import Data.Semiring qualified as S
-- >>> let x = variable 'x' :: Multi Char Lex Rational

-- | The squarefree decomposition: a constant @u@ and pairwise coprime
-- squarefree factors @fᵢ@ of positive degree, each with its multiplicity,
-- such that @p = u ∏ fᵢ^kᵢ@. Factors of one multiplicity from different
-- variables' contents are listed separately, not multiplied together.
-- @(0, [])@ for zero.
--
-- >>> let p = (x S.- constant 1) S.^ (2 :: Int) S.* (x S.+ constant 1)
-- >>> snd (squarefree p)
-- [(fromTerms [([],1 % 1),([('x',1)],1 % 1)],1),(fromTerms [([],(-1) % 1),([('x',1)],1 % 1)],2)]
squarefree :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Multi v ord a -> (a, [(Multi v ord a, Word)])
squarefree p
  | Multi.isZero p = (S.zero, [])
  | otherwise =
      let fs = decompose p
          rest = foldl' (\acc (f, k) -> fromMaybe acc (E.divide acc (f S.^ k))) p fs
       in (fromMaybe S.one (Multi.constantValue rest), fs)
  where
    decompose q = case Multi.occurring q of
      [] -> []
      v : _ -> decompose (contentIn v q) <> squarefreeIn v (primitivePartIn v q)

-- | 'squarefree' over ℚ, computed over ℤ with the denominators cleared
-- (as "Cassini.Poly.GCD"'s 'Cassini.Poly.GCD.gcdRational' is), each factor
-- primitive over ℤ.
squarefreeRational :: (Ord v, MonomialOrder ord) => Multi v ord Rational -> (Rational, [(Multi v ord Rational, Word)])
squarefreeRational p =
  let d = foldl' lcm 1 [denominator c | (_, c) <- Multi.toTerms p]
      (u, fs) = squarefree (overIntegers p)
   in (fromInteger u / fromInteger d, [(Multi.mapCoefficients fromInteger f, k) | (f, k) <- fs])

-- | Yun's algorithm in one variable, for a polynomial primitive in it: its
-- squarefree factors of positive degree in the variable, each normal, with
-- their multiplicities; the product equals the input up to a unit.
squarefreeIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> [(Multi v ord a, Word)]
squarefreeIn v f
  | maybe True (== 0) (Multi.degreeIn v f) = []
  | otherwise =
      let f' = Multi.derivative v f
          a0 = gcdMulti f f'
          b1 = exactly f a0
          c1 = exactly f' a0
       in go 1 b1 (c1 S.- Multi.derivative v b1)
  where
    exactly a b = fromMaybe a (E.divide a b)
    go i b d
      | maybe True (== 0) (Multi.degreeIn v b) = []
      | otherwise =
          let a = gcdMulti b d
              b' = exactly b a
              c' = exactly d a
              rest = go (i + 1) b' (c' S.- Multi.derivative v b')
           in if isJust (Multi.constantValue a) then rest else (normal a, i) : rest
