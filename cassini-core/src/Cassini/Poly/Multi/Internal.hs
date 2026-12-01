-- | The representation of the terms of sparse distributed multivariate
-- polynomials, and the positional core that runs on terms already aligned
-- to one layout (DESIGN.md §5.2). The polynomial itself, terms with their
-- 'Vars', is "Cassini.Poly.Multi"'s @Multi@, where its instances are.
--
-- Source: @references/papers/haskell/ishii2018_*.pdf@ §2.3 (the monomial
-- order as a type parameter; reindexing by a runtime @canonicalMap@).
--
-- Every function here assumes its operands share a 'Vars' layout, so every
-- 'Monomial' has one exponent per variable and position @i@ means the same
-- variable in each. "Cassini.Poly.Multi" aligns at its entry points; the
-- algorithm modules align once and then stay here.
module Cassini.Poly.Multi.Internal
  ( Vars (..),
    Monomial (..),
    MonomialOrder (..),
    Lex,
    GrLex,
    GRevLex,
    Terms,
    addTerms,
    negateTerms,
    mulTerms,
    scaleTerms,
    mulMonomial,
    divMonomial,
    totalDegree,
  )
where

import Data.Map.Strict qualified as Map
import Data.Semiring (Ring, Semiring)
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Unboxed qualified as U

-- | The variables, in order: the exponent layout. No duplicates.
newtype Vars v = Vars (V.Vector v)
  deriving newtype (Eq, Show, NFData)

-- | Exponents, one per variable of the polynomial's 'Vars', positionally.
-- The order @ord@ is a phantom on the monomial, not on 'Multi', so that it
-- reaches the 'Map' key, where it decides the leading term (§5.2).
newtype Monomial (ord :: Type) = Monomial (U.Vector Word)
  deriving newtype (Eq, Show, NFData)

-- | A monomial order: a total order on exponent vectors of one length,
-- compatible with multiplication, with the zero vector least.
class MonomialOrder (ord :: Type) where
  compareMonomial :: Monomial ord -> Monomial ord -> Ordering

instance (MonomialOrder ord) => Ord (Monomial ord) where
  compare = compareMonomial

-- | Pure lexicographic order: the first variable is most significant.
data Lex

-- | Total degree, then lexicographic.
data GrLex

-- | Total degree, then reverse lexicographic: of two monomials of one
-- degree, the one with the smaller exponent in the last differing variable
-- is greater.
data GRevLex

instance MonomialOrder Lex where
  compareMonomial (Monomial a) (Monomial b) = compare a b

instance MonomialOrder GrLex where
  compareMonomial (Monomial a) (Monomial b) = compare (U.sum a) (U.sum b) <> compare a b

instance MonomialOrder GRevLex where
  compareMonomial (Monomial a) (Monomial b) =
    compare (U.sum a) (U.sum b) <> compare (U.reverse b) (U.reverse a)

-- | Terms by monomial: the positional core's representation.
type Terms ord a = Map (Monomial ord) a

-- | The sum, dropping cancelled terms.
addTerms :: (MonomialOrder ord, Eq a, Semiring a) => Terms ord a -> Terms ord a -> Terms ord a
addTerms = Map.mergeWithKey (\_ x y -> nonZero (x S.+ y)) id id
{-# INLINE addTerms #-}

-- | The negation.
negateTerms :: (Ring a) => Terms ord a -> Terms ord a
negateTerms = Map.map S.negate

-- | The product, term by term.
mulTerms :: (MonomialOrder ord, Eq a, Semiring a) => Terms ord a -> Terms ord a -> Terms ord a
mulTerms p q
  | Map.size p > Map.size q = mulTerms q p
  | otherwise = Map.foldlWithKey' (\acc m c -> addTerms acc (shifted m c)) Map.empty p
  where
    -- a monomial order is compatible with multiplication, so the keys stay
    -- strictly ascending
    shifted m c = Map.fromDistinctAscList [(mulMonomial m n, e) | (n, d) <- Map.toAscList q, let e = c S.* d, e /= S.zero]

-- | Every coefficient times @c@.
scaleTerms :: (Eq a, Semiring a) => a -> Terms ord a -> Terms ord a
scaleTerms c = Map.mapMaybe (nonZero . (c S.*))

-- | The product of two monomials of one layout.
mulMonomial :: Monomial ord -> Monomial ord -> Monomial ord
mulMonomial (Monomial a) (Monomial b) = Monomial (U.zipWith (+) a b)
{-# INLINE mulMonomial #-}

-- | The quotient of two monomials of one layout, when the second divides the
-- first.
divMonomial :: Monomial ord -> Monomial ord -> Maybe (Monomial ord)
divMonomial (Monomial a) (Monomial b)
  | U.and (U.zipWith (>=) a b) = Just (Monomial (U.zipWith (-) a b))
  | otherwise = Nothing

-- | The total degree of a monomial.
totalDegree :: Monomial ord -> Word
totalDegree (Monomial a) = U.sum a

nonZero :: (Eq a, Semiring a) => a -> Maybe a
nonZero x = if x == S.zero then Nothing else Just x
{-# INLINE nonZero #-}
