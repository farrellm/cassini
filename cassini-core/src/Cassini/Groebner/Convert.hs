-- | Conversion of a Gröbner basis from one monomial order to another by
-- linear algebra, for an ideal of dimension zero (DESIGN.md §6.1): the FGLM
-- algorithm, of Faugère, Gianni, Lazard and Mora.
--
-- Source: @references/papers/textbooks/becker_weispfenning1993_*.pdf@ §9.1
-- (Table 9.3, the algorithm CONVGROBNER, and Proposition 9.7, its
-- correctness).
--
-- Modulo an ideal with finitely many common zeros, the polynomials are a
-- vector space of finite dimension, with the monomials no leading monomial
-- divides, the /standard/ ones, for a basis. Taking monomials in ascending
-- order of the new order, one whose normal form depends linearly on those
-- before it is the leading monomial of an element of the new basis, and the
-- dependence is that element; the others are the new standard monomials.
--
-- Two steps of Table 9.3 are done otherwise. Its MINTERM, the next monomial
-- no leading monomial divides, is the least of a set of candidates, each a
-- variable times a standard monomial, which serves any order, not lex
-- alone. And a normal form is not reduced afresh: a variable times a
-- standard monomial's normal form is read from a table of the variables'
-- multiplication ('multiplication').
module Cassini.Groebner.Convert
  ( convertBasis,
    groebnerBasisByConversion,
  )
where

import Cassini.Groebner (groebnerBasisChecked, groebnerBasisWithin)
import Cassini.Poly.Multi (GRevLex, Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Multi.Internal (Monomial (..), MonomialOrder, Terms, addTerms, divMonomial, mulMonomial, scaleTerms)
import Data.Euclidean (Field)
import Data.Field qualified as F
import Data.Map.Lazy qualified as LMap
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Data.Vector.Unboxed qualified as U

-- $setup
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> import Cassini.Groebner (groebnerBasis)
-- >>> import Cassini.Poly.Multi (Lex)
-- >>> import Data.Semiring qualified as S
-- >>> let x = Multi.variable 'x' :: Multi Char GRevLex Q
-- >>> let y = Multi.variable 'y' :: Multi Char GRevLex Q
-- >>> let c = Multi.constant :: Q -> Multi Char GRevLex Q
-- >>> let xy = Multi.vars "xy"

-- | 'groebnerBasisChecked' by way of the degree reverse lexicographic
-- order: the basis in that order, converted. The answer is the same, since
-- an ideal has one reduced basis for an order. The way round is for lex,
-- where Buchberger's algorithm can take far longer than in a degree order.
--
-- It is Buchberger's algorithm in the order itself where the ideal is not of
-- dimension zero, or its quotient is larger than 'largestQuotient', or a
-- degree could pass a 'Word' on the way; and where the leading monomials are
-- coprime in pairs, so that the polynomials are a basis already and only
-- have to be reduced, as @x - z^30@ and @y - z^31@ do in lex, while their
-- basis in a degree order is a long one. Other ideals are as easy in the
-- order itself and as hard by way of the other, such as that of
-- @x - z^60 - z@, @x y - z^7 + 1@ and @z^80 - z + 3@, so it is tried first,
-- up to 'directBudget'.
groebnerBasisByConversion :: (Field a, Eq a, MonomialOrder ord, Ord v) => Vars v -> [Multi v ord a] -> Maybe [Multi v ord a]
groebnerBasisByConversion vs ps
  | coprimeLeads = direct
  | otherwise = groebnerBasisWithin directBudget vs ps <|> converted <|> direct
  where
    direct = groebnerBasisChecked vs ps
    converted = convertBasis largestQuotient vs =<< groebnerBasisChecked vs (map (inOrder @GRevLex) ps)
    -- no variable in two of them
    coprimeLeads = all ((<= 1) . length . filter (> 0)) (transpose (map Multi.exponents leads))
    leads = mapMaybe (fmap fst . Multi.leadingTerm . Multi.withVars (layoutOf vs ps)) ps

-- | The most terms 'groebnerBasisByConversion' adds up in the order itself
-- before it goes by way of the degree order.
directBudget :: Int
directBudget = 5000

-- | The most standard monomials 'groebnerBasisByConversion' converts a basis
-- with.
largestQuotient :: Int
largestQuotient = 256

-- | The given variables, then the others the polynomials are laid out in.
layoutOf :: (Ord v) => Vars v -> [Multi v ord a] -> Vars v
layoutOf vs ps = Multi.vars (Multi.varList vs <> concatMap (Multi.varList . Multi.multiVars) ps)

-- | The polynomial in another monomial order.
inOrder :: forall new old v a. (MonomialOrder new) => Multi v old a -> Multi v new a
inOrder p = Multi.fromAligned (Multi.multiVars p) (Map.mapKeys coerce (Multi.terms p))

-- | The reduced basis in a new order of the ideal of a /reduced/ basis, as
-- 'Cassini.Groebner.groebnerBasis' gives one, in the same variables;
-- 'Nothing' if the ideal is not of dimension zero in the variables that
-- occur, or has more than the given number of standard monomials.
--
-- >>> let g = groebnerBasis xy [x S.* y S.- c 1, x S.* x S.+ y S.* y S.- c 4]
-- >>> map Multi.toTerms <$> (convertBasis 10 xy g :: Maybe [Multi Char Lex Q])
-- Just [[([],1 % 1),([('y',2)],(-4) % 1),([('y',4)],1 % 1)],[([('y',1)],(-4) % 1),([('y',3)],1 % 1),([('x',1)],1 % 1)]]
-- >>> convertBasis 10 xy [x S.* y S.- c 1] :: Maybe [Multi Char Lex Q]
-- Nothing
convertBasis :: forall new old v a. (Field a, Eq a, MonomialOrder old, MonomialOrder new, Ord v) => Int -> Vars v -> [Multi v old a] -> Maybe [Multi v new a]
convertBasis limit vs ps = do
  let layout = layoutOf vs ps
      n = length (Multi.varList layout)
      basis = Map.fromList [(m, Map.delete m ts) | p <- ps, let ts = Multi.terms (Multi.withVars layout p), Just (m, _) <- [Map.lookupMax ts]]
      occurs i = any (any (\(Monomial m) -> maybe False (> 0) (m U.!? i)) . Map.keys . Multi.terms . Multi.withVars layout) ps
      xs = [Monomial (U.generate n (\j -> if i == j then 1 else 0)) | i <- [0 .. n - 1], occurs i]
  guard (all (\x -> any (powerOf x) (Map.keys basis)) xs)
  standard <- standardMonomials limit n xs (Map.keys basis)
  pure (map (Multi.fromAligned layout) (convert n xs (Map.fromList [(one n, S.one) | not (Set.null standard)]) (multiplication xs basis standard)))
  where
    powerOf (Monomial x) (Monomial m) = U.and (U.zipWith (\i e -> i > 0 || e == 0) x m)

-- | The monomial 1.
one :: Int -> Monomial ord
one n = Monomial (U.replicate n 0)

-- | The monomials in the given variables that no leading monomial divides;
-- 'Nothing' if there are more than the limit.
standardMonomials :: forall ord. (MonomialOrder ord) => Int -> Int -> [Monomial ord] -> [Monomial ord] -> Maybe (Set (Monomial ord))
standardMonomials limit n xs leads = go Set.empty (Set.singleton (one n))
  where
    -- a divisor of a standard monomial is standard, so each is reached from
    -- one of the degree below
    go seen level
      | Set.null new = Just seen
      | Set.size seen + Set.size new > limit = Nothing
      | otherwise = go (seen <> new) (Set.fromList [mulMonomial x m | m <- Set.toList new, x <- xs])
      where
        new = Set.filter (\m -> not (any (isJust . divMonomial m) leads)) level

-- | The normal form of a variable times a standard monomial. One that is not
-- standard itself is a leading monomial, whose element gives its normal
-- form, or a variable times a lesser one of the kind. The table is lazy, and
-- an entry reads only lesser ones.
multiplication :: forall ord a. (Field a, Eq a, MonomialOrder ord) => [Monomial ord] -> Map (Monomial ord) (Terms ord a) -> Set (Monomial ord) -> Monomial ord -> Terms ord a -> Terms ord a
multiplication xs basis standard = times
  where
    times x = Map.foldlWithKey' (\acc m c -> addTerms acc (scaleTerms c (normal (mulMonomial x m)))) Map.empty

    normal m
      | Set.member m standard = Map.singleton m S.one
      | otherwise = LMap.findWithDefault Map.empty m border

    border :: Map (Monomial ord) (Terms ord a)
    border = LMap.fromSet entry (Set.fromList [m | b <- Set.toList standard, x <- xs, let m = mulMonomial x b, not (Set.member m standard)])

    entry m = case Map.lookup m basis of
      Just rest -> Map.map S.negate rest
      Nothing -> case [(x, b) | x <- xs, Just b <- [divMonomial m x], not (Set.member b standard)] of
        (x, b) : _ -> times x (normal b)
        [] -> Map.empty

-- | A row of the echelon form: a combination of normal forms with leading
-- coefficient 1, and the same combination of the monomials they are the
-- normal forms of.
data Row old new a = Row !(Terms old a) !(Terms new a)

-- | Table 9.3's loop: the new basis, from the old order's variables, the
-- normal form of 1, and the product of a variable and a normal form. The
-- basis ascends by leading monomial, and is reduced, the rest of each
-- element being in the new standard monomials.
--
-- Each candidate is waiting with its normal form unevaluated, which the
-- candidate may never need: a multiple of a leading monomial is dropped.
convert :: forall old new a. (Field a, Eq a, MonomialOrder old, MonomialOrder new) => Int -> [Monomial old] -> Terms old a -> (Monomial old -> Terms old a -> Terms old a) -> [Terms new a]
convert n xs unit times = go [] Map.empty (LMap.singleton (one n) unit)
  where
    go :: [Monomial new] -> Map (Monomial old) (Row old new a) -> Map (Monomial new) (Terms old a) -> [Terms new a]
    go leads rows waiting = case LMap.minViewWithKey waiting of
      Nothing -> []
      Just ((t, h), rest)
        | any (isJust . divMonomial t) leads -> go leads rows rest
        | otherwise -> case echelon rows h (Map.singleton t S.one) of
            (r, g) -> case Map.lookupMax r of
              Nothing -> g : go (t : leads) rows rest
              Just (pivot, c) ->
                let k = F.recip c
                    next = LMap.fromList [(mulMonomial (coerce x) t, times x h) | x <- xs]
                 in go leads (Map.insert pivot (Row (scaleTerms k r) (scaleTerms k g)) rows) (LMap.union rest next)

-- | The combination less the rows' multiples that clear their leading
-- monomials from it, from the greatest down, and the same done to the
-- monomials it is the normal form of.
echelon :: (Field a, Eq a, MonomialOrder old, MonomialOrder new) => Map (Monomial old) (Row old new a) -> Terms old a -> Terms new a -> (Terms old a, Terms new a)
echelon rows = go Map.empty
  where
    go acc r g = case Map.lookupMax r of
      Nothing -> (acc, g)
      Just (m, c) -> case Map.lookup m rows of
        Just (Row q w) -> let k = S.negate c in go acc (Map.delete m (addTerms r (scaleTerms k q))) (addTerms g (scaleTerms k w))
        Nothing -> go (Map.insert m c acc) (Map.delete m r) g
