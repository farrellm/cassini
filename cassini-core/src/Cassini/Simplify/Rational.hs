{-# LANGUAGE PatternSynonyms #-}

-- | Algebraic expansion, rationalization, and numerator and denominator over
-- expressions in normal form (DESIGN.md §4.12).
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §6.4 (Fig. 6.10,
-- @Algebraic_expand@ and @Expand_product@; Fig. 6.11, @Expand_power@;
-- Exercise 6, @Expand_main_op@) and §6.5 (Definition 6.48, @Numerator@ and
-- @Denominator@; Fig. 6.12, @Rationalize_expression@ and
-- @Rationalize_sum@).
--
-- Every intermediate is built with "Cassini.Simplify.Elementary"'s 'nodeE',
-- so each is in the evaluator's normal form, as Cohen's procedures assume
-- of automatic simplification. Cohen states @Algebraic_expand@ for integer
-- exponents; with a non-integer one the result can fail to be expanded
-- (his (6.43)), as @(1 + x)^(1/2) (1 + x)^(3/2)@ does here.
--
-- WL's @Expand[expr, patt]@ and @ExpandAll@ are built on @Algebraic_expand@
-- here too ('algebraicExpandIn', 'expandAll'), and @Collect@ in
-- "Cassini.Simplify.Collect"; their forms are WL 15.0.1's, which Cohen does
-- not state.
module Cassini.Simplify.Rational
  ( algebraicExpand,
    algebraicExpandFrom,
    algebraicExpandIn,
    expandRootsIn,
    expandAll,

    -- * Roots and symbolic exponents
    Symbolic (..),
    settleRoots,
    settleMerged,
    expandExponents,
    distributeNew,
    distributedTerms,
    integerPart,
    fractionPart,

    -- * Symbols standing for expressions
    putBack,
    throughArithmetic,

    -- * Cohen's operators
    expandMainOp,
    expandProduct,
    expandPower,
    choose,
    numerator',
    denominator',
    rationalizeExpression,
    isAlgebraicExpanded,
    isAlgebraicExpandedNode,
  )
where

import Cassini.Core.Expr (Expr, mkRational, pattern App, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (symbol)
import Cassini.Number (Number (NInt, NRat), toRational')
import Cassini.Simplify.Automatic (Undefined, factors, isSum, summands)
import Cassini.Simplify.Elementary (everyNode, negateE, negativeTerm, plus, power, rebuildArgs, subterms, times)
import Data.HashSet qualified as HashSet
import Data.List (partition)
import Data.List qualified as List

-- $setup
-- >>> import Cassini.Core.Expr (apply, mkNumber, mkSymbol)
-- >>> import Cassini.Number (fromRational')
-- >>> import Cassini.Core.Symbol (globalSymbol)
-- >>> let x = mkSymbol (globalSymbol "x")

-- | Cohen's @Algebraic_expand@: distribute products and positive integer
-- powers over sums, recursively through sums, products and powers. Function
-- arguments are left alone, as WL's @Expand@ leaves them.
--
-- >>> algebraicExpand (Power (Plus [Int_ 1, x]) (Int_ 2))
-- Right Plus[1, Times[2, x], Power[x, 2]]
algebraicExpand :: Expr -> Either Undefined Expr
algebraicExpand = algebraicExpandFrom HashSet.empty

-- | 'algebraicExpand', taking the subterms in the set as expanded already
-- and returning them as they are. A procedure that expands bottom up passes
-- the expanded operands of the node it has just rebuilt, so that each node
-- costs what the rebuilding made new, not the whole subtree again.
algebraicExpandFrom :: HashSet Expr -> Expr -> Either Undefined Expr
algebraicExpandFrom = algebraicExpandInFrom (const False)

-- | WL's @Expand[expr, patt]@: 'algebraicExpand', except that a subterm
-- the predicate holds of, one free of what the pattern matched, is left as
-- it is, and is not distributed over when it is a sum. A sum it does not
-- hold of is distributed whole, its free terms included, so
-- @Expand[(a + b) (c + x), x]@ is @(a + b) c + (a + b) x@ but
-- @Expand[(x + a + b)^2, x]@ is fully expanded, as in WL 15.0.1.
algebraicExpandIn :: (Expr -> Bool) -> Expr -> Either Undefined Expr
algebraicExpandIn opaque = algebraicExpandInFrom opaque HashSet.empty

-- | 'algebraicExpandIn', taking the subterms in the set as expanded
-- already, as 'algebraicExpandFrom' does.
algebraicExpandInFrom :: (Expr -> Bool) -> HashSet Expr -> Expr -> Either Undefined Expr
algebraicExpandInFrom opaque known = go
  where
    go u
      | HashSet.member u known || opaque u = Right u
      | otherwise = case u of
          Plus ts -> traverse go ts >>= plus
          Times fs -> traverse go fs >>= expandProductsIn opaque
          Power b (Int_ n) | n >= 2 -> do
            b' <- go b
            -- a sum's binomial expansion distributes only what came from it
            if opaque b' then power b' (Int_ n) else expandPower b' n
          _ -> Right u

-- | 'algebraicExpandIn', expanding too what Cohen's procedure leaves where an
-- exponent is a fraction (his (6.43)), as WL 15.0.1 does: a sum to a
-- fraction above 1 gives up its integer part, so @(1 + x)^(3/2)@ is
-- @(1 + x)^(1/2) + x (1 + x)^(1/2)@, and a term that two roots multiplied
-- into a sum, the @2 (1 + x)@ of @(1 + x)^(1/2) (1 + (1 + x)^(1/2))^2@, is
-- expanded again. A power that expanding makes has the numbers in its
-- exponent distributed ('distributeNew').
expandRootsIn :: (Expr -> Bool) -> Expr -> Either Undefined Expr
expandRootsIn opaque u = expandRootsInFrom opaque HashSet.empty u >>= distributeNew u

-- | 'expandRootsIn', taking the subterms in the set as expanded already.
expandRootsInFrom :: (Expr -> Bool) -> HashSet Expr -> Expr -> Either Undefined Expr
expandRootsInFrom = expandRootsOf Whole (const True)

-- | Whether a sum to a symbolic exponent gives up the positive integer in it,
-- as @Collect@'s does and @Expand@'s does not: @(1 + x)^(1 + n)@ is
-- @(1 + x)^n + x (1 + x)^n@ to 'Split'.
data Symbolic = Whole | Split
  deriving stock (Eq)

-- | 'expandRootsInFrom', splitting only the improper powers whose base the
-- first predicate holds of.
expandRootsOf :: Symbolic -> (Expr -> Bool) -> (Expr -> Bool) -> HashSet Expr -> Expr -> Either Undefined Expr
expandRootsOf symbolic splits opaque known = algebraicExpandInFrom opaque known >=> settleRoots symbolic splits opaque

-- | An expanded expression with each sum that two roots multiplied into
-- expanded again and no root split: from 'algebraicExpand',
-- @(1 + x)^(1/2) (y (1 + x)^(1/2) + z)@ is @y + x y + z (1 + x)^(1/2)@, and
-- @(1 + x)^(3/2)@ is itself.
settleMerged :: Expr -> Either Undefined Expr
settleMerged = settleRoots Whole (const False) (const False)

-- | What 'expandRootsOf' does to an expression that is expanded already.
settleRoots :: Symbolic -> (Expr -> Bool) -> (Expr -> Bool) -> Expr -> Either Undefined Expr
settleRoots symbolic splits opaque u
  | opaque u || not (any unexpanded (summands u)) = Right u
  | otherwise = traverse splitRoots (summands u) >>= plus >>= expandRootsOf symbolic splits opaque HashSet.empty
  where
    splitRoots t
      | unexpanded t = traverse splitRoot (factors t) >>= expandProductsIn opaque
      | otherwise = Right t
    -- an improper power as its integer part, expanded, times the root
    splitRoot f = case wholePart f of
      Just (b, n, rest) -> rest >>= power b >>= wholeTimes b n
      Nothing -> Right f
    -- a power that splits: its base, its integer part and the exponent left
    wholePart = \case
      Power b (Num (NRat q))
        | q > 1, splits b, hasOpenSum b -> let n = floor q in Just (b, n, Right (mkRational (q - toRational n)))
      Power b q
        | symbolic == Split, hasOpenSum b, Just (n, rest) <- integerPart q, n > 0 -> Just (b, n, plus rest)
      _ -> Nothing
    wholeTimes b n root = do
      whole <- case b of
        Plus _ -> (: []) <$> expandPower b n
        _ -> power b (Int_ n) >>= traverse (algebraicExpandIn opaque) . factors
      -- with the root among the factors, a free sum among them keeps it:
      -- ((a + b) (1 + x))^(3/2) has a term (a + b) ((a + b) (1 + x))^(1/2)
      expandProductsIn opaque (root : whole)
    unexpanded t = case factors t of
      [f] -> improper f
      fs -> any (\f -> isOpenSum f || improper f) fs
    improper f =
      isJust (wholePart f) || case f of
        Power b (Int_ n) -> n >= 2 && isOpenSum b
        _ -> False
    -- a sum, or a power of one or a product with either, as WL 15.0.1's
    -- Expand[((1 + x)^2)^(3/2)] and Expand[(x (1 + y))^(3/2)] split too
    hasOpenSum b = any isSumPower (factors b)
    isSumPower = \case
      Power b (Int_ n) -> n >= 2 && isOpenSum b
      f -> isOpenSum f
    isOpenSum f = isSum f && not (opaque f)

-- | The expanded product of expanded factors, distributing only over the sums
-- the predicate does not hold of. A sum it holds of is one factor until the
-- end: multiplied in turn, the @a + b@ of @(a + b) (1 + x) z@ would join the
-- terms of @a + b + (a + b) x@, and @z@ be distributed over it.
expandProductsIn :: (Expr -> Bool) -> [Expr] -> Either Undefined Expr
expandProductsIn opaque fs = case partition isFree fs of
  (free@(_ : _), rest) | any isSum rest -> do
    whole <- times free
    foldlM (expandProductIn opaque) stand rest >>= putBack [(stand, whole)]
  _ -> case fs of
    [] -> Right (Int_ 1)
    f : rest -> foldlM (expandProductIn opaque) f rest
  where
    stand = Sym (symbol "Cassini`Private`" "free")
    isFree u = isSum u && opaque u

-- | 'expandProduct', distributing only over a sum the predicate does not
-- hold of. Each operand is tested once: the terms of a sum are no sums.
expandProductIn :: (Expr -> Bool) -> Expr -> Expr -> Either Undefined Expr
expandProductIn opaque r s = case (open r, open s) of
  (Just rs, Just ss) -> traverse (\t -> traverse (\u -> times [t, u]) ss >>= plus) rs >>= plus
  (Just rs, Nothing) -> traverse (\t -> times [t, s]) rs >>= plus
  (Nothing, Just ss) -> traverse (\u -> times [r, u]) ss >>= plus
  (Nothing, Nothing) -> times [r, s]
  where
    open = \case
      u@(Plus ts) | not (opaque u) -> Just ts
      _ -> Nothing

-- | WL's @ExpandAll@: 'algebraicExpandIn' at every node, bottom up, through
-- heads, function arguments and exponents, leaving alone a subterm the
-- predicate holds of. Denominators are expanded too, as WL 15.0.1's are,
-- where @Expand@ leaves them: a power to a negative integer as @1/b^n@,
-- so @ExpandAll[1/(1 + x)^3]@ is @1/(1 + 3 x + 3 x^2 + x^3)@, and a product
-- as Cohen's numerator over his denominator (Definition 6.48), the
-- expanded numerator distributed over it, so @ExpandAll[1/(2 (1 + x))]@
-- is @1/(2 + 2 x)@ and @ExpandAll[(1 + x)^2/(y (1 + y))]@ is
-- @1/(y + y^2) + 2 x/(y + y^2) + x^2/(y + y^2)@.
--
-- >>> expandAll (const False) (Power (Plus [Int_ 1, x]) (Int_ (-2)))
-- Right Power[Plus[1, Times[2, x], Power[x, 2]], -1]
expandAll :: (Expr -> Bool) -> Expr -> Either Undefined Expr
expandAll opaque = go
  where
    go u
      | opaque u = Right u
      | otherwise = case u of
          Power b (Int_ n) | n <= -2 -> do
            b' <- go b
            d <- power b' (Int_ (negate n)) >>= expandRootsInFrom opaque (HashSet.singleton b') >>= expandExponents opaque
            power d (Int_ (-1))
          App h as -> do
            (as', r) <- rebuildArgs go h as
            -- the rebuilt operands, and their terms and factors, are expanded
            let known = subterms 1 as'
                expand = expandRootsInFrom opaque known >=> expandExponents opaque
            case r of
              Times fs | any mayDivide fs -> do
                (top, bottom) <- symbolicQuotient r
                d <- denominator' top >>= \q -> times [q, bottom] >>= expand
                case d of
                  Plus _ -> do
                    n <- numerator' top >>= expand
                    d' <- power d (Int_ (-1))
                    expandProductIn opaque n d'
                  -- nothing to distribute over, and 1/E^(x + y) would put
                  -- back E^(-(x + y)) for E^(-x - y)
                  _ -> expand r
              _ -> expand r
          _ -> Right u
    -- whether a factor can be in a denominator; without one there is none
    mayDivide = \case
      Power _ (Num k) -> k < NInt 0
      Power _ q -> any negativeTerm (summands q)
      _ -> False

-- | An expanded expression with the numbers in its terms' exponents
-- distributed: expanding makes new ones, the @x^(3/2 (1 + n))@ of
-- @(x^((1 + n)/2) + y)^3@. Automatic simplification distributes only over an
-- exponent that is itself a sum.
expandExponents :: (Expr -> Bool) -> Expr -> Either Undefined Expr
expandExponents opaque u
  | any (any (isJust . distributed) . factors) (summands u) = traverse (traverse expanded . factors >=> times) (summands u) >>= plus
  | otherwise = Right u
  where
    expanded f = maybe (Right f) (\(b, ts) -> plus ts >>= power b) (distributed f)
    distributed f = case f of
      Power b q | Just ts <- distributedTerms q, summands q /= ts, not (opaque f) -> Just (b, ts)
      _ -> Nothing

-- | 'expandExponents' for the powers of an expansion that its input, the
-- first argument, does not have: the @x^(3/2 (1 + n))@ that
-- @(x^((1 + n)/2) + y)^3@ gives is @x^(3/2 + 3/2 n)@, but an input's own
-- @x^(2 (1 + n))@ is kept, as in WL 15.0.1.
distributeNew :: Expr -> Expr -> Either Undefined Expr
distributeNew input = expandExponents (`HashSet.member` own)
  where
    -- only built if some power's exponent could be distributed
    own = powersIn HashSet.empty input
    powersIn acc u = case u of
      Power b q -> powersIn (powersIn (HashSet.insert u acc) b) q
      Plus ts -> foldl' powersIn acc ts
      Times fs -> foldl' powersIn acc fs
      _ -> acc

-- | A product as a numerator over the denominator its symbolic exponents'
-- negative terms make, which Cohen's 'denominator'' does not count and WL's
-- does: @E^(a - x) y@ is @E^a y@ over @E^x@, so @ExpandAll[E^-x/(1 + z)]@ is
-- @1/(E^x + E^x z)@.
symbolicQuotient :: Expr -> Either Undefined (Expr, Expr)
symbolicQuotient u = do
  parts <- traverse split (factors u)
  (,) <$> times (map fst parts) <*> times (map snd parts)
  where
    split f = case f of
      Power _ (Num _) -> Right (f, Int_ 1)
      -- WL never splits a power of 0: ExpandAll[0^-x/(1 + z)] is its
      -- input, and the split put 0^0 in the numerator of ExpandAll[y 0^-x]
      Power (Int_ 0) _ -> Right (f, Int_ 1)
      Power b e | (below@(_ : _), above) <- partition negativeTerm (summands e) -> do
        n <- plus above >>= power b
        d <- traverse negateE below >>= plus >>= power b
        pure (n, d)
      _ -> Right (f, Int_ 1)

-- | Expressions for the symbols standing for them, each symbol with its own,
-- in an expression's sums, products and powers.
putBack :: [(Expr, Expr)] -> Expr -> Either Undefined Expr
putBack [] = Right
putBack stands = go
  where
    go u = case u of
      Sym _ -> Right (fromMaybe u (List.lookup u stands))
      _ -> throughArithmetic go u

-- | A sum, product or power with a function applied to its operands, rebuilt
-- only where one changed; anything else as it is.
throughArithmetic :: (Expr -> Either Undefined Expr) -> Expr -> Either Undefined Expr
throughArithmetic go u = case u of
  Plus ts -> traverse go ts >>= \ts' -> if ts' == ts then Right u else plus ts'
  Times fs -> traverse go fs >>= \fs' -> if fs' == fs then Right u else times fs'
  Power b q -> do
    b' <- go b
    q' <- go q
    if b' == b && q' == q then Right u else power b' q'
  _ -> Right u

-- | The terms of an exponent that is a sum, or a number times one, with the
-- numbers in it distributed: automatic simplification leaves the
-- @x^(2 (1 + n))@ that @(x^(1 + n))^2@ becomes, and the @x^(1 + 2 (1 + n))@
-- that @x@ times it does.
distributedTerms :: Expr -> Maybe [Expr]
distributedTerms = \case
  Plus ts
    | any (isJust . distributedTerms) ts -> summands <$> rightToMaybe (plus (concatMap distributed ts))
    | otherwise -> Just ts
  Times [k@(Num _), Plus ts] -> rightToMaybe (traverse (\t -> times [k, t]) (distributed (Plus ts)))
  _ -> Nothing
  where
    distributed t = fromMaybe [t] (distributedTerms t)

-- | The integer in an exponent that is a sum, and the rest of its terms.
integerPart :: Expr -> Maybe (Integer, [Expr])
integerPart q = case partition isInteger <$> distributedTerms q of
  Just (Int_ k : _, rest) -> Just (k, rest)
  _ -> Nothing
  where
    isInteger = \case
      Int_ _ -> True
      _ -> False

-- | The first fraction in an exponent that is a sum, and the rest of its
-- terms.
fractionPart :: Expr -> Maybe (Rational, [Expr])
fractionPart q = case partition isFraction <$> distributedTerms q of
  Just (Num k : _, rest) -> Just (toRational' k, rest)
  _ -> Nothing
  where
    isFraction = \case
      Num (NRat _) -> True
      _ -> False

-- | Cohen's @Expand_main_op@: distribute with respect to the main operator
-- only, without expanding the operands first.
--
-- >>> expandMainOp (Times [x, Plus [Int_ 2, Power (Plus [Int_ 1, x]) (Int_ 2)]])
-- Right Plus[Times[2, x], Times[x, Power[Plus[1, x], 2]]]
expandMainOp :: Expr -> Either Undefined Expr
expandMainOp u = case u of
  Times (f : fs) -> foldlM expandProduct f fs
  Power b (Int_ n) | n >= 2 -> expandPower b n
  _ -> Right u

-- | Cohen's @Expand_product@: the expanded product of two expanded
-- expressions.
expandProduct :: Expr -> Expr -> Either Undefined Expr
expandProduct = expandProductIn (const False)

-- | Cohen's @Expand_power@: an expanded expression to a non-negative integer
-- power, by the binomial theorem on its first term and the rest.
expandPower :: Expr -> Integer -> Either Undefined Expr
expandPower u n = case u of
  Plus (f : rest@(_ : _)) -> do
    (fks, rks) <- binomialParts f rest n
    binomial fks rks n
  _ -> power u (Int_ n)

-- | @u^0@ to @u^n@, expanded. Cohen's procedure expands the rest's @r^k@ for
-- each @k@ separately, and each of those its own rest's powers again, so an
-- inner sum's powers were recomputed once per outer exponent; here each
-- sum's powers are computed once and shared.
expandPowers :: Expr -> Integer -> Either Undefined [Expr]
expandPowers u n = case u of
  Plus (f : rest@(_ : _)) -> do
    (fks, rks) <- binomialParts f rest n
    traverse (binomial fks rks) [0 .. n]
  _ -> traverse (power u . Int_) [0 .. n]

-- | The first term's powers and the rest's, expanded, from 0 to @n@.
binomialParts :: Expr -> [Expr] -> Integer -> Either Undefined ([Expr], [Expr])
binomialParts f rest n = do
  r <- plus rest
  rks <- expandPowers r n
  fks <- traverse (power f . Int_) [0 .. n]
  pure (fks, rks)

-- | @(f + r)^m@ by Cohen's binomial step, from the powers of @f@ and @r@:
-- each term a monomial times an expanded power.
binomial :: [Expr] -> [Expr] -> Integer -> Either Undefined Expr
binomial fks rks m = do
  let k1 = fromInteger m + 1
  terms <- forM (zip3 [0 .. m] (reverse (take k1 fks)) (take k1 rks)) $ \(k, fk, rk) -> do
    cf <- times [Int_ (choose m k), fk]
    expandProduct cf rk
  plus terms

-- | The binomial coefficient.
choose :: Integer -> Integer -> Integer
choose n k = product [n - k + 1 .. n] `div` product [1 .. k]

-- | Cohen's @Numerator@ (Definition 6.48).
--
-- >>> numerator' (Times [mkNumber (fromRational' (2 / 3)), x, Power (Plus [Int_ 2, x]) (Int_ (-1))])
-- Right Times[2, x]
numerator' :: Expr -> Either Undefined Expr
numerator' u = case u of
  Num (NRat r) -> Right (Int_ (numerator r))
  Num (NInt _) -> Right u
  Power _ (Num e) | e < NInt 0 -> Right (Int_ 1)
  Times fs -> traverse numerator' fs >>= times
  _ -> Right u

-- | Cohen's @Denominator@ (Definition 6.48).
denominator' :: Expr -> Either Undefined Expr
denominator' u = case u of
  Num (NRat r) -> Right (Int_ (denominator r))
  Num (NInt _) -> Right (Int_ 1)
  Power _ (Num e) | e < NInt 0 -> power u (Int_ (-1))
  Times fs -> traverse denominator' fs >>= times
  _ -> Right (Int_ 1)

-- | Cohen's @Rationalize_expression@ (Fig. 6.12): combine the terms of every
-- sum over a common denominator, recursively.
--
-- >>> rationalizeExpression (Plus [Int_ 1, Power x (Int_ (-1))])
-- Right Times[Power[x, -1], Plus[1, x]]
rationalizeExpression :: Expr -> Either Undefined Expr
rationalizeExpression u = case u of
  Power b e -> rationalizeExpression b >>= (`power` e)
  Times fs -> traverse rationalizeExpression fs >>= times
  Plus (t : ts) -> traverse rationalizeExpression (t :| ts) >>= sumFromRight
  _ -> Right u
  where
    -- the terms combined from the right, the last one the seed
    sumFromRight = \case
      y :| [] -> Right y
      y :| (z : zs) -> sumFromRight (z :| zs) >>= rationalizeSum y

-- | Cohen's @Rationalize_sum@: @m/r + n/s → (m s + n r)/(r s)@.
rationalizeSum :: Expr -> Expr -> Either Undefined Expr
rationalizeSum u v = do
  m <- numerator' u
  r <- denominator' u
  n <- numerator' v
  s <- denominator' v
  if r == Int_ 1 && s == Int_ 1
    then plus [u, v]
    else do
      ms <- times [m, s]
      nr <- times [n, r]
      top <- rationalizeSum ms nr
      rs <- times [r, s]
      bottom <- power rs (Int_ (-1))
      times [top, bottom]

-- | Whether every complete subexpression is in algebraic-expanded form: no
-- product has a sum operand, and no power with an integer exponent of at
-- least 2 has a sum base. Function arguments count as subexpressions.
isAlgebraicExpanded :: Expr -> Bool
isAlgebraicExpanded = everyNode isAlgebraicExpandedNode

-- | 'isAlgebraicExpanded' at one node, not below it: no product has a sum
-- operand and no sum is raised to an integer power of 2 or more.
isAlgebraicExpandedNode :: Expr -> Bool
isAlgebraicExpandedNode = \case
  Times fs -> not (any isSum fs)
  Power b (Int_ n) -> not (n >= 2 && isSum b)
  _ -> True
