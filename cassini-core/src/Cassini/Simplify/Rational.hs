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
-- WL's @Expand[expr, patt]@, @ExpandAll@ and @Collect@ are built on
-- @Algebraic_expand@ here too ('algebraicExpandIn', 'expandAll',
-- 'collect'); their forms are WL 15.0.1's, which Cohen does not state.
module Cassini.Simplify.Rational
  ( algebraicExpand,
    algebraicExpandFrom,
    algebraicExpandIn,
    expandAll,
    Form,
    collect,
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

import Cassini.Core.Expr (Expr, mkRational, pattern App, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Times)
import Cassini.Number (Number (NInt, NRat), toRational')
import Cassini.Simplify.Automatic (Undefined)
import Cassini.Simplify.Elementary (everyNode, plus, power, rebuildArgs, times)
import Cassini.Structure (freeOf)
import Data.HashSet qualified as HashSet
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Vector qualified as V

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
algebraicExpandFrom known = go
  where
    go u
      | HashSet.member u known = Right u
      | otherwise = case u of
          Plus ts -> traverse go ts >>= plus
          Times (f : fs) -> do
            f' <- go f
            fs' <- traverse go fs
            foldlM expandProduct f' fs'
          Power b (Int_ n) | n >= 2 -> go b >>= (`expandPower` n)
          _ -> Right u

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
          Times (f : fs) -> do
            f' <- go f
            fs' <- traverse go fs
            foldlM (expandProductIn opaque) f' fs'
          Power b (Int_ n) | n >= 2 -> do
            b' <- go b
            -- a sum's binomial expansion distributes only what came from it
            if opaque b' then power b' (Int_ n) else expandPower b' n
          _ -> Right u

-- | 'expandProduct', distributing only over a sum the predicate does not
-- hold of.
expandProductIn :: (Expr -> Bool) -> Expr -> Expr -> Either Undefined Expr
expandProductIn opaque r s = case (r, s) of
  (Plus ts, _) | not (opaque r) -> traverse (\t -> expandProductIn opaque t s) ts >>= plus
  (_, Plus _) | not (opaque s) -> expandProductIn opaque s r
  _ -> times [r, s]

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
            d <- algebraicExpandInFrom opaque (HashSet.singleton b') =<< power b' (Int_ (negate n))
            power d (Int_ (-1))
          App h as -> do
            (as', r) <- rebuildArgs go h as
            let expand = algebraicExpandInFrom opaque (HashSet.fromList (V.toList as'))
            case r of
              Times _ -> do
                d <- denominator' r
                if d == Int_ 1
                  then expand r
                  else do
                    n <- numerator' r >>= expand
                    d' <- algebraicExpandIn opaque d >>= (`power` Int_ (-1))
                    expandProductIn opaque n d'
              _ -> expand r
          _ -> Right u

-- | A form @Collect@ collects by: its bases, each with its exponent in it.
-- @x@ is @[(x, 1)]@, @x^2@ is @[(x, 2)]@ and @x y@ is @[(x, 1), (y, 1)]@.
type Form = [(Expr, Rational)]

-- | WL's @Collect[expr, {form₁, form₂, …}, h]@: the terms grouped by their
-- power of the first form, each group's coefficient collected by the
-- rest, and @h@ applied to the coefficients the last form leaves; with no
-- form, the expression as it is. 'Nothing' where a term has a base of a
-- form in a denominator, where WL returns the input whole, as its
-- @Exponent@ stays unevaluated there: a factor to a negative number whose
-- base has the form's base outside every function and symbolic exponent,
-- as @1/(1 + x)@, @1/Sqrt[1 + x]@ and @1/(y + Sqrt[x])@ have @x@. A
-- reciprocal that has it only inside one, as @1/f[x]@, @1/(1 + E^x)@ and
-- @1/(c + x^n)@ do, or a symbolic negative exponent, as in @E^-x@ and
-- @x^-n@, is a coefficient.
--
-- What WL 15.0.1 does, read off its answers on 2026-12-18:
--
-- * A sum is expanded by 'algebraicExpandIn', which leaves alone what is
--   free of the form's bases, and its terms grouped:
--   @Collect[(1 + x)^2 (a + b) + c x, x]@ is
--   @a + b + (2 (a + b) + c) x + (a + b) x^2@.
-- * A product is split into its factors free of the bases and the rest.
--   Only the rest is expanded and grouped, and the free factors multiply
--   each group's coefficient, so @Collect[(a x + b x)/(c + d), x]@ is
--   @((a + b) x)/(c + d)@, where @Collect[(a x + b x)/(c + d) + e x, x]@ has
--   the coefficient @a/(c + d) + b/(c + d) + e@.
-- * Only a number as the exponent of a base counts: a term's power of the
--   form is its exponent over the form's. @x^n@, @Sin[x]@ and
--   @Sqrt[1 + x]@ are coefficients, of @x^0@ where nothing else is.
-- * A product form groups a term only where every base has exactly the
--   form's exponent: @Collect[x + a x y + x^2 y^2, x y, h]@ is
--   @x y h[a] + h[x + x^2 y^2]@.
-- * A form that is a sum is one base, not distributed:
--   @Collect[a (1 + x) + b (1 + x), 1 + x]@ is @(a + b) (1 + x)@.
-- * @h@ reaches each group there is, @x^0@'s included, and 0 when there is
--   none: @Collect[x, x, h]@ is @x h[1]@ and @Collect[0, x, h]@ is @h[0]@.
collect :: (Expr -> Expr) -> [Form] -> Expr -> Either Undefined (Maybe Expr)
collect h forms e = case forms of
  [] -> Right (Just e)
  _ -> runCollect (collectBy h forms e)

-- | A collection's outcome: a base in a denominator stops it.
data Stop = Stopped | Met Undefined

runCollect :: Either Stop Expr -> Either Undefined (Maybe Expr)
runCollect = \case
  Right r -> Right (Just r)
  Left Stopped -> Right Nothing
  Left (Met u) -> Left u

met :: Either Undefined a -> Either Stop a
met = first Met

collectBy :: (Expr -> Expr) -> [Form] -> Expr -> Either Stop Expr
collectBy h forms e = case forms of
  [] -> Right (h e)
  form : rest -> do
    groups <- grouped form e
    if null groups
      then collectBy h rest (Int_ 0)
      else do
        ts <- forM groups $ \(g, c) -> do
          c' <- collectBy h rest c
          p <- met (formPower form g)
          met (times [p, c'])
        met (plus ts)

-- | The form to a power, as its bases' powers: @x^2@ to @3/2@ is @x^3@.
formPower :: Form -> Rational -> Either Undefined Expr
formPower form g
  | g == 0 = Right (Int_ 1)
  | otherwise = traverse (\(b, k) -> power b (mkRational (g * k))) form >>= times

-- | The expression's terms grouped by their power of the form, in
-- increasing order, each with its coefficient.
grouped :: Form -> Expr -> Either Stop [(Rational, Expr)]
grouped form e = do
  parts <- case e of
    Times _ | e `notElem` bases -> term e
    _ -> do
      r <- met (algebraicExpandIn atomic e)
      map (second pure) <$> traverse (splitTerm form) (termsOf r)
  traverse (\(g, cs) -> (g,) <$> met (plus cs)) (Map.toAscList (Map.fromListWith (flip (<>)) parts))
  where
    bases = map fst form
    free u = all (freeOf u) bases
    atomic u = u `elem` bases || free u
    termsOf = \case
      u@(Plus ts) | u `notElem` bases -> ts
      u -> [u]
    factorsOf' = \case
      Times fs -> fs
      u -> [u]
    term t = case partition free (factorsOf' t) of
      (_, []) -> Right [(0, [t])]
      (fs, gs) -> do
        r <- met (times gs >>= algebraicExpandIn atomic)
        split <- traverse (splitTerm form) (termsOf r)
        forM (Map.toList (Map.fromListWith (flip (<>)) [(g, [c]) | (g, c) <- split])) $ \(g, cs) -> do
          c <- met (plus cs >>= \s -> times (fs <> [s]))
          pure (g, [c])

-- | A term's power of the form and its coefficient.
splitTerm :: Form -> Expr -> Either Stop (Rational, Expr)
splitTerm form t = do
  (exps, rest) <- foldlM step (Map.empty, []) (factors t)
  let ratios = [Map.findWithDefault 0 b exps / k | (b, k) <- form]
  case (ratios, form) of
    _ | Map.null (Map.filter (/= 0) exps) -> Right (0, t)
    ([g], _) -> (g,) <$> met (times (reverse rest))
    -- a product form: only its own exponents count
    _ | all (== 1) ratios -> (1,) <$> met (times (reverse rest))
    _ -> Right (0, t)
  where
    bases = map fst form
    factors = \case
      Times fs -> fs
      u -> [u]
    step (exps, rest) f = case f of
      _ | f `elem` bases -> Right (Map.insertWith (+) f 1 exps, rest)
      Power b (Num n) | b `elem` bases -> Right (Map.insertWith (+) b (toRational' n) exps, rest)
      Power b (Num n) | n < NInt 0 && exposes b -> Left Stopped
      _ -> Right (exps, f : rest)
    -- whether a base of the form is in it outside every function and
    -- symbolic exponent, where WL's Exponent would see it
    exposes u =
      u `elem` bases || case u of
        Plus ts -> any exposes ts
        Times fs -> any exposes fs
        Power b (Num _) -> exposes b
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
expandProduct r s = case (r, s) of
  (Plus ts, _) -> traverse (`expandProduct` s) ts >>= plus
  (_, Plus _) -> expandProduct s r
  _ -> times [r, s]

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
  where
    isSum = \case
      Plus _ -> True
      _ -> False
