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
    expandRootsIn,
    expandMerged,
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

import Cassini.Core.Expr (Expr, mkRational, pattern App, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (symbol)
import Cassini.Number (Number (NInt, NRat), toRational')
import Cassini.Simplify.Automatic (Undefined, factors, summands)
import Cassini.Simplify.Elementary (everyNode, plus, power, rebuildArgs, subterms, times)
import Cassini.Structure (freeOf)
import Data.HashMap.Strict qualified as HashMap
import Data.HashSet qualified as HashSet
import Data.List (partition)
import Data.List qualified as List
import Data.Map.Strict qualified as Map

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
-- expanded again.
expandRootsIn :: (Expr -> Bool) -> Expr -> Either Undefined Expr
expandRootsIn opaque = expandRootsInFrom opaque HashSet.empty

-- | 'expandRootsIn', taking the subterms in the set as expanded already.
expandRootsInFrom :: (Expr -> Bool) -> HashSet Expr -> Expr -> Either Undefined Expr
expandRootsInFrom = expandRootsOf Whole (const True)

-- | 'algebraicExpand', expanding again a sum that two roots multiplied into
-- but splitting no root: @(1 + x)^(1/2) (y (1 + x)^(1/2) + z)@ is
-- @y + x y + z (1 + x)^(1/2)@, and @(1 + x)^(3/2)@ is itself.
expandMerged :: Expr -> Either Undefined Expr
expandMerged = expandRootsOf Whole (const False) (const False) HashSet.empty

-- | Whether a sum to a symbolic exponent gives up the positive integer in it,
-- as @Collect@'s does and @Expand@'s does not: @(1 + x)^(1 + n)@ is
-- @(1 + x)^n + x (1 + x)^n@ to 'Split'.
data Symbolic = Whole | Split
  deriving stock (Eq)

-- | 'expandRootsInFrom', splitting only the improper powers whose base the
-- first predicate holds of.
expandRootsOf :: Symbolic -> (Expr -> Bool) -> (Expr -> Bool) -> HashSet Expr -> Expr -> Either Undefined Expr
expandRootsOf symbolic splits opaque known = algebraicExpandInFrom opaque known >=> settleRoots
  where
    settleRoots u
      | opaque u || not (any unexpanded (summands u)) = Right u
      | otherwise = traverse splitRoots (summands u) >>= plus >>= expandRootsOf symbolic splits opaque HashSet.empty
    splitRoots t = traverse splitRoot (factors t) >>= expandProductsIn opaque
    -- an improper power as its integer part, expanded, times the root
    splitRoot f = case f of
      Power b (Num (NRat q))
        | isImproper b q -> do
            let n = floor q
            power b (mkRational (q - toRational n)) >>= wholeTimes b n
      Power b q | Just (n, rest) <- symbolicWhole b q -> plus rest >>= power b >>= wholeTimes b n
      _ -> Right f
    wholeTimes b n root = do
      whole <- case b of
        Plus _ -> (: []) <$> expandPower b n
        _ -> power b (Int_ n) >>= traverse (algebraicExpandIn opaque) . factors
      -- with the root among the factors, a free sum among them keeps it:
      -- ((a + b) (1 + x))^(3/2) has a term (a + b) ((a + b) (1 + x))^(1/2)
      expandProductsIn opaque (root : whole)
    symbolicWhole b q
      | symbolic == Split, hasOpenSum b = mfilter ((> 0) . fst) (integerPart q)
      | otherwise = Nothing
    unexpanded t = case factors t of
      [f] -> improper f
      fs -> any (\f -> isOpenSum f || improper f) fs
    improper = \case
      Power b (Num (NRat q)) -> isImproper b q
      Power b (Int_ n) -> n >= 2 && isOpenSum b
      Power b q -> isJust (symbolicWhole b q)
      _ -> False
    isImproper b q = q > 1 && splits b && hasOpenSum b
    -- a sum, or a power of one or a product with either, as WL 15.0.1's
    -- Expand[((1 + x)^2)^(3/2)] and Expand[(x (1 + y))^(3/2)] split too
    hasOpenSum b = any isSumPower (factors b)
    isSumPower = \case
      Power b (Int_ n) -> n >= 2 && isOpenSum b
      f -> isOpenSum f
    isOpenSum = \case
      u@(Plus _) -> not (opaque u)
      _ -> False

-- | The expanded product of expanded factors, distributing only over the sums
-- the predicate does not hold of. A sum it holds of is one factor until the
-- end: multiplied in turn, the @a + b@ of @(a + b) (1 + x) z@ would join the
-- terms of @a + b + (a + b) x@, and @z@ be distributed over it.
expandProductsIn :: (Expr -> Bool) -> [Expr] -> Either Undefined Expr
expandProductsIn opaque fs = case partition isFree fs of
  (free@(_ : _), rest) | any isSum rest -> do
    whole <- times free
    foldlM (expandProductIn opaque) stand rest >>= putBack [(whole, stand)]
  _ -> foldlM (expandProductIn opaque) (Int_ 1) fs
  where
    stand = Sym (symbol "Cassini`Private`" "free")
    isFree u = isSum u && opaque u
    isSum = \case
      Plus _ -> True
      _ -> False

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
              Times _ -> do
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

-- | An expanded expression with the numbers in its terms' exponents
-- distributed: expanding makes new ones, the @x^(2 (1 + n))@ of
-- @(x^(1 + n) + y)^2@, which is @x^(2 + 2 n)@ to WL.
expandExponents :: (Expr -> Bool) -> Expr -> Either Undefined Expr
expandExponents opaque u
  | any (any (isJust . distributed) . factors) (summands u) = traverse (traverse expanded . factors >=> times) (summands u) >>= plus
  | otherwise = Right u
  where
    expanded f = maybe (Right f) (\(b, ts) -> plus ts >>= power b) (distributed f)
    distributed f = case f of
      Power b q | not (opaque f), Just ts <- exponentTerms q, summands q /= ts -> Just (b, ts)
      _ -> Nothing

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
      Power b e | (below@(_ : _), above) <- partition isNegative (summands e) -> do
        n <- plus above >>= power b
        d <- traverse (\t -> times [Int_ (-1), t]) below >>= plus >>= power b
        pure (n, d)
      _ -> Right (f, Int_ 1)
    isNegative = \case
      Times (Num k : _) -> k < NInt 0
      Num k -> k < NInt 0
      _ -> False

-- | A form @Collect@ collects by: its bases, each with its exponent in it.
-- @x@ is @[(x, 1)]@, @x^2@ is @[(x, 2)]@ and @x y@ is @[(x, 1), (y, 1)]@. A
-- number in a product form is one of its bases: @2 x@ is @[(2, 1), (x, 1)]@.
type Form = [(Expr, Rational)]

-- | WL's @Collect[expr, {form₁, form₂, …}, h]@: the terms grouped by their
-- power of the first form, each group's coefficient collected by the
-- rest, and @h@ applied to the coefficients the last form leaves; with no
-- form, the expression as it is. The expression as it is too where a term
-- has a base of a form in a denominator, where WL returns the input whole, by
-- a rule of its own: a factor to a negative number whose base has the
-- form's base outside every function and symbolic exponent,
-- as @1/(1 + x)@, @1/Sqrt[1 + x]@ and @1/(y + Sqrt[x])@ have @x@. A
-- reciprocal that has it only inside one, as @1/f[x]@, @1/(1 + E^x)@ and
-- @1/(c + x^n)@ do, or a symbolic negative exponent, as in @E^-x@ and
-- @x^-n@, is a coefficient. It is not the rule of WL's @Exponent@, which
-- stays unevaluated for @x + 1/f[x]@, @x + 1/(1 + E^x)@ and
-- @x + 1/(c + x^n)@, and answers for @x + 1/Sqrt[1 + x]@.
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
-- * Only a number as the exponent of a base counts, an integer in a sum
--   included, so @x^(1 + n)@ is @x@ times @x^n@: a term's power of the
--   form is its exponent over the form's. @x^n@, @Sin[x]@ and
--   @Sqrt[1 + x]@ are coefficients, of @x^0@ where nothing else is.
-- * A form that is a symbolic power counts the rational multiples of its
--   exponent, in a sum too: @Collect[a E^(2 x) + b E^(2 x), E^x]@ is
--   @(a + b) E^(2 x)@, and @E^(x + y)@ is @E^x@ times @E^y@. One whose
--   exponent is a sum counts only itself: @E^(2 x + 2 y)@ is a coefficient
--   of @E^(x + y)@.
-- * A product form is found only where every base has exactly the form's
--   exponent, before anything is expanded ('standIn'):
--   @Collect[x + a x y + x^2 y^2, x y, h]@ is @x y h[a] + h[x + x^2 y^2]@,
--   but @Collect[(x y + z)^2, x y, h]@ is
--   @x^2 y^2 h[1] + x y h[2 z] + h[z^2]@. One with a number in it is found
--   only where the number is: @Collect[x + 2 x y, 2 x, h]@ is
--   @h[x] + 2 x h[y]@, and @(1 + x)^2@ is free of @2 x@.
-- * A form that is a sum is one base, not distributed, and is found in a
--   longer sum too: @Collect[a (x + y + z) + b (x + y), x + y]@ is
--   @(a + b) (x + y) + a z@ ('standIn').
-- * @h@ reaches each group there is, @x^0@'s included, and 0 when there is
--   none: @Collect[x, x, h]@ is @x h[1]@ and @Collect[0, x, h]@ is @h[0]@.
--   A group whose terms cancel is left out.
collect :: (Expr -> Expr) -> [Form] -> Expr -> Either Undefined Expr
collect h forms e = case forms of
  [] -> Right e
  _ -> do
    (sums, forms', e') <- standIn forms e
    let found = map (map symbolicForm) forms'
    case collectBy (fmap h . putBack sums) (zip3 (map (map symbolicForm) forms) found (map (mergedIn e') found)) e' of
      Right r -> Right r
      Left Stopped -> Right e
      Left (Met u) -> Left u
  where
    symbolicForm (b, k) = maybe (b, k) (second (* k)) (symbolicMultiple b)

-- | A symbol for each form that is a product, or a sum to an integer power,
-- put in its place in the expression and in the other forms, with what they
-- stand for. Every one goes in before any grouping, in the forms' order, so
-- @{x, x + y}@ collects @x + y + z@ by @x + y@, and @{x, x y}@ collects
-- @a x y + b x@ by @x y@. What WL 15.0.1 does, read off its answers on
-- 2026-12-21 and 2026-12-22:
--
-- * A sum with all the form's terms, each with its own coefficient, gives
--   them up for the symbol and is searched no deeper, as by @ReplaceAll@:
--   @Collect[(x + y)^2 + x + y + z, x + y, h]@ is
--   @(x + y) h[1] + h[(x + y)^2 + z]@, and @2 x + 2 y + z@ has no @x + y@.
--   So does a product with all the form's factors:
--   @Collect[x y/(x y + z), x y, h]@ is @x y h[1/(x y + z)]@.
-- * Powers are searched, exponents too, but no function's arguments:
--   @(p + q) f[x + y]@ is free of @x + y@, and @(p + q) E^(x + y)@ is not.
-- * A form that is a sum itself is not searched for an earlier one: by
--   @{x + y, x + y + z}@, @x + y + z@ is @x + y@ and @z@. Nor is a product.
-- * Neither is found under a root: @Collect[a Sqrt[x y] + x y, x y, h]@
--   is @x y h[1] + h[a Sqrt[x y]]@, and @Collect[a Sqrt[x + y] + x + y, x + y, h]@
--   is @(x + y) h[1] + h[a Sqrt[x + y]]@.
-- * The sum under a root is no such form: @Collect[x + y + z, Sqrt[x + y], h]@
--   is @h[x + y + z]@.
standIn :: [Form] -> Expr -> Either Undefined ([(Expr, Expr)], [Form], Expr)
standIn forms e = do
  forms' <- traverse inForm forms
  whole <- traverse (\(form, t) -> (,t) <$> written form) stands
  (whole,forms',) <$> replaceAll e
  where
    stands = [(form, Sym (symbol "Cassini`Private`" ("collected" <> show k))) | (k, form) <- zip [1 :: Int ..] (ordNub (mapMaybe compound forms))]
    -- a sum stands without the form's exponent in it, a product whole
    compound = \case
      [(b@(Plus _), q)] | isWhole q -> Just [(b, 1)]
      form@(_ : _ : _) -> Just form
      _ -> Nothing
    isWhole q = q == toRational (floor q :: Integer)
    written = \case
      [(b, _)] -> Right b
      form -> times (formFactors form)
    replaceAll u = foldlM (\v (form, t) -> replaceForm form t v) u stands
    inForm form = case compound form >>= (`List.lookup` stands) of
      Just t -> Right [(t, case form of [(_, q)] -> q; _ -> 1)]
      -- a base under a root stays as written, as it does in the expression
      Nothing -> traverse (\(b, q) -> (,q) <$> (if isPlus b || not (isWhole q) then Right b else replaceAll b)) form
    isPlus = \case
      Plus _ -> True
      _ -> False
    replaceForm form t = go
      where
        (termsOf, factorsIn) = case form of
          [(b, _)] -> (Just (summands b), Nothing)
          _ -> (Nothing, Just (formFactors form))
        go u = case u of
          Plus ts
            | Just bs <- termsOf, all (`elem` ts) bs -> plus (t : filter (`notElem` bs) ts)
            | otherwise -> traverse go ts >>= plus
          Times fs
            | Just bs <- factorsIn, all (`elem` fs) bs -> times (t : filter (`notElem` bs) fs)
            | otherwise -> traverse go fs >>= times
          Power _ (Num (NRat _)) -> Right u
          Power b q -> join (power <$> go b <*> go q)
          _ -> Right u

-- | A form's powers, as its factors in an expression.
formFactors :: Form -> [Expr]
formFactors form = [if k == 1 then b else Power b (mkRational k) | (b, k) <- form]

-- | The forms 'standIn' replaced, in their symbols' places again.
putBack :: [(Expr, Expr)] -> Expr -> Either Undefined Expr
putBack [] = Right
putBack sums = go
  where
    symbols = [(t, b) | (b, t) <- sums]
    go u = case u of
      Sym _ -> Right (fromMaybe u (List.lookup u symbols))
      Plus ts -> traverse go ts >>= plus
      Times fs -> traverse go fs >>= times
      Power b q -> join (power <$> go b <*> go q)
      _ -> Right u

-- | A power to a symbolic exponent, as the power without the exponent's
-- rational factor, and that factor: @E^(2 x)@ is @(E^x, 2)@. A sum has no
-- multiples: @E^(2 (x + y))@ is itself.
symbolicMultiple :: Expr -> Maybe (Expr, Rational)
symbolicMultiple = \case
  Power _ (Num _) -> Nothing
  u@(Power _ (Times [Num _, Plus _])) -> Just (u, 1)
  Power b (Times (Num k : rest)) -> Just (Power b (case rest of [s] -> s; _ -> Times rest), toRational' k)
  u@(Power _ _) -> Just (u, 1)
  _ -> Nothing

-- | Whether a form's base is nowhere in an expression, nor is a rational
-- multiple of it when it is a symbolic power.
freeOfBase :: Expr -> Expr -> Bool
freeOfBase u b
  | isNothing (symbolicMultiple b) = freeOf u b
  | otherwise = go u
  where
    go v =
      (fst <$> symbolicMultiple v) /= Just b && isNothing (splitExponent b v) && case v of
        App h as -> go h && all go as
        _ -> True

-- | 'freeOfBase', but for what is in a function's arguments: @(1 + f[x])^2@
-- is a coefficient of @x@ as it is. A symbolic exponent is searched whole,
-- so @(1 + E^f[x])^2@ is not one, and a base that is a symbolic power is
-- looked for in functions too, both as in WL 15.0.1.
freeOutside :: Expr -> Expr -> Bool
freeOutside u b
  | isNothing (symbolicMultiple b) = go u
  | otherwise = freeOfBase u b
  where
    go v =
      v /= b && case v of
        Plus ts -> all go ts
        Times fs -> all go fs
        Power c (Num _) -> go c
        Power c q -> go c && freeOf q b
        _ -> True

-- | Whether a factor of a product is free of a form's base: it has none
-- outside every function and symbolic exponent. So @(1 + E^x)^2 x@ has the
-- coefficient @(1 + E^x)^2@, though a sum with that term is expanded, as in
-- WL 15.0.1. An integer in a symbolic exponent is outside it:
-- @(1 + x^(1 + n))^2@ is not free of @x@, nor @(1 + x)^(1 + n)@.
freeFactor :: Expr -> Expr -> Bool
freeFactor u b = go u
  where
    go v =
      v /= b && (fst <$> symbolicMultiple v) /= Just b && isNothing (splitExponent b v) && case v of
        Plus ts -> all go ts
        Times fs -> all go fs
        Power c (Num _) -> go c
        Power c q | isJust (integerPart q) -> go c
        _ -> True

-- | The terms of an exponent that is a sum, or a number times one, with the
-- numbers in it distributed: automatic simplification leaves the
-- @x^(2 (1 + n))@ that @(x^(1 + n))^2@ becomes, and the @x^(1 + 2 (1 + n))@
-- that @x@ times it does.
exponentTerms :: Expr -> Maybe [Expr]
exponentTerms = \case
  Plus ts
    | any (isJust . exponentTerms) ts -> summands <$> rightToMaybe (plus (concatMap distributed ts))
    | otherwise -> Just ts
  Times [k@(Num _), Plus ts] -> rightToMaybe (traverse (\t -> times [k, t]) (distributed (Plus ts)))
  _ -> Nothing
  where
    distributed t = fromMaybe [t] (exponentTerms t)

-- | The integer in an exponent that is a sum, and the rest of its terms.
integerPart :: Expr -> Maybe (Integer, [Expr])
integerPart q = case partition isInteger <$> exponentTerms q of
  Just (Int_ k : _, rest) -> Just (k, rest)
  _ -> Nothing

isInteger :: Expr -> Bool
isInteger = \case
  Int_ _ -> True
  _ -> False

isFraction :: Expr -> Bool
isFraction = \case
  Num (NRat _) -> True
  _ -> False

-- | A power whose exponent is a sum, as a form's base to a number and what
-- is left of the sum: for @x@, @x^(1 + n)@ is @x@ times @x^n@, and for @E^x@,
-- @E^(2 x + y)@ is @(E^x)^2@ times @E^y@, and so is a multiple of a sum:
-- @x^(2 (1 + n))@ is @x^2@ times @x^(2 n)@. A base whose own exponent is a sum
-- is found only whole: WL 15.0.1's @E^(2 x + 2 y)@ is a coefficient of
-- @E^(x + y)@. The number a plain base takes is an
-- integer: WL 15.0.1 keeps @x^(1/2 + n)@ whole.
splitExponent :: Expr -> Expr -> Maybe (Rational, Either Undefined Expr)
splitExponent b = \case
  Power c e | Just ts <- exponentTerms e -> case b of
    _ | b == c, (Int_ k : _, others) <- partition isInteger ts -> Just (toRational k, rest c others)
    Power c' s
      | c' == c,
        isJust (symbolicMultiple b) -> do
          let parts = map splitNumber (summands s)
              shared = map splitNumber ts
          (k, s') <- listToMaybe parts
          q <- (/ k) . fst <$> find ((== s') . snd) shared
          guard (q == 1 || length parts == 1)
          let wanted = map (first (* q)) parts
          guard (all (`elem` shared) wanted)
          Just (q, rest c [t | (t, m) <- zip ts shared, m `notElem` wanted])
    _ -> Nothing
  _ -> Nothing
  where
    rest c others = plus others >>= power c

-- | A term as its rational factor and the rest.
splitNumber :: Expr -> (Rational, Expr)
splitNumber = \case
  Num k -> (toRational' k, Int_ 1)
  Times [Num k, t] -> (toRational' k, t)
  Times (Num k : fs) -> (toRational' k, Times fs)
  t -> (1, t)

-- | What a power of a form's base in an expanded term can only be the
-- product of two others, as the input has no such power itself. WL groups the
-- factors before it multiplies them, so @(1 + x^(1/2)) (a + x^n) + x@ has
-- @x^(1/2)@ times @x^n@, though it keeps an input's @x^(1/2 + n)@ whole; and
-- @(y + E^(a + b))^2@ has the square of @E^(a + b)@, though an input's
-- @E^(2 a + 2 b)@ is a coefficient. An input with one keeps them all whole.
data Merged = Merged
  { -- | a fraction in an exponent that is a sum
    fractions :: Bool,
    -- | a number times an exponent that is a sum
    multiples :: Bool
  }

mergedIn :: Expr -> Form -> Merged
mergedIn e form = Merged {fractions = not (has hasFraction e), multiples = not (has isMultiple e)}
  where
    bases = map fst form
    has p = go
      where
        go u =
          p u || case u of
            App h as -> go h || any go as
            _ -> False
    hasFraction = \case
      Power c q -> c `elem` bases && any (any isFraction) (exponentTerms q)
      _ -> False
    isMultiple = isJust . sumMultiple bases

-- | A base that is a power to a sum, and the number other than 1 that a
-- power's exponent is times that sum, distributed or not.
sumMultiple :: [Expr] -> Expr -> Maybe (Expr, Rational)
sumMultiple bases = \case
  Power c q | Just ts <- exponentTerms q -> asum (map (\b -> (b,) <$> ratio c (map splitNumber ts) b) bases)
  _ -> Nothing
  where
    ratio c ts = \case
      Power c' (Plus ss)
        | c' == c,
          parts@((k, s) : _) <- map splitNumber ss -> do
            q <- (/ k) . fst <$> find ((== s) . snd) ts
            guard (q /= 1 && length parts == length ts && all ((`elem` ts) . first (* q)) parts)
            Just q
      _ -> Nothing

-- | A collection's outcome: a base in a denominator stops it.
data Stop = Stopped | Met Undefined

met :: Either Undefined a -> Either Stop a
met = first Met

-- | 'collect' by forms that each come as written in the answer and as found
-- in the expression, where 'standIn' put symbols for sums and products.
collectBy :: (Expr -> Either Undefined Expr) -> [(Form, Form, Merged)] -> Expr -> Either Stop Expr
collectBy h forms e = case forms of
  [] -> met (h e)
  (written, form, merged) : rest -> do
    groups <- grouped merged form e
    -- a group whose terms cancel is no group, so h does not reach it; 0
    -- itself is one, as Collect[0, x, h] is h[0]
    ts <- forM (filter (\(_, c) -> c /= Int_ 0 || e == Int_ 0) groups) $ \(g, c) -> do
      c' <- collectBy h rest c
      p <- met (formPower written g)
      met (times [p, c'])
    met (plus ts)

-- | The form to a power, as its bases' powers: @x^2@ to @3/2@ is @x^3@.
formPower :: Form -> Rational -> Either Undefined Expr
formPower form g
  | g == 0 = Right (Int_ 1)
  | otherwise = traverse (\(b, k) -> basePower b (mkRational (g * k))) form >>= times
  where
    basePower b q = case b of
      Power c s | isJust (symbolicMultiple b) -> times [q, s] >>= power c
      _ -> power b q

-- | The expression's terms grouped by their power of the form, in
-- increasing order, each with its coefficient.
grouped :: Merged -> Form -> Expr -> Either Stop [(Rational, Expr)]
grouped _ [(b@(Plus _), k)] e | denominator k /= 1 = groupedByRoot b k e
grouped merged form e = case e of
  Times _
    | e `notElem` bases,
      not (hasNumber form) -> case partition (\f -> all (freeFactor f) bases) (factors e) of
        (_, []) -> Right [(0, e)]
        (fs, gs) -> do
          groups <- met (times gs >>= expand) >>= split
          traverse (\(g, c) -> (g,) <$> met (times (fs <> [c]))) groups
  _ -> met (expand e) >>= split
  where
    -- a sum that two roots multiplied into is expanded again and an improper
    -- root of it split, unless the powers of it there are all powers of an
    -- improper one: (1 + x)^(3/2) is a coefficient whole, and splits beside
    -- (1 + x)^(1/2). WL 15.0.1's rule, read off its answers on 2026-12-23
    --
    -- A term that is a power of the form times what is free of it outside
    -- functions is left as it is, so (1 + f[x])^2 is a coefficient whole;
    -- any other term is expanded, over its 1 + f[x] too
    expand u
      | u `elem` bases = Right u
      | otherwise = case partition isSettled (summands u) of
          ([], _) -> expandOpen u
          (settled, open) -> plus open >>= expandOpen >>= \r -> plus (r : settled)
    isSettled t = not (hasNumber form) && all (\f -> free f || isBasePower f) (factors t)
    isBasePower = \case
      Power b (Num _) | b `elem` bases -> True
      f -> f `elem` bases
    expandOpen u = do
      r <- algebraicExpandIn atomic u
      let kept = keptSums (concatMap sumPowers (summands r))
          isKept = (`HashSet.member` kept)
      expandRootsOf Split (not . isKept) (\v -> atomic v || isKept v) HashSet.empty r
    bases = map fst form
    free
      | hasNumber form = freeOfProduct
      | otherwise = \u -> all (freeOutside u) bases
    freeOfProduct u =
      not (isProductForm form u) && case u of
        App f as -> freeOfProduct f && all freeOfProduct as
        _ -> True
    atomic u = u `elem` bases || (if hasNumber form then free u else all (freeOfBase u) bases)
    terms u = if u `elem` bases then [u] else summands u
    -- each group's terms are summed by 'plus', so their order is no matter
    split r = do
      parts <- traverse (splitTerm merged form) (terms r)
      traverse (\(g, cs) -> (g,) <$> met (plus cs)) (Map.toAscList (Map.fromListWith (<>) [(g, [c]) | (g, c) <- parts]))

-- | 'grouped' by a root of a sum, @b^k@. Only a fractional power of @b@ is a
-- power of the form, and a whole one is as any other sum. WL 15.0.1's rules,
-- read off its answers on 2026-12-24:
--
-- * An expression with no root of @b@ outside functions is one coefficient
--   as it is: @Collect[a (1 + x) + b (1 + x), Sqrt[1 + x], h]@ is
--   @h[a (1 + x) + b (1 + x)]@. So is a factor of a product.
-- * Any other is expanded whole, over sums free of the root too.
-- * A fractional power gives its whole part to the coefficient, so by
--   @Sqrt[1 + x]@, @a (1 + x)^(-1/2)@ is in @(1 + x)^(1/2)@'s as
--   @a (1 + x)^(-1)@, unless the numerators of all those there and of @k@
--   have a common factor: by @(1 + x)^(2/3)@, @(1 + x)^(4/3)@ is a group,
--   and so is the @(1 + x)^2@ that @(c + (1 + x)^(2/3))^3@ gives.
-- * A fraction in a symbolic exponent is a root too: @a (1 + x)^(1/2 + n)@ is
--   in @(1 + x)^(1/2)@'s as @a (1 + x)^n@.
groupedByRoot :: Expr -> Rational -> Expr -> Either Stop [(Rational, Expr)]
groupedByRoot b k e
  | free e = Right [(0, e)]
  | Times fs <- e = do
      let (frees, roots) = partition free fs
      groups <- met (times roots) >>= expandAndSplit
      traverse (\(g, c) -> (g,) <$> met (times (frees <> [c]))) groups
  | otherwise = expandAndSplit e
  where
    free u = rootFree free u && not (any (any hasNumberIn . factors) (summands u))
    -- a number in a symbolic exponent of b's
    hasNumberIn = \case
      Power c q -> c == b && any (any isNumber) (exponentTerms q)
      _ -> False
    isNumber = \case
      Num _ -> True
      _ -> False
    -- a power of b with a fraction in its exponent, and what is left of that
    rootOf = \case
      Power c (Num q) | c == b, isRoot q -> Just (toRational' q, [])
      Power c q | c == b, (Num k' : _, others) <- partition isFraction (fromMaybe [] (exponentTerms q)) -> Just (toRational' k', others)
      _ -> Nothing
    -- a symbolic exponent hides a root in a denominator, as a function does
    exposes = not . rootFree (const True)
    rootFree inExponent = go
      where
        go = \case
          Power c (Num q) -> not (c == b && isRoot q) && go c
          Power c q -> go c && inExponent q
          Plus ts -> all go ts
          Times fs -> all go fs
          _ -> True
    isRoot q = denominator (toRational' q) /= 1
    expandAndSplit u = do
      r <- met (algebraicExpandIn (const False) u)
      let powers = concatMap sumPowers (summands r)
          rootPowers = [numerator q | t <- summands r, Just (q, _) <- map rootOf (factors t)]
          isWhole = foldl' gcd (numerator k) rootPowers /= 1
          kept = (if isWhole then HashSet.insert else HashSet.delete) b (keptSums powers)
          isKept = (`HashSet.member` kept)
      r' <- met (expandRootsOf Split (not . isKept) isKept HashSet.empty r)
      parts <- traverse (splitRoot isWhole) (summands r')
      traverse (\(g, cs) -> (g,) <$> met (plus cs)) (Map.toAscList (Map.fromListWith (<>) [(g, [c]) | (g, c) <- parts]))
    splitRoot isWhole t = do
      (g, n, rest) <- foldlM (step isWhole) (0, 0, []) (factors t)
      c <- met (times (reverse rest))
      (g / k,) <$> met (if n > 0 then expandPower b n >>= expandProduct c else pure c)
    -- the power of the form, the whole power of b to expand, and the rest
    step isWhole (g, up, rest) f = case f of
      _ | Just (q, others) <- rootOf f -> do
        let n = if isWhole then 0 else floor q
        c' <- met (plus (Int_ (min 0 n) : others) >>= power b)
        Right (g + q - toRational n, up + max 0 n, c' : rest)
      Power c (Num q)
        | c == b, isWhole -> Right (g + toRational' q, up, rest)
        | q < NInt 0, exposes c -> Left Stopped
      _ -> Right (g, up, f : rest)

-- | The sums whose improper roots are not split: the numerators of the
-- exponents each has have a common factor.
keptSums :: [(Expr, Integer)] -> HashSet Expr
keptSums = HashMap.keysSet . HashMap.filter (/= 1) . HashMap.fromListWith gcd

-- | The numerators of the exponents a term has, by their bases: a common
-- factor of them all is an improper power the rest are powers of.
sumPowers :: Expr -> [(Expr, Integer)]
sumPowers t = case factors t of
  [Plus _] -> []
  fs -> mapMaybe sumPower fs
  where
    sumPower = \case
      u@(Plus _) -> Just (u, 1)
      Power b (Num k) | k > NInt 0 -> Just (b, numerator (toRational' k))
      _ -> Nothing

-- | Whether a form is a root of a number, @Sqrt[2]@: 'standIn' leaves no
-- product.
hasNumber :: Form -> Bool
hasNumber = any $ \case
  (Num _, _) -> True
  _ -> False

-- | Whether each of the form's powers is a factor of the expression.
isProductForm :: Form -> Expr -> Bool
isProductForm form u = all (`elem` factors u) (formFactors form)

-- | A term's power of the form and its coefficient.
splitTerm :: Merged -> Form -> Expr -> Either Stop (Rational, Expr)
splitTerm merged form t = do
  (exps, rest) <- foldlM step (Map.empty, []) (factors t)
  let ratios = [Map.findWithDefault 0 b exps / k | (b, k) <- form]
  case ratios of
    _ | all (== 0) exps -> Right (0, t)
    -- 'standIn' leaves a form one base
    [g] -> (g,) <$> met (times (reverse rest))
    _ -> Right (0, t)
  where
    bases = map fst form
    found
      | hasNumber form = isProductForm form
      | otherwise = (`elem` bases)
    step (exps, rest) f = case f of
      _ | f `elem` bases, not (underRoot f) -> Right (Map.insertWith (+) f 1 exps, rest)
      -- a root of a symbolic power is not that power's multiple: Sqrt[E^x]
      Power b (Num n) | b `elem` bases, isNothing (symbolicMultiple b) -> Right (Map.insertWith (+) b (toRational' n) exps, rest)
      _ | Just (b, q) <- symbolicMultiple f, b `elem` bases -> Right (Map.insertWith (+) b q exps, rest)
      _ | merged.multiples, Just (b, q) <- sumMultiple bases f -> Right (Map.insertWith (+) b q exps, rest)
      Power b q
        | merged.fractions,
          b `elem` bases,
          (Num k : _, others) <- partition isFraction (fromMaybe [] (exponentTerms q)) ->
            (\r -> (Map.insertWith (+) b (toRational' k) exps, r : rest)) <$> met (plus others >>= power b)
      _ | Just (b, q, r) <- splitOff f -> (\r' -> (Map.insertWith (+) b q exps, r' : rest)) <$> met r
      Power b (Num n) | n < NInt 0 && exposes b -> Left Stopped
      Power b q | Just (n, _) <- integerPart q, n < 0, exposes b -> Left Stopped
      _ -> Right (exps, f : rest)
    -- the 2 of 2 a is no power of the form Sqrt[2]
    underRoot = \case
      f@(Num _) -> any (\(b, k) -> b == f && k /= toRational (floor k :: Integer)) form
      _ -> False
    splitOff u = case bases of
      [b] -> (\(q, r) -> (b, q, r)) <$> splitExponent b u
      _ -> Nothing
    -- whether a base of the form is in it outside every function and
    -- symbolic exponent, where WL's Collect stops
    exposes u =
      found u || maybe False ((`elem` bases) . fst) (symbolicMultiple u) || isJust (splitOff u) || case u of
        Plus ts -> any exposes ts
        Times fs -> any exposes fs
        Power b (Num _) -> exposes b
        Power b q | isJust (integerPart q) -> exposes b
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
  where
    isSum = \case
      Plus _ -> True
      _ -> False
