{-# LANGUAGE PatternSynonyms #-}

-- | WL's @Collect@ (DESIGN.md §4.12), over the expansion of
-- "Cassini.Simplify.Rational".
--
-- No published algorithm is behind it: its rules are WL 15.0.1's, read off
-- that system's answers, as 'collect' and the functions under it state them.
module Cassini.Simplify.Collect
  ( Form,
    formOf,
    basePower,
    symbolicMultiple,
    matchedForm,
    reachable,
    collect,
  )
where

import Cassini.Core.Expr (Expr, mkRational, mkTimes, pattern App, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (symbol)
import Cassini.Number (Number (NInt, NRat), toRational')
import Cassini.Poly.Convert (splitNumber)
import Cassini.Simplify.Automatic (Undefined, factors, isConstant, isSum, summands)
import Cassini.Simplify.Elementary (everyNode, plus, power, times)
import Cassini.Simplify.Rational (Symbolic (Split), algebraicExpandIn, distributeNew, distributedTerms, expandPower, expandProduct, fractionPart, integerPart, putBack, settleRoots, throughArithmetic)
import Cassini.Structure (freeOf, freeOfPart, withoutOperands)
import Data.HashMap.Strict qualified as HashMap
import Data.HashSet qualified as HashSet
import Data.List (partition)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Vector qualified as V

-- | A form @Collect@ collects by: its bases, each with its exponent in it.
-- @x@ is @[(x, 1)]@, @x^2@ is @[(x, 2)]@ and @x y@ is @[(x, 1), (y, 1)]@. A
-- number in a product form is one of its bases: @2 x@ is @[(2, 1), (x, 1)]@.
type Form = [Base]

-- | A base with its exponent.
type Base = (Expr, Rational)

-- | The form an expression is: its factors' bases.
formOf :: Expr -> Form
formOf = map basePower . factors

-- | A power to a number other than 0 as its base and exponent; anything else
-- to 1.
basePower :: Expr -> Base
basePower = \case
  Power b (Num k) | toRational' k /= 0 -> (b, toRational' k)
  f -> (f, 1)

-- | A form's powers, as its factors in an expression.
formFactors :: Form -> [Expr]
formFactors = map (\(b, k) -> if k == 1 then b else Power b (mkRational k))

-- | The form an expression that a pattern matched is. A power stands for its
-- base: @Collect[e, _^2]@ collects @x^4@ and @x@ where @x^2@ is in @e@, as
-- WL's does. A root of a sum is a form of its own, as the sum is not found
-- under it.
matchedForm :: Expr -> Form
matchedForm = \case
  Power b (Num k) | not (isConstant b), not (isSum b) || isWhole (toRational' k) -> [(b, 1)]
  u -> formOf u

-- | The forms left once those no term can have are dropped. A product or sum
-- form is taken out of functions' arguments too, so a form with one there is
-- no longer found: @Collect[a f[x y] + b f[x y], _Times, h]@ has the form
-- @x y@, and is @h[a f[x y] + b f[x y]]@. A lone base is dropped for any such
-- form, and a product or sum for one that comes before it or that the same
-- pattern matches: by @{a f[x y], x y}@ the first form is kept. All as in WL
-- 15.0.1, which keeps a form with @x y@ in an exponent or a head.
reachable :: [[Form]] -> [Form]
reachable groups = concat (zipWith keep (drop 1 (inits compounds)) groups)
  where
    -- only a sum or a product takes a form out, and only it is written whole
    compounds = map (map (mkTimes . formFactors) . filter isCompound) groups
    keep upTo =
      let before = concat upTo
       in filter (\form -> not (any (`takes` form) (if isCompound form then before else concat compounds)))
    takes p = not . all (all (`freeOfPart` p) . arguments . fst)
    isCompound = \case
      [(b, _)] -> isSum b
      _ -> True
    -- the arguments of the functions in a base, but for those in an exponent
    arguments = \case
      Plus ts -> concatMap arguments ts
      Times ts -> concatMap arguments ts
      Power b _ -> arguments b
      App _ as -> V.toList as
      _ -> []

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
    (stands, bases, e') <- standIn forms e
    let found = map symbolicForm bases
    (own, e'') <- standForPowers found e'
    let restored = putBack own.symbols >=> putBack stands
        splitting (b, _) = foldl' gcd 0 [numerator q | Power c s <- map snd own.symbols <> own.ownForms, c == b, Just (q, _) <- [fractionPart s]] == 1
    case collectBy own (fmap h . restored) [(map symbolicForm form, b, splitting b) | (form, b) <- zip forms found] e'' of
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
--
-- The answer is each symbol with what it stands for, the forms as they are
-- found in the expression, one base each, and the expression.
standIn :: [Form] -> Expr -> Either Undefined ([(Expr, Expr)], [Base], Expr)
standIn forms e = do
  stands <- traverse (\(t, form) -> (t,) <$> times (formFactors form)) (zip symbols compounds)
  let replaceAll u = foldlM (\v (t, whole) -> replacePart whole t v) u stands
      inForm form = case (compound form >>= (`List.lookup` zip compounds symbols), form) of
        (Just t, [(_, q)]) -> Right (t, q)
        -- a base under a root stays as written, as it does in the expression
        (Nothing, [(b, q)]) -> (,q) <$> (if isSum b || not (isWhole q) then Right b else replaceAll b)
        -- a product, whose symbol stands for all of it; 1 for an empty one
        (t, _) -> Right (fromMaybe (Int_ 1) t, 1)
  (stands,,) <$> traverse inForm forms <*> replaceAll e
  where
    compounds = ordNub (mapMaybe compound forms)
    symbols = [Sym (symbol "Cassini`Private`" ("collected" <> show k)) | k <- [1 :: Int ..]]
    -- a sum stands without the form's exponent in it, a product whole
    compound = \case
      [(b, q)] | isSum b, isWhole q -> Just [(b, 1)]
      form@(_ : _ : _) -> Just form
      _ -> Nothing

-- | @replacePart whole t u@: @u@ with @t@ for each sum or product @whole@ in
-- it, inside a longer one too, but for those 'standIn' says are not found.
replacePart :: Expr -> Expr -> Expr -> Either Undefined Expr
replacePart whole t = go
  where
    combine = if isSum whole then plus else times
    go u = case u of
      _ | Just rest <- withoutOperands whole u -> combine (t : rest)
      Power _ (Num (NRat _)) -> Right u
      _ -> throughArithmetic go u

-- | A power to a symbolic exponent, as the power without the exponent's
-- rational factor, and that factor: @E^(2 x)@ is @(E^x, 2)@. A sum has no
-- multiples: @E^(2 (x + y))@ is itself.
symbolicMultiple :: Expr -> Maybe (Expr, Rational)
symbolicMultiple = \case
  Power _ (Num _) -> Nothing
  u@(Power _ (Times [Num _, Plus _])) -> Just (u, 1)
  Power b (Times (Num k : rest)) -> Just (Power b (mkTimes rest), toRational' k)
  u@(Power _ _) -> Just (u, 1)
  _ -> Nothing

-- | Whether a node is a rational multiple of a form's base that is a symbolic
-- power, or a power whose exponent is a sum with the base's in it.
isPowerOf :: Expr -> Expr -> Bool
isPowerOf b u = (fst <$> symbolicMultiple u) == Just b || isJust (splitExponent b u)

-- | Whether a form's base is nowhere in an expression, nor is a rational
-- multiple of it when it is a symbolic power.
freeOfBase :: Expr -> Expr -> Bool
freeOfBase u b
  | isNothing (symbolicMultiple b) = freeOf u b
  | otherwise = everyNode (not . isPowerOf b) u

-- | Whether a predicate holds of every node outside functions and symbolic
-- exponents. A power to one is as the second argument says, given the
-- exponent and whether the predicate holds throughout the power's base.
everyOutside :: (Expr -> Bool) -> (Expr -> Bool -> Bool) -> Expr -> Bool
everyOutside = everyOutsideBut (const False)

-- | 'everyOutside', not entering a node the first predicate holds of.
everyOutsideBut :: (Expr -> Bool) -> (Expr -> Bool) -> (Expr -> Bool -> Bool) -> Expr -> Bool
everyOutsideBut skipped p symbolic = go
  where
    go v =
      skipped v
        || p v && case v of
          Plus ts -> all go ts
          Times fs -> all go fs
          Power c (Num _) -> go c
          Power c q -> symbolic q (go c)
          _ -> True

-- | 'freeOfBase', but for what is in a function's arguments: @(1 + f[x])^2@
-- is a coefficient of @x@ as it is. A symbolic exponent is searched whole,
-- so @(1 + E^f[x])^2@ is not one, and a base that is a symbolic power is
-- looked for in functions too, both as in WL 15.0.1.
freeOutside :: Expr -> Expr -> Bool
freeOutside u b
  | isNothing (symbolicMultiple b) = everyOutside (/= b) (\q free -> free && freeOf q b) u
  | otherwise = freeOfBase u b

-- | Whether a factor of a product is free of a form's base: it has none
-- outside every function and symbolic exponent. So @(1 + E^x)^2 x@ has the
-- coefficient @(1 + E^x)^2@, though a sum with that term is expanded, as in
-- WL 15.0.1. An integer in a symbolic exponent is outside it:
-- @(1 + x^(1 + n))^2@ is not free of @x@, nor @(1 + x)^(1 + n)@. A factor to
-- a negative power whose base is not free is where WL's @Collect@ stops.
freeFactor :: Base -> Expr -> Bool
freeFactor = freeFactorBut (const False)

-- | 'freeFactor' for a factor of the product that is collected, where a root
-- of anything but the base hides it, as a function does: @(1 + Sqrt[1 + x])^2 x@
-- has the coefficient @(1 + Sqrt[1 + x])^2@ and @x/Sqrt[1 + x]@ has
-- @1/Sqrt[1 + x]@, though in a sum the one is expanded and the other stops
-- the collection, as in WL 15.0.1.
freeInProduct :: Base -> Expr -> Bool
freeInProduct form@(b, _) = freeFactorBut hidesBase form
  where
    hidesBase = \case
      Power c (Num (NRat _)) -> c /= b
      _ -> False

freeFactorBut :: (Expr -> Bool) -> Base -> Expr -> Bool
freeFactorBut skipped form@(b, _) =
  everyOutsideBut skipped (\v -> v /= sought form && not (isPowerOf b v)) (\q free -> free || isNothing (integerPart q))

-- | Whether a form is a root of a number, @Sqrt[2]@.
isNumberRoot :: Base -> Bool
isNumberRoot (b, k) = isConstant b && k /= 1

-- | What a form is looked for as: its base, but for a root of a number the
-- root, as the 2 of @2 a@ is no power of the form @Sqrt[2]@.
sought :: Base -> Expr
sought form@(b, k)
  | isNumberRoot form = Power b (mkRational k)
  | otherwise = b

isWhole :: Rational -> Bool
isWhole q = denominator q == 1

-- | A power whose exponent is a sum, as a form's base to a number and what
-- is left of the sum: for @x@, @x^(1 + n)@ is @x@ times @x^n@, and for @E^x@,
-- @E^(2 x + y)@ is @(E^x)^2@ times @E^y@, and so is a multiple of a sum:
-- @x^(2 (1 + n))@ is @x^2@ times @x^(2 n)@. A base whose own exponent is a sum
-- is found only whole: WL 15.0.1's @E^(2 x + 2 y)@ is a coefficient of
-- @E^(x + y)@. The number a plain base takes is an
-- integer: WL 15.0.1 keeps @x^(1/2 + n)@ whole.
splitExponent :: Expr -> Expr -> Maybe (Rational, Either Undefined Expr)
splitExponent b = \case
  Power c e | Just ts <- distributedTerms e -> case b of
    _ | b == c, Just (k, others) <- integerPart e -> Just (toRational k, rest c others)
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

-- | The expression's own powers of the forms' bases that WL keeps whole, each
-- with the symbol 'standForPowers' put for it; and its powers to a symbolic
-- exponent that are a form's base themselves, which have none, so as to be
-- found as that form: by @{x^n, x^(1 - n)}@, @x^(1 - n)@ is not @x@ over @x^n@.
data Own = Own
  { symbols :: [(Expr, Expr)],
    ownForms :: [Expr]
  }

-- | An expression with its own powers in their places again, to test it by.
revealed :: Own -> Expr -> Expr
revealed own u
  | null own.symbols = u
  | otherwise = fromRight u (putBack own.symbols u)

-- | A symbol for each power of a form's base in the expression, outside
-- functions and symbolic exponents, that WL does not take the form out of
-- though it does out of the same power where expanding makes it: one with a
-- fraction in an exponent that is a sum, or a multiple of a form's exponent
-- that is a sum. WL groups the factors before it multiplies them, so
-- @(1 + x^(1/2)) (a + x^n) + x@ has @x^(1/2)@ times @x^n@, though it keeps an
-- input's @x^(1/2 + n)@ whole; and @(y + E^(a + b))^2@ has the square of
-- @E^(a + b)@, though an input's @E^(2 a + 2 b)@ is a coefficient. With the
-- symbols, both can be in one expression, as in
-- @(Sqrt[x] + x^n)^2 + c x^(1/2 + n)@.
standForPowers :: [Base] -> Expr -> Either Undefined (Own, Expr)
standForPowers bases e = (Own {symbols = owns, ownForms = forms},) <$> if null owns then Right e else go e
  where
    (forms, others) = partition (`elem` map fst bases) (ordNub (powers e))
    owns = zip [Sym (symbol "Cassini`Private`" ("own" <> show k)) | k <- [1 :: Int ..]] others
    standing = HashMap.fromList [(u, t) | (t, u) <- owns]
    powers u
      | isOwn u = [u]
      | otherwise = case u of
          Plus ts -> concatMap powers ts
          Times fs -> concatMap powers fs
          Power c _ -> powers c
          _ -> []
    go u
      | Just t <- HashMap.lookup u standing = Right t
      | otherwise = case u of
          Power c q -> go c >>= \c' -> if c' == c then Right u else power c' q
          _ -> throughArithmetic go u
    isOwn u = any (`owned` u) bases || isJust (symbolicMultiple u) && u `elem` map fst bases
    -- by a root of a sum a fraction in a symbolic exponent is a root too
    owned (b, k) u
      | isSum b, not (isWhole k) = False
      | otherwise =
          isJust (sumMultiple b u) || case u of
            Power c q -> c == b && isJust (fractionPart q)
            _ -> False

-- | For a base that is a power to a sum, the number other than 1 that a
-- power's exponent is times that sum, distributed or not.
sumMultiple :: Expr -> Expr -> Maybe Rational
sumMultiple b u = case (b, u) of
  (Power c (Plus ss), Power c' q)
    | c == c',
      parts@((k, s) : _) <- map splitNumber ss,
      Just ts <- map splitNumber <$> distributedTerms q -> do
        r <- (/ k) . fst <$> find ((== s) . snd) ts
        guard (r /= 1 && length parts == length ts && all ((`elem` ts) . first (* r)) parts)
        Just r
  _ -> Nothing

-- | A collection's outcome: a base in a denominator stops it.
data Stop = Stopped | Met Undefined

met :: Either Undefined a -> Either Stop a
met = first Met

-- | 'collect' by forms that each come as written in the answer and as found
-- in the expression, where 'standIn' put symbols for sums and products, and
-- whether products of the expression's own powers of it split ('splitTerm').
collectBy :: Own -> (Expr -> Either Undefined Expr) -> [(Form, Base, Bool)] -> Expr -> Either Stop Expr
collectBy own h forms e = case forms of
  [] -> met (h e)
  (written, form, splits) : rest -> do
    groups <- grouped own splits form e
    -- a group whose terms cancel is no group, so h does not reach it; 0
    -- itself is one, as Collect[0, x, h] is h[0]
    ts <- forM (filter (\(_, c) -> c /= Int_ 0 || e == Int_ 0) groups) $ \(g, c) -> do
      c' <- collectBy own h rest c
      p <- met (formPower written g)
      met (times [p, c'])
    met (plus ts)

-- | The form to a power, as its bases' powers: @x^2@ to @3/2@ is @x^3@.
formPower :: Form -> Rational -> Either Undefined Expr
formPower form g
  | g == 0 = Right (Int_ 1)
  | otherwise = traverse (\(b, k) -> raised b (g * k)) form >>= times
  where
    raised b q = case b of
      Power c s | isJust (symbolicMultiple b), not (isWhole q) -> times [mkRational q, s] >>= power c
      _ -> power b (mkRational q)

-- | Terms' coefficients summed by their power of the form, in increasing
-- order.
sumGroups :: [(Rational, Expr)] -> Either Stop [(Rational, Expr)]
sumGroups parts = met (Map.toAscList <$> traverse plus (Map.fromListWith (<>) (map (second (: [])) parts)))

-- | Each group's coefficient times the factors that were set aside.
timesGroups :: [Expr] -> [(Rational, Expr)] -> Either Stop [(Rational, Expr)]
timesGroups fs = traverse (\(g, c) -> (g,) <$> met (times (fs <> [c])))

-- | The expression's terms grouped by their power of the form, in
-- increasing order, each with its coefficient.
grouped :: Own -> Bool -> Base -> Expr -> Either Stop [(Rational, Expr)]
grouped own splits form@(b, k) e
  | isSum b, not (isWhole k) = groupedByRoot (revealed own) b k e
  -- a power of the expression's own alone is a factor, free like any other
  | isJust (List.lookup e own.symbols), freeFactor form (revealed own e) = Right [(0, e)]
  | Times fs <- e,
    not (isNumberRoot form) = case partition (freeInProduct form . revealed own) fs of
      (_, []) -> Right [(0, e)]
      (frees, rest) -> met (times rest >>= expand) >>= split >>= timesGroups frees
  | otherwise = met (expand e) >>= split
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
      | u == b = Right u
      | otherwise = case partition isSettled (summands u) of
          ([], _) -> expandOpen u
          (settled, open) -> plus open >>= expandOpen >>= \r -> plus (r : settled)
    isSettled t = not (isNumberRoot form) && all (\f -> freeOutside (revealed own f) b || isBasePower f) (factors t)
    isBasePower = \case
      Power c (Num _) | c == b -> True
      f -> f == b
    expandOpen u = do
      r <- algebraicExpandIn atomic u
      let isKept = (`HashSet.member` keptSums (concatMap sumPowers (summands r)))
      settleRoots Split (not . isKept) (\v -> atomic v || isKept v) r >>= distributeNew u
    atomic u = u == b || freeOfBase (revealed own u) (sought form)
    split r = traverse (splitTerm own splits form) (if r == b then [r] else summands r) >>= sumGroups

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
--
-- The first argument puts the expression's own powers back in a part to test.
groupedByRoot :: (Expr -> Expr) -> Expr -> Rational -> Expr -> Either Stop [(Rational, Expr)]
groupedByRoot reveal b k e
  | free e = Right [(0, e)]
  | Times fs <- e = do
      let (frees, roots) = partition free fs
      met (times roots) >>= expandAndSplit >>= timesGroups frees
  | otherwise = expandAndSplit e
  where
    free = freeOfRoot . reveal
    freeOfRoot u = rootFree freeOfRoot u && not (any (any hasNumberIn . factors) (summands u))
    -- a number in a symbolic exponent of b's
    hasNumberIn = \case
      Power c q -> c == b && any (any isConstant) (distributedTerms q)
      _ -> False
    -- a power of b with a fraction in its exponent, and what is left of that
    rootOf = \case
      Power c (Num q) | c == b, isRoot q -> Just (toRational' q, [])
      Power c q | c == b -> fractionPart q
      _ -> Nothing
    -- a symbolic exponent hides a root in a denominator, as a function does
    exposes = not . rootFree (const True) . reveal
    rootFree inExponent = everyOutside (not . isRootOfB) (\q isFree -> isFree && inExponent q)
    isRootOfB = \case
      Power c (Num q) -> c == b && isRoot q
      _ -> False
    isRoot = not . isWhole . toRational'
    expandAndSplit u = do
      r <- met (algebraicExpandIn (const False) u)
      let powers = concatMap sumPowers (summands r)
          rootPowers = [numerator q | t <- summands r, Just (q, _) <- map rootOf (factors t)]
          keepsWhole = foldl' gcd (numerator k) rootPowers /= 1
          kept = (if keepsWhole then HashSet.insert else HashSet.delete) b (keptSums powers)
          isKept = (`HashSet.member` kept)
      r' <- met (settleRoots Split (not . isKept) isKept r >>= distributeNew u)
      traverse (splitRoot keepsWhole) (summands r') >>= sumGroups
    splitRoot keepsWhole t = do
      (g, n, rest) <- foldlM (step keepsWhole) (0, 0, []) (factors t)
      c <- met (times (reverse rest))
      (g / k,) <$> met (if n > 0 then expandPower b n >>= expandProduct c else pure c)
    -- the power of the form, the whole power of b to expand, and the rest
    step keepsWhole (g, up, rest) f = case f of
      _ | Just (q, others) <- rootOf f -> do
        let n = if keepsWhole then 0 else floor q
        c' <- met (plus (Int_ (min 0 n) : others) >>= power b)
        Right (g + q - toRational n, up + max 0 n, c' : rest)
      Power c (Num q)
        | c == b, keepsWhole -> Right (g + toRational' q, up, rest)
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

-- | A term's power of the form and its coefficient.
--
-- The expression's own powers of the form's base are multiplied together
-- apart from the rest. By WL 15.0.1's rule, read off its answers on
-- 2026-12-25, the product gives up the whole part of its exponent only where
-- the numerators of all the expression's own fractions have no common
-- factor: @(1 + x^(1/2 + n))^3@ has @x@ times @x^(1/2 + 3 n)@, and
-- @c x^(3/2 + m) + d x^(1/2 + n)@ has @x@ times @c x^(1/2 + m)@, but
-- @(1 + x^(3/2 + n))^2@ has only coefficients.
splitTerm :: Own -> Bool -> Base -> Expr -> Either Stop (Rational, Expr)
splitTerm own splits form@(b, k) t = do
  let (mine, others) = partition isOwn (factors t)
  (q, rest) <- foldlM step (0, []) others
  (q', rest') <- if null mine then Right (0, []) else met (times (map (revealed own) mine)) >>= foldlM ownStep (0, []) . factors
  let merged = q' == 0 && isMerged mine
  mine' <- if merged then traverse (met . standing) rest' else Right (if q' == 0 then mine else reverse rest')
  if q + q' == 0 && not (merged && q == 0) then Right (0, t) else ((q + q') / k,) <$> met (times (reverse rest <> mine'))
  where
    -- a power that multiplying the expression's own makes has its exponent
    -- distributed, and is the expression's own where that has it too, so that
    -- the two cancel
    isMerged = \case
      [] -> False
      [Power c _] -> isJust (List.lookup c own.symbols)
      [_] -> False
      _ -> True
    standing f = do
      f' <- distribute f
      same <- filterM (fmap (== f') . distribute . snd) own.symbols
      pure (maybe f' fst (listToMaybe same))
    distribute = distributeNew (Int_ 0)
    isOwn = \case
      Power c _ -> isJust (List.lookup c own.symbols)
      f -> isJust (List.lookup f own.symbols)
    ownStep (q, rest) f = case exponentOfBase f of
      Just (n, others)
        | splits ->
            let whole = toRational (floor n :: Integer)
             in (\r -> (q + whole, r : rest)) <$> met (plus (mkRational (n - whole) : others) >>= power b)
        | otherwise -> Right (q, f : rest)
      _ | isJust (sumMultiple b f) -> Right (q, f : rest)
      _ -> step (q, rest) f
    -- the number in a power of the base's exponent, and the exponent's rest
    exponentOfBase = \case
      Power c s | c == b -> case s of
        Num n -> Just (toRational' n, [])
        _ -> case partition isConstant <$> distributedTerms s of
          Just (Num n : _, others) -> Just (toRational' n, others)
          _ -> Nothing
      f | f == b, not (isNumberRoot form) -> Just (1, [])
      _ -> Nothing
    step (q, rest) f = case f of
      _ | f == b, not (isNumberRoot form) -> Right (q + 1, rest)
      -- another form's, found when its turn comes
      _ | f `elem` own.ownForms -> Right (q, f : rest)
      -- a root of a symbolic power is not that power's multiple: Sqrt[E^x]
      Power c (Num n) | c == b, isNothing (symbolicMultiple b) -> Right (q + toRational' n, rest)
      _ | Just (c, n) <- symbolicMultiple f, c == b -> Right (q + n, rest)
      -- a fraction or a multiple here is one that expanding made, unless it is
      -- another form
      Power c s | c == b, Just (n, others) <- fractionPart s -> (\r -> (q + n, r : rest)) <$> met (plus others >>= power b)
      _ | Just n <- sumMultiple b f -> Right (q + n, rest)
      _ | Just (n, others) <- splitExponent b f -> (\r -> (q + n, r : rest)) <$> met others
      Power c (Num n) | n < NInt 0, exposes c -> Left Stopped
      Power c s | Just (n, _) <- integerPart s, n < 0, exposes c -> Left Stopped
      _ -> Right (q, f : rest)
    exposes = not . freeFactor form . revealed own
