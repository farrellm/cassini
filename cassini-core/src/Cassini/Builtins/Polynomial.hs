{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Polynomial builtins (DESIGN.md §2.2, §6.5): @Expand@, which is Cohen's
-- @Algebraic_expand@ over the evaluator's normal form (§4.12), with
-- @ExpandAll@ and @Collect@ over the same procedure, and from
-- milestone 2a @PolynomialGCD@, @Cancel@, @Together@, @Resultant@,
-- @Discriminant@, @Coefficient@, @Exponent@ and @Variables@, over
-- "Cassini.Poly.*" through "Cassini.Poly.Convert". The factoring builtins
-- are "Cassini.Builtins.Factor"'s.
--
-- The algorithms are the polynomial modules', which cite their sources;
-- what is here is WL's surface: which variables an input is read in, and the
-- result forms, each checked against WL 15.0.1 on 2026-11-29.
--
-- * An input is read in all its generalized variables, in
--   'Cassini.Core.Order.compareCanonical' order (§5.1), so
--   @PolynomialGCD[Sin[x]^2 - 1, Sin[x] + 1]@ is @1 + Sin[x]@.
-- * Coefficients are over ℤ in the result: a polynomial result is its
--   rational content times a primitive integer polynomial whose leading
--   coefficient, in lexicographic order over the variables in canonical
--   order, is positive. @PolynomialGCD@ expands that product, as WL does
--   (@2 + 2 x@); @Cancel@ and @Together@, and "Cassini.Builtins.Factor"'s
--   @FactorSquareFree@, keep the content as a factor (@(3 (1 + x))/2@).
-- * @Cancel@ and @Together@ keep the factors they did not touch: only a
--   factor that took part in a cancellation, or a sum whose content is not
--   ±1, is rewritten, so @Cancel[1/((x - 1) (x + 1))]@ is unchanged and
--   @Cancel[(2 - 2 x)/(1 + x)]@ is @-2 (-1 + x)/(1 + x)@.
-- * @Together@ puts a sum over the least common multiple of its terms'
--   denominators, written over a coprime basis of their factors, as WL does:
--   @Together[a/(x^2 - 1) + b/(x - 1)]@ has the denominator
--   @(-1 + x) (1 + x)@ without factoring anything.
module Cassini.Builtins.Polynomial (definitions) where

import Cassini.Algebra.Class (divideExactly)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition, args, define, down, infinity, message, sym)
import Cassini.Builtins.Held (overFirst, overList, procedure, procedureWith)
import Cassini.Builtins.Polynomial.RationalTerm (Factor (..), Outcome, P, Rat (..), Refusal (..), answer, cancel, combinable, contentPowerBits, coprimeBasis, express, factorsOf, gcdQ, integerParts, isDenominator, isOptions, isRule, isSum, lrgexp, numericQuantity, orNot, polyFactor, polyFactors, qBits, readCancelled, readTerm, untouched, writeRat)
import Cassini.Core.Expr (Expr, apply, mkApp, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Str, pattern Sym, pattern Times)
import Cassini.Core.Symbol (sList, sPlus, sTimes, systemSymbol)
import Cassini.Eval.Kernel (Kernel)
import Cassini.Number (toRational')
import Cassini.Pattern (isPatternFree, viewPattern)
import Cassini.Pattern.Match (match, observeFirst)
import Cassini.Poly.Convert (fromPolynomial, rationalVariables, symbolicPower, toPolynomial, variables)
import Cassini.Poly.GCD (denseDegreeLimit, rationalContent, rationalGcd, withinDenseLimit)
import Cassini.Poly.Multi (Vars, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (discriminantIn, resultantIn, resultantLarge)
import Cassini.Simplify.Automatic (Undefined)
import Cassini.Simplify.Rational (Form, algebraicExpand, collect, expandAll, expandMerged, expandRootsIn)
import Cassini.Structure (freeOf)
import Data.Foldable (foldrM)
import Data.List (dropWhileEnd)
import Data.Map.Strict qualified as Map
import Data.Semigroup (Max (..))
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Data.Vector qualified as V
import Effectful (Eff, (:>))

-- | The polynomial builtins, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "Expand" [Protected] [down (threadedFor 1 2 expandRule)],
    define "ExpandAll" [Protected] [down (threadedFor 1 2 expandAllRule)],
    define "Collect" [Protected] [down (threadedFor 2 3 collectRule)],
    define "PolynomialGCD" listable [down (answer . polynomialGCD . args)],
    define "Cancel" listable [down (overList (flagged . single cancel))],
    define "Together" listable [down (overList (flagged . single together))],
    define "Resultant" listable [down (pure . resultantRule . args)],
    define "Discriminant" listable [down (pure . discriminantRule . args)],
    define "Coefficient" listable [down coefficientRule],
    define "Exponent" listable [down (pure . exponentRule . args)],
    define "Variables" [Protected] [down variablesRule]
  ]
  where
    listable = [Listable, Protected]
    single f e = case args e of
      [x] -> Just (f x)
      _ -> Nothing

-- | A result, with a @PolynomialGCD::lrgexp@ for each GCD past the dense
-- limit refused on the way to it: WL 15.0.1 issues one for each term of a
-- sum that @Cancel@ leaves.
flagged :: (Kernel :> es) => Maybe (Sum Int, Expr) -> Eff es (Maybe Expr)
flagged = \case
  Nothing -> pure Nothing
  Just (Sum refused, r) -> Just r <$ replicateM_ refused lrgexp

-- | Each expression as a polynomial in the generalized variables of all of
-- them; 'Nothing' if one is not a polynomial in them.
polynomials :: [Expr] -> Maybe (Vars Expr, [P])
polynomials es = do
  let vs = variablesOfAll variables es
  ps <- traverse (toPolynomial vs) es
  Just (vs, ps)

-- | The variables of all the expressions, by one of "Cassini.Poly.Convert"'s
-- readings, in canonical order.
variablesOfAll :: (Expr -> Vars Expr) -> [Expr] -> Vars Expr
variablesOfAll f es = Multi.vars (Set.toAscList (Set.fromList (concatMap (varList . f) es)))

-- | @c p@ as an expression, @p@ expanded.
scaled :: Q -> P -> Expr
scaled c p = fromPolynomial (Multi.scale c p)

-- * Expand, ExpandAll and Collect

-- | 'overFirst' for a call with between @lo@ and @hi@ arguments before its
-- options. Any other call goes to the rule unthreaded, so that its message
-- is issued once, for the call: WL 15.0.1's @Collect[{a, b}]@ is one
-- @Collect::argbu@ and stays as it is.
threadedFor :: Int -> Int -> (Expr -> Eff es (Maybe Expr)) -> Expr -> Eff es (Maybe Expr)
threadedFor lo hi f e
  | n >= lo && n <= hi = overFirst f e
  | otherwise = f e
  where
    n = positional (args e)

-- | How many arguments come before the trailing options. The first is the
-- expression, never an option, so @Expand[a -> b]@ has one.
positional :: [Expr] -> Int
positional = \case
  [] -> 0
  _ : rest -> 1 + length (dropWhileEnd isRule rest)

-- | @Expand[expr]@, and @Expand[expr, patt]@, which leaves alone every part
-- free of what the pattern matches (WL 15.0.1's
-- @wolfram/Expand/Scope/AdvancedUses/5@ to @7@). An option, WL's
-- @Modulus@ or @Trig@, leaves it unevaluated; an empty list of options is
-- none, though it is an argument too many to @ExpandAll@, as in WL.
expandRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
expandRule = expanding expandRootsIn $ \case
  [x, p, Call l []] | l == sList, not (isOptions p) -> pure (Just (apply (systemSymbol "Expand") [x, p]))
  _ -> pure Nothing

-- | @ExpandAll[expr]@ and @ExpandAll[expr, patt]@: every subexpression
-- expanded, as 'expandAll' describes. Not @Listable@, as in WL, but
-- threaded over lists, equations and logic heads (D50). An option leaves
-- it unevaluated; no argument, or more than two before the options, is
-- @ExpandAll::argt@, as in WL 15.0.1.
expandAllRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
expandAllRule = expanding expandAll $ \as -> case positional as of
  n | n `notElem` [1, 2] -> Nothing <$ message "ExpandAll" "argt" [sym "ExpandAll", Int_ (toInteger n), Int_ 1, Int_ 2]
  _ -> pure Nothing

-- | An expansion of @f[expr]@ or @f[expr, patt]@, given what it leaves
-- alone; any other arguments go to the last argument.
expanding ::
  (Kernel :> es) =>
  ((Expr -> Bool) -> Expr -> Either Undefined Expr) ->
  ([Expr] -> Eff es (Maybe Expr)) ->
  Expr ->
  Eff es (Maybe Expr)
expanding f other e = case args e of
  [x] -> procedure (f (const False)) e x
  -- an empty list, nested or not, leaves nothing alone: WL 15.0.1's
  -- Expand[(a + b) (c + x), {}] is fully expanded
  [x, p] | emptyList p -> procedure (f (const False)) e x
  [x, p] | not (isOptions p) -> by p x
  as -> other as
  where
    -- a pattern with blanks is matched again in what it gave, until that is
    -- settled: _Plus matches the 1 + 2 x + x^2 that (1 + x)^2 became
    by p x = do
      opaque <- opaqueTo x p
      r <- procedureWith (\reveal -> f (opaque . reveal)) e x
      case r of
        Just y | y /= x, not (isPatternFree p) -> by p y
        _ -> pure r
    emptyList = \case
      Call l es | l == sList -> all emptyList es
      _ -> False

-- | Whether a part of the expression is free of every part the pattern
-- matches; a pattern with no blank matches itself only. A sum or product is
-- found in a longer one, as WL's @FreeQ@ finds it: @Expand[e, x y]@
-- distributes over @c + x y z@.
opaqueTo :: (Kernel :> es) => Expr -> Expr -> Eff es (Expr -> Bool)
opaqueTo x p = do
  objects <- matchedIn x p
  pure (\u -> all (freeOfPart u) objects)

-- | 'freeOf', for a sum or product also of a longer one with all its
-- operands.
freeOfPart :: Expr -> Expr -> Bool
freeOfPart u t = case t of
  Call h ts | h == sPlus || h == sTimes -> go u
    where
      go = \case
        Call g us | g == h -> not (all (`elem` us) ts) && all go us
        App f as -> go f && all go as
        _ -> True
  _ -> freeOf u t

-- | The distinct subexpressions, heads included, that the pattern matches,
-- in canonical order; the pattern itself when it has no blank.
matchedIn :: (Kernel :> es) => Expr -> Expr -> Eff es [Expr]
matchedIn x p
  | isPatternFree p = pure [p]
  | otherwise = Set.toAscList <$> go Set.empty x
  where
    view = viewPattern p
    go acc u = do
      -- a part found already had its own parts searched
      if Set.member u acc
        then pure acc
        else do
          hit <- isJust <$> observeFirst (match view u mempty)
          let acc' = if hit then Set.insert u acc else acc
          case u of
            App h as -> foldlM go acc' (h : V.toList as)
            _ -> pure acc'

-- | @Collect[expr, x]@, @Collect[expr, {x₁, x₂, …}]@ and
-- @Collect[expr, x, h]@, by 'collect'. A pattern collects by the parts it
-- matches, in canonical order, as WL 15.0.1's @Collect[e, f[_]]@ and
-- @Collect[e, x | y]@ do. A number is no form: @Collect[a x + b x, 2]@ is
-- the input, as in WL, and @Collect[a x + b x, 2, h]@ is @h[a x + b x]@,
-- where an empty list of forms leaves @h@ out. An option, WL's @Modulus@, leaves it unevaluated, in
-- the form's place too (@Collect[e, Modulus -> 2]@); one argument, or none, is
-- @Collect::argbu@ or @Collect::argb@.
collectRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
collectRule e = case args e of
  [x, v] | not (isOptions v) -> collectIn x v id
  -- an empty list of options is none, as in WL
  [x, v, Call l []] | l == sList, not (isOptions v) -> collectIn x v id
  [x, v, h, Call l []] | l == sList, not (isOptions v || isOptions h) -> pure (Just (apply (systemSymbol "Collect") [x, v, h]))
  [x, v, h] | not (isOptions v || isOptions h) -> collectIn x v (mkApp h . V.singleton)
  [] -> Nothing <$ message "Collect" "argb" [sym "Collect", Int_ 0, Int_ 2, Int_ 4]
  [_] -> Nothing <$ message "Collect" "argbu" [sym "Collect", Int_ 2, Int_ 4]
  _ -> pure Nothing
  where
    -- an Undefined answer is WL's, with its message, as for Expand
    collectIn x v h
      | numbersOnly v, x /= Int_ 0 = pure (Just (h x))
      | otherwise = formsOf x v >>= \groups -> let fs = reachable groups in procedure (collectShielded h fs) e (apply sList (x : map (apply sList . map fst) fs))
    numbersOnly = \case
      Num _ -> True
      Call l vs@(_ : _) | l == sList -> all numbersOnly vs
      _ -> False
    -- the forms' bases go through 'outsideHeld' with the expression, so that
    -- a form with a held argument, as Hold[x] has, is still found in it
    collectShielded h fs = \case
      Call _ (x : bs) -> collect h (zipWith (\form b -> zip (args b) (map snd form)) fs bs) x
      u -> Right u

-- | The forms left once those no term can have are dropped. A product or sum
-- form is taken out of functions' arguments too, so a form with one there is
-- no longer found: @Collect[a f[x y] + b f[x y], _Times, h]@ has the form
-- @x y@, and is @h[a f[x y] + b f[x y]]@. A lone base is dropped for any such
-- form, and a product or sum for one that comes before it or that the same
-- pattern matches: by @{a f[x y], x y}@ the first form is kept. All as in WL
-- 15.0.1, which keeps a form with @x y@ in an exponent or a head.
reachable :: [[Form]] -> [Form]
reachable groups = concat (zipWith keep (drop 1 (inits groups)) groups)
  where
    keep upTo = filter (\form -> not (any (`shields` form) (if isCompound form then concat upTo else concat groups)))
    shields p form = isCompound p && not (all (all (`freeOfPart` whole p) . arguments . fst) form)
    isCompound = \case
      [(b, _)] -> isSum b
      _ -> True
    whole form = case [if k == 1 then b else Power b (mkRational k) | (b, k) <- form] of
      [b] -> b
      bs -> Call sTimes bs
    -- the arguments of the functions in a base, but for those in an exponent
    arguments = \case
      Plus ts -> concatMap arguments ts
      Times ts -> concatMap arguments ts
      Power b _ -> arguments b
      App _ as -> V.toList as
      _ -> []

-- | The forms a @Collect@ variable stands for, those of each element of a
-- list apart.
formsOf :: (Kernel :> es) => Expr -> Expr -> Eff es [[Form]]
formsOf x v = case v of
  Call l vs | l == sList -> concat <$> traverse (formsOf x) vs
  -- a pattern that matches nothing is a form that is absent:
  -- Collect[(1 + x)^2, f[_], h] is h[(1 + x)^2]; a number it matches is
  -- no form, so Collect[2 a + 2 b, _Integer] is the input, as in WL
  _ | not (isPatternFree v) -> one . (\os -> if null os then [[(v, 1)]] else os) . ordNub . map matchedForm . filter (not . numeric) <$> matchedIn x v
  Num _ -> pure []
  _ -> pure (one [map base (factorsOf v)])
  where
    one = (: [])
    numeric = \case
      Num _ -> True
      _ -> False
    -- a power a pattern matches stands for its base: Collect[e, _^2]
    -- collects x^4 and x where x^2 is in e, as WL's does; a product is the
    -- product form
    matchedForm = \case
      -- a root of a sum is a form of its own, as the sum is not found under it
      Power b@(Plus _) (Num k) | denominator (toRational' k) /= 1 -> [(b, toRational' k)]
      Power b (Num _) | not (numeric b) -> [(b, 1)]
      o -> map base (factorsOf o)
    base = \case
      Power b (Num k) | toRational' k /= 0 -> (b, toRational' k)
      f -> (f, 1)

-- * PolynomialGCD

-- | The GCD of the inputs, with the GCD of their rational contents. Of
-- expanded polynomials it is expanded: @PolynomialGCD[2 x^2 - 2, 4 x + 4]@
-- is @2 + 2 x@ and @PolynomialGCD[x/2, x/3]@ is @x/6@. Of factored ones, or
-- of rational functions, it is taken factor by factor over a coprime basis
-- of their factors and keeps that form: @PolynomialGCD[2 (1 + x) (2 + x),
-- 4 (1 + x)]@ is @2 (1 + x)@, and the GCD of two quotients is the GCD of
-- the numerators over the LCM of the denominators. Of a factored input and
-- an expanded one it is written over the factored one's bases as written,
-- by 'mixedGCD'; of more than two of both kinds it is taken pair by pair
-- from the left, so the order matters: @PolynomialGCD[(2 + 2 x)^3, 4 + 4 x,
-- 6 + 6 x]@ is @2 (1 + x)@ and @PolynomialGCD[(2 + 2 x)^3, 6 + 6 x, 4 + 4 x]@
-- is @2 + 2 x@. All as in WL.
--
-- Each input is read once, shallowly, which decides whether it is
-- expanded; an expanded one is then its polynomial already, and a factored
-- one is read again, deeply, only where it has a sum with a denominator
-- inside.
--
-- An option, WL's @Modulus@, leaves it unevaluated: the GCD modulo a prime
-- is not built (§6.5), and read as an operand the rule made the answer 1.
polynomialGCD :: [Expr] -> Outcome Expr
polynomialGCD es = do
  when (null es || any isRule es) (Left NotApplicable)
  let vs = variablesOfAll rationalVariables es
      -- a shallow read combines no sum, so refuses no GCD
      shallow = map (\e -> (e, snd (readTerm False vs e))) es
      isExpanded (e, r) = expanded e r
      -- 0 is expanded: PolynomialGCD[0, (2 + 2 x)^3] is (2 + 2 x)^3
      kinds = [(e, isExpanded s) | s@(e, _) <- shallow]
      factored = do
        let (Any refused, rats) = traverse (\(e, r) -> if any (combinable . (.fExpr) . fst) (r.rNum <> r.rDen) then readTerm True vs e else pure r) [(e, r) | (e, r) <- shallow, e /= Int_ 0]
        -- a sum whose GCD was refused is read opaque, so is no polynomial
        first (\why -> if refused then LargeExponent else why) (factoredGCD rats)
  if
    | all isExpanded shallow ->
        -- x + 1/x is expanded but no polynomial in x: read in variables instead
        maybe (expandedGCD es) polynomialsGCD (traverse (asPolynomial . snd) shallow)
    | any snd kinds -> case kinds of
        [(a, False), (b, True)] -> mixedGCD vs a b `orElse` factored
        [(a, True), (b, False)] -> mixedGCD vs b a `orElse` factored
        -- WL takes more than two pair by pair, from the left
        (a, _) : rest -> foldlM (\acc (e, _) -> polynomialGCD [acc, e]) a rest
        [] -> factored
    | otherwise -> factored
  where
    orElse x y = case x of
      Left NotApplicable -> y
      _ -> x
    -- a number times a factor as written, 2 (1 + x) or 2 (2 + 2 x), is
    -- factored: WL keeps its form, PolynomialGCD[2 (1 + x), 4 (1 + x)] being
    -- 2 (1 + x); a sum whose content was taken out, 2 + 2 x, is expanded; a
    -- power kept as written past 'contentPowerBits' is not, and is no
    -- polynomial
    expanded e = \case
      Rat c [(f, 1)] [] -> not (isIntegerPower f.fExpr) && (c == 1 || (f.fTouched && isSum e) || isNothing f.fPoly)
      Rat _ [] [] -> True
      _ -> False
    asPolynomial = \case
      Rat c [(f, 1)] [] -> Multi.scale c <$> f.fPoly
      Rat c _ _ -> Just (Multi.constant c)

-- | Whether an expression is a power with an integer exponent, which a read
-- keeps as one factor only past 'contentPowerBits'.
isIntegerPower :: Expr -> Bool
isIntegerPower = \case
  Power _ (Int_ _) -> True
  _ -> False

-- | The GCD of rational functions, read deeply, factor by factor: on each
-- element of a coprime basis of all their factors, the least net exponent.
factoredGCD :: [Rat] -> Outcome Expr
factoredGCD rats = do
  sides <- orNot (traverse (\r -> (r.rCoeff,,) <$> polyFactors r.rNum <*> polyFactors r.rDen) rats)
  case sides of
    [] -> Right (Int_ 0)
    _ -> do
      basis <- map (snd . integerParts) <$> coprimeBasis (concat [map fst n <> map fst d | (_, n, d) <- sides])
      let exponents =
            [ (k0 * un / ud, zipWith (-) en ed)
            | (k0, n, d) <- sides,
              let (en, un) = express basis n
                  (ed, ud) = express basis d
            ]
      let -- each basis element's least exponent over the inputs
          net = case map snd exponents of
            [] -> 0 <$ basis
            r : rs -> foldl' (zipWith min) r rs
          c = rationalGcd (map fst exponents)
      Right (writeRat (Rat c [(polyFactor b, k) | (b, k) <- zip basis net, k > 0] [(polyFactor b, negate k) | (b, k) <- zip basis net, k < 0]))

-- | The GCD of a factored input and an expanded polynomial, written as WL
-- 15.0.1 writes it: over the factored input's bases as written, not their
-- primitive parts. A number @c ≠ 1@ written in the factored input first
-- takes @g₀ = gcd(c, content p)@ out of both. Each base @b@ to the power
-- @k@ then gives, up to @k@ times, while it is not constant, @g = gcd(b, q)@
-- with content @gcd(content b, content q)@, @q@ being what is left of the
-- expanded input, which @g@ then divides. The GCD of the two leftovers'
-- contents completes it, over the factored input's denominators as
-- written.
--
-- So @PolynomialGCD[(2 + 2 x)^3, 4 + 4 x]@ is @2 (2 + 2 x)@,
-- @PolynomialGCD[(6 + 6 x)^2, 4 + 4 x]@ is @2 (2 + 2 x)@,
-- @PolynomialGCD[(2 + 2 x)^3, 6 + 6 x]@ is @2 + 2 x@ but
-- @PolynomialGCD[2 (2 + 2 x), 6 + 6 x]@ is @2 (1 + x)@, as in WL.
--
-- 'NotApplicable', which the factor-by-factor GCD then takes, where a base
-- is no polynomial, where a base's content to its power is past
-- 'contentPowerBits', and where a denominator's content is not ±1. There
-- WL takes contents out as that GCD does:
-- @PolynomialGCD[(2 + 2 x)^2/(3 + 3 y), 4 + 4 x]@ is
-- @(4 (1 + x))/(3 (1 + y))@, but @PolynomialGCD[(2 + 2 x)^3/x, 4 + 4 x]@ is
-- @(2 (2 + 2 x))/x@.
mixedGCD :: Vars Expr -> Expr -> Expr -> Outcome Expr
mixedGCD vs f e = do
  p <- orNot (toPolynomial vs e)
  let c = product [Q (toRational' n) | Num n <- factorsOf f]
      written = [(b, k) | x <- factorsOf f, Just (b, k) <- [asPower x]]
  nums <- orNot (traverse (\(b, k) -> (,k) <$> toPolynomial vs b) [w | w@(_, k) <- written, k > 0])
  dens :: [P] <- orNot (traverse (toPolynomial vs . fst) [w | w@(_, k) <- written, k < 0])
  when (any (\d -> abs (rationalContent d) /= 1) dens) (Left NotApplicable)
  when (any (\(b, k) -> qBits (rationalContent b) * k > contentPowerBits) nums) (Left NotApplicable)
  let g0 = if c == 1 then 1 else rationalGcd [c, rationalContent p]
      -- the factored input's content, before the bases' GCDs take theirs
      fContent = abs (c / g0) * product [abs (rationalContent b) ^ k | (b, k) <- nums]
  (gs, q) <- foldlM (\(gs, q) (b, k) -> first (gs <>) <$> fromBase b k q) ([], Multi.scale (recip g0) p) nums
  let m = rationalGcd [fContent / product [rationalContent g ^ k | (g, k) <- gs], rationalContent q]
      factors = [if k == 1 then fromPolynomial g else Power (fromPolynomial g) (Int_ k) | (g, k) <- runs gs]
  Right (mkTimes ([mkRational (g0 * m).unQ | g0 * m /= 1] <> factors <> [Power b (Int_ k) | (b, k) <- written, k < 0]))
  where
    asPower = \case
      Num _ -> Nothing
      Power b (Int_ k) -> Just (b, k)
      x | Just (v, k) <- symbolicPower x, k < 0 -> Just (v, k)
      x -> Just (x, 1)
    -- a base's GCDs with what is left of q, up to k of them; all k at once
    -- when q is 0, which each would leave 0
    fromBase b k q
      | k == 0 = Right ([], q)
      | Multi.isZero q = Right ([(Multi.scale (abs (rationalContent b)) (snd (integerParts b)), k)], q)
      | otherwise = do
          g <- gcdQ b q
          if isJust (Multi.constantValue g)
            then Right ([], q)
            else do
              let g' = Multi.scale (rationalGcd [rationalContent b, rationalContent q]) (snd (integerParts g))
              first ((g', 1) :) <$> fromBase b (k - 1) (divideExactly q g')
    -- equal neighbours as one power
    runs = \case
      (g, a) : (h, b) : rest | g == h -> runs ((g, a + b) : rest)
      g : rest -> g : runs rest
      [] -> []

-- | The GCD of expanded polynomials, expanded.
expandedGCD :: [Expr] -> Outcome Expr
expandedGCD es = polynomialsGCD . snd =<< orNot (polynomials es)

-- | The GCD of polynomials in one layout, with the GCD of their rational
-- contents, expanded.
polynomialsGCD :: [P] -> Outcome Expr
polynomialsGCD ps = do
  g <- foldlM gcdQ S.zero ps
  let c = rationalGcd [rationalContent p | p <- ps, not (Multi.isZero p)]
  Right (scaled c (snd (integerParts g)))

-- * Resultant and Discriminant

-- | @Resultant[p, q, x]@, expanded; unevaluated when @x@ is not a
-- generalized variable, as @Resultant[p, q, x^2]@ or @Resultant[p, q, 3]@ is,
-- which would otherwise read @p@ and @q@ as constants. Sparse, or past the dense limit
-- (DESIGN.md §5.4), one operand is reduced modulo the other by
-- 'resultantLarge', within 'reducible'.
resultantRule :: [Expr] -> Maybe Expr
resultantRule = \case
  [p, q, x] -> do
    (vs, ps) <- polynomials [p, q, x]
    -- the eliminated variable must be one, not an expression of them
    guard (x `elem` varList vs)
    case ps of
      [pp, qq, _]
        -- within the dense limit the subresultant algorithm answers
        -- however long it takes, so the sparse reduction may only be faster
        | withinDenseLimit pp && withinDenseLimit qq -> Just (fromPolynomial (fromMaybe (resultantIn x pp qq) (large pp qq)))
        | otherwise -> fromPolynomial <$> large pp qq
        where
          large = resultantLarge (reducible x) (denseEnough x) withinDenseLimit x
      _ -> Nothing
  _ -> Nothing

-- | Whether 'resultantLarge' should hand an operand to the dense
-- reduction: within the dense limit, and either of degree in @x@ below 2^10
-- or with a term for every 16 degrees. The dense view of a sparse
-- polynomial costs its degree squared a product, so
-- @Resultant[1 + x^(2^40), 1 + x^(2^20 - 1), x]@ ran for minutes there and
-- takes milliseconds by the sparse reduction.
denseEnough :: Expr -> P -> Bool
denseEnough x p =
  withinDenseLimit p
    && let d = fromMaybe 0 (Multi.degreeIn x p) in d < 2 ^ (10 :: Int) || 16 * fromIntegral (Multi.termCount p) >= d

-- | What 'resultantLarge' may build: within the dense limit in every variable
-- but the eliminated one, @x@, whose degree the reduction keeps below the
-- smaller operand's; within 'reductionTerms'; and
-- within a bit budget that depends on whether every coefficient is an
-- integer. The check is on each power as it is made, so it must bound the
-- next product's cost, not only its own size: two powers of @n@ terms
-- multiply in about @n²@ coefficient products. The budgets are measured, not
-- derived: at them, every input tried answers or stays unevaluated within
-- 0.2 s.
reducible :: Expr -> P -> Bool
reducible x p =
  all (\w -> w == x || fromMaybe 0 (Multi.degreeIn w p) < denseDegreeLimit) (varList (Multi.multiVars p))
    && n <= reductionTerms
    && if all (\(Q c) -> denominator c == 1) cs
      then size <= reductionBits && toInteger n * size <= reductionCost
      else size <= reductionFractionBits
  where
    cs = Multi.coefficients p
    n = Multi.termCount p
    size = sum (map qBits cs)

-- | The terms a reduced power may have, 2^10: @x^(2^40)@ modulo
-- @x^2 + y + 1@ is @(-1 - y)^(2^39)@, with @2^39 + 1@.
reductionTerms :: Int
reductionTerms = 2 ^ (10 :: Int)

-- | The bits a reduced power's integer coefficients may take, 2^22 (512 KiB):
-- @x^(2^40)@ modulo @x - 2@ is @2^(2^40)@, and @Resultant[x^(2^20) + 1, x - 2, x]@
-- is @2^(2^20) + 1@, which this admits, as WL 15.0.1 computes it. One large
-- integer multiplies in GMP's subquadratic time: @2^(2^22) + 1@ takes 0.2 s.
reductionBits :: Integer
reductionBits = 2 ^ (22 :: Int)

-- | The bound on terms times bits for integer coefficients, 2^25. Many
-- mid-sized coefficients multiply pairwise in schoolbook time, so a power of
-- 31 terms within 'reductionBits' took 0.45 s to refuse at 2^27; at 2^25 it
-- takes 0.1 s, and a single coefficient still gets all of 'reductionBits'.
reductionCost :: Integer
reductionCost = 2 ^ (25 :: Int)

-- | The bits a reduced power may take when a coefficient is a fraction, 2^17
-- (16 KiB). Every product reduces its fractions by a GCD, which GMP computes
-- far more slowly than a product: at 2^19, @x^(2^40)@ modulo
-- @x^2 + 3/7 x y + 5/11 y + 1/3@ took 2.3 s to refuse; at 2^17 it takes 0.1 s.
reductionFractionBits :: Integer
reductionFractionBits = 2 ^ (17 :: Int)

-- | @Discriminant[p, x]@, expanded. Of a constant @c ≠ 0@ it is @1/c^2@, as
-- in WL, which is outside the polynomial ring; of 0 it is 0. Unevaluated
-- when @x@ is not a generalized variable, as for @Resultant@.
discriminantRule :: [Expr] -> Maybe Expr
discriminantRule = \case
  [p, x] -> do
    (vs, ps) <- polynomials [p, x]
    guard (x `elem` varList vs && all withinDenseLimit ps)
    pp <- viaNonEmpty head ps
    Just $ case discriminantIn x pp of
      Just d -> fromPolynomial d
      Nothing
        | Multi.isZero pp -> Int_ 0
        | otherwise -> Power (fromPolynomial pp) (Int_ (-2))
  _ -> Nothing

-- * Coefficient and Exponent

-- | The terms of the expansion; 'Nothing' if expanding is undefined.
expandedTerms :: Expr -> Maybe [Expr]
expandedTerms = termsBy algebraicExpand

-- | The terms an expansion gives; 'Nothing' if it is undefined.
termsBy :: (Expr -> Either Undefined Expr) -> Expr -> Maybe [Expr]
termsBy expand e = case expand e of
  Left _ -> Nothing
  Right (Plus ts) -> Just ts
  Right (Int_ 0) -> Just []
  Right t -> Just [t]

-- | A form as bases with rational exponents: @x^2 y@ is @x ↦ 2, y ↦ 1@.
formExponents :: Expr -> [(Expr, Rational)]
formExponents form = map one (factorsOf form)
  where
    one = \case
      Power b (Num e) -> (b, toRational' e)
      f -> (f, 1)

-- | A term split by bases: each base's rational exponent in it, and the
-- factors that are no power of a base.
splitTerm :: [Expr] -> Expr -> ([(Expr, Rational)], [Expr])
splitTerm bases t = foldr step ([], []) (factorsOf t)
  where
    step f (es, rest) = case f of
      _ | f `elem` bases -> ((f, 1) : es, rest)
      Power b (Num e) | b `elem` bases -> ((b, toRational' e) : es, rest)
      _ -> (es, f : rest)

-- | @Coefficient[expr, form, n]@: the sum of the cofactors of @form^n@ over
-- the terms of the expansion whose powers of the form's bases are exactly
-- @n@ times the form's. @Coefficient[x y + x y^2, x y]@ is 1. A number as
-- the form is no variable: unevaluated, with @Coefficient::ivar@, as in WL,
-- where every term's cofactor of it had made the answer 0.
coefficientRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
coefficientRule call = case args call of
  [_, form@(Num _)] -> Nothing <$ message "Coefficient" "ivar" [form]
  [_, form@(Num _), Num _] -> Nothing <$ message "Coefficient" "ivar" [form]
  [e, form] -> pure (coefficientOf e form 1)
  [e, form, Num n] -> pure (coefficientOf e form (toRational' n))
  _ -> pure Nothing
  where
    coefficientOf e form n = do
      ts <- expandedTerms e
      let exps = formExponents form
          wanted = Map.fromList [(b, k * n) | (b, k) <- exps, k * n /= 0]
          bases = map fst exps
          matching = [rest | t <- ts, let (es, rest) = splitTerm bases t, Map.filter (/= 0) (Map.fromListWith (+) es) == wanted]
      Just $ case matching of
        [] -> Int_ 0
        cs -> Plus (map mkTimes cs)

-- | @Exponent[expr, form, h]@: @h@ applied to the distinct exponents of the
-- form in the terms of the expansion, @Max@ by default; of 0, @h[]@, which
-- for @Max@ is @-Infinity@ (@Exponent[0, x, List]@ is @{}@, as in WL).
-- A non-integer power, which expanding leaves, counts its exponent times
-- its base's 'degreeIn': @Exponent[1/Sqrt[1 + x], x]@ is @-1/2@ and
-- @Exponent[(1 + x^2)^n, x]@ is @2 n@, but a form that is itself a symbolic
-- power has degree 0 there: @Exponent[Sqrt[1 + E^x], E^x]@ is 0. Any other factor counts as a
-- coefficient, as in WL (@Exponent[1 + x^x^x, x^x, List]@ is @{0}@), except
-- a denominator that contains the form, which leaves the call unevaluated,
-- as WL's @Exponent[(1 + x^2)/(1 + x), x]@ is. An option, WL's @Modulus@, leaves it
-- unevaluated, where it was taken for @h@.
exponentRule :: [Expr] -> Maybe Expr
exponentRule = \case
  [e, form] -> exponentOf e form (Sym (systemSymbol "Max"))
  [e, form, h] | not (isRule h) -> exponentOf e form h
  _ -> Nothing
  where
    exponentOf e form h
      | e == Int_ 0 = Just (if h == Sym (systemSymbol "Max") then infinity (-1) else App h mempty)
      | otherwise = do
          (base, k) <- formBase form
          -- a sum that two roots multiplied into is expanded, so that its terms
          -- cancel with the others; where that leaves a denominator with the
          -- form in it, the sum is read whole, as in WL
          let exponentsBy expand = termsBy expand e >>= traverse (termExponent base k)
          exps <- exponentsBy expandMerged <|> exponentsBy algebraicExpand
          Just (App h (fromList (ordNub (sort exps))))
    formBase form = case form of
      Power b (Num k) | toRational' k /= 0 -> Just (b, toRational' k)
      Call p _ | p == sPlus || p == sTimes -> Nothing
      _ -> Just (form, 1)
    termExponent base k t = do
      (symbolic, numeric) <- foldrM (classify base) ([], 0) (factorsOf t)
      let n = mkRational (numeric / k)
      Just $ case symbolic of
        [] -> n
        ss -> Plus (n : [Times [mkRational (recip k), s] | s <- ss])
    classify base f (ss, n) = case f of
      _ | f == base -> Just (ss, n + 1)
      Power b (Num e) | b == base -> Just (ss, n + toRational' e)
      Power b s | b == base -> Just (s : ss, n)
      -- a sum that two roots multiplied into, where it is read whole
      Plus _ -> (\d -> (ss, n + d)) <$> degreeWith 1 base f
      Power b@(Plus _) (Int_ k) | k > 0 -> (\d -> (ss, n + d * toRational k)) <$> degreeWith 1 base b
      Power _ (Int_ _) -> coefficient
      Power b (Num e) -> (\d -> (ss, n + d * toRational' e)) <$> degreeIn base b
      Power b s ->
        degreeIn base b >>= \d -> case freeOf s base of
          True -> Just (if d == 0 then ss else Times [mkRational d, s] : ss, n)
          False -> guard (d == 0) *> coefficient
      _ -> coefficient
      where
        coefficient = (ss, n) <$ guard (not (isDenominator f && not (freeOf f base)))

-- | The degree in a base of what is under a non-integer power, read as it is
-- written, not expanded: WL 15.0.1's @Exponent[Sqrt[(1 + x)^2 - x^2], x]@ is
-- 1. A reciprocal of anything but the base is a coefficient, so
-- @Sqrt[x^3/(1 + x)^2]@ has @3/2@. 'Nothing' for a symbolic power of
-- something with the base in it, where WL's answers follow no one rule:
-- @Sqrt[x + x^n]@ has @1/2@ but @Sqrt[x y + x^(2 + n)]@ has @(2 + n)/2@.
degreeIn :: Expr -> Expr -> Maybe Rational
degreeIn base = degreeWith (if symbolicBase then 0 else 1) base
  where
    -- WL 15.0.1's Exponent[Sqrt[1 + y^n], y^n] is 0, though
    -- Exponent[Sqrt[1 + Sin[x]], Sin[x]] is 1/2
    symbolicBase = case base of
      Power _ _ -> True
      _ -> False

-- | 'degreeIn', given the base's own degree.
degreeWith :: Rational -> Expr -> Expr -> Maybe Rational
degreeWith own base = go
  where
    go u
      | u == base = Just own
      | otherwise = case u of
          Plus ts -> traverse go ts <&> maybe 0 getMax . foldMap (Just . Max)
          Times fs -> sum <$> traverse go fs
          Power b (Num k) | b == base -> Just (own * toRational' k)
          Power _ (Int_ k) | k < 0 -> Just 0
          Power b (Num k) -> (toRational' k *) <$> go b
          Power b _ -> go b >>= \d -> 0 <$ guard (d == 0)
          _ -> Just 0

-- * Variables

-- | @Variables[expr]@: the generalized variables inside sums, products,
-- lists and rational powers, in canonical order. A numeric quantity (a
-- number, a @Constant@ symbol, a @NumericFunction@ of numeric quantities)
-- has none, nor has a string, a relation, a rule or a logic connective; a
-- power with a non-rational exponent is a variable unless its base is
-- numeric. All as in WL: @Variables[E^x + x]@ is @{x}@ and
-- @Variables[x^n]@ is @{x^n}@.
variablesRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
variablesRule e = case args e of
  [x] -> Just . apply sList . Set.toAscList <$> go x
  _ -> pure Nothing
  where
    go u = case u of
      Num _ -> pure Set.empty
      Str _ -> pure Set.empty
      Call h ts | h == sPlus || h == sTimes || h == sList -> Set.unions <$> traverse go ts
      Power b (Num _) -> go b
      Power b e' -> do
        vb <- go b
        nb <- numericQuantity b
        if nb || Set.null vb
          then pure Set.empty
          else
            -- b^(2 c + 2 d + 1) is (b^c)^2 (b^d)^2 b, as WL reads it
            Set.unions
              <$> traverse
                ( \case
                    Num _ -> pure vb
                    t -> pure (Set.singleton (Power b (withoutCoefficient t)))
                )
                (summands e')
      Call h _ | h `elem` relations -> pure Set.empty
      _ -> numericQuantity u <&> \n -> if n then Set.empty else Set.singleton u
    summands = \case
      Plus ts -> ts
      t -> [t]
    withoutCoefficient = \case
      Times [Num _, f] -> f
      Times (Num _ : fs) -> Times fs
      t -> t
    relations = map systemSymbol ["Equal", "Unequal", "Less", "Greater", "LessEqual", "GreaterEqual", "And", "Or", "Not", "Rule", "RuleDelayed"]

-- * Together

-- | @Together@: a sum put over one denominator and cancelled; a term with
-- sums inside that have denominators, those first. A sum is always written
-- as it was combined, even with no denominator in it: its numerator is
-- expanded, so @Together[(x + 1)^2 - x^2 - 2 x - 1]@ is 0 and
-- @Together[2 x + 2]@ is @2 (1 + x)@, as in WL 15.0.1 (regression case
-- 0154). Only a term that is not a sum keeps the factors it was written
-- with when nothing cancels.
--
-- With it, whether a GCD was past the dense limit, which leaves the input as
-- it is.
together :: Expr -> (Sum Int, Expr)
together e = case readCancelled (rationalVariables e) e of
  Right (r0, r) | isSum e || not (untouched r0 r) -> pure (writeRat r)
  Right _ -> pure e
  Left LargeExponent -> (Sum 1, e)
  Left _ -> pure e
