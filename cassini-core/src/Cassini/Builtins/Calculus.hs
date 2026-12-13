{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | Differentiation: @D@ and @Derivative@ (DESIGN.md §4.9); and the
-- integration of rational functions over ℚ, @Integrate@ and @RootSum@
-- (§6.2 tier 2, §6.5), over "Cassini.Integrate.Rational".
--
-- @D@ is a rule table, not a Haskell @case@ on the shape of an expression:
-- each rule below is its own built-in downvalue on @D@, tried in order, and
-- each answers 'Nothing' when it does not apply. A rule's result is a new
-- expression with @D@ inside it, which the fixed point evaluates, so the sum,
-- product and chain rules recurse through the evaluator and not through
-- Haskell. The chain rule's result is @Derivative[…][f][…]@, whose value
-- comes from @Derivative@'s subvalues: a user's (@Derivative[1][f] = …@ or
-- @f'[x_] := …@), the elementary functions' ("Cassini.Builtins.Elementary", §4.11),
-- or the one built-in subvalue below that differentiates a function given by
-- a user's definitions or a pure function. @Derivative@ is not @Protected@,
-- as in WL, so a user's derivative is an ordinary subvalue.
--
-- @Integrate[f, x]@ is linear, and integrates a rational function of @x@
-- over ℚ completely: its logarithmic part is written as @RootSum@s, which
-- evaluate to explicit logarithms at the roots that factorization over ℚ
-- finds, and stay symbolic over the rest (§6.5). @D@ distributes over a
-- @RootSum@'s second argument. What that does not integrate goes to the
-- tier-1 rules, "Cassini.Integrate.Rules" (§6.2).
module Cassini.Builtins.Calculus (definitions, intDefinition, rationalIntegral) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..), member)
import Cassini.Builtins.Define (Definition (..), args, define, down, isList, message, sub)
import Cassini.Builtins.Polynomial.RationalTerm (fromUniQ, integerParts, toUniQ)
import Cassini.Core.Expr (Expr, apply, exprArgs, mkApp, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (Symbol, sDerivative, sFunction, sList, sPlus, sPower, sSlot, sTimes, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, Unwind (..), catchUnwind, evaluate, lookupSymbol, quietly, terminated, unwind)
import Cassini.Integrate.Rational (Result (..), integrateRational)
import Cassini.Integrate.Rules (sInt)
import Cassini.Poly.Convert (fromPolynomial, rationalVariables, toPolynomial, toRationalFunction, variables)
import Cassini.Poly.Factor (factorRational)
import Cassini.Poly.GCD (withinDenseLimit)
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Rules (Origin (..), Rule (..), SymbolInfo (..), ValueKind (..), ruleSetToList, rulesOf)
import Cassini.Simplify.Elementary (Fn (Log), fnSymbol)
import Cassini.Structure (Binding (..), Parameters (..), Scoping (Shielding), Slots (..), freeOf, functionForm, substituteAll, substituteFree)
import Data.List (partition, unsnoc)
import Data.Map.Strict qualified as Map
import Data.Ratio ((%))
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Effectful (Eff, (:>))

-- | @D@, @Derivative@, @Integrate@ and @RootSum@, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define
      "D"
      [Protected, ReadProtected]
      [ down (pure . noVariable),
        down (pure . severalVariables),
        down (pure . repeated),
        down (pure . overList),
        down (pure . constant),
        down (pure . variable),
        down (pure . sumRule),
        down (pure . productRule),
        down (pure . powerRule),
        down rootSumRule,
        down (pure . chainRule)
      ],
    define "Derivative" [NHoldAll, ReadProtected] [sub (pure . derivativeOrder), sub derivativeOfDefinition],
    define
      "Integrate"
      [Protected, ReadProtected]
      [down integrateDefinition],
    define "RootSum" [Protected] [down rootSumRoots]
  ]

-- | @Int@'s native downvalue ('intRule'). Not among 'definitions', which
-- are @System`@ symbols: @Int@ is the tier-1 rules' private head.
intDefinition :: Definition
intDefinition = Definition sInt [] [down (pure . intRule)]

sD :: Symbol
sD = systemSymbol "D"

-- | @Derivative[ns][f]@, matched with its orders as a list. Build one with
-- 'derivative'.
pattern Derivative :: [Expr] -> Expr -> Expr
pattern Derivative ns f <- App (Call ((== sDerivative) -> True) ns) (V.toList -> [f])
{-# INLINE Derivative #-}

-- | @D[f, x]@, the one form the rules after 'overList' differentiate.
dOf :: Expr -> Expr -> Expr
dOf f x = apply sD [f, x]

-- | @D[f, x]@, read: 'Nothing' unless there is exactly one variable, and it
-- is not a number or a list (those are 'repeated''s).
single :: Expr -> Maybe (Expr, Expr)
single e = case args e of
  [f, x] | variableLike x -> Just (f, x)
  _ -> Nothing
  where
    variableLike = \case
      Num _ -> False
      App (Sym l) _ -> l /= sList
      _ -> True

-- | @D[f]@ is @f@.
noVariable :: Expr -> Maybe Expr
noVariable e = case args e of
  [f] -> Just f
  _ -> Nothing

-- | @D[f, x, y, …]@ is @D[D[f, x], y, …]@.
severalVariables :: Expr -> Maybe Expr
severalVariables e = case args e of
  f : x : rest@(_ : _) -> Just (apply sD (apply sD [f, x] : rest))
  _ -> Nothing

-- | @D[f, {x, n}]@ is the @n@th derivative, taken one at a time so that
-- each is evaluated before the next is taken, and @D[f, {x}]@ the first.
-- @D[f, {{x, y, …}}]@ is the gradient, the derivatives in each variable,
-- and for a list of functions the list of their gradients, so a row is a
-- function; @D[f, {{x, y, …}, n}]@ takes it @n@ times
-- (@wolfram/D/Scope/BasicUses/10@).
repeated :: Expr -> Maybe Expr
repeated e = case args e of
  [f, Call l spec] | l == sList -> case spec of
    [vs] | isList vs -> Just $ case f of
      Call l' fs | l' == sList -> apply sList [apply sD [g, apply sList [vs]] | g <- fs]
      _ -> apply sList [dOf f v | v <- V.toList (exprArgs vs)]
    [vs, Int_ 0] | isList vs -> Just f
    [vs, Int_ n] | isList vs, n > 0 -> Just (apply sD [apply sD [f, apply sList [vs]], apply sList [vs, Int_ (n - 1)]])
    [x] -> Just (dOf f x)
    [_, Int_ 0] -> Just f
    [x, Int_ n] | n > 0 -> Just (apply sD [dOf f x, apply sList [x, Int_ (n - 1)]])
    _ -> Nothing
  _ -> Nothing

-- | @D[{f, g, …}, x]@ is @{D[f, x], D[g, x], …}@.
overList :: Expr -> Maybe Expr
overList e = do
  (f, x) <- single e
  case f of
    Call l fs | l == sList -> Just (apply sList [dOf g x | g <- fs])
    _ -> Nothing

-- | An expression free of the variable has derivative 0.
constant :: Expr -> Maybe Expr
constant e = do
  (f, x) <- single e
  guard (freeOf f x)
  Just (Int_ 0)

-- | The variable's derivative is 1.
variable :: Expr -> Maybe Expr
variable e = do
  (f, x) <- single e
  guard (f == x)
  Just (Int_ 1)

-- | The sum rule: the derivative of a sum is the sum of the derivatives.
sumRule :: Expr -> Maybe Expr
sumRule e = do
  (f, x) <- single e
  Call p us <- Just f
  guard (p == sPlus)
  Just (Plus [dOf u x | u <- us])

-- | The product rule: one term per factor that depends on the variable,
-- that factor differentiated and the others kept.
productRule :: Expr -> Maybe Expr
productRule e = do
  (f, x) <- single e
  Call t factors <- Just f
  guard (t == sTimes)
  Just (Plus [Times (before <> [dOf u x] <> after) | (before, u, after) <- splits factors, not (freeOf u x)])

-- | The power rule. For an exponent free of the variable,
-- @D[u^n, x]@ is @n u^(n-1) D[u, x]@; otherwise
-- @D[u^v, x]@ is @v u^(v-1) D[u, x] + u^v Log[u] D[v, x]@, whose first term
-- vanishes when the base is free of the variable. So @D[E^u, x]@ is
-- @E^u D[u, x]@ only because @Log[E]@ is 1 (§4.11).
powerRule :: Expr -> Maybe Expr
powerRule e = do
  (f, x) <- single e
  Call p us <- Just f
  guard (p == sPower)
  [u, n] <- Just us
  let baseTerm = Times [n, Power u (Plus [n, Int_ (-1)]), dOf u x]
      exponentTerm = Times [f, apply (fnSymbol Log) [u], dOf n x]
  Just (if freeOf n x then baseTerm else if freeOf u x then exponentTerm else Plus [baseTerm, exponentTerm])

-- | @D[RootSum[f, g], x]@, for @f@ free of @x@, is
-- @RootSum[f, D[g[#], x] &]@: the derivative goes through the sum to each
-- term (§6.5). The form is applied to a fresh variable, differentiated and
-- evaluated, and the variable made the slot again.
rootSumRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
rootSumRule e = case single e of
  Just (Call h [f, g], x)
    | h == sRootSum,
      freeOf f x -> do
        let v = rootVariable [g]
        body <- evaluate (dOf (atRoot v g) x)
        pure (Just (apply sRootSum [f, asFunction v body]))
  _ -> pure Nothing

-- | The chain rule, for any other head @h@:
-- @D[h[g1, …, gn], x]@ is the sum, over each @gi@ that depends on the
-- variable, of @Derivative[0, …, 1, …, 0][h][g1, …, gn] D[gi, x]@. When @h@
-- is itself @Derivative[ns][f]@, the order goes up in place, so
-- @D[f'[x], x]@ is @f''[x]@. The arithmetic heads are the rules above.
--
-- A compound head that depends on the variable adds one more term,
-- @D[h, x][g1, …, gn]@, so @D[f[x][y], x]@ is @f'[x][y]@. A symbol head is
-- a function's name, not an occurrence of the variable, so @D[x[t], x]@ and
-- @D[x[y][z], x]@ are 0 (WL 15.0.1, through the Wolfram Cloud MCP).
chainRule :: Expr -> Maybe Expr
chainRule e = do
  (f, x) <- single e
  App h gs <- Just f
  guard (h `notElem` map Sym [sPlus, sTimes, sPower])
  let n = V.length gs
      term i g = Times [mkApp (derivativeHead h n i) gs, dOf g x]
      headTerm = [mkApp (dOf h x) gs | isApp h, dependsOn h]
      dependsOn u =
        u == x || case u of
          App hu us -> (isApp hu && dependsOn hu) || any dependsOn us
          _ -> False
      isApp = \case
        App _ _ -> True
        _ -> False
  Just (Plus (headTerm <> [term i g | (i, g) <- zip [0 ..] (V.toList gs), not (freeOf g x)]))

-- | The head of the derivative of @h@ in its @i@th of @n@ arguments.
derivativeHead :: Expr -> Int -> Int -> Expr
derivativeHead h n i = case h of
  Derivative ns f
    | length ns == n,
      Just orders <- traverse order ns ->
        derivative (zipWith (+) orders (unit i)) f
  _ -> derivative (unit i) h
  where
    unit j = [if k == j then 1 else 0 | k <- [0 .. n - 1]]

-- | @Derivative[ns][f]@.
derivative :: [Integer] -> Expr -> Expr
derivative ns f = mkApp (apply sDerivative (map Int_ ns)) (V.singleton f)

-- | A derivative order: a non-negative integer.
order :: Expr -> Maybe Integer
order = \case
  Int_ k | k >= 0 -> Just k
  _ -> Nothing

-- | @Derivative[0, …, 0][f]@ is @f@, and
-- @Derivative[ms][Derivative[ns][f]]@ is @Derivative[ms + ns][f]@.
derivativeOrder :: Expr -> Maybe Expr
derivativeOrder = \case
  Derivative ms f
    | Just outer <- traverse order ms -> case f of
        _ | all (== 0) outer -> Just f
        Derivative ns g
          | length ns == length ms,
            Just inner <- traverse order ns ->
              Just (derivative (zipWith (+) outer inner) g)
        _ -> Nothing
  _ -> Nothing

-- | @Derivative[ns][f]@, for a pure function @f@ or a symbol with user
-- downvalues, is the pure function its definition differentiates to, as in
-- WL, where @f[x_] := x Cos[x]@ makes @f'@ @Cos[#1] - #1 Sin[#1] &@
-- (@wolfram/Derivative/Scope/1@). A pure function keeps its form: its
-- named parameters, @Function[x, x^2]'@ being @Function[x, 2 x]@
-- (@wolfram/Function/Scope/ReturnAPureFunctionAsAResult/1@), and in slot
-- form its @Null@ and attributes, @Function[Null, #^2, HoldAll]'@ being
-- @Function[Null, 2 #1, HoldAll]@ (WL 15.0.1, through the Wolfram Cloud
-- MCP). Its @#0@ stays @#0@ rather than becoming the function itself, as in
-- WL: @(g[#0] #^2 &)'@ is @2 #1 g[#0] &@. A number's
-- derivative is @0 &@, and @List@, @Plus@, @Times@ and @Power@, whose
-- derivatives are D's own rules, differentiate too: @List'@ is @{1} &@.
-- Otherwise it
-- applies @f@ to fresh variables and differentiates the result. It does not
-- apply when @f@ applied to them stays as it is, because no definition
-- matched them: the chain rule would then produce @Derivative[ns][f]@
-- again, and this rule would recur on it. Nor when the derivative still
-- mentions @Derivative[ns][f]@ or @D@.
derivativeOfDefinition :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
derivativeOfDefinition e = case e of
  Derivative ns (Call fn fargs)
    | fn == sFunction,
      Just orders <- traverse order ns,
      Just (params, body) <- functionForm fargs,
      takes (length orders) params -> do
        -- Differentiate in fresh variables, not the parameters themselves,
        -- which may have global values that D's evaluation would read.
        let vars = freshVars (length orders)
            (inVars, back) = case params of
              SlotParameters ->
                (substituteFree Shielding Map.empty (Just (Slots (V.fromList vars) (apply sSlot [Int_ 0]))) body, toSlots vars)
              NamedParameters xs ->
                (substituteFree Shielding (Map.fromList (zip xs (map BOne vars))) Nothing body, zip vars (map Sym xs))
        result <- evaluate (dIn inVars vars orders)
        pure $
          if freeOf result e && noD result
            then Just (apply sFunction (withBody (substituteAll result back) fargs))
            else Nothing
  Derivative ns (Num _)
    | Just _ <- traverse order ns ->
        pure (Just (apply sFunction [Int_ 0]))
  Derivative ns f
    | Just orders <- traverse order ns ->
        differentiable f >>= \case
          False -> pure Nothing
          True -> do
            let vars = freshVars (length orders)
                applied = mkApp f (V.fromList vars)
            value <- evaluate applied
            if value == applied && not (structural f)
              then pure Nothing
              else do
                result <- evaluate (dIn value vars orders)
                pure $
                  if not (freeOf result e) || not (noD result)
                    then Nothing
                    else Just (apply sFunction [substituteAll result (toSlots vars)])
  _ -> pure Nothing
  where
    freshVars n = [Sym (symbol "Cassini`Private`" ("d" <> show k)) | k <- [1 .. n]]
    -- D of x in each variable to its order, skipping the zeros.
    dIn x vars orders = apply sD (x : [apply sList [v, Int_ k] | (v, k) <- zip vars orders, k > 0])
    -- Each fresh variable back to its slot, #1 for the first.
    toSlots vars = zip vars [apply sSlot [Int_ k] | k <- [1 ..]]
    -- Whether a function takes this many arguments to differentiate in:
    -- in slot form any number, the unfilled slots staying as they are.
    takes n = \case
      SlotParameters -> True
      NamedParameters xs -> length xs == n
    -- Function's arguments with the body replaced, the rest kept.
    withBody b = \case
      p : _ : rest -> p : b : rest
      _ -> [b]
    differentiable = \case
      App (Sym h) _ -> pure (h == sFunction)
      f | structural f -> pure True
      Sym s -> any (\r -> r.ruleOrigin == User) . ruleSetToList . rulesOf DownValue <$> lookupSymbol s
      _ -> pure False
    -- The heads D's own rules differentiate: List' is {1} &, Plus' is 1 &.
    structural = (`elem` map Sym [sList, sPlus, sTimes, sPower])
    -- An unevaluated D means the derivative could not be found.
    noD = \case
      App (Sym h) xs -> h /= sD && all noD xs
      App h xs -> noD h && all noD xs
      _ -> True

-- | Each element with what precedes and follows it.
splits :: [a] -> [([a], a, [a])]
splits = go []
  where
    go _ [] = []
    go before (y : ys) = (reverse before, y, ys) : go (y : before) ys

-- * Integrate

sIntegrate, sRootSum :: Symbol
sIntegrate = systemSymbol "Integrate"
sRootSum = systemSymbol "RootSum"

-- | @#1@.
slot1 :: Expr
slot1 = apply sSlot [Int_ 1]

-- | The variable a @RootSum@'s forms are applied to, to be read or
-- differentiated, and made the slot again after: the first of
-- @root@, @root1@, @root2@, … that is free of the given expressions, so a
-- @RootSum@ nested in another's form does not conflate its root with the
-- outer one's.
rootVariable :: [Expr] -> Expr
rootVariable es =
  fromMaybe (candidate 0) (find (\v -> all (`freeOf` v) es) (map candidate [0 ..]))
  where
    candidate :: Int -> Expr
    candidate k = Sym (symbol "Cassini`Private`" (if k == 0 then "root" else "root" <> show k))

-- | A @RootSum@'s form applied to a root variable.
atRoot :: Expr -> Expr -> Expr
atRoot v f = mkApp f (V.singleton v)

-- | A body in the root variable @v@ as a pure function: of the slot, unless
-- @v@ occurs inside a pure function in the body, whose own slot would
-- capture it, and then of @v@ by name.
asFunction :: Expr -> Expr -> Expr
asFunction v body
  | insideFunction body = apply sFunction [apply sList [v], body]
  | otherwise = apply sFunction [substituteAll body [(v, slot1)]]
  where
    insideFunction = \case
      Call h as | h == sFunction -> not (all (`freeOf` v) as)
      App h as -> insideFunction h || any insideFunction as
      _ -> False

-- | @Integrate@: unevaluated, with @Integrate::ilim@, when a variable is a
-- number or a built-in constant (a symbol with the @Constant@ attribute,
-- such as @E@ or @Pi@), checked before anything threads or nests, so
-- @Integrate[{x, x^2}, E]@ and @Integrate[x, x, E]@ stay whole, as in WL
-- 15.0.1; otherwise 'integrateSeveral', 'integrateOverList' and
-- 'integrateRule', the first that applies.
integrateDefinition :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
integrateDefinition e = case args e of
  _ : vs@(_ : _) ->
    filterM invalidVariable vs >>= \case
      v : _ -> Nothing <$ message "Integrate" "ilim" [v]
      [] -> case integrateSeveral e <|> integrateOverList e of
        Just r -> pure (Just r)
        Nothing -> integrateRule e
  _ -> pure Nothing
  where
    invalidVariable = \case
      Num _ -> pure True
      Sym s -> member Constant . (.siAttributes) <$> lookupSymbol s
      _ -> pure False

-- | @Integrate[f, x, …, y]@ is @Integrate[Integrate[f, y], x, …]@: the
-- last variable innermost, as WL nests a multiple integral.
integrateSeveral :: Expr -> Maybe Expr
integrateSeveral e = case args e of
  f : vs@(_ : _ : _) | Just (outer, y) <- unsnoc vs -> Just (apply sIntegrate (apply sIntegrate [f, y] : outer))
  _ -> Nothing

-- | @Integrate[{f, g, …}, x]@ is @{Integrate[f, x], …}@, as in WL 15.0.1.
integrateOverList :: Expr -> Maybe Expr
integrateOverList e = case args e of
  [Call l fs, x] | l == sList -> Just (apply sList [apply sIntegrate [f, x] | f <- fs])
  _ -> Nothing

-- | @Integrate[f, x]@ for a symbol @x@: 'integrateIn', 3b's rational
-- integration, when it applies; otherwise the tier-1 rules
-- ("Cassini.Integrate.Rules"), by evaluating @Int[f, x]@, whose value is
-- the integral when no @Int@ is left in it. A definite integral,
-- @Integrate[f, {x, a, b}]@, is not built and stays unevaluated.
--
-- The rules nest one evaluation of @Int@ per reduction step, so a family
-- reduced by parts, @x^400 E^x@ or @Log[x]^400@, passes
-- @$RecursionLimit@. That attempt is the rules' failure, not the input's:
-- it is caught here, the limit as an unwind or as a
-- @TerminatedEvaluation[\"RecursionLimit\"]@ that the limit's own
-- unwinding (§4.3) left in the value, its @$RecursionLimit::reclim@ is
-- kept quiet, and @Integrate@ stays unevaluated (§6.2, D59).
integrateRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
integrateRule e = case args e of
  [f, x@(Sym _)]
    | Just r <- integrateIn x f -> pure (Just r)
    | otherwise ->
        catchUnwind (quietly (Just [(sRecursionLimit, "reclim")]) (evaluate (apply sInt [f, x]))) >>= \case
          Left (UTerminated "RecursionLimit" _) -> pure Nothing
          Left u -> unwind u
          Right r
            | not (freeOf r (Sym sInt)) -> pure Nothing
            | not (freeOf r recursionLimited) && freeOf f recursionLimited -> pure Nothing
            | otherwise -> pure (Just r)
  _ -> pure Nothing
  where
    sRecursionLimit = systemSymbol "$RecursionLimit"
    recursionLimited = terminated "RecursionLimit"

-- | @Int[f, x]@'s one native downvalue, after the rules: 'integrateIn'. A
-- rule reaches rational integration through it for a subproblem.
intRule :: Expr -> Maybe Expr
intRule e = case args e of
  [f, x@(Sym _)] -> integrateIn x f
  _ -> Nothing

-- | An antiderivative in @x@, if every part of @f@ is one of: free of @x@
-- (@c@ integrates to @c x@); a power @x^k@ for an integer @k ≠ −1@, which
-- integrates to @x^(k+1)/(k+1)@ whatever the size of @k@, where a dense
-- polynomial would stop at the dense limit; a power of a linear base
-- (see 'linearPower'), alone or times factors free of @x@, which is
-- integrated as a power and not expanded; a rational function of @x@ alone over ℚ,
-- integrated by "Cassini.Integrate.Rational"; a sum of those; or a product
-- with factors free of @x@, which are taken out. Otherwise 'Nothing'. A
-- rational function with a parameter in it, @1/(x + a)@, is outside: the
-- algorithm is over ℚ (§6.2), and a coefficient field of rational functions
-- under it is D43's.
integrateIn :: Expr -> Expr -> Maybe Expr
integrateIn x f
  | freeOf f x = Just (Times [f, x])
  | Power b (Int_ k) <- f, b == x, k /= -1 = Just (Times [mkRational (1 % (k + 1)), Power x (Int_ (k + 1))])
  | Just g <- linearPower x f = Just g
  | Plus ts <- f, any (isJust . linearPower x) ts = Plus <$> traverse (integrateIn x) ts
  | Just (n, d) <- rationalIn x f = Just (writeIntegral x (integrateRational n d))
  | otherwise = case f of
      Plus ts -> Plus <$> traverse (integrateIn x) ts
      Times fs -> do
        let (free, dependent) = partition (`freeOf` x) fs
        guard (not (null free))
        rest <- integrateIn x (mkTimes dependent)
        Just (Times (free <> [rest]))
      _ -> Nothing

-- | The antiderivative of @(a x + b)^k@, @a ≠ 0@ and @b@ rationals, as
-- @(a x + b)^(k+1)/(a (k+1))@, for an integer @k ≥ 3@ or @k ≤ −2@, as WL
-- 15.0.1 writes it, @Integrate[(2 x + 3)^7, x]@ being @(3 + 2 x)^8/16@; and
-- of such a power times factors free of @x@. Read as a rational function, the
-- power would be expanded first, at a cost that grows faster than @k²@, and
-- @(1 + x)^1000000@ would not finish. WL expands @k = 2@ (@x + x^2 + x^3/3@),
-- and @k = −1@ is a logarithm, so both are left to the rational case.
linearPower :: Expr -> Expr -> Maybe Expr
linearPower x = \case
  Power b (Int_ k) | k >= 3 || k <= -2 -> do
    (n, d) <- rationalIn x b
    guard (Uni.deg n == 1 && Uni.deg d == 0)
    let a = unQ (Uni.leadingCoefficient n / Uni.leadingCoefficient d)
    Just (Times [mkRational (1 % (k + 1) / a), Power b (Int_ (k + 1))])
  Times fs | (free@(_ : _), [g]) <- partition (`freeOf` x) fs -> (\r -> Times (free <> [r])) <$> linearPower x g
  _ -> Nothing

-- | The antiderivative 'integrateIn' writes for a rational function of @x@
-- alone over ℚ within the dense limit, unevaluated; 'Nothing' outside that
-- case. The Rubi corpus's judge compares an answer holding a @RootSum@ with
-- it, evaluated, to know that the answer is this one, which its exact check
-- in ℚ(x) covers, and not one the tier-1 rules wrote (DESIGN.md §7.8).
rationalIntegral :: Expr -> Expr -> Maybe Expr
rationalIntegral x f = writeIntegral x . uncurry integrateRational <$> rationalIn x f

-- | A rational function of @x@ alone over ℚ, as numerator and denominator,
-- within "Cassini.Poly.GCD"'s dense limit.
rationalIn :: Expr -> Expr -> Maybe (Uni Q, Uni Q)
rationalIn x f = do
  let vs = rationalVariables f
  guard (varList vs == [x])
  (n, d) <- toRationalFunction @Lex vs f
  guard (withinDenseLimit n && withinDenseLimit d)
  (,) <$> toUniQ x n <*> toUniQ x d

-- | An antiderivative as an expression: the rational part as a rational
-- times a quotient of primitive integer polynomials, then one @RootSum@ per
-- logarithmic term, which evaluates to logarithms where it can.
writeIntegral :: Expr -> Result -> Expr
writeIntegral x r =
  let (n, d) = r.rationalPart
      (cn, pn) = integerParts (inX n)
      (cd, pd) = integerParts (inX d)
      rational
        | Uni.isZero n = []
        | otherwise = [Times [mkRational (unQ (cn / cd)), fromPolynomial pn, Power (fromPolynomial pd) (Int_ (-1))]]
      logs =
        [ apply
            sRootSum
            [ apply sFunction [fromPolynomial (snd (integerParts (inSlot q)))],
              apply sFunction [Times [slot1, apply (fnSymbol Log) [fromPolynomial (Multi.fromRecursive x (Uni.mapCoefficients inSlot s))]]]
            ]
        | (q, s) <- r.logPart
        ]
   in case rational <> logs of
        [] -> Int_ 0
        [t] -> t
        ts -> Plus ts
  where
    inX = fromUniQ x
    inSlot = fromUniQ slot1

-- * RootSum

-- | @RootSum[f, g]@, for @f@ a function whose value at a variable is a
-- polynomial in it over ℚ of positive degree: @f@ is factored over ℚ, and
-- each rational root @r@ of multiplicity @k@ gives @k g[r]@, as WL counts
-- roots; what is left stays @RootSum[h, g]@, @h@ the product of the other
-- factors. With no rational root the call is left as it is, so evaluation
-- reaches a fixed point. WL 15.0.1 also writes a quadratic's roots as
-- radicals, and sums a polynomial form by symmetric functions, which this
-- does not (D57).
rootSumRoots :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
rootSumRoots e = case args e of
  [f, g] -> do
    let u = rootVariable [f, g]
    value <- evaluate (atRoot u f)
    pure $ do
      let vs = variables value
      guard (varList vs == [u])
      p <- toPolynomial @Lex vs value
      guard (withinDenseLimit p)
      let (_, factors) = factorRational p
          (linear, others) = partition ((== Just 1) . Multi.degreeIn u . fst) factors
          root q = do
            [c0, c1] <- traverse Multi.constantValue (Uni.coefficients (Multi.asRecursive u q))
            Just (mkRational (unQ (S.negate c0 / c1)))
      guard (not (null linear))
      roots <- traverse (\(q, k) -> (,k) <$> root q) linear
      let explicit = [Times [Int_ (toInteger k), mkApp g (V.singleton r0)] | (r0, k) <- roots]
          rest = foldl' (S.*) S.one [q S.^ k | (q, k) <- others]
          remaining = [apply sRootSum [asFunction u (fromPolynomial rest), g] | not (null others)]
      Just (Plus (explicit <> remaining))
  _ -> pure Nothing
