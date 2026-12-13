{-# LANGUAGE PatternSynonyms #-}

-- | The layered zero test (DESIGN.md §5.6).
--
-- Source: @references/papers/foundations/richardson1968_*.pdf@ — for the
-- class of expressions over the rationals, π, ln 2, a variable, @+ - *@,
-- composition, and @sin@/@exp@/@abs@, the predicate @E = 0@ is undecidable.
--
-- 'Nothing' is "I do not know", returned honestly rather than collapsed into
-- @'Just' 'False'@. The layers, tried in order:
--
-- 1. an exact number, decided at once;
-- 2. structural identity after automatic simplification, reached by
--    evaluating (§4.3): an evaluated 0 proves 'True';
-- 3. the polynomial normal form of the numerator, read as a rational
--    function of its generalized variables ("Cassini.Poly.Convert"). Zero
--    proves 'True'. Non-zero proves 'False' only when every generalized
--    variable is a free symbol, and then means /not identically zero/.
--    The expansion is reached only when 'nonZeroAtSample' cannot show the
--    numerator non-zero at a point modulo a prime: a symbolic difference
--    that is not an identity is answered at the cost of reading it, not of
--    expanding it, so @(x + 1)^20000 == 0@ does not hang;
-- 3‴. when a generalized variable is a power with an exponent that is not
--    an integer, each base's powers written through one variable: for a
--    base @b@ and the non-numeric part @m@ of a term @c m@ of an exponent,
--    @t = b^(m/Q)@, @Q@ the least common denominator of the @c@s, so that
--    @b^(c m) = t^(c Q)@; and for @m = 1@, @t^Q = b@ reduces the numerator.
--    Under principal powers, @b^(p/Q) = (b^(1/Q))^p@ and
--    @b^(m₁ + m₂) = b^m₁ b^m₂@ hold identically, so zero proves 'True';
--    nothing here proves 'False'. This decides @D[(1 + x)^(3/2)] =
--    3/2 Sqrt[1 + x]@ and @a^(2 k x) = (a^(k x))^2@. Each expansion is
--    skipped past a budget of its own ('powersBudget');
-- 3″. when a generalized variable has a circular head, each argument held
--    whole: the circular functions written as sines and cosines, the
--    numerator read as a polynomial in them, and every @Cos[a]^k@, @k ≥ 2@,
--    rewritten by @Cos[a]^2 = 1 - Sin[a]^2@. Zero proves 'True', and
--    nothing here proves 'False': two arguments that differ by a constant
--    are dependent variables. Skipped past layer 3′'s budget, counted with
--    each function a single term. This decides an identity in one argument
--    that layer 3′ loses by expanding the argument, @Sin[a]^3 =
--    Sin[a] (1 - Cos[a]^2)@ for @a = π/12 - 3x@;
-- 3′. when a generalized variable has a circular or hyperbolic head,
--    @Cassini`TrigZero@, whose built-in downvalue is @Simplify_trig@
--    (§4.12): 0 proves 'True', and nothing here proves 'False'. Skipped,
--    for 'Nothing', past a budget on the size of the expansion
--    ('trigonometricBudget').
--
-- An expression with an infinity or @Indeterminate@ in it stops after layer
-- 2: a polynomial identity says nothing about @Infinity - Infinity@.
module Cassini.Zero (isZero, sTrigZero) where

import Cassini.Attributes (Attribute (Constant, Protected), member)
import Cassini.Core.Expr (Expr, apply, mkApp, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (Symbol, sComplexInfinity, sDirectedInfinity, sIndeterminate, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, evaluate, lookupSymbol, quietly)
import Cassini.Number (Number (NInt), toRational')
import Cassini.Poly.Convert (fromPolynomial, nonZeroAtSample, rationalVariables, toRationalFunction)
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Rules (SymbolInfo (..), ValueKind (OwnValue), hasRulesOf)
import Cassini.Structure (angleTerms)
import Data.Map.Strict qualified as Map
import Effectful (Eff, (:>))

-- | Whether an expression is zero, by the layers above.
--
-- An evaluated non-number with a non-free generalized variable is not
-- 'Just' 'False': @Sin[x]^2 + Cos[x]^2 - 1@ is a non-zero polynomial in
-- @{Sin[x], Cos[x]}@, and zero.
isZero :: (Kernel :> es) => Expr -> Eff es (Maybe Bool)
isZero e = case e of
  Num n -> pure (Just (n == NInt 0))
  _ ->
    evaluate e >>= \case
      Num n -> pure (Just (n == NInt 0))
      v
        | not (finite v) -> pure Nothing
        | otherwise -> do
            let vs = rationalVariables v
                notIdenticallyZero = do
                  free <- allM freeSymbol (varList vs)
                  if free then pure (Just False) else trigonometric vs v
            if nonZeroAtSample vs v
              then notIdenticallyZero
              else case fst <$> toRationalFunction @Lex vs v of
                Just n | Multi.isZero n -> pure (Just True)
                Just _ -> notIdenticallyZero
                Nothing -> trigonometric vs v

-- | Layers 3‴, 3″ and 3′, the first to prove zero.
trigonometric :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigonometric vs v = firstProof [commonPowers vs v, circularAtoms vs v, trigZero vs v]
  where
    firstProof = \case
      [] -> pure Nothing
      m : ms ->
        m >>= \case
          Just True -> pure (Just True)
          _ -> firstProof ms

-- | Layer 3‴: 'Just' 'True' when the numerator is 0 with each base's
-- powers written through one variable, and reduced by @t^Q = b@.
commonPowers :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
commonPowers vs v
  | any fractionalPower (varList vs),
    not (null keys) =
      zeroAfter withinBudget substitute reduce v
  | otherwise = pure Nothing
  where
    -- each expansion only while its largest integer power is within
    -- 'powersBudget', so that one after the substitution, @(t + 1)^20000@
    -- from @(Sqrt[x] + 1)^20000@, or after the reduction,
    -- @t (1 + x)^100000@ from @(1 + x)^(200001/2)@, is 'Nothing' rather
    -- than a hang
    withinBudget u = powersCost u <= powersBudget
    fractionalPower = \case
      Power _ (Int_ _) -> False
      Power _ _ -> True
      _ -> False
    -- each (base, monomial) with the least common denominator of its
    -- coefficients, and its variable
    keys =
      zipWith
        (\i ((b, m), q) -> ((b, m), (q, Sym (symbol "Cassini`Zero`" ("t" <> show i)))))
        [1 :: Int ..]
        (Map.toList (Map.fromListWith lcm [((b, m), denominator c) | Power b e <- powers v, radicalFree b, (c, m) <- exponentTerms e]))
    keyMap = Map.fromList keys
    powers u = case u of
      Power b e | not (isInteger e) -> u : powers b <> powers e
      App h as -> powers h <> concatMap powers (toList as)
      _ -> []
    isInteger = \case
      Int_ _ -> True
      _ -> False
    radicalFree b = null (powers b)
    -- an exponent's terms, each a rational coefficient and the rest (1 for
    -- a number)
    exponentTerms e = map term (case e of Plus ts -> ts; _ -> [e])
    term = \case
      Num n -> (toRational' n, Int_ 1)
      Times (Num n : rest) -> (toRational' n, mkTimes rest)
      t -> (1, t)
    substitute u = case u of
      Power b e
        | not (isInteger e),
          Just parts <- traverse (\(c, m) -> (\(q, t) -> Power t (Int_ (numerator (c * fromInteger q)))) <$> Map.lookup (b, m) keyMap) (exponentTerms e) ->
            Times parts
      App h as -> mkApp (substitute h) (fmap substitute as)
      _ -> u
    -- t^k, k ≥ Q, for a numeric exponent's variable: t^(k mod Q) b^(k div Q)
    reductions = Map.fromList [(t, (q, b)) | ((b, Int_ 1), (q, t)) <- keys]
    reduce u = case u of
      Power t (Int_ k) | Just r <- reduced t k -> r
      Sym _ | Just r <- reduced u 1 -> r
      App h as -> mkApp (reduce h) (fmap reduce as)
      _ -> u
    reduced t k = do
      (q, b) <- Map.lookup t reductions
      guard (k >= q)
      Just (Times [Power t (Int_ (k `mod` q)), Power b (Int_ (k `div` q))])

-- | Layer 3″: 'Just' 'True' when the numerator, in the sines and cosines of
-- the arguments as written, is 0 modulo @Sin[a]^2 + Cos[a]^2 - 1@ for each
-- argument @a@.
circularAtoms :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
circularAtoms vs v
  | any (hasHeadIn circular) (varList vs),
    atomCost v <= trigonometricBudget =
      zeroAfter (const True) sinCos reduceCos v
  | otherwise = pure Nothing
  where
    sinE a = apply sSin [a]
    cosE a = apply sCos [a]
    over u w = Times [u, Power w (Int_ (-1))]
    sinCos = \case
      Call f [a]
        | f == sTan, a' <- sinCos a -> over (sinE a') (cosE a')
        | f == sCot, a' <- sinCos a -> over (cosE a') (sinE a')
        | f == sSec -> Power (cosE (sinCos a)) (Int_ (-1))
        | f == sCsc -> Power (sinE (sinCos a)) (Int_ (-1))
      App h as -> mkApp (sinCos h) (fmap sinCos as)
      u -> u
    reduceCos = \case
      Power (Call f [a]) (Int_ k)
        | f == sCos,
          k >= 2 ->
            Times [Power (cosE a) (Int_ (k `mod` 2)), Power (Plus [Int_ 1, Times [Int_ (-1), Power (sinE a) (Int_ 2)]]) (Int_ (k `div` 2))]
      App h as -> mkApp h (fmap reduceCos as)
      u -> u

-- | Layers 3‴ and 3″'s shared step: 'Just' 'True' when the numerator of a
-- rewrite of the expression, reduced, reads as the zero polynomial. Each
-- of the two reads only when the expression it reads passes the layer's
-- budget; nothing here proves 'False'.
zeroAfter :: (Kernel :> es) => (Expr -> Bool) -> (Expr -> Expr) -> (Expr -> Expr) -> Expr -> Eff es (Maybe Bool)
zeroAfter within rewrite reduction v = do
  w <- evaluate (rewrite v)
  case numeratorOf w of
    Nothing -> pure Nothing
    Just n -> do
      r <- evaluate (reduction (fromPolynomial n))
      pure $ case numeratorOf r of
        Just m | Multi.isZero m -> Just True
        _ -> Nothing
  where
    numeratorOf u
      | within u = fst <$> toRationalFunction @Lex (rationalVariables u) u
      | otherwise = Nothing

-- | Whether an expression is a call of one of these heads.
hasHeadIn :: [Symbol] -> Expr -> Bool
hasHeadIn hs = \case
  App (Sym f) _ -> f `elem` hs
  _ -> False

-- | Layer 3′: 'Just' 'True' when @Cassini`TrigZero@ simplifies the
-- expression to 0. Its messages are its own working, so they are kept off
-- the queue.
trigZero :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigZero vs v
  | any (hasHeadIn circularAndHyperbolic) (varList vs),
    expansionCost v <= trigonometricBudget =
      quietly Nothing (evaluate (apply sTrigZero [v])) <&> \case
        Num (NInt 0) -> Just True
        _ -> Nothing
  | otherwise = pure Nothing

-- | Layer 3′'s budget on 'expansionCost'. @Simplify_trig@ expands and
-- reduces, at a cost that grows with the terms of the expansion and their
-- degree; within this budget every input measured took under a second
-- (@(Sin[x] + Cos[x])^64@, @(Sin[x] + Cos[y] + Sin[z])^16@), and past it
-- the time climbs steeply (@(Sin[x] + Cos[y] + Sin[z])^32@, 13 s). The
-- layer proves only 'True', so skipping it is 'Nothing', never a wrong
-- answer (D54).
trigonometricBudget :: Integer
trigonometricBudget = 5000

-- | A bound on the terms of an expression's expansion times its degree,
-- reading anything but a sum, a product, an integer power or a circular or
-- hyperbolic function as one term of degree one. A power of a sum of @t@
-- terms has at most \(\binom{n + t - 1}{t - 1}\) terms. A circular or
-- hyperbolic function expands by its argument as written (§4.12, D51):
-- @Sin[n₁ θ₁ + … + nₖ θₖ]@ has at most
-- \(2^{k-1} \prod (\lfloor |n_i| / 2 \rfloor + 1)\) terms, of degree
-- \(\sum |n_i|\): each multiple angle has at most that many, and the sum
-- formula doubles them per term. Each partial result is capped just past
-- 'trigonometricBudget', so a large exponent costs nothing to bound.
expansionCost :: Expr -> Integer
expansionCost = costWith trigonometricBudget True

-- | 'expansionCost' with each circular or hyperbolic function one term of
-- degree one: layer 3″'s, which holds every argument whole.
atomCost :: Expr -> Integer
atomCost = costWith trigonometricBudget False

-- | Layer 3‴'s budget on 'powersCost'. Within it every power measured
-- expanded in under three seconds (@(t + y + z)^100@, 1.4 s;
-- @(t + w + y + z)^40@, 2.1 s); past it the time climbs steeply
-- (@(t + y + z)^200@, 28 s), and @(Sqrt[x] + 1)^20000 == 0@, unbudgeted,
-- did not finish. Like layer 3′'s, the layer proves only 'True', so
-- skipping it is 'Nothing' (D54).
powersBudget :: Integer
powersBudget = 1000000

-- | The largest 'atomCost' of an integer power of a sum in an expression,
-- capped just past 'powersBudget': layer 3‴'s, before it expands. Only a
-- power is counted, the short notation for a long expansion; a sum of
-- products is written out, and bounding it with the rest left 12 solved
-- Rubi problems undecided whose expansion took 0.2 s, among them one at
-- 1.7·10⁶ by that bound (DESIGN.md §5.6).
powersCost :: Expr -> Integer
powersCost = \case
  u@(Power (Plus _) (Int_ _)) -> costWith powersBudget False u
  Power b e -> max (powersCost b) (powersCost e)
  App h as -> foldl' (\c a -> max c (powersCost a)) (powersCost h) as
  _ -> 0

-- | 'expansionCost' under a budget, with arguments expanded or held whole.
-- Each partial result is capped just past the budget.
costWith :: Integer -> Bool -> Expr -> Integer
costWith budget expandArguments e = let (t, d) = go e in t * max 1 d
  where
    cap = min (budget + 1)
    go = \case
      Num _ -> (1, 0)
      Plus ts -> let rs = map go ts in (cap (sum (map fst rs)), cap (foldl' max 0 (map snd rs)))
      Times fs -> let rs = map go fs in (cap (product (map fst rs)), cap (sum (map snd rs)))
      Power b (Int_ n) -> let (t, d) = go b in (multisets t (abs n), cap (abs n * d))
      Call f [a] | expandArguments, f `elem` circularAndHyperbolic -> let ms = multipliers a in (cap (2 ^ max 0 (length ms - 1) * product (map (\m -> m `div` 2 + 1) ms)), cap (sum ms))
      _ -> (1, 1)
    -- An integer multiple other than 1 is a multiple angle, and any other
    -- term stands as it is (Cassini.Structure.angleTerms).
    multipliers = map (\(q, _) -> if denominator q == 1 then cap (abs (numerator q)) else 1) . toList . angleTerms
    -- The multisets of size n from t terms, capped: the factors are each
    -- at least one, so stopping once past the cap is safe.
    multisets t n = loop 1 1
      where
        loop acc k
          | k >= t || acc > budget = cap acc
          | otherwise = loop (acc * (n + k) `div` k) (k + 1)

-- | The internal head layer 3′ evaluates, protected, in a context no user
-- symbol is read into, so that a user's definition on @Simplify@ cannot
-- change what 'isZero' proves (§5.6). "Cassini.Builtins.Simplify" gives it
-- its downvalue.
sTrigZero :: Symbol
sTrigZero = symbol "Cassini`" "TrigZero"
{-# NOINLINE sTrigZero #-}

-- | The heads of §4.11's circular and hyperbolic functions.
circularAndHyperbolic :: [Symbol]
circularAndHyperbolic = circular <> map systemSymbol ["Sinh", "Cosh", "Tanh", "Coth", "Sech", "Csch"]
{-# NOINLINE circularAndHyperbolic #-}

-- | The heads of the six circular functions.
circular :: [Symbol]
circular = [sSin, sCos, sTan, sCot, sSec, sCsc]
{-# NOINLINE circular #-}

sSin, sCos, sTan, sCot, sSec, sCsc :: Symbol
sSin = systemSymbol "Sin"
{-# NOINLINE sSin #-}
sCos = systemSymbol "Cos"
{-# NOINLINE sCos #-}
sTan = systemSymbol "Tan"
{-# NOINLINE sTan #-}
sCot = systemSymbol "Cot"
{-# NOINLINE sCot #-}
sSec = systemSymbol "Sec"
{-# NOINLINE sSec #-}
sCsc = systemSymbol "Csc"
{-# NOINLINE sCsc #-}

-- | A symbol with no value that is not a built-in constant: neither
-- @Protected@ nor @Constant@, and with no own value.
freeSymbol :: (Kernel :> es) => Expr -> Eff es Bool
freeSymbol = \case
  Sym s -> do
    info <- lookupSymbol s
    let attrs = info.siAttributes
    pure (not (member Protected attrs || member Constant attrs || hasRulesOf OwnValue info))
  _ -> pure False

-- | No infinity and no @Indeterminate@ anywhere in it.
finite :: Expr -> Bool
finite = \case
  Sym s -> s /= sIndeterminate && s /= sComplexInfinity
  App h as -> h /= Sym sDirectedInfinity && finite h && all finite as
  _ -> True
