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
import Cassini.Core.Expr (Expr, apply, pattern App, pattern Call, pattern Int_, pattern Num, pattern Sym)
import Cassini.Core.Symbol (Symbol, sComplexInfinity, sDirectedInfinity, sIndeterminate, sPlus, sPower, sTimes, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, evaluate, lookupSymbol, quietly)
import Cassini.Number (Number (NInt), toRational')
import Cassini.Poly.Convert (nonZeroAtSample, rationalVariables, toRationalFunction)
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Rules (SymbolInfo (..), ValueKind (OwnValue), hasRulesOf)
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

-- | Layer 3′: 'Just' 'True' when @Cassini`TrigZero@ simplifies the
-- expression to 0. Its messages are its own working, so they are kept off
-- the queue.
trigonometric :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigonometric vs v
  | any trigonometricHead (varList vs),
    expansionCost v <= trigonometricBudget =
      quietly Nothing (evaluate (apply sTrigZero [v])) <&> \case
        Num (NInt 0) -> Just True
        _ -> Nothing
  | otherwise = pure Nothing
  where
    trigonometricHead = \case
      App (Sym f) _ -> f `elem` circularAndHyperbolic
      _ -> False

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
expansionCost e = let (t, d) = go e in t * max 1 d
  where
    cap = min (trigonometricBudget + 1)
    go = \case
      Num _ -> (1, 0)
      Call p ts | p == sPlus -> let rs = map go ts in (cap (sum (map fst rs)), cap (foldl' max 0 (map snd rs)))
      Call p fs | p == sTimes -> let rs = map go fs in (cap (product (map fst rs)), cap (sum (map snd rs)))
      Call p [b, Int_ n] | p == sPower -> let (t, d) = go b in (multisets t (abs n), cap (abs n * d))
      Call f [a] | f `elem` circularAndHyperbolic -> let ms = multipliers a in (cap (2 ^ max 0 (length ms - 1) * product (map (\m -> m `div` 2 + 1) ms)), cap (sum ms))
      _ -> (1, 1)
    -- The multiple of each term of an argument as the formulas read it: a
    -- number times a sum distributes, an integer times anything else is a
    -- multiple angle, and a rational coefficient is bounded by its numerator.
    multipliers = \case
      Call p ts | p == sPlus -> concatMap multipliers ts
      Call t [Num c, Call p ts] | t == sTimes, p == sPlus -> map (* scale c) (concatMap multipliers ts)
      Call t (Num c : _ : _) | t == sTimes -> [min (trigonometricBudget + 1) (scale c)]
      _ -> [1]
    scale c = max 1 (abs (numerator (toRational' c)))
    -- The multisets of size n from t terms, capped: the factors are each
    -- at least one, so stopping once past the cap is safe.
    multisets t n = loop 1 1
      where
        loop acc k
          | k >= t || acc > trigonometricBudget = cap acc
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
circularAndHyperbolic =
  map systemSymbol ["Sin", "Cos", "Tan", "Cot", "Sec", "Csc", "Sinh", "Cosh", "Tanh", "Coth", "Sech", "Csch"]
{-# NOINLINE circularAndHyperbolic #-}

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
