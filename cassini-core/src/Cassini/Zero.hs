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
--    variable is a free symbol, and then means /not identically zero/;
-- 3′. when a generalized variable has a circular or hyperbolic head,
--    @Cassini`TrigZero@, whose built-in downvalue is @Simplify_trig@
--    (§4.12): 0 proves 'True', and nothing here proves 'False'.
--
-- An expression with an infinity or @Indeterminate@ in it stops after layer
-- 2: a polynomial identity says nothing about @Infinity - Infinity@.
module Cassini.Zero (isZero, sTrigZero) where

import Cassini.Attributes (Attribute (Constant, Protected), member)
import Cassini.Core.Expr (Expr, apply, pattern App, pattern Num, pattern Sym)
import Cassini.Core.Symbol (Symbol, sComplexInfinity, sDirectedInfinity, sIndeterminate, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, evaluate, lookupSymbol, quietly)
import Cassini.Number (Number (NInt))
import Cassini.Poly.Convert (rationalVariables, toRationalFunction)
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
            case fst <$> toRationalFunction @Lex vs v of
              Just n | Multi.isZero n -> pure (Just True)
              Just _ -> do
                free <- allM freeSymbol (varList vs)
                if free then pure (Just False) else trigonometric vs v
              Nothing -> trigonometric vs v

-- | Layer 3′: 'Just' 'True' when @Cassini`TrigZero@ simplifies the
-- expression to 0. Its messages are its own working, so they are kept off
-- the queue.
trigonometric :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigonometric vs v
  | any trigonometricHead (varList vs) =
      quietly Nothing (evaluate (apply sTrigZero [v])) <&> \case
        Num (NInt 0) -> Just True
        _ -> Nothing
  | otherwise = pure Nothing
  where
    trigonometricHead = \case
      App (Sym f) _ -> f `elem` circularAndHyperbolic
      _ -> False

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
