{-# LANGUAGE PatternSynonyms #-}

-- | @Head@, @Part@, @Length@, @Apply@, @Map@, @Level@ and @FreeQ@
-- (DESIGN.md §2.2, §3.7).
--
-- Thin bindings over "Cassini.Structure", except @FreeQ@, whose second
-- argument is a pattern: 'freeOf' is its fast path when the form has no
-- pattern object and no @Flat@ head, and otherwise every subexpression, heads
-- included, goes through the matcher.
--
-- @Map@, @Apply@ and @Level@ share one reading of level specifications:
-- @n@, @{n}@, @{m, n}@, @Infinity@ and @All@, where a negative level @-k@
-- means the subexpressions of depth @k@. @Map[f]@ and @Apply[f]@ are operator
-- forms, built-in subvalues.
module Cassini.Builtins.Structural (definitions) where

import Cassini.Attributes (Attribute (..), isFlat)
import Cassini.Builtins.Define (Bound (..), Definition, PartSpec (..), args, define, down, inLevel, levelParts, levelSpec, message, partSpec, rebuildM, sFalseE, sTrueE, sub)
import Cassini.Core.Expr (Expr, apply, exprArgs, exprArity, exprHead, mkApp, pattern App, pattern Int_, pattern Sym)
import Cassini.Core.Symbol (sList)
import Cassini.Eval.Kernel (Kernel, lookupAttributes)
import Cassini.Pattern (isPatternFree, prepareRule)
import Cassini.Pattern.Match (ruleApplies)
import Cassini.Structure (freeOf, part)
import Data.Vector qualified as V
import Effectful (Eff, (:>))

-- | The structural builtins, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "Head" [Protected] [down headRule],
    define "Length" [Protected] [down (arity "Length" 1 lengthRule)],
    define "Part" [NHoldRest, Protected, ReadProtected] [down partRule],
    define "Apply" [Protected] [down (pure . applyRule), sub (pure . operatorForm)],
    define "Map" [Protected] [down (pure . mapRule), sub (pure . operatorForm)],
    define "Level" [Protected] [down (pure . levelRule)],
    define "FreeQ" [Protected] [down freeQRule],
    define "All" [Protected] []
  ]

-- | A builtin of fixed arity: any other number of arguments is
-- @symbol::argx@, and the input stays.
arity :: (Kernel :> es) => Text -> Int -> (Expr -> Maybe Expr) -> Expr -> Eff es (Maybe Expr)
arity name n f e
  | exprArity e == n = pure (f e)
  | otherwise = Nothing <$ message name "argx" [Int_ (toInteger (exprArity e))]

-- | @Head[expr]@, and @Head[expr, h]@, which is @h@ applied to it.
headRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
headRule e = case args e of
  [x] -> pure (Just (exprHead x))
  [x, h] -> pure (Just (mkApp h (V.singleton (exprHead x))))
  _ -> arity "Head" 1 (const Nothing) e

lengthRule :: Expr -> Maybe Expr
lengthRule e = Int_ . toInteger . exprArity <$> viaNonEmpty head (args e)

-- | @op[f][expr]@ is @op[f, expr]@.
operatorForm :: Expr -> Maybe Expr
operatorForm = \case
  App (App op fs) xs | [f] <- V.toList fs, [x] <- V.toList xs -> Just (mkApp op (V.fromList [f, x]))
  _ -> Nothing

-- | @Part[expr, i, j, …]@: each index an integer, a list of integers, or
-- @All@. Every index is checked before any part is taken, so one that is not
-- a part specification is @Part::pkspec1@ even on an atom. Out of range is
-- @Part::partw@ on an expression, @{}@ included, and @Part::partd@ on an
-- atom. Either way the input stays unevaluated (§4.7).
partRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
partRule e = case args e of
  [x] -> pure (Just x)
  x : is@(_ : _) -> case traverse partSpec is of
    Left j -> Nothing <$ message "Part" "pkspec1" [j]
    Right specs -> case go x specs of
      Right r -> pure (Just r)
      Left (target, i) -> case target of
        App _ _ -> Nothing <$ message "Part" "partw" [Int_ i, target]
        _ -> Nothing <$ message "Part" "partd" [e]
  _ -> pure Nothing
  where
    go x = \case
      [] -> Right x
      Index i : rest -> at x i >>= (`go` rest)
      AllParts : rest -> parts x (V.toList (exprArgs x)) (`go` rest)
      Indices ks : rest -> parts x ks (at x >=> (`go` rest))
    -- Several parts of x, under its head. An atom has none, even for All or
    -- {}: Part::partd, as for an integer index (the index is not reported).
    parts x is f = case x of
      App h _ -> mkApp h . V.fromList <$> traverse f is
      _ -> Left (x, 0)
    -- An index beyond a machine integer is out of range, not wrapped.
    at x i = maybe (Left (x, i)) (first (const (x, i)) . part x) (toIntegralSized i)

-- | @Apply[f, expr, spec]@: replace the head of every part at the levels
-- given, by default level 0 only. Atoms have no head to replace.
applyRule :: Expr -> Maybe Expr
applyRule e = case args e of
  [f, x] -> Just (rebuild (inLevel (Level 0, Level 0)) (replaceHead f) x)
  [f, x, spec] -> (\ls -> rebuild (inLevel ls) (replaceHead f) x) <$> levelSpec spec
  _ -> Nothing
  where
    replaceHead f = \case
      App _ as -> mkApp f as
      y -> y

-- | @Map[f, expr, spec]@: wrap every part at the levels given in @f@, by
-- default level 1.
mapRule :: Expr -> Maybe Expr
mapRule e = case args e of
  [f, x] -> Just (rebuild (inLevel (Level 1, Level 1)) (wrap f) x)
  [f, x, spec] -> (\ls -> rebuild (inLevel ls) (wrap f) x) <$> levelSpec spec
  _ -> Nothing
  where
    wrap f y = mkApp f (V.singleton y)

-- | @Level[expr, spec]@: the parts at the levels given, depth first, each
-- before the expression containing it, heads excluded.
levelRule :: Expr -> Maybe Expr
levelRule e = case args e of
  [x, spec] | Just ls <- levelSpec spec -> Just (apply sList (levelParts (inLevel ls) x))
  _ -> Nothing

-- | 'rebuildM', pure.
rebuild :: (Integer -> Integer -> Bool) -> (Expr -> Expr) -> Expr -> Expr
rebuild keep f = runIdentity . rebuildM keep (Identity . f)

-- | @FreeQ[expr, form]@: whether no subexpression, heads included, matches
-- the form, nor a run of the arguments of one with a @Flat@ head: @a + b + c@
-- is not free of @a + c@, nor of @a + _@, as a rule for either applies in it
-- (§4.5.3).
freeQRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
freeQRule e = case args e of
  [x, form] -> do
    -- what a form with no pattern object matches but itself is a run
    flat <- case form of
      App (Sym h) _ -> isFlat <$> lookupAttributes h
      _ -> pure False
    free <- if isPatternFree form && not flat then pure (freeOf x form) else noneMatch form x
    pure (Just (bool sFalseE sTrueE free))
  _ -> pure Nothing
  where
    -- The form is read once, not once per subexpression.
    noneMatch form = go
      where
        rule = prepareRule form sTrueE
        go x = do
          here <- ruleApplies rule x
          if here
            then pure False
            else case x of
              App h as -> allM go (h : V.toList as)
              _ -> pure True
