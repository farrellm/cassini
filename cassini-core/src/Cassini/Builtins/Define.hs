{-# LANGUAGE PatternSynonyms #-}

-- | The shape every builtin module exports, and the helpers they share.
--
-- A builtin is a symbol's attributes and its native rules. Each module of
-- @Cassini.Builtins.*@ exports a list of 'Definition's, and
-- "Cassini.Builtins" assembles them into one kernel state, numbering the
-- implementations (§4.2: a rule holds a 'Cassini.Rules.BuiltinId', not a
-- function).
module Cassini.Builtins.Define
  ( Definition (..),
    NativeRule (..),
    define,
    down,
    up,
    own,
    sub,
    args,
    isList,
    listElements,
    message,
    sym,
    sNullE,
    sTrueE,
    sFalseE,
    sFailedE,
    truth,
    rational,
    Extended (..),
    extendedOf,
    extended,
    infinity,
    complexInfinity,
    stepCount,
    steppedFrom,
    settled,
    curried,
    PartSpec (..),
    partSpec,
    Bound (..),
    levelSpec,
    inLevel,
    levelParts,
    rebuildM,
  )
where

import Cassini.Attributes (Attribute)
import Cassini.Core.Expr (Expr, apply, exprArgs, mkApp, mkRational, pattern App, pattern Call, pattern Infinity, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (Symbol, sDirectedInfinity, sFalse, sList, sNull, sSettled, sTrue, systemSymbol)
import Cassini.Eval.Kernel (BuiltinFn (..), Kernel, emitMessage, evaluate)
import Cassini.Eval.Message (MessageTag (..))
import Cassini.Number (toRational')
import Cassini.Rules (ValueKind (..))
import Data.Vector qualified as V
import Effectful (Eff, (:>))

-- | One native rule: which table it goes in, and its implementation. A
-- native rule is never matched by pattern: its implementation decides, and
-- answers 'Nothing' when it does not apply.
data NativeRule = NativeRule
  { nrKind :: !ValueKind,
    nrFn :: !BuiltinFn
  }

-- | A builtin symbol: its attributes and its native rules, in order.
data Definition = Definition
  { defSymbol :: !Symbol,
    defAttributes :: ![Attribute],
    defRules :: ![NativeRule]
  }

-- | A @System`@ symbol with attributes and rules.
define :: Text -> [Attribute] -> [NativeRule] -> Definition
define name = Definition (systemSymbol name)

-- | A built-in downvalue.
down :: (forall es. (Kernel :> es) => Expr -> Eff es (Maybe Expr)) -> NativeRule
down f = NativeRule DownValue (BuiltinFn f)

-- | A built-in upvalue.
up :: (forall es. (Kernel :> es) => Expr -> Eff es (Maybe Expr)) -> NativeRule
up f = NativeRule UpValue (BuiltinFn f)

-- | A built-in own value.
own :: (forall es. (Kernel :> es) => Expr -> Eff es (Maybe Expr)) -> NativeRule
own f = NativeRule OwnValue (BuiltinFn f)

-- | A built-in subvalue.
sub :: (forall es. (Kernel :> es) => Expr -> Eff es (Maybe Expr)) -> NativeRule
sub f = NativeRule SubValue (BuiltinFn f)

-- | The arguments, as a list.
args :: Expr -> [Expr]
args = V.toList . exprArgs

-- | Emit @System`symbol::tag@.
message :: (Kernel :> es) => Text -> Text -> [Expr] -> Eff es ()
message s t = emitMessage (systemSymbol s) (MessageTag t)

-- | A @System`@ symbol as an expression.
sym :: Text -> Expr
sym = Sym . systemSymbol

-- | @Null@, @True@, @False@ and @$Failed@.
sNullE, sTrueE, sFalseE, sFailedE :: Expr
sNullE = Sym sNull
sTrueE = Sym sTrue
sFalseE = Sym sFalse
sFailedE = sym "$Failed"

-- | @True@ or @False@.
truth :: Bool -> Expr
truth b = if b then sTrueE else sFalseE

-- | A rational argument, if the expression is one.
rational :: Expr -> Maybe Rational
rational = \case
  Num n -> Just (toRational' n)
  _ -> Nothing

-- | A number on the extended real line: a rational, or @±Infinity@.
data Extended = NegInf | Finite !Rational | PosInf
  deriving stock (Eq, Ord)

-- | The expression as an extended real, if it is one.
extendedOf :: Expr -> Maybe Extended
extendedOf = \case
  Num n -> Just (Finite (toRational' n))
  Call d [Int_ 1] | d == sDirectedInfinity -> Just PosInf
  Call d [Int_ (-1)] | d == sDirectedInfinity -> Just NegInf
  _ -> Nothing

-- | An extended real as an expression.
extended :: Extended -> Expr
extended = \case
  NegInf -> infinity (-1)
  Finite r -> mkRational r
  PosInf -> infinity 1

-- | @DirectedInfinity[d]@.
infinity :: Integer -> Expr
infinity d = apply sDirectedInfinity [Int_ d]

-- | @ComplexInfinity@, as @DirectedInfinity[]@.
complexInfinity :: Expr
complexInfinity = apply sDirectedInfinity []

-- | The number of steps from @lo@ to @hi@ by @d@, @(hi - lo)/d@, evaluated:
-- @Range@ and the iterators step when it is a non-negative rational.
stepCount :: (Kernel :> es) => Expr -> Expr -> Expr -> Eff es Expr
stepCount lo hi d = evaluate (Times [Plus [hi, Times [Int_ (-1), lo]], Power d (Int_ (-1))])

-- | @lo + k·d@ for each @k@, each evaluated.
steppedFrom :: (Kernel :> es) => Expr -> Expr -> [Integer] -> Eff es [Expr]
steppedFrom lo d = traverse (\k -> evaluate (Plus [lo, Times [Int_ k, d]]))

-- | A result the builtin evaluated itself, and which the evaluator is not to
-- evaluate again: inside @Quiet@, @Check@ or @Catch@, out of their effect
-- (§4.13).
settled :: Expr -> Expr
settled v = mkApp (Sym sSettled) (V.singleton v)

-- | An operator form, @op[a₁, …][x₁, …]@: the call the builtin's operator
-- form stands for, by where its own arguments go among the later ones —
-- @Select[crit][list]@ is @Select[list, crit]@ (at 1), @Fold[f][x, list]@
-- is @Fold[f, x, list]@ (at 0), @MapAt[f, pos][expr]@ is
-- @MapAt[f, expr, pos]@ (split after 1). The arities say which shapes are
-- operator forms; any other is left alone.
curried :: ([Expr] -> [Expr] -> Maybe [Expr]) -> Expr -> Eff es (Maybe Expr)
curried place e = pure $ case e of
  App (App op as) xs -> mkApp op . V.fromList <$> place (V.toList as) (V.toList xs)
  _ -> Nothing

-- | One index of @Part@ or of a part assignment.
data PartSpec = Index !Integer | Indices ![Integer] | AllParts

-- | An index as a part specification, or the index itself when it is not one
-- (@Part::pkspec1@, @Set::pkspec1@).
partSpec :: Expr -> Either Expr PartSpec
partSpec = \case
  Int_ i -> Right (Index i)
  Sym a | a == sAll -> Right AllParts
  j@(Call l js)
    | l == sList -> maybeToRight j (Indices <$> traverse intIndex js)
  j -> Left j
  where
    intIndex = \case
      Int_ i -> Just i
      _ -> Nothing

sAll :: Symbol
sAll = systemSymbol "All"

-- | Whether the expression is a list.
isList :: Expr -> Bool
isList = \case
  App (Sym l) _ -> l == sList
  _ -> False

-- | A list's elements, or the expression alone if it is no list.
listElements :: Expr -> [Expr]
listElements = \case
  Call l xs | l == sList -> xs
  x -> [x]

-- | One bound of a level specification.
data Bound = Level !Integer | Infinite

-- | @n@ is @{1, n}@, @{n}@ is @{n, n}@, @Infinity@ is @{1, Infinity}@ and
-- @All@ is @{0, Infinity}@.
levelSpec :: Expr -> Maybe (Bound, Bound)
levelSpec spec = case spec of
  Call l ns | l == sList -> case ns of
    [n] -> (\b -> (b, b)) <$> bound n
    [m, n] -> (,) <$> bound m <*> bound n
    _ -> Nothing
  Sym a | a == sAll -> Just (Level 0, Infinite)
  _ -> (Level 1,) <$> bound spec
  where
    bound = \case
      Int_ n -> Just (Level n)
      Infinity -> Just Infinite
      _ -> Nothing

-- | Whether a part at level @p@ with depth @d@ is in the specification: a
-- non-negative bound compares the level, a negative bound @-k@ the depth.
inLevel :: (Bound, Bound) -> Integer -> Integer -> Bool
inLevel (lo, hi) p d = lower lo && upper hi
  where
    lower = \case
      Level m | m >= 0 -> p >= m
      Level m -> negate d >= m
      Infinite -> False
    upper = \case
      Level n | n >= 0 -> p <= n
      Level n -> negate d <= n
      Infinite -> True

-- | The parts selected by level and depth, depth first, each before the part
-- containing it, heads excluded.
levelParts :: (Integer -> Integer -> Bool) -> Expr -> [Expr]
levelParts keep = fst . go 0
  where
    go p x =
      let below = map (go (p + 1)) (V.toList (exprArgs x))
          d = 1 + foldl' (\acc (_, k) -> max acc k) 0 below
       in (concatMap fst below <> [x | keep p d], d)

-- | Rebuild bottom up, applying @f@ to every part the predicate selects by
-- its level and its depth (WL's @Depth@: 1 for an atom, one more than the
-- deepest argument, heads excluded), both taken in the original expression.
rebuildM :: (Monad m) => (Integer -> Integer -> Bool) -> (Expr -> m Expr) -> Expr -> m Expr
rebuildM keep f = fmap fst . go 0
  where
    go p x = case x of
      App h as -> do
        below <- V.mapM (go (p + 1)) as
        let d = 1 + V.foldl' (\acc (_, k) -> max acc k) 0 below
            x' = mkApp h (V.map fst below)
        (,d) <$> (if keep p d then f x' else pure x')
      _ -> (,1) <$> (if keep p 1 then f x else pure x)
