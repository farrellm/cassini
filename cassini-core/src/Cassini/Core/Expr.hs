{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | The 'Expr' API: smart constructors, pattern synonyms and accessors
-- (DESIGN.md §3.3). The representation is in "Cassini.Core.Expr.Internal" and
-- is not exported past @Cassini.Core.*@.
--
-- Match with the synonyms, which are @COMPLETE@:
--
-- > case e of
-- >   Num n -> ...
-- >   Str t -> ...
-- >   Sym s -> ...
-- >   App h args -> ...
--
-- and build through them or the @mk*@ functions, which compute the hash and
-- consult the intern table. That is the point: the interning decision (§3.4)
-- lives in one place, "Cassini.Core.Expr.Internal"'s @mkNode@, which these
-- constructors and the folds' 'Data.Functor.Foldable.embed' share.
module Cassini.Core.Expr
  ( Expr,
    pattern Num,
    pattern Str,
    pattern Sym,
    pattern App,
    pattern Call,
    pattern Int_,
    pattern Rat_,
    pattern Infinity,
    mkNumber,
    mkRational,
    mkTimes,
    mkPlus,
    mkString,
    mkSymbol,
    mkApp,
    apply,
    exprHead,
    exprArgs,
    exprArity,
    symbolOf,
    infinityBearing,
  )
where

import Cassini.Core.Expr.Internal (Expr (exprFlags, exprShape), Shape (..), infinityBearingBit, mkNode)
import Cassini.Core.Symbol (Symbol, sDirectedInfinity, sInteger, sPlus, sRational, sString, sSymbol, sTimes)
import Cassini.Number (Number (NInt, NRat), fromRational')
import Data.Bits (testBit)
import Data.Vector qualified as V

-- | A number.
pattern Num :: Number -> Expr
pattern Num n <- (exprShape -> SNumber n)
  where
    Num n = mkNumber n

-- | A string.
pattern Str :: Text -> Expr
pattern Str t <- (exprShape -> SString t)
  where
    Str t = mkString t

-- | A symbol.
pattern Sym :: Symbol -> Expr
pattern Sym s <- (exprShape -> SSymbol s)
  where
    Sym s = mkSymbol s

-- | An application: head and arguments.
pattern App :: Expr -> V.Vector Expr -> Expr
pattern App h as <- (exprShape -> SApp h as)
  where
    App h as = mkApp h as

{-# COMPLETE Num, Str, Sym, App #-}

-- | An application whose head is a symbol, its arguments as a list: the
-- shape of most of the language's forms, matched as
-- @Call c [p, test] | c == sCondition@. Use 'App' where the arguments are
-- wanted as a vector.
--
-- Not on a per-node path of the evaluator or the matcher: a pattern is
-- matched before its guard, so @Call c [p, test]@ converts the arguments of
-- every symbol-headed node to a list before it tests the head. There, test
-- the head first: @App (Sym c) as | c == sCondition, [p, test] <- V.toList as@.
pattern Call :: Symbol -> [Expr] -> Expr
pattern Call f xs <- App (Sym f) (V.toList -> xs)
  where
    Call f xs = apply f xs
{-# INLINE Call #-}

-- | @DirectedInfinity[1]@, which @Infinity@ evaluates to.
pattern Infinity :: Expr
pattern Infinity <- Call ((== sDirectedInfinity) -> True) [Int_ 1]
  where
    Infinity = apply sDirectedInfinity [Int_ 1]
{-# INLINE Infinity #-}

-- | An integer.
pattern Int_ :: Integer -> Expr
pattern Int_ i <- (exprShape -> SNumber (NInt i))
  where
    Int_ i = mkNumber (NInt i)

-- | A fraction that is not an integer. Match-only: build fractions with
-- 'mkNumber' and 'Cassini.Number.fromRational'', which normalizes.
pattern Rat_ :: Rational -> Expr
pattern Rat_ r <- (exprShape -> SNumber (NRat r))

-- | A number node. Normalizes, so a raw @NRat (4 % 2)@ is the integer node
-- and derived 'Eq' on 'Number' stays value equality inside every 'Expr'.
mkNumber :: Number -> Expr
mkNumber = mkNode . SNumber

-- | A string node.
mkString :: Text -> Expr
mkString = mkNode . SString

-- | A symbol node.
mkSymbol :: Symbol -> Expr
mkSymbol = mkNode . SSymbol

-- | An application node.
mkApp :: Expr -> V.Vector Expr -> Expr
mkApp h as = mkNode (SApp h as)

-- | @apply f xs@ is @f[xs]@ with a symbol head.
apply :: Symbol -> [Expr] -> Expr
apply f xs = mkApp (mkSymbol f) (V.fromList xs)

-- | The head, as WL's @Head@ gives it: an application's head, or for an atom
-- the symbol naming its type (@Integer@, @Rational@, @String@, @Symbol@).
exprHead :: Expr -> Expr
exprHead = \case
  Int_ _ -> mkSymbol sInteger
  Num _ -> mkSymbol sRational
  Str _ -> mkSymbol sString
  Sym _ -> mkSymbol sSymbol
  App h _ -> h

-- | An application's arguments; empty for an atom.
exprArgs :: Expr -> V.Vector Expr
exprArgs = \case
  App _ as -> as
  _ -> V.empty

-- | The number of arguments; 0 for an atom.
exprArity :: Expr -> Int
exprArity = V.length . exprArgs

-- | The symbol, if the expression is one.
symbolOf :: Expr -> Maybe Symbol
symbolOf = \case
  Sym s -> Just s
  _ -> Nothing

-- | A rational as a number, normalized: an integral value is an integer.
mkRational :: Rational -> Expr
mkRational = mkNumber . fromRational'

-- | A product built as it stands, not simplified: 1 for no factors, the
-- factor itself for one, and @Times@ otherwise. For factors already in
-- the order and form a product of them needs.
mkTimes :: [Expr] -> Expr
mkTimes = \case
  [] -> Int_ 1
  [f] -> f
  fs -> apply sTimes fs

-- | A sum built as it stands, as 'mkTimes': 0 for no terms, the term itself
-- for one, and @Plus@ otherwise.
mkPlus :: [Expr] -> Expr
mkPlus = \case
  [] -> Int_ 0
  [t] -> t
  ts -> apply sPlus ts

-- | Whether an expression is infinity-bearing (§4.15): @DirectedInfinity[…]@
-- itself, a sum with an infinity-bearing term, a product with an
-- infinity-bearing factor, or a power of an infinity-bearing base to a
-- positive rational. Cached on the node, so O(1).
infinityBearing :: Expr -> Bool
infinityBearing e = testBit e.exprFlags infinityBearingBit
{-# INLINE infinityBearing #-}
