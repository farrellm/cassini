{-# LANGUAGE OverloadedLabels #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Registry assembly: one 'KernelState' with every builtin installed
-- (DESIGN.md §2.2).
--
-- Each builtin module exports 'Definition's. 'install' gives every native
-- rule an id, puts the implementation in the state's builtin table and a
-- 'Native' rule on the symbol's table (§4.2), and sets the symbol's
-- attributes. The registry also defines the attribute-only symbols the
-- evaluator itself relies on: @Hold@ and its relatives, @Sequence@,
-- @Unevaluated@, the pattern heads, and the Boolean constants. @Function@,
-- which the evaluator consults for a head's attributes (§4.4), is
-- "Cassini.Builtins.Control"'s, with its application rule.
module Cassini.Builtins
  ( standardState,
    resolveName,
    definitions,
    install,
    systemNames,
  )
where

import Cassini.Attributes (Attribute (..), attributeName, attributeSet)
import Cassini.Builtins.Arithmetic qualified as Arithmetic
import Cassini.Builtins.Assign qualified as Assign
import Cassini.Builtins.Calculus qualified as Calculus
import Cassini.Builtins.Control qualified as Control
import Cassini.Builtins.Define (Definition (..), NativeRule (..), args, define, down, message)
import Cassini.Builtins.Elementary qualified as Elementary
import Cassini.Builtins.Factor qualified as Factor
import Cassini.Builtins.Integer qualified as Integer
import Cassini.Builtins.List qualified as List
import Cassini.Builtins.Logic qualified as Logic
import Cassini.Builtins.Message qualified as Message
import Cassini.Builtins.Pattern qualified as Pattern
import Cassini.Builtins.Polynomial qualified as Polynomial
import Cassini.Builtins.Polynomial.Groebner qualified as Groebner
import Cassini.Builtins.Session qualified as Session
import Cassini.Builtins.Simplify qualified as Simplify
import Cassini.Builtins.Structural qualified as Structural
import Cassini.Core.Expr (apply, mkRational, pattern Int_, pattern Str, pattern Sym)
import Cassini.Core.Symbol (Symbol, globalSymbol, parseName, sBlankNullSequence, sDivide, sSequence, symName, systemSymbol)
import Cassini.Eval.Kernel (KernelState (..), emptyState, symbolEntry)
import Cassini.Integrate.Rules qualified as IntegrateRules
import Cassini.Rules (BuiltinId (..), Origin (..), RuleBody (..), SymbolInfo (..), ValueKind (..), insertRule, mkRule, rulesAt)
import Data.HashSet qualified as HashSet
import Data.IntMap.Strict qualified as IntMap
import Optics.Core ((%), (%~))

-- | Every builtin, installed into an empty state, with the tier-1
-- integration rules and their vocabulary ("Cassini.Integrate.Rules"), which
-- are not @System`@ symbols and so not 'definitions'. Each session, script
-- and corpus case starts from this.
standardState :: KernelState
standardState = IntegrateRules.loadRules resolveName (install (definitions <> Calculus.tier1Definitions) emptyState)

-- | Every builtin definition, in installation order.
definitions :: [Definition]
definitions =
  kernel
    <> attributeSymbols
    <> Arithmetic.definitions
    <> Structural.definitions
    <> Pattern.definitions
    <> Assign.definitions
    <> Control.definitions
    <> Message.definitions
    <> Logic.definitions
    <> Integer.definitions
    <> List.definitions
    <> Calculus.definitions
    <> Elementary.definitions
    <> Simplify.definitions
    <> Polynomial.definitions
    <> Factor.definitions
    <> Groebner.definitions
    <> Session.definitions

-- | The attribute names as @System`@ symbols, so that the @Flat@ a user
-- writes is the @Flat@ that @Attributes@ returns.
attributeSymbols :: [Definition]
attributeSymbols = [define (attributeName a) [Protected] [] | a <- universe]

-- | The symbols the evaluator and the matcher give meaning to. They have
-- attributes and, for @Evaluate@, one rule; the meaning is in the steps of
-- §4.4 and in "Cassini.Pattern", keyed on the attributes, never on the name
-- (§4.4: no step may branch on @Hold@).
kernel :: [Definition]
kernel =
  [ define "List" [Locked, Protected] [],
    define "Hold" [HoldAll, Protected] [],
    define "HoldForm" [HoldAll, Protected] [],
    define "HoldComplete" [HoldAllComplete, Protected] [],
    define "HoldPattern" [HoldAll, Protected] [],
    define "Unevaluated" [HoldAllComplete, Protected] [],
    define "Sequence" [Protected] [],
    define "Evaluate" [Protected] [down evaluateRule],
    define "Rule" [Protected, SequenceHold] [],
    define "RuleDelayed" [HoldRest, Protected, SequenceHold] [],
    define "Blank" [Protected] [],
    define "BlankSequence" [Protected] [],
    define "BlankNullSequence" [Protected] [],
    define "Pattern" [HoldFirst, Protected] [],
    define "Condition" [HoldAll, Protected] [],
    define "PatternTest" [HoldRest, Protected] [],
    define "Alternatives" [Protected] [],
    define "Except" [Protected] [],
    define "Verbatim" [Protected] [],
    define "Optional" [Protected] [],
    define "Repeated" [Protected] [],
    define "RepeatedNull" [Protected] [],
    -- The heads of the atoms, which Head returns and FullForm reads
    -- (Rational[1, 2] is a number).
    define "Integer" [Protected] [],
    define "Rational" [Protected] [down rationalRule],
    define "String" [Protected] [],
    define "Symbol" [Locked, Protected] [down symbolRule],
    define "True" [Locked, Protected] [],
    define "False" [Locked, Protected] [],
    define "Null" [Locked, Protected] []
  ]
  where
    -- Rational[p, q] of integers is the number p/q, reduced, as in WL
    -- 15.0.1: Rational[2, 4] is 1/2 and Rational[4, 2] is 2. The parser
    -- reads a literal one so; this is for one built by evaluation, such as
    -- Apply[Rational, {1, 2}] or a rule rebuilding the Rational[n, d] it
    -- matched a fraction as (D37). Over zero it is Divide's answer.
    rationalRule e = pure $ case args e of
      [Int_ p, Int_ q]
        | q == 0 -> Just (apply sDivide [Int_ p, Int_ q])
        | otherwise -> Just (mkRational (fromInteger p / fromInteger q))
      _ -> Nothing
    -- Evaluate[x] is x; with several arguments, their Sequence.
    evaluateRule e = pure $ case args e of
      [x] -> Just x
      xs -> Just (apply sSequence xs)
    -- Symbol["name"] is the symbol, resolved as the front end resolves
    -- a name (wolfram/Symbol/BasicExamples/1); a context may be given. A
    -- string that is not a name stays, with Symbol::symname
    -- (wolfram/Symbol/PossibleIssues/1).
    symbolRule e = case args e of
      [Str t] -> case parseName resolveName t of
        Just s -> pure (Just (Sym s))
        Nothing -> Nothing <$ message "Symbol" "symname" [Str t]
      _ -> pure Nothing

-- | A name without a context is @System`@ if the registry defines it, else
-- @Global`@: how the front end resolves a bare name, and @Symbol["…"]@ too.
resolveName :: Text -> Symbol
resolveName n
  | HashSet.member n systemNames = systemSymbol n
  | otherwise = globalSymbol n

-- | Install definitions: attributes are added, and each native rule gets the
-- next id. A native rule's left-hand side is never matched (its
-- implementation decides), so it records only where the rule lives:
-- @s[___]@, or @s@ for an own value.
install :: [Definition] -> KernelState -> KernelState
install defs s0 = foldl' installOne s0 defs
  where
    installOne st d =
      foldl' (installRule d) (st & symbolEntry d.defSymbol % #siAttributes %~ (<> attributeSet d.defAttributes)) d.defRules
    installRule d st r =
      let i = IntMap.size st.ksBuiltins
          lhs = case r.nrKind of
            OwnValue -> Sym d.defSymbol
            _ -> apply d.defSymbol [apply sBlankNullSequence []]
          rule = mkRule Builtin lhs (Native (BuiltinId i))
       in st
            & #ksBuiltins %~ IntMap.insert i r.nrFn
            & symbolEntry d.defSymbol % rulesAt r.nrKind %~ insertRule rule

-- | The names of the @System`@ symbols the registry defines: what the
-- FullForm reader resolves to @System`@, and what the corpus scope rule
-- counts as implemented (§7.8).
systemNames :: HashSet Text
systemNames = HashSet.fromList [d.defSymbol.symName | d <- definitions]
