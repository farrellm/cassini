{-# LANGUAGE PatternSynonyms #-}

-- | @TrigExpand@, @TrigReduce@ and @Simplify@ (DESIGN.md §4.12): each a thin
-- wrapper over one procedure of "Cassini.Simplify.Trig".
--
-- @Simplify@ is Cohen's @Simplify_trig@, one fixed strategy, not WL's
-- search under a complexity measure (D17). A denominator that contracts to
-- 0 is mapped as @1/0@ and @0/0@ are (§4.7). The internal
-- @Cassini`TrigZero@ is the head @isZero@'s layer 3′ evaluates (§5.6):
-- 'zeroByAtoms', then the same procedure as @Simplify@, under a protected
-- name a user's definition on @Simplify@ does not reach.
module Cassini.Builtins.Simplify (definitions) where

import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition (..), args, define, down)
import Cassini.Builtins.Held (overList, unary)
import Cassini.Core.Expr (Expr, pattern Int_, pattern Sym)
import Cassini.Core.Symbol (systemSymbol)
import Cassini.Eval.Kernel (Kernel)
import Cassini.Simplify.Trig (contractTrig, expandTrig, simplifyTrig, trigSubstitute, zeroByAtoms)
import Cassini.Zero (sTrigZero)
import Effectful (Eff, (:>))

-- | The three builtins. Each threads over a list, as WL's do without being
-- @Listable@ (their attributes are @{Protected}@ in WL 15.0.1):
-- @Simplify[{1/(1 - Sin[x]) + 1/(1 + Sin[x])}]@ simplifies the element as it
-- would alone, where Cohen's rationalization would stop at the list.
definitions :: [Definition]
definitions =
  [ define "TrigExpand" [Protected] [down (overList (unary expandTrig))],
    define "TrigReduce" [Protected] [down (overList (unary (trigSubstitute >=> contractTrig)))],
    define "Simplify" [Protected] [down (overList (unary simplifyTrig))],
    Definition sTrigZero [Protected] [down trigZero]
  ]

-- | @TrigZero[e]@: 0 when 'zeroByAtoms' proves it, and else
-- @Simplify_trig@'s value; @TrigZero[e, False]@, for an expression whose
-- expansion is past layer 3′'s budget, only the first.
trigZero :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
trigZero e = case args e of
  [x] | zeroByAtoms x -> pure (Just (Int_ 0))
  [_] -> unary simplifyTrig e
  [x, Sym f] | f == systemSymbol "False" -> pure (if zeroByAtoms x then Just (Int_ 0) else Nothing)
  _ -> pure Nothing
