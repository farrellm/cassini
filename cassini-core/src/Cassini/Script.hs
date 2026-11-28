{-# LANGUAGE PatternSynonyms #-}

-- | Script mode: FullForm in, FullForm out (DESIGN.md §4.10, §7.4). The
-- interactive loop arrives with milestone 1c, as @Cassini.REPL@ in the
-- @cassini-repl@ package; this module stays here because the test suites,
-- the oracle, the corpus and the benchmarks all run scripts.
--
-- A script is one FullForm input per line, evaluated in order in one fresh
-- kernel. Blank lines, and lines that are one WL comment @(* … *)@, are not
-- inputs and are not numbered: a case can cite its source. For each input @k@ the output is a line
-- @Out[k]: <FullForm>@, or @Out[k]: -@ when the result is @Null@ (WL prints
-- nothing), followed by one @Message[k]: symbol::tag@ line per message, in
-- the order emitted, then one @Print[k]: List[…]@ line per @Print@, its
-- arguments as a list (§4.7). This is the Wolfram documentation corpus's format
-- (§7.9), so its cases and the regression corpus run through the same
-- function, and messages compare by name, never by text. Each input is
-- recorded in the session's history as it would be interactively, so @%@
-- (@Out[]@) is the previous output.
module Cassini.Script
  ( runScript,
    runScriptWith,
    traceScript,
    evaluateInput,
    resolveName,
  )
where

import Cassini.Builtins (resolveName, standardState)
import Cassini.Builtins.Session (recordLine)
import Cassini.Core.Expr (Expr, apply, pattern Call, pattern Sym)
import Cassini.Core.Symbol (sCompoundExpression, sList, sNull)
import Cassini.Eval (evaluateTop, runEvalIO)
import Cassini.Eval.Kernel (EvalConfig (..), Kernel, KernelState (..), TraceEntry (..), Unwind (..), defaultConfig, resetMessageCounts)
import Cassini.Eval.Message (Emitted (..), emittedMessage, messageName)
import Cassini.Syntax.FullForm (fullForm, parseFullForm)
import Data.List (unsnoc)
import Data.Text qualified as T
import Effectful (Eff, runEff, (:>))

-- | Run a script against the standard builtins.
runScript :: Text -> IO Text
runScript = runScriptWith defaultConfig standardState

-- | Run a script and record, before each input's output, the steps of the
-- evaluation sequence (§7.4's golden traces): @Trace[k]: <step>: <FullForm>@,
-- indented by evaluation depth.
traceScript :: Text -> IO Text
traceScript = runScriptWith defaultConfig {trace = True} standardState

-- | Run a script from a given state, under a given configuration.
runScriptWith :: EvalConfig -> KernelState -> Text -> IO Text
runScriptWith cfg st src = do
  ref <- newIORef st
  outs <- forM (zip [1 :: Int ..] (filter isInput (lines src))) $ \(k, line) ->
    case parseFullForm resolveName line of
      Left _ -> pure [label "Out" k <> "$Failed", label "Message" k <> "Syntax::sntx"]
      Right e -> do
        r <- runEff (runEvalIO cfg ref (evaluateInput (toInteger k) e))
        after <- readIORef ref
        writeIORef ref after {ksMessages = mempty, ksTrace = mempty}
        let traced = [label "Trace" k <> T.replicate (2 * (t.teDepth - 1)) " " <> t.teStep <> ": " <> fullForm t.teExpr | t <- toList after.ksTrace]
            out = label "Out" k <> either (const "$Aborted") showResult (unwound r)
            msgs = [label "Message" k <> messageName m | m <- mapMaybe emittedMessage (toList after.ksMessages)]
            printed = [label "Print" k <> fullForm (apply sList xs) | EmittedOutput xs <- toList after.ksMessages]
        pure (traced <> [out] <> msgs <> printed)
  pure (unlines (concat outs))
  where
    isInput line =
      let t = T.strip line
       in not (T.null t || ("(*" `T.isPrefixOf` t && "*)" `T.isSuffixOf` t))
    label :: Text -> Int -> Text
    label name k = name <> "[" <> show k <> "]: "
    showResult = \case
      Sym s | s == sNull -> "-"
      x -> fullForm x
    -- The top-level entry converts every unwind but an abort (§4.13).
    unwound :: Either Unwind Expr -> Either () Expr
    unwound = first (const ())

-- | Evaluate input @k@ at the top level and record it in the session's
-- history ("Cassini.Builtins.Session"). An input that ends in @;@,
-- @CompoundExpression[…, Null]@, gives @Null@, so the front end shows
-- nothing, but @Out[k]@ is the value of what precedes the semicolon, as in
-- WL: after @n = 2^200;@, @%@ is @2^200@
-- (@wolfram/CompoundExpression/BasicExamples/3@).
--
-- The input starts its own count for @General::stop@ (§4.7) before it is
-- evaluated, so that an input that aborts before it is recorded leaves the
-- next one a fresh count.
evaluateInput :: (Kernel :> es) => Integer -> Expr -> Eff es Expr
evaluateInput k e =
  resetMessageCounts >> case e of
    Call c as
      | c == sCompoundExpression,
        Just (before@(_ : _), Sym n) <- unsnoc as,
        n == sNull -> do
          v <- evaluateTop (apply sCompoundExpression before)
          Sym sNull <$ recordLine k e v
    _ -> evaluateTop e >>= \v -> v <$ recordLine k e v
