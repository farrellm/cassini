-- | @cassini-oracle@: differential testing against Mathics3 and SymPy
-- (DESIGN.md §7.5).
--
-- Runs each script in @oracle/cases/@, and each regression case in
-- @test/regress/@, through Cassini's 'runScript' and through Mathics3
-- (@oracle/mathics_eval.py@); and each script in @oracle/sympy/@, whose
-- inputs are polynomial builtins, through Cassini and SymPy
-- (@oracle/sympy_eval.py@); and, when @CASSINI_SINGULAR@ names a Singular
-- executable, @oracle/sympy/groebner.in@ again, with each @GroebnerBasis@
-- computed by Singular (@sympy_eval.py --singular@). It compares them input
-- by input:
--
-- * outputs agree if they are structurally equal up to @Orderless@ order,
--   or if Cassini evaluates @Equal@ of them to @True@, which is
--   'Cassini.Zero.isZero' of their difference (semantic comparison, §5.6);
-- * if their difference evaluates to a nonzero number, they disagree;
-- * anything else is inconclusive, reported for a person to read and never
--   a failure (§7.5: a suite that cries wolf gets turned off);
-- * messages agree if their names agree as sorted lists; SymPy has none,
--   so its runs compare outputs alone;
-- * an input on which the other system itself fails (a Python exception,
--   or more than the Mathics3 driver's 30 seconds) is inconclusive.
--
-- A disagreement listed in @oracle/divergences.txt@ (@case k reason@) is
-- reported as a divergence. Any other disagreement fails the suite.
--
-- Each side skips, passing, when its interpreter is unset or lacks the
-- system: @CASSINI_MATHICS_PYTHON@ for Mathics3, and @CASSINI_SYMPY_PYTHON@,
-- or else the Mathics3 interpreter, for SymPy. So the suite never breaks a
-- clean checkout.
module Main (main) where

import Cassini.Script (resolveName, runScript)
import Cassini.Syntax.FullForm (fullForm, parseFullForm)
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Text qualified as T
import System.Directory (doesFileExist, listDirectory)
import System.Exit (ExitCode (ExitSuccess))
import System.FilePath (takeBaseName, takeExtension, (</>))
import System.Process (readProcessWithExitCode)
import Test.Script (Entries, entries, equalInCassini, leftAsArgument, sameOutput, scriptInputs)

data Verdict = Agree | Disagree !Text | Inconclusive !Text

main :: IO ()
main = do
  mathicsPython <- lookupEnv "CASSINI_MATHICS_PYTHON"
  sympyPython <- (<|> mathicsPython) <$> lookupEnv "CASSINI_SYMPY_PYTHON"
  withMathics <- available "mathics" mathicsPython
  withSympy <- available "sympy" sympyPython
  when (isNothing withMathics && isNothing withSympy) $
    putTextLn "cassini-oracle: neither Mathics3 nor SymPy is available; skipping (DESIGN.md §7.5)"
  whitelist <- divergences "oracle/divergences.txt"
  mathicsResults <- case withMathics of
    Nothing -> pure []
    Just python -> do
      cases <- (<>) <$> scripts "oracle/cases" <*> scripts "test/regress"
      against True cases (mathics python)
  sympyResults <- case withSympy of
    Nothing -> pure []
    Just python -> do
      cases <- scripts "oracle/sympy"
      prefixed "sympy/" <$> against False cases (external python ["oracle/sympy_eval.py"])
  singular <- lookupEnv "CASSINI_SINGULAR"
  singularResults <- case (withSympy, singular) of
    (Just python, Just path) ->
      prefixed "singular/"
        <$> against False [("groebner", "oracle/sympy/groebner.in")] (external python ["oracle/sympy_eval.py", "--singular", path])
    (_, Just _) -> [] <$ putTextLn "cassini-oracle: Singular's side needs SymPy's interpreter; skipping it"
    (_, Nothing) -> [] <$ putTextLn "cassini-oracle: CASSINI_SINGULAR is unset; skipping Singular"
  unless (isNothing withMathics && isNothing withSympy) $
    report whitelist (mathicsResults <> sympyResults <> singularResults)
  where
    prefixed p = map (\(n, k, v) -> (p <> n, k, v))
    available name = \case
      Nothing -> pure Nothing
      Just python -> do
        (code, _, _) <- readProcessWithExitCode python ["-I", "-c", "import " <> name] ""
        if code == ExitSuccess
          then pure (Just python)
          else Nothing <$ putTextLn ("cassini-oracle: no " <> toText name <> " in " <> toText python <> "; skipping it")

-- | Each case's verdicts against another system.
against :: Bool -> [(Text, FilePath)] -> (Text -> IO String) -> IO [(Text, Int, Verdict)]
against messages cases other =
  fmap concat . forM cases $ \(name, file) -> do
    src <- decodeUtf8 <$> readFileBS file
    -- A case that needs a test-only builtin (Test`up) has no twin elsewhere.
    if "Test`" `T.isInfixOf` src
      then pure []
      else do
        ours <- entries <$> runScript src
        theirs <- entries . toText <$> other src
        -- Only SymPy's run checks for an argument left unchanged: its inputs
        -- are all rewriting builtins, and its answer is the rewrite. A
        -- Mathics3 run compares the regression cases, where a builtin left
        -- unevaluated or a no-op is often WL's own answer (§7.5).
        verdicts <- compareRuns messages (if messages then [] else scriptInputs src) ours theirs
        pure [(name, k, v) | (k, v) <- verdicts]

-- | Print the verdicts and fail on an unlisted disagreement.
report :: Map (Text, Int) Text -> [(Text, Int, Verdict)] -> IO ()
report whitelist results = do
  -- A listed input is a divergence whether the comparison disagreed or
  -- could not decide.
  let listed (n, k, _) = Map.member (n, k) whitelist
      (whitelisted, failures) = partition listed [(n, k, why) | (n, k, Disagree why) <- results]
      (whitelisted', inconclusive) = partition listed [(n, k, why) | (n, k, Inconclusive why) <- results]
  for_ inconclusive $ \(n, k, why) -> putTextLn ("inconclusive " <> n <> " [" <> show k <> "]: " <> why)
  for_ (whitelisted <> whitelisted') $ \(n, k, why) ->
    putTextLn ("divergence   " <> n <> " [" <> show k <> "] (" <> Map.findWithDefault "" (n, k) whitelist <> "): " <> why)
  for_ failures $ \(n, k, why) -> putTextLn ("DISAGREE     " <> n <> " [" <> show k <> "]: " <> why)
  putTextLn
    ( "oracle: "
        <> show (length results)
        <> " inputs, "
        <> show (length [() | (_, _, Agree) <- results])
        <> " agree, "
        <> show (length whitelisted + length whitelisted')
        <> " divergences, "
        <> show (length inconclusive)
        <> " inconclusive, "
        <> show (length failures)
        <> " disagree"
    )
  unless (null failures) exitFailure

-- | The @.in@ scripts of a directory, by name.
scripts :: FilePath -> IO [(Text, FilePath)]
scripts dir = do
  files <- sort . filter ((== ".in") . takeExtension) <$> listDirectory dir
  pure [(toText (takeBaseName f), dir </> f) | f <- files]

-- | @case k reason@ lines; @#@ starts a comment.
divergences :: FilePath -> IO (Map (Text, Int) Text)
divergences f = do
  present <- doesFileExist f
  if not present
    then pure mempty
    else do
      ls <- lines . decodeUtf8 <$> readFileBS f
      pure $
        Map.fromList
          [ ((n, k), unwords reason)
          | l <- ls,
            not ("#" `T.isPrefixOf` l),
            n : kt : reason <- [words l],
            Just k <- [readMaybe (toString kt)]
          ]

-- | Run a script in Mathics3.
mathics :: FilePath -> Text -> IO String
mathics python = external python ["oracle/mathics_eval.py"]

-- | Run a script through a driver, given with its arguments, under an
-- interpreter.
external :: FilePath -> [String] -> Text -> IO String
external python driverArgs src = do
  (_, out, err) <- readProcessWithExitCode python ("-I" : driverArgs) (toString src)
  pure (if null out then err else out)

-- | One verdict per input.
compareRuns :: Bool -> [Text] -> Entries -> Entries -> IO [(Int, Verdict)]
compareRuns messages inputs ours theirs = forM ks $ \k -> do
  let o = Map.lookup (k, "Out") ours
      t = Map.lookup (k, "Out") theirs
      om = sort (Map.findWithDefault [] (k, "Message") ours)
      tm = sort (Map.findWithDefault [] (k, "Message") theirs)
  out <- case (o, t) of
    (_, Just [b]) | "?" `T.isPrefixOf` b -> pure (Inconclusive ("the other system failed: " <> T.drop 1 b))
    (Just [a], Just [b])
      | sameOutput b a -> pure Agree
      | otherwise -> semantic (inputs !!? (k - 1)) a b
    _ -> pure (Disagree ("output missing: ours " <> show o <> ", theirs " <> show t))
  pure . (k,) $ case out of
    Agree
      | not messages || om == tm -> Agree
      | otherwise -> Disagree ("messages: ours " <> show om <> ", theirs " <> show tm)
    v -> v
  where
    ks = ordNub (map fst (Map.keys ours <> Map.keys theirs))

-- | Compare in Cassini: @Equal@ of the two is @True@, which is §5.6's
-- 'Cassini.Zero.isZero' of their difference, agrees; a difference that
-- evaluates to a nonzero number disagrees; anything else, including either
-- side unreadable, is inconclusive.
--
-- Given the input, equal outputs disagree where ours is the input's
-- argument unchanged and theirs is not: @Cancel@, @Together@ and
-- @FactorSquareFree@ rewrite into an equal expression, so one that did
-- nothing is equal to the other system's answer whatever it should have
-- done.
semantic :: Maybe Text -> Text -> Text -> IO Verdict
semantic input ours theirs = case (parse ours, parse theirs) of
  (Just a, Just b) -> do
    equal <- equalInCassini (fullForm a) (fullForm b)
    if equal
      then unchanged
      else do
        -- the difference is evaluated only when Equal did not settle it
        out <- entries <$> runScript ("Plus[" <> fullForm a <> ", Times[-1, " <> fullForm b <> "]]")
        case Map.lookup (1, "Out") out of
          Just ["0"] -> unchanged
          Just [d] | isNumber d -> pure (Disagree (ours <> " /= " <> theirs))
          _ -> pure (Inconclusive (ours <> " vs " <> theirs))
  _ -> pure (Inconclusive (ours <> " vs " <> theirs))
  where
    unchanged = case input of
      Just i ->
        leftAsArgument i ours >>= \case
          True ->
            leftAsArgument i theirs <&> \case
              True -> Agree
              False -> Disagree ("ours is the input's argument unchanged: " <> ours <> ", theirs " <> theirs)
          False -> pure Agree
      Nothing -> pure Agree
    parse t = rightToMaybe (parseFullForm resolveName t)
    isNumber d = T.all (\c -> c == '-' || c `elem` ['0' .. '9']) d || "Rational[" `T.isPrefixOf` d
