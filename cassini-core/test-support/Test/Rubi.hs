{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE PatternSynonyms #-}

-- | The Rubi test suite (DESIGN.md §7.8): reading its problems, and judging
-- Cassini's answer to one by @D ∘ ∫ ≡ id@. Shared by @cassini-test@, which
-- reads the vendored independent suites' rational integrands (milestone
-- 3b), @cassini-slow@, which runs the tier-1 problem list (milestone 3c), and
-- @cassini-corpus@, which runs the whole suite under its ratchet.
--
-- A problem is one line of a file, @{integrand, x, steps, answer}@, once the
-- file's comments are removed, so a problem commented out upstream is not
-- read and takes no index. Its ID is @rubi/@, the folder path upstream, the
-- file without its @.m@ and its index counted from 1, each space written as
-- @_@: @rubi/4_Trig_functions/4.1_Sine/4.1.1.1_(a+b_sin)^n/12@.
module Test.Rubi
  ( Problem (..),
    suiteFiles,
    readProblems,
    readSuite,
    problemLines,
    parseProblem,
    inScope,
    Outcome (..),
    outcomeName,
    judge,
  )
where

import Cassini.Builtins (standardState)
import Cassini.Builtins.Calculus (rationalIntegral)
import Cassini.Core.Expr (Expr, apply, pattern App, pattern Call, pattern Int_, pattern Plus, pattern Sym, pattern Times)
import Cassini.Core.Symbol (Symbol (..), sList, systemSymbol)
import Cassini.Eval (evaluateTop, runEvalPure)
import Cassini.Eval.Kernel (defaultConfig)
import Cassini.Script (resolveName)
import Cassini.Structure (freeOf)
import Cassini.Syntax.Parser (parseExpr)
import Cassini.Zero (isZero)
import Data.Char (isUpper)
import Data.Text qualified as T
import Data.Vector qualified as V
import Effectful (runPureEff)
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath (dropExtension, takeExtension, (</>))
import Test.Integrate (differentiatesBackExactly, rationalOf)

-- | One problem.
data Problem = Problem
  { probId :: !Text,
    -- | The top folder upstream, as in the ID: @4_Trig_functions@.
    probFolder :: !Text,
    -- | The problem's line, @{integrand, x, steps, answer}@.
    probLine :: !Text
  }

-- | Every file of the suite, as (where it is read from, its path upstream):
-- the independent suites from @corpus/vendor/rubi/@, and the rest from
-- @corpus/fetched/rubi/@, when it is there. Paths are relative to
-- @cassini-core/@, where the suites run.
suiteFiles :: IO [(FilePath, FilePath)]
suiteFiles = do
  vendored <- filter ((== ".m") . takeExtension) . sort <$> listDirectory vendorDir
  fetched <- filter (not . (independent `isPrefixOf`)) <$> filesUnder fetchedDir ""
  pure ([(vendorDir </> f, independent </> f) | f <- vendored] <> [(fetchedDir </> f, f) | f <- fetched])
  where
    independent = "0 Independent test suites"

-- | Where the vendored independent suites are, and where @corpus/fetch.sh@
-- clones the rest.
vendorDir, fetchedDir :: FilePath
vendorDir = "corpus/vendor/rubi"
fetchedDir = "corpus/fetched/rubi"

-- | The @.m@ files under a directory, recursively, relative to a root, in
-- sorted order.
filesUnder :: FilePath -> FilePath -> IO [FilePath]
filesUnder root dir = do
  present <- doesDirectoryExist (root </> dir)
  if not present
    then pure []
    else do
      entries <- sort <$> listDirectory (root </> dir)
      concat <$> forM entries (entry . (\e -> if null dir then e else dir </> e))
  where
    entry rel = do
      isDir <- doesDirectoryExist (root </> rel)
      if
        | isDir -> filesUnder root rel
        | takeExtension rel == ".m" -> pure [rel]
        | otherwise -> pure []

-- | The problems of one file: where it is read from, and its path upstream,
-- whose first component is the folder upstream.
readProblems :: FilePath -> FilePath -> IO [Problem]
readProblems file upstream = do
  text <- decodeUtf8 <$> readFileBS file
  let base = "rubi/" <> T.replace " " "_" (toText (dropExtension upstream))
      folder = T.replace " " "_" (T.takeWhile (/= '/') (toText upstream))
  pure [Problem (base <> "/" <> show k) folder l | (k, l) <- zip [1 :: Int ..] (problemLines text)]

-- | The problems of these files, as 'suiteFiles' gives them.
readSuite :: [(FilePath, FilePath)] -> IO [Problem]
readSuite files = concat <$> traverse (uncurry readProblems) files

-- | The problems of a Rubi file: the lines that begin with @{@ once its
-- comments are removed, so that a problem commented out upstream, on one
-- line or within a comment of several, is not read.
problemLines :: Text -> [Text]
problemLines = filter ("{" `T.isPrefixOf`) . lines . toText . uncomment (0 :: Int) . toString
  where
    -- WL's comments nest
    uncomment depth = \case
      '(' : '*' : rest -> uncomment (depth + 1) rest
      '*' : ')' : rest | depth > 0 -> uncomment (depth - 1) rest
      c : rest
        | depth == 0 || c == '\n' -> c : uncomment depth rest
        | otherwise -> uncomment depth rest
      [] -> []

-- | A problem's integrand and variable, read by the infix parser. 'Nothing'
-- when the line does not read as a list whose second element is a symbol.
--
-- Only @{integrand, x}@ is read: the answer, often far longer than the
-- integrand, is never used (§7.8), so the line is cut at its second comma
-- outside brackets.
parseProblem :: Problem -> Maybe (Expr, Expr)
parseProblem p = case parseExpr resolveName (integrandAndVariable p.probLine) of
  Right (Call l [integrand, x@(Sym _)]) | l == sList -> Just (integrand, x)
  _ -> Nothing

-- | @{integrand, x, steps, answer}@ cut to @{integrand, x}@.
integrandAndVariable :: Text -> Text
integrandAndVariable line = go (0 :: Int) (0 :: Int) 0 (toString line)
  where
    go depth commas i = \case
      [] -> line
      c : cs
        | c `elem` ("([{" :: String) -> go (depth + 1) commas (i + 1) cs
        | c `elem` (")]}" :: String) -> go (depth - 1) commas (i + 1) cs
        | c == ',' && depth == 1 && commas == 1 -> T.take i line <> "}"
        | c == ',' && depth == 1 -> go depth (commas + 1) (i + 1) cs
        | otherwise -> go depth commas (i + 1) cs

-- | The scope rule (§7.8), applied to the integrand alone: every @System`@
-- symbol it mentions is defined by the registry, and it holds no inexact
-- number (D9), which the parser does not read. The parser resolves a name
-- the registry does not define to @Global`@, so a WL function Cassini lacks
-- is recognised by its name: one of more than one character beginning with
-- a capital, which Rubi's parameters never are (@a@, @m@, @A@, @F@), or
-- @I@.
inScope :: Expr -> Bool
inScope integrand = all known (symbols integrand)
  where
    known s = s.symContext /= "Global`" || not (looksSystem s.symName)
    looksSystem n = n == "I" || (T.length n > 1 && maybe False (isUpper . fst) (T.uncons n))

-- | The symbols of an expression, heads included.
symbols :: Expr -> [Symbol]
symbols = \case
  Sym s -> [s]
  App h as -> symbols h <> concatMap symbols (V.toList as)
  _ -> []

-- | How a problem fared (§7.8).
data Outcome
  = -- | Left unevaluated, or past its limit.
    Unsolved
  | -- | Answered, and the answer checked.
    Solved
  | -- | Answered, and the check could not be decided.
    Undecided
  | -- | Answered wrongly: the derivative minus the integrand, as evaluated.
    Failed !Text
  deriving stock (Eq, Show)

-- | The outcome's name, as reported.
outcomeName :: Outcome -> Text
outcomeName = \case
  Unsolved -> "unsolved"
  Solved -> "solved"
  Undecided -> "undecided"
  Failed _ -> "failed"

-- | Integrate a problem's integrand in a fresh standard kernel, and judge
-- the answer: unsolved when @Integrate@ is left in it; when it holds a
-- @RootSum@, checked exactly in ℚ(x) by §7.3's row when it is
-- "Cassini.Integrate.Rational"'s answer whole, as @Integrate@ writes it
-- for a rational function of @x@ over ℚ within the dense limit (§6.2), and
-- undecided otherwise, since the check reads the integrand, not the
-- answer, and an answer the tier-1 rules wrote around a @RootSum@ is
-- another; and else by 'isZero' of @D[answer, x] - integrand@. Pure: a caller bounds
-- its time by forcing the result under a timeout.
judge :: Expr -> Expr -> (Outcome, Expr)
judge integrand x = case runPureEff (runEvalPure defaultConfig standardState go) of
  (Right r, _) -> r
  (Left _, _) -> (Unsolved, integrand)
  where
    go = do
      answer <- evaluateTop (apply sIntegrate [integrand, x])
      if
        | mentions sIntegrate answer -> pure (Unsolved, answer)
        | mentions sRootSum answer -> do
            rational <- traverse evaluateTop (rationalIntegral x integrand)
            pure $ case rationalOf x integrand of
              Just nd
                | rational == Just answer ->
                    (if differentiatesBackExactly nd then Solved else Failed "the exact check in ℚ(x) fails", answer)
              _ -> (Undecided, answer)
        | otherwise -> do
            let difference = Plus [apply sD [answer, x], Times [Int_ (-1), integrand]]
            isZero difference >>= \case
              Just True -> pure (Solved, answer)
              Nothing -> pure (Undecided, answer)
              Just False -> do
                d <- evaluateTop difference
                pure (Failed (show d), answer)
    mentions s e = not (freeOf e (Sym s))
    sIntegrate = systemSymbol "Integrate"
    sRootSum = systemSymbol "RootSum"
    sD = systemSymbol "D"
