{-# LANGUAGE PatternSynonyms #-}

-- | Milestone 3c's problem list (DESIGN.md §6.2 tier 1, §10): the problems
-- of the Rubi test suite's independent suites (§7.8) whose integrands are
-- in the families §6.2 names, committed in @slow/tier1-problems.txt@
-- before the rules were written, and the rules' record on them.
--
-- A family is read off the evaluated integrand, a sum of terms, each a
-- product of factors in @x@ over coefficients free of @x@:
--
-- * __polynomial__: every factor a polynomial in @x@;
-- * __linear denominator__: besides polynomials, negative integer powers
--   of one linear base @a + b x@;
-- * __exponential__: besides polynomials, powers @c^(a + b x)@, @c@ free of
--   @x@ (@E^x@ among them);
-- * __logarithmic__: besides polynomials, one @Log[a + b x]^k@, @k@ a
--   positive integer;
-- * __trigonometric__: besides polynomials, integer powers of the six
--   circular functions of one linear argument.
--
-- An integrand whose terms fall in two families other than the polynomial
-- one, or any term in none, is not on the list. The list is pinned: the
-- classification reproduces it exactly, so a reader that stops recognising
-- a problem fails rather than shrinks it.
module Test.Tier1 (tests) where

import Cassini.Builtins (standardState)
import Cassini.Core.Expr (Expr, apply, pattern Call, pattern Int_, pattern Plus, pattern Power, pattern Times)
import Cassini.Core.Symbol (systemSymbol)
import Cassini.Eval (evaluateTop, runEvalPure)
import Cassini.Eval.Kernel (defaultConfig)
import Cassini.Structure (freeOf)
import Cassini.Syntax.FullForm (fullForm)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text qualified as T
import Effectful (runPureEff)
import System.Timeout (timeout)
import Test.Rubi (Outcome (..), Problem (..), judge, outcomeName, parseProblem, readSuite, suiteFiles)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))

-- | The committed list.
listFile :: FilePath
listFile = "slow/tier1-problems.txt"

-- | The number of the listed problems the rules solve: the recorded number
-- (§10, milestone 3c). It is pinned, so a change that solves more records
-- it, and one that solves fewer fails.
recordedSolved :: Int
recordedSolved = 341

tests :: TestTree
tests =
  testGroup
    "the tier-1 problem list (§6.2, milestone 3c)"
    [ testCase "the classification reproduces the committed list" $ do
        listed <- committed
        found <- classified
        whenJustM (lookupEnv "CASSINI_WRITE_TIER1") $ \_ ->
          writeFileText listFile (header <> unlines [i <> "\t" <> f | (i, f) <- found])
        let ids = Set.fromList . map fst
            missing = [i | (i, _) <- listed, i `Set.notMember` ids found]
            extra = [i | (i, _) <- found, i `Set.notMember` ids listed]
        (missing, extra, length listed) @?= ([], [], length found),
      testCase "every listed problem is solved or unsolved, none failed or undecided, and the solved are the recorded number" $ do
        listed <- committed
        problems <- Map.fromList . map (\p -> (p.probId, p)) <$> independentProblems
        outcomes <- forM listed $ \(i, fam) -> case Map.lookup i problems >>= parseProblem of
          Nothing -> pure (i, fam, Failed "not read", "")
          Just (integrand, x) ->
            -- the corpus's five seconds, with the ratchet's grace (§7.8)
            timeout 20_000_000 (let (o, a) = judge integrand x in o `seq` pure (o, fullForm a))
              <&> \r -> let (o, a) = fromMaybe (Unsolved, "timed out") r in (i, fam, o, a)
        -- CASSINI_TIER1_REPORT=FILE writes every problem's outcome and answer, for triage.
        whenJustM (lookupEnv "CASSINI_TIER1_REPORT") $ \f ->
          writeFileText f (unlines [T.intercalate "\t" [i, fam, outcomeName o, maybe "" (.probLine) (Map.lookup i problems), a] | (i, fam, o, a) <- outcomes])
        let bad = [i <> " (" <> fam <> "): " <> outcomeName o <> detail o | (i, fam, o, _) <- outcomes, o `notElem` [Solved, Unsolved]]
            detail = \case
              Failed why -> ", " <> why
              _ -> ""
            solved = length [() | (_, _, Solved, _) <- outcomes]
            perFamily = Map.toList (Map.fromListWith (<>) [(fam, [o]) | (_, fam, o, _) <- outcomes])
            summary = T.intercalate "; " [fam <> " " <> show (length (filter (== Solved) os)) <> "/" <> show (length os) | (fam, os) <- perFamily]
        unless (null bad) $ assertFailure (toString (unlines bad))
        when (solved /= recordedSolved) $ assertFailure (toString ("solved " <> show solved <> ", recorded " <> show recordedSolved <> ": " <> summary))
    ]
  where
    header = "# Milestone 3c's problem list (DESIGN.md §6.2, §10): written before the rules.\n# ID, family. Pinned by slow/Test/Tier1.hs, which states the families.\n"

-- | The committed list: ID and family.
committed :: IO [(Text, Text)]
committed =
  mapMaybe row . filter (not . ("#" `T.isPrefixOf`)) . lines . decodeUtf8 <$> readFileBS listFile
  where
    row l = case T.splitOn "\t" l of
      [i, f] -> Just (i, f)
      _ -> Nothing

-- | The independent suites' problems, which are vendored.
independentProblems :: IO [Problem]
independentProblems = do
  readSuite . filter (("0 Independent" `List.isPrefixOf`) . snd) =<< suiteFiles

-- | The problems in a family, with it, in the suite's order.
classified :: IO [(Text, Text)]
classified = do
  problems <- independentProblems
  pure
    [ (p.probId, fam)
    | p <- problems,
      Just (integrand, x) <- [parseProblem p],
      Just fam <- [family x (evaluated integrand)]
    ]

-- | An expression evaluated in a fresh standard kernel.
evaluated :: Expr -> Expr
evaluated e = case runPureEff (runEvalPure defaultConfig standardState (evaluateTop e)) of
  (Right v, _) -> v
  (Left _, _) -> e

-- | A factor's kind, beyond a polynomial's.
data Kind = LinearPower !Expr | Exponential | Logarithm !Expr | Trig !Expr
  deriving stock (Eq)

-- | The family of an integrand in @x@, if it has one.
family :: Expr -> Expr -> Maybe Text
family x f
  | freeOf f x = Nothing
  | otherwise = do
      kinds <- traverse term (terms f)
      case List.nub (concat kinds) of
        [] -> Just "polynomial"
        ks
          | all isLinearPower ks, length (List.nub ks) == 1 -> Just "linear denominator"
          | all (== Exponential) ks -> Just "exponential"
          | [Logarithm _] <- ks -> Just "logarithmic"
          | all isTrig ks, length (List.nub [a | Trig a <- ks]) == 1 -> Just "trigonometric"
          | otherwise -> Nothing
  where
    terms = \case
      Plus ts -> ts
      t -> [t]
    term t = do
      ks <- catMaybes <$> traverse factor (factors t)
      -- one logarithm a term
      guard (length [() | Logarithm _ <- ks] <= 1)
      pure ks
    factors = \case
      Times fs -> fs
      t -> [t]
    factor u
      | freeOf u x || polynomial u = Just Nothing
      | Power b (Int_ k) <- u, k < 0, linear b = Just (Just (LinearPower b))
      | Power c e <- u, freeOf c x, linear e = Just (Just Exponential)
      | Just a <- logOf u = Just (Just (Logarithm a))
      | Power l (Int_ k) <- u, k > 0, Just a <- logOf l = Just (Just (Logarithm a))
      | Just a <- trigOf u = Just (Just (Trig a))
      | Power t (Int_ _) <- u, Just a <- trigOf t = Just (Just (Trig a))
      | otherwise = Nothing
    logOf = \case
      Call h [a] | h == systemSymbol "Log", linear a -> Just a
      _ -> Nothing
    trigOf = \case
      Call h [a] | h `elem` map systemSymbol ["Sin", "Cos", "Tan", "Cot", "Sec", "Csc"], linear a -> Just a
      _ -> Nothing
    polynomial u
      | freeOf u x = True
      | u == x = True
      | otherwise = case u of
          Plus ts -> all polynomial ts
          Times ts -> all polynomial ts
          Power b (Int_ k) -> k >= 0 && polynomial b
          _ -> False
    -- a polynomial whose derivative is free of x and not 0
    linear u =
      polynomial u
        && not (freeOf u x)
        && let d = evaluated (apply (systemSymbol "D") [u, x]) in freeOf d x && d /= Int_ 0
    isLinearPower = \case
      LinearPower _ -> True
      _ -> False
    isTrig = \case
      Trig _ -> True
      _ -> False
