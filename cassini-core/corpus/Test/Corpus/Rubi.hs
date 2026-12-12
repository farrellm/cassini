-- | The Rubi test suite as a @cassini-corpus@ source (DESIGN.md §7.8, D58).
--
-- The independent suites are read from @corpus/vendor/rubi/@, so they run
-- without a fetch; the rest of the suite from @corpus/fetched/rubi/@, which
-- @corpus/fetch.sh --rubi@ clones at the vendored commit, when it is there.
-- Each problem in scope is one evaluation of @Integrate[integrand, x]@ in a
-- fresh kernel, judged by "Test.Rubi": solved, undecided, unsolved or
-- failed; out of scope by the scope rule; or not run, past the budget.
--
-- The limit is five seconds a problem, and twenty for one the ratchet holds
-- as solved, which past five is also counted slow (wall clock varies on a
-- shared runner). The run has a budget of wall clock, five hours unless
-- @--budget SECONDS@ says otherwise, and runs the ratchet's problems
-- first, so the budget never leaves a regression unchecked while they fit
-- in it. Problems run on @--jobs N@ threads, by default one per core.
--
-- The run fails when a problem the ratchet holds is anything but solved or
-- not run, and when any problem fails: a wrong answer is a bug, never a
-- divergence.
module Test.Corpus.Rubi
  ( RubiOptions (..),
    runRubi,
  )
where

import Control.Concurrent (forkIO, getNumCapabilities)
import Control.Exception (evaluate, finally, try)
import Data.HashSet qualified as HashSet
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Text qualified as T
import GHC.Clock (getMonotonicTime)
import System.Timeout (timeout)
import Test.Rubi (Outcome (..), Problem (..), inScope, judge, outcomeName, parseProblem, readProblems, suiteFiles)
import Text.Printf (printf)

-- | What the driver passes on.
data RubiOptions = RubiOptions
  { -- | Only these top folders (@4_Trig_functions@), or all.
    rubiFolders :: ![Text],
    -- | Seconds of wall clock for the whole run.
    rubiBudget :: !Double,
    -- | Threads, or one per core.
    rubiJobs :: !(Maybe Int),
    rubiVerbose :: !Bool
  }

-- | How one problem in scope fared.
data Result
  = Ran !Outcome !Double
  | NotRun

-- | Run the source: the solved IDs, and the problems that break the run,
-- each with why.
runRubi :: RubiOptions -> HashSet Text -> IO ([Text], [(Text, Text)])
runRubi opts ratchet = do
  files <- suiteFiles
  everything <- concat <$> traverse (uncurry readProblems) files
  let chosen = filter (\p -> null opts.rubiFolders || p.probFolder `elem` opts.rubiFolders) everything
      -- each problem read once: reading a line reads its answer too
      readable = [(p, isJust (parseProblem p), inScope p) | p <- chosen]
      unreadable = length [() | (_, False, _) <- readable]
      scoped = [p | (p, _, True) <- readable]
      scopedIds = HashSet.fromList (map (.probId) scoped)
      (held, rest) = partition (\p -> HashSet.member p.probId ratchet) scoped
  n <- maybe getNumCapabilities pure opts.rubiJobs
  start <- getMonotonicTime
  results <- runPool n (start + opts.rubiBudget) (\p -> if HashSet.member p.probId ratchet then 20 else 5) (held <> rest)
  finish <- getMonotonicTime
  let outcome i = Map.lookup i results
      present = HashSet.fromList (map (.probId) chosen)
      solved = [p.probId | p <- scoped, Just (Ran Solved _) <- [outcome p.probId]]
      failed = [(p.probId, "  failed: " <> why) | p <- scoped, Just (Ran (Failed why) _) <- [outcome p.probId]]
      broken =
        [ (i, "  " <> maybe "out of scope" describe (outcome i))
        | i <- sort (HashSet.toList ratchet),
          HashSet.member i present,
          not (HashSet.member i scopedIds) || maybe False regressed (outcome i)
        ]
      regressed = \case
        Ran Solved _ -> False
        NotRun -> False
        Ran _ _ -> True
      describe = \case
        Ran o t -> outcomeName o <> " after " <> toText (printf "%.1f" t :: String) <> " s"
        NotRun -> "not run"
  when opts.rubiVerbose $ do
    for_ [p | (p, False, _) <- readable] $ \p ->
      putTextLn ("UNREADABLE " <> p.probId <> "\n  " <> p.probLine)
    for_ scoped $ \p -> case outcome p.probId of
      Just (Ran o t) | o /= Solved -> putTextLn (T.toUpper (outcomeName o) <> " " <> p.probId <> " (" <> toText (printf "%.1f" t :: String) <> " s)\n  " <> p.probLine <> detail o)
      _ -> pure ()
  putTextLn ("rubi: " <> show (length scoped) <> " in scope of " <> show (length chosen) <> " problems (" <> show unreadable <> " unreadable), in " <> toText (printf "%.0f" (finish - start) :: String) <> " s on " <> show n <> " threads")
  putTextLn (toText (printf "  %-40s %15s %8s %9s %8s %6s %7s %4s" ("folder" :: String) ("in scope" :: String) ("solved" :: String) ("undecided" :: String) ("unsolved" :: String) ("failed" :: String) ("not run" :: String) ("slow" :: String) :: String))
  let byFolder = Map.fromListWith (flip (<>)) [(p.probFolder, [p]) | p <- chosen]
  for_ (Map.toList byFolder) $ \(folder, ps) -> do
    let rs = [(p, r) | p <- ps, HashSet.member p.probId scopedIds, Just r <- [outcome p.probId]]
        count f = length (filter (f . snd) rs)
        is o = \case
          Ran o' _ -> outcomeName o' == o
          NotRun -> False
        slow (p, r) = case r of
          Ran Solved t -> t > 5 && HashSet.member p.probId ratchet
          _ -> False
    putTextLn . toText $
      ( printf
          "  %-40s %7d/%7d %8d %9d %8d %6d %7d %4d"
          (toString folder)
          (length (filter ((`HashSet.member` scopedIds) . (.probId)) ps))
          (length ps)
          (count (is "solved"))
          (count (is "undecided"))
          (count (is "unsolved"))
          (count (is "failed"))
          (count (\case NotRun -> True; _ -> False))
          (length (filter slow rs)) ::
          String
      )
  putTextLn ("  newly solved, not yet in the ratchet: " <> show (length (filter (not . (`HashSet.member` ratchet)) solved)))
  pure (solved, broken <> failed)
  where
    detail = \case
      Failed why -> "\n  D[answer, x] - integrand: " <> why
      _ -> ""

-- | Judge problems on @n@ threads, in order, until a deadline: each problem
-- under its limit in seconds, and those not started by the deadline not
-- run. A problem past its limit is unsolved, and one whose evaluation throws
-- is failed, so that one exception neither kills a thread nor leaves the
-- pool waiting on it.
runPool :: Int -> Double -> (Problem -> Int) -> [Problem] -> IO (Map Text Result)
runPool n deadline limit problems = do
  queue <- newIORef problems
  results <- newIORef Map.empty
  done <- newEmptyMVar
  replicateM_ n . forkIO $ do
    let loop =
          atomicModifyIORef' queue (\case [] -> ([], Nothing); p : ps -> (ps, Just p)) >>= \case
            Nothing -> pure ()
            Just p -> do
              now <- getMonotonicTime
              r <-
                if now >= deadline
                  then pure NotRun
                  else
                    try (judgeTimed p) <&> \case
                      Left (ex :: SomeException) -> Ran (Failed ("threw: " <> show ex)) 0
                      Right res -> res
              atomicModifyIORef' results (\m -> (Map.insert p.probId r m, ()))
              loop
    loop `finally` putMVar done ()
  replicateM_ n (takeMVar done)
  readIORef results
  where
    judgeTimed p = case parseProblem p of
      Nothing -> pure (Ran Unsolved 0)
      Just (integrand, x) -> do
        t0 <- getMonotonicTime
        r <- timeout (limit p * 1_000_000) (evaluate (fst (judge integrand x)) >>= \o -> o <$ evaluate (T.length (outcomeName o)))
        t1 <- getMonotonicTime
        pure (Ran (fromMaybe Unsolved r) (t1 - t0))
