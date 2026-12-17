-- | Milestone 2a's builtins against WL 15.0.1's answers (DESIGN.md §6.5,
-- §10), and its visible criterion.
module Test.Cassini.Polynomial (tests) where

import Test.Cassini.PolynomialWL (answers, departures)
import Test.Kernel (evalInfix)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))

tests :: TestTree
tests =
  testGroup
    "Polynomial"
    [ testGroup
        "milestone 2a's criterion (§10)"
        [ testCase "Cancel[(x^2 - 1)/(x - 1)] is 1 + x" $ evalInfix "Cancel[(x^2 - 1)/(x - 1)]" @?= evalInfix "1 + x",
          testCase "(x + 1)^2 == x^2 + 2 x + 1 is True" $ evalInfix "(x + 1)^2 == x^2 + 2 x + 1" @?= evalInfix "True"
        ],
      testGroup "WL 15.0.1's answers" [testCase (toString input) (evalInfix input @?= evalInfix wl) | (input, wl) <- answers],
      testGroup
        "departures from WL, pinned"
        [testCase (toString input) (assertBool "now agrees with WL: move it to answers" (evalInfix input /= evalInfix wl)) | (input, wl) <- departures]
    ]
