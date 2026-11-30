-- | Milestone 2a's builtins against WL 15.0.1's answers (DESIGN.md §6.5,
-- §10), and its visible criterion.
module Test.Cassini.Polynomial (tests) where

import Cassini.Core.Expr (Expr, mkString)
import Cassini.Script (resolveName)
import Cassini.Syntax.Parser (parseExpr)
import Test.Cassini.PolynomialWL (answers, departures)
import Test.Kernel (eval, ff, std)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))

tests :: TestTree
tests =
  testGroup
    "Polynomial"
    [ testGroup
        "milestone 2a's criterion (§10)"
        [ testCase "Cancel[(x^2 - 1)/(x - 1)] is 1 + x" $ evaluated "Cancel[(x^2 - 1)/(x - 1)]" @?= evaluated "1 + x",
          testCase "(x + 1)^2 == x^2 + 2 x + 1 is True" $ evaluated "(x + 1)^2 == x^2 + 2 x + 1" @?= evaluated "True"
        ],
      testGroup "WL 15.0.1's answers" [testCase (toString input) (evaluated input @?= evaluated wl) | (input, wl) <- answers],
      testGroup
        "departures from WL, pinned"
        [testCase (toString input) (assertBool "now agrees with WL: move it to answers" (evaluated input /= evaluated wl)) | (input, wl) <- departures]
    ]

-- | An infix input evaluated in a fresh standard kernel, as FullForm.
evaluated :: Text -> Text
evaluated t = ff (fst (eval std (parse t)))

parse :: Text -> Expr
parse t = either (mkString . ("parse error: " <>)) id (parseExpr resolveName t)
