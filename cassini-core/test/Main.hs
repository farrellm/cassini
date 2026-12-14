-- | The fast suite: unit, property and golden tests (DESIGN.md §7.1). Run on
-- every commit under both settings of the @intern@ flag.
module Main (main) where

import Test.Cassini.Attributes qualified
import Test.Cassini.Calculus qualified
import Test.Cassini.Control qualified
import Test.Cassini.Core.Intern qualified
import Test.Cassini.Core.Order qualified
import Test.Cassini.Core.Traversal qualified
import Test.Cassini.Eval qualified
import Test.Cassini.Groebner qualified
import Test.Cassini.Integer qualified
import Test.Cassini.Integrate qualified
import Test.Cassini.Logic qualified
import Test.Cassini.Message qualified
import Test.Cassini.Number qualified
import Test.Cassini.Pattern qualified
import Test.Cassini.Pattern.Commutative qualified
import Test.Cassini.Pattern.Sequence qualified
import Test.Cassini.Pattern.Syntactic qualified
import Test.Cassini.Poly qualified
import Test.Cassini.Polynomial qualified
import Test.Cassini.Rules qualified
import Test.Cassini.Simplify.Automatic qualified
import Test.Cassini.Simplify.Elementary qualified
import Test.Cassini.Simplify.Infinity qualified
import Test.Cassini.Simplify.Trig qualified
import Test.Cassini.Structure qualified
import Test.Cassini.Summation qualified
import Test.Cassini.Syntax qualified
import Test.Cassini.Zero qualified
import Test.Golden (goldenTests)
import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = do
  golden <- goldenTests
  defaultMain $
    testGroup
      "cassini"
      [ Test.Cassini.Number.tests,
        Test.Cassini.Core.Intern.tests,
        Test.Cassini.Core.Order.tests,
        Test.Cassini.Core.Traversal.tests,
        Test.Cassini.Structure.tests,
        Test.Cassini.Attributes.tests,
        Test.Cassini.Rules.tests,
        Test.Cassini.Pattern.Syntactic.tests,
        Test.Cassini.Pattern.Sequence.tests,
        Test.Cassini.Pattern.Commutative.tests,
        Test.Cassini.Pattern.tests,
        Test.Cassini.Simplify.Automatic.tests,
        Test.Cassini.Simplify.Elementary.tests,
        Test.Cassini.Simplify.Trig.tests,
        Test.Cassini.Simplify.Infinity.tests,
        Test.Cassini.Integer.tests,
        Test.Cassini.Eval.tests,
        Test.Cassini.Control.tests,
        Test.Cassini.Message.tests,
        Test.Cassini.Poly.tests,
        Test.Cassini.Zero.tests,
        Test.Cassini.Logic.tests,
        Test.Cassini.Polynomial.tests,
        Test.Cassini.Calculus.tests,
        Test.Cassini.Syntax.tests,
        Test.Cassini.Summation.tests,
        Test.Cassini.Integrate.tests,
        Test.Cassini.Groebner.tests,
        golden
      ]
