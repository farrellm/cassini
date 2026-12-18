-- | "Cassini.Simplify.Trig" and "Cassini.Simplify.Rational": Cohen's worked
-- examples from @references/papers/textbooks/cohen2002_*.pdf@ ch. 6–7, the
-- appraisal's limits as the contract, and §7.3's @Simplify.Trig@ rows
-- (DESIGN.md §4.12).
module Test.Cassini.Simplify.Trig (tests) where

import Cassini.Core.Expr (Expr, apply, mkNumber, mkSymbol)
import Cassini.Core.Symbol (globalSymbol, sPi, sPlus, sTimes)
import Cassini.Number (fromRational')
import Cassini.Simplify.Elementary (Fn (Sec), fnSymbol, simplifyE)
import Cassini.Simplify.Rational (algebraicExpand, algebraicExpandIn, collect, expandAll)
import Cassini.Simplify.Trig (contractTrig, expandTrig, expandTrigRules, isTrigContracted, isTrigExpanded, simplifyTrig, trigSubstitute)
import Cassini.Structure (freeOf)
import Data.Text qualified as T
import Test.Gen (genTrig, genTrigQuotient, shrinkExpr)
import Test.Kernel (evalStd, ff)
import Test.Numeric (evalAt, genPoint)
import Test.QuickCheck (Property, counterexample, forAll, forAllShrink, sized, (.&&.), (===))
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

tests :: TestTree
tests =
  testGroup
    "Simplify.Trig"
    [ testGroup
        "Cohen §7.2's examples, the track's criterion (DESIGN.md §10)"
        [ row "Example 7.15: contraction gives 0" "TrigReduce[Plus[Power[Plus[Cos[x], Sin[x]], 4], Power[Plus[Cos[x], Times[-1, Sin[x]]], 4], Cos[Times[4, x]], -3]]" "0",
          row "Example 7.16: contraction gives 0" "TrigReduce[Plus[Sin[x], Sin[y], Times[-2, Sin[Plus[Times[Rational[1, 2], x], Times[Rational[1, 2], y]]], Cos[Plus[Times[Rational[1, 2], x], Times[Rational[-1, 2], y]]]]]]" "0",
          row "Example 7.17: expansion then contraction gives 0" "Simplify[Plus[Power[Sin[x], 3], Power[Cos[Plus[x, Times[Rational[1, 6], Pi]]], 3], Times[-1, Power[Sin[Plus[x, Times[Rational[1, 3], Pi]]], 3]], Times[Rational[3, 4], Sin[Times[3, x]]]]]" "0",
          -- Cohen's (3/4) sin x + (3/4) cos(x + π/6) − (3/4) sin(x + π/3), with
          -- sin(x + π/3) spelled cos(π/6 − x) by §4.11's periodicity rule.
          row "Example 7.17: contraction alone does not" "TrigReduce[Plus[Power[Sin[x], 3], Power[Cos[Plus[x, Times[Rational[1, 6], Pi]]], 3], Times[-1, Power[Sin[Plus[x, Times[Rational[1, 3], Pi]]], 3]], Times[Rational[3, 4], Sin[Times[3, x]]]]]" "Plus[Times[Rational[3, 4], Cos[Plus[Times[Rational[1, 6], Pi], x]]], Times[Rational[-3, 4], Cos[Plus[Times[Rational[1, 6], Pi], Times[-1, x]]]], Times[Rational[3, 4], Sin[x]]]",
          row "Example 7.18: the difference gives 0" "Simplify[Plus[Times[Plus[Sin[x], Sin[Times[3, x]], Sin[Times[5, x]], Sin[Times[7, x]]], Power[Plus[Cos[x], Cos[Times[3, x]], Cos[Times[5, x]], Cos[Times[7, x]]], -1]], Times[-1, Tan[Times[4, x]]]]]" "0",
          row "the appraisal: Example 7.18's left side alone is unchanged" "Simplify[Times[Plus[Sin[x], Sin[Times[3, x]], Sin[Times[5, x]], Sin[Times[7, x]]], Power[Plus[Cos[x], Cos[Times[3, x]], Cos[Times[5, x]], Cos[Times[7, x]]], -1]]]" "Times[Power[Plus[Cos[x], Cos[Times[3, x]], Cos[Times[5, x]], Cos[Times[7, x]]], -1], Plus[Sin[x], Sin[Times[3, x]], Sin[Times[5, x]], Sin[Times[7, x]]]]",
          -- 1 in value, but the two cosines' arguments are equal and spelled apart.
          row "the appraisal: differently spelled equal arguments are not seen" "Simplify[Plus[Power[Sin[Times[Plus[x, 1], Power[Plus[x, 2], -1]]], 2], Power[Cos[Times[Plus[1, Power[x, -1]], Power[Plus[1, Times[2, Power[x, -1]]], -1]]], 2]]]" "Plus[1, Times[Rational[1, 2], Cos[Plus[Times[2, Power[Plus[1, Times[2, Power[x, -1]]], -1]], Times[2, Power[Plus[1, Times[2, Power[x, -1]]], -1], Power[x, -1]]]]], Times[Rational[-1, 2], Cos[Plus[Times[2, Power[Plus[2, x], -1]], Times[2, x, Power[Plus[2, x], -1]]]]]]"
        ],
      testGroup
        "Cohen §7.1–7.2's other examples"
        [ row "(7.18): cos(5x) expanded" "TrigExpand[Cos[Times[5, x]]]" "Plus[Power[Cos[x], 5], Times[-10, Power[Cos[x], 3], Power[Sin[x], 2]], Times[5, Cos[x], Power[Sin[x], 4]]]",
          row "Example 7.6: sin(2(x + y))" "Simplify[Plus[TrigExpand[Sin[Times[2, Plus[x, y]]]], Times[-2, Plus[Times[Sin[x], Cos[y]], Times[Cos[x], Sin[y]]], Plus[Times[Cos[x], Cos[y]], Times[-1, Sin[x], Sin[y]]]]]]" "0",
          row "Example 7.13: sin²x cos²x" "TrigReduce[Times[Power[Sin[x], 2], Power[Cos[x], 2]]]" "Plus[Rational[1, 8], Times[Rational[-1, 8], Cos[Times[4, x]]]]",
          row "Example 7.14: cos⁴x" "TrigReduce[Power[Cos[x], 4]]" "Plus[Rational[3, 8], Times[Rational[1, 2], Cos[Times[2, x]]], Times[Rational[1, 8], Cos[Times[4, x]]]]",
          row "§7.2 Exercise 5: sin x cos²x cos 2x" "TrigReduce[Times[Sin[x], Power[Cos[x], 2], Cos[Times[2, x]]]]" "Plus[Times[Rational[1, 8], Sin[Times[3, x]]], Times[Rational[1, 8], Sin[Times[5, x]]]]",
          row "§7.2 Exercise 11(a): tan(x/2) − sin x/(1 + cos x)" "Simplify[Plus[Tan[Times[Rational[1, 2], x]], Times[-1, Sin[x], Power[Plus[1, Cos[x]], -1]]]]" "0",
          row "§7.2 Exercise 11(b): sin²(15π/16) + cos²(π/16) − 1" "Simplify[Plus[Power[Sin[Times[Rational[15, 16], Pi]], 2], Power[Cos[Times[Rational[1, 16], Pi]], 2], -1]]" "0",
          row "§7.1: 1/(sin 2x − 2 sin x cos x) is a zero denominator" "Simplify[Power[Plus[Sin[Times[2, x]], Times[-2, Sin[x], Cos[x]]], -1]]" "DirectedInfinity[]",
          row "§7.1: a zero over a zero is Indeterminate" "Simplify[Times[Plus[Sin[Times[2, x]], Times[-2, Sin[x], Cos[x]]], Power[Plus[Power[Sin[x], 2], Power[Cos[x], 2], -1], -1]]]" "Indeterminate",
          row "a numeric denominator is distributed (wolfram/Cos/PropertiesAndRelations/2)" "Simplify[Plus[Times[Cos[Times[Rational[1, 2], Plus[x, y]]], Cos[Times[Rational[1, 2], Plus[x, Times[-1, y]]]]], Times[Rational[1, 2], Power[Cos[Times[Rational[1, 2], x]], 2]], Times[Rational[1, 2], Power[Cos[Times[Rational[1, 2], y]], 2]], Times[Rational[-1, 2], Power[Sin[Times[Rational[1, 2], x]], 2]], Times[Rational[-1, 2], Power[Sin[Times[Rational[1, 2], y]], 2]]]]" "Plus[Cos[x], Cos[y]]",
          row "the hyperbolic pair contracts" "Simplify[Plus[Power[Cosh[x], 2], Times[-1, Power[Sinh[x], 2]]]]" "1",
          row "the hyperbolic addition formula" "TrigExpand[Sinh[Plus[x, y]]]" "Plus[Times[Cosh[y], Sinh[x]], Times[Cosh[x], Sinh[y]]]",
          row "nothing contracts a circular with a hyperbolic factor" "TrigReduce[Times[Sin[x], Sinh[y]]]" "Times[Sin[x], Sinh[y]]",
          row "D39: two spellings of one value are one" "Plus[Sin[Plus[x, Times[Rational[2, 3], Pi]]], Times[-1, Cos[Plus[x, Times[Rational[1, 6], Pi]]]]]" "0",
          row "Expand: (x + 1)²" "Expand[Power[Plus[1, x], 2]]" "Plus[1, Times[2, x], Power[x, 2]]",
          row "Expand: radicals merge" "Expand[Power[Plus[1, Power[2, Rational[1, 2]]], 2]]" "Plus[3, Times[2, Power[2, Rational[1, 2]]]]",
          row "Expand leaves function arguments alone" "Expand[Sin[Power[Plus[1, x], 2]]]" "Sin[Power[Plus[1, x], 2]]",
          -- Sec[π/2] built raw, as a procedure's intermediate can be: the
          -- pole is passed on, not dropped with the substitution.
          testCase "trigSubstitute passes an Undefined on" $
            isLeft (trigSubstitute (apply (fnSymbol Sec) [apply sTimes [mkNumber (fromRational' (1 / 2)), mkSymbol sPi]])) @?= True,
          -- expandTrigRules builds a DAG over shared subterms, linear in n,
          -- whose tree has 2^63 terms; forcing it builds every node, as the
          -- strict cached hash and flags do. A pass that walks a node's tree
          -- as it is built hangs, hence the timeout: the infinity pass's
          -- uncached infinity-bearing test did, from 2026-11-21 to the flag.
          localOption (mkTimeout 10_000_000) $
            testCase "expandTrigRules on a1 + … + a64 builds its DAG in time linear in n" $ do
              let vars = [mkSymbol (globalSymbol ("a" <> show k)) | k <- [1 .. 64 :: Int]]
              built <- case simplifyE (apply sPlus vars) of
                Left _ -> pure False
                Right u -> pure (either (const False) (\(sn, cs) -> sn `seq` cs `seq` True) (expandTrigRules u))
              assertBool "expandTrigRules answered" built
        ],
      testGroup
        "D51: an argument is read as written, as WL 15.0.1's TrigExpand reads it"
        [ row "a power inside is not expanded" "TrigExpand[Sin[Power[Plus[x, 1], 7]]]" "Sin[Power[Plus[1, x], 7]]",
          row "a function inside is not expanded" "TrigExpand[Sinh[Cosh[Times[7, Pi]]]]" "Sinh[Cosh[Times[7, Pi]]]",
          row "nor is Simplify's expansion" "Simplify[Sinh[Cosh[Times[7, Pi]]]]" "Sinh[Cosh[Times[7, Pi]]]",
          row "a number distributes over a sum" "TrigExpand[Sin[Times[Rational[1, 2], Plus[x, y]]]]" "Plus[Times[Cos[Times[Rational[1, 2], y]], Sin[Times[Rational[1, 2], x]]], Times[Cos[Times[Rational[1, 2], x]], Sin[Times[Rational[1, 2], y]]]]",
          row "a symbol does not" "TrigExpand[Sin[Times[x, Plus[y, z]]]]" "Sin[Times[x, Plus[y, z]]]",
          row "an integer multiple of a product is a multiple angle" "TrigExpand[Sin[Times[2, x, Plus[y, z]]]]" "Times[2, Cos[Times[x, Plus[y, z]]], Sin[Times[x, Plus[y, z]]]]",
          row "a sum's terms are taken as written" "TrigExpand[Sin[Plus[x, Sin[Times[2, y]]]]]" "Plus[Times[Cos[x], Sin[Sin[Times[2, y]]]], Times[Cos[Sin[Times[2, y]]], Sin[x]]]",
          row "contraction still sees equal arguments spelled apart" "Simplify[Plus[Sin[Power[Plus[x, 1], 2]], Times[-1, Sin[Plus[Power[x, 2], Times[2, x], 1]]]]]" "0"
        ],
      testGroup
        "laws (§7.3)"
        [ testProperty "expandTrig's output is trig-expanded, idempotent and of equal value" $
            procedureLaw expandTrig isTrigExpanded,
          testProperty "contractTrig's output is trig-contracted, idempotent and of equal value" $
            procedureLaw contractTrig isTrigContracted,
          testProperty "simplifyTrig preserves value wherever the input is defined" $
            forAllShrink genTrigQuotient shrinkExpr $ \u ->
              forAll genPoint $ \pt -> case simplifyE u >>= simplifyTrig of
                Left _ -> counterexample "undefined" True
                Right v -> sameValue pt u v,
          -- ROADMAP A1: Expand[e, patt], ExpandAll and Collect
          testProperty "algebraicExpandIn with nothing opaque is algebraicExpand" $
            normalLaw $
              \u _ -> algebraicExpandIn (const False) u === algebraicExpand u,
          testProperty "algebraicExpandIn, opaque where free of x, preserves value" $
            normalLaw $
              \u pt -> valueLaw pt u (algebraicExpandIn (`freeOf` x) u),
          testProperty "expandAll preserves value" $
            normalLaw $
              \u pt -> valueLaw pt u (expandAll (const False) u),
          testProperty "Collect by x, and by {x, y}, preserves value" $
            normalLaw $ \u pt ->
              valueLaw pt u (fromMaybe u <$> collect id [[(x, 1)]] u)
                .&&. valueLaw pt u (fromMaybe u <$> collect id [[(x, 1)], [(y, 1)]] u)
        ]
    ]
  where
    row name i o = testCase name (evalStd [i] @?= o)
    x = mkSymbol (globalSymbol "x")
    y = mkSymbol (globalSymbol "y")

-- | A law over generated expressions in the evaluator's normal form, at a
-- point.
normalLaw :: (Expr -> Map Text Double -> Property) -> Property
normalLaw law =
  forAllShrink (sized genTrig) shrinkExpr $ \u ->
    forAll genPoint $ \pt -> case simplifyE u of
      Left _ -> counterexample "undefined" True
      Right u' -> law u' pt

-- | A procedure's result, where defined, has the input's value.
valueLaw :: Map Text Double -> Expr -> Either e Expr -> Property
valueLaw pt u = \case
  Left _ -> counterexample "undefined" True
  Right v -> sameValue pt u v

-- | A procedure's output is in its normal form, is a fixed point, and has
-- the input's value.
procedureLaw :: (Expr -> Either e Expr) -> (Expr -> Bool) -> Property
procedureLaw f normal =
  forAllShrink (sized genTrig) shrinkExpr $ \u ->
    forAll genPoint $ \pt -> case simplifyE u of
      Left _ -> counterexample "undefined" True
      Right u' -> case f u' of
        Left _ -> counterexample "undefined" True
        Right v ->
          counterexample (T.unpack (ff v)) $
            counterexample "not in normal form" (normal v)
              .&&. counterexample "not idempotent" (either (const False) (== v) (f v))
              .&&. counterexample "value changed" (sameValueB pt u' v)

sameValue :: Map Text Double -> Expr -> Expr -> Property
sameValue pt u v = counterexample (show (ff u, ff v)) (sameValueB pt u v === True)

-- | Equal values at a point, to a relative tolerance of 1e-9. The values
-- are 'evalAt''s high-precision ones, so an expansion of @Sinh[3 x]^3@
-- whose terms near 10⁹ cancel to hundreds keeps its digits.
sameValueB :: Map Text Double -> Expr -> Expr -> Bool
sameValueB pt u v = case (evalAt pt u, evalAt pt v) of
  (Just a, Just b) -> abs (a - b) <= 1e-9 * max 1 (max (abs a) (abs b))
  _ -> True
