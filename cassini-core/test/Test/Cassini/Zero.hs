-- | "Cassini.Zero": §7.3's @Zero@ row, and the layers of §5.6 one at a time
-- (DESIGN.md §5.6, §10 milestone 2a).
module Test.Cassini.Zero (tests) where

import Cassini.Core.Expr (Expr, apply)
import Cassini.Core.Expr qualified as Expr
import Cassini.Core.Symbol (sPlus, sTimes, systemSymbol)
import Cassini.Zero (isZero)
import Data.Text qualified as T
import Test.Gen (genBAE, genElementary, shrinkExpr)
import Test.Kernel (eval, ff, parseInfix, run, std)
import Test.Numeric (approxEqual, evalAt, genPoint)
import Test.QuickCheck (Gen, Property, counterexample, forAll, forAllShrink, oneof, property, sized, vectorOf, (==>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

tests :: TestTree
tests =
  testGroup
    "Zero"
    [ testGroup
        "layers"
        [ testCase "1: an exact number" $ zero "0" @?= Just True,
          testCase "1: a non-zero number" $ zero "1/3" @?= Just False,
          testCase "2: zero after evaluation" $ zero "x - x" @?= Just True,
          testCase "3: a polynomial identity" $ zero "(x + 1)^2 - x^2 - 2x - 1" @?= Just True,
          testCase "3: a rational identity" $ zero "(x^2 - 1)/(x - 1) - x - 1" @?= Just True,
          testCase "3: x/x - 1, zero wherever defined" $ zero "x/x - 1" @?= Just True,
          testCase "3: free symbols, not identically zero" $ zero "x - y" @?= Just False,
          testCase "3: a generalized variable that is a function stays undecided" $ zero "f[x] - 1" @?= Nothing,
          testCase "3: a constant is no free symbol: E^2 - 1 stays undecided" $ zero "E^2 - 1" @?= Nothing,
          testCase "3: a symbol with a value is no free symbol" $ zeroIn "Unprotect[a]; Protect[a]" "a - 1" @?= Nothing,
          testCase "3: a radical stays undecided (D15)" $ zero "Sqrt[2] - 1" @?= Nothing,
          testCase "3: Pi - 3 stays undecided: Pi is a constant (D9)" $ zero "Pi - 3" @?= Nothing,
          testCase "3: an identity in Sin[x] as a variable" $ zero "(Sin[x] + 1)^2 - Sin[x]^2 - 2 Sin[x] - 1" @?= Just True,
          testCase "3′: Sin[x]^2 + Cos[x]^2 - 1 (the elementary track's clause)" $ zero "Sin[x]^2 + Cos[x]^2 - 1" @?= Just True,
          testCase "3′: Cohen's Example 7.18 difference" $ zero "Sin[2x] - 2 Sin[x] Cos[x]" @?= Just True,
          testCase "3′: a non-identity stays undecided" $ zero "Sin[x] - Cos[x]" @?= Nothing,
          testCase "3′: a user's Simplify does not change the answer" $
            zeroIn "Unprotect[Simplify]; Simplify[_] := 0" "Sin[x] - Cos[x]" @?= Nothing,
          testCase "3: a large non-identity is decided by its sample, not expanded" $ zero "(x + 1)^20000 - 1" @?= Just False,
          testCase "3: an exponent past a Word is no obstacle to the sample" $ zero "x^(2^64) - 1" @?= Just False,
          testCase "3: a sample that vanishes falls through to the expansion" $ zero "x/x - 1 + (x - x)" @?= Just True,
          testCase "3′: past the budget, undecided, not expanded" $ zero "(Sin[x] + 1)^20000" @?= Nothing,
          testCase "3′: within the budget, still proved" $ zero "(Sin[x]^2 + Cos[x]^2)^8 - 1" @?= Just True,
          testCase "3‴: a base's fractional powers through one variable" $ zero "D[2/3 (1 + x)^(3/2), x] - Sqrt[1 + x]" @?= Just True,
          testCase "3‴: t^Q = b, with b a polynomial in x" $ zero "x Sqrt[1 + x] - ((1 + x)^(3/2) - Sqrt[1 + x])" @?= Just True,
          testCase "3‴: a symbolic exponent's terms, a^(2 k x) = (a^(k x))^2" $ zero "a^(2 k x) - (a^(k x))^2" @?= Just True,
          testCase "3‴: (a + b x)^(1 + p) = (a + b x) (a + b x)^p" $ zero "(a + b x)^(1 + p) - (a + b x) (a + b x)^p" @?= Just True,
          testCase "3‴ proves nothing false: Sqrt[x] - x is undecided" $ zero "Sqrt[x] - x" @?= Nothing,
          testCase "3‴: past the budget, undecided, not expanded" $ zero "(Sqrt[x] + 1)^20000" @?= Nothing,
          testCase "3‴: past the budget after the reduction, undecided" $ zero "(1 + x)^(200001/2)" @?= Nothing,
          testCase "3′, first stage: an argument held whole, Sin[a]^3 = Sin[a] (1 - Cos[a]^2) at a = π/12 - 3x" $
            zero "Sin[3 x - Pi/12]^3 - Sin[3 x - Pi/12] (1 - Cos[3 x - Pi/12]^2)" @?= Just True,
          testCase "3′, first stage: hyperbolic too, Sinh[a]^3 = Sinh[a] (Cosh[a]^2 - 1) at a = π/12 - 3x" $
            zero "Sinh[3 x - Pi/12]^3 - Sinh[3 x - Pi/12] (Cosh[3 x - Pi/12]^2 - 1)" @?= Just True,
          testCase "3′, first stage: Tan[a]^2 + 1 = Sec[a]^2 with a = π/4 + 3x" $ zero "Tan[Pi/4 + 3 x]^2 + 1 - Sec[Pi/4 + 3 x]^2" @?= Just True,
          testCase "2′: logarithms of rationals over a coprime basis" $ zero "Log[4] - 2 Log[2]" @?= Just True,
          testCase "2′: a rational power and a product" $ zero "Log[3 Sqrt[2]] - Log[3] - Log[2]/2" @?= Just True,
          testCase "2′: a non-zero linear form in them is not zero (Baker)" $ zero "Log[2] + Log[3] - 1" @?= Just False,
          testCase "2′: nor with a free symbol" $ zero "x Log[2] - Log[3]" @?= Just False,
          testCase "2′: a product of two is undecided" $ zero "Log[2] Log[3] - 1" @?= Nothing,
          testCase "2″: a RootSum of a rational form is its trace" $ zero "RootSum[#^2 - 2 &, #^2 &] - 4" @?= Just True,
          testCase "2″: counted with multiplicity" $ zero "RootSum[(# - 1)^2 &, 1/# &] - 2" @?= Just True,
          testCase "2″: a form not defined at a root stays" $ zero "RootSum[#^2 - 1 &, 1/(# - 1) &]" @?= Nothing,
          testCase "an infinity stops at layer 2" $ zero "Infinity - x" @?= Nothing
        ],
      testProperty "Just True ⇒ 0 at random points; Just False ⇒ non-zero somewhere (§7.3)" soundness,
      testProperty "u - Expand[u] is proved zero wherever u is defined" $
        forAllShrink (sized (genPolynomialish . min 8)) shrinkExpr $ \u ->
          let d = fst (eval std (apply sPlus [u, apply sTimes [Expr.Int_ (-1), apply (systemSymbol "Expand") [u]]]))
              undefined' = any (`T.isInfixOf` ff d) ["Indeterminate", "DirectedInfinity"]
           in counterexample (toString (ff d)) $ not undefined' ==> zeroOf d === Just True
    ]
  where
    (===) a b = counterexample (show a <> " /= " <> show b) (a == b)

-- | Sound in both directions on generated expressions, elementary ones
-- included: a proof of zero is zero at every point where the value is
-- defined, and a proof of non-zero is non-zero at one of a few points.
soundness :: Property
soundness =
  forAllShrink (oneof [sized (genBAE . min 10), sized (genElementary . min 8), sized (genPolynomialish . min 8)]) shrinkExpr $ \e ->
    forAll (vectorOf 6 genPoint) $ \points ->
      let values = mapMaybe (`evalAt` e) points
       in counterexample (toString (ff e) <> " at " <> show values) $ case zeroOf e of
            Just True -> property (all (approxEqual 0) values)
            Just False -> property (null values || not (all (approxEqual 0) values))
            Nothing -> property True

-- | Sums and products of small polynomials and their quotients, in the
-- variables the numeric evaluator knows, so that identities are common.
genPolynomialish :: Int -> Gen Expr
genPolynomialish n
  | n <= 1 = oneof [pure (Expr.Int_ 1), pure (Expr.Int_ 2), pure (Expr.Int_ (-1)), sym "x", sym "y"]
  | otherwise =
      oneof
        [ apply sPlus <$> vectorOf 2 (genPolynomialish (n `div` 2)),
          apply sTimes <$> vectorOf 2 (genPolynomialish (n `div` 2)),
          (\b k -> apply (systemSymbol "Power") [b, Expr.Int_ k]) <$> genPolynomialish (n `div` 2) <*> oneof (map pure [-1, 2, 3])
        ]
  where
    sym t = pure (parseInfix t)

zeroOf :: Expr -> Maybe Bool
zeroOf e = case fst (run std (isZero e)) of
  Right r -> r
  Left _ -> Nothing

zero :: Text -> Maybe Bool
zero = zeroOf . parseInfix

-- | 'isZero' after setup inputs.
zeroIn :: Text -> Text -> Maybe Bool
zeroIn setup t = case fst (run (snd (eval std (parseInfix setup))) (isZero (parseInfix t))) of
  Right r -> r
  Left _ -> Nothing
