{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | The elementary functions: @Sin@ … @Csc@, @Sinh@ … @Csch@, @ArcSin@ …
-- @ArcCsc@, @ArcSinh@ … @ArcCsch@, @Exp@ and @Log@, with the constants @Pi@
-- and @E@ (DESIGN.md §4.11).
--
-- Each head's built-in downvalue is 'simplifyElementary' on its evaluated
-- argument, and each derivative is a built-in subvalue on @Derivative@, so
-- one module holds everything the system knows about a function. A pole is
-- @ComplexInfinity@ and @Log[0]@ is @DirectedInfinity[-1]@, both silent as
-- in WL (§4.7).
module Cassini.Builtins.Elementary (definitions) where

import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Arithmetic (fromSimplified)
import Cassini.Builtins.Define (Definition, define, down, sub)
import Cassini.Core.Expr (Expr, apply, exprArgs, mkApp, mkRational, pattern App, pattern Call, pattern Int_, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (sDerivative, sE, sFunction, sSlot)
import Cassini.Simplify.Elementary (Fn (..), fnOf, fnSymbol, simplifyElementary)
import Data.Vector qualified as V

-- | The elementary heads, @Pi@ and @E@, the other constants WL 15.0.1 gives
-- the attribute @Constant@, and the elementary heads' derivatives. A
-- constant has no value here; the attribute makes it a number to
-- @Variables@ and to the polynomial builtins, as in WL.
definitions :: [Definition]
definitions =
  [define (show fn) [Listable, NumericFunction, Protected] [down (rule fn)] | fn <- universe]
    <> [ define "Pi" [Constant, Protected, ReadProtected] [],
         define "E" [Constant, Protected, ReadProtected] [],
         define "Degree" [Constant, Protected, ReadProtected] [],
         define "GoldenRatio" [Constant, Protected] [],
         define "EulerGamma" [Constant, Protected] [],
         define "Catalan" [Constant, Protected] [],
         define "Glaisher" [Constant, Protected] [],
         define "Khinchin" [Constant, Protected] [],
         define "Derivative" [] [sub (pure . derivativeOf)]
       ]
  where
    rule fn e = maybe (pure Nothing) (fromSimplified e) (simplifyElementary (fnSymbol fn) (exprArgs e))

-- | @Derivative[n][f]@ for an elementary @f@: the table of §4.11 for the
-- first derivative, and for a higher one, the derivative of that pure
-- function.
derivativeOf :: Expr -> Maybe Expr
derivativeOf = \case
  App (Call d [Int_ n]) (V.toList -> [Sym f])
    | d == sDerivative,
      n >= 1,
      Just fn <- fnOf f ->
        let d1 = apply sFunction [derivativeBody fn]
         in Just (if n == 1 then d1 else mkApp (apply sDerivative [Int_ (n - 1)]) (V.singleton d1))
  _ -> Nothing

-- | The body of the first derivative, in @#1@.
derivativeBody :: Fn -> Expr
derivativeBody = \case
  Sin -> f Cos
  Cos -> neg (f Sin)
  Tan -> sq (f Sec)
  Cot -> neg (sq (f Csc))
  Sec -> Times [f Sec, f Tan]
  Csc -> neg (Times [f Cot, f Csc])
  Sinh -> f Cosh
  Cosh -> f Sinh
  Tanh -> sq (f Sech)
  Coth -> neg (sq (f Csch))
  Sech -> neg (Times [f Sech, f Tanh])
  Csch -> neg (Times [f Coth, f Csch])
  ArcSin -> pow (oneMinus (pow slot 2)) (-(1 / 2))
  ArcCos -> neg (derivativeBody ArcSin)
  ArcTan -> pow (onePlus (pow slot 2)) (-1)
  ArcCot -> neg (derivativeBody ArcTan)
  ArcSec -> Times [pow slot (-2), pow (oneMinus (pow slot (-2))) (-(1 / 2))]
  ArcCsc -> neg (derivativeBody ArcSec)
  ArcSinh -> pow (onePlus (pow slot 2)) (-(1 / 2))
  -- not (#^2 - 1)^(-1/2), which has the other sign for # < -1
  ArcCosh -> Times [pow (Plus [Int_ (-1), slot]) (-(1 / 2)), pow (onePlus slot) (-(1 / 2))]
  ArcTanh -> pow (oneMinus (pow slot 2)) (-1)
  ArcCoth -> derivativeBody ArcTanh
  ArcSech -> neg (Times [pow slot (-1), pow (onePlus slot) (-1), pow (Times [oneMinus slot, pow (onePlus slot) (-1)]) (-(1 / 2))])
  ArcCsch -> neg (Times [pow slot (-2), pow (onePlus (pow slot (-2))) (-(1 / 2))])
  Exp -> Power (Sym sE) slot
  Log -> pow slot (-1)
  where
    slot = apply sSlot [Int_ 1]
    f fn = apply (fnSymbol fn) [slot]
    neg x = Times [Int_ (-1), x]
    sq x = pow x 2
    pow x (e :: Rational) = Power x (mkRational e)
    oneMinus x = Plus [Int_ 1, neg x]
    onePlus x = Plus [Int_ 1, x]
