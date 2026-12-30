{-# LANGUAGE PatternSynonyms #-}

-- | A test-only evaluator of expressions to 'Double' at a point, for the laws
-- that compare values (DESIGN.md §7.3). A heuristic oracle, not a decision
-- procedure, which is why it lives here and the library's zero test has no
-- such layer (§5.6).
module Test.Numeric
  ( evalAt,
    approxEqual,
    genPoint,
  )
where

import Cassini.Core.Expr (Expr, pattern App, pattern Num, pattern Sym)
import Cassini.Core.Symbol (sFactorial, sPlus, sPower, sTimes, symContext, symName)
import Cassini.Number (toRational')
import Data.Map.Strict qualified as Map
import Data.Vector qualified as V
import Numeric.Rounded (Rounded, RoundingMode (TowardNearest), toDouble)
import Test.QuickCheck (Gen, choose)

-- | The value at a point, or 'Nothing' where the expression is undefined
-- there, complex, too large to compare, or too sensitive to rounding to
-- compare. It is evaluated twice, in 'Double' and in 256-bit MPFR
-- ('High'), and the point is skipped where the two disagree by more than
-- 'approxEqual' allows. The value given is the high-precision one.
--
-- The high-precision pass reads a value within 'residue' of zero as an
-- exact zero, which rounding at 256 bits cannot leave that large and which
-- @Cos[3 Pi/2]@ is. So it sees a pole, @0^0@ or @Log[0]@ where the
-- expression has one, where 'Double' sees a value near 10⁻¹⁶ and divides by
-- it. Wherever that difference matters (anything not Lipschitz there, such
-- as a jump, a pole, or the sign that decides @ArcCot@'s branch), the two
-- passes disagree and the point is skipped, so no threshold near a pole or
-- a large argument is listed by hand.
--
-- 'Nothing' too for a value beyond 1e9 anywhere in it, a negative base
-- under a non-integer power, a non-positive power of zero, a factorial of
-- anything but a small natural number, or any head this evaluator does not
-- know. The functions @f@ and @g@ are fixed real functions of their
-- arguments, and @Derivative[n1, …][f]@ and @[g]@ their partial derivatives.
evalAt :: Map Text Double -> Expr -> Maybe Double
evalAt point e = do
  d <- valueIn 0 point e
  h <- toDouble <$> valueIn residue (fromRational . toRational <$> point) e
  guard (approxEqual d h)
  pure h

-- | The high precision: 256 bits, about 77 digits.
type High = Rounded 'TowardNearest 256

-- | Below this, a high-precision value is an exact zero. Rounding at 256
-- bits leaves about 10⁻⁶⁸ of a value up to 1e9, and a nonzero value this
-- small at the generators' points is rare enough that skipping it costs
-- nothing.
residue :: High
residue = 1e-40

-- | 'evalAt' in one precision, reading a value within @eps@ of zero as zero.
valueIn :: (RealFloat a) => a -> Map Text a -> Expr -> Maybe a
valueIn eps point = go
  where
    isZero x = abs x <= eps
    isWhole x = isZero (x - fromInteger (round x))
    -- Every intermediate value is bounded, not just the result, so that
    -- what is compared is in the range 'approxEqual' compares.
    go e = step e >>= \v -> if abs v > 1e9 || isNaN v then Nothing else Just (if isZero v then 0 else v)
    step = \case
      Num n -> Just (fromRational (toRational' n))
      Sym s
        | s.symName == "Pi" && s.symContext == "System`" -> Just pi
        | s.symName == "E" && s.symContext == "System`" -> Just (exp 1)
        | otherwise -> Map.lookup s.symName point
      App (Sym h) as
        | h == sPlus -> sum <$> traverse go (V.toList as)
        | h == sTimes -> product <$> traverse go (V.toList as)
        | h == sPower,
          [b, e] <- V.toList as -> do
            b' <- go b
            e' <- go e
            power b' e'
        | h == sFactorial, [x] <- V.toList as -> go x >>= factorial
        | h.symContext == "System`",
          [x] <- V.toList as,
          Just f <- elementary eps h.symName ->
            go x >>= f
        | h.symName == "f" -> traverse go (V.toList as) <&> \xs -> sin (1.3 * weighted xs)
        | h.symName == "g" -> traverse go (V.toList as) <&> \xs -> cos (0.7 * weighted xs) + 2
      -- Derivative[n1, …, nk][f][a1, …, ak]: f and g are functions of
      -- w = a1 + 2 a2 + …, so the partial derivative is the k-th
      -- derivative in w times 1^n1 2^n2 ….
      App (App (App (Sym d) ns) fs) as
        | d.symName == "Derivative",
          [Sym f] <- V.toList fs,
          Just orders <- traverse order (V.toList ns),
          length orders == V.length as -> do
            w <- weighted <$> traverse go (V.toList as)
            let k = sum orders
                scale = product [fromIntegral i ^ n | (i, n) <- zip [1 :: Int ..] orders]
                shift = fromIntegral k * pi / 2
            case f.symName of
              "f" -> Just (scale * 1.3 ^ k * sin (1.3 * w + shift))
              "g" | k > 0 -> Just (scale * 0.7 ^ k * cos (0.7 * w + shift))
              "g" -> Just (cos (0.7 * w) + 2)
              _ -> Nothing
      _ -> Nothing
    order = \case
      Num n | Just k <- integral (toRational' n), k >= 0 -> Just k
      _ -> Nothing
    integral r = if denominator r == 1 then Just (numerator r) else Nothing
    weighted xs = sum (zipWith (\i x -> fromInteger i * x) [1 ..] xs)
    power b e
      | b == 0 && not (isWhole e && e > 0) = Nothing
      | b < 0 && not (isWhole e) = Nothing
      | isWhole e = Just (b ^^ (round e :: Integer))
      | otherwise = Just (b ** e)
    factorial x
      | isWhole x && x >= 0 && x <= 20 = Just (fromInteger (product [1 .. round x]))
      | otherwise = Nothing

-- | The elementary functions, real-valued: 'Nothing' at a pole, for a
-- logarithm of a non-positive number, and for an inverse outside its real
-- domain, which is widened by @eps@ so that @ArcSin[Sin[Pi/2]]@ is defined
-- in both precisions.
elementary :: (RealFloat a) => a -> Text -> Maybe (a -> Maybe a)
elementary eps = \case
  "Sin" -> total sin
  "Cos" -> total cos
  "Tan" -> Just (\x -> sin x `over` cos x)
  "Cot" -> Just (\x -> cos x `over` sin x)
  "Sec" -> Just (\x -> 1 `over` cos x)
  "Csc" -> Just (\x -> 1 `over` sin x)
  "Sinh" -> total sinh
  "Cosh" -> total cosh
  "Tanh" -> total tanh
  "Coth" -> Just (\x -> cosh x `over` sinh x)
  "Sech" -> total (\x -> 1 / cosh x)
  "Csch" -> Just (\x -> 1 `over` sinh x)
  "ArcSin" -> Just (unit asin)
  "ArcCos" -> Just (unit acos)
  "ArcTan" -> total atan
  "ArcCot" -> Just (\x -> Just (if isZero x then pi / 2 else atan (1 / x)))
  "ArcSec" -> Just (\x -> if isZero x then Nothing else unit acos (1 / x))
  "ArcCsc" -> Just (\x -> if isZero x then Nothing else unit asin (1 / x))
  "ArcSinh" -> total asinh
  "ArcCosh" -> Just arcCosh
  "ArcTanh" -> Just arcTanh
  "ArcCoth" -> Just (\x -> if isZero x then Nothing else arcTanh (1 / x))
  "ArcSech" -> Just (\x -> if isZero x then Nothing else arcCosh (1 / x))
  "ArcCsch" -> Just (\x -> if isZero x then Nothing else Just (asinh (1 / x)))
  "Exp" -> total exp
  "Log" -> Just (\x -> if x > eps then Just (logBase (exp 1) x) else Nothing)
  _ -> Nothing
  where
    total f = Just (Just . f)
    isZero x = abs x <= eps
    over a b = if isZero b then Nothing else Just (a / b)
    arcCosh x = if x < 1 - eps then Nothing else Just (acosh (max 1 x))
    arcTanh x = if abs x >= 1 - eps then Nothing else Just (atanh x)
    unit f x
      | abs x > 1 + eps = Nothing
      | otherwise = Just (f (max (-1) (min 1 x)))

-- | Whether two values agree to a relative tolerance; values that are not
-- finite or are too large to compare meaningfully agree with anything.
approxEqual :: Double -> Double -> Bool
approxEqual a b
  | any (\x -> isNaN x || isInfinite x || abs x > 1e9) [a, b] = True
  | otherwise = abs (a - b) <= 1e-6 * max 1 (max (abs a) (abs b))

-- | A point: a positive value for each symbol of the generators' pool.
genPoint :: Gen (Map Text Double)
genPoint = Map.fromList <$> traverse (\v -> (v,) <$> choose (0.5, 2.5)) ["a", "b", "c", "x", "y", "m", "n"]
