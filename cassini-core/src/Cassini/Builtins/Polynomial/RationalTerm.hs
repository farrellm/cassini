{-# LANGUAGE PatternSynonyms #-}

-- | What the polynomial builtins ("Cassini.Builtins.Polynomial",
-- "Cassini.Builtins.Factor") share: the 'Refusal' that leaves a call
-- unevaluated, and the rational term, @c ∏ nᵢ^aᵢ / ∏ dⱼ^bⱼ@, that @Cancel@,
-- @Together@, @PolynomialGCD@, @FactorSquareFree@, @Factor@ and @Apart@ read
-- an input into: each factor as written beside its polynomial, so that a
-- factor no cancellation touched is written back as it was.
module Cassini.Builtins.Polynomial.RationalTerm
  ( -- * Refusals
    Refusal (..),
    Outcome,
    orNot,
    answer,
    lrgexp,

    -- * Polynomials
    P,
    gcdQ,
    integerParts,
    toUniQ,
    fromUniQ,
    coprimeBasis,
    express,
    qBits,
    contentPowerBits,

    -- * Terms
    factorsOf,
    isSum,
    isDenominator,
    isRule,
    isOptions,
    numericQuantity,
    combinable,

    -- * Rational terms
    Factor (..),
    Rat (..),
    polyFactor,
    polyFactors,
    polyProduct,
    times,
    power,
    readTerm,
    readCancelled,
    readSplit,
    cancelFactors,
    untouched,
    writeRat,
    cancel,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (Constant), isNumericFunction, member)
import Cassini.Builtins.Define (message)
import Cassini.Core.Expr (Expr, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (sList, sPower, sRule, sRuleDelayed, systemSymbol)
import Cassini.Eval.Kernel (Kernel, lookupAttributes)
import Cassini.Number (toRational')
import Cassini.Poly.Convert (exponentTerms, fromPolynomial, rationalVariables, reciprocalPower, splitPower, symbolicRoot, toPolynomial, variables)
import Cassini.Poly.GCD (dispatch, gcdFits, gcdRational, rationalContent)
import Cassini.Poly.Multi (Lex, Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Effectful (Eff, (:>))
import GHC.Num.Integer qualified as Integer

-- | A polynomial over ℚ in generalized variables.
type P = Multi Expr Lex Q

-- | Why a computation here gave no answer.
data Refusal
  = -- | Not a polynomial, or not a case the builtin takes.
    NotApplicable
  | -- | A GCD past 'denseDegreeLimit' was needed, where WL 15.0.1 issues
    -- @PolynomialGCD::lrgexp@.
    LargeExponent
  | -- | A refusal WL 15.0.1 explains with a message: the symbol, the tag
    -- and the message's arguments, as @Factor::nmod@ for a denominator
    -- that vanishes modulo the prime.
    Refuse Text Text [Expr]
  deriving stock (Eq)

-- | A builtin's answer, or why there is none.
type Outcome = Either Refusal

-- | 'Nothing' as 'NotApplicable'.
orNot :: Maybe a -> Outcome a
orNot = maybe (Left NotApplicable) Right

-- | An answer, or the input unevaluated, with @PolynomialGCD::lrgexp@ when
-- a GCD was past the dense limit, or the refusal's own message.
answer :: (Kernel :> es) => Outcome Expr -> Eff es (Maybe Expr)
answer = \case
  Right r -> pure (Just r)
  Left NotApplicable -> pure Nothing
  Left LargeExponent -> Nothing <$ lrgexp
  Left (Refuse s tag xs) -> Nothing <$ message s tag xs

-- | @PolynomialGCD::lrgexp@, which WL issues for every builtin whose GCD is
-- past the dense limit: @Cancel@, @Together@ and @FactorSquareFree@ too.
lrgexp :: (Kernel :> es) => Eff es ()
lrgexp = message "PolynomialGCD" "lrgexp" [Sym (systemSymbol "PolynomialGCD")]

-- | The dispatcher's rung's GCD, over ℤ; 'LargeExponent' past
-- 'denseDegreeLimit', where a builtin that needs it stays unevaluated.
gcdQ :: P -> P -> Outcome P
gcdQ p q = if gcdFits p q then Right (gcdRational (dispatch p q) p q) else Left LargeExponent

-- | A polynomial in @x@ alone as a univariate one over ℚ; 'Nothing' if
-- another variable is in it.
toUniQ :: Expr -> P -> Maybe (Uni Q)
toUniQ x p = Uni.fromCoefficients <$> traverse Multi.constantValue (Uni.coefficients (Multi.asRecursive x p))

-- | A univariate polynomial over ℚ as a polynomial in @x@.
fromUniQ :: Expr -> Uni Q -> P
fromUniQ x = Multi.fromRecursive x . Uni.mapCoefficients Multi.constant

-- | The rational content and the primitive integer part, whose leading
-- coefficient is positive; @(0, 0)@ for zero.
integerParts :: P -> (Q, P)
integerParts p = case rationalContent p of
  0 -> (0, p)
  c -> (c, Multi.scale (recip c) p)

-- | The bits of a rational number's numerator and denominator, about.
qBits :: Q -> Integer
qBits (Q c) = toInteger (Integer.integerLog2 (abs (numerator c) + 1) + Integer.integerLog2 (denominator c))

-- | A term's factors.
factorsOf :: Expr -> [Expr]
factorsOf = \case
  Times fs -> fs
  f -> [f]

-- | Whether an expression is a sum.
isSum :: Expr -> Bool
isSum = \case
  Plus _ -> True
  _ -> False

-- | Whether a factor is a denominator: a power with a negative exponent.
isDenominator :: Expr -> Bool
isDenominator = \case
  Power _ (Num e) -> toRational' e < 0
  d -> maybe False ((< 0) . snd) (symbolicRoot d)

-- | Whether an argument is an option, @lhs -> rhs@ or @lhs :> rhs@.
isRule :: Expr -> Bool
isRule = \case
  Call h [_, _] -> h == sRule || h == sRuleDelayed
  _ -> False

-- | Whether an argument is an option or a list of options, nested or not, as
-- WL takes them; an empty list is none.
isOptions :: Expr -> Bool
isOptions = \case
  Call l es@(_ : _) | l == sList -> all isOptions es
  e -> isRule e

-- | Whether an expression is a numeric quantity: a number, a @Constant@
-- symbol, or a @NumericFunction@ of numeric quantities, such as @Sqrt[2]@,
-- @Pi@ or @Sin[1]@. None is a variable to WL.
numericQuantity :: (Kernel :> es) => Expr -> Eff es Bool
numericQuantity = \case
  Num _ -> pure True
  Sym s -> member Constant <$> lookupAttributes s
  App (Sym f) as -> do
    attrs <- lookupAttributes f
    if isNumericFunction attrs then allM numericQuantity (toList as) else pure False
  _ -> pure False

-- | The bits a read power's coefficient may take, 2^22, as 'reductionBits':
-- @(2 + 2 x)^k@ reads as @2^k (1 + x)^k@ only where @2^k@ is within it, and
-- is kept as written past it. Without it @Cancel[(2 + 2 x)^(10^12)]@ ran out
-- of memory computing @2^(10^12)@.
contentPowerBits :: Integer
contentPowerBits = 2 ^ (22 :: Int)

-- | A factor of a rational term: its base as it was written, and its
-- polynomial, if it is one in the term's variables. 'fTouched' says the
-- base is to be written from the polynomial: it took part in a
-- cancellation, or its content was taken out.
data Factor = Factor
  { fExpr :: !Expr,
    fPoly :: !(Maybe P),
    fTouched :: !Bool
  }

-- | @c ∏ nᵢ^aᵢ / ∏ dⱼ^bⱼ@, exponents positive.
data Rat = Rat
  { rCoeff :: !Q,
    rNum :: ![(Factor, Integer)],
    rDen :: ![(Factor, Integer)]
  }

-- | A polynomial as a touched factor.
polyFactor :: P -> Factor
polyFactor p = Factor (fromPolynomial p) (Just p) True

-- | A term read as factors, in the given variables. With @deep@, a sum with
-- a denominator inside, raised to an integer power, is put over one
-- denominator first (@Together@).
--
-- With it, whether a sum's GCD was past the dense limit, which leaves that
-- sum opaque.
readTerm :: Bool -> Vars Expr -> Expr -> (Any, Rat)
readTerm deep vs u = foldlM add (Rat 1 [] []) (factorsOf u)
  where
    add r f = case f of
      Num n -> pure r {rCoeff = r.rCoeff * Q (toRational' n)}
      Power b (Int_ k) -> times r . raise f k <$> base b
      _ | Just (v, k) <- symbolicRoot f, k < 0 -> times r . raise f k <$> base v
      _ -> times r <$> base f
    -- past the budget the power is kept as written, an opaque factor:
    -- Cancel[(2 + 2 x)^(10^12)] is itself, as in WL, not 2^(10^12) (1 + x)^(10^12)
    raise f k b
      | b.rCoeff == 0 || abs b.rCoeff == 1 || qBits b.rCoeff * abs k <= contentPowerBits = power b k
      | otherwise = Rat 1 [(Factor f Nothing False, 1)] []
    base b
      | deep, Call _ ts <- b, combinable b = combine vs ts
      | otherwise = pure (withContent (Factor b (toPolynomial vs b) False))

-- | Whether a factor is a sum with a denominator inside, which a deep
-- 'readTerm' puts over one denominator.
combinable :: Expr -> Bool
combinable = \case
  Plus ts -> any hasDenominator ts
  _ -> False
  where
    hasDenominator t = any isDenominator (factorsOf t) || any combinable (factorsOf t)

-- | A term over one denominator: a sum combined, anything else read deeply.
overOneDenominator :: Vars Expr -> Expr -> (Any, Rat)
overOneDenominator vs = \case
  Plus ts -> combine vs ts
  e -> readTerm True vs e

-- | An expression over one denominator in the given variables, as read and
-- as cancelled: the reading @FactorSquareFree@, @Factor@, @Apart@ and
-- @Together@ start from. 'LargeExponent' if a GCD that either step needs is
-- past 'denseDegreeLimit'; it is the only refusal.
readCancelled :: Vars Expr -> Expr -> Outcome (Rat, Rat)
readCancelled vs e = case overOneDenominator vs e of
  (Any True, _) -> Left LargeExponent
  (_, r0) -> (r0,) <$> cancelFactors r0

-- | 'readCancelled' in the expression's own variables, where a power in a sum
-- whose exponent has terms of both signs is read as a quotient, @E^(a - b)@
-- as @E^a/E^b@, as WL 15.0.1's @Together@, @Factor@ and @FactorSquareFree@
-- read it: @Together[y + E^(a - b)]@ is @(E^a + E^b y)/E^b@. Read as one
-- variable, it would be @E^(a - b)@ or its inverse, whichever the order of
-- the names picks ('symbolicRoot'), and so would the answer's form.
readSplit :: Expr -> Outcome (Rat, Rat)
readSplit e = readCancelled (rationalVariables e') e'
  where
    e' = if mixedInSum e then split e else e
    mixedInSum = \case
      Plus ts -> any mixed ts
      Times fs -> any mixedInSum fs
      Power b (Int_ _) -> mixedInSum b
      _ -> False
    mixed = \case
      Plus ts -> any mixed ts
      Times fs -> any mixed fs
      Power b (Int_ _) -> mixed b
      u -> isJust (splitWithin u)
    split = \case
      Plus ts -> Plus (map split ts)
      Times fs -> Times (concatMap (factorsOf . split) fs)
      Power b (Int_ k) -> Power (split b) (Int_ k)
      u -> maybe u (\(p, q) -> Times [p, q]) (splitWithin u)
    -- past the budget a number in the base would be raised to the exponent's:
    -- 2^(n - 10^10) is kept as written, not 2^n/2^(10^10)
    splitWithin u = do
      guard (numericBits u <= fromInteger contentPowerBits)
      splitPower u
    numericBits = \case
      Power b q -> sum (map baseBits (factorsOf b)) * sum (map numberIn (exponentTerms q))
      _ -> 0
    -- 'splitPower' distributes a number over a sum
    numberIn = \case
      (c, Int_ 1) -> abs c
      (c, m@(Plus _)) -> abs c * sum (map numberIn (exponentTerms m))
      _ -> 0
    baseBits = \case
      Num n -> fromInteger (qBits (Q (toRational' n)))
      Power (Num n) (Num q) -> fromInteger (qBits (Q (toRational' n))) * abs (toRational' q)
      _ -> 0

-- | The factors' polynomials with their exponents; 'Nothing' if one is not a
-- polynomial.
polyFactors :: [(Factor, Integer)] -> Maybe [(P, Integer)]
polyFactors = traverse (\(f, a) -> (,a) <$> f.fPoly)

-- | The product of the factors' polynomials to their exponents; 'Nothing' if
-- one is not a polynomial, or if an exponent would pass a 'Word'.
polyProduct :: [(Factor, Integer)] -> Maybe P
polyProduct = Multi.productChecked <=< polyFactors

-- | A factor alone, its content taken out when it is a sum whose content is
-- not ±1.
withContent :: Factor -> Rat
withContent f = case f.fPoly of
  Just p
    | Multi.termCount p >= 2,
      (c, pp) <- integerParts p,
      abs c /= 1 ->
        Rat c [(polyFactor pp, 1)] []
  Just p | Just c <- Multi.constantValue p -> Rat c [] []
  _ -> Rat 1 [(f, 1)] []

-- | The product of two rational terms, their factors side by side.
times :: Rat -> Rat -> Rat
times (Rat a n d) (Rat b m e) = Rat (a * b) (n <> m) (d <> e)

-- | A rational term to an integer power.
power :: Rat -> Integer -> Rat
power (Rat c n d) k
  | k == 0 = Rat 1 [] []
  | k > 0 = Rat (c ^ k) [(f, a * k) | (f, a) <- n] [(f, a * k) | (f, a) <- d]
  | c == 0 = Rat 1 [(Factor (Int_ 0) Nothing False, k)] []
  | otherwise = Rat (recip c ^ negate k) [(f, a * negate k) | (f, a) <- d] [(f, a * negate k) | (f, a) <- n]

-- | Cancel every pair of a numerator and a denominator factor that share a
-- polynomial factor, until none do. Constant pieces go to the coefficient.
-- 'LargeExponent', its only refusal, if a GCD it needs is past
-- 'denseDegreeLimit'.
--
-- The pairs are searched in order, numerator then denominator, and the
-- first that shares a factor is split; the search then starts again. Each
-- factor carries an id, and a pair found coprime is remembered by its ids,
-- so a search after a split takes a GCD only of pairs with a new factor in
-- them: a pair of unchanged factors is still coprime.
cancelFactors :: Rat -> Outcome Rat
cancelFactors r0 = go Set.empty (Tagged r0.rCoeff (zip [0 ..] r0.rNum) (zip [length r0.rNum ..] r0.rDen)) (length r0.rNum + length r0.rDen)
  where
    go known t next =
      firstPair known t >>= \case
        (_, Nothing) -> Right (Rat t.tCoeff (map snd t.tNum) (map snd t.tDen))
        (known', Just (((p, a), restNum), ((q, b), restDen), g)) ->
          let m = min a b
              -- a factor to the power k, g's share of it cancelled
              piece f k = times (power (withPolynomial (divideExactly f g)) k) (power (withPolynomial g) (k - m))
              Rat c n d = times (piece p a) (power (piece q b) (-1))
              n' = zip [next ..] n
              d' = zip [next + length n ..] d
           in go known' (Tagged (t.tCoeff * c) (restNum <> n') (restDen <> d')) (next + length n + length d)
    firstPair known t = search known [(x, y) | x <- picks t.tNum, y <- picks t.tDen]
    search known = \case
      [] -> Right (known, Nothing)
      (((i, (Factor _ (Just p) _, a)), restNum), ((j, (Factor _ (Just q) _, b)), restDen)) : rest
        | not (Set.member (i, j) known) -> do
            g <- gcdQ p q
            if isNothing (Multi.constantValue g)
              then Right (known, Just (((p, a), restNum), ((q, b), restDen), g))
              else search (Set.insert (i, j) known) rest
      _ : rest -> search known rest

-- | A 'Rat' whose factors carry ids, for 'cancelFactors'.
data Tagged = Tagged
  { tCoeff :: !Q,
    tNum :: ![(Int, (Factor, Integer))],
    tDen :: ![(Int, (Factor, Integer))]
  }

-- | Each element with the others, in order.
picks :: [a] -> [(a, [a])]
picks = \case
  [] -> []
  x : xs -> (x, xs) : [(y, x : ys) | (y, ys) <- picks xs]

-- | A polynomial as a touched factor, its rational content taken out and its
-- leading coefficient made positive.
withPolynomial :: P -> Rat
withPolynomial p = case Multi.constantValue p of
  Just c -> Rat c [] []
  Nothing -> let (c, pp) = integerParts p in Rat c [(polyFactor pp, 1)] []

-- | A combined numerator, as WL writes it: a content of ±1 is left in the
-- sum, whatever its leading coefficient's sign, and any other content is
-- taken out with that sign. @Together[1/(x + 1) - x^2]@ is
-- @(1 - x^2 - x^3)/(1 + x)@, and a numerator @32 + 28 x - 2 x^2@ is
-- @-2 (-16 - 14 x + x^2)@ (WL 15.0.1).
withNumerator :: P -> Rat
withNumerator p = case Multi.constantValue p of
  Just c -> Rat c [] []
  Nothing
    | abs (rationalContent p) == 1 -> Rat 1 [(polyFactor p, 1)] []
    | otherwise -> withPolynomial p

-- | Whether cancelling left a term as it was read: no factor rewritten and
-- none gone.
untouched :: Rat -> Rat -> Bool
untouched before after =
  not (any (fTouched . fst) (after.rNum <> after.rDen))
    && length after.rNum == length before.rNum
    && length after.rDen == length before.rDen

-- | A rational term as an expression: untouched factors as written, touched
-- ones expanded. @-1@ times a single sum is written as the negated sum, as
-- WL's evaluator writes it: @Cancel[(1 - x^2)/(x - 1)]@ is @-1 - x@.
writeRat :: Rat -> Expr
writeRat (Rat c n d) = case (c, n, d) of
  (-1, [(f, 1)], []) | Just p <- f.fPoly, f.fTouched || isSum f.fExpr -> fromPolynomial (S.negate p)
  _ -> mkTimes ([mkRational c.unQ | c /= 1] <> [pow f a | (f, a) <- n] <> [pow f (negate b) | (f, b) <- d])
  where
    pow f k = if k == 1 then f.fExpr else Power f.fExpr (Int_ k)

-- | @Cancel@: each term of a sum on its own; in a term, the common factors
-- of numerator and denominator divided out. A term with nothing to cancel
-- and no content to take out is returned as it is.
--
-- With it, how many terms needed a GCD past the dense limit, which leaves
-- them as they are.
cancel :: Expr -> (Sum Int, Expr)
cancel e = case e of
  Plus ts -> Plus <$> traverse cancel ts
  -- a power alone has nothing to cancel, and WL keeps its content too:
  -- Cancel[(2 + 2 x)^5] is itself, Cancel[(2 + 2 x)^5 y] is 32 (1 + x)^5 y
  Call p _ | p == sPower -> pure e
  _ ->
    let r0 = snd (readTerm False vs e)
     in case cancelFactors r0 >>= cancelReciprocals of
          Right r | not (untouched r0 r) -> pure (writeRat r)
          Right _ -> pure e
          Left _ -> (Sum 1, e)
  where
    -- A sum here is not put over one denominator, so the reciprocal of a
    -- symbolic power in one, x^(-a - b), is a variable of its own: the sum is
    -- no polynomial in x^(a + b), and x^(-2 a - 2 b) is the square
    -- of that variable
    vs = Multi.vars (Set.toAscList (Set.fromList (Multi.varList (rationalVariables e) <> reciprocals)))
    reciprocals = [reciprocalPower v | f <- factorsOf e, u <- Multi.varList (variables (baseOf f)), Just (v, _) <- [symbolicRoot u]]
    baseOf = \case
      Power b (Int_ _) -> b
      f | Just (v, _) <- symbolicRoot f -> v
      f -> f
    -- readTerm puts a factor x^(-a - b) below the line, as x^(a + b); where a
    -- sum has it as a variable of its own, it is above the line, and cancels
    -- with that sum. A factor x^(a + b) is then below the line, as 1/x^(-a - b)
    cancelReciprocals r
      | null up && null down = Right r
      | otherwise = cancelFactors r' <&> \c -> if untouched r' c then r else c
      where
        (up, rDen') = partitionWith asReciprocal r.rDen
        (down, rNum') = partitionWith asReciprocal r.rNum
        r' = r {rNum = rNum' <> up, rDen = rDen' <> down}
    asReciprocal (f, k)
      | v `elem` reciprocals = Left (Factor v (toPolynomial vs v) False, k * j)
      | otherwise = Right (f, k)
      where
        (root, j) = fromMaybe (f.fExpr, 1) (symbolicRoot f.fExpr)
        v = reciprocalPower root

-- | The terms of a sum over one denominator: the least common multiple of
-- their denominators, over a coprime basis of the denominators' factors;
-- the numerator expanded.
--
-- With it, whether a GCD was past the dense limit, which leaves the sum
-- opaque.
combine :: Vars Expr -> [Expr] -> (Any, Rat)
combine vs ts = case traverse (readTerm True vs) ts of
  (Any True, _) -> (Any True, opaque)
  (_, rats) -> case combined rats of
    Right r -> pure r
    Left why -> (Any (why == LargeExponent), opaque)
  where
    opaque = Rat 1 [(Factor (Plus ts) Nothing False, 1)] []

-- | The terms of a sum, read deeply, over one denominator.
combined :: [Rat] -> Outcome Rat
combined rats = do
  -- every factor must be a polynomial for the sum to be combined
  dens <- orNot (traverse (polyFactors . (.rDen)) rats)
  nums <- orNot (traverse (\r -> (r.rCoeff,) <$> polyProduct r.rNum) rats)
  basis <- coprimeBasis (concatMap (map fst) dens)
  -- each term's denominator over the basis, and the unit left over
  let expressed = map (express basis) dens
  let -- each basis element's greatest exponent over the terms
      top = foldl' (zipWith max) (0 <$ basis) (map fst expressed)
  terms <- forM (zip nums expressed) $ \((c, n), (ms, u)) ->
    orNot (Multi.scale (c / u) <$> (Multi.timesChecked n =<< Multi.productChecked (zip basis (zipWith (-) top ms))))
  let summed = foldl' (S.+) S.zero terms
  Right $
    times
      (withNumerator summed)
      (power (foldl' times (Rat 1 [] []) [power (withPolynomial bl) k | (bl, k) <- zip basis top, k > 0]) (-1))

-- | A coprime basis of a list of polynomials: pairwise coprime, normal,
-- non-constant polynomials whose products give each input up to a unit,
-- by repeated splitting on GCDs (factor refinement).
--
-- 'LargeExponent' if a GCD it needs is past 'denseDegreeLimit'.
coprimeBasis :: [P] -> Outcome [P]
coprimeBasis = foldlM insert []
  where
    insert basis p
      | isJust (Multi.constantValue p) = Right basis
      | otherwise = split [] basis
      where
        -- the first element p shares a factor with is split on their GCD
        split _ [] = Right (basis <> [normal p])
        split before (b : after) = do
          g <- gcdQ b p
          if isJust (Multi.constantValue g)
            then split (b : before) after
            else foldlM insert (reverse before <> after) [g, divideExactly b g, divideExactly p g]

-- | A product of polynomials with exponents over a coprime basis that
-- divides each of them: each basis element's exponent, and the constant
-- left over. Each polynomial is expressed alone and the exponents summed,
-- which the basis being coprime makes equal to expressing the product,
-- without building it: @x^(2^64 + 1)@ is @x@ to that exponent, though no
-- monomial could hold it.
express :: [P] -> [(P, Integer)] -> ([Integer], Q)
express basis = foldl' add (0 <$ basis, 1)
  where
    add (es, u) (f, k) = let (es', u') = single f in (zipWith (\e e' -> e + k * e') es es', u * u' ^^ k)
    single f =
      let (rest, counted) = mapAccumL (\q b -> strip b q 0) f basis
       in (counted, fromMaybe 1 (Multi.constantValue rest))
    strip b q k = case E.divide q b of
      Just q' -> strip b q' (k + 1)
      Nothing -> (q, k)
