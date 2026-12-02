{-# LANGUAGE PatternSynonyms #-}

-- | Polynomial builtins (DESIGN.md §2.2, §6.5): @Expand@, which is Cohen's
-- @Algebraic_expand@ over the evaluator's normal form (§4.12), and from
-- milestone 2a @PolynomialGCD@, @Cancel@, @Together@, @Resultant@,
-- @Discriminant@, @Coefficient@, @Exponent@, @Variables@ and
-- @FactorSquareFree@, over "Cassini.Poly.*" through "Cassini.Poly.Convert".
--
-- The algorithms are the polynomial modules', which cite their sources;
-- what is here is WL's surface: which variables an input is read in, and the
-- result forms, each checked against WL 15.0.1 on 2026-11-29.
--
-- * An input is read in all its generalized variables, in
--   'Cassini.Core.Order.compareCanonical' order (§5.1), so
--   @PolynomialGCD[Sin[x]^2 - 1, Sin[x] + 1]@ is @1 + Sin[x]@.
-- * Coefficients are over ℤ in the result: a polynomial result is its
--   rational content times a primitive integer polynomial whose leading
--   coefficient, in lexicographic order over the variables in canonical
--   order, is positive. @PolynomialGCD@ expands that product, as WL does
--   (@2 + 2 x@); @Cancel@, @Together@ and @FactorSquareFree@ keep the content
--   as a factor (@(3 (1 + x))/2@).
-- * @Cancel@ and @Together@ keep the factors they did not touch: only a
--   factor that took part in a cancellation, or a sum whose content is not
--   ±1, is rewritten, so @Cancel[1/((x - 1) (x + 1))]@ is unchanged and
--   @Cancel[(2 - 2 x)/(1 + x)]@ is @-2 (-1 + x)/(1 + x)@.
-- * @Together@ puts a sum over the least common multiple of its terms'
--   denominators, written over a coprime basis of their factors, as WL does:
--   @Together[a/(x^2 - 1) + b/(x - 1)]@ has the denominator
--   @(-1 + x) (1 + x)@ without factoring anything.
module Cassini.Builtins.Polynomial (definitions) where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..), isNumericFunction, member)
import Cassini.Builtins.Define (Definition, args, define, down, infinity)
import Cassini.Builtins.Held (overList, unary)
import Cassini.Core.Expr (Expr, apply, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Str, pattern Sym)
import Cassini.Core.Symbol (sList, sPlus, sPower, sTimes, systemSymbol)
import Cassini.Eval.Kernel (Kernel, lookupAttributes)
import Cassini.Number (toRational')
import Cassini.Poly.Convert (fromPolynomial, rationalVariables, symbolicPower, toPolynomial, variables)
import Cassini.Poly.Factor (squarefreeRational)
import Cassini.Poly.GCD (Rung (Subresultant), gcdFits, gcdRational, rationalContent, rationalGcd, withinDenseLimit)
import Cassini.Poly.Multi (Lex, Multi, Vars, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (discriminantIn, resultantIn, resultantReducing)
import Cassini.Simplify.Rational (algebraicExpand)
import Cassini.Structure (freeOf)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Effectful (Eff, (:>))
import GHC.Num.Integer qualified as Integer

-- | A polynomial over ℚ in generalized variables.
type P = Multi Expr Lex Q

-- | The polynomial builtins, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "Expand" [Protected] [down (overList (unary algebraicExpand))],
    define "PolynomialGCD" listable [down (pure . polynomialGCD . args)],
    define "Cancel" listable [down (overList (pure . single cancel))],
    define "Together" listable [down (overList (pure . single together))],
    define "Resultant" listable [down (pure . resultantRule . args)],
    define "Discriminant" listable [down (pure . discriminantRule . args)],
    define "Coefficient" listable [down (pure . coefficientRule . args)],
    define "Exponent" listable [down (pure . exponentRule . args)],
    define "Variables" [Protected] [down variablesRule],
    define "FactorSquareFree" listable [down (overList (pure . single factorSquareFree))]
  ]
  where
    listable = [Listable, Protected]
    single f e = case args e of
      [x] -> Just (f x)
      _ -> Nothing

-- * Reading and writing polynomials

-- | The default rung's GCD, over ℤ; 'Nothing' past 'denseDegreeLimit',
-- where a builtin that needs it stays unevaluated.
gcdQ :: P -> P -> Maybe P
gcdQ p q = gcdRational Subresultant p q <$ guard (gcdFits p q)

-- | Each expression as a polynomial in the generalized variables of all of
-- them; 'Nothing' if one is not a polynomial in them.
polynomials :: [Expr] -> Maybe (Vars Expr, [P])
polynomials es = do
  let vs = variablesOfAll variables es
  ps <- traverse (toPolynomial vs) es
  Just (vs, ps)

-- | The variables of all the expressions, by one of "Cassini.Poly.Convert"'s
-- readings, in canonical order.
variablesOfAll :: (Expr -> Vars Expr) -> [Expr] -> Vars Expr
variablesOfAll f es = Multi.vars (Set.toAscList (Set.fromList (concatMap (varList . f) es)))

-- | The rational content and the primitive integer part, whose leading
-- coefficient is positive; @(0, 0)@ for zero.
integerParts :: P -> (Q, P)
integerParts p = case rationalContent p of
  0 -> (0, p)
  c -> (c, Multi.scale (recip c) p)

-- | @c p@ as an expression, @p@ expanded.
scaled :: Q -> P -> Expr
scaled c p = fromPolynomial (Multi.scale c p)

-- * PolynomialGCD

-- | The GCD of the inputs, with the GCD of their rational contents. Of
-- expanded polynomials it is expanded: @PolynomialGCD[2 x^2 - 2, 4 x + 4]@
-- is @2 + 2 x@ and @PolynomialGCD[x/2, x/3]@ is @x/6@. Of factored ones, or
-- of rational functions, it is taken factor by factor over a coprime basis
-- of their factors and keeps that form: @PolynomialGCD[2 (1 + x) (2 + x),
-- 4 (1 + x)]@ is @2 (1 + x)@, and the GCD of two quotients is the GCD of
-- the numerators over the LCM of the denominators. All as in WL.
--
-- Each input is read once, shallowly, which decides whether it is
-- expanded; an expanded one is then its polynomial already, and a factored
-- one is read again, deeply, only where it has a sum with a denominator
-- inside.
polynomialGCD :: [Expr] -> Maybe Expr
polynomialGCD es = do
  guard (not (null es))
  let vs = variablesOfAll rationalVariables es
      shallow = map (\e -> (e, readTerm False vs e)) es
  if all (expanded . snd) shallow
    then -- x + 1/x is expanded but no polynomial in x: read in variables instead
      maybe (expandedGCD es) polynomialsGCD (traverse (asPolynomial . snd) shallow)
    else factoredGCD [if any (combinable . (.fExpr) . fst) (r.rNum <> r.rDen) then readTerm True vs e else r | (e, r) <- shallow, e /= Int_ 0]
  where
    expanded = \case
      Rat _ [(_, 1)] [] -> True
      Rat _ [] [] -> True
      _ -> False
    asPolynomial = \case
      Rat c [(f, 1)] [] -> Multi.scale c <$> f.fPoly
      Rat c _ _ -> Just (Multi.constant c)

-- | The GCD of rational functions, read deeply, factor by factor: on each
-- element of a coprime basis of all their factors, the least net exponent.
factoredGCD :: [Rat] -> Maybe Expr
factoredGCD rats = do
  sides <- traverse (\r -> (r.rCoeff,,) <$> polyFactors r.rNum <*> polyFactors r.rDen) rats
  case sides of
    [] -> Just (Int_ 0)
    _ -> do
      basis <- map (snd . integerParts) <$> coprimeBasis (concat [map fst n <> map fst d | (_, n, d) <- sides])
      let exponents =
            [ (k0 * un / ud, zipWith (-) en ed)
            | (k0, n, d) <- sides,
              let (en, un) = express basis n
                  (ed, ud) = express basis d
            ]
      let -- each basis element's least exponent over the inputs
          net = case map snd exponents of
            [] -> 0 <$ basis
            r : rs -> foldl' (zipWith min) r rs
          c = rationalGcd (map fst exponents)
      Just (writeRat (Rat c [(polyFactor b, k) | (b, k) <- zip basis net, k > 0] [(polyFactor b, negate k) | (b, k) <- zip basis net, k < 0]))

-- | The GCD of expanded polynomials, expanded.
expandedGCD :: [Expr] -> Maybe Expr
expandedGCD es = polynomialsGCD . snd =<< polynomials es

-- | The GCD of polynomials in one layout, with the GCD of their rational
-- contents, expanded.
polynomialsGCD :: [P] -> Maybe Expr
polynomialsGCD ps = do
  g <- foldlM gcdQ S.zero ps
  let c = rationalGcd [rationalContent p | p <- ps, not (Multi.isZero p)]
  Just (scaled c (snd (integerParts g)))

-- * Resultant and Discriminant

-- | @Resultant[p, q, x]@, expanded; unevaluated when @x@ is not a
-- generalized variable, as @Resultant[p, q, x^2]@ or @Resultant[p, q, 3]@ is,
-- which would otherwise read @p@ and @q@ as constants. Past the dense limit
-- (DESIGN.md §5.4), one operand is reduced modulo the other by
-- 'resultantReducing', within 'reducible'; both past it stay unevaluated.
resultantRule :: [Expr] -> Maybe Expr
resultantRule = \case
  [p, q, x] -> do
    (vs, ps) <- polynomials [p, q, x]
    -- the eliminated variable must be one, not an expression of them
    guard (x `elem` varList vs)
    case ps of
      [pp, qq, _]
        | withinDenseLimit pp && withinDenseLimit qq -> Just (fromPolynomial (resultantIn x pp qq))
        -- one operand past the dense limit: reduce it modulo the other
        | withinDenseLimit qq -> fromPolynomial <$> resultantReducing reducible x pp qq
        | withinDenseLimit pp -> do
            let degree = fromMaybe 0 . Multi.degreeIn x
                sign = if odd (degree pp) && odd (degree qq) then S.negate else id
            fromPolynomial . sign <$> resultantReducing reducible x qq pp
      _ -> Nothing
  _ -> Nothing

-- | What 'resultantReducing' may build: within the dense limit, which the
-- subresultant algorithm it ends in needs, within 'reductionTerms', and
-- within a bit budget that depends on whether every coefficient is an
-- integer. The check is on each power as it is made, so it must bound the
-- next product's cost, not only its own size: two powers of @n@ terms
-- multiply in about @n²@ coefficient products. The budgets are measured, not
-- derived: at them, every input tried answers or stays unevaluated within
-- 0.2 s.
reducible :: P -> Bool
reducible p =
  withinDenseLimit p
    && n <= reductionTerms
    && if all (\(Q c) -> denominator c == 1) cs
      then size <= reductionBits && toInteger n * size <= reductionCost
      else size <= reductionFractionBits
  where
    cs = Multi.coefficients p
    n = Multi.termCount p
    size = sum (map bits cs)
    bits (Q c) = toInteger (Integer.integerLog2 (abs (numerator c) + 1) + Integer.integerLog2 (denominator c))

-- | The terms a reduced power may have, 2^10: @x^(2^40)@ modulo
-- @x^2 + y + 1@ is @(-1 - y)^(2^39)@, with @2^39 + 1@.
reductionTerms :: Int
reductionTerms = 2 ^ (10 :: Int)

-- | The bits a reduced power's integer coefficients may take, 2^22 (512 KiB):
-- @x^(2^40)@ modulo @x - 2@ is @2^(2^40)@, and @Resultant[x^(2^20) + 1, x - 2, x]@
-- is @2^(2^20) + 1@, which this admits, as WL 15.0.1 computes it. One large
-- integer multiplies in GMP's subquadratic time: @2^(2^22) + 1@ takes 0.2 s.
reductionBits :: Integer
reductionBits = 2 ^ (22 :: Int)

-- | The bound on terms times bits for integer coefficients, 2^25. Many
-- mid-sized coefficients multiply pairwise in schoolbook time, so a power of
-- 31 terms within 'reductionBits' took 0.45 s to refuse at 2^27; at 2^25 it
-- takes 0.1 s, and a single coefficient still gets all of 'reductionBits'.
reductionCost :: Integer
reductionCost = 2 ^ (25 :: Int)

-- | The bits a reduced power may take when a coefficient is a fraction, 2^17
-- (16 KiB). Every product reduces its fractions by a GCD, which GMP computes
-- far more slowly than a product: at 2^19, @x^(2^40)@ modulo
-- @x^2 + 3/7 x y + 5/11 y + 1/3@ took 2.3 s to refuse; at 2^17 it takes 0.1 s.
reductionFractionBits :: Integer
reductionFractionBits = 2 ^ (17 :: Int)

-- | @Discriminant[p, x]@, expanded. Of a constant @c ≠ 0@ it is @1/c^2@, as
-- in WL, which is outside the polynomial ring; of 0 it is 0. Unevaluated
-- when @x@ is not a generalized variable, as for @Resultant@.
discriminantRule :: [Expr] -> Maybe Expr
discriminantRule = \case
  [p, x] -> do
    (vs, ps) <- polynomials [p, x]
    guard (x `elem` varList vs && all withinDenseLimit ps)
    pp <- viaNonEmpty head ps
    Just $ case discriminantIn x pp of
      Just d -> fromPolynomial d
      Nothing
        | Multi.isZero pp -> Int_ 0
        | otherwise -> apply sPower [fromPolynomial pp, Int_ (-2)]
  _ -> Nothing

-- * Coefficient and Exponent

-- | The terms of the expansion; 'Nothing' if expanding is undefined.
expandedTerms :: Expr -> Maybe [Expr]
expandedTerms e = case algebraicExpand e of
  Left _ -> Nothing
  Right (Call p ts) | p == sPlus -> Just ts
  Right (Int_ 0) -> Just []
  Right t -> Just [t]

-- | A term's factors.
factorsOf :: Expr -> [Expr]
factorsOf = \case
  Call t fs | t == sTimes -> fs
  f -> [f]

-- | A form as bases with rational exponents: @x^2 y@ is @x ↦ 2, y ↦ 1@.
formExponents :: Expr -> [(Expr, Rational)]
formExponents form = map one (factorsOf form)
  where
    one = \case
      Call p [b, Num e] | p == sPower -> (b, toRational' e)
      f -> (f, 1)

-- | A term split by bases: each base's rational exponent in it, and the
-- factors that are no power of a base.
splitTerm :: [Expr] -> Expr -> ([(Expr, Rational)], [Expr])
splitTerm bases t = foldr step ([], []) (factorsOf t)
  where
    step f (es, rest) = case f of
      _ | f `elem` bases -> ((f, 1) : es, rest)
      Call p [b, Num e] | p == sPower, b `elem` bases -> ((b, toRational' e) : es, rest)
      _ -> (es, f : rest)

-- | @Coefficient[expr, form, n]@: the sum of the cofactors of @form^n@ over
-- the terms of the expansion whose powers of the form's bases are exactly
-- @n@ times the form's. @Coefficient[x y + x y^2, x y]@ is 1.
coefficientRule :: [Expr] -> Maybe Expr
coefficientRule = \case
  [e, form] -> coefficientOf e form 1
  [e, form, Num n] -> coefficientOf e form (toRational' n)
  _ -> Nothing
  where
    coefficientOf e form n = do
      ts <- expandedTerms e
      let exps = formExponents form
          wanted = Map.fromList [(b, k * n) | (b, k) <- exps, k * n /= 0]
          bases = map fst exps
          matching = [rest | t <- ts, let (es, rest) = splitTerm bases t, Map.filter (/= 0) (Map.fromListWith (+) es) == wanted]
      Just $ case matching of
        [] -> Int_ 0
        cs -> apply sPlus (map mkTimes cs)

-- | @Exponent[expr, form, h]@: @h@ applied to the distinct exponents of the
-- form in the terms of the expansion, @Max@ by default; of 0, @h[]@, which
-- for @Max@ is @-Infinity@ (@Exponent[0, x, List]@ is @{}@, as in WL).
-- Any other factor counts as a coefficient, as in WL
-- (@Exponent[1 + x^x^x, x^x, List]@ is @{0}@), except a denominator that
-- contains the form, which leaves the call unevaluated, as WL's
-- @Exponent[(1 + x^2)/(1 + x), x]@ is.
exponentRule :: [Expr] -> Maybe Expr
exponentRule = \case
  [e, form] -> exponentOf e form (Sym (systemSymbol "Max"))
  [e, form, h] -> exponentOf e form h
  _ -> Nothing
  where
    exponentOf e form h
      | e == Int_ 0 = Just (if h == Sym (systemSymbol "Max") then infinity (-1) else App h mempty)
      | otherwise = do
          (base, k) <- formBase form
          ts <- expandedTerms e
          exps <- traverse (termExponent base k) ts
          Just (App h (fromList (ordNub (sort exps))))
    formBase form = case form of
      Call p [b, Num k] | p == sPower, toRational' k /= 0 -> Just (b, toRational' k)
      Call p _ | p == sPlus || p == sTimes -> Nothing
      _ -> Just (form, 1)
    termExponent base k t = do
      let (symbolic, numeric, rest) = foldr (classify base) ([], 0, []) (factorsOf t)
      guard (not (any (\f -> isDenominator f && not (freeOf f base)) rest))
      let n = mkRational (numeric / k)
      Just $ case symbolic of
        [] -> n
        ss -> apply sPlus (n : [apply sTimes [mkRational (recip k), s] | s <- ss])
    classify base f (ss, n, rest) = case f of
      _ | f == base -> (ss, n + 1, rest)
      Call p [b, Num e] | p == sPower, b == base -> (ss, n + toRational' e, rest)
      Call p [b, s] | p == sPower, b == base -> (s : ss, n, rest)
      _ -> (ss, n, f : rest)

-- | Whether a factor is a denominator: a power with a negative exponent.
isDenominator :: Expr -> Bool
isDenominator = \case
  Call p [_, Num e] | p == sPower -> toRational' e < 0
  d -> maybe False ((< 0) . snd) (symbolicPower d)

-- * Variables

-- | @Variables[expr]@: the generalized variables inside sums, products,
-- lists and rational powers, in canonical order. A numeric quantity (a
-- number, a @Constant@ symbol, a @NumericFunction@ of numeric quantities)
-- has none, nor has a string, a relation, a rule or a logic connective; a
-- power with a non-rational exponent is a variable unless its base is
-- numeric. All as in WL: @Variables[E^x + x]@ is @{x}@ and
-- @Variables[x^n]@ is @{x^n}@.
variablesRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
variablesRule e = case args e of
  [x] -> Just . apply sList . Set.toAscList <$> go x
  _ -> pure Nothing
  where
    go u = case u of
      Num _ -> pure Set.empty
      Str _ -> pure Set.empty
      Call h ts | h == sPlus || h == sTimes || h == sList -> Set.unions <$> traverse go ts
      Call h [b, Num _] | h == sPower -> go b
      Call h [b, e'] | h == sPower -> do
        vb <- go b
        nb <- numeric b
        if nb || Set.null vb
          then pure Set.empty
          else
            -- b^(2 c + 2 d + 1) is (b^c)^2 (b^d)^2 b, as WL reads it
            Set.unions
              <$> traverse
                ( \case
                    Num _ -> pure vb
                    t -> pure (Set.singleton (apply sPower [b, withoutCoefficient t]))
                )
                (summands e')
      Call h _ | h `elem` relations -> pure Set.empty
      _ -> numeric u <&> \n -> if n then Set.empty else Set.singleton u
    numeric u = case u of
      Num _ -> pure True
      Sym s -> member Constant <$> lookupAttributes s
      App (Sym f) as -> do
        attrs <- lookupAttributes f
        if isNumericFunction attrs then allM numeric (toList as) else pure False
      _ -> pure False
    summands = \case
      Call p ts | p == sPlus -> ts
      t -> [t]
    withoutCoefficient = \case
      Call t (Num _ : [f]) | t == sTimes -> f
      Call t (Num _ : fs) | t == sTimes -> apply sTimes fs
      t -> t
    relations = map systemSymbol ["Equal", "Unequal", "Less", "Greater", "LessEqual", "GreaterEqual", "And", "Or", "Not", "Rule", "RuleDelayed"]

-- * Cancel and Together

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

-- | Whether cancelling left a term as it was read: no factor rewritten and
-- none gone.
untouched :: Rat -> Rat -> Bool
untouched before after =
  not (any (fTouched . fst) (after.rNum <> after.rDen))
    && length after.rNum == length before.rNum
    && length after.rDen == length before.rDen

-- | A polynomial as a touched factor.
polyFactor :: P -> Factor
polyFactor p = Factor (fromPolynomial p) (Just p) True

-- | A term read as factors, in the given variables. With @deep@, a sum with
-- a denominator inside, raised to an integer power, is put over one
-- denominator first (@Together@).
readTerm :: Bool -> Vars Expr -> Expr -> Rat
readTerm deep vs u = foldl' add (Rat 1 [] []) (factorsOf u)
  where
    add r f = case f of
      Num n -> r {rCoeff = r.rCoeff * Q (toRational' n)}
      Call p [b, Int_ k] | p == sPower -> times r (power (base b) k)
      _ | Just (v, k) <- symbolicPower f, k < 0 -> times r (power (base v) k)
      _ -> times r (base f)
    base b
      | deep, Call _ ts <- b, combinable b = combine vs ts
      | otherwise = withContent (Factor b (toPolynomial vs b) False)

-- | Whether a factor is a sum with a denominator inside, which a deep
-- 'readTerm' puts over one denominator.
combinable :: Expr -> Bool
combinable = \case
  Call p ts | p == sPlus -> any hasDenominator ts
  _ -> False
  where
    hasDenominator t = any isDenominator (factorsOf t) || any combinable (factorsOf t)

-- | A term over one denominator: a sum combined, anything else read deeply.
overOneDenominator :: Vars Expr -> Expr -> Rat
overOneDenominator vs = \case
  Call p ts | p == sPlus -> combine vs ts
  e -> readTerm True vs e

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
-- 'Nothing' if a GCD it needs is past 'denseDegreeLimit'.
--
-- The pairs are searched in order, numerator then denominator, and the
-- first that shares a factor is split; the search then starts again. Each
-- factor carries an id, and a pair found coprime is remembered by its ids,
-- so a search after a split takes a GCD only of pairs with a new factor in
-- them: a pair of unchanged factors is still coprime.
cancelFactors :: Rat -> Maybe Rat
cancelFactors r0 = go Set.empty (Tagged r0.rCoeff (zip [0 ..] r0.rNum) (zip [length r0.rNum ..] r0.rDen)) (length r0.rNum + length r0.rDen)
  where
    go known t next =
      firstPair known t >>= \case
        (_, Nothing) -> Just (Rat t.tCoeff (map snd t.tNum) (map snd t.tDen))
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
      [] -> Just (known, Nothing)
      (((i, (Factor _ (Just p) _, a)), restNum), ((j, (Factor _ (Just q) _, b)), restDen)) : rest
        | not (Set.member (i, j) known) -> do
            g <- gcdQ p q
            if isNothing (Multi.constantValue g)
              then Just (known, Just (((p, a), restNum), ((q, b), restDen), g))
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

-- | A rational term as an expression: untouched factors as written, touched
-- ones expanded. @-1@ times a single sum is written as the negated sum, as
-- WL's evaluator writes it: @Cancel[(1 - x^2)/(x - 1)]@ is @-1 - x@.
writeRat :: Rat -> Expr
writeRat (Rat c n d) = case (c, n, d) of
  (-1, [(f, 1)], []) | Just p <- f.fPoly, f.fTouched || isSum f.fExpr -> fromPolynomial (S.negate p)
  _ -> mkTimes ([mkRational c.unQ | c /= 1] <> [pow f a | (f, a) <- n] <> [pow f (negate b) | (f, b) <- d])
  where
    pow f k = if k == 1 then f.fExpr else apply sPower [f.fExpr, Int_ k]
    isSum = \case
      Call p _ -> p == sPlus
      _ -> False

-- | @Cancel@: each term of a sum on its own; in a term, the common factors
-- of numerator and denominator divided out. A term with nothing to cancel
-- and no content to take out is returned as it is.
cancel :: Expr -> Expr
cancel e = case e of
  Call p ts | p == sPlus -> apply sPlus (map cancel ts)
  _ ->
    let r0 = readTerm False (rationalVariables e) e
     in case cancelFactors r0 of
          Just r | not (untouched r0 r) -> writeRat r
          _ -> e

-- | @Together@: a sum put over one denominator and cancelled; a term with
-- sums inside that have denominators, those first.
together :: Expr -> Expr
together e =
  let vs = rationalVariables e
      r0 = overOneDenominator vs e
   in case cancelFactors r0 of
        Just r | not (untouched r0 r) -> writeRat r
        _ -> e

-- | The terms of a sum over one denominator: the least common multiple of
-- their denominators, over a coprime basis of the denominators' factors;
-- the numerator expanded.
combine :: Vars Expr -> [Expr] -> Rat
combine vs ts = fromMaybe opaque $ do
  -- every factor must be a polynomial for the sum to be combined
  dens <- traverse (polyFactors . (.rDen)) rats
  nums <- traverse (\r -> (r.rCoeff,) <$> polyProduct r.rNum) rats
  basis <- coprimeBasis (concatMap (map fst) dens)
  -- each term's denominator over the basis, and the unit left over
  let expressed = map (express basis) dens
  let -- each basis element's greatest exponent over the terms
      top = foldl' (zipWith max) (0 <$ basis) (map fst expressed)
  terms <- forM (zip nums expressed) $ \((c, n), (ms, u)) ->
    Multi.scale (c / u) <$> (Multi.timesChecked n =<< Multi.productChecked (zip basis (zipWith (-) top ms)))
  let summed = foldl' (S.+) S.zero terms
  Just $
    times
      (withNumerator summed)
      (power (foldl' times (Rat 1 [] []) [power (withPolynomial bl) k | (bl, k) <- zip basis top, k > 0]) (-1))
  where
    rats = map (readTerm True vs) ts
    opaque = Rat 1 [(Factor (apply sPlus ts) Nothing False, 1)] []

-- | A coprime basis of a list of polynomials: pairwise coprime, normal,
-- non-constant polynomials whose products give each input up to a unit,
-- by repeated splitting on GCDs (factor refinement).
--
-- 'Nothing' if a GCD it needs is past 'denseDegreeLimit'.
coprimeBasis :: [P] -> Maybe [P]
coprimeBasis = foldlM insert []
  where
    insert basis p
      | isJust (Multi.constantValue p) = Just basis
      | otherwise = split [] basis
      where
        -- the first element p shares a factor with is split on their GCD
        split _ [] = Just (basis <> [normal p])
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

-- * FactorSquareFree

-- | @FactorSquareFree@: numerator and denominator over one denominator,
-- cancelled, each decomposed by Yun's algorithm, with integer primitive
-- factors and the rational content in front.
factorSquareFree :: Expr -> Expr
factorSquareFree e =
  let vs = rationalVariables e
   in case cancelFactors (overOneDenominator vs e) of
        Just (Rat c n d)
          | Just top <- polyProduct n,
            Just bottom <- polyProduct d,
            -- Yun's algorithm runs over the recursive view
            withinDenseLimit top && withinDenseLimit bottom ->
              let (ut, ft) = decompose top
                  (ub, fb) = decompose bottom
                  result = Rat (c * ut / ub) ft fb
               in writeRat result
        _ -> e
  where
    decompose p =
      let (u, fs) = squarefreeRational p
          parts = [(r, f', k) | (f, k) <- fs, let (r, f') = integerParts f]
       in ( u * product [r ^ k | (r, _, k) <- parts],
            [(polyFactor f, toInteger k) | (_, f, k) <- parts]
          )
