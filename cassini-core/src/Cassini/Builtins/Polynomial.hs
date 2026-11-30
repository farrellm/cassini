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

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Attributes (Attribute (..), isNumericFunction, member)
import Cassini.Builtins.Define (Definition, args, define, down, infinity, number)
import Cassini.Builtins.Held (overList, unary)
import Cassini.Core.Expr (Expr, apply, pattern App, pattern Call, pattern Int_, pattern Num, pattern Str, pattern Sym)
import Cassini.Core.Symbol (sList, sPlus, sPower, sTimes, systemSymbol)
import Cassini.Eval.Kernel (Kernel, lookupAttributes)
import Cassini.Number (toRational')
import Cassini.Poly.Convert (exponentsFit, fromPolynomial, rationalVariables, symbolicPower, toPolynomial, variables)
import Cassini.Poly.Factor (squarefreeRational)
import Cassini.Poly.GCD (Rung (Subresultant), gcdRational, rationalContent)
import Cassini.Poly.Multi (Lex, Multi, Vars, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (discriminantIn, resultantIn)
import Cassini.Simplify.Rational (algebraicExpand)
import Data.Euclidean qualified as E
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Effectful (Eff, (:>))

-- | A polynomial over ℚ in generalized variables.
type P = Multi Expr Lex Rational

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
    -- an input whose exponents could pass a 'Word' stays unevaluated
    single f e = case args e of
      [x] | exponentsFit x -> Just (f x)
      _ -> Nothing

-- * Reading and writing polynomials

-- | The default rung's GCD, over ℤ.
gcdQ :: P -> P -> P
gcdQ = gcdRational Subresultant

-- | Each expression as a polynomial in the generalized variables of all of
-- them; 'Nothing' if one is not a polynomial in them.
polynomials :: [Expr] -> Maybe (Vars Expr, [P])
polynomials es = do
  let vs = Multi.vars (concatMap (varList . variables) es)
      sorted = Multi.vars (Set.toAscList (Set.fromList (varList vs)))
  ps <- traverse (toPolynomial sorted) es
  Just (sorted, ps)

-- | The rational content and the primitive integer part, whose leading
-- coefficient is positive; @(0, 0)@ for zero.
integerParts :: P -> (Rational, P)
integerParts p = case rationalContent p of
  0 -> (0, p)
  c -> (c, Multi.scale (recip c) p)

-- | @c p@ as an expression, @p@ expanded.
scaled :: Rational -> P -> Expr
scaled c p = fromPolynomial (Multi.scale c p)

-- * PolynomialGCD

-- | The GCD of the inputs, with the GCD of their rational contents. Of
-- expanded polynomials it is expanded: @PolynomialGCD[2 x^2 - 2, 4 x + 4]@
-- is @2 + 2 x@ and @PolynomialGCD[x/2, x/3]@ is @x/6@. Of factored ones, or
-- of rational functions, it is taken factor by factor over a coprime basis
-- of their factors and keeps that form: @PolynomialGCD[2 (1 + x) (2 + x),
-- 4 (1 + x)]@ is @2 (1 + x)@, and the GCD of two quotients is the GCD of
-- the numerators over the LCM of the denominators. All as in WL.
polynomialGCD :: [Expr] -> Maybe Expr
polynomialGCD es = do
  guard (not (null es) && all exponentsFit es)
  if all expanded es then expandedGCD es else factoredGCD es
  where
    vs = Multi.vars (Set.toAscList (Set.fromList (concatMap (varList . rationalVariables) es)))
    expanded e = case readTerm False vs e of
      Rat _ [(_, 1)] [] -> True
      Rat _ [] [] -> True
      _ -> False

-- | The GCD of rational functions, factor by factor: on each element of a
-- coprime basis of all their factors, the least net exponent.
factoredGCD :: [Expr] -> Maybe Expr
factoredGCD es = do
  let vs = Multi.vars (Set.toAscList (Set.fromList (concatMap (varList . rationalVariables) es)))
      rats = [readTerm True vs e | e <- es, e /= Int_ 0]
      polys = traverse (\(f, a) -> (,a) <$> f.fPoly)
  sides <- traverse (\r -> (r.rCoeff,,) <$> polys r.rNum <*> polys r.rDen) rats
  case sides of
    [] -> Just (Int_ 0)
    _ -> do
      let basis = map (snd . integerParts) (coprimeBasis (concat [map fst n <> map fst d | (_, n, d) <- sides]))
          exponents = [(k0 * un / ud, zipWith (-) en ed) | (k0, n, d) <- sides, let (en, un) = express basis n, let (ed, ud) = express basis d]
          net = [foldl' min (fromMaybe 0 (listToMaybe ks)) ks | l <- [0 .. length basis - 1], let ks = mapMaybe (listToMaybe . drop l . snd) exponents]
          contents = map (abs . fst) exponents
          c = fromInteger (foldl' gcd 0 (map numerator contents)) / fromInteger (foldl' lcm 1 (map denominator contents))
      Just (writeRat (Rat c [(polyFactor b, k) | (b, k) <- zip basis net, k > 0] [(polyFactor b, negate k) | (b, k) <- zip basis net, k < 0]))

-- | The GCD of expanded polynomials, expanded.
expandedGCD :: [Expr] -> Maybe Expr
expandedGCD es = do
  (_, ps) <- polynomials es
  let g = foldl' gcdQ S.zero ps
      contents = [rationalContent p | p <- ps, not (Multi.isZero p)]
      c = case contents of
        [] -> 0
        cs -> fromInteger (foldl' gcd 0 (map numerator cs)) / fromInteger (foldl' lcm 1 (map denominator cs))
  Just (scaled (abs c) (snd (integerParts g)))

-- * Resultant and Discriminant

-- | @Resultant[p, q, x]@, expanded; unevaluated when @x@ is not a
-- generalized variable, as @Resultant[p, q, x^2]@ or @Resultant[p, q, 3]@ is,
-- which would otherwise read @p@ and @q@ as constants.
resultantRule :: [Expr] -> Maybe Expr
resultantRule = \case
  [p, q, x] -> do
    (vs, ps) <- polynomials [p, q, x]
    -- the eliminated variable must be one, not an expression of them
    guard (x `elem` varList vs)
    case ps of
      [pp, qq, _] -> Just (fromPolynomial (resultantIn x pp qq))
      _ -> Nothing
  _ -> Nothing

-- | @Discriminant[p, x]@, expanded. Of a constant @c ≠ 0@ it is @1/c^2@, as
-- in WL, which is outside the polynomial ring; of 0 it is 0. Unevaluated
-- when @x@ is not a generalized variable, as for @Resultant@.
discriminantRule :: [Expr] -> Maybe Expr
discriminantRule = \case
  [p, x] -> do
    (vs, ps) <- polynomials [p, x]
    guard (x `elem` varList vs)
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
      let wanted = [(b, k * n) | (b, k) <- formExponents form, k * n /= 0]
          bases = map fst (formExponents form)
          matching = [rest | t <- ts, let (es, rest) = splitTerm bases t, sameExponents es wanted]
      Just $ case matching of
        [] -> Int_ 0
        cs -> apply sPlus (map product' cs)
    sameExponents es wanted =
      let total = foldl' (\acc (b, k) -> insertWith b k acc) [] es
       in sortOn fst' [(b, k) | (b, k) <- total, k /= 0] == sortOn fst' wanted
    insertWith b k acc = case break ((== b) . fst) acc of
      (before, (_, k0) : after) -> before <> ((b, k0 + k) : after)
      _ -> (b, k) : acc
    fst' (b, _) = b

product' :: [Expr] -> Expr
product' = \case
  [] -> Int_ 1
  [f] -> f
  fs -> apply sTimes fs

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
      guard (not (any (\f -> isDenominator f && not (freeOf' f base)) rest))
      let n = number (numeric / k)
      Just $ case symbolic of
        [] -> n
        ss -> apply sPlus (n : [apply sTimes [number (recip k), s] | s <- ss])
    classify base f (ss, n, rest) = case f of
      _ | f == base -> (ss, n + 1, rest)
      Call p [b, Num e] | p == sPower, b == base -> (ss, n + toRational' e, rest)
      Call p [b, s] | p == sPower, b == base -> (s : ss, n, rest)
      _ -> (ss, n, f : rest)
    isDenominator = \case
      Call p [_, Num e] | p == sPower -> toRational' e < 0
      d -> maybe False ((< 0) . snd) (symbolicPower d)
    freeOf' u t
      | u == t = False
      | otherwise = case u of
          App g as -> freeOf' g t && all (`freeOf'` t) as
          _ -> True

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
  { rCoeff :: !Rational,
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
      Num n -> r {rCoeff = r.rCoeff * toRational' n}
      Call p [b, Int_ k] | p == sPower -> times r (power (base b) k)
      _ | Just (v, k) <- symbolicPower f, k < 0 -> times r (power (base v) k)
      _ -> times r (base f)
    base b
      | deep, Call p ts <- b, p == sPlus, any hasDenominator ts = combine vs ts
      | otherwise = withContent (Factor b (toPolynomial vs b) False)
    hasDenominator t = any isDenominator (factorsOf t) || any (\case Call p ts | p == sPlus -> any hasDenominator ts; _ -> False) (factorsOf t)
    isDenominator = \case
      Call p [_, Num e] | p == sPower -> toRational' e < 0
      d -> maybe False ((< 0) . snd) (symbolicPower d)

-- | A factor alone, its content taken out when it is a sum whose content is
-- not ±1.
withContent :: Factor -> Rat
withContent f = case f.fPoly of
  Just p
    | length (Multi.toTerms p) >= 2,
      let c = rationalContent p,
      abs c /= 1 ->
        Rat c [(polyFactor (Multi.scale (recip c) p), 1)] []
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
cancelFactors :: Rat -> Rat
cancelFactors r = case firstPair of
  Nothing -> r
  Just (i, j, g) -> cancelFactors (split i j g)
  where
    indexed = zip [0 :: Int ..]
    firstPair =
      listToMaybe
        [ (i, j, g)
        | (i, (Factor _ (Just p) _, _)) <- indexed r.rNum,
          (j, (Factor _ (Just q) _, _)) <- indexed r.rDen,
          let g = gcdQ p q,
          isNothing (Multi.constantValue g)
        ]
    split i j g =
      let (np, a) = at i r.rNum
          (dq, b) = at j r.rDen
          m = min a b
          piece f = fromPoly (exact f g)
          fromPoly p = power (withPolynomial p)
          rest xs k = [x | (l, x) <- indexed xs, l /= k]
          numPart = times (piece np a) (power (withPolynomial g) (a - m))
          denPart = times (piece dq b) (power (withPolynomial g) (b - m))
       in times (Rat r.rCoeff (rest r.rNum i) (rest r.rDen j)) (times numPart (power denPart (-1)))
    at k xs = case drop k xs of
      x : _ -> x
      [] -> (Factor (Int_ 1) Nothing False, 0)
    exact f g = case f.fPoly of
      Just p -> fromMaybe p (E.divide p g)
      Nothing -> S.one

-- | A polynomial as a touched factor, its rational content taken out and its
-- leading coefficient made positive.
withPolynomial :: P -> Rat
withPolynomial p = case Multi.constantValue p of
  Just c -> Rat c [] []
  Nothing -> let c = rationalContent p in Rat c [(polyFactor (Multi.scale (recip c) p), 1)] []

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
  _ -> product' ([number c | c /= 1] <> [pow f a | (f, a) <- n] <> [pow f (negate b) | (f, b) <- d])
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
        r = cancelFactors r0
     in if untouched r0 r then e else writeRat r

-- | @Together@: a sum put over one denominator and cancelled; a term with
-- sums inside that have denominators, those first.
together :: Expr -> Expr
together e =
  let vs = rationalVariables e
      r0 = case e of
        Call p ts | p == sPlus -> combine vs ts
        _ -> readTerm True vs e
      r = cancelFactors r0
   in if untouched r0 r then e else writeRat r

-- | The terms of a sum over one denominator: the least common multiple of
-- their denominators, over a coprime basis of the denominators' factors;
-- the numerator expanded.
combine :: Vars Expr -> [Expr] -> Rat
combine vs ts = fromMaybe opaque $ do
  -- every factor must be a polynomial for the sum to be combined
  dens <- traverse (traverse (\(f, b) -> (,b) <$> f.fPoly) . (.rDen)) rats
  nums <- traverse (\r -> (r.rCoeff,) <$> traverse (\(f, a) -> (S.^ a) <$> f.fPoly) r.rNum) rats
  let basis = coprimeBasis (concatMap (map fst) dens)
      -- each term's denominator over the basis, and the unit left over
      expressed = map (express basis) dens
      top = [foldl' max 0 [ms !! l | (ms, _) <- expressed] | l <- [0 .. length basis - 1]]
      summed =
        foldl'
          (S.+)
          S.zero
          [ Multi.scale (c / u) (foldl' (S.*) S.one ns S.* foldl' (S.*) S.one (zipWith (S.^) basis (zipWith (-) top ms)))
          | ((c, ns), (ms, u)) <- zip nums expressed
          ]
  Just $
    times
      (withNumerator summed)
      (power (foldl' times (Rat 1 [] []) [power (withPolynomial bl) k | (bl, k) <- zip basis top, k > 0]) (-1))
  where
    rats = map (readTerm True vs) ts
    opaque = Rat 1 [(Factor (apply sPlus ts) Nothing False, 1)] []
    (!!) xs k = fromMaybe 0 (listToMaybe (drop k xs))

-- | A coprime basis of a list of polynomials: pairwise coprime, normal,
-- non-constant polynomials whose products give each input up to a unit,
-- by repeated splitting on GCDs (factor refinement).
coprimeBasis :: [P] -> [P]
coprimeBasis = foldl' insert []
  where
    insert basis p
      | isJust (Multi.constantValue p) = basis
      | otherwise = case break (\b -> isNothing (Multi.constantValue (gcdQ b p))) basis of
          (_, []) -> basis <> [normal p]
          (before, b : after) ->
            let g = gcdQ b p
                b' = exactly b g
                p' = exactly p g
             in foldl' insert (before <> after) [g, b', p']
    exactly a b = fromMaybe a (E.divide a b)

-- | A product of polynomials with exponents over a coprime basis: each basis
-- element's exponent, and the constant left over.
express :: [P] -> [(P, Integer)] -> ([Integer], Rational)
express basis fs = (map snd counted, leftover)
  where
    whole = foldl' (S.*) S.one [p S.^ k | (p, k) <- fs]
    (counted, rest) = foldl' (\(acc, q) b -> let (k, q') = strip b q 0 in (acc <> [(b, k)], q')) ([], whole) basis
    strip b q k = case E.divide q b of
      Just q' -> strip b q' (k + 1)
      Nothing -> (k, q)
    leftover = fromMaybe 1 (Multi.constantValue rest)

-- * FactorSquareFree

-- | @FactorSquareFree@: numerator and denominator over one denominator,
-- cancelled, each decomposed by Yun's algorithm, with integer primitive
-- factors and the rational content in front.
factorSquareFree :: Expr -> Expr
factorSquareFree e =
  let vs = rationalVariables e
      Rat c n d = cancelFactors (case e of Call p ts | p == sPlus -> combine vs ts; _ -> readTerm True vs e)
      whole xs = traverse (\(f, a) -> (S.^ a) <$> f.fPoly) xs <&> foldl' (S.*) S.one
   in case (whole n, whole d) of
        (Just top, Just bottom) ->
          let (ut, ft) = decompose top
              (ub, fb) = decompose bottom
              result = Rat (c * ut / ub) ft fb
           in writeRat result
        _ -> e
  where
    decompose p =
      let (u, fs) = squarefreeRational p
          parts = [(rationalContent f, Multi.scale (recip (rationalContent f)) f, k) | (f, k) <- fs]
       in ( u * product [r ^ k | (r, _, k) <- parts],
            [(polyFactor f, toInteger k) | (_, f, k) <- parts]
          )
