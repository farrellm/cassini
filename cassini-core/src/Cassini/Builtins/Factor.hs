{-# LANGUAGE PatternSynonyms #-}

-- | The factoring builtins (DESIGN.md §5.5, §6.5): @FactorSquareFree@ from
-- milestone 2a, and @Factor@, @Factor[_, Modulus -> p]@ and @Apart@ from
-- milestone 2b, over "Cassini.Poly.Factor" through "Cassini.Poly.Convert".
-- An input is read as "Cassini.Builtins.Polynomial" reads one, and each
-- result form was checked against WL 15.0.1 on 2026-12-03.
--
-- Source: @references/papers/textbooks/cohen2003_*.pdf@ §4.4 (the
-- @Partial_fraction@ procedures, which 'apartIn' follows).
module Cassini.Builtins.Factor (definitions) where

import Cassini.Algebra.Modular (inverseMod)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition, args, define, down, message)
import Cassini.Builtins.Held (overList)
import Cassini.Builtins.Polynomial.RationalTerm (Outcome, P, Rat (..), Refusal (..), answer, cancel, integerParts, isRule, orNot, polyFactor, polyFactors, polyProduct, readCancelled, writeRat)
import Cassini.Core.Expr (Expr, apply, mkRational, mkTimes, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym)
import Cassini.Core.Symbol (sPlus, sPower, sRule, sRuleDelayed, sTimes, systemSymbol)
import Cassini.Eval.Kernel (Kernel)
import Cassini.Number.Integer (isProbablePrime)
import Cassini.Poly.Convert (fromPolynomial, rationalVariables)
import Cassini.Poly.Factor (factorModularMulti, factorRational, squarefreeRational)
import Cassini.Poly.GCD (clearDenominators, contentAndPrimitivePartIn, withinDenseLimit)
import Cassini.Poly.Multi (varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Control.Monad.ST (runST)
import Data.Euclidean qualified as E
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import Effectful (Eff, (:>))

-- | The factoring builtins, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "FactorSquareFree" listable [down (overList (answer . (factorSquareFree <=< arg)))],
    define "Factor" listable [down (overList (answer . factorRule . args))],
    define "Apart" listable [down (overList apartRule)],
    -- an option name, with no rules of its own
    define "Modulus" [Protected] []
  ]
  where
    listable = [Listable, Protected]
    arg e = case args e of
      [x] -> Right x
      _ -> Left NotApplicable

-- * FactorSquareFree

-- | @FactorSquareFree@: numerator and denominator over one denominator,
-- cancelled, each decomposed by Yun's algorithm, with integer primitive
-- factors and the rational content in front. Anything else is returned as
-- it is, but for 'LargeExponent' when the cancellation needs a GCD past the
-- dense limit: WL 15.0.1 leaves @FactorSquareFree[(1 + x^(2^20))/(1 + x)]@
-- unevaluated.
factorSquareFree :: Expr -> Outcome Expr
factorSquareFree e = do
  (_, Rat c n d) <- readCancelled (rationalVariables e) e
  Right . fromMaybe e $ do
    top <- polyProduct n
    bottom <- polyProduct d
    -- Yun's algorithm runs over the recursive view
    guard (withinDenseLimit top && withinDenseLimit bottom)
    let (ut, ft) = decompose top
        (ub, fb) = decompose bottom
    Just (writeRat (Rat (c * ut / ub) ft fb))
  where
    decompose p =
      let (u, fs) = squarefreeRational p
          parts = [(r, f', k) | (f, k) <- fs, let (r, f') = integerParts f]
       in ( u * product [r ^ k | (r, _, k) <- parts],
            [(polyFactor f, toInteger k) | (_, f, k) <- parts]
          )

-- * Factor

-- | @Factor[e]@ and @Factor[e, Modulus -> p]@, the option written with
-- @->@ or @:>@, the first of several taking effect, as in WL 15.0.1. A
-- modulus of 0 is no modulus; a negative one is its absolute value; one
-- that is not a prime leaves the call unevaluated with @Factor::modp@, as
-- in WL; any other option leaves it unevaluated.
factorRule :: [Expr] -> Outcome Expr
factorRule = \case
  [e] -> factorExpr e
  e : opts@(_ : _) | Just moduli <- traverse modulus opts -> case moduli of
    p : _
      | p == 0 -> factorExpr e
      | abs p < 2 || not (isProbablePrime (abs p)) ->
          -- WL's message names the modulus's absolute value
          Left (Refuse "Factor" "modp" [apply sRule [Sym (systemSymbol "Modulus"), Int_ (abs p)]])
      | otherwise -> factorModulo (abs p) e
    [] -> Left NotApplicable
  _ -> Left NotApplicable
  where
    modulus = \case
      Call r [Sym m, Int_ p]
        | (r == sRule || r == sRuleDelayed) && m == systemSymbol "Modulus" -> Just p
      _ -> Nothing

-- | @Factor@ over ℤ: the expression over one denominator, cancelled, and
-- each polynomial factor of numerator and denominator factored completely
-- ("Cassini.Poly.Factor"), the rational content in front. As WL 15.0.1
-- writes it: irreducible factors primitive over ℤ with a positive leading
-- coefficient in lexicographic order over the variables in canonical
-- order, and @-1/d@ times a single sum written as the negated sum over
-- @d@, so @Factor[1 - x]@ is @1 - x@ and @Factor[1/2 - x]@ is
-- @(1 - 2 x)/2@, but @Factor[2 - 2 x]@ is @-2 (-1 + x)@. An expression with
-- a factor that is no polynomial in its variables, or one past the dense
-- limit, is returned as it is; WL factors a polynomial with inexact
-- coefficients, which this does not read.
factorExpr :: Expr -> Outcome Expr
factorExpr e = do
  (_, Rat c n d) <- readCancelled (rationalVariables e) e
  Right . fromMaybe e $ do
    nums <- polyFactors n
    dens <- polyFactors d
    guard (all (withinDenseLimit . fst) (nums <> dens))
    let (un, fn) = factorAll nums
        (ud, fd) = factorAll dens
        coefficient = c * un / ud
    Just (writeFactored coefficient fn fd)

-- | Each factor factored over ℚ: the product of the constants, each to its
-- factor's power, and the irreducible factors with their multiplicities,
-- equal ones as one.
factorAll :: [(P, Integer)] -> (Q, [(P, Integer)])
factorAll fs =
  let parts = [(factorRational f, k) | (f, k) <- fs]
   in ( product [u ^ k | ((u, _), k) <- parts],
        Map.elems (Map.fromListWith (\(g, a) (_, b) -> (g, a + b)) [(Multi.toTerms g, (g, toInteger m * k)) | ((_, gs), k) <- parts, (g, m) <- gs])
      )

-- | A factored rational function as WL writes it: the coefficient, then
-- each factor to its power. @-1/d@ times a single sum to the first power
-- is the negated sum over @d@, as WL writes @Factor[1/2 - x]@.
writeFactored :: Q -> [(P, Integer)] -> [(P, Integer)] -> Expr
writeFactored c nums dens = case (nums, dens) of
  ([(f, 1)], []) | numerator c.unQ == -1, Multi.termCount f >= 2 -> mkTimes [mkRational (1 / fromInteger (denominator c.unQ)), fromPolynomial (S.negate f)]
  _ -> mkTimes ([mkRational c.unQ | c /= 1] <> [factorPower f k | (f, k) <- nums] <> [factorPower f (negate k) | (f, k) <- dens])

-- | A factor to a power, the power written only when it is not one.
factorPower :: P -> Integer -> Expr
factorPower f k = if k == 1 then fromPolynomial f else Power (fromPolynomial f) (Int_ k)

-- | @Factor[e, Modulus -> p]@: numerator and denominator over ℤ, each
-- factored modulo the prime @p@, their common factors cancelled, the
-- quotient of the leading coefficients in front, coefficients in
-- @[0, p)@, as WL 15.0.1 writes @Factor[2 x^2 + 2, Modulus -> 3]@ as
-- @2 (1 + x^2)@. Unevaluated where a denominator vanishes modulo @p@,
-- with @Factor::nmod@ as in WL, past 'denseDegreeLimit', or in several
-- variables past "Cassini.Poly.Factor"'s Kronecker budget.
factorModulo :: Integer -> Expr -> Outcome Expr
factorModulo p e = do
  (_, Rat c n d) <- readCancelled (rationalVariables e) e
  num <- orNot (polyProduct n)
  den <- orNot (polyProduct d)
  let (dn, nz) = clearDenominators (Multi.scale c num)
      (dd, dz) = clearDenominators den
      -- N/D = (nz dd) / (dz dn)
      top = Multi.scale dd nz
      bottom = Multi.scale dn dz
  -- the dense limit, as over ℤ: the Frobenius matrix is square in the degree
  unless (withinDenseLimit top && withinDenseLimit bottom) (Left NotApplicable)
  (un, fn) <- orNot (factorModularMulti p top)
  (ud, fd) <- orNot (factorModularMulti p bottom)
  when (ud `mod` p == 0) (Left (Refuse "Factor" "nmod" [e, Int_ p]))
  let -- each factor's exponent in the numerator less the denominator's
      exps = Map.fromListWith (+) ([(Multi.toTerms g, toInteger k) | (g, k) <- fn] <> [(Multi.toTerms g, negate (toInteger k)) | (g, k) <- fd])
      polys = Map.fromList [(Multi.toTerms g, g) | (g, _) <- fn <> fd]
      lead = (un * inverseMod ud p) `mod` p
      factors = [(Multi.mapCoefficients fromInteger g, k) | (key, k) <- Map.toList exps, k /= 0, Just g <- [Map.lookup key polys]]
  Right $
    if un `mod` p == 0
      then Int_ 0
      else mkTimes ([Int_ lead | lead /= 1 || null factors] <> [factorPower f k | (f, k) <- factors])

-- * Apart

-- | @Apart[e]@ and @Apart[e, x]@: the partial fraction decomposition in
-- @x@, by default the last of the generalized variables in canonical
-- order, as WL 15.0.1 takes it (D43, §5.5). Unevaluated, with
-- @General::ivar@, when @x@ is a number, a sum, a product or a power. When
-- @x@ does not occur every factor of the denominator is free of it, and is
-- factored: @Apart[1/(x^2 - 1), y]@ is @1/((-1 + x) (1 + x))@, as in WL.
-- An option in place of @x@, WL's @Modulus@, leaves it unevaluated: the
-- decomposition modulo a prime is not built, and the rule is no variable.
apartRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
apartRule e = case args e of
  [u] -> answer (apartIn Nothing u)
  -- an option: WL's Modulus, not built (§6.5)
  [_, o] | isRule o -> pure Nothing
  [u, x]
    | validVariable x -> answer (apartIn (Just x) u)
    | otherwise -> Nothing <$ message "General" "ivar" [x]
  _ -> pure Nothing
  where
    validVariable = \case
      Num _ -> False
      Call h _ -> h `notElem` [sPlus, sTimes, sPower]
      _ -> True

-- | The partial fraction decomposition (§5.5): over one denominator and
-- cancelled; the denominator's factors free of @x@ kept as a factor of
-- every term; the rest, which must be polynomials in @x@ alone, factored
-- over ℚ; the polynomial part by division; and the proper part split over
-- the coprime prime powers by the extended Euclidean algorithm, then each
-- prime power by repeated division, as
-- @references/papers/textbooks/cohen2003_*.pdf@ §4.4's
-- @Partial_fraction@ procedures do. The numerator may have other variables
-- in it; a denominator factor's content in @x@ is one of the factors free
-- of it, and a primitive part with @x@ and another variable in it leaves
-- the call unevaluated, since its decomposition needs a coefficient field
-- of rational functions (D43).
--
-- Each term is written as WL writes it: the polynomial part one term per
-- power of @x@, and a term's numerator over ℤ, its content taken out only
-- when it is not one, with its leading coefficient's sign, so
-- @Apart[(x/2 + 1/3)/((x^2 + 1) (x - 1))]@ has the term
-- @(1 - 5 x)/(12 (1 + x^2))@.
apartIn :: Maybe Expr -> Expr -> Outcome Expr
apartIn chosen e = case chosen <|> viaNonEmpty last (varList vs) of
  Nothing -> Right e
  Just x -> do
    (_, Rat c n d) <- readCancelled vs e
    num <- orNot (polyProduct n)
    readDens <- orNot (polyFactors d)
    let hasX f = maybe False (> 0) (Multi.degreeIn x f)
        -- a factor's content in x is free of it, and goes with the outer
        -- factors: 1/(x^2 y - y) is 1/(y (x^2 - 1)), as in WL
        dens = concat [if hasX f then let (cf, pf) = contentAndPrimitivePartIn x f in [(cf, k), (pf, k)] else [(f, k)] | (f, k) <- readDens]
        (inner, outer) = partition (hasX . fst) dens
    unless (all (\(f, _) -> Multi.occurring f == [x]) inner) (Left NotApplicable)
    unless (all (withinDenseLimit . fst) ((num, 1) : inner)) (Left NotApplicable)
    let -- the outer factors, factored, their constants to the coefficient
        (outerContent, outerFactors) = factorAll outer
        (u, irreducibles) = factorAll inner
        primes = [(toUniQ x g, k) | (g, k) <- irreducibles]
        numerator' = Multi.asRecursive x (Multi.scale (c / (u * outerContent)) num)
        denominator' = foldl' (S.*) S.one [g S.^ k | (g, k) <- primes]
        (polynomialPart, remainder) = divideByQ numerator' denominator'
        fractions =
          [ (r, g, j)
          | (g, k) <- primes,
            let powerOf = g S.^ k
                s = inverseIn (E.quot denominator' powerOf) powerOf
                a = snd (divideByQ (remainder S.* Uni.mapCoefficients Multi.constant s) powerOf),
            (r, j) <- byPowers a g k,
            not (Uni.isZero r)
          ]
        outerExprs = [Power (fromPolynomial f) (Int_ (negate k)) | (f, k) <- outerFactors]
        polynomialTerms =
          [ mkTimes (writeNumerator coefficient <> [Power x (Int_ i) | i > 0] <> outerExprs)
          | (i, coefficient) <- zip [0 :: Integer ..] (Uni.coefficients polynomialPart),
            not (Multi.isZero coefficient)
          ]
        fractionTerms =
          [ mkTimes (writeNumerator (Multi.fromRecursive x r) <> outerExprs <> [Power (fromPolynomial (fromUniQ x g)) (Int_ (negate j))])
          | (r, g, j) <- fractions
          ]
    -- a term's numerator can share a factor with the outer ones, which
    -- WL cancels: Apart[1/(x^2 - 1) + 1/(y^2 - 1)] has 1/(2 (-1 + y))
    let cancelled t = if null outerFactors then t else snd (cancel t)
    Right $ case map cancelled (polynomialTerms <> fractionTerms) of
      [] -> Int_ 0
      [t] -> t
      ts -> Plus ts
  where
    vs = rationalVariables e
    -- a polynomial in x alone as a univariate one over ℚ
    toUniQ x g = Uni.mapCoefficients (fromMaybe 0 . Multi.constantValue) (Multi.asRecursive x g)
    fromUniQ :: Expr -> Uni Q -> P
    fromUniQ x g = Multi.fromRecursive x (Uni.mapCoefficients Multi.constant g)

-- | A numerator as WL writes one: over ℤ, its content taken out with its
-- leading coefficient's sign when the content is not one, else left with
-- its sign; the factors to multiply.
writeNumerator :: P -> [Expr]
writeNumerator p =
  let (d, z) = clearDenominators p
      g = foldl' gcd 0 (Multi.coefficients z)
      sign = if Multi.leadingCoefficient z < 0 then -1 else 1
      (k, body) = if g == 1 then (1, z) else (sign * g, Multi.mapCoefficients (`div` (sign * g)) z)
      coefficient = fromInteger k / fromInteger d :: Rational
   in [mkRational coefficient | coefficient /= 1] <> [fromPolynomial (Multi.mapCoefficients fromInteger body) | Multi.mapCoefficients fromInteger body /= (S.one :: P)]

-- | Division of a polynomial over ℚ[others] by a non-zero one over ℚ:
-- quotient and remainder. In place over the dividend's coefficients from
-- the top, each step scaling them by the divisor's rationals. Subtracting
-- each quotient term as a product with the divisor lifted to ℚ[others]
-- multiplied polynomials in the other variables where only rationals
-- are, and grew as the cube of the degree.
divideByQ :: Uni P -> Uni Q -> (Uni P, Uni P)
divideByQ a b
  | da < n = (S.zero, a)
  | otherwise = runST $ do
      r <- V.thaw (V.fromList (Uni.coefficients a))
      qs <- forM [da, da - 1 .. n] $ \i -> do
        t <- Multi.scale inv <$> MV.read r i
        unless (Multi.isZero t) $ forM_ (zip [i - n ..] (take n bs)) $ \(j, bj) ->
          when (bj /= 0) $ MV.modifyM r (\y -> pure $! y S.- Multi.scale bj t) j
        pure t
      rs <- forM [0 .. n - 1] (MV.read r)
      pure (Uni.fromCoefficients (reverse qs), Uni.fromCoefficients rs)
  where
    n = maybe 0 fromIntegral (Uni.degree b) :: Int
    da = maybe (-1) fromIntegral (Uni.degree a) :: Int
    bs = Uni.coefficients b
    inv = recip (Uni.leadingCoefficient b)

-- | The inverse of @a@ modulo @m@ in ℚ[x], for @a@ coprime to @m@, by the
-- extended Euclidean algorithm.
inverseIn :: Uni Q -> Uni Q -> Uni Q
inverseIn a m = fst (Uni.extendedGcd (E.rem a m) m)

-- | @a / g^k@, for @deg a < k deg g@, as @Σ rⱼ / g^j@ with @deg rⱼ < deg g@:
-- each @rⱼ@ with its @j@.
byPowers :: Uni P -> Uni Q -> Integer -> [(Uni P, Integer)]
byPowers a g k
  | k <= 0 = []
  | otherwise = let (q, r) = divideByQ a g in (r, k) : byPowers q g (k - 1)
