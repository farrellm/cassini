{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Polynomial builtins (DESIGN.md §2.2, §6.5): @Expand@, which is Cohen's
-- @Algebraic_expand@ over the evaluator's normal form (§4.12), and from
-- milestone 2a @PolynomialGCD@, @Cancel@, @Together@, @Resultant@,
-- @Discriminant@, @Coefficient@, @Exponent@, @Variables@ and
-- @FactorSquareFree@, and from milestone 2b @Factor@ and @Apart@, over
-- "Cassini.Poly.*" through "Cassini.Poly.Convert".
--
-- Source: @references/papers/textbooks/cohen2003_*.pdf@ §4.4 (the
-- @Partial_fraction@ procedures, which 'apartIn' follows).
--
-- The other algorithms are the polynomial modules', which cite their sources;
-- what is here is WL's surface: which variables an input is read in, and the
-- result forms, each checked against WL 15.0.1 on 2026-11-29 (2a's) and
-- 2026-12-03 (2b's).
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
import Cassini.Algebra.Modular (inverseMod)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..), isNumericFunction, member)
import Cassini.Builtins.Define (Definition, args, define, down, infinity, message)
import Cassini.Builtins.Held (overList, unary)
import Cassini.Core.Expr (Expr, apply, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Str, pattern Sym)
import Cassini.Core.Symbol (sList, sPlus, sPower, sRule, sRuleDelayed, sTimes, systemSymbol)
import Cassini.Eval.Kernel (Kernel, lookupAttributes)
import Cassini.Number (toRational')
import Cassini.Number.Integer (isProbablePrime)
import Cassini.Poly.Convert (fromPolynomial, rationalVariables, symbolicPower, toPolynomial, variables)
import Cassini.Poly.Factor (factorModularMulti, factorRational, squarefreeRational)
import Cassini.Poly.GCD (clearDenominators, contentAndPrimitivePartIn, denseDegreeLimit, dispatch, gcdFits, gcdRational, rationalContent, rationalGcd, withinDenseLimit)
import Cassini.Poly.Multi (Lex, Multi, Vars, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (discriminantIn, resultantIn, resultantLarge)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Simplify.Rational (algebraicExpand)
import Cassini.Structure (freeOf)
import Control.Monad.ST (runST)
import Data.Euclidean qualified as E
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import Effectful (Eff, (:>))
import GHC.Num.Integer qualified as Integer

-- | A polynomial over ℚ in generalized variables.
type P = Multi Expr Lex Q

-- | The polynomial builtins, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "Expand" [Protected] [down (overList (unary algebraicExpand))],
    define "PolynomialGCD" listable [down (answer . polynomialGCD . args)],
    define "Cancel" listable [down (overList (flagged . single cancel))],
    define "Together" listable [down (overList (flagged . single together))],
    define "Resultant" listable [down (pure . resultantRule . args)],
    define "Discriminant" listable [down (pure . discriminantRule . args)],
    define "Coefficient" listable [down coefficientRule],
    define "Exponent" listable [down (pure . exponentRule . args)],
    define "Variables" [Protected] [down variablesRule],
    define "FactorSquareFree" listable [down (overList (answer . (factorSquareFree <=< arg)))],
    define "Factor" listable [down (overList (answer . factorRule . args))],
    define "Apart" listable [down (overList apartRule)],
    -- an option name, with no rules of its own
    define "Modulus" [Protected] []
  ]
  where
    listable = [Listable, Protected]
    single f e = case args e of
      [x] -> Just (f x)
      _ -> Nothing
    arg e = case args e of
      [x] -> Right x
      _ -> Left NotApplicable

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

-- | A result, with a @PolynomialGCD::lrgexp@ for each GCD past the dense
-- limit refused on the way to it: WL 15.0.1 issues one for each term of a
-- sum that @Cancel@ leaves.
flagged :: (Kernel :> es) => Maybe (Sum Int, Expr) -> Eff es (Maybe Expr)
flagged = \case
  Nothing -> pure Nothing
  Just (Sum refused, r) -> Just r <$ replicateM_ refused lrgexp

-- | @PolynomialGCD::lrgexp@, which WL issues for every builtin whose GCD is
-- past the dense limit: @Cancel@, @Together@ and @FactorSquareFree@ too.
lrgexp :: (Kernel :> es) => Eff es ()
lrgexp = message "PolynomialGCD" "lrgexp" [Sym (systemSymbol "PolynomialGCD")]

-- * Reading and writing polynomials

-- | The dispatcher's rung's GCD, over ℤ; 'LargeExponent' past
-- 'denseDegreeLimit', where a builtin that needs it stays unevaluated.
gcdQ :: P -> P -> Outcome P
gcdQ p q = if gcdFits p q then Right (gcdRational (dispatch p q) p q) else Left LargeExponent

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
-- the numerators over the LCM of the denominators. Of a factored input and
-- an expanded one it is written over the factored one's bases as written,
-- by 'mixedGCD'; of more than two of both kinds it is taken pair by pair
-- from the left, so the order matters: @PolynomialGCD[(2 + 2 x)^3, 4 + 4 x,
-- 6 + 6 x]@ is @2 (1 + x)@ and @PolynomialGCD[(2 + 2 x)^3, 6 + 6 x, 4 + 4 x]@
-- is @2 + 2 x@. All as in WL.
--
-- Each input is read once, shallowly, which decides whether it is
-- expanded; an expanded one is then its polynomial already, and a factored
-- one is read again, deeply, only where it has a sum with a denominator
-- inside.
--
-- An option, WL's @Modulus@, leaves it unevaluated: the GCD modulo a prime
-- is not built (§6.5), and read as an operand the rule made the answer 1.
polynomialGCD :: [Expr] -> Outcome Expr
polynomialGCD es = do
  when (null es || any isRule es) (Left NotApplicable)
  let vs = variablesOfAll rationalVariables es
      -- a shallow read combines no sum, so refuses no GCD
      shallow = map (\e -> (e, snd (readTerm False vs e))) es
      isExpanded (e, r) = expanded e r
      -- 0 is expanded: PolynomialGCD[0, (2 + 2 x)^3] is (2 + 2 x)^3
      kinds = [(e, isExpanded s) | s@(e, _) <- shallow]
      factored = do
        let (Any refused, rats) = traverse (\(e, r) -> if any (combinable . (.fExpr) . fst) (r.rNum <> r.rDen) then readTerm True vs e else pure r) [(e, r) | (e, r) <- shallow, e /= Int_ 0]
        -- a sum whose GCD was refused is read opaque, so is no polynomial
        first (\why -> if refused then LargeExponent else why) (factoredGCD rats)
  if
    | all isExpanded shallow ->
        -- x + 1/x is expanded but no polynomial in x: read in variables instead
        maybe (expandedGCD es) polynomialsGCD (traverse (asPolynomial . snd) shallow)
    | any snd kinds -> case kinds of
        [(a, False), (b, True)] -> mixedGCD vs a b `orElse` factored
        [(a, True), (b, False)] -> mixedGCD vs b a `orElse` factored
        -- WL takes more than two pair by pair, from the left
        (a, _) : rest -> foldlM (\acc (e, _) -> polynomialGCD [acc, e]) a rest
        [] -> factored
    | otherwise -> factored
  where
    orElse x y = case x of
      Left NotApplicable -> y
      _ -> x
    -- a number times a factor as written, 2 (1 + x) or 2 (2 + 2 x), is
    -- factored: WL keeps its form, PolynomialGCD[2 (1 + x), 4 (1 + x)] being
    -- 2 (1 + x); a sum whose content was taken out, 2 + 2 x, is expanded; a
    -- power kept as written past 'contentPowerBits' is not, and is no
    -- polynomial
    expanded e = \case
      Rat c [(f, 1)] [] -> not (isIntegerPower f.fExpr) && (c == 1 || (f.fTouched && isSum e) || isNothing f.fPoly)
      Rat _ [] [] -> True
      _ -> False
    isSum = \case
      Call p _ -> p == sPlus
      _ -> False
    asPolynomial = \case
      Rat c [(f, 1)] [] -> Multi.scale c <$> f.fPoly
      Rat c _ _ -> Just (Multi.constant c)

-- | Whether an expression is a power with an integer exponent, which a read
-- keeps as one factor only past 'contentPowerBits'.
isIntegerPower :: Expr -> Bool
isIntegerPower = \case
  Call p [_, Int_ _] -> p == sPower
  _ -> False

-- | The GCD of rational functions, read deeply, factor by factor: on each
-- element of a coprime basis of all their factors, the least net exponent.
factoredGCD :: [Rat] -> Outcome Expr
factoredGCD rats = do
  sides <- orNot (traverse (\r -> (r.rCoeff,,) <$> polyFactors r.rNum <*> polyFactors r.rDen) rats)
  case sides of
    [] -> Right (Int_ 0)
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
      Right (writeRat (Rat c [(polyFactor b, k) | (b, k) <- zip basis net, k > 0] [(polyFactor b, negate k) | (b, k) <- zip basis net, k < 0]))

-- | The GCD of a factored input and an expanded polynomial, written as WL
-- 15.0.1 writes it: over the factored input's bases as written, not their
-- primitive parts. A number @c ≠ 1@ written in the factored input first
-- takes @g₀ = gcd(c, content p)@ out of both. Each base @b@ to the power
-- @k@ then gives, up to @k@ times, while it is not constant, @g = gcd(b, q)@
-- with content @gcd(content b, content q)@, @q@ being what is left of the
-- expanded input, which @g@ then divides. The GCD of the two leftovers'
-- contents completes it, over the factored input's denominators as
-- written.
--
-- So @PolynomialGCD[(2 + 2 x)^3, 4 + 4 x]@ is @2 (2 + 2 x)@,
-- @PolynomialGCD[(6 + 6 x)^2, 4 + 4 x]@ is @2 (2 + 2 x)@,
-- @PolynomialGCD[(2 + 2 x)^3, 6 + 6 x]@ is @2 + 2 x@ but
-- @PolynomialGCD[2 (2 + 2 x), 6 + 6 x]@ is @2 (1 + x)@, as in WL.
--
-- 'NotApplicable', which the factor-by-factor GCD then takes, where a base
-- is no polynomial, where a base's content to its power is past
-- 'contentPowerBits', and where a denominator's content is not ±1. There
-- WL takes contents out as that GCD does:
-- @PolynomialGCD[(2 + 2 x)^2/(3 + 3 y), 4 + 4 x]@ is
-- @(4 (1 + x))/(3 (1 + y))@, but @PolynomialGCD[(2 + 2 x)^3/x, 4 + 4 x]@ is
-- @(2 (2 + 2 x))/x@.
mixedGCD :: Vars Expr -> Expr -> Expr -> Outcome Expr
mixedGCD vs f e = do
  p <- orNot (toPolynomial vs e)
  let c = product [Q (toRational' n) | Num n <- factorsOf f]
      written = [(b, k) | x <- factorsOf f, Just (b, k) <- [asPower x]]
  nums <- orNot (traverse (\(b, k) -> (,k) <$> toPolynomial vs b) [w | w@(_, k) <- written, k > 0])
  dens :: [P] <- orNot (traverse (toPolynomial vs . fst) [w | w@(_, k) <- written, k < 0])
  when (any (\d -> abs (rationalContent d) /= 1) dens) (Left NotApplicable)
  when (any (\(b, k) -> qBits (rationalContent b) * k > contentPowerBits) nums) (Left NotApplicable)
  let g0 = if c == 1 then 1 else rationalGcd [c, rationalContent p]
      -- the factored input's content, before the bases' GCDs take theirs
      fContent = abs (c / g0) * product [abs (rationalContent b) ^ k | (b, k) <- nums]
  (gs, q) <- foldlM (\(gs, q) (b, k) -> first (gs <>) <$> fromBase b k q) ([], Multi.scale (recip g0) p) nums
  let m = rationalGcd [fContent / product [rationalContent g ^ k | (g, k) <- gs], rationalContent q]
      factors = [if k == 1 then fromPolynomial g else apply sPower [fromPolynomial g, Int_ k] | (g, k) <- runs gs]
  Right (mkTimes ([mkRational (g0 * m).unQ | g0 * m /= 1] <> factors <> [apply sPower [b, Int_ k] | (b, k) <- written, k < 0]))
  where
    asPower = \case
      Num _ -> Nothing
      Call p [b, Int_ k] | p == sPower -> Just (b, k)
      x | Just (v, k) <- symbolicPower x, k < 0 -> Just (v, k)
      x -> Just (x, 1)
    -- a base's GCDs with what is left of q, up to k of them; all k at once
    -- when q is 0, which each would leave 0
    fromBase b k q
      | k == 0 = Right ([], q)
      | Multi.isZero q = Right ([(Multi.scale (abs (rationalContent b)) (snd (integerParts b)), k)], q)
      | otherwise = do
          g <- gcdQ b q
          if isJust (Multi.constantValue g)
            then Right ([], q)
            else do
              let g' = Multi.scale (rationalGcd [rationalContent b, rationalContent q]) (snd (integerParts g))
              first ((g', 1) :) <$> fromBase b (k - 1) (divideExactly q g')
    -- equal neighbours as one power
    runs = \case
      (g, a) : (h, b) : rest | g == h -> runs ((g, a + b) : rest)
      g : rest -> g : runs rest
      [] -> []

-- | The GCD of expanded polynomials, expanded.
expandedGCD :: [Expr] -> Outcome Expr
expandedGCD es = polynomialsGCD . snd =<< orNot (polynomials es)

-- | The GCD of polynomials in one layout, with the GCD of their rational
-- contents, expanded.
polynomialsGCD :: [P] -> Outcome Expr
polynomialsGCD ps = do
  g <- foldlM gcdQ S.zero ps
  let c = rationalGcd [rationalContent p | p <- ps, not (Multi.isZero p)]
  Right (scaled c (snd (integerParts g)))

-- * Resultant and Discriminant

-- | @Resultant[p, q, x]@, expanded; unevaluated when @x@ is not a
-- generalized variable, as @Resultant[p, q, x^2]@ or @Resultant[p, q, 3]@ is,
-- which would otherwise read @p@ and @q@ as constants. Sparse, or past the dense limit
-- (DESIGN.md §5.4), one operand is reduced modulo the other by
-- 'resultantLarge', within 'reducible'.
resultantRule :: [Expr] -> Maybe Expr
resultantRule = \case
  [p, q, x] -> do
    (vs, ps) <- polynomials [p, q, x]
    -- the eliminated variable must be one, not an expression of them
    guard (x `elem` varList vs)
    case ps of
      [pp, qq, _]
        -- within the dense limit the subresultant algorithm answers
        -- however long it takes, so the sparse reduction may only be faster
        | withinDenseLimit pp && withinDenseLimit qq -> Just (fromPolynomial (fromMaybe (resultantIn x pp qq) (large pp qq)))
        | otherwise -> fromPolynomial <$> large pp qq
        where
          large = resultantLarge (reducible x) (denseEnough x) withinDenseLimit x
      _ -> Nothing
  _ -> Nothing

-- | Whether 'resultantLarge' should hand an operand to the dense
-- reduction: within the dense limit, and either of degree in @x@ below 2^10
-- or with a term for every 16 degrees. The dense view of a sparse
-- polynomial costs its degree squared a product, so
-- @Resultant[1 + x^(2^40), 1 + x^(2^20 - 1), x]@ ran for minutes there and
-- takes milliseconds by the sparse reduction.
denseEnough :: Expr -> P -> Bool
denseEnough x p =
  withinDenseLimit p
    && let d = fromMaybe 0 (Multi.degreeIn x p) in d < 2 ^ (10 :: Int) || 16 * fromIntegral (Multi.termCount p) >= d

-- | What 'resultantLarge' may build: within the dense limit in every variable
-- but the eliminated one, @x@, whose degree the reduction keeps below the
-- smaller operand's; within 'reductionTerms'; and
-- within a bit budget that depends on whether every coefficient is an
-- integer. The check is on each power as it is made, so it must bound the
-- next product's cost, not only its own size: two powers of @n@ terms
-- multiply in about @n²@ coefficient products. The budgets are measured, not
-- derived: at them, every input tried answers or stays unevaluated within
-- 0.2 s.
reducible :: Expr -> P -> Bool
reducible x p =
  all (\w -> w == x || fromMaybe 0 (Multi.degreeIn w p) < denseDegreeLimit) (varList (Multi.multiVars p))
    && n <= reductionTerms
    && if all (\(Q c) -> denominator c == 1) cs
      then size <= reductionBits && toInteger n * size <= reductionCost
      else size <= reductionFractionBits
  where
    cs = Multi.coefficients p
    n = Multi.termCount p
    size = sum (map qBits cs)

-- | The bits of a rational number's numerator and denominator, about.
qBits :: Q -> Integer
qBits (Q c) = toInteger (Integer.integerLog2 (abs (numerator c) + 1) + Integer.integerLog2 (denominator c))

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
-- @n@ times the form's. @Coefficient[x y + x y^2, x y]@ is 1. A number as
-- the form is no variable: unevaluated, with @Coefficient::ivar@, as in WL,
-- where every term's cofactor of it had made the answer 0.
coefficientRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
coefficientRule call = case args call of
  [_, form@(Num _)] -> Nothing <$ message "Coefficient" "ivar" [form]
  [_, form@(Num _), Num _] -> Nothing <$ message "Coefficient" "ivar" [form]
  [e, form] -> pure (coefficientOf e form 1)
  [e, form, Num n] -> pure (coefficientOf e form (toRational' n))
  _ -> pure Nothing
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
-- @Exponent[(1 + x^2)/(1 + x), x]@ is. An option, WL's @Modulus@, leaves it
-- unevaluated, where it was taken for @h@.
exponentRule :: [Expr] -> Maybe Expr
exponentRule = \case
  [e, form] -> exponentOf e form (Sym (systemSymbol "Max"))
  [e, form, h] | not (isRule h) -> exponentOf e form h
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
--
-- With it, whether a sum's GCD was past the dense limit, which leaves that
-- sum opaque.
readTerm :: Bool -> Vars Expr -> Expr -> (Any, Rat)
readTerm deep vs u = foldlM add (Rat 1 [] []) (factorsOf u)
  where
    add r f = case f of
      Num n -> pure r {rCoeff = r.rCoeff * Q (toRational' n)}
      Call p [b, Int_ k] | p == sPower -> times r . raise f k <$> base b
      _ | Just (v, k) <- symbolicPower f, k < 0 -> times r . raise f k <$> base v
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
  Call p ts | p == sPlus -> any hasDenominator ts
  _ -> False
  where
    hasDenominator t = any isDenominator (factorsOf t) || any combinable (factorsOf t)

-- | A term over one denominator: a sum combined, anything else read deeply.
overOneDenominator :: Vars Expr -> Expr -> (Any, Rat)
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

-- | The bits a read power's coefficient may take, 2^22, as 'reductionBits':
-- @(2 + 2 x)^k@ reads as @2^k (1 + x)^k@ only where @2^k@ is within it, and
-- is kept as written past it. Without it @Cancel[(2 + 2 x)^(10^12)]@ ran out
-- of memory computing @2^(10^12)@.
contentPowerBits :: Integer
contentPowerBits = 2 ^ (22 :: Int)

-- | A rational term to an integer power.
power :: Rat -> Integer -> Rat
power (Rat c n d) k
  | k == 0 = Rat 1 [] []
  | k > 0 = Rat (c ^ k) [(f, a * k) | (f, a) <- n] [(f, a * k) | (f, a) <- d]
  | c == 0 = Rat 1 [(Factor (Int_ 0) Nothing False, k)] []
  | otherwise = Rat (recip c ^ negate k) [(f, a * negate k) | (f, a) <- d] [(f, a * negate k) | (f, a) <- n]

-- | Cancel every pair of a numerator and a denominator factor that share a
-- polynomial factor, until none do. Constant pieces go to the coefficient.
-- 'LargeExponent' if a GCD it needs is past 'denseDegreeLimit'.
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
--
-- With it, how many terms needed a GCD past the dense limit, which leaves
-- them as they are.
cancel :: Expr -> (Sum Int, Expr)
cancel e = case e of
  Call p ts | p == sPlus -> apply sPlus <$> traverse cancel ts
  -- a power alone has nothing to cancel, and WL keeps its content too:
  -- Cancel[(2 + 2 x)^5] is itself, Cancel[(2 + 2 x)^5 y] is 32 (1 + x)^5 y
  Call p _ | p == sPower -> pure e
  _ ->
    let r0 = snd (readTerm False (rationalVariables e) e)
     in case cancelFactors r0 of
          Right r | not (untouched r0 r) -> pure (writeRat r)
          Right _ -> pure e
          Left why -> (Sum (if why == LargeExponent then 1 else 0), e)

-- | @Together@: a sum put over one denominator and cancelled; a term with
-- sums inside that have denominators, those first.
--
-- With it, whether a GCD was past the dense limit, which leaves the input as
-- it is.
together :: Expr -> (Sum Int, Expr)
together e =
  let vs = rationalVariables e
      (refused, r0) = overOneDenominator vs e
   in case cancelFactors r0 of
        _ | getAny refused -> (Sum 1, e)
        Right r | not (untouched r0 r) -> pure (writeRat r)
        Right _ -> pure e
        Left why -> (Sum (if why == LargeExponent then 1 else 0), e)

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
    opaque = Rat 1 [(Factor (apply sPlus ts) Nothing False, 1)] []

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

-- * FactorSquareFree

-- | @FactorSquareFree@: numerator and denominator over one denominator,
-- cancelled, each decomposed by Yun's algorithm, with integer primitive
-- factors and the rational content in front. Anything else is returned as
-- it is, but for 'LargeExponent' when the cancellation needs a GCD past the
-- dense limit: WL 15.0.1 leaves @FactorSquareFree[(1 + x^(2^20))/(1 + x)]@
-- unevaluated.
factorSquareFree :: Expr -> Outcome Expr
factorSquareFree e =
  let vs = rationalVariables e
      (refused, r0) = overOneDenominator vs e
   in case cancelFactors r0 of
        _ | getAny refused -> Left LargeExponent
        Left LargeExponent -> Left LargeExponent
        Right (Rat c n d)
          | Just top <- polyProduct n,
            Just bottom <- polyProduct d,
            -- Yun's algorithm runs over the recursive view
            withinDenseLimit top && withinDenseLimit bottom ->
              let (ut, ft) = decompose top
                  (ub, fb) = decompose bottom
                  result = Rat (c * ut / ub) ft fb
               in Right (writeRat result)
        _ -> Right e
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
factorExpr e =
  let vs = rationalVariables e
      (refused, r0) = overOneDenominator vs e
   in if getAny refused
        then Left LargeExponent
        else case cancelFactors r0 of
          Left why -> if why == LargeExponent then Left why else Right e
          Right (Rat c n d) -> Right . fromMaybe e $ do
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
factorPower f k = if k == 1 then fromPolynomial f else apply sPower [fromPolynomial f, Int_ k]

-- | @Factor[e, Modulus -> p]@: numerator and denominator over ℤ, each
-- factored modulo the prime @p@, their common factors cancelled, the
-- quotient of the leading coefficients in front, coefficients in
-- @[0, p)@, as WL 15.0.1 writes @Factor[2 x^2 + 2, Modulus -> 3]@ as
-- @2 (1 + x^2)@. Unevaluated where a denominator vanishes modulo @p@,
-- with @Factor::nmod@ as in WL, past 'denseDegreeLimit', or in several
-- variables past "Cassini.Poly.Factor"'s Kronecker budget.
factorModulo :: Integer -> Expr -> Outcome Expr
factorModulo p e = do
  let vs = rationalVariables e
      (refused, r0) = overOneDenominator vs e
  when (getAny refused) (Left LargeExponent)
  Rat c n d <- cancelFactors r0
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

-- | Whether an argument is an option, @lhs -> rhs@ or @lhs :> rhs@.
isRule :: Expr -> Bool
isRule = \case
  Call h [_, _] -> h == sRule || h == sRuleDelayed
  _ -> False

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
    let (refused, r0) = overOneDenominator vs e
    when (getAny refused) (Left LargeExponent)
    Rat c n d <- cancelFactors r0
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
        outerExprs = [apply sPower [fromPolynomial f, Int_ (negate k)] | (f, k) <- outerFactors]
        polynomialTerms =
          [ mkTimes (writeNumerator coefficient <> [apply sPower [x, Int_ i] | i > 0] <> outerExprs)
          | (i, coefficient) <- zip [0 :: Integer ..] (Uni.coefficients polynomialPart),
            not (Multi.isZero coefficient)
          ]
        fractionTerms =
          [ mkTimes (writeNumerator (Multi.fromRecursive x r) <> outerExprs <> [apply sPower [fromPolynomial (fromUniQ x g), Int_ (negate j)]])
          | (r, g, j) <- fractions
          ]
    -- a term's numerator can share a factor with the outer ones, which
    -- WL cancels: Apart[1/(x^2 - 1) + 1/(y^2 - 1)] has 1/(2 (-1 + y))
    let cancelled t = if null outerFactors then t else snd (cancel t)
    Right $ case map cancelled (polynomialTerms <> fractionTerms) of
      [] -> Int_ 0
      [t] -> t
      ts -> apply sPlus ts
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
