{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE PatternSynonyms #-}

-- | @GroebnerBasis@ and @PolynomialReduce@ (DESIGN.md §6.1, §6.5), over
-- "Cassini.Groebner". What is here is WL's surface, each form checked
-- against WL 15.0.1 through the Wolfram Cloud MCP on 2026-12-13.
--
-- * @GroebnerBasis[polys, vars]@ is the reduced basis in lexicographic order
--   with @vars@ first, as given; a generalized variable of @polys@ not among
--   them follows, in canonical order (§5.1), as a variable, not a
--   coefficient: @GroebnerBasis[{a x, x - 1}, {x}]@ is @{a, -1 + x}@.
--   Each element is a primitive polynomial over ℤ with a positive leading
--   coefficient, and the list ascends by leading monomial:
--   @GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}]@ is
--   @{-1 + 2 y^2, x - y}@. With no @vars@, every generalized variable is
--   one, in canonical order. An equation stands for its difference.
-- * A constant symbol, such as @Pi@ or @E@, is a coefficient, the
--   constants independent, as in WL: @GroebnerBasis[{Pi x - 1, x - 1}]@ is
--   @{1}@. WL's written form over them depends on its computation's path,
--   so only @{1}@, @{}@ after elimination, and the basis of one polynomial
--   are given ('constantBasis'); a compound numeric quantity, such as
--   @Log[2]@, which WL relates to others, leaves the call unevaluated.
-- * @GroebnerBasis[polys, vars, elims]@ eliminates @elims@: the elements,
--   in lexicographic order with @elims@ first, free of them. Any other
--   order with @elims@ issues @GroebnerBasis::elmvar@, unevaluated.
-- * @MonomialOrder@ takes @Lexicographic@, @DegreeLexicographic@ and
--   @DegreeReverseLexicographic@, §5.2's three orders. Any other option
--   leaves the call unevaluated. Options may be in a list, and the first of
--   two for one name counts.
-- * @PolynomialReduce[p, divisors, vars]@ is @{quotients, remainder}@ by
--   Cohen's Figure 8.1, which agrees with WL on every example of Cohen's §8.1.
--   A generalized variable not in @vars@ is a coefficient there, from ℚ of
--   them: @PolynomialReduce[x, {a x - 1}, {x}]@ is @{{1/a}, 1/a}@. A
--   coefficient that is not a number is written as its numerator's rational
--   content times its primitive part, over its denominator's. With no
--   @vars@ every generalized variable is one but the numeric quantities,
--   such as @Sqrt[2]@ and @Pi@, which are coefficients. A coefficient that
--   'isZero' shows to be 0 is dropped before anything is divided by it.
--
-- An input that is no polynomial in its generalized variables leaves the
-- call unevaluated, and so does one with a reciprocal among them, such as
-- @1/x@ or @E^(-x)@, except a power whose exponent is a
-- sum ('tiedReciprocal'), and except as a coefficient in @PolynomialReduce@ that no
-- other variable is a power of the base of, which WL 15.0.1 reads as a
-- coefficient of its own: @PolynomialReduce[1/x + y, {y - 1}, {y}]@ is
-- @{{1}, 1 + x^(-1)}@. @GroebnerBasis@ refuses a power with a fractional
-- exponent, such as @Sqrt[x]@ or @E^(x/2)@, for the same reason, which
-- @PolynomialReduce@ reads as a coefficient as WL does; one that is an equation, an inequation, a conjunction or a
-- disjunction leaves it unevaluated with @::poly@, as WL does, or for
-- @PolynomialReduce@'s first argument @::poly2@. WL reads @x^-1@ as a variable related to @x@:
-- @GroebnerBasis[{1/x + y, x - 1}, {x, y}]@ is
-- @{1 + y, -1 + x, -1 + x^-1}@ there (§6.5). So does @GroebnerBasis@ with
-- two powers of one base, such as @E^x@ and @E^(1 + x)@ or @x@ and
-- @Sqrt[x]@, which WL relates and independent variables would not, and
-- @PolynomialReduce@ with a coefficient that is a power of the base of one
-- of its variables, such as @Sqrt[x]@ among the variables @{x}@. A list
-- among the polynomials, which WL threads over, leaves either unevaluated.
module Cassini.Builtins.Polynomial.Groebner (definitions) where

import Cassini.Algebra.Modular (Fp, residue, toFp, withPrime)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition, args, define, down, isList, listElements, sym)
import Cassini.Builtins.Polynomial.RationalTerm (Outcome, Refusal (..), answer, gcdQ, integerParts, isDenominator, isOptions, numericQuantity, orNot)
import Cassini.Core.Expr (Expr, apply, mkPlus, mkRational, mkTimes, pattern Call, pattern Int_, pattern Power, pattern Sym)
import Cassini.Core.Symbol (sList, sRule, sRuleDelayed, systemSymbol)
import Cassini.Eval.Kernel (Kernel)
import Cassini.Groebner (divideChecked, groebnerBasisChecked)
import Cassini.Groebner.Convert (groebnerBasisByConversion)
import Cassini.Number.Integer (isProbablePrime)
import Cassini.Poly.Convert (exponentTerms, fromPolynomial, hasSumExponent, symbolicRoot, toPolynomial, variables)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.GCD (rationalContent, rationalGcd)
import Cassini.Poly.Multi (GRevLex, GrLex, Lex, MonomialOrder, Multi, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Zero (isZero)
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Effectful (Eff, (:>))

-- | The two builtins and their option names, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "GroebnerBasis" [Protected] [down (answer <=< groebnerBasisRule . args)],
    define "PolynomialReduce" [Protected] [down (answer <=< polynomialReduceRule . args)],
    -- option names and values, with no rules of their own
    define "MonomialOrder" [Protected] []
  ]
    <> [define name [Protected] [] | (name, _) <- orders]

-- | §5.2's three orders.
data Order = OrderLex | OrderGrLex | OrderGRevLex
  deriving stock (Eq)

-- | The orders by WL's names.
orders :: [(Text, Order)]
orders = [("Lexicographic", OrderLex), ("DegreeLexicographic", OrderGrLex), ("DegreeReverseLexicographic", OrderGRevLex)]

-- | Run a computation at the order's type.
withOrder :: Order -> (forall ord. (MonomialOrder ord) => Proxy ord -> r) -> r
withOrder o k = case o of
  OrderLex -> k (Proxy @Lex)
  OrderGrLex -> k (Proxy @GrLex)
  OrderGRevLex -> k (Proxy @GRevLex)

-- | What the options say: the order, and the prime modulus, if any.
data Options = Options
  { oOrder :: !Order,
    oModulus :: !(Maybe Integer)
  }

-- | The positional arguments and the options; 'Nothing' if an option is
-- neither @MonomialOrder@ with one of the three orders nor @Modulus@ with
-- 0 or a prime, whose sign is dropped. Options may be in a list, nested
-- or not, and the first of each counts, as in WL 15.0.1 (through the Wolfram
-- Cloud MCP, 2026-12-17).
withOptions :: [Expr] -> Maybe ([Expr], Options)
withOptions xs = do
  let (positional, options) = break isOptions xs
  guard (all isOptions options)
  parsed <- traverse option (concatMap flat options)
  -- applied from the last to the first, so that the first wins
  pure (positional, foldr ($) (Options OrderLex Nothing) parsed)
  where
    flat e = if isList e then concatMap flat (listElements e) else [e]
    option = \case
      Call r [Sym n, Sym o]
        | isOption r n "MonomialOrder" ->
            (\order opts -> opts {oOrder = order})
              <$> listToMaybe [order | (name, order) <- orders, o == systemSymbol name]
      Call r [Sym n, Int_ m]
        | isOption r n "Modulus" ->
            if
              | m == 0 -> Just (\opts -> opts {oModulus = Nothing})
              | isProbablePrime (abs m) -> Just (\opts -> opts {oModulus = Just (abs m)})
              | otherwise -> Nothing
      _ -> Nothing
    isOption r n name = (r == sRule || r == sRuleDelayed) && n == systemSymbol name

-- | An equation as its difference; anything else as it is.
difference :: Expr -> Expr
difference = \case
  Call h [a, b] | h == systemSymbol "Equal" -> mkPlus [a, mkTimes [Int_ (-1), b]]
  e -> e

-- | The variables a list names, each a generalized variable of itself:
-- @x@ or @Sin[x]@, not @x^2@ or @3@. Any power whose exponent is a sum is one
-- too, as in WL 15.0.1: @x^(2 a + 2 b)@ and @x^(-2 a - 2 b)@, though not named
-- they are read as the squares of @x^(a + b)@ and @x^(-a - b)@.
variableList :: Expr -> Maybe [Expr]
variableList e = do
  let vs = listElements e
  guard (all (\v -> varList (variables v) == [v] || hasSumExponent v) vs)
  pure vs

-- | The generalized variables of the expressions that are neither given nor
-- what a given one is a power of, in canonical order.
othersOf :: [Expr] -> [Expr] -> [Expr]
othersOf given es = Set.toAscList (Set.fromList (variablesOf es) Set.\\ Set.fromList (given <> variablesOf given))

-- | The generalized variables of each expression in turn.
variablesOf :: [Expr] -> [Expr]
variablesOf = concatMap (varList . variables)

-- | Whether each reciprocal among the expressions' generalized variables,
-- such as @x^-1@ or @E^(-x)@, can be read as a coefficient of its own: only
-- with variables given, none of which it is, and with no other variable,
-- given or found, a power of its base ('related'). WL 15.0.1's
-- @PolynomialReduce@ reads such a reciprocal so, and otherwise ties it to
-- its base's positive power: without variables given,
-- @PolynomialReduce[E^(-x) + 1, {E^(-x) - 2}]@ is
-- @{{1 + E^x}, 2 + 2 E^x}@ there. Its @GroebnerBasis@ ties every
-- reciprocal to its base, given variables or not, though the relation
-- shows in the basis only at times: @GroebnerBasis[{1/x + y}, {y}]@ is
-- @{x^(-1) + y}@, and @GroebnerBasis[{1/x + y, y^2 - 2}, {y}]@ is
-- @{-1 + 2 x^2, x^(-1) - 2 x, 2 x + y}@ (through the Wolfram Cloud MCP on
-- 2026-12-17). So 'basis' reads none. A power whose exponent is a sum is no
-- such reciprocal ('tiedReciprocal').
loneReciprocals :: Maybe [Expr] -> [Expr] -> Bool
loneReciprocals given es = all lone (filter tiedReciprocal found)
  where
    named = fromMaybe [] given
    found = ordNub (named <> variablesOf es)
    lone r = isJust given && r `notElem` named && not (any (\v -> v /= r && related r v) found)

-- | Whether a generalized variable is a reciprocal that WL 15.0.1 ties to its
-- base's positive power: @1/x@ or @E^(-x)@, but not a power whose exponent is
-- a sum, such as @x^(-a - b)@ or @E^(1 - x)@, which is a variable like any
-- other: @PolynomialReduce[x^(-a - b) + x^(a + b), {y - 1}]@ is
-- @{{0}, x^(-a - b) + x^(a + b)}@ there, and
-- @GroebnerBasis[{x^(-a - b) y - 1, y - 2}]@ is
-- @{-1 + 2 x^(-a - b), -2 + y}@ (through the Wolfram Cloud MCP on 2026-12-27
-- and 2026-12-26).
tiedReciprocal :: Expr -> Bool
tiedReciprocal v = not (hasSumExponent v) && isDenominator v

-- | The first expression with a generalized variable WL calls no
-- polynomial, with @::poly@: an equation, an inequation, a conjunction or a
-- disjunction, as in @PolynomialReduce[x, {x == 1}, {x}]@ or
-- @GroebnerBasis[{(x || y)^2 + 1}]@. WL 15.0.1 reads the other relations,
-- @x < 1@ or @!x@, as variables, and one inside a function, @f[x && y]@
-- (checked through the Wolfram Cloud MCP on 2026-12-17).
notPolynomial :: [Expr] -> Maybe Expr
notPolynomial = find (any relation . varList . variables)
  where
    relation = \case
      Call h _ -> h `elem` relations
      _ -> False
    relations = map systemSymbol ["Equal", "Unequal", "And", "Or"]

-- | Whether a list is among the expressions' generalized variables, as in
-- @GroebnerBasis[{{x, y}, x - 1}]@: WL threads over it, and read as a
-- variable it would lose its elements.
hasList :: [Expr] -> Bool
hasList = any (any isList . varList . variables)

-- | Whether a generalized variable is a power with a fractional coefficient
-- in its exponent, as 'exponentTerms' splits it: @Sqrt[x]@, @x^(3/2)@,
-- @E^(x/2)@ or @Sqrt[2]@, not @E^x@ or @E^(2 x)@. WL 15.0.1's
-- @GroebnerBasis@ ties such a power to its base's, given variables or not,
-- though the relation shows in the basis only at times:
-- @GroebnerBasis[{E^(x/2) - 2}]@ is @{-2 + E^(x/2), 4 - E^x}@ there,
-- @GroebnerBasis[{Sqrt[x] + y}, {y}]@ is @{Sqrt[x] + y}@, and
-- @GroebnerBasis[{Sqrt[2] x - 1}, {x}]@, with @Sqrt[2]@ an algebraic
-- number, @{-Sqrt[2] + 2 x}@ (through the Wolfram Cloud MCP on
-- 2026-12-17). So 'basis' reads none, as it reads no reciprocal.
fractionalPower :: Expr -> Bool
fractionalPower = \case
  Power _ e -> any ((/= 1) . denominator . fst) (exponentTerms e)
  _ -> False

-- | Whether two of the expressions' generalized variables are powers of one
-- base, such as @E^x@ and @E^(-x)@, @E^x@ and @E^(1 + x)@, or @x@ and
-- @Sqrt[x]@: each is a power of a third, and read as independent variables
-- they lose that relation, so that @GroebnerBasis[{E^x - 2, E^(-x) - 1}]@,
-- whose ideal is the whole ring in WL, would have a basis of two.
relatedPowers :: [Expr] -> Bool
relatedPowers es = or [related a b | a : rest <- tails (ordNub (variablesOf es)), b <- rest]

-- | Whether two generalized variables are powers of one base through a
-- common monomial of their exponents, as 'exponentTerms' splits them, which
-- is how §5.6's layer 3‴ writes a base's powers through one variable: @x@ is
-- @x^1@, and @E^(1 + x)@ is @E E^x@.
related :: Expr -> Expr -> Bool
related a b = not (Set.disjoint (powerKeys a) (powerKeys b))
  where
    powerKeys = \case
      Power base e -> Set.fromList [(base, m) | (_, m) <- exponentTerms e]
      v -> Set.singleton (v, Int_ 1)

-- | A polynomial over ℚ modulo a prime; 'Nothing' if a denominator is a
-- multiple of it, as WL's @PolynomialMod::nmod@ refuses @1/7@ modulo 7.
modular :: forall p ord. (KnownNat p) => Multi Expr ord Q -> Maybe (Multi Expr ord (Fp p))
modular q = Multi.fromAligned (Multi.multiVars q) . Map.filter (/= S.zero) <$> traverse toModular (Multi.terms q)
  where
    toModular (Q c) = do
      let d = toFp @p (denominator c)
      guard (d /= S.zero)
      pure (toFp (numerator c) `E.quot` d)

-- | A polynomial modulo a prime as one over ℚ, each coefficient its residue
-- in @[0, p)@.
residues :: Multi Expr ord (Fp p) -> Multi Expr ord Q
residues = Multi.mapCoefficients (fromInteger . residue)

-- * GroebnerBasis

-- | @GroebnerBasis[polys]@, @GroebnerBasis[polys, vars]@ and
-- @GroebnerBasis[polys, vars, elims]@.
groebnerBasisRule :: (Kernel :> es) => [Expr] -> Eff es (Outcome Expr)
groebnerBasisRule xs = case xs of
  -- WL reads a numeric quantity as a number, so that {Pi x - 1, x - 1} is the
  -- whole ring; as a variable it would leave a basis of two
  ps : _ -> filterM numericQuantity (othersOf [] (polynomialsOf ps)) <&> groebnerBasisOf xs . constantsOf
  [] -> pure (Left NotApplicable)
  where
    -- WL takes constant symbols to be independent, as ℚ of them does, but
    -- relates compound ones, Log[4] to Log[2]: those need a zero test
    constantsOf numerics = numerics <$ guard (all isSymbol numerics)
    isSymbol = \case
      Sym _ -> True
      _ -> False

-- | 'groebnerBasisRule', given the constant symbols among the generalized
-- variables, or 'Nothing' for a compound numeric quantity there, which
-- leaves the call unevaluated.
groebnerBasisOf :: [Expr] -> Maybe [Expr] -> Outcome Expr
groebnerBasisOf xs constants = do
  (positional, opts) <- orNot (withOptions xs)
  let solve ps given eliminated = case constants of
        Just [] -> basis opts ps given eliminated
        Just cs -> constantBasis opts ps given eliminated cs
        Nothing -> Nothing
  case positional of
    ps : _ | Just e <- notPolynomial (polynomialsOf ps) -> Left (Refuse "GroebnerBasis" "poly" [e])
    [ps] -> orNot (solve (polynomialsOf ps) [] [])
    [ps, vs] -> orNot (variableList vs >>= \given -> solve (polynomialsOf ps) given [])
    [ps, vs, elims] -> do
      eliminated <- orNot (variableList elims)
      if opts.oOrder /= OrderLex && not (null eliminated)
        then Left (Refuse "GroebnerBasis" "elmvar" [sym name | (name, order) <- orders, order == opts.oOrder])
        else orNot (variableList vs >>= \given -> solve (polynomialsOf ps) given eliminated)
    _ -> Left NotApplicable

-- | The first argument's polynomials, an equation as its difference.
polynomialsOf :: Expr -> [Expr]
polynomialsOf = map difference . listElements

-- | The reduced basis, written as WL writes it: over ℚ, each element
-- primitive over ℤ; modulo a prime, monic with residues in @[0, p)@.
basis :: Options -> [Expr] -> [Expr] -> [Expr] -> Maybe Expr
basis opts ps given eliminated = withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
  let named = eliminated <> given
      others = othersOf named ps
  guard (basisReadable eliminated named ps)
  let layout = Multi.vars (named <> others)
      eliminating :: (Field k, Eq k) => [Multi Expr ord k] -> Maybe [Multi Expr ord k]
      eliminating = fmap (filter (all (`notElem` eliminated) . Multi.occurring)) . basisIn opts.oOrder layout
  polys :: [Multi Expr ord Q] <- traverse (toPolynomial layout) ps
  apply sList <$> case opts.oModulus of
    Nothing -> map (\g -> fromPolynomial (Multi.scale (recip (rationalContent g)) g)) <$> eliminating polys
    Just m -> withPrime m $ \(_ :: Proxy p) -> map (fromPolynomial . residues) <$> (eliminating =<< traverse (modular @p) polys)

-- | The reduced basis in the order: in lex by way of a degree order, where
-- Buchberger's algorithm in lex can take far longer (§6.1).
basisIn :: (Field k, Eq k, MonomialOrder ord) => Order -> Multi.Vars Expr -> [Multi Expr ord k] -> Maybe [Multi Expr ord k]
basisIn order = if order == OrderLex then groebnerBasisByConversion else groebnerBasisChecked

-- | Whether 'basis' can read the polynomials, with these variables to
-- eliminate, and these named, the eliminated among them. It reads no
-- 'tiedReciprocal'.
basisReadable :: [Expr] -> [Expr] -> [Expr] -> Bool
basisReadable eliminated named ps =
  not (any (\v -> tiedReciprocal v || fractionalPower v) (variablesOf ps))
    -- the eliminated variables too: E^x eliminated from E^(1 + x) - y takes
    -- E^(1 + x) with it, in WL
    && not (relatedPowers (eliminated <> ps))
    && not (hasList ps)
    && not (besideItsBase named)

-- | Whether a named variable is a multiple, such as @x^(2 a + 2 b)@, beside
-- another power of its base: read as independent they would lose the
-- relation, as 'relatedPowers' has it for the polynomials' own variables.
besideItsBase :: [Expr] -> Bool
besideItsBase named = or [related v w | v <- named, maybe False ((> 1) . snd) (symbolicRoot v), w <- named, w /= v]

-- | The basis over ℚ of the constant symbols, which WL 15.0.1 takes to be
-- independent: @{Degree x - 1, Pi x - 180}@ is @{1}@ there. Its written
-- form depends on the path its computation took, so that @{Pi x - Pi, 1 - x}@
-- is @{1 - x}@ and @{1 - x, Pi x - Pi}@ is @{-1 + x}@ (through the Wolfram
-- Cloud MCP on 2026-12-17). So only three answers are given, whose form is
-- fixed: @{1}@ for the whole ring, @{}@ where nothing is free of the
-- variables to eliminate, and one polynomial, which is its own basis,
-- written as 'withoutContent' writes it. With no variable, or modulo a
-- prime, or for any other basis, 'Nothing'.
constantBasis :: Options -> [Expr] -> [Expr] -> [Expr] -> [Expr] -> Maybe Expr
constantBasis opts ps given eliminated constants = withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
  let named = eliminated <> given <> filter (`notElem` constants) (othersOf (eliminated <> given) ps)
      free = all (`notElem` eliminated) . Multi.occurring
  -- with no variable WL returns the constants as they are: {Pi} is {Pi}
  guard (isNothing opts.oModulus && basisReadable eliminated named ps && not (null named))
  guard (all (`notElem` constants) named)
  polys :: [Multi Expr ord Q] <- traverse (toPolynomial (Multi.vars (named <> constants))) ps
  guard (not (any (parameterTooLarge constants) polys))
  apply sList <$> case filter (not . Multi.isZero) (map (overParameters named) polys) of
    [p] | not (null (Multi.occurring p)) -> do
      q <- withoutContent p
      pure [w | free p, Just w <- [expanded q]]
    over -> do
      g <- basisIn opts.oOrder (Multi.vars named) over
      case filter free g of
        [] -> pure []
        [c] | null (Multi.occurring c) -> pure [Int_ 1]
        _ -> Nothing

-- | A polynomial over ℚ of the constants, divided by its content, as WL
-- 15.0.1 writes a basis of one: the greatest common divisor of its
-- coefficients over ℚ, signed so that its leading coefficient, in lex order
-- over the constants in canonical order, is positive, then the rational
-- content left, positive. So its sign is kept: @{-2 Pi x + 4}@ is
-- @{2 - Pi x}@, @{(Pi - E) x + E - Pi}@ is @{1 - x}@ and
-- @{(Pi^2 - 1) x - Pi - 1}@ is @{-1 + (-1 + Pi) x}@ there (through the
-- Wolfram Cloud MCP on 2026-12-17). 'Nothing' where a coefficient is no
-- polynomial or the GCD is past its limit.
withoutContent :: Multi Expr ord (Frac Expr) -> Maybe (Multi Expr ord (Frac Expr))
withoutContent p = do
  cs <- traverse polynomialOf (Multi.coefficients p)
  g <- case cs of
    c : rest -> rightToMaybe (foldlM gcdQ c rest)
    [] -> Nothing
  let (_, primitive) = integerParts (Multi.withVars (Multi.vars (sort (Multi.occurring g))) g)
      byPrimitive = (`E.quot` Frac.fromPolynomial primitive)
  rest <- traverse (polynomialOf . byPrimitive) (Multi.coefficients p)
  let content = Frac.fromPolynomial (Multi.scale (rationalGcd (concatMap Multi.coefficients rest)) primitive)
  pure (Multi.mapCoefficients (`E.quot` content) p)

-- | A polynomial over ℚ of the constants as an expression, each
-- coefficient a polynomial written expanded, as WL 15.0.1 writes one in a
-- basis: @{(Pi + 1)^2 x + 1}@ is @{1 + (1 + 2 Pi + Pi^2) x}@, and
-- @{-(Pi + 1) x + 1}@ is @{1 + (-1 - Pi) x}@ (through the Wolfram Cloud MCP
-- on 2026-12-17). 'Nothing' where a coefficient is no polynomial.
expanded :: Multi Expr ord (Frac Expr) -> Maybe Expr
expanded p = mkPlus <$> traverse term (Multi.toTerms p)
  where
    term (ps, c) = (\k -> mkTimes (fromPolynomial k : map power ps)) <$> polynomialOf c
    power (v, e) = if e == 1 then v else Power v (Int_ (toInteger e))

-- | A coefficient over ℚ of the constants as a polynomial in them;
-- 'Nothing' where its denominator is not a number.
polynomialOf :: Frac Expr -> Maybe (Multi Expr Lex Q)
polynomialOf f = (\d -> Multi.scale (recip d) (Frac.numeratorOf f)) <$> Multi.constantValue (Frac.denominatorOf f)

-- * PolynomialReduce

-- | @PolynomialReduce[p, divisors]@ and @PolynomialReduce[p, divisors,
-- vars]@.
polynomialReduceRule :: (Kernel :> es) => [Expr] -> Eff es (Outcome Expr)
polynomialReduceRule xs = case request of
  Left why -> pure (Left why)
  Right (opts, p, fs, given) -> orNot <$> reduction opts p fs given
  where
    request = do
      (positional, opts) <- orNot (withOptions xs)
      (p, fs, given) <- orNot $ case positional of
        [p, fs] -> Just (p, listElements fs, Nothing)
        [p, fs, vs] -> (p,listElements fs,) . Just <$> variableList vs
        _ -> Nothing
      -- WL names the variables in ::poly2; with none given, it names ones of
      -- its own reading, which this does not reproduce, and stays silent
      when (isJust (notPolynomial [p])) $
        Left (maybe NotApplicable (\vs -> Refuse "PolynomialReduce" "poly2" [p, apply sList vs]) given)
      for_ (notPolynomial fs) $ \f -> Left (Refuse "PolynomialReduce" "poly" [f])
      pure (opts, p, fs, given)

-- | @PolynomialReduce@'s answer, once its arguments are read.
reduction :: forall es. (Kernel :> es) => Options -> Expr -> [Expr] -> Maybe [Expr] -> Eff es (Maybe Expr)
reduction opts p fs given = do
  -- with no variables given, a numeric quantity is a coefficient, as in WL
  named <- maybe (filterM (fmap not . numericQuantity) (othersOf [] (p : fs))) pure given
  let parameters = othersOf named (p : fs)
      layout = Multi.vars (named <> parameters)
      readable =
        loneReciprocals given (p : fs)
          && not (hasList (p : fs))
          -- a coefficient that is a power of a variable's base, as Sqrt[x]
          -- of x, would be divided by as if it were free of the variable
          && not (or [related v c | v <- named, c <- parameters])
  withOrder opts.oOrder $ \(_ :: Proxy ord) ->
    case guard readable *> traverse (toPolynomial layout) (p : fs) :: Maybe [Multi Expr ord Q] of
      Just (u : divisors) -> case (opts.oModulus, parameters) of
        (Nothing, []) -> pure (written fromPolynomial <$> divideChecked layout u divisors)
        -- the coefficients' arithmetic does not check its exponents
        (Nothing, _) | any (parameterTooLarge parameters) (u : divisors) -> pure Nothing
        (Nothing, _) -> do
          v <- withoutZeros (overParameters named u)
          ds <- traverse (withoutZeros . overParameters named) divisors
          pure (written fromFracPolynomial <$> divideChecked (Multi.vars named) v ds)
        -- modulo a prime, parameters would need ℤ/p of them: not built
        (Just _, _ : _) -> pure Nothing
        (Just m, []) -> pure $ withPrime m $ \(_ :: Proxy n) -> do
          fu <- modular @n u
          fds <- traverse (modular @n) divisors
          written (fromPolynomial . residues) <$> divideChecked layout fu fds
      _ -> pure Nothing
  where
    written f (qs, r) = apply sList [apply sList (map f qs), f r]

-- | Whether a parameter's exponent passes 2^32. "Cassini.Poly.Fraction"'s
-- products let a 'Word' wrap, and a step of a division adds exponents, so
-- that @x^(2^63) y@ by @y - x^(2^63)@ had the remainder 1; from 2^32, a
-- division that could reach 2^64 is past any that finishes.
parameterTooLarge :: [Expr] -> Multi Expr ord Q -> Bool
parameterTooLarge parameters q = any (\c -> fromMaybe 0 (Multi.degreeIn c q) > 2 ^ (32 :: Int)) parameters

-- | The polynomial without the terms whose coefficients 'isZero' shows to be
-- 0. Parameters that are not symbols may be related, so that a non-zero
-- polynomial in them is 0, as @Sqrt[2]^2 - 2@ or @Sin[a]^2 + Cos[a]^2 - 1@
-- is, and a leading coefficient like that would be divided by.
withoutZeros :: (Kernel :> es) => Multi Expr ord (Frac Expr) -> Eff es (Multi Expr ord (Frac Expr))
withoutZeros q = Multi.fromAligned (Multi.multiVars q) <$> Map.traverseMaybeWithKey (const kept) (Multi.terms q)
  where
    kept c = (\z -> if z then Nothing else Just c) <$> vanishes (Frac.numeratorOf c)
    vanishes n
      | all isSymbol (Multi.occurring n) = pure False
      | otherwise = (== Just True) <$> isZero (fromPolynomial n)
    isSymbol = \case
      Sym _ -> True
      _ -> False

-- | A polynomial in the named variables, over ℚ of the others.
overParameters :: (MonomialOrder ord) => [Expr] -> Multi Expr ord Q -> Multi Expr ord (Frac Expr)
overParameters named p =
  Multi.withVars
    (Multi.vars named)
    ( Multi.fromTerms
        [ ([(v, e) | (v, e) <- ps, v `elem` named], Frac.fromPolynomial (Multi.fromTerms [([(v, e) | (v, e) <- ps, v `notElem` named], c)]))
        | (ps, c) <- Multi.toTerms p
        ]
    )

-- | A polynomial over ℚ of parameters as an expression, each coefficient
-- that is not a number written as its numerator's rational content over its
-- denominator's, times the primitive parts.
fromFracPolynomial :: Multi Expr ord (Frac Expr) -> Expr
fromFracPolynomial p = mkPlus [mkTimes (coefficient c : map power ps) | (ps, c) <- Multi.toTerms p]
  where
    power (v, e) = if e == 1 then v else Power v (Int_ (toInteger e))
    coefficient f = case Frac.constantValue f of
      Just (Q c) -> mkRational c
      Nothing ->
        let (cn, pn) = canonicalParts (Frac.numeratorOf f)
            (cd, pd) = canonicalParts (Frac.denominatorOf f)
         in mkTimes ([mkRational (cn / cd).unQ | cn /= cd] <> [fromPolynomial pn] <> [Power (fromPolynomial pd) (Int_ (-1)) | isNothing (Multi.constantValue pd)])
    -- the content signed so that the primitive part's leading coefficient,
    -- in lex order over the variables in canonical order, is positive
    canonicalParts q = integerParts (Multi.withVars (Multi.vars (sort (Multi.occurring q))) q)
