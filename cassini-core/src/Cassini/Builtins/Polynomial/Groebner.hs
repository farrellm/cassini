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
-- * @GroebnerBasis[polys, vars, elims]@ eliminates @elims@: the elements,
--   in lexicographic order with @elims@ first, free of them. Any other
--   order with @elims@ issues @GroebnerBasis::elmvar@, unevaluated.
-- * @MonomialOrder@ takes @Lexicographic@, @DegreeLexicographic@ and
--   @DegreeReverseLexicographic@, §5.2's three orders. Any other option
--   leaves the call unevaluated.
-- * @PolynomialReduce[p, divisors, vars]@ is @{quotients, remainder}@ by
--   Cohen's Figure 8.1, which agrees with WL on every example of Cohen's §8.1.
--   A generalized variable not in @vars@ is a coefficient there, from ℚ of
--   them: @PolynomialReduce[x, {a x - 1}, {x}]@ is @{{1/a}, 1/a}@. A
--   coefficient that is not a number is written as its numerator's rational
--   content times its primitive part, over its denominator's.
--
-- An input that is no polynomial in its generalized variables leaves the
-- call unevaluated, and so does one with a reciprocal among them, such as
-- @1/x@ or @E^(-x)@, except as a coefficient in @PolynomialReduce@ that no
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
-- of its variables, such as @Sqrt[x]@ among the variables @{x}@.
module Cassini.Builtins.Polynomial.Groebner (definitions) where

import Cassini.Algebra.Modular (Fp, residue, toFp, withPrime)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition, args, define, down, listElements, sym)
import Cassini.Builtins.Polynomial.RationalTerm (Outcome, Refusal (..), answer, integerParts, isDenominator, isRule, orNot)
import Cassini.Core.Expr (Expr, apply, mkPlus, mkRational, mkTimes, pattern Call, pattern Int_, pattern Power, pattern Sym)
import Cassini.Core.Symbol (sList, sRule, sRuleDelayed, systemSymbol)
import Cassini.Groebner (divide, groebnerBasis)
import Cassini.Number.Integer (isProbablePrime)
import Cassini.Poly.Convert (exponentTerms, fromPolynomial, toPolynomial, variables)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.GCD (rationalContent)
import Cassini.Poly.Multi (GRevLex, GrLex, Lex, MonomialOrder, Multi, varList)
import Cassini.Poly.Multi qualified as Multi
import Data.Euclidean (Field)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set

-- | The two builtins and their option names, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "GroebnerBasis" [Protected] [down (answer . groebnerBasisRule . args)],
    define "PolynomialReduce" [Protected] [down (answer . polynomialReduceRule . args)],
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
-- 0 or a prime, whose sign is dropped. The last of each counts.
withOptions :: [Expr] -> Maybe ([Expr], Options)
withOptions xs = do
  let (positional, options) = break isRule xs
  guard (all isRule options)
  parsed <- traverse option options
  pure (positional, foldl' (&) (Options OrderLex Nothing) parsed)
  where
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
-- @x@ or @Sin[x]@, not @x^2@ or @3@.
variableList :: Expr -> Maybe [Expr]
variableList e = do
  let vs = listElements e
  guard (all (\v -> varList (variables v) == [v]) vs)
  pure vs

-- | The generalized variables of the expressions that are not given, in
-- canonical order.
othersOf :: [Expr] -> [Expr] -> [Expr]
othersOf given es = Set.toAscList (Set.fromList (concatMap (varList . variables) es) Set.\\ Set.fromList given)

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
-- 2026-12-17). So 'basis' reads none, by passing 'Nothing'.
loneReciprocals :: Maybe [Expr] -> [Expr] -> Bool
loneReciprocals given es = all lone (filter isDenominator found)
  where
    named = fromMaybe [] given
    found = ordNub (named <> concatMap (varList . variables) es)
    lone r = isJust given && r `notElem` named && not (any (\v -> v /= r && related r v) found)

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
relatedPowers es = or [related a b | a : rest <- tails (ordNub (concatMap (varList . variables) es)), b <- rest]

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
groebnerBasisRule :: [Expr] -> Outcome Expr
groebnerBasisRule xs = do
  (positional, opts) <- orNot (withOptions xs)
  case positional of
    ps : _ | Just e <- notPolynomial (polynomialsOf ps) -> Left (Refuse "GroebnerBasis" "poly" [e])
    [ps] -> orNot (basis opts (polynomialsOf ps) [] [])
    [ps, vs] -> orNot (variableList vs >>= \given -> basis opts (polynomialsOf ps) given [])
    [ps, vs, elims] -> do
      eliminated <- orNot (variableList elims)
      if opts.oOrder /= OrderLex && not (null eliminated)
        then Left (Refuse "GroebnerBasis" "elmvar" [sym name | (name, order) <- orders, order == opts.oOrder])
        else orNot (variableList vs >>= \given -> basis opts (polynomialsOf ps) given eliminated)
    _ -> Left NotApplicable
  where
    polynomialsOf = map difference . listElements

-- | The reduced basis, written as WL writes it: over ℚ, each element
-- primitive over ℤ; modulo a prime, monic with residues in @[0, p)@.
basis :: Options -> [Expr] -> [Expr] -> [Expr] -> Maybe Expr
basis opts ps given eliminated = withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
  let named = eliminated <> given
      others = othersOf named ps
  guard (loneReciprocals Nothing ps && not (any (any fractionalPower . varList . variables) ps))
  guard (not (relatedPowers ps))
  let layout = Multi.vars (named <> others)
      eliminating :: (Field k, Eq k) => [Multi Expr ord k] -> [Multi Expr ord k]
      eliminating = filter (all (`notElem` eliminated) . Multi.occurring) . groebnerBasis layout
  polys :: [Multi Expr ord Q] <- traverse (toPolynomial layout) ps
  apply sList <$> case opts.oModulus of
    Nothing -> pure [fromPolynomial (Multi.scale (recip (rationalContent g)) g) | g <- eliminating polys]
    Just m -> withPrime m $ \(_ :: Proxy p) -> map (fromPolynomial . residues) . eliminating <$> traverse (modular @p) polys

-- * PolynomialReduce

-- | @PolynomialReduce[p, divisors]@ and @PolynomialReduce[p, divisors,
-- vars]@.
polynomialReduceRule :: [Expr] -> Outcome Expr
polynomialReduceRule xs = do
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
  orNot (reduction opts p fs given)

-- | @PolynomialReduce@'s answer, once its arguments are read.
reduction :: Options -> Expr -> [Expr] -> Maybe [Expr] -> Maybe Expr
reduction opts p fs given = do
  guard (loneReciprocals given (p : fs))
  let named = fromMaybe (othersOf [] (p : fs)) given
      parameters = othersOf named (p : fs)
  -- a coefficient that is a power of a variable's base, as Sqrt[x] of x,
  -- would be divided by as if it were free of the variable
  guard (not (or [related v c | v <- named, c <- parameters]))
  let layout = Multi.vars (named <> parameters)
  withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
    polys :: [Multi Expr ord Q] <- traverse (toPolynomial layout) (p : fs)
    (u, divisors) <- uncons polys
    case (opts.oModulus, parameters) of
      (Nothing, []) -> pure (written fromPolynomial (divide layout u divisors))
      (Nothing, _) ->
        let over = overParameters named
         in pure (written fromFracPolynomial (divide (Multi.vars named) (over u) (map over divisors)))
      -- modulo a prime, parameters would need ℤ/p of them: not built
      (Just _, _ : _) -> Nothing
      (Just m, []) -> withPrime m $ \(_ :: Proxy n) -> do
        fu <- modular @n u
        fds <- traverse (modular @n) divisors
        pure (written (fromPolynomial . residues) (divide layout fu fds))
  where
    written f (qs, r) = apply sList [apply sList (map f qs), f r]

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
