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
-- An input that is no polynomial in its generalized variables, or has one
-- that is a reciprocal, such as @1/x@, or an equation, leaves the call
-- unevaluated. WL reads @x^-1@ as a variable related to @x@:
-- @GroebnerBasis[{1/x + y, x - 1}, {x, y}]@ is
-- @{1 + y, -1 + x, -1 + x^-1}@ there (§6.5). So does @GroebnerBasis@ with
-- two powers of one base, such as @E^x@ and @E^(-x)@ or @x@ and
-- @Sqrt[x]@, which WL relates and independent variables would not.
module Cassini.Builtins.Polynomial.Groebner (definitions) where

import Cassini.Algebra.Modular (Fp, residue, toFp, withPrime)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Attributes (Attribute (..))
import Cassini.Builtins.Define (Definition, args, define, down, message)
import Cassini.Builtins.Polynomial.RationalTerm (integerParts, isRule)
import Cassini.Core.Expr (Expr, apply, mkPlus, mkRational, mkTimes, pattern Call, pattern Int_, pattern Num, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (sList, sRule, sRuleDelayed, systemSymbol)
import Cassini.Eval.Kernel (Kernel)
import Cassini.Groebner (divide, groebnerBasis)
import Cassini.Number (toRational')
import Cassini.Number.Integer (isProbablePrime)
import Cassini.Poly.Convert (fromPolynomial, toPolynomial, variables)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.GCD (rationalContent)
import Cassini.Poly.Multi (GRevLex, GrLex, Lex, MonomialOrder, Multi, Vars, varList)
import Cassini.Poly.Multi qualified as Multi
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Effectful (Eff, (:>))

-- | The two builtins and their option names, with WL's attributes.
definitions :: [Definition]
definitions =
  [ define "GroebnerBasis" [Protected] [down groebnerBasisRule],
    define "PolynomialReduce" [Protected] [down (pure . polynomialReduceRule . args)],
    -- option names and values, with no rules of their own
    define "MonomialOrder" [Protected] [],
    define "Lexicographic" [Protected] [],
    define "DegreeLexicographic" [Protected] [],
    define "DegreeReverseLexicographic" [Protected] []
  ]

-- | §5.2's three orders, by WL's names.
data Order = OrderLex | OrderGrLex | OrderGRevLex
  deriving stock (Eq)

-- | Run a computation at the order's type.
withOrder :: Order -> (forall ord. (MonomialOrder ord) => Proxy ord -> r) -> r
withOrder o k = case o of
  OrderLex -> k (Proxy @Lex)
  OrderGrLex -> k (Proxy @GrLex)
  OrderGRevLex -> k (Proxy @GRevLex)

-- | What the options say: the order, with the value that named it, and the
-- prime modulus, if any.
data Options = Options
  { oOrder :: !Order,
    oOrderNamed :: !(Maybe Expr),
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
  pure (positional, foldl' (&) (Options OrderLex Nothing Nothing) parsed)
  where
    option = \case
      Call r [Sym n, value@(Sym o)]
        | isOption r n "MonomialOrder" ->
            (\order opts -> opts {oOrder = order, oOrderNamed = Just value})
              <$> if
                | o == systemSymbol "Lexicographic" -> Just OrderLex
                | o == systemSymbol "DegreeLexicographic" -> Just OrderGrLex
                | o == systemSymbol "DegreeReverseLexicographic" -> Just OrderGRevLex
                | otherwise -> Nothing
      Call r [Sym n, Int_ m]
        | isOption r n "Modulus" ->
            if
              | m == 0 -> Just (\opts -> opts {oModulus = Nothing})
              | isProbablePrime (abs m) -> Just (\opts -> opts {oModulus = Just (abs m)})
              | otherwise -> Nothing
      _ -> Nothing
    isOption r n name = (r == sRule || r == sRuleDelayed) && n == systemSymbol name

-- | A list's elements, or the argument alone.
elements :: Expr -> [Expr]
elements = \case
  Call h xs | h == sList -> xs
  x -> [x]

-- | An equation as its difference; anything else as it is.
difference :: Expr -> Expr
difference = \case
  Call h [a, b] | h == systemSymbol "Equal" -> mkPlus [a, mkTimes [Int_ (-1), b]]
  e -> e

-- | The variables a list names, each a generalized variable of itself:
-- @x@ or @Sin[x]@, not @x^2@ or @3@.
variableList :: Expr -> Maybe [Expr]
variableList e = do
  let vs = elements e
  guard (all (\v -> varList (variables v) == [v]) vs)
  pure vs

-- | The generalized variables of the expressions that are not given, in
-- canonical order; 'Nothing' if one is a reciprocal, such as @x^-1@, which
-- WL reads as a variable related to @x@ and this does not read at all, or
-- an equation, which is no polynomial: @PolynomialReduce[x, {x == 1}, {x}]@
-- and @GroebnerBasis[{x == y == z}]@ are unevaluated in WL.
othersOf :: [Expr] -> [Expr] -> Maybe [Expr]
othersOf given es = do
  let found = Set.fromList (concatMap (varList . variables) es)
  guard (not (any reciprocal found) && not (any equation found))
  pure (Set.toAscList (found Set.\\ Set.fromList given))
  where
    reciprocal = \case
      Power _ (Num n) -> toRational' n < 0
      _ -> False
    equation = \case
      Call h _ -> h == systemSymbol "Equal"
      _ -> False

-- | Whether two of the expressions' generalized variables are powers of one
-- base whose exponents are a rational multiple of each other, such as
-- @E^x@ and @E^(-x)@, or @x@ and @Sqrt[x]@: each is a power of a third, and
-- read as independent variables they lose that relation, so that
-- @GroebnerBasis[{E^x - 2, E^(-x) - 1}]@, whose ideal is the whole ring in
-- WL, would have a basis of two.
relatedPowers :: [Expr] -> Bool
relatedPowers es =
  let keys = map key (ordNub (concatMap (varList . variables) es))
   in length (ordNub keys) < length keys
  where
    key = \case
      Power b e -> (b, symbolic e)
      v -> (v, [])
    -- the exponent without its rational coefficient
    symbolic = \case
      Num _ -> []
      Times (Num _ : fs) -> fs
      Times fs -> fs
      e -> [e]

-- | Each expression as a polynomial in the layout; 'Nothing' if one is not.
readAll :: (MonomialOrder ord) => Vars Expr -> [Expr] -> Maybe [Multi Expr ord Q]
readAll vs = traverse (toPolynomial vs)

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
groebnerBasisRule :: (Kernel :> es) => Expr -> Eff es (Maybe Expr)
groebnerBasisRule call = case withOptions (args call) of
  Just ([_, _, elims], opts)
    | opts.oOrder /= OrderLex,
      Just (_ : _) <- variableList elims ->
        Nothing <$ message "GroebnerBasis" "elmvar" (maybeToList opts.oOrderNamed)
  Just (positional, opts) -> pure $ case positional of
    [ps] -> basis opts (polynomialsOf ps) Nothing []
    [ps, vs] -> variableList vs >>= \given -> basis opts (polynomialsOf ps) (Just given) []
    [ps, vs, elims] -> do
      given <- variableList vs
      eliminated <- variableList elims
      basis opts (polynomialsOf ps) (Just given) eliminated
    _ -> Nothing
  Nothing -> pure Nothing
  where
    polynomialsOf = map difference . elements

-- | The reduced basis, written as WL writes it: over ℚ, each element
-- primitive over ℤ; modulo a prime, monic with residues in @[0, p)@.
basis :: Options -> [Expr] -> Maybe [Expr] -> [Expr] -> Maybe Expr
basis opts ps given eliminated = withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
  let named = eliminated <> fromMaybe [] given
  others <- othersOf named ps
  guard (not (relatedPowers ps))
  let layout = Multi.vars (named <> others)
      eliminating :: [Multi Expr ord k] -> [Multi Expr ord k]
      eliminating = filter (all (`notElem` eliminated) . Multi.occurring)
  polys :: [Multi Expr ord Q] <- readAll layout ps
  apply sList <$> case opts.oModulus of
    Nothing -> pure [fromPolynomial (Multi.scale (recip (rationalContent g)) g) | g <- eliminating (groebnerBasis layout polys)]
    Just m -> withPrime m $ \(_ :: Proxy p) -> do
      fps <- traverse (modular @p) polys
      pure [fromPolynomial (residues g) | g <- eliminating (groebnerBasis layout fps)]

-- * PolynomialReduce

-- | @PolynomialReduce[p, divisors]@ and @PolynomialReduce[p, divisors,
-- vars]@.
polynomialReduceRule :: [Expr] -> Maybe Expr
polynomialReduceRule xs = do
  (positional, opts) <- withOptions xs
  (p, fs, given) <- case positional of
    [p, fs] -> Just (p, elements fs, Nothing)
    [p, fs, vs] -> (p,elements fs,) . Just <$> variableList vs
    _ -> Nothing
  named <- given <|> othersOf [] (p : fs)
  parameters <- othersOf named (p : fs)
  let layout = Multi.vars (named <> parameters)
  withOrder opts.oOrder $ \(_ :: Proxy ord) -> do
    polys :: [Multi Expr ord Q] <- readAll layout (p : fs)
    u <- viaNonEmpty head polys
    let divisors = drop 1 polys
    case (opts.oModulus, parameters) of
      (Nothing, []) -> pure (written fromPolynomial (divide layout u divisors))
      (Nothing, _) ->
        let over = overParameters named
         in pure (written fromFracPolynomial (divide (Multi.vars named) (over u) (map over divisors)))
      -- modulo a prime, parameters would need ℤ/p of them: not built
      (Just _, _ : _) -> Nothing
      (Just m, []) -> withPrime m $ \(_ :: Proxy n) -> do
        fps <- traverse (modular @n) polys
        (fu, fds) <- uncons fps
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
