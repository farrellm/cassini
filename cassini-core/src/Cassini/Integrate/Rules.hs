{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE PatternSynonyms #-}

-- | The tier-1 integration rule set (DESIGN.md §6.2): a few dozen rules in
-- the Wolfram Language, in the manner of Rubi, loaded into the ordinary
-- rule tables as built-in downvalues of a private head @Int@, with the
-- natives that are their side-condition vocabulary.
--
-- Source: @references/papers/cas-architecture/rich_rubi_vision.html@ for
-- the method, an ordered set of rules with side conditions under a
-- rewriting engine's fixed point; the reduction formulas and substitutions
-- are the calculus textbook's.
--
-- @Integrate[f, x]@ (in "Cassini.Builtins.Calculus") tries 3b's rational
-- integration first, and otherwise evaluates @Int[f, x]@: an answer with
-- no @Int@ left in it is the integral, and anything else leaves the call
-- unevaluated. A rule rewrites @Int[u, x]@ into an expression with simpler
-- @Int@s in it, which the evaluator's fixed point evaluates in turn, so
-- the rules recurse through the evaluator, as @D@'s do (§4.9). After the
-- rules, @Int@'s one native downvalue integrates what 3b can, which is how
-- a rule reaches rational integration for a subproblem.
--
-- __The rule syntax__ is the infix syntax, one rule a line,
-- @Int[lhs…, x_Symbol] := rhs /; condition@. A left-hand side is not
-- evaluated, so it is written as evaluation leaves an expression: @x_^-1@,
-- not @1/x_@, which reads as @Times[1, Power[x_, -1]]@. Names are resolved as the
-- front end resolves them, except that the vocabulary's names and every
-- name that is not a @System`@ symbol are in @Cassini`Integrate`@: so a
-- pattern variable cannot be a user's symbol. Each rule is a built-in
-- downvalue of @Int@, ranked within that rung by specificity as any
-- downvalue is (§4.2), so a rule with more structure is tried first and
-- definition order breaks ties.
--
-- __The side-condition vocabulary__, natives in @Cassini`Integrate`@:
-- @IntegerQ@, @OddQ@, @EvenQ@, @IGtQ[u, n]@ and @ILtQ[u, n]@ on integers;
-- @EqQ[u, v]@ and @NeQ[u, v]@ by 'isZero' of the difference, so that
-- @NeQ[m, -1]@ holds for a symbol @m@ (the generic answer, D22);
-- @LinQ[v, x]@, a polynomial of degree 1 in @x@; @PolyQ[u, x]@, a
-- polynomial in @x@; @TrigPowersQ[u, x]@, a product of a polynomial and
-- non-negative integer powers of @Sin@ and @Cos@ of linear arguments of
-- total degree at least 2, which @TrigReduce@ linearizes;
-- @TrigQuotientQ[u, x]@, a product of integer powers of @Sin@ and @Cos@ of
-- one linear argument, one of them negative;
-- @ExpandIntegerPowers[u]@, @Expand@ without its expansion of roots; and
-- @FreeFactors[u, x]@ and @NonfreeFactors[u, x]@, a product's factors free
-- of @x@ and the rest.
module Cassini.Integrate.Rules
  ( sInt,
    definitions,
    loadRules,
    ruleErrors,
  )
where

import Cassini.Builtins.Define (Definition (..), args, down, truth)
import Cassini.Builtins.Held (unary)
import Cassini.Builtins.Polynomial.RationalTerm (factorsOf)
import Cassini.Core.Expr (Expr, apply, mkTimes, pattern Call, pattern Int_, pattern Plus, pattern Power, pattern Times)
import Cassini.Core.Symbol (Symbol (..), sSetDelayed, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, KernelState, evaluate, symbolEntry)
import Cassini.Rules (Origin (..), RuleBody (..), ValueKind (..), insertRule, mkRule, rulesAt)
import Cassini.Simplify.Rational (algebraicExpand)
import Cassini.Structure (freeOf)
import Cassini.Syntax.Parser (parseExpr)
import Cassini.Zero (isZero)
import Data.List (partition)
import Effectful (Eff, (:>))
import Optics.Core ((%), (%~))

-- | The context of the rules' names.
context :: Text
context = "Cassini`Integrate`"

-- | The rules' head.
sInt :: Symbol
sInt = symbol context "Int"
{-# NOINLINE sInt #-}

-- | A vocabulary symbol.
private :: Text -> Symbol
private = symbol context

-- | The vocabulary's natives.
definitions :: [Definition]
definitions =
  [ predicate "IntegerQ" \case
      [Int_ _] -> pure True
      _ -> pure False,
    predicate "OddQ" \case
      [Int_ k] -> pure (odd k)
      _ -> pure False,
    predicate "EvenQ" \case
      [Int_ k] -> pure (even k)
      _ -> pure False,
    predicate "IGtQ" \case
      [Int_ k, Int_ n] -> pure (k > n)
      _ -> pure False,
    predicate "ILtQ" \case
      [Int_ k, Int_ n] -> pure (k < n)
      _ -> pure False,
    predicate "EqQ" \case
      [u, v] -> (== Just True) <$> isZero (difference u v)
      _ -> pure False,
    predicate "NeQ" \case
      [u, v] -> (== Just False) <$> isZero (difference u v)
      _ -> pure False,
    predicate "LinQ" \case
      [v, x] -> linear x v
      _ -> pure False,
    predicate "PolyQ" \case
      [u, x] -> pure (polynomial x u)
      _ -> pure False,
    predicate "TrigPowersQ" \case
      [u, x] -> trigPowers x u
      _ -> pure False,
    predicate "TrigQuotientQ" \case
      [u, x] -> trigQuotient x u
      _ -> pure False,
    Definition (private "ExpandIntegerPowers") [] [down (unary algebraicExpand)],
    Definition (private "FreeFactors") [] [down (pure . factorsBy True)],
    Definition (private "NonfreeFactors") [] [down (pure . factorsBy False)]
  ]
  where
    difference u v = Plus [u, Times [Int_ (-1), v]]
    factorsBy free e = case args e of
      [u, x] -> Just (mkTimes [f | f <- factorsOf u, freeOf f x == free])
      _ -> Nothing

-- | A vocabulary predicate: @True@ or @False@ for any arguments.
predicate :: Text -> (forall es. (Kernel :> es) => [Expr] -> Eff es Bool) -> Definition
predicate name f = Definition (private name) [] [down (\e -> Just . truth <$> f (args e))]

-- | Whether an expression is a polynomial in @x@, structurally: @x@, an
-- expression free of it, and sums, products and non-negative integer
-- powers of those.
polynomial :: Expr -> Expr -> Bool
polynomial x u
  | freeOf u x || u == x = True
  | otherwise = case u of
      Plus ts -> all (polynomial x) ts
      Times ts -> all (polynomial x) ts
      Power b (Int_ k) -> k >= 0 && polynomial x b
      _ -> False

-- | Whether an expression is a polynomial of degree 1 in @x@: a polynomial
-- whose derivative is free of @x@ and not zero.
linear :: (Kernel :> es) => Expr -> Expr -> Eff es Bool
linear x v
  | freeOf v x || not (polynomial x v) = pure False
  | otherwise = do
      d <- evaluate (apply (systemSymbol "D") [v, x])
      pure (freeOf d x && d /= Int_ 0)

-- | Whether an expression is a polynomial in @x@ times non-negative integer
-- powers of @Sin@ and @Cos@ of arguments linear in @x@, of total degree at
-- least 2, that @TrigReduce@ should linearize: one with a factor that is not
-- free of @x@, or with two arguments, or with every power even. A product
-- with an odd power and one argument is the substitution's, whose answer
-- keeps the argument as written.
trigPowers :: (Kernel :> es) => Expr -> Expr -> Eff es Bool
trigPowers x u
  | degree >= 2
      && all (polynomial x) rest
      && all (\(_, _, k) -> k >= 1) powers
      && (not (all (`freeOf` x) rest) || length arguments > 1 || all (\(_, _, k) -> even k) powers) =
      allM (linear x) arguments
  | otherwise = pure False
  where
    (trig, rest) = partition (isJust . sinCosPower) (factorsOf u)
    powers = mapMaybe sinCosPower trig
    degree = sum [k | (_, _, k) <- powers]
    arguments = ordNub [a | (_, a, _) <- powers]

-- | Whether an expression is a product of integer powers of @Sin@ and
-- @Cos@ of one argument linear in @x@, one of them negative: what the
-- substitutions integrate, and what a polynomial times one is integrated
-- by parts against.
trigQuotient :: (Kernel :> es) => Expr -> Expr -> Eff es Bool
trigQuotient x u = case traverse sinCosPower (factorsOf u) of
  Just powers@(_ : _)
    | [a] <- ordNub [b | (_, b, _) <- powers],
      any (\(_, _, k) -> k < 0) powers ->
        linear x a
  _ -> pure False

-- | A factor @Sin[a]^k@ or @Cos[a]^k@, @k@ a non-zero integer: the head, the
-- argument and the power.
sinCosPower :: Expr -> Maybe (Symbol, Expr, Integer)
sinCosPower = \case
  Power t (Int_ k) | k /= 0, Just (h, a) <- sinCos t -> Just (h, a, k)
  t | Just (h, a) <- sinCos t -> Just (h, a, 1)
  _ -> Nothing
  where
    sinCos = \case
      Call h [a] | h == sSin || h == sCos -> Just (h, a)
      _ -> Nothing

sSin, sCos :: Symbol
sSin = systemSymbol "Sin"
{-# NOINLINE sSin #-}
sCos = systemSymbol "Cos"
{-# NOINLINE sCos #-}

-- | The vocabulary's names, which resolve to @Cassini`Integrate`@ whatever
-- the registry defines.
vocabulary :: [Text]
vocabulary = "Int" : [d.defSymbol.symName | d <- definitions]

-- | The rules, one a line, in the infix syntax.
ruleTexts :: [Text]
ruleTexts =
  -- Linearity: a sum term by term, and the factors free of x out of a product.
  [ "Int[u_Plus, x_Symbol] := Map[Function[w, Int[w, x]], u]",
    "Int[u_Times, x_Symbol] := FreeFactors[u, x]*Int[NonfreeFactors[u, x], x] /; FreeFactors[u, x] =!= 1",
    "Int[c_, x_Symbol] := c*x /; FreeQ[c, x]",
    -- Powers of x, and of a linear v. The answer for a symbolic exponent is
    -- the generic one (D22).
    "Int[x_^m_., x_Symbol] := x^(m + 1)/(m + 1) /; FreeQ[m, x] && NeQ[m, -1]",
    "Int[x_^-1, x_Symbol] := Log[x]",
    "Int[v_^m_., x_Symbol] := v^(m + 1)/(D[v, x]*(m + 1)) /; FreeQ[m, x] && NeQ[m, -1] && LinQ[v, x]",
    "Int[v_^-1, x_Symbol] := Log[v]/D[v, x] /; LinQ[v, x]",
    -- A polynomial times a power of a linear v: substitute t = v, expand in
    -- t, and substitute back.
    "Int[u_*v_^m_, x_Symbol] := ReplaceAll[Int[Expand[ReplaceAll[u, x -> (x - Coefficient[v, x, 0])/D[v, x]]*x^m], x], x -> v]/D[v, x] /; FreeQ[m, x] && LinQ[v, x] && v =!= x && PolyQ[u, x] && !FreeQ[u, x]",
    -- Exponentials of a linear v, and a power of x times one, by parts.
    "Int[F_^v_, x_Symbol] := F^v/(D[v, x]*Log[F]) /; FreeQ[F, x] && LinQ[v, x]",
    "Int[F_^v_*G_^w_, x_Symbol] := F^v*G^w/(D[v, x]*Log[F] + D[w, x]*Log[G]) /; FreeQ[{F, G}, x] && LinQ[v, x] && LinQ[w, x] && !EqQ[D[v, x]*Log[F] + D[w, x]*Log[G], 0]",
    "Int[x_^m_.*F_^v_, x_Symbol] := x^m*F^v/(D[v, x]*Log[F]) - m/(D[v, x]*Log[F])*Int[x^(m - 1)*F^v, x] /; FreeQ[F, x] && LinQ[v, x] && IGtQ[m, 0]",
    -- Logarithms of a linear v: a power, by parts; a power of x times a
    -- power of Log[c x], by parts; and a polynomial times a power of
    -- Log[v], by substituting t = v.
    "Int[Log[v_]^n_., x_Symbol] := v*Log[v]^n/D[v, x] - n*Int[Log[v]^(n - 1), x] /; LinQ[v, x] && IGtQ[n, 0]",
    "Int[x_^m_.*Log[c_.*x_]^n_., x_Symbol] := x^(m + 1)*Log[c*x]^n/(m + 1) - n/(m + 1)*Int[x^m*Log[c*x]^(n - 1), x] /; FreeQ[{c, m}, x] && NeQ[m, -1] && IGtQ[n, 0]",
    "Int[x_^-1*Log[c_.*x_]^n_., x_Symbol] := Log[c*x]^(n + 1)/(n + 1) /; FreeQ[{c, n}, x] && NeQ[n, -1]",
    "Int[u_*Log[v_]^n_., x_Symbol] := ReplaceAll[Int[Expand[ReplaceAll[u, x -> (x - Coefficient[v, x, 0])/D[v, x]]]*Log[x]^n, x], x -> v]/D[v, x] /; LinQ[v, x] && IGtQ[n, 0] && PolyQ[u, x] && !FreeQ[u, x] && NeQ[Coefficient[v, x, 0], 0]",
    -- Tangent, cotangent, secant and cosecant as sines and cosines.
    "Int[u_, x_Symbol] := Int[ReplaceAll[u, {Tan[w_] :> Sin[w]/Cos[w], Cot[w_] :> Cos[w]/Sin[w], Sec[w_] :> 1/Cos[w], Csc[w_] :> 1/Sin[w]}], x] /; !FreeQ[u, Tan | Cot | Sec | Csc]",
    -- Sine and cosine of a linear v, and a power of x times one, by parts.
    "Int[Sin[v_], x_Symbol] := -Cos[v]/D[v, x] /; LinQ[v, x]",
    "Int[Cos[v_], x_Symbol] := Sin[v]/D[v, x] /; LinQ[v, x]",
    "Int[x_^m_.*Sin[v_], x_Symbol] := -x^m*Cos[v]/D[v, x] + m/D[v, x]*Int[x^(m - 1)*Cos[v], x] /; LinQ[v, x] && IGtQ[m, 0]",
    "Int[x_^m_.*Cos[v_], x_Symbol] := x^m*Sin[v]/D[v, x] - m/D[v, x]*Int[x^(m - 1)*Sin[v], x] /; LinQ[v, x] && IGtQ[m, 0]",
    -- Non-negative powers of sines and cosines, times a polynomial:
    -- linearized.
    "Int[u_, x_Symbol] := Int[Expand[TrigReduce[u]], x] /; TrigPowersQ[u, x]",
    -- A power of x times a quotient of sines and cosines, by parts.
    "Int[x_^m_.*u_, x_Symbol] := With[{w = Int[u, x]}, x^m*w - m*Int[x^(m - 1)*w, x]] /; IGtQ[m, 0] && TrigQuotientQ[u, x]",
    -- A negative even power of a sine or a cosine, reduced towards 0.
    "Int[Sin[v_]^n_, x_Symbol] := Cos[v]*Sin[v]^(n + 1)/(D[v, x]*(n + 1)) + (n + 2)/(n + 1)*Int[Sin[v]^(n + 2), x] /; LinQ[v, x] && EvenQ[n] && ILtQ[n, -1]",
    "Int[Cos[v_]^n_, x_Symbol] := -Sin[v]*Cos[v]^(n + 1)/(D[v, x]*(n + 1)) + (n + 2)/(n + 1)*Int[Cos[v]^(n + 2), x] /; LinQ[v, x] && EvenQ[n] && ILtQ[n, -1]",
    -- Sin^m Cos^n with an odd power, or with a negative one. An odd power
    -- of the sine: t = Cos[v]; of the cosine: t = Sin[v].
    "Int[Sin[v_]^m_.*Cos[v_]^n_., x_Symbol] := -ReplaceAll[Int[Expand[(1 - x^2)^((m - 1)/2)*x^n], x], x -> Cos[v]]/D[v, x] /; LinQ[v, x] && OddQ[m] && IntegerQ[n]",
    "Int[Sin[v_]^m_, x_Symbol] := -ReplaceAll[Int[Expand[(1 - x^2)^((m - 1)/2)], x], x -> Cos[v]]/D[v, x] /; LinQ[v, x] && OddQ[m] && (ILtQ[m, 0] || IGtQ[m, 1])",
    "Int[Sin[v_]^m_.*Cos[v_]^n_., x_Symbol] := ReplaceAll[Int[Expand[x^m*(1 - x^2)^((n - 1)/2)], x], x -> Sin[v]]/D[v, x] /; LinQ[v, x] && OddQ[n] && IntegerQ[m]",
    "Int[Cos[v_]^n_, x_Symbol] := ReplaceAll[Int[Expand[(1 - x^2)^((n - 1)/2)], x], x -> Sin[v]]/D[v, x] /; LinQ[v, x] && OddQ[n] && (ILtQ[n, 0] || IGtQ[n, 1])",
    -- Both even, one negative: the other written in it, and expanded.
    "Int[Sin[v_]^m_*Cos[v_]^n_, x_Symbol] := Int[Expand[(1 - Cos[v]^2)^(m/2)*Cos[v]^n], x] /; LinQ[v, x] && EvenQ[m] && EvenQ[n] && IGtQ[m, 0] && ILtQ[n, 0]",
    "Int[Sin[v_]^m_*Cos[v_]^n_, x_Symbol] := Int[Expand[(1 - Sin[v]^2)^(n/2)*Sin[v]^m], x] /; LinQ[v, x] && EvenQ[m] && EvenQ[n] && IGtQ[n, 0] && ILtQ[m, 0]",
    -- Both even and negative: t = Tan[v], a Laurent polynomial in t.
    "Int[Sin[v_]^m_*Cos[v_]^n_, x_Symbol] := ReplaceAll[Int[Expand[x^m*(1 + x^2)^(-(m + n)/2 - 1)], x], x -> Sin[v]/Cos[v]]/D[v, x] /; LinQ[v, x] && EvenQ[m] && EvenQ[n] && ILtQ[m, 0] && ILtQ[n, 0]",
    -- A product or power that expands. One blank ranks this before the rules
    -- for a power of a linear v, so it must leave (a + b x)^(7/3) to them,
    -- which Expand would split into roots.
    "Int[u_, x_Symbol] := Int[ExpandIntegerPowers[u], x] /; ExpandIntegerPowers[u] =!= u"
  ]

-- | How the rules' names resolve, given the front end's resolution.
resolver :: (Text -> Symbol) -> Text -> Symbol
resolver front n
  | n `elem` vocabulary = private n
  | s <- front n, s.symContext == "System`" = s
  | otherwise = private n

-- | Each rule read as a left-hand side and a right-hand side, or why it does
-- not read.
readRule :: (Text -> Symbol) -> Text -> Either Text (Expr, Expr)
readRule front t = case parseExpr (resolver front) t of
  Left err -> Left (t <> ": " <> err)
  Right (Call s [lhs@(Call h _), rhs]) | s == sSetDelayed, h == sInt -> Right (lhs, rhs)
  Right _ -> Left (t <> ": not Int[…] := …")

-- | The rules that do not read, with why: none, which @cassini-test@ checks.
ruleErrors :: (Text -> Symbol) -> [Text]
ruleErrors front = lefts (map (readRule front) ruleTexts)

-- | Load the rules into a state, as built-in downvalues of @Int@; a rule that
-- does not read is skipped ('ruleErrors').
loadRules :: (Text -> Symbol) -> KernelState -> KernelState
loadRules front st = foldl' add st (rights (map (readRule front) ruleTexts))
  where
    add s (lhs, rhs) = s & symbolEntry sInt % rulesAt DownValue %~ insertRule (mkRule Builtin lhs (Delayed rhs))
