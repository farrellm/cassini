{-# LANGUAGE PatternSynonyms #-}

-- | The layered zero test (DESIGN.md §5.6).
--
-- Source: @references/papers/foundations/richardson1968_*.pdf@ — for the
-- class of expressions over the rationals, π, ln 2, a variable, @+ - *@,
-- composition, and @sin@/@exp@/@abs@, the predicate @E = 0@ is undecidable;
-- and @references/papers/foundations/baker1975_*.pdf@ Theorem 2.1, for layer
-- 3's linear forms in logarithms.
--
-- 'Nothing' is "I do not know", returned honestly rather than collapsed into
-- @'Just' 'False'@. The layers, tried in order:
--
-- 1. an exact number, decided at once;
-- 2. structural identity after automatic simplification, reached by
--    evaluating (§4.3): an evaluated 0 proves 'True';
-- 2″. every @RootSum@ of a form rational in the root replaced by its value,
--    a trace ('rootSums');
-- 2′. every @Log@ of a positive product of rational powers of rationals
--    written over one coprime basis of the integers in them
--    ('logsOfRationals'), so that the logarithms layer 3 reads are of
--    multiplicatively independent integers;
-- 3. the polynomial normal form of the numerator, read as a rational
--    function of its generalized variables ("Cassini.Poly.Convert"). Zero
--    proves 'True'. Non-zero proves 'False' only when every generalized
--    variable is a free symbol or one of 2′'s logarithms, of degree at most
--    1 in those jointly, and then means /not identically zero/: a non-zero
--    linear form over ℚ in @1@ and the logarithms of multiplicatively
--    independent rationals is not 0, by Baker's theorem on linear forms in
--    logarithms (§5.6).
--    The expansion is reached only when 'nonZeroAtSample' cannot show the
--    numerator non-zero at a point modulo a prime: a symbolic difference
--    that is not an identity is answered at the cost of reading it, not of
--    expanding it, so @(x + 1)^20000 == 0@ does not hang;
-- 3‴. when a generalized variable is a power with an exponent that is not
--    an integer, each base's powers written through one variable: for a
--    base @b@ and the non-numeric part @m@ of a term @c m@ of an exponent,
--    @t = b^(m/Q)@, @Q@ the least common denominator of the @c@s, so that
--    @b^(c m) = t^(c Q)@; and for @m = 1@, @t^Q = b@ reduces the numerator.
--    Under principal powers, @b^(p/Q) = (b^(1/Q))^p@ and
--    @b^(m₁ + m₂) = b^m₁ b^m₂@ hold identically, so zero proves 'True';
--    nothing here proves 'False'. This decides @D[(1 + x)^(3/2)] =
--    3/2 Sqrt[1 + x]@ and @a^(2 k x) = (a^(k x))^2@. Each expansion is
--    skipped past a budget of its own ('powersBudget');
-- 3″. when a generalized variable has a circular head, each argument held
--    whole: the circular functions written as sines and cosines, the
--    numerator read as a polynomial in them, and every @Cos[a]^k@, @k ≥ 2@,
--    rewritten by @Cos[a]^2 = 1 - Sin[a]^2@. Zero proves 'True', and
--    nothing here proves 'False': two arguments that differ by a constant
--    are dependent variables. Skipped past layer 3′'s budget, counted with
--    each function a single term. This decides an identity in one argument
--    that layer 3′ loses by expanding the argument, @Sin[a]^3 =
--    Sin[a] (1 - Cos[a]^2)@ for @a = π/12 - 3x@;
-- 3′. when a generalized variable has a circular or hyperbolic head,
--    @Cassini`TrigZero@, whose built-in downvalue is @Simplify_trig@
--    (§4.12): 0 proves 'True', and nothing here proves 'False'. Skipped,
--    for 'Nothing', past a budget on the size of the expansion
--    ('trigonometricBudget').
--
-- An expression with an infinity or @Indeterminate@ in it stops after layer
-- 2: a polynomial identity says nothing about @Infinity - Infinity@.
module Cassini.Zero (isZero, sTrigZero) where

import Cassini.Attributes (Attribute (Constant, Protected), member)
import Cassini.Core.Expr (Expr, apply, mkApp, mkRational, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (Symbol, sComplexInfinity, sDirectedInfinity, sIndeterminate, symbol, systemSymbol)
import Cassini.Eval.Kernel (Kernel, evaluate, lookupSymbol, quietly)
import Cassini.Number (Number (NInt), toRational')
import Cassini.Number.Integer (multiplicity)
import Cassini.Poly.Convert (commonPowerNumerator, fromPolynomial, nonZeroAtSample, rationalVariables, toRationalFunction)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Trace (rootSum)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Rules (SymbolInfo (..), ValueKind (OwnValue), hasRulesOf)
import Cassini.Structure (angleTerms, freeOf)
import Data.Map.Strict qualified as Map
import Data.Vector qualified as V
import Effectful (Eff, (:>))

-- | Whether an expression is zero, by the layers above.
--
-- An evaluated non-number with a non-free generalized variable is not
-- 'Just' 'False': @Sin[x]^2 + Cos[x]^2 - 1@ is a non-zero polynomial in
-- @{Sin[x], Cos[x]}@, and zero.
isZero :: (Kernel :> es) => Expr -> Eff es (Maybe Bool)
isZero e = case e of
  Num n -> pure (Just (n == NInt 0))
  _ ->
    evaluate e >>= \case
      Num n -> pure (Just (n == NInt 0))
      v0
        | not (finite v0) -> pure Nothing
        | otherwise -> do
            (v, logAtoms) <- logsOfRationals =<< rootSums v0
            let vs = rationalVariables v
                notIdenticallyZero = do
                  independent <- allM (\u -> if u `elem` logAtoms then pure True else freeSymbol u) (varList vs)
                  if independent && linearIn logAtoms vs v then pure (Just False) else trigonometric vs v
            if nonZeroAtSample vs v
              then notIdenticallyZero
              else case fst <$> toRationalFunction @Lex vs v of
                Just n | Multi.isZero n -> pure (Just True)
                Just _ -> notIdenticallyZero
                Nothing -> trigonometric vs v

-- | Layer 2″: every @RootSum[R, F]@ with @R@ a polynomial over ℚ and
-- @F@ a rational function of the root, over the field of the other
-- generalized variables, none of which depends on the root, replaced by
-- its value in that field, the trace ("Cassini.Poly.Trace"). @D@ of an
-- antiderivative that @Integrate@ wrote with @RootSum@s is such a sum, so
-- layer 3 then reads it as the rational function it is.
rootSums :: (Kernel :> es) => Expr -> Eff es Expr
rootSums v = case ordNub (calls v) of
  [] -> pure v
  cs -> do
    traced <- forM cs $ \c -> fmap (c,) <$> traceOf c
    case Map.fromList (catMaybes traced) of
      table
        | Map.null table -> pure v
        | otherwise -> evaluate (replace table v)
  where
    calls u = case u of
      Call h [_, _] | h == sRootSum -> [u]
      App h as -> calls h <> concatMap calls (toList as)
      _ -> []
    replace table u
      | Just t <- Map.lookup u table = t
      | App h as <- u = mkApp (replace table h) (fmap (replace table) as)
      | otherwise = u
    root = Sym (symbol "Cassini`Zero`" "root")
    traceOf c = case c of
      Call _ [r, f] | freeOf c root -> do
        rBody <- evaluate (mkApp r (V.singleton root))
        fBody <- evaluate (mkApp f (V.singleton root))
        pure $ do
          rQ <- polynomialOverQ rBody
          let fvs = rationalVariables fBody
          guard (all (\u -> u == root || freeOf u root) (varList fvs))
          (n, d) <- toRationalFunction @Lex fvs fBody
          t <- rootSum embed rQ (inRoot n) (inRoot d)
          pure (Times [fromPolynomial (Frac.numeratorOf t), Power (fromPolynomial (Frac.denominatorOf t)) (Int_ (-1))])
      _ -> pure Nothing
    embed = Frac.fromPolynomial . Multi.constant
    inRoot = Uni.mapCoefficients Frac.fromPolynomial . Multi.asRecursive root
    polynomialOverQ u = do
      let us = rationalVariables u
      guard (all (== root) (varList us))
      (n, d) <- toRationalFunction @Lex us u
      guard (isJust (Multi.constantValue d))
      Uni.fromCoefficients <$> traverse Multi.constantValue (Uni.coefficients (Multi.asRecursive root n))

-- | Layer 2′: every @Log@ of a positive product of rational powers of
-- rationals written over one coprime basis of the integers in them, so
-- that @Log[4] - 2 Log[2]@ is 0 and @Log[6]@ is @Log[2] + Log[3]@; with the
-- @Log@s of the basis, which are the atoms layer 3 then reads. For @q > 0@
-- and a real @s@, @Log[q^s] = s Log[q]@ and @Log[p q] = Log[p] + Log[q]@
-- on the principal branch.
logsOfRationals :: (Kernel :> es) => Expr -> Eff es (Expr, [Expr])
logsOfRationals v = case logArguments v of
  [] -> pure (v, [])
  arguments -> do
    let basis = coprimeBasis (concat [[numerator q, denominator q] | (q, _) <- concat arguments])
        atom b = apply sLog [Int_ b]
        written factors =
          Plus
            [ Times [mkRational (sum [s * fromIntegral (exponentOf b q) | (q, s) <- factors]), atom b]
            | b <- basis
            ]
        exponentOf b q = fst (multiplicity b (numerator q)) - fst (multiplicity b (denominator q))
        rewrite u = case u of
          Call h [a] | h == sLog, Just factors <- positiveRadical a -> written factors
          App h as -> mkApp (rewrite h) (fmap rewrite as)
          _ -> u
    w <- evaluate (rewrite v)
    pure (w, map atom basis)
  where
    logArguments u = case u of
      Call h [a] | h == sLog, Just factors <- positiveRadical a -> [factors]
      App h as -> logArguments h <> concatMap logArguments (toList as)
      _ -> []

-- | A positive product of rational powers of positive rationals, as its
-- factors @(q, s)@ for @q^s@.
positiveRadical :: Expr -> Maybe [(Rational, Rational)]
positiveRadical = \case
  Times fs -> concat <$> traverse factor fs
  u -> factor u
  where
    factor = \case
      Num n | q <- toRational' n, q > 0 -> Just [(q, 1)]
      Power (Num n) (Num s) | q <- toRational' n, q > 0 -> Just [(q, toRational' s)]
      _ -> Nothing

-- | A coprime basis of the integers past 1 in a list: pairwise coprime
-- integers past 1 over which each of them is a product. Their logarithms
-- are linearly independent over ℚ, by unique factorization.
coprimeBasis :: [Integer] -> [Integer]
coprimeBasis = go []
  where
    go basis = \case
      [] -> sort basis
      n : ns
        | n <= 1 -> go basis ns
        | Just b <- find (\b -> gcd b n > 1) basis,
          g <- gcd b n ->
            go (filter (/= b) basis) (g : b `div` g : n `div` g : ns)
        | otherwise -> go (n : basis) ns

-- | Whether the numerator and denominator are each of degree at most 1 in
-- these logarithms jointly. With every other variable free, a non-zero
-- numerator is then not identically zero: at a point of the free symbols
-- where a coefficient is not 0, it is a non-zero linear form over ℚ in
-- @1@ and logarithms of multiplicatively independent rationals, which is not
-- 0 by Baker's theorem. A product of two is past what is known
-- (Schanuel's conjecture).
linearIn :: [Expr] -> Multi.Vars Expr -> Expr -> Bool
linearIn [] _ _ = True
linearIn atoms vs v = case toRationalFunction @Lex vs v of
  Just (n, d) -> linear n && linear d
  Nothing -> False
  where
    linear p = and [sum [e | (u, e) <- monomial, u `elem` atoms] <= 1 | (monomial, _) <- Multi.toTerms p]

-- | Layers 3‴ and 3′, the first to prove zero.
trigonometric :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigonometric vs v = firstProof [pure (commonPowers vs v), trigZero vs v]
  where
    firstProof = \case
      [] -> pure Nothing
      m : ms ->
        m >>= \case
          Just True -> pure (Just True)
          _ -> firstProof ms

-- | Layer 3‴: 'Just' 'True' when the numerator, read with each base's
-- powers through one variable and reduced by @t^Q = b@
-- ('commonPowerNumerator'), is 0. Each of its two readings only while
-- 'powersCost' is within 'powersBudget', so that one after the
-- substitution, @(t + 1)^20000@ from @(Sqrt[x] + 1)^20000@, or after the
-- reduction, @t (1 + x)^100000@ from @(1 + x)^(200001/2)@, is 'Nothing'
-- rather than a hang.
commonPowers :: Multi.Vars Expr -> Expr -> Maybe Bool
commonPowers vs v
  | any fractionalPower (varList vs),
    Just n <- commonPowerNumerator (\u -> powersCost u <= powersBudget) v,
    Multi.isZero n =
      Just True
  | otherwise = Nothing
  where
    fractionalPower = \case
      Power _ (Int_ _) -> False
      Power _ _ -> True
      _ -> False

-- | Whether an expression is a call of one of these heads.
hasHeadIn :: [Symbol] -> Expr -> Bool
hasHeadIn hs = \case
  App (Sym f) _ -> f `elem` hs
  _ -> False

-- | Layer 3′: 'Just' 'True' when @Cassini`TrigZero@ simplifies the
-- expression to 0: first by the Pythagorean identities with each argument
-- held whole, within the budget on 'atomCost', then by @Simplify_trig@,
-- within the budget on 'expansionCost'; past the second, @TrigZero[e,
-- False]@ asks for the first alone. Its messages are its own working, so
-- they are kept off the queue.
trigZero :: (Kernel :> es) => Multi.Vars Expr -> Expr -> Eff es (Maybe Bool)
trigZero vs v
  | any (hasHeadIn circularAndHyperbolic) (varList vs),
    atomCost v <= trigonometricBudget =
      quietly Nothing (evaluate (apply sTrigZero (v : [Sym (systemSymbol "False") | expansionCost v > trigonometricBudget || contractionTerms v > contractionBudget]))) <&> \case
        Num (NInt 0) -> Just True
        _ -> Nothing
  | otherwise = pure Nothing

-- | Layer 3′'s budget on 'expansionCost'. @Simplify_trig@ expands and
-- reduces, at a cost that grows with the terms of the expansion and their
-- degree; within this budget every input measured took under a second
-- (@(Sin[x] + Cos[x])^64@, @(Sin[x] + Cos[y] + Sin[z])^16@), and past it
-- the time climbs steeply (@(Sin[x] + Cos[y] + Sin[z])^32@, 13 s). The
-- layer proves only 'True', so skipping it is 'Nothing', never a wrong
-- answer (D54).
trigonometricBudget :: Integer
trigonometricBudget = 5000

-- | A bound on the terms of an expression's expansion times its degree,
-- reading anything but a sum, a product, an integer power or a circular or
-- hyperbolic function as one term of degree one. A power of a sum of @t@
-- terms has at most \(\binom{n + t - 1}{t - 1}\) terms. A circular or
-- hyperbolic function expands by its argument as written (§4.12, D51):
-- @Sin[n₁ θ₁ + … + nₖ θₖ]@ has at most
-- \(2^{k-1} \prod (\lfloor |n_i| / 2 \rfloor + 1)\) terms, of degree
-- \(\sum |n_i|\): each multiple angle has at most that many, and the sum
-- formula doubles them per term. Each partial result is capped just past
-- 'trigonometricBudget', so a large exponent costs nothing to bound.
expansionCost :: Expr -> Integer
expansionCost = costWith trigonometricBudget True

-- | A bound on the terms @Simplify_trig@'s contraction writes: each integer
-- power of a sine or cosine a sum of @⌊|n|/2⌋ + 1@ multiple angles, which
-- 'expansionCost' counts as one term. @Cos[a]^50 Cos[b]^50 Cos[c]^50 - 1@,
-- 26³ terms by it and 150 by 'expansionCost', took 6 s.
contractionTerms :: Expr -> Integer
contractionTerms = fst . costParts contractionBudget True True

-- | Layer 3′'s budget on 'contractionTerms', past which only the first
-- stage runs. @Simplify_trig@ alone took 1.4 s at 2,744 terms
-- (@Cos[a]^26 Cos[b]^26 Cos[c]^26 - 1@) and 3 s at 4,913; of the Rubi
-- suite's trigonometric problems it proves, the most is 2,042 (D54).
contractionBudget :: Integer
contractionBudget = 2500

-- | 'expansionCost' with each circular or hyperbolic function one term of
-- degree one: layer 3″'s, which holds every argument whole.
atomCost :: Expr -> Integer
atomCost = costWith trigonometricBudget False

-- | Layer 3‴'s budget on 'powersCost'. Within it every power measured
-- expanded in under three seconds (@(t + y + z)^100@, 1.4 s;
-- @(t + w + y + z)^40@, 2.1 s); past it the time climbs steeply
-- (@(t + y + z)^200@, 28 s), and @(Sqrt[x] + 1)^20000 == 0@, unbudgeted,
-- did not finish. Like layer 3′'s, the layer proves only 'True', so
-- skipping it is 'Nothing' (D54).
powersBudget :: Integer
powersBudget = 1000000

-- | The largest 'atomCost' of an integer power of a sum in an expression,
-- capped just past 'powersBudget': layer 3‴'s, before it expands. Only a
-- power is counted, the short notation for a long expansion; a sum of
-- products is written out, and bounding it with the rest left 12 solved
-- Rubi problems undecided whose expansion took 0.2 s, among them one at
-- 1.7·10⁶ by that bound (DESIGN.md §5.6). A product multiplies its
-- factors' costs: its expansion multiplies their terms, so @(1 + x)^40 …
-- (1 + v)^40@, five factors each within the budget, is about 41⁵ terms,
-- not 41.
powersCost :: Expr -> Integer
powersCost = \case
  u@(Power (Plus _) (Int_ _)) -> costWith powersBudget False u
  Times fs -> case filter (> 0) (map powersCost fs) of
    [] -> 0
    cs -> foldl' (\c a -> min (powersBudget + 1) (c * a)) 1 cs
  Power b e -> max (powersCost b) (powersCost e)
  App h as -> foldl' (\c a -> max c (powersCost a)) (powersCost h) as
  _ -> 0

-- | 'expansionCost' under a budget, with arguments expanded or held whole.
-- Each partial result is capped just past the budget.
costWith :: Integer -> Bool -> Expr -> Integer
costWith budget expandArguments e = let (t, d) = costParts budget expandArguments False e in t * max 1 d

-- | 'costWith''s terms and degree, with each integer power of a sine or
-- cosine counted, when @contract@, as the multiple angles it contracts to.
costParts :: Integer -> Bool -> Bool -> Expr -> (Integer, Integer)
costParts budget expandArguments contract = go
  where
    cap = min (budget + 1)
    go = \case
      Num _ -> (1, 0)
      Plus ts -> let rs = map go ts in (cap (sum (map fst rs)), cap (foldl' max 0 (map snd rs)))
      Times fs -> let rs = map go fs in (cap (product (map fst rs)), cap (sum (map snd rs)))
      -- contraction writes a power of a sine or cosine as a sum of
      -- ⌊|n|/2⌋ + 1 multiple angles
      Power b@(Call f [_]) (Int_ n) | contract, f `elem` circularAndHyperbolic -> let (t, d) = go b in (cap (multisets t (abs n) * (abs n `div` 2 + 1)), cap (abs n * d))
      Power b (Int_ n) -> let (t, d) = go b in (multisets t (abs n), cap (abs n * d))
      Call f [a] | expandArguments, f `elem` circularAndHyperbolic -> let ms = multipliers a in (cap (2 ^ max 0 (length ms - 1) * product (map (\m -> m `div` 2 + 1) ms)), cap (sum ms))
      _ -> (1, 1)
    -- An integer multiple other than 1 is a multiple angle, and any other
    -- term stands as it is (Cassini.Structure.angleTerms).
    multipliers = map (\(q, _) -> if denominator q == 1 then cap (abs (numerator q)) else 1) . toList . angleTerms
    -- The multisets of size n from t terms, capped: the factors are each
    -- at least one, so stopping once past the cap is safe.
    multisets t n = loop 1 1
      where
        loop acc k
          | k >= t || acc > budget = cap acc
          | otherwise = loop (acc * (n + k) `div` k) (k + 1)

-- | The internal head layer 3′ evaluates, protected, in a context no user
-- symbol is read into, so that a user's definition on @Simplify@ cannot
-- change what 'isZero' proves (§5.6). "Cassini.Builtins.Simplify" gives it
-- its downvalue.
sTrigZero :: Symbol
sTrigZero = symbol "Cassini`" "TrigZero"
{-# NOINLINE sTrigZero #-}

-- | The heads of §4.11's circular and hyperbolic functions.
circularAndHyperbolic :: [Symbol]
circularAndHyperbolic =
  map systemSymbol ["Sin", "Cos", "Tan", "Cot", "Sec", "Csc", "Sinh", "Cosh", "Tanh", "Coth", "Sech", "Csch"]
{-# NOINLINE circularAndHyperbolic #-}

sRootSum, sLog :: Symbol
sRootSum = systemSymbol "RootSum"
{-# NOINLINE sRootSum #-}
sLog = systemSymbol "Log"
{-# NOINLINE sLog #-}

-- | A symbol with no value that is not a built-in constant: neither
-- @Protected@ nor @Constant@, and with no own value.
freeSymbol :: (Kernel :> es) => Expr -> Eff es Bool
freeSymbol = \case
  Sym s -> do
    info <- lookupSymbol s
    let attrs = info.siAttributes
    pure (not (member Protected attrs || member Constant attrs || hasRulesOf OwnValue info))
  _ -> pure False

-- | No infinity and no @Indeterminate@ anywhere in it.
finite :: Expr -> Bool
finite = \case
  Sym s -> s /= sIndeterminate && s /= sComplexInfinity
  App h as -> h /= Sym sDirectedInfinity && finite h && all finite as
  _ -> True
