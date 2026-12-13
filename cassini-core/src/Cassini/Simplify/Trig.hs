{-# LANGUAGE PatternSynonyms #-}

-- | Trigonometric expansion, contraction and simplification, circular and
-- hyperbolic (DESIGN.md §4.12).
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §7.1 (Fig. 7.3,
-- @Expand_trig@ and @Expand_trig_rules@, the multiple-angle formulas
-- (7.20)–(7.21), Exercises 5, 8 and 9), §7.2 (Figs. 7.6–7.8,
-- @Contract_trig@, @Contract_trig_rules@ and @Contract_trig_product@; the
-- power reductions (7.35)–(7.36), Exercises 7 and 9; Fig. 7.10,
-- @Simplify_trig@), §5.2 (@Trig_substitute@) and §4.2 Exercise 12
-- (@Separate_sin_cos@).
--
-- The hyperbolic extension (Exercises 9 of §7.1 and §7.2) separates a
-- product's operands three ways — circular, hyperbolic, the rest — and
-- contracts each group alone, so nothing contracts @Sin[x] Sinh[y]@.
--
-- Every intermediate is built with "Cassini.Simplify.Elementary"'s 'nodeE',
-- so a @Cos[π/6]@ that expansion exposes becomes a number mid-algorithm,
-- which Example 7.17 needs. An argument contraction builds is algebraically
-- expanded before the function is applied: Definition 7.11 requires every
-- complete subexpression to be expanded, and @Cos[2 (x + y)]@ and
-- @Cos[2 x + 2 y]@ would otherwise be two spellings that do not cancel.
--
-- Expansion reads a sine's or cosine's argument as it is written, as
-- WL 15.0.1's @TrigExpand@ does, and not as §7.1 Exercise 8 asks (D51):
-- the formulas take its sums, its integer multiples and a number times a
-- sum, and nothing inside it is expanded. Expanding inside first turns
-- @Sin[(x + 1)^7]@ into multiple angles of @21 x^5@ and @35 x^4@, whose
-- product has millions of terms.
module Cassini.Simplify.Trig
  ( expandTrig,
    contractTrig,
    expandTrigRules,
    trigSubstitute,
    simplifyTrig,
    zeroByAtoms,
    isTrigExpanded,
    isTrigContracted,
  )
where

import Cassini.Core.Expr (Expr, apply, mkApp, mkRational, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Times)
import Cassini.Core.Symbol (sPower, sTimes)
import Cassini.Poly.Convert (fromPolynomial, rationalVariables, toRationalFunction)
import Cassini.Poly.Multi (Lex)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Simplify.Automatic (Undefined (..))
import Cassini.Simplify.Elementary (Fn (..), call, everyNode, fnOf, fnSymbol, negateE, plus, power, rebuildArgs, rebuildE, subterms, times)
import Cassini.Simplify.Rational (algebraicExpand, algebraicExpandFrom, choose, denominator', expandMainOp, isAlgebraicExpanded, isAlgebraicExpandedNode, numerator', rationalizeExpression)
import Cassini.Structure (angleTerms)

-- $setup
-- >>> import Cassini.Core.Expr (apply, mkSymbol)
-- >>> import Cassini.Simplify.Elementary (fnSymbol)
-- >>> import Cassini.Core.Symbol (globalSymbol)
-- >>> let x = mkSymbol (globalSymbol "x"); y = mkSymbol (globalSymbol "y")

-- | Which family a sine or cosine belongs to.
data Family = Circular | Hyperbolic
  deriving stock (Eq)

-- | The sine and cosine of a family.
sinOf, cosOf :: Family -> Fn
sinOf = \case
  Circular -> Sin
  Hyperbolic -> Sinh
cosOf = \case
  Circular -> Cos
  Hyperbolic -> Cosh

-- | A sine or cosine of either family: its family, whether it is the sine,
-- and its argument.
sinCos :: Expr -> Maybe (Family, Bool, Expr)
sinCos = \case
  Call f [a] -> case fnOf f of
    Just Sin -> Just (Circular, True, a)
    Just Cos -> Just (Circular, False, a)
    Just Sinh -> Just (Hyperbolic, True, a)
    Just Cosh -> Just (Hyperbolic, False, a)
    _ -> Nothing
  _ -> Nothing

-- | The family of a sine or cosine.
familyOf :: Expr -> Maybe Family
familyOf = fmap (\(fam, _, _) -> fam) . sinCos

-- | Cohen's @Trig_substitute@ and its hyperbolic counterpart: @Tan@, @Cot@,
-- @Sec@ and @Csc@ in terms of @Sin@ and @Cos@, at every node. Each node is
-- normalized as it is rebuilt, so a denominator that becomes 0 on the way
-- is 'Undefined', as in the procedures that call it.
--
-- >>> trigSubstitute (apply (fnSymbol Tan) [x])
-- Right Times[Power[Cos[x], -1], Sin[x]]
trigSubstitute :: Expr -> Either Undefined Expr
trigSubstitute = go
  where
    go v = case v of
      App h as -> rebuildE go h as >>= substitute
      _ -> Right v
    substitute w = case w of
      Call f [a] | Just fn <- fnOf f -> case fn of
        Tan -> quotient Sin Cos a
        Cot -> quotient Cos Sin a
        Sec -> reciprocal Cos a
        Csc -> reciprocal Sin a
        Tanh -> quotient Sinh Cosh a
        Coth -> quotient Cosh Sinh a
        Sech -> reciprocal Cosh a
        Csch -> reciprocal Sinh a
        _ -> Right w
      _ -> Right w
    quotient f g a = do
      n <- call f a
      d <- call g a >>= (`power` Int_ (-1))
      times [n, d]
    reciprocal g a = call g a >>= (`power` Int_ (-1))

-- | Cohen's @Expand_trig@ (Fig. 7.3), strengthened as §7.1 Exercise 8 asks
-- so that every complete subexpression outside a sine's or cosine's
-- argument is also algebraically expanded, and extended to @Sinh@ and
-- @Cosh@ (Exercise 9). An argument is read as written (D51). @Tan@ and the
-- others are substituted first.
--
-- >>> expandTrig (apply (fnSymbol Sin) [Power (Plus [x, Int_ 1]) (Int_ 7)])
-- Right Sin[Power[Plus[1, x], 7]]
--
-- >>> expandTrig (apply (fnSymbol Sin) [Plus [x, y]])
-- Right Plus[Times[Cos[y], Sin[x]], Times[Cos[x], Sin[y]]]
expandTrig :: Expr -> Either Undefined Expr
expandTrig = trigSubstitute >=> expandSubstituted

-- | 'expandTrig' on an expression with no @Tan@ or the others left.
expandSubstituted :: Expr -> Either Undefined Expr
expandSubstituted = go
  where
    go u = case sinCos u of
      -- the argument as written: not expanded, and not walked
      Just (fam, isSin, a) -> rulesFor fam a >>= algebraicExpand . pick isSin
      Nothing -> case u of
        App h as -> do
          (as', v) <- rebuildArgs go h as
          -- the operands, and theirs: each is a result of go, so expanded,
          -- and a rebuilt node reuses them, a sum's terms spliced in a level down
          algebraicExpandFrom (subterms 1 as') v
        _ -> Right u
    pick isSin (s, c) = if isSin then s else c

-- | Cohen's @Expand_trig_rules@: the pair @(sin A, cos A)@, so that a sum of
-- @n@ terms costs @2 (n - 1)@ rule applications (§7.1 Exercise 6). Not
-- algebraically expanded.
expandTrigRules :: Expr -> Either Undefined (Expr, Expr)
expandTrigRules = rulesFor Circular

-- | @Expand_trig_rules@ for either family, over the argument's
-- 'angleTerms'.
rulesFor :: Family -> Expr -> Either Undefined (Expr, Expr)
rulesFor fam = sumRules fam . angleTerms

-- | The pair for one term: an integer multiple other than 1 by the
-- multiple-angle formulas, and any other term as it stands.
angleRules :: Family -> (Rational, Expr) -> Either Undefined (Expr, Expr)
angleRules fam (q, theta)
  | denominator q == 1,
    n /= 1,
    n /= 0 = do
      (s1, c1) <- angleRules fam (1, theta)
      let m = abs n
      sinN <- multiple fam True m s1 c1
      cosN <- multiple fam False m s1 c1
      -- sin and sinh are odd, cos and cosh even (§7.1 Exercise 5)
      sinN' <- if n < 0 then negateE sinN else Right sinN
      pure (sinN', cosN)
  | otherwise = do
      a <- if q == 1 then Right theta else times [mkRational q, theta]
      (,) <$> call (sinOf fam) a <*> call (cosOf fam) a
  where
    n = numerator q

-- | Lines 1–6 of @Expand_trig_rules@, on the terms of the sum: the first
-- term's pair, and the pair of the rest by recursion. Cohen's line 3 forms
-- the rest as the sum @A - Operand(A, 1)@; recursing on the list of terms
-- instead gives the same pairs without building a sum of the remaining terms
-- at every level, which would make the construction quadratic in the
-- number of terms (§8.4).
sumRules :: Family -> NonEmpty (Rational, Expr) -> Either Undefined (Expr, Expr)
sumRules fam = \case
  t :| [] -> angleRules fam t
  t :| (r : rest) -> do
    (sf, cf) <- angleRules fam t
    (sr, cr) <- sumRules fam (r :| rest)
    s <- sequence [times [sf, cr], times [cf, sr]] >>= plus
    c <- sequence [times [cf, cr], times ([Int_ (-1) | fam == Circular] <> [sf, sr])] >>= plus
    pure (s, c)

-- | The multiple-angle formulas (7.20)–(7.21), and their hyperbolic
-- counterparts from §7.1 Exercise 9: @sin(nθ)@ or @cos(nθ)@ for @n ≥ 1@ in
-- terms of @s = sin θ@ and @c = cos θ@.
multiple :: Family -> Bool -> Integer -> Expr -> Expr -> Either Undefined Expr
multiple fam isSin n s c = do
  terms <- forM [j | j <- [0 .. n], odd j == isSin] $ \j -> do
    -- j is odd for a sine and even for a cosine, so j `div` 2 serves both
    let sign = case fam of
          Circular -> (-1) ^ (j `div` 2)
          Hyperbolic -> 1
    cj <- power c (Int_ (n - j))
    sj <- power s (Int_ j)
    times [Int_ (sign * choose n j), cj, sj]
  plus terms

-- | Cohen's @Contract_trig@ (Fig. 7.6), for both families.
--
-- >>> contractTrig (Times [apply (fnSymbol Sin) [x], apply (fnSymbol Cos) [x]])
-- Right Times[Rational[1, 2], Sin[Times[2, x]]]
contractTrig :: Expr -> Either Undefined Expr
contractTrig u = case u of
  App h as -> do
    v <- rebuildE contractTrig h as
    if isProductOrPower v then contractRules v else Right v
  _ -> Right u

isProductOrPower :: Expr -> Bool
isProductOrPower = \case
  Call f _ -> f == sTimes || f == sPower
  _ -> False

-- | Cohen's @Contract_trig_rules@ (Fig. 7.7), with the three-way separation.
contractRules :: Expr -> Either Undefined Expr
contractRules u = do
  v <- expandMainOp u
  case v of
    Call p _ | p == sPower -> contractPower v
    Times fs -> do
      let (c, circ, hyp) = separate fs
      circ' <- contractGroup circ
      hyp' <- contractGroup hyp
      case (circ', hyp') of
        (Nothing, Nothing) -> Right v
        _ -> do
          rest <- times c
          d1 <- maybe (times circ) Right circ'
          d2 <- maybe (times hyp) Right hyp'
          times [rest, d1, d2] >>= expandMainOp
    Plus ys -> traverse (\y -> if isProductOrPower y then contractRules y else Right y) ys >>= plus
    _ -> Right v

-- | One family's factors, contracted: 'Nothing' when there is nothing to
-- contract (no factor, or a single sine or cosine).
contractGroup :: [Expr] -> Either Undefined (Maybe Expr)
contractGroup = \case
  [] -> Right Nothing
  [d]
    | isJust (sinCos d) -> Right Nothing
    | otherwise -> Just <$> contractPower d
  ds -> times ds >>= fmap Just . contractProduct

-- | @Separate_sin_cos@, three ways: the other factors, the circular ones and
-- the hyperbolic ones, where a sine or cosine to a positive integer power
-- counts as its family's.
separate :: [Expr] -> ([Expr], [Expr], [Expr])
separate = foldr place ([], [], [])
  where
    place f (c, circ, hyp) = case family f of
      Just Circular -> (c, f : circ, hyp)
      Just Hyperbolic -> (c, circ, f : hyp)
      Nothing -> (f : c, circ, hyp)
    family f = case f of
      Power b (Int_ n) | n > 0 -> familyOf b
      _ -> familyOf f

-- | Cohen's @Contract_trig_power@ (§7.2 Exercise 7, and Exercise 9 for the
-- hyperbolic pair): a positive integer power of a sine or cosine by the
-- power reductions, unfolded, one formula per parity; anything else as it is.
contractPower :: Expr -> Either Undefined Expr
contractPower v = case v of
  Call p [b, Int_ n]
    | p == sPower,
      n > 0,
      Just (fam, isSin, theta) <- sinCos b -> do
        let half = n `div` 2
            signOf j = case (fam, isSin) of
              (_, False) -> 1
              (Circular, True) -> (-1) ^ half * (-1) ^ j
              (Hyperbolic, True) -> (-1) ^ j
            fn
              | isSin && odd n = sinOf fam
              | otherwise = cosOf fam
        terms <- forM [0 .. n] $ \j -> do
          arg <- times [Int_ (n - 2 * j), theta] >>= algebraicExpand
          f <- call fn arg
          times [mkRational (fromInteger (signOf j * choose n j) / 2 ^ n), f]
        plus terms
  _ -> Right v

-- | Cohen's @Contract_trig_product@ (Fig. 7.8): a product of sines and
-- cosines of one family and their positive integer powers.
contractProduct :: Expr -> Either Undefined Expr
contractProduct u = case u of
  Times [a, b] -> case (a, b) of
    (Call p _, _) | p == sPower -> viaPower a b
    (_, Call p _) | p == sPower -> viaPower b a
    _
      | Just (fam, sinA, theta) <- sinCos a,
        Just (_, sinB, phi) <- sinCos b -> do
          sumArg <- plus [theta, phi] >>= algebraicExpand
          diffArg <- difference theta phi
          revArg <- difference phi theta
          let half f x = call f x >>= \y -> times [mkRational (1 / 2), y]
              neg x = x >>= negateE
              (cosF, sinF) = (cosOf fam, sinOf fam)
          terms <- case (sinA, sinB) of
            -- the one row the families differ in: which term is subtracted
            (True, True) -> case fam of
              Circular -> sequence [half cosF diffArg, neg (half cosF sumArg)]
              Hyperbolic -> sequence [half cosF sumArg, neg (half cosF diffArg)]
            (False, False) -> sequence [half cosF sumArg, half cosF diffArg]
            (True, False) -> sequence [half sinF sumArg, half sinF diffArg]
            (False, True) -> sequence [half sinF sumArg, half sinF revArg]
          plus terms
    _ -> Right u
  Times (a : rest@(_ : _ : _)) -> do
    b <- times rest >>= contractProduct
    times [a, b] >>= contractRules
  _ -> Right u
  where
    -- a power factor contracted, then the product again
    viaPower x y = contractPower x >>= \x' -> times [x', y] >>= contractRules
    difference x y = negateE y >>= \ny -> plus [x, ny] >>= algebraicExpand

-- | Cohen's @Simplify_trig@ (Fig. 7.10): substitute, rationalize, then
-- expand and contract the numerator and the denominator separately. A
-- denominator that contracts to 0 is 'ZeroDenominator', or 'ZeroOverZero'
-- when the numerator does too; one that contracts to a number is
-- distributed over the numerator.
simplifyTrig :: Expr -> Either Undefined Expr
simplifyTrig u = do
  w <- trigSubstitute u >>= rationalizeExpression
  -- substituted already: rationalizing and splitting introduce no Tan
  n <- numerator' w >>= expandSubstituted >>= contractTrig
  d <- denominator' w >>= expandSubstituted >>= contractTrig
  case d of
    Int_ 0 -> Left (if n == Int_ 0 then ZeroOverZero else ZeroDenominator)
    -- A numeric denominator is distributed over the numerator: a number does
    -- not distribute over a sum on its own (D29), and rationalization gave
    -- the numerator integer coefficients, so n/16 would otherwise stay
    -- (1/16)·(16 a + 16 b).
    _ -> do
      q <- power d (Int_ (-1)) >>= \r -> times [n, r]
      case d of
        Num _ -> expandMainOp q
        _ -> pure q

-- | Whether an expression is 0 by the Pythagorean identities alone, each
-- argument of a circular or hyperbolic function held whole: the functions
-- written as sines and cosines ('trigSubstitute'), the numerator read as a
-- polynomial in them, and every @Cos[a]^k@ and @Cosh[a]^k@, @k ≥ 2@,
-- rewritten by @Cos[a]^2 = 1 - Sin[a]^2@ and @Cosh[a]^2 = 1 + Sinh[a]^2@.
-- Nothing is evaluated: the reader takes the rewrite as it is built, so it
-- builds no zeroth power, which the reader would take for a variable.
-- 'True' is an identity over ℂ; 'False' proves nothing, since two arguments
-- that differ by a constant are dependent. It decides @Sin[a]^3 =
-- Sin[a] (1 - Cos[a]^2)@ for @a = π/12 - 3x@, which 'simplifyTrig' loses by
-- expanding the argument into @Sin[π/12]@ and @Cos[π/12]@, as radicals:
-- the first stage of @isZero@'s layer 3′ (DESIGN.md §5.6). A numerator
-- whose reduction would pass 'atomsBudget' terms is 'False', unread.
zeroByAtoms :: Expr -> Bool
zeroByAtoms u = fromMaybe False $ do
  w <- rightToMaybe (trigSubstitute u)
  n <- numeratorIn w
  guard (reducedTerms n <= atomsBudget)
  Multi.isZero <$> numeratorIn (reduce (fromPolynomial n))
  where
    numeratorIn v = fst <$> toRationalFunction @Lex (rationalVariables v) v
    -- A bound on the terms of the reduced numerator: each @Cos[a]^k@ or
    -- @Cosh[a]^k@ becomes a power of a binomial, of @⌊k/2⌋ + 1@ terms.
    reducedTerms p = foldl' (\c (monomial, _) -> capped (c + foldl' (\t (a, e) -> capped (t * reducedPower a e)) 1 monomial)) 0 (Multi.toTerms p)
    reducedPower a e
      | e >= 2, Call f [_] <- a, Just fn <- fnOf f, fn `elem` [Cos, Cosh] = toInteger e `div` 2 + 1
      | otherwise = 1
    capped = min (atomsBudget + 1)
    reduce = \case
      Power c@(Call f [a]) (Int_ k)
        | k >= 2,
          Just fn <- fnOf f,
          Just (s, sign) <- case fn of
            Cos -> Just (Sin, -1)
            Cosh -> Just (Sinh, 1)
            _ -> Nothing ->
            Times ([c | odd k] <> [Power (Plus [Int_ 1, Times [Int_ sign, Power (apply (fnSymbol s) [a]) (Int_ 2)]]) (Int_ (k `div` 2))])
      App h as -> mkApp h (fmap reduce as)
      v -> v

-- | 'zeroByAtoms'' budget on the terms of the reduced numerator. Each
-- @Cos[a]^k@ in a monomial multiplies its terms by @⌊k/2⌋ + 1@, so
-- @Cos[5 a]^200 Cos[5 b]^200 Cos[5 c]^200 Cos[5 d]^200 - 1@, which
-- 'Cassini.Zero''s gate counts as one term of degree 800, would expand to
-- 101⁴. Within it the stage took 0.35 s at most of the inputs measured
-- (@Cos[a]^90 Cos[b]^90 Cos[c]^90 - 1@, 97,336 terms), and the Rubi suite's
-- trigonometric folder reaches 25,794. 'False' proves nothing, so skipping
-- is never a wrong answer (D54).
atomsBudget :: Integer
atomsBudget = 100000

-- | Definition 7.4, strengthened per §7.1 Exercise 8 and extended to the
-- hyperbolic pair, outside the arguments of a sine or cosine (D51): no
-- argument of a sine or cosine is a sum, a product with an integer operand
-- or a number times a sum, and every complete subexpression outside one is
-- algebraically expanded. Inside an argument, anything goes.
isTrigExpanded :: Expr -> Bool
isTrigExpanded = outside
  where
    outside v = case sinCos v of
      Just (_, _, a) -> not (expandable a)
      Nothing ->
        isAlgebraicExpandedNode v && case v of
          App h as -> outside h && all outside as
          _ -> True
    -- the formulas would expand it: a sum, or an integer multiple other than 1
    expandable a = case angleTerms a of
      (q, _) :| [] -> denominator q == 1 && q /= 1
      _ -> True

-- | Definition 7.11, extended to the hyperbolic pair: every product has at
-- most one circular and at most one hyperbolic sine or cosine operand, no
-- power with a positive integer exponent has one as its base, and every
-- complete subexpression is algebraically expanded.
isTrigContracted :: Expr -> Bool
isTrigContracted u = isAlgebraicExpanded u && everyNode ok u
  where
    ok v = case v of
      Times fs -> count Circular fs <= 1 && count Hyperbolic fs <= 1
      Power b (Int_ n) | n > 0 -> isNothing (sinCos b)
      _ -> True
    count fam = length . filter ((== Just fam) . familyOf)
