{-# LANGUAGE PatternSynonyms #-}

-- | The bridge between 'Expr' and polynomials (DESIGN.md §5.1): the only
-- module of @Cassini.Poly.*@ that sees an 'Expr'.
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §6.2 (general
-- polynomial expressions: Definition 6.14, the GME and GPE; Figure 6.6,
-- @Polynomial_gpe@; Definition 6.19, @Variables@; @Degree_gpe@ and
-- @Coefficient_gpe@) and §6.5 (general rational expressions).
--
-- Generalized variables are expressions, not symbols, so @Sin[x]@ and @x@
-- both qualify, and the bridge instantiates "Cassini.Poly.Multi"'s variable
-- type at 'Expr', whose 'Ord' is 'Cassini.Core.Order.compareCanonical'.
-- Recognition can fail and returns 'Maybe'; construction cannot.
--
-- Two readings of an expression live here. Cohen's 'isPolynomialGPE',
-- 'degreeGPE' and 'coefficientGPE' read it as it stands: @x (x + 1)@ is not
-- a GPE in @{x}@. 'variables' and 'toPolynomial' read it as the polynomial it
-- expands to, multiplying out as they go, which is what @PolynomialGCD@ and
-- its siblings need: there @x (x + 1)@ is a polynomial in @{x}@. So
-- 'variables' departs from Cohen's Definition 6.19 at VAR-4, where a sum
-- that is a factor of a product is a variable of its own; here its variables
-- are.
module Cassini.Poly.Convert
  ( toPolynomial,
    fromPolynomial,
    variables,
    rationalVariables,
    toRationalFunction,
    commonPowerNumerator,
    exponentTerms,
    splitNumber,
    nonZeroAtSample,
    symbolicRoot,
    reciprocalPower,
    splitPower,
    hasSumExponent,
    isPolynomialGPE,
    degreeGPE,
    coefficientGPE,
  )
where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr, infinityBearing, mkApp, mkPlus, mkRational, mkTimes, pattern App, pattern Call, pattern Int_, pattern Num, pattern Plus, pattern Power, pattern Sym, pattern Times)
import Cassini.Core.Symbol (sPlus, sPower, sTimes, symbol)
import Cassini.Number (toRational')
import Cassini.Number.Integer (powMod)
import Cassini.Poly.Multi (Lex, MonomialOrder, Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Structure (freeOf)
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set

-- $setup
-- >>> import Cassini.Core.Expr (apply, mkSymbol)
-- >>> import Cassini.Core.Symbol (globalSymbol, systemSymbol)
-- >>> import Cassini.Poly.Multi (Lex, varList)
-- >>> let x = mkSymbol (globalSymbol "x"); y = mkSymbol (globalSymbol "y")
-- >>> let sinx = apply (systemSymbol "Sin") [x]

-- | The polynomial an expression expands to, in the given variables, laid
-- out in their order; 'Nothing' if some part is neither a rational, a
-- variable, nor built from them by @Plus@, @Times@ and non-negative integer
-- @Power@, or if an exponent would pass @maxBound :: Word@
-- ('Multi.timesChecked'), as @x^(2^64)@'s would.
--
-- >>> fmap Multi.toTerms (toPolynomial @Lex (Multi.vars [x]) (Power (Plus [x, Int_ 1]) (Int_ 2)))
-- Just [([],1 % 1),([(x,1)],2 % 1),([(x,2)],1 % 1)]
toPolynomial :: (MonomialOrder ord) => Vars Expr -> Expr -> Maybe (Multi Expr ord Q)
toPolynomial vs u = Multi.withVars vs <$> readRational target u
  where
    -- every leaf in the target layout, so that every sum and product
    -- meets equal layouts and none is reindexed
    leaves = Map.fromList [(v, Multi.withVars vs (Multi.variable v)) | v <- Multi.varList vs]
    inLayout = Multi.withVars vs
    target =
      Target
        { tVariable = (`Map.lookup` leaves),
          tNumber = Just . inLayout . Multi.constant . Q,
          tZero = inLayout S.zero,
          tOne = inLayout S.one,
          tPlus = \a b -> Just (a S.+ b),
          tTimes = Multi.timesChecked,
          tPower = Multi.powerChecked,
          -- a polynomial has no inverses
          tInverse = const Nothing
        }

-- | What 'readRational' evaluates an expression into: a commutative ring,
-- partial where building a value can fail, with partial inverses.
-- 'toPolynomial', 'toRationalFunction' and 'nonZeroAtSample' are its
-- instances, so they read one grammar by construction, which D54's
-- soundness needs: a residue vouches for the numerator 'toRationalFunction'
-- reads only if the two read alike.
data Target r = Target
  { -- | A generalized variable's value; 'Nothing' for anything else.
    tVariable :: Expr -> Maybe r,
    tNumber :: Rational -> Maybe r,
    tZero :: r,
    tOne :: r,
    tPlus :: r -> r -> Maybe r,
    tTimes :: r -> r -> Maybe r,
    -- | To a non-negative integer power.
    tPower :: r -> Integer -> Maybe r,
    -- | 'Nothing' where there is none, as for zero.
    tInverse :: r -> Maybe r
  }

-- | An expression evaluated into a target, read as a rational function of
-- its generalized variables (Cohen §6.5): rationals and variables, built up
-- by @Plus@, @Times@ and integer @Power@, a negative power being the
-- inverse of the positive one, and a power whose exponent is an integer
-- multiple of a symbolic one read as a power of one variable
-- ('symbolicRoot'). 'Nothing' for anything else, or where the target
-- fails.
readRational :: Target r -> Expr -> Maybe r
readRational t = go
  where
    go e
      | Just r <- t.tVariable e = Just r
      | otherwise = case e of
          Num n -> t.tNumber (toRational' n)
          Plus ts -> foldlM (\acc x -> t.tPlus acc =<< go x) t.tZero ts
          Times fs -> foldlM (\acc x -> t.tTimes acc =<< go x) t.tOne fs
          Power b (Int_ n) -> do
            r <- go b
            -- inverted first, so a target with no inverses fails before it
            -- builds the power
            if n >= 0 then t.tPower r n else (\i -> t.tPower i (negate n)) =<< t.tInverse r
          _
            | Just (v, k) <- symbolicRoot e ->
                go (Power v (Int_ k)) <|> throughReciprocal v k
          _ -> Nothing
    -- where the target has no inverses, but the reciprocal is a variable
    throughReciprocal v k = do
      guard (k < 0)
      r <- t.tVariable (reciprocalPower v)
      t.tPower r (negate k)

-- | The polynomial as an expression: a sum of products of a rational and
-- powers of the variables, unevaluated. The evaluator puts it in normal
-- form; the layout never reaches the output.
fromPolynomial :: Multi Expr ord Q -> Expr
fromPolynomial p = mkPlus (map term (Multi.toTerms p))
  where
    term (ps, c) = case (c, map power ps) of
      (1, [f]) -> f
      (_, []) -> mkRational c.unQ
      (_, fs) -> Times (mkRational c.unQ : fs)
    power (v, e) = if e == 1 then v else Power v (Int_ (toInteger e))

-- | The generalized variables of the polynomial an expression expands to,
-- in 'Cassini.Core.Order.compareCanonical' order: nothing for a rational,
-- the union over the operands of a sum or a product, the base's for a
-- positive integer power, @x^(-a - b)@ for a negative power of @x^(a + b)@,
-- and the expression itself otherwise.
--
-- >>> varList (variables (Plus [Times [x, Plus [y, Int_ 1]], Power sinx (Int_ 2)]))
-- [Sin[x],x,y]
variables :: Expr -> Vars Expr
variables = variablesBy (>= 1)

-- | The generalized variables, in canonical order, when a power whose
-- integer exponent passes the test is read as its base's.
variablesBy :: (Integer -> Bool) -> Expr -> Vars Expr
variablesBy readable = Multi.vars . Set.toAscList . go
  where
    go u = case u of
      Num _ -> Set.empty
      Call p ts | p == sPlus || p == sTimes -> Set.unions (map go ts)
      Power b (Int_ n) | readable n -> go b
      _ -> Set.singleton $ case symbolicRoot u of
        Just (v, k)
          | readable k -> v
          -- x^(-2 a - 2 b) and x^(2 (-a - b)) are squares of x^(-a - b)
          | hasSumExponent v -> reciprocalPower v
        _ -> u

-- | A power whose exponent is an integer multiple of a symbolic one,
-- @b^(k e)@, as @(b^e, k)@, for @|k| ≥ 2@ and for @k = −1@: @E^(2 x)@ is
-- @(E^x)^2@, which holds for every principal power, so @E^(2 x)@ and @E^x@
-- are one generalized variable, as they are to WL's @Cancel@. A sum is a
-- multiple where its terms' coefficients are integers with a common factor,
-- or its first term that is not a number has a negative one: automatic
-- simplification writes @(x^(a + b))^2@ as @x^(2 a + 2 b)@ and its inverse as
-- @x^(-a - b)@ (DESIGN.md §4.6). One sign is enough to choose between
-- @x^(a - b)@ and its inverse @x^(-a + b)@, which are one variable too. A
-- sum left in the exponent with the coefficient ±1 is written out, with the
-- power 1 if there is no other: @x^(2 a + 2 (b + c))@ is @(x^(a + b + c))^2@,
-- and @x^(a - (b + c))@ is @x^(a - b - c)@, as its powers have it.
--
-- >>> symbolicPower (Power x (Plus [Int_ (-2), Times [Int_ (-2), y]]))
-- Just (Power[x, Plus[1, y]],-2)
-- >>> symbolicPower (Power sinx (Plus [Times [Int_ (-1), x], y]))
-- Just (Power[Sin[x], Plus[x, Times[-1, y]]],-1)
-- >>> symbolicPower (Power sinx (Plus [x, Times [Int_ (-1), y]]))
-- Nothing
symbolicPower :: Expr -> Maybe (Expr, Integer)
symbolicPower = \case
  Call p [b, Call t (Int_ k : rest)]
    | p == sPower,
      t == sTimes,
      k /= 0,
      k /= 1,
      not (null rest) ->
        Just (Power b (case rest of [e] -> e; _ -> Times rest), k)
  Power b e@(Plus _) -> do
    let parts = exponentTerms e
        cs = map fst parts
        common = if all ((== 1) . denominator) cs then foldl' gcd 0 (map numerator cs) else 1
        divided = map (first (/ fromInteger common)) parts
        nested = any isNested divided
        terms = if nested then spliced divided else divided
    (lead, _) <- find ((/= Int_ 1) . snd) terms
    let sign = if lead < 0 then -1 else 1
        k = sign * common
    guard (k /= 1 || nested)
    Just (Power b (mkPlus [scaled (fromInteger sign * c) m | (c, m) <- terms]), k)
  _ -> Nothing

-- | Whether an exponent's term is a sum or its negation, which the
-- evaluator distributes in a power of the power (DESIGN.md §4.6).
isNested :: (Rational, Expr) -> Bool
isNested = \case
  (c, Plus _) -> abs c == 1
  _ -> False

-- | An exponent's terms with each sum in them to the coefficient ±1 written
-- out, like terms collected, in canonical order.
spliced :: [(Rational, Expr)] -> [(Rational, Expr)]
spliced ts = map splitNumber (sort [scaled c m | (m, c) <- Map.toList (Map.fromListWith (+) (concatMap written ts)), c /= 0])
  where
    written t@(c, m)
      | isNested t = concatMap (written . first (c *)) (exponentTerms m)
      | otherwise = [(m, c)]

-- | 'symbolicPower' taken as far as it goes, where the power it leaves is a
-- multiple itself: @x^(2 (1 - y))@ is the square of @x^(1 - y)@, which is the
-- reciprocal of @x^(-1 + y)@, so it is that one's power −2, as
-- @x^(2 - 2 y)@ is.
--
-- >>> symbolicRoot (Power sinx (Times [Int_ 2, Plus [Int_ 1, Times [Int_ (-1), y]]]))
-- Just (Power[Sin[x], Plus[-1, y]],-2)
symbolicRoot :: Expr -> Maybe (Expr, Integer)
symbolicRoot u = symbolicPower u <&> \(v, k) -> maybe (v, k) (second (* k)) (symbolicRoot v)

-- | A power to a symbolic exponent with every term of the exponent negated,
-- as automatic simplification writes its reciprocal; anything else as it is.
--
-- >>> reciprocalPower (Power x (Plus [Int_ 1, Times [Int_ (-1), y]]))
-- Power[x, Plus[-1, y]]
reciprocalPower :: Expr -> Expr
reciprocalPower = \case
  Power b e -> Power b (mkPlus [scaled (negate c) m | (c, m) <- exponentTerms e])
  u -> u

-- | A power whose exponent has terms of both signs, as the power to the
-- positive ones and the power to the negative ones: @x^(a - b)@ is @x^a@
-- and @x^(-b)@. A number times a sum is read distributed. 'Nothing' for
-- anything else.
--
-- >>> splitPower (Power sinx (Plus [Int_ (-1), x, Times [Int_ (-2), y]]))
-- Just (Power[Sin[x], x],Power[Sin[x], Plus[-1, Times[-2, y]]])
-- >>> splitPower (Power sinx (Times [Int_ (-2), Plus [x, Times [Int_ (-1), y]]]))
-- Just (Power[Sin[x], Times[2, y]],Power[Sin[x], Times[-2, x]])
splitPower :: Expr -> Maybe (Expr, Expr)
splitPower = \case
  Power b e -> do
    let ts = case e of
          Times [Num k, s@(Plus _)] -> map (first (* toRational' k)) (exponentTerms s)
          _ -> exponentTerms e
        (negative, positive) = partition ((< 0) . fst) ts
    -- 0^(-1 + n) is defined where 0^(-1) is not, and 1/Infinity is 0
    guard (b /= Int_ 0 && not (infinityBearing b) && not (null negative) && not (null positive))
    -- a sum left with no coefficient would nest in the exponent's
    guard (not (any (\case (1, Plus _) -> True; _ -> False) ts))
    let to = Power b . mkPlus . map (uncurry scaled)
    Just (to positive, to negative)
  _ -> Nothing

-- | Whether an expression is a power whose exponent is a sum, such as
-- @x^(-a - b)@: its reciprocal is a variable of its own, not tied to
-- @x^(a + b)@, where no inverse is read.
hasSumExponent :: Expr -> Bool
hasSumExponent = \case
  Power _ (Plus _) -> True
  _ -> False

-- | A rational times a term with no number in it, or 1, in normal form: the
-- inverse of 'splitNumber'.
scaled :: Rational -> Expr -> Expr
scaled c m
  | m == Int_ 1 = mkRational c
  | c == 1 = m
  | Times fs <- m = Times (mkRational c : fs)
  | otherwise = Times [mkRational c, m]

-- | The generalized variables of an expression read as a rational function
-- (Cohen §6.5): as 'variables', but the base's for a power with any
-- non-zero integer exponent.
--
-- >>> varList (rationalVariables (Power (Plus [x, Int_ 1]) (Int_ (-2))))
-- [x]
rationalVariables :: Expr -> Vars Expr
rationalVariables = variablesBy (/= 0)

-- | The numerator of an expression read with each base's powers written
-- through one variable, as §5.6's layer 3‴ reads it: for a base @b@ with no
-- fractional power in it and the non-numeric part @m@ of a term @c m@ of an
-- exponent, a fresh @t = b^(m/Q)@, @Q@ the least common denominator of
-- those @c@s, so that @b^(c m) = t^(c Q)@; and where @m@ is 1, @t^k@ for
-- @k ≥ Q@ reduced to @t^(k mod Q) b^(k div Q)@, and the result read again.
-- Under principal powers both are identities, so a zero numerator is
-- zero. 'Nothing' when the expression has no such power, when a reading
-- fails, or when the predicate rejects the expression a reading would
-- expand. This is the reading D55 asks of @Together@ and
-- @FactorSquareFree@ (@x@ as @(x^(1/2))^2@), which they do not use yet.
commonPowerNumerator :: (Expr -> Bool) -> Expr -> Maybe (Multi Expr Lex Q)
commonPowerNumerator within v = do
  guard (not (null keys))
  n <- numeratorOf (substitute v)
  numeratorOf (reduce (fromPolynomial n))
  where
    numeratorOf u = do
      guard (within u)
      fst <$> toRationalFunction (rationalVariables u) u
    -- each (base, monomial) with the least common denominator of its
    -- coefficients, and its variable
    keys =
      zipWith
        (\i ((b, m), q) -> ((b, m), (q, Sym (symbol "Cassini`Convert`" ("t" <> show i)))))
        [1 :: Int ..]
        (Map.toList (Map.fromListWith lcm [((b, m), denominator c) | Power b e <- powers v, radicalFree b, (c, m) <- exponentTerms e]))
    keyMap = Map.fromList keys
    powers u = case u of
      Power b e | not (isInteger e) -> u : powers b <> powers e
      App h as -> powers h <> concatMap powers (toList as)
      _ -> []
    isInteger = \case
      Int_ _ -> True
      _ -> False
    radicalFree b = null (powers b)
    substitute u = case u of
      Power b e
        | not (isInteger e),
          Just parts <- traverse (\(c, m) -> (\(q, t) -> Power t (Int_ (numerator (c * fromInteger q)))) <$> Map.lookup (b, m) keyMap) (exponentTerms e) ->
            Times parts
      App h as -> mkApp (substitute h) (fmap substitute as)
      _ -> u
    -- t^k, k ≥ Q, for a numeric exponent's variable: t^(k mod Q) b^(k div Q)
    reductions = Map.fromList [(t, (q, b)) | ((b, Int_ 1), (q, t)) <- keys]
    reduce u = case u of
      Power t (Int_ k) | Just r <- reduced t k -> r
      Sym _ | Just r <- reduced u 1 -> r
      App h as -> mkApp (reduce h) (fmap reduce as)
      _ -> u
    reduced t k = do
      (q, b) <- Map.lookup t reductions
      guard (k >= q)
      -- no zeroth power, which the reader would take for a variable
      Just (Times ([Power t (Int_ (k `mod` q)) | k `mod` q /= 0] <> [Power b (Int_ (k `div` q))]))

-- | An exponent's terms, each a rational coefficient and the rest, 1 for a
-- number: the monomials 'commonPowerNumerator' writes a base's powers
-- through, one variable each.
--
-- >>> exponentTerms (Plus [Int_ 1, Times [Int_ (-2), x]])
-- [(1 % 1,1),((-2) % 1,x)]
exponentTerms :: Expr -> [(Rational, Expr)]
exponentTerms e = map splitNumber (case e of Plus ts -> ts; _ -> [e])

-- | A term as its rational coefficient and the rest, 1 for a number.
splitNumber :: Expr -> (Rational, Expr)
splitNumber = \case
  Num n -> (toRational' n, Int_ 1)
  Times (Num n : rest) -> (toRational' n, mkTimes rest)
  t -> (1, t)

-- | An expression as a quotient of polynomials in the given variables,
-- neither reduced nor normalized; 'Nothing' if it is not a rational
-- function of them, if a base raised to a negative power is the zero
-- polynomial, where the expression is undefined, or if an exponent would
-- pass @maxBound :: Word@ ('Multi.timesChecked').
toRationalFunction :: (MonomialOrder ord) => Vars Expr -> Expr -> Maybe (Multi Expr ord Q, Multi Expr ord Q)
toRationalFunction vs u = bimap (Multi.withVars vs) (Multi.withVars vs) <$> readRational target u
  where
    -- every leaf in the target layout, as in 'toPolynomial'
    inLayout = Multi.withVars vs
    one = inLayout S.one
    leaves = Map.fromList [(v, (Multi.withVars vs (Multi.variable v), one)) | v <- Multi.varList vs]
    target =
      Target
        { tVariable = (`Map.lookup` leaves),
          tNumber = \c -> Just (inLayout (Multi.constant (Q c)), one),
          tZero = (inLayout S.zero, one),
          tOne = (one, one),
          tPlus = add,
          tTimes = \(a, b) (c, d) -> (,) <$> times a c <*> times b d,
          tPower = \(c, d) n -> (,) <$> power c n <*> power d n,
          -- a zero numerator to a negative power is undefined
          tInverse = \(c, d) -> if Multi.isZero c then Nothing else Just (d, c)
        }
    times = Multi.timesChecked
    power = Multi.powerChecked
    add (a, b) (c, d)
      | b == d = Just (a S.+ c, b)
      | otherwise = do
          ad <- times a d
          cb <- times c b
          (ad S.+ cb,) <$> times b d

-- | Whether the numerator 'toRationalFunction' reads, in the given
-- variables, is provably not the zero polynomial, by evaluating the
-- expression exactly at a fixed point modulo the prime \(2^{61} - 1\),
-- without expanding it (DESIGN.md §5.6, layer 3, D54).
--
-- Sound in this direction only. Reduction modulo @p@ is a ring map on the
-- rationals whose denominators @p@ does not divide, so when no rational
-- and no base raised to a negative power vanishes modulo @p@, the value at
-- the point is defined and congruent to the residue; a non-zero residue
-- makes the value non-zero, and the numerator with it. A zero residue, or
-- a vanishing denominator, proves nothing and gives 'False': two points are
-- tried. An exponent is reduced by repeated squaring, so @(x + 1)^20000@
-- costs about fifteen multiplications, and an exponent past a 'Word' is
-- no obstacle.
--
-- >>> nonZeroAtSample (Multi.vars [x]) (Plus [Power (Plus [x, Int_ 1]) (Int_ 20000), Int_ (-1)])
-- True
-- >>> nonZeroAtSample (Multi.vars [x]) (Plus [Times [x, Power x (Int_ (-1))], Int_ (-1)])
-- False
nonZeroAtSample :: Vars Expr -> Expr -> Bool
nonZeroAtSample vs u = any (maybe False (/= 0) . residue . point) [1, 2]
  where
    point k = Map.fromList (zip (Multi.varList vs) [sample k i | i <- [1 ..]])
    -- Distinct, scattered values, so that no small polynomial vanishes there
    -- by accident; a vanishing only costs the expansion.
    sample :: Integer -> Integer -> Integer
    sample k i = (0x9E3779B97F4A7C15 * (k * 65536 + i)) `mod` modulus
    -- the residue of toRationalFunction's quotient, read by the same fold
    residue pt =
      readRational
        Target
          { tVariable = (`Map.lookup` pt),
            tNumber = \r -> (\d -> numerator r * d `mod` modulus) <$> inverse (denominator r),
            tZero = 0,
            tOne = 1,
            tPlus = \a b -> Just ((a + b) `mod` modulus),
            tTimes = \a b -> Just (a * b `mod` modulus),
            tPower = \r n -> Just (powMod r n modulus),
            tInverse = inverse
          }
        u
    inverse r
      | r `mod` modulus == 0 = Nothing
      | otherwise = Just (powMod r (modulus - 2) modulus)

-- | The Mersenne prime \(2^{61} - 1\), 'nonZeroAtSample'\'s modulus.
modulus :: Integer
modulus = 2 ^ (61 :: Int) - 1

-- | Cohen's @Polynomial_gpe@ (Figure 6.6): whether the expression, as it
-- stands, is a general polynomial expression in the variables, a sum of
-- general monomial expressions (Definition 6.14).
isPolynomialGPE :: Vars Expr -> Expr -> Bool
isPolynomialGPE vs u = case u of
  Plus ts | not (isVariable vs u) -> all (isMonomialGPE vs) ts
  _ -> isMonomialGPE vs u

-- | Cohen's @Monomial_gpe@: a product of powers of the variables with
-- integer exponents above one, and of factors free of every variable.
isMonomialGPE :: Vars Expr -> Expr -> Bool
isMonomialGPE vs u
  | isVariable vs u = True
  | otherwise = case u of
      Power b (Int_ n) | isVariable vs b, n > 1 -> True
      Times fs -> all (isMonomialGPE vs) fs
      _ -> all (freeOf u) (Multi.varList vs)

isVariable :: Vars Expr -> Expr -> Bool
isVariable vs u = u `elem` Multi.varList vs

-- | Cohen's @Degree_gpe@: the total degree of a GPE in the variables;
-- 'Nothing' if the expression is not one. Zero, which Cohen gives degree
-- −∞, is 'Nothing' too.
--
-- >>> degreeGPE (Multi.vars [x]) (Plus [Times [y, Power x (Int_ 3)], x])
-- Just 3
degreeGPE :: Vars Expr -> Expr -> Maybe Integer
degreeGPE vs u
  | u == Int_ 0 = Nothing
  | not (isPolynomialGPE vs u) = Nothing
  | otherwise = Just (degree u)
  where
    degree e
      | isVariable vs e = 1
      | otherwise = case e of
          Plus ts -> foldl' max 0 (map degree ts)
          Power _ (Int_ n) | isMonomialPower e -> n
          Times fs -> sum (map degree fs)
          _ -> 0
    isMonomialPower = \case
      Call _ [b, Int_ n] -> isVariable vs b && n > 1
      _ -> False

-- | Cohen's @Coefficient_gpe@: the sum of the coefficient parts of the
-- monomials of degree @j@ in the variable @x@, unevaluated; zero if there
-- are none, and 'Nothing' if the expression is not a GPE in @x@.
--
-- >>> coefficientGPE x 2 (Plus [Times [y, Power x (Int_ 2)], x])
-- Just y
coefficientGPE :: Expr -> Integer -> Expr -> Maybe Expr
coefficientGPE x j u = case u of
  Call p ts
    | p == sPlus,
      u /= x -> do
        parts <- traverse monomial ts
        Just (mkPlus [c | (c, m) <- parts, m == j])
  _ -> do
    (c, m) <- monomial u
    Just (if m == j then c else Int_ 0)
  where
    -- the coefficient part and the degree of a monomial in x
    monomial e
      | e == x = Just (Int_ 1, 1)
      | otherwise = case e of
          Power b (Int_ n) | b == x, n > 1 -> Just (Int_ 1, n)
          Times fs -> do
            parts <- traverse monomial fs
            let degree = sum (map snd parts)
                rest = [f | (f, (_, 0)) <- zip fs parts]
            Just (mkTimes rest, degree)
          _ | freeOf e x -> Just (e, 0)
          _ -> Nothing
