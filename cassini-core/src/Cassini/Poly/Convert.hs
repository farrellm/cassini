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
    nonZeroAtSample,
    symbolicPower,
    exponentsFit,
    isPolynomialGPE,
    degreeGPE,
    coefficientGPE,
  )
where

import Cassini.Core.Expr (Expr, apply, pattern Call, pattern Int_, pattern Num)
import Cassini.Core.Expr qualified as Expr
import Cassini.Core.Symbol (sPlus, sPower, sTimes)
import Cassini.Number (fromRational', toRational')
import Cassini.Poly.Multi (MonomialOrder, Multi, Vars)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Structure (freeOf)
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set

-- $setup
-- >>> import Cassini.Core.Expr (mkSymbol)
-- >>> import Cassini.Core.Symbol (globalSymbol, systemSymbol)
-- >>> import Cassini.Poly.Multi (Lex, varList)
-- >>> let x = mkSymbol (globalSymbol "x"); y = mkSymbol (globalSymbol "y")
-- >>> let sinx = apply (systemSymbol "Sin") [x]

-- | The polynomial an expression expands to, in the given variables, laid
-- out in their order; 'Nothing' if some part is neither a rational, a
-- variable, nor built from them by @Plus@, @Times@ and non-negative integer
-- @Power@, or if an exponent could pass 'maxBound' ('exponentsFit').
--
-- >>> fmap Multi.toTerms (toPolynomial @Lex (Multi.vars [x]) (apply sPower [apply sPlus [x, Int_ 1], Int_ 2]))
-- Just [([],1 % 1),([(x,1)],2 % 1),([(x,2)],1 % 1)]
toPolynomial :: (MonomialOrder ord) => Vars Expr -> Expr -> Maybe (Multi Expr ord Rational)
toPolynomial vs u = do
  guard (exponentsFit u)
  Multi.withVars vs <$> go u
  where
    known = Set.fromList (Multi.varList vs)
    go e
      | Set.member e known = Just (Multi.variable e)
      | otherwise = case e of
          Num n -> Just (Multi.constant (toRational' n))
          Call p ts | p == sPlus -> foldl' (S.+) S.zero <$> traverse go ts
          Call t fs | t == sTimes -> foldl' (S.*) S.one <$> traverse go fs
          Call p [b, Int_ n] | p == sPower, n >= 0 -> (S.^ n) <$> go b
          _ | Just (v, k) <- symbolicPower e, k >= 1 -> (S.^ k) <$> go v
          _ -> Nothing

-- | The polynomial as an expression: a sum of products of a rational and
-- powers of the variables, unevaluated. The evaluator puts it in normal
-- form; the layout never reaches the output.
fromPolynomial :: Multi Expr ord Rational -> Expr
fromPolynomial p = case map term (Multi.toTerms p) of
  [] -> Int_ 0
  [t] -> t
  ts -> apply sPlus ts
  where
    term (ps, c) = case (c, map power ps) of
      (1, [f]) -> f
      (_, []) -> number c
      (_, fs) -> apply sTimes (number c : fs)
    power (v, e) = if e == 1 then v else apply sPower [v, Int_ (toInteger e)]

number :: Rational -> Expr
number = Expr.mkNumber . fromRational'

-- | The generalized variables of the polynomial an expression expands to,
-- in 'Cassini.Core.Order.compareCanonical' order: nothing for a rational,
-- the union over the operands of a sum or a product, the base's for a
-- positive integer power, and the expression itself otherwise.
--
-- >>> varList (variables (apply sPlus [apply sTimes [x, apply sPlus [y, Int_ 1]], apply sPower [sinx, Int_ 2]]))
-- [Sin[x],x,y]
variables :: Expr -> Vars Expr
variables = Multi.vars . Set.toAscList . go
  where
    go u = case u of
      Num _ -> Set.empty
      Call p ts | p == sPlus || p == sTimes -> Set.unions (map go ts)
      Call p [b, Int_ n] | p == sPower, n >= 1 -> go b
      _ | Just (v, k) <- symbolicPower u, k >= 1 -> Set.singleton v
      _ -> Set.singleton u

-- | A power whose exponent is an integer multiple of a symbolic one,
-- @b^(k e)@, as @(b^e, k)@, for @|k| ≥ 2@ and for @k = −1@: @E^(2 x)@ is
-- @(E^x)^2@, which holds for every principal power, so @E^(2 x)@ and @E^x@
-- are one generalized variable, as they are to WL's @Cancel@.
symbolicPower :: Expr -> Maybe (Expr, Integer)
symbolicPower = \case
  Call p [b, Call t (Int_ k : rest)]
    | p == sPower,
      t == sTimes,
      k /= 0,
      k /= 1,
      not (null rest) ->
        Just (apply sPower [b, case rest of [e] -> e; _ -> apply sTimes rest], k)
  _ -> Nothing

-- | Whether every polynomial read from the expression, in any generalized
-- variables, keeps its exponents within a 'Word', as
-- "Cassini.Poly.Multi"'s monomials hold them: past 'maxBound' an exponent
-- wraps, and @x^(2^64)@ would read as 1. The bound is on the total degree
-- of the numerator and the denominator together: a sum and a product are
-- bounded by the sum of their operands', since a sum of quotients goes over
-- the product of their denominators, and anything else is at most a
-- variable.
--
-- >>> exponentsFit (apply sPower [x, Int_ (2 ^ (64 :: Int))])
-- False
exponentsFit :: Expr -> Bool
exponentsFit u = degreeBound u <= toInteger (maxBound :: Word)
  where
    degreeBound = \case
      Num _ -> 0
      Call p ts | p == sPlus || p == sTimes -> sum (map degreeBound ts)
      Call p [b, Int_ n] | p == sPower -> abs n * max 1 (degreeBound b)
      e | Just (v, k) <- symbolicPower e -> abs k * max 1 (degreeBound v)
      _ -> 1 :: Integer

-- | The generalized variables of an expression read as a rational function
-- (Cohen §6.5): as 'variables', but the base's for a power with any
-- non-zero integer exponent.
--
-- >>> varList (rationalVariables (apply sPower [apply sPlus [x, Int_ 1], Int_ (-2)]))
-- [x]
rationalVariables :: Expr -> Vars Expr
rationalVariables = Multi.vars . Set.toAscList . go
  where
    go u = case u of
      Num _ -> Set.empty
      Call p ts | p == sPlus || p == sTimes -> Set.unions (map go ts)
      Call p [b, Int_ n] | p == sPower, n /= 0 -> go b
      _ | Just (v, _) <- symbolicPower u -> Set.singleton v
      _ -> Set.singleton u

-- | An expression as a quotient of polynomials in the given variables,
-- neither reduced nor normalized; 'Nothing' if it is not a rational
-- function of them, if a base raised to a negative power is the zero
-- polynomial, where the expression is undefined, or if an exponent could
-- pass 'maxBound' ('exponentsFit').
toRationalFunction :: (MonomialOrder ord) => Vars Expr -> Expr -> Maybe (Multi Expr ord Rational, Multi Expr ord Rational)
toRationalFunction vs u = do
  guard (exponentsFit u)
  bimap (Multi.withVars vs) (Multi.withVars vs) <$> go u
  where
    known = Set.fromList (Multi.varList vs)
    go e
      | Set.member e known = Just (Multi.variable e, S.one)
      | otherwise = case e of
          Num n -> Just (Multi.constant (toRational' n), S.one)
          Call p ts | p == sPlus -> foldlM (\acc t -> add acc <$> go t) (S.zero, S.one) ts
          Call t fs | t == sTimes -> foldlM (\(a, b) f -> bimap (a S.*) (b S.*) <$> go f) (S.one, S.one) fs
          Call p [b, Int_ n] | p == sPower -> do
            (c, d) <- go b
            if n >= 0
              then Just (c S.^ n, d S.^ n)
              else do
                guard (not (Multi.isZero c))
                Just (d S.^ negate n, c S.^ negate n)
          _ | Just (v, k) <- symbolicPower e -> go (apply sPower [v, Int_ k])
          _ -> Nothing
    add (a, b) (c, d)
      | b == d = (a S.+ c, b)
      | otherwise = ((a S.* d) S.+ (c S.* b), b S.* d)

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
-- >>> nonZeroAtSample (Multi.vars [x]) (apply sPlus [apply sPower [apply sPlus [x, Int_ 1], Int_ 20000], Int_ (-1)])
-- True
-- >>> nonZeroAtSample (Multi.vars [x]) (apply sPlus [apply sTimes [x, apply sPower [x, Int_ (-1)]], Int_ (-1)])
-- False
nonZeroAtSample :: Vars Expr -> Expr -> Bool
nonZeroAtSample vs u = any (maybe False (/= 0) . residue . point) [1, 2]
  where
    point k = Map.fromList (zip (Multi.varList vs) [sample k i | i <- [1 ..]])
    -- Distinct, scattered values, so that no small polynomial vanishes there
    -- by accident; a vanishing only costs the expansion.
    sample :: Integer -> Integer -> Integer
    sample k i = (0x9E3779B97F4A7C15 * (k * 65536 + i)) `mod` modulus
    residue pt = go u
      where
        go e
          | Just r <- Map.lookup e pt = Just r
          | otherwise = case e of
              Num n -> let r = toRational' n in (\d -> numerator r * d `mod` modulus) <$> inverse (denominator r)
              Call p ts | p == sPlus -> foldlM (\a t -> (\b -> (a + b) `mod` modulus) <$> go t) 0 ts
              Call t fs | t == sTimes -> foldlM (\a f -> (\b -> a * b `mod` modulus) <$> go f) 1 fs
              Call p [b, Int_ n] | p == sPower -> do
                r <- go b
                if n >= 0 then Just (powMod r n) else (`powMod` negate n) <$> inverse r
              _ | Just (v, k) <- symbolicPower e -> go (apply sPower [v, Int_ k])
              _ -> Nothing
    inverse r
      | r `mod` modulus == 0 = Nothing
      | otherwise = Just (powMod r (modulus - 2))
    powMod b0 e0 = loop (b0 `mod` modulus) e0 1
      where
        loop _ 0 acc = acc
        loop b e acc = loop (b * b `mod` modulus) (e `div` 2) (if odd e then acc * b `mod` modulus else acc)

-- | The Mersenne prime \(2^{61} - 1\), 'nonZeroAtSample'\'s modulus.
modulus :: Integer
modulus = 2 ^ (61 :: Int) - 1

-- | Cohen's @Polynomial_gpe@ (Figure 6.6): whether the expression, as it
-- stands, is a general polynomial expression in the variables, a sum of
-- general monomial expressions (Definition 6.14).
isPolynomialGPE :: Vars Expr -> Expr -> Bool
isPolynomialGPE vs u = case u of
  Call p ts | p == sPlus, not (isVariable vs u) -> all (isMonomialGPE vs) ts
  _ -> isMonomialGPE vs u

-- | Cohen's @Monomial_gpe@: a product of powers of the variables with
-- integer exponents above one, and of factors free of every variable.
isMonomialGPE :: Vars Expr -> Expr -> Bool
isMonomialGPE vs u
  | isVariable vs u = True
  | otherwise = case u of
      Call p [b, Int_ n] | p == sPower, isVariable vs b, n > 1 -> True
      Call t fs | t == sTimes -> all (isMonomialGPE vs) fs
      _ -> all (freeOf u) (Multi.varList vs)

isVariable :: Vars Expr -> Expr -> Bool
isVariable vs u = u `elem` Multi.varList vs

-- | Cohen's @Degree_gpe@: the total degree of a GPE in the variables;
-- 'Nothing' if the expression is not one. Zero, which Cohen gives degree
-- −∞, is 'Nothing' too.
--
-- >>> degreeGPE (Multi.vars [x]) (apply sPlus [apply sTimes [y, apply sPower [x, Int_ 3]], x])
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
          Call p ts | p == sPlus -> foldl' max 0 (map degree ts)
          Call p [_, Int_ n] | p == sPower, isMonomialPower e -> n
          Call t fs | t == sTimes -> sum (map degree fs)
          _ -> 0
    isMonomialPower = \case
      Call _ [b, Int_ n] -> isVariable vs b && n > 1
      _ -> False

-- | Cohen's @Coefficient_gpe@: the sum of the coefficient parts of the
-- monomials of degree @j@ in the variable @x@, unevaluated; zero if there
-- are none, and 'Nothing' if the expression is not a GPE in @x@.
--
-- >>> coefficientGPE x 2 (apply sPlus [apply sTimes [y, apply sPower [x, Int_ 2]], x])
-- Just y
coefficientGPE :: Expr -> Integer -> Expr -> Maybe Expr
coefficientGPE x j u = case u of
  Call p ts
    | p == sPlus,
      u /= x -> do
        parts <- traverse monomial ts
        Just $ case [c | (c, m) <- parts, m == j] of
          [] -> Int_ 0
          [c] -> c
          cs -> apply sPlus cs
  _ -> do
    (c, m) <- monomial u
    Just (if m == j then c else Int_ 0)
  where
    -- the coefficient part and the degree of a monomial in x
    monomial e
      | e == x = Just (Int_ 1, 1)
      | otherwise = case e of
          Call p [b, Int_ n] | p == sPower, b == x, n > 1 -> Just (Int_ 1, n)
          Call t fs | t == sTimes -> do
            parts <- traverse monomial fs
            let degree = sum (map snd parts)
                rest = [f | (f, (_, 0)) <- zip fs parts]
            Just (product' rest, degree)
          _ | freeOf e x -> Just (e, 0)
          _ -> Nothing
    product' = \case
      [] -> Int_ 1
      [f] -> f
      fs -> apply sTimes fs
