{-# LANGUAGE MultiWayIf #-}

-- | The subresultant polynomial remainder sequence, resultants and
-- discriminants (DESIGN.md §5.4 rung 3, §6.5).
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §7.2 (Definition 7.1, the PRS; Example 7.6, the subresultant PRS, (7.3)
-- and (7.4)), §7.3 (the Sylvester matrix and subresultants) and §9.5
-- (resultants). The discriminant is the classical
-- @(−1)^(n(n−1)/2) res(p, p′) / lc(p)@, which WL 15.0.1's @Discriminant@
-- computes; von zur Gathen & Gerhard
-- (@references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ §15.2)
-- drop the sign and the division. The resultant by the subresultant
-- algorithm is Cohen's Algorithm 3.3.7 (H. Cohen, /A
-- Course in Computational Algebraic Number Theory/, not in the corpus),
-- which computes in the coefficient domain throughout.
--
-- A resultant names the variable it eliminates: 'resultantIn' takes it, and
-- nothing here takes "the first" variable.
module Cassini.Poly.Resultant
  ( prsSubresultant,
    prsAndResultant,
    resultant,
    resultantIn,
    resultantReducing,
    resultantLarge,
    discriminantIn,
    content,
    primitivePart,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni, divideBy)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S

-- $setup
-- >>> import Cassini.Poly.Uni (fromCoefficients, coefficients)

-- | The content: the normal GCD of the coefficients; zero for zero.
content :: (UnitNormal r) => Uni r -> r
content p = case Uni.coefficients p of
  [] -> S.zero
  c : cs -> normal (foldl' E.gcd c cs)

-- | The primitive part, @p / content p@ made unit normal (Geddes et al.
-- §2.3); zero for zero.
primitivePart :: (Eq r, UnitNormal r) => Uni r -> Uni r
primitivePart p
  | Uni.isZero p = p
  | otherwise = normal (divideBy (content p) p)

-- | The subresultant PRS of @a@ and @b@ (Geddes et al. Example 7.6), from
-- @a@ and @b@ themselves to the last non-zero member, for
-- @deg a ≥ deg b@ (the operands are swapped otherwise) and @b ≠ 0@.
--
-- With @dᵢ = deg rᵢ₋₁ − deg rᵢ@ and @γᵢ = lc(rᵢ)@:
-- @rᵢ₊₁ = prem(rᵢ₋₁, rᵢ) / βᵢ@, where @β₁ = (−1)^(d₁+1)@, @ψ₁ = −1@,
-- @ψᵢ = (−γᵢ₋₁)^dᵢ₋₁ / ψᵢ₋₁^(dᵢ₋₁−1)@ and @βᵢ = −γᵢ₋₁ ψᵢ^dᵢ@.
--
-- Knuth's example, Geddes et al. Example 7.6, where the book prints the
-- third member with the opposite sign; its own formulas, and WL 15.0.1's
-- @Subresultants@, give this one:
--
-- >>> let a = fromCoefficients [-5, 2, 8, -3, -3, 0, 1, 0, 1 :: Integer]
-- >>> let b = fromCoefficients [21, -9, -4, 0, 5, 0, 3 :: Integer]
-- >>> map coefficients (drop 2 (prsSubresultant a b))
-- [[9,0,-3,0,15],[-245,125,65],[-12300,9326],[260708]]
prsSubresultant :: (Eq r, UnitNormal r) => Uni r -> Uni r -> [Uni r]
prsSubresultant a0 b0
  | Uni.isZero b = [a | not (Uni.isZero a)]
  | otherwise = a : b : go a b d1 (S.negate S.one) beta1
  where
    (a, b) = if Uni.degree a0 >= Uni.degree b0 then (a0, b0) else (b0, a0)
    d1 = degreeDifference a b
    beta1 = if even d1 then S.negate S.one else S.one
    -- rᵢ₋₁, rᵢ, dᵢ, ψᵢ, βᵢ: the next member is prem(rᵢ₋₁, rᵢ) / βᵢ
    go r0 r1 d psi beta =
      let r2 = divideBy beta (Uni.pseudoRemainder r0 r1)
       in if Uni.isZero r2
            then []
            else
              let g = Uni.leadingCoefficient r1
                  d' = degreeDifference r1 r2
                  psi' = nextH (S.negate g) d psi
                  beta' = S.negate g S.* (psi' S.^ d')
               in r2 : go r1 r2 d' psi' beta'

-- | 'prsSubresultant' with the resultant, read off the PRS by scalar work
-- alone, so a caller that needs both, as the Lazard–Rioboo–Trager
-- algorithm does, runs one sequence and not two. When the last member
-- @r_k@ is a constant, the resultant is the recurrence's next @ψ@,
-- @(−lc r_k)^(d_k) / ψ_k^(d_k−1)@, negated, and negated again when the
-- operands were swapped and both their degrees are odd; otherwise it is
-- zero (Geddes et al. §7.3, the fundamental theorem of subresultants).
--
-- >>> let (prs, r) = prsAndResultant (fromCoefficients [1, 0, 1 :: Integer]) (fromCoefficients [-1, 0, 1])
-- >>> (map coefficients prs, r)
-- ([[1,0,1],[-1,0,1],[-2]],4)
prsAndResultant :: (Eq r, UnitNormal r) => Uni r -> Uni r -> ([Uni r], r)
prsAndResultant a b = (prs, fromPrs)
  where
    prs = prsSubresultant a b
    swapped = Uni.degree a < Uni.degree b && odd (Uni.deg a) && odd (Uni.deg b)
    fromPrs = case (prs, viaNonEmpty last prs) of
      (_ : _ : _, Just rk)
        | Uni.degree rk == Just 0 ->
            let psi = foldl' step (S.negate S.one) (zip prs (drop 1 prs))
             in if swapped then psi else S.negate psi
      _ -> S.zero
    step psi (r0, r1) = nextH (S.negate (Uni.leadingCoefficient r1)) (degreeDifference r0 r1) psi

-- | The subresultant scale's update, @g^d / h^(d−1)@, exact; @h@ for
-- @d = 0@. It is the PRS's @ψ@ with @g = −γ@, and the resultant's @h@.
nextH :: (UnitNormal r) => r -> Word -> r -> r
nextH g d h = if d == 0 then h else divideExactly (g S.^ d) (h S.^ (d - 1))

degreeDifference :: Uni r -> Uni r -> Word
degreeDifference p q = fromMaybe 0 (Uni.degree p) - fromMaybe 0 (Uni.degree q)

-- | The resultant, computed in the coefficient domain by the subresultant
-- algorithm. Zero if either operand is; @1@ if both are non-zero
-- constants, as WL's @Resultant[5, 7, x]@ is.
--
-- >>> resultant (fromCoefficients [1, 0, 1 :: Integer]) (fromCoefficients [-1, 0, 1])
-- 4
resultant :: (Eq r, UnitNormal r) => Uni r -> Uni r -> r
resultant a0 b0
  | Uni.isZero a0 || Uni.isZero b0 = S.zero
  | otherwise =
      let (a1, b1, s0) =
            if deg a0 < deg b0
              then (b0, a0, if odd (deg a0) && odd (deg b0) then S.negate S.one else S.one)
              else (a0, b0, S.one)
          ca = content a1
          cb = content b1
          t = (ca S.^ deg b1) S.* (cb S.^ deg a1)
       in -- the content divided out and no unit: a = ca · (a / ca) exactly
          s0 S.* t S.* loop (divideBy ca a1) (divideBy cb b1) S.one S.one S.one
  where
    deg = fromMaybe 0 . Uni.degree
    loop a b g h s
      | Uni.isZero b = S.zero
      | deg b == 0 =
          -- h^(1 − deg a) lc(b)^(deg a)
          let n = deg a
              lb = Uni.leadingCoefficient b
              h' = nextH lb n h
           in s S.* h'
      | otherwise =
          let delta = deg a - deg b
              s' = if odd (deg a) && odd (deg b) then S.negate s else s
              r = Uni.pseudoRemainder a b
              b' = divideBy (g S.* (h S.^ delta)) r
              g' = Uni.leadingCoefficient b
              h' = nextH g' delta h
           in loop b b' g' h' s'

-- | The resultant with respect to the named variable: a polynomial in the
-- others.
resultantIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Multi v ord a -> Multi v ord a
resultantIn v p q = resultant (Multi.asRecursive v p) (Multi.asRecursive v q)

-- | The resultant in @v@ of @a@, of any degree in @v@, and @b@, whose
-- leading coefficient in @v@ is a constant @c@ with an inverse: by @a@'s
-- remainder @r@ modulo the monic @b / c@, each @vᵏ@ of @a@ reduced by
-- repeated squaring. With @m = deg a@ and @n = deg b@,
-- @res(a, b) = (−1)^(mn) res(b, a)@, @res(c b̂, a) = c^m res(b̂, a)@, and
-- for monic @b̂@, @res(b̂, a) = res(b̂, r)@ (Geddes et al. §9.5). So the cost
-- is in @a@'s term count and @log m@, not in @m@: the dense 'resultant'
-- takes @m@ steps over the recursive view, which is what makes
-- @Resultant[x^(2^40) + 1, x^2 + 1, x]@ out of reach for it.
--
-- A power can be large even when @a@ is sparse: @x^(2^40)@ modulo @x - 2@
-- is @2^(2^40)@. So every power and remainder, and @c^m@, must satisfy
-- @ok@, and 'Nothing' is the answer when one does not; also when the
-- leading coefficient is not an invertible constant.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> import Cassini.Poly.Multi (Lex, fromTerms)
-- >>> let p = fromTerms [([("x", 2 ^ (40 :: Int))], 1), ([], 1)] :: Multi String Lex Q
-- >>> resultantReducing (const True) "x" p (fromTerms [([("x", 2)], 1), ([], 1)])
-- Just (fromTerms [([],4 % 1)])
resultantReducing :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => (Multi v ord a -> Bool) -> v -> Multi v ord a -> Multi v ord a -> Maybe (Multi v ord a)
resultantReducing ok v a b
  | Multi.isZero a || Multi.isZero b = Just S.zero
  | otherwise = do
      m <- Multi.degreeIn v a
      let bU = Multi.asRecursive v b
          n = fromMaybe 0 (Uni.degree bU)
          sign = if odd m && odd n then S.negate S.one else S.one
      c <- Multi.constantValue (Uni.leadingCoefficient bU)
      cInverse <- E.divide S.one c
      cm <- powerWithin ok (S.*) S.one (Multi.constant c) m
      if n == 0
        then Just cm
        else do
          let monic = Uni.scale (Multi.constant cInverse) bU
              -- a remainder modulo a monic polynomial is its pseudo-remainder
              timesMod p q = Uni.pseudoRemainder (p S.* q) monic
              okU = ok . Multi.fromRecursive v
              x = Uni.pseudoRemainder (Uni.monomial 1 S.one) monic
          parts <- traverse (\(k, ak) -> Uni.scale ak <$> powerWithin okU timesMod (Uni.constant S.one) x k) (powersOf v a)
          let r = foldl' (S.+) S.zero parts
          guard (okU r)
          Just (sign S.* cm S.* resultant monic r)

-- | The resultant in @v@ of operands of any degrees: the subresultant
-- algorithm when both are @cheap@ to view densely, 'resultantReducing' once
-- one of them is, and a Euclidean step on sparse powers of @v@ before that.
-- Where that step cannot start, at a leading coefficient that is not a
-- constant, operands both @within@ the dense limit go to the subresultant
-- algorithm, however long it takes. With @deg a = m ≥ deg b = n@ and @b@'s leading coefficient a
-- constant @c@, @res(a, b) = (−1)^(mn) c^m res(b̂, r)@ for the monic
-- @b̂ = b / c@ and @r = a mod b̂@ (Geddes et al. §9.5), and @r@ has lower
-- degree than @b@. Each step's remainder is made from @a@'s powers of @v@ by
-- repeated squaring, each product reduced modulo @b̂@ one leading term at a
-- time. 'Nothing' when a leading coefficient met is not an invertible
-- constant, when a power, remainder or @c^m@ fails @ok@, or past
-- 'reductionSteps' term operations in all.
--
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> import Cassini.Poly.Multi (Lex, fromTerms)
-- >>> let big c = fromTerms [([("x", 2 ^ (20 :: Int))], 1), ([], c)] :: Multi String Lex Q
-- >>> resultantLarge (const True) (const False) (const False) "x" (big 1) (big 2)
-- Just (fromTerms [([],1 % 1)])
resultantLarge :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => (Multi v ord a -> Bool) -> (Multi v ord a -> Bool) -> (Multi v ord a -> Bool) -> v -> Multi v ord a -> Multi v ord a -> Maybe (Multi v ord a)
resultantLarge ok cheap within v = \a0 b0 -> snd <$> go reductionSteps a0 b0
  where
    -- the steps left, threaded through, with each result
    go steps a b
      | Multi.isZero a || Multi.isZero b = Just (steps, S.zero)
      | otherwise = do
          m <- Multi.degreeIn v a
          n <- Multi.degreeIn v b
          let sign = if odd m && odd n then S.negate else id
              constantLeading p = isJust (Multi.constantValue . snd =<< Map.lookupMax (Map.fromList (powersOf v p)))
          if
            | m < n -> second sign <$> go steps b a
            | n == 0 -> (steps,) <$> powerWithin ok (S.*) S.one b m
            | cheap a && cheap b -> Just (steps, resultantIn v a b)
            | cheap b && constantLeading b -> (steps,) <$> resultantReducing ok v a b
            | cheap a && constantLeading a -> (steps,) . sign <$> resultantReducing ok v b a
            | not (constantLeading b) -> (steps, resultantIn v a b) <$ guard (within a && within b)
            | otherwise -> do
                -- products of powers below n stay within a Word
                guard (n <= maxBound `div` 2)
                let bs = Map.fromList (powersOf v b)
                c <- Multi.constantValue . snd =<< Map.lookupMax bs
                cInverse <- E.divide S.one c
                cm <- powerWithin ok (S.*) S.one (Multi.constant c) m
                let tailB = Map.toList (Map.map (Multi.scale cInverse) (Map.deleteMax bs))
                    okS = ok . sparseToMulti v
                    timesMod k p q = reduceSparse n tailB k (multiplySparse p q)
                    power k = powerSteps okS timesMod k (Map.singleton 0 S.one) (Map.singleton 1 S.one)
                    addPart (k, acc) (e, ae) = second (Map.unionWith (S.+) acc . Map.map (ae S.*)) <$> power k e
                (left, summed) <- foldlM addPart (steps, Map.empty) (powersOf v a)
                (left', r) <- reduceSparse n tailB left (Map.filter (not . Multi.isZero) summed)
                guard (okS r)
                let monic = Multi.fromTerms [([(v, n)], S.one)] S.+ sparseToMulti v (Map.fromList tailB)
                second (sign . (cm S.*)) <$> go left' monic (sparseToMulti v r)

-- | The term operations 'resultantLarge' may spend reducing, 2^20: a
-- leading term reduced modulo @v^n + t@ costs @t@'s terms, and modulo
-- @x^n + x^(n−1)@ each reduction leaves another to reduce.
reductionSteps :: Int
reductionSteps = 2 ^ (20 :: Int)

-- | A polynomial in @v@, sparse: its powers of @v@ with their non-zero
-- coefficients.
type Sparse v ord a = Map Word (Multi v ord a)

-- | A sparse polynomial as a 'Multi' again.
sparseToMulti :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Sparse v ord a -> Multi v ord a
sparseToMulti v s = foldl' (S.+) S.zero [Multi.fromTerms [([(v, k)], S.one)] S.* c | (k, c) <- Map.toList s]

-- | The product of sparse polynomials.
multiplySparse :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Sparse v ord a -> Sparse v ord a -> Sparse v ord a
multiplySparse p q = Map.filter (not . Multi.isZero) (Map.fromListWith (S.+) [(i + j, a S.* b) | (i, a) <- Map.toList p, (j, b) <- Map.toList q])

-- | A polynomial modulo the monic @v^n + t@, given @t@'s terms, with the
-- steps left: its leading term @c v^e@, while @e ≥ n@, replaced by
-- @−c v^(e−n) t@, at a step per term of @t@; 'Nothing' when they run out.
reduceSparse :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Word -> [(Word, Multi v ord a)] -> Int -> Sparse v ord a -> Maybe (Int, Sparse v ord a)
reduceSparse n t = loop
  where
    loop steps p = case Map.lookupMax p of
      Just (e, c) | e >= n -> do
        let cost = max 1 (length t)
        guard (steps >= cost)
        loop (steps - cost) (foldl' (\acc (d, s) -> Map.alter (nonZero . subtractFrom (c S.* s)) (e - n + d) acc) (Map.delete e p) t)
      _ -> Just (steps, p)
    subtractFrom x = maybe (S.negate x) (S.+ S.negate x)
    nonZero q = if Multi.isZero q then Nothing else Just q

-- | 'powerWithin' for a product that spends steps and can fail.
powerSteps :: (t -> Bool) -> (Int -> t -> t -> Maybe (Int, t)) -> Int -> t -> t -> Word -> Maybe (Int, t)
powerSteps ok times = go
  where
    go steps acc x k
      | k == 0 = Just (steps, acc)
      | otherwise = do
          (steps', acc') <- if odd k then checked =<< times steps acc x else Just (steps, acc)
          if k == 1
            then Just (steps', acc')
            else do
              (steps'', x') <- checked =<< times steps' x x
              go steps'' acc' x' (k `div` 2)
    checked (k, t) = if ok t then Just (k, t) else Nothing

-- | A polynomial as its powers of @v@ with their coefficients, the
-- non-zero ones only, without the dense view's zeros between them.
powersOf :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> [(Word, Multi v ord a)]
powersOf v p =
  [ (k, Multi.fromTerms ts)
  | (k, ts) <- Map.toList (Map.fromListWith (<>) [(fromMaybe 0 (List.lookup v es), [([e | e@(w, _) <- es, w /= v], c)]) | (es, c) <- Multi.toTerms p])
  ]

-- | @x^k@, from the given identity, by repeated squaring, in at most @2 log k@ products, each of which
-- must satisfy @ok@; 'Nothing' at the first that does not.
powerWithin :: (t -> Bool) -> (t -> t -> t) -> t -> t -> Word -> Maybe t
powerWithin ok times = go
  where
    go acc x k
      | k == 0 = Just acc
      | otherwise = do
          acc' <- if odd k then checked (times acc x) else Just acc
          if k == 1 then Just acc' else checked (times x x) >>= \x' -> go acc' x' (k `div` 2)
    checked t = if ok t then Just t else Nothing

-- | The discriminant with respect to the named variable,
-- @(−1)^(n(n−1)/2) res(p, ∂p/∂v) / lc(p)@ for @p@ of degree @n ≥ 1@ in it;
-- 'Nothing' when the degree is below one, which WL answers outside the
-- polynomial ring (@Discriminant[5, x]@ is @1/25@).
discriminantIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> Maybe (Multi v ord a)
discriminantIn v p = do
  n <- Multi.degreeIn v p
  guard (n >= 1)
  let u = Multi.asRecursive v p
      r = resultant u (Multi.asRecursive v (Multi.derivative v p))
      sign = if even ((n * (n - 1)) `div` 2) then S.one else S.negate S.one
  E.divide (sign S.* r) (Uni.leadingCoefficient u)
