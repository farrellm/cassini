-- | The GCD ladder's rungs 4 and 5 (DESIGN.md §5.4): Brown's dense modular
-- algorithm and Zippel's sparse interpolation, over ℤ.
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §7.4 (Algorithm 7.1, MGCD, the modular GCD over ℤ; Algorithm 7.2, PGCD,
-- the GCD over 𝔽ₚ by evaluation and interpolation, with the degree anomaly
-- test for unlucky homomorphisms) and §7.5 (the sparse modular GCD);
-- @references/papers/textbooks/zippel1993_*.pdf@ §14.2 (probabilistic
-- sparse interpolation: the skeleton of one image determines the others,
-- whose coefficients are the solutions of linear systems) and §15.3 (its
-- use for multivariate GCDs);
-- @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ §5.4 (the
-- Chinese remainder algorithm) and §6.4–§6.5 (modular GCDs).
--
-- Both run one algorithm over ℤ: the operands' images modulo primes below
-- 2³¹ that divide neither lexicographic leading coefficient, each image's
-- GCD normalized to have the leading coefficient @g@, the GCD of the
-- operands' leading coefficients, and combined by the Chinese remainder
-- theorem. An image whose leading monomial is greater than the others' is
-- unlucky and skipped; one whose is smaller means all before it were, and
-- starts the combination again. When a prime leaves the combination
-- unchanged its primitive part is divided into both operands, and returned
-- if it divides them, which is what makes the answer certain rather than
-- probable.
--
-- Modulo @p@ the GCD is Geddes et al.'s PGCD: the last occurring variable
-- @y@ is evaluated away, the images' GCDs computed recursively, normalized
-- by the GCD of the leading coefficients in the other variables, and
-- interpolated in @y@ past the degree bound, then divided into both
-- operands. Rung 5 differs where the image is itself multivariate: after
-- one image is computed recursively, its monomials are taken as the
-- skeleton of the rest, each of which is found from univariate GCDs at
-- pseudo-random points by solving one linear system per power of the main
-- variable. The systems are overdetermined by one point, so a skeleton the
-- images do not fit is detected, and that image is computed recursively
-- instead; so is one whose leading coefficient in the main variable is not
-- a single monomial, since its scale at each point is then unknown.
-- "Leading" throughout is lexicographic over the occurring variables in
-- layout order, whatever the polynomial's monomial order: it is the order
-- in which a leading coefficient over the remaining variables is
-- multiplicative.
module Cassini.Poly.GCD.Modular (Strategy (..), gcdModular) where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Algebra.Modular (Fp, largePrimes, modulusOf, residue, toFp, withPrime)
import Cassini.Poly.Multi (MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Multi.Internal (Monomial (..), Terms)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Bits (shiftR)
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Data.Set qualified as Set
import Data.Vector.Unboxed qualified as U

-- | Which rung.
data Strategy
  = -- | Brown's dense evaluation and interpolation (rung 4).
    Dense
  | -- | Zippel's sparse interpolation (rung 5).
    Sparse
  deriving stock (Eq, Show)

-- | The GCD of two non-zero integer polynomials, primitive over ℤ, on one
-- layout: a primitive polynomial, its sign unnormalized.
gcdModular :: (Ord v, MonomialOrder ord) => Strategy -> Multi v ord Integer -> Multi v ord Integer -> Multi v ord Integer
gcdModular strategy a b = Multi.fromAligned layout (overIntegers strategy layout a' b')
  where
    (layout, ta, tb) = Multi.align a b
    a' = Multi.fromAligned layout ta
    b' = Multi.fromAligned layout tb

-- * Over ℤ

-- | Algorithm 7.1 over aligned primitive operands.
overIntegers :: forall v ord. (Ord v, MonomialOrder ord) => Strategy -> Multi.Vars v -> Multi v ord Integer -> Multi v ord Integer -> Terms ord Integer
overIntegers strategy0 layout a b
  | null active = one
  | otherwise = loop strategy0 (0 :: Int) Nothing (filter (\p -> (la * lb) `mod` p /= 0) largePrimes)
  where
    ta = Multi.terms a
    tb = Multi.terms b
    active = occurringIndices [ta, tb]
    one = Map.singleton (zeroMonomial (width [ta, tb])) 1
    (_, la) = lexLeading active ta
    (_, lb) = lexLeading active tb
    g = gcd la lb
    -- the state: the combination so far, its modulus, and its leading
    -- monomial's key
    loop _ _ _ [] = one
    loop strategy failures state (p : ps) =
      let image = withPrime p $ \(_ :: Proxy p) ->
            let c = pgcd strategy (fromIntegral p) (reduce ta) (reduce tb) :: Terms ord (Fp p)
             in Map.map residue (Map.map (S.* toFp g) c)
          key = fst (lexLeading active image)
       in if all (== 0) key
            then one
            else case state of
              Just (h, m, k)
                | key > k -> loop strategy failures state ps
                | key == k ->
                    let h' = crt h m image p
                     in if h' == h
                          then case certified h of
                            Just c -> c
                            -- a sparse image the skeleton fit wrongly
                            -- stays in the combination modulo its prime,
                            -- so after two failures the combination
                            -- starts again, dense
                            Nothing
                              | failures >= 1 -> loop Dense (failures + 1) Nothing ps
                              | otherwise -> loop strategy (failures + 1) (Just (h', m * p, k)) ps
                          else loop strategy failures (Just (h', m * p, k)) ps
              _ -> loop strategy failures (Just (Map.map (symmetricMod p) image, p, key)) ps
    -- the primitive part, if it divides both operands
    certified h =
      let c = foldl' gcd 0 (Map.elems h)
          pp = Map.map (`div` c) h
          candidate = Multi.fromAligned layout pp
       in pp <$ (E.divide a candidate *> E.divide b candidate)
    reduce :: (KnownNat p) => Terms ord Integer -> Terms ord (Fp p)
    reduce = Map.filter (/= S.zero) . Map.map toFp

-- | The Chinese remainder theorem, coefficientwise: from @h@ modulo @m@ and
-- an image modulo @p@, the combination modulo @m p@, symmetric.
crt :: (MonomialOrder ord) => Terms ord Integer -> Integer -> Terms ord Integer -> Integer -> Terms ord Integer
crt h m image p =
  Map.filter (/= 0) $
    Map.mergeWithKey
      (\_ x y -> Just (combine x y))
      (Map.map (`combine` 0))
      (Map.map (combine 0))
      h
      image
  where
    mInverse = inverseMod m p
    combine x y = symmetricMod (m * p) (x + m * (((y - x) * mInverse) `mod` p))

symmetricMod :: Integer -> Integer -> Integer
symmetricMod m c = let r = c `mod` m in if 2 * r > m then r - m else r

inverseMod :: Integer -> Integer -> Integer
inverseMod a m = go (a `mod` m) m 1 0 `mod` m
  where
    go r0 r1 s t
      | r1 == 0 = s
      | otherwise = let (q, r2) = r0 `quotRem` r1 in go r1 r2 t (s - q * t)

-- * Over 𝔽ₚ

-- | A univariate polynomial over 𝔽ₚ, in the evaluation variable.
type UF p = Uni (Fp p)

-- | Algorithm 7.2: the GCD modulo @p@, monic in the lexicographic order
-- over the occurring variables. The seed picks the evaluation points.
pgcd :: forall p ord. (KnownNat p, MonomialOrder ord) => Strategy -> Word64 -> Terms ord (Fp p) -> Terms ord (Fp p) -> Terms ord (Fp p)
pgcd strategy seed a b
  | Map.null a = monicLex b
  | Map.null b = monicLex a
  | otherwise = case occurringIndices [a, b] of
      [] -> Map.singleton (zeroMonomial n) S.one
      [x] -> fromUniIn x n (gcdF (toUniIn x a) (toUniIn x b))
      occ -> multivariate occ
  where
    n = width [a, b]
    multivariate occ =
      let y = fromMaybe 0 (viaNonEmpty last occ)
          rest = filter (/= y) occ
          sa = splitIn y a
          sb = splitIn y b
          ca = contentOf sa
          cb = contentOf sb
          cg = gcdF ca cb
          a1 = Map.map (`E.quot` ca) sa
          b1 = Map.map (`E.quot` cb) sb
          g = gcdF (snd (lexLeadingSplit rest a1)) (snd (lexLeadingSplit rest b1))
          bound = deg g + min (degreeOf a1) (degreeOf b1)
          -- the division test is against the operands, not their primitive
          -- parts: a candidate carries the contents' GCD, which divides no
          -- primitive part, and testing it against them looped forever
          -- whenever that GCD had positive degree in y
          operands = (a, b)
          finish h =
            let ph = Map.map (`E.quot` contentOf h) h
             in monicLex (joinIn y (Map.map (cg S.*) ph))
          -- the state: the interpolant, the product of (y − α) so far, the
          -- leading monomial's key, the points used, and the skeleton
          go s used state skeleton =
            let (alpha, s') = point s
                ga = Uni.evaluate alpha g
             in if ga == S.zero || Set.member (residue alpha) used
                  then go s' (Set.insert (residue alpha) used) state skeleton
                  else
                    let aa = evaluateIn y alpha a1
                        ba = evaluateIn y alpha b1
                        sparse = case (strategy, skeleton) of
                          (Sparse, Just sk) | length rest >= 2 -> sparseImage s' rest sk aa ba
                          _ -> Nothing
                        (image, fromSkeleton) = case sparse of
                          Just c -> (c, True)
                          Nothing -> (pgcd strategy (mix s') aa ba, False)
                        scaled = Map.map (ga S.*) image
                        key = fst (lexLeading rest scaled)
                        used' = Set.insert (residue alpha) used
                        skeleton' = if fromSkeleton then skeleton else Just (Map.keys image)
                     in if all (== 0) key
                          then -- a constant image: the primitive parts are coprime
                            monicLex (joinIn y (Map.singleton (zeroMonomial n) cg))
                          else case state of
                            Just (h, q, k, count)
                              | key > k -> go s' used' state skeleton
                              | key == k ->
                                  let h' = interpolate h q alpha scaled
                                      q' = q S.* (xF S.- Uni.constant alpha)
                                      count' = count + 1
                                   in if count' > bound
                                        then
                                          if divides (finish h') operands
                                            then finish h'
                                            else -- past the bound a wrong image is in h', and
                                            -- interpolating more never removes it: start again
                                              go s' used' Nothing skeleton'
                                        else go s' used' (Just (h', q', k, count')) skeleton'
                            _ ->
                              let h0 = Map.map Uni.constant scaled
                                  q0 = xF S.- Uni.constant alpha
                               in if 1 > bound
                                    then
                                      if divides (finish h0) operands
                                        then finish h0
                                        else go s' used' Nothing skeleton'
                                    else go s' used' (Just (h0, q0, key, 1 :: Int)) skeleton'
       in go (mix (seed `xor` fromIntegral y)) Set.empty Nothing Nothing
    -- whether c divides both operands, over 𝔽ₚ
    divides c (x, z) =
      let layout = Multi.vars [0 .. n - 1]
          cm = Multi.fromAligned layout c
       in isJust (E.divide (Multi.fromAligned layout x) cm) && isJust (E.divide (Multi.fromAligned layout z) cm)
    -- the next pseudo-random point; one already used is skipped by the
    -- caller, and the field has 2³⁰ and more of them
    point s =
      let s' = next s
       in (toFp (toInteger (mix s') `mod` modulusOf (Proxy @p)) :: Fp p, s')

-- | The image of rung 5: from the skeleton, the monomials of an earlier
-- image, the GCD modulo @p@ of two polynomials in the given variables, the
-- first the main one, monic in the lexicographic order; 'Nothing' if the
-- skeleton's leading coefficient in the main variable is not one
-- monomial, if no pseudo-random point gives a univariate GCD of the
-- skeleton's degree, or if a linear system is singular or inconsistent.
sparseImage :: forall p ord. (KnownNat p, MonomialOrder ord) => Word64 -> [Int] -> [Monomial ord] -> Terms ord (Fp p) -> Terms ord (Fp p) -> Maybe (Terms ord (Fp p))
sparseImage seed vars skeleton a b = do
  x <- viaNonEmpty head vars
  let zs = drop 1 vars
      byPower = Map.fromListWith (<>) [(exponentAt x m, [m]) | m <- skeleton]
  (top, topMonomials) <- Map.lookupMax byPower
  topMonomial <- case topMonomials of
    [m] -> Just m
    _ -> Nothing
  let size = foldl' max 0 (map length (Map.elems byPower))
      count = size + 1
      -- the points, each with its univariate image scaled by the top
      -- monomial's value there
      images = take count (mapMaybe (imageAt x zs top topMonomial) (take (4 * count) (pointsFrom seed (length zs))))
  guard (length images == count)
  solved <- forM (Map.toList byPower) $ \(e, ms) -> do
    let rows = [[monomialAt zs beta m | m <- ms] | (beta, _) <- images]
        rhs = [coefficientAt e u | (_, u) <- images]
    cs <- solve rows rhs
    Just [(m, c) | (m, c) <- zip ms cs, c /= S.zero]
  Just (Map.fromList (concat solved))
  where
    imageAt x zs top topMonomial beta = do
      let ua = evaluateExcept x zs beta a
          ub = evaluateExcept x zs beta b
          u = gcdF ua ub
          scale = monomialAt zs beta topMonomial
      guard (deg u == fromIntegral top && scale /= S.zero)
      Just (beta, Uni.scale scale u)
    coefficientAt e u = fromMaybe S.zero (viaNonEmpty head (drop (fromIntegral e) (Uni.coefficients u)))
    pointsFrom s k =
      let s' = next s
          q = modulusOf (Proxy @p)
          beta = take k [toFp (1 + toInteger (mix (s' + i)) `mod` (q - 1)) :: Fp p | i <- [1 ..]]
       in beta : pointsFrom (mix s') k

-- | The solution of an overdetermined linear system over 𝔽ₚ, by Gaussian
-- elimination; 'Nothing' if it is singular or inconsistent.
solve :: (KnownNat p) => [[Fp p]] -> [Fp p] -> Maybe [Fp p]
solve rows rhs = go 0 (zipWith (\r c -> r <> [c]) rows rhs) []
  where
    unknowns = maybe 0 length (viaNonEmpty head rows)
    go col remaining pivots
      | col == unknowns =
          -- every row left must read 0 = 0
          if all (all (== S.zero)) remaining then Just (backSubstitute (reverse pivots)) else Nothing
      | otherwise = case break (\r -> nth col r /= S.zero) remaining of
          (_, []) -> Nothing
          (before, pivot : after) ->
            let inv = E.quot S.one (nth col pivot)
                pivot' = map (S.* inv) pivot
                eliminate r = let f = nth col r in zipWith (\v pv -> v S.- f S.* pv) r pivot'
             in go (col + 1) (map eliminate (before <> after)) ((col, pivot') : map (second eliminate) pivots)
    backSubstitute ps = [lastOf r | (_, r) <- sortOn fst ps]
    nth i r = fromMaybe S.zero (viaNonEmpty head (drop i r))
    lastOf r = fromMaybe S.zero (viaNonEmpty last r)

-- * Positional helpers

-- | The number of variables of the layout the terms are on.
width :: [Terms ord a] -> Int
width ts = case [U.length m | t <- ts, (Monomial m, _) <- take 1 (Map.toList t)] of
  k : _ -> k
  [] -> 0

zeroMonomial :: Int -> Monomial ord
zeroMonomial k = Monomial (U.replicate k 0)

exponentAt :: Int -> Monomial ord -> Word
exponentAt i (Monomial m) = fromMaybe 0 (m U.!? i)

-- | The positions of the variables that occur in any of the terms, in
-- layout order.
occurringIndices :: [Terms ord a] -> [Int]
occurringIndices ts = [i | i <- [0 .. width ts - 1], any (any (\m -> exponentAt i m > 0) . Map.keys) ts]

-- | A monomial's exponents at the given positions: its key in the
-- lexicographic order over them.
keyOf :: [Int] -> Monomial ord -> [Word]
keyOf vars m = map (`exponentAt` m) vars

-- | The lexicographically leading term over the given positions, by key;
-- zero for zero.
lexLeading :: (S.Semiring a) => [Int] -> Terms ord a -> ([Word], a)
lexLeading vars ts = fromMaybe ([], S.zero) (viaNonEmpty head (sortOn (Down . fst) [(keyOf vars m, c) | (m, c) <- Map.toList ts]))

-- | Made monic in the lexicographic order over the occurring variables.
monicLex :: (KnownNat p) => Terms ord (Fp p) -> Terms ord (Fp p)
monicLex ts
  | Map.null ts = ts
  | otherwise =
      let (_, c) = lexLeading (occurringIndices [ts]) ts
          inv = E.quot S.one c
       in Map.map (S.* inv) ts

-- | The terms as univariate in position @y@ over the rest: each monomial
-- with @y@'s exponent zeroed, with its polynomial in @y@.
splitIn :: (KnownNat p, MonomialOrder ord) => Int -> Terms ord (Fp p) -> Map (Monomial ord) (UF p)
splitIn y ts =
  Map.fromListWith
    (S.+)
    [(Monomial (m U.// [(y, 0)]), Uni.monomial e c) | (Monomial m, c) <- Map.toList ts, let e = exponentAt y (Monomial m)]

-- | 'splitIn''s inverse.
joinIn :: (KnownNat p, MonomialOrder ord) => Int -> Map (Monomial ord) (UF p) -> Terms ord (Fp p)
joinIn y split =
  Map.fromList
    [ (Monomial (m U.// [(y, e)]), c)
    | (Monomial m, u) <- Map.toList split,
      (e, c) <- zip [0 ..] (Uni.coefficients u),
      c /= S.zero
    ]

-- | The GCD of the coefficients in @y@, monic.
contentOf :: (KnownNat p) => Map k (UF p) -> UF p
contentOf = foldl' gcdF S.zero . Map.elems

-- | The degree in @y@.
degreeOf :: Map k (UF p) -> Int
degreeOf = foldl' max 0 . map deg . Map.elems

-- | The leading coefficient in the lexicographic order over the given
-- positions, a polynomial in @y@.
lexLeadingSplit :: (KnownNat p) => [Int] -> Map (Monomial ord) (UF p) -> ([Word], UF p)
lexLeadingSplit vars split = case sortOn (Down . fst) [(keyOf vars m, u) | (m, u) <- Map.toList split] of
  t : _ -> t
  [] -> ([], Uni.fromCoefficients [])

-- | Each coefficient in @y@ evaluated at @α@: the image, @y@'s exponent zero.
evaluateIn :: (KnownNat p) => Int -> Fp p -> Map (Monomial ord) (UF p) -> Terms ord (Fp p)
evaluateIn _ alpha = Map.filter (/= S.zero) . Map.map (Uni.evaluate alpha)

-- | Newton interpolation: from @h@, which agrees with the images at the
-- roots of @q@, the polynomial that also agrees with the image @c@ at @α@.
interpolate :: (KnownNat p, MonomialOrder ord) => Map (Monomial ord) (UF p) -> UF p -> Fp p -> Terms ord (Fp p) -> Map (Monomial ord) (UF p)
interpolate h q alpha c =
  let qa = E.quot S.one (Uni.evaluate alpha q)
      update hk ck = hk S.+ Uni.scale ((ck S.- Uni.evaluate alpha hk) S.* qa) q
      merged =
        Map.mergeWithKey
          (\_ hk ck -> Just (update hk ck))
          (Map.map (`update` S.zero))
          (Map.map (update S.zero))
          h
          c
   in Map.filter (not . Uni.isZero) merged

-- | The polynomial in position @x@ with the positions @zs@ given values, as
-- univariate in @x@.
evaluateExcept :: (KnownNat p) => Int -> [Int] -> [Fp p] -> Terms ord (Fp p) -> UF p
evaluateExcept x zs beta ts =
  foldl' (S.+) S.zero [Uni.monomial (exponentAt x m) (c S.* monomialAt zs beta m) | (m, c) <- Map.toList ts]

-- | A monomial's value with the positions @zs@ given values, the other
-- positions ignored.
monomialAt :: (KnownNat p) => [Int] -> [Fp p] -> Monomial ord -> Fp p
monomialAt zs beta m = foldl' (S.*) S.one [b S.^ exponentAt z m | (z, b) <- zip zs beta]

-- | The terms as univariate in position @x@, which alone occurs.
toUniIn :: (KnownNat p) => Int -> Terms ord (Fp p) -> UF p
toUniIn x ts = foldl' (S.+) S.zero [Uni.monomial (exponentAt x m) c | (m, c) <- Map.toList ts]

-- | 'toUniIn''s inverse, on a layout of @n@ variables.
fromUniIn :: (KnownNat p, MonomialOrder ord) => Int -> Int -> UF p -> Terms ord (Fp p)
fromUniIn x n u =
  Map.fromList [(Monomial (U.generate n (\i -> if i == x then e else 0)), c) | (e, c) <- zip [0 ..] (Uni.coefficients u), c /= S.zero]

deg :: Uni a -> Int
deg = maybe 0 fromIntegral . Uni.degree

xF :: (KnownNat p) => UF p
xF = Uni.monomial 1 S.one

-- | The monic GCD over the field.
gcdF :: (KnownNat p) => UF p -> UF p -> UF p
gcdF a b
  | Uni.isZero b = normal a
  | otherwise = gcdF b (E.rem a b)

next :: Word64 -> Word64
next s = s * 6364136223846793005 + 1442695040888963407

mix :: Word64 -> Word64
mix z0 =
  let z1 = (z0 `xor` (z0 `shiftR` 30)) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
   in z2 `xor` (z2 `shiftR` 31)
