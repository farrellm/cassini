-- | Factorization (DESIGN.md §5.5): squarefree decomposition (step 1),
-- factorization over 𝔽ₚ (step 2), Hensel lifting (step 3) and Zassenhaus
-- recombination (step 4), and with them the factorization of polynomials
-- over ℤ and ℚ.
--
-- Source: @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@
-- §8.2 (Algorithm 8.2, Yun's algorithm, characteristic zero; Algorithm
-- 8.3, squarefree factorization over a finite field) and §6.4–§6.5
-- (Algorithm 6.1, univariate Hensel lifting);
-- @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ §14.2
-- (distinct-degree factorization, Algorithm 14.3), §14.3 (Cantor and
-- Zassenhaus' equal-degree splitting, Algorithm 14.8, with the trace map
-- of Exercise 14.16 in characteristic two), §14.6 (Algorithm 14.21,
-- Yun's squarefree factorization), §6.6 (Corollary 6.33, Mignotte's
-- bound), §15.4 (Algorithm 15.10, the quadratic Hensel step), §15.5–§15.6
-- (multifactor lifting and Zassenhaus' algorithm,
-- Algorithm 15.19) and Exercise 16.16 (multivariate factorization by
-- Kronecker substitution).
--
-- Multivariate input is decomposed in its first occurring variable after
-- splitting off the content in that variable, which is decomposed
-- recursively in the others; Yun's algorithm runs over the coefficient
-- domain of the remaining variables with "Cassini.Poly.GCD"'s GCD and
-- exact division throughout.
--
-- A squarefree factor in one variable is factored over ℤ by Zassenhaus'
-- algorithm: modulo a prime that keeps it squarefree and its degree, then
-- lifted quadratically to a power of the prime past Mignotte's bound, then
-- recombined by trying products of the lifted factors, fewest first. The
-- recombination is exponential in the number of modular factors in the
-- worst case, which §5.5 accepts. A squarefree factor in several variables
-- is factored by Kronecker substitution within 'kroneckerLimit', and kept
-- whole past it, so that a product of the factors is always the input
-- (§5.5, D56).
module Cassini.Poly.Factor
  ( -- * Squarefree decomposition
    squarefree,
    squarefreeRational,

    -- * Over 𝔽ₚ
    squarefreeFp,
    distinctDegree,
    equalDegree,
    factorFp,
    factorModular,
    factorModularMulti,

    -- * Over ℤ and ℚ
    mignotteBound,
    henselLift,
    recombine,
    factorUni,
    factorInteger,
    factorRational,
    kroneckerLimit,
  )
where

import Cassini.Algebra.Class (UnitNormal (..), divideExactly)
import Cassini.Algebra.Modular (Fp, modulusOf, residue, smallPrimes, symmetric, toFp, withPrime)
import Cassini.Algebra.Rational (Q)
import Cassini.Poly.GCD (clearDenominators, contentAndPrimitivePartIn, gcdMulti)
import Cassini.Poly.Multi (Lex, MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Control.Monad.ST (runST)
import Data.Bits (shiftR)
import Data.Euclidean qualified as E
import Data.List (partition)
import Data.Semiring qualified as S
import Data.Vector qualified as V
import Data.Vector.Mutable qualified as MV
import GHC.Num.Integer qualified as Integer

-- $setup
-- >>> import Cassini.Poly.Multi (Lex, constant, variable)
-- >>> import Data.Semiring qualified as S
-- >>> import Cassini.Algebra.Rational (Q)
-- >>> let x = variable 'x' :: Multi Char Lex Q

-- * Squarefree decomposition

-- | The squarefree decomposition: a constant @u@ and pairwise coprime
-- squarefree factors @fᵢ@ of positive degree, each with its multiplicity,
-- such that @p = u ∏ fᵢ^kᵢ@. Factors of one multiplicity from different
-- variables' contents are listed separately, not multiplied together.
-- @(0, [])@ for zero.
--
-- >>> let p = (x S.- constant 1) S.^ (2 :: Int) S.* (x S.+ constant 1)
-- >>> snd (squarefree p)
-- [(fromTerms [([],1 % 1),([('x',1)],1 % 1)],1),(fromTerms [([],(-1) % 1),([('x',1)],1 % 1)],2)]
squarefree :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Multi v ord a -> (a, [(Multi v ord a, Word)])
squarefree p
  | Multi.isZero p = (S.zero, [])
  | otherwise =
      let fs = decompose p
       in (unitOf p fs, fs)
  where
    decompose q = case Multi.occurring q of
      [] -> []
      v : _ -> let (c, pp) = contentAndPrimitivePartIn v q in decompose c <> squarefreeIn v pp

-- | The constant @u@ with @p = u ∏ fᵢ^kᵢ@: leading coefficients multiply in
-- a monomial order, so it is @lc(p) / ∏ lc(fᵢ)^kᵢ@, with no polynomial
-- divided.
unitOf :: (UnitNormal a) => Multi v ord a -> [(Multi v ord a, Word)] -> a
unitOf p fs =
  let lcs = foldl' (S.*) S.one [Multi.leadingCoefficient f S.^ k | (f, k) <- fs]
   in fromMaybe S.one (E.divide (Multi.leadingCoefficient p) lcs)

-- | 'squarefree' over ℚ, computed over ℤ with the denominators cleared
-- (as "Cassini.Poly.GCD"'s 'Cassini.Poly.GCD.gcdRational' is), each factor
-- primitive over ℤ.
squarefreeRational :: (Ord v, MonomialOrder ord) => Multi v ord Q -> (Q, [(Multi v ord Q, Word)])
squarefreeRational p =
  let (d, pz) = clearDenominators p
      (u, fs) = squarefree pz
   in (fromInteger u / fromInteger d, [(Multi.mapCoefficients fromInteger f, k) | (f, k) <- fs])

-- | Yun's algorithm in one variable, for a polynomial primitive in it: its
-- squarefree factors of positive degree in the variable, each normal, with
-- their multiplicities; the product equals the input up to a unit.
squarefreeIn :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => v -> Multi v ord a -> [(Multi v ord a, Word)]
squarefreeIn v f
  | maybe True (== 0) (Multi.degreeIn v f) = []
  | otherwise =
      let f' = Multi.derivative v f
          a0 = gcdMulti f f'
          b1 = divideExactly f a0
          c1 = divideExactly f' a0
       in go 1 b1 (c1 S.- Multi.derivative v b1)
  where
    go i b d
      | maybe True (== 0) (Multi.degreeIn v b) = []
      | otherwise =
          let a = gcdMulti b d
              b' = divideExactly b a
              c' = divideExactly d a
              rest = go (i + 1) b' (c' S.- Multi.derivative v b')
           in if isJust (Multi.constantValue a) then rest else (normal a, i) : rest

-- * Over 𝔽ₚ

-- | A univariate polynomial over 𝔽ₚ.
type UF p = Uni (Fp p)

-- | The degree, with zero's taken as zero: the univariate algorithms below
-- compare degrees of non-zero polynomials, and a constant's is zero.
deg :: Uni a -> Int
deg = maybe 0 fromIntegral . Uni.degree

-- | The variable.
xF :: (KnownNat p) => UF p
xF = Uni.monomial 1 S.one

-- | Made monic; zero stays zero.
monic :: (KnownNat p) => UF p -> UF p
monic = normal

-- | The monic GCD, by Euclid's algorithm over the field.
gcdF :: (KnownNat p) => UF p -> UF p -> UF p
gcdF a b
  | Uni.isZero b = monic a
  | otherwise = gcdF b (remF a b)

-- | The remainder of @a@ by non-zero @b@, in place over the residues with
-- one reduction a coefficient. @poly@'s, through 'E.rem', builds a new
-- polynomial for each term of the quotient, and Euclid's algorithm on two
-- polynomials of degree 300 took a twentieth of a second by it.
remF :: forall p. (KnownNat p) => UF p -> UF p -> UF p
remF a b
  | da < db = a
  | otherwise = runST $ do
      r <- V.thaw (V.fromList (map residue (Uni.coefficients a)))
      forM_ [da, da - 1 .. db] $ \i -> do
        c <- (\x -> x * inv `mod` q) <$> MV.read r i
        when (c /= 0) $ forM_ (zip [i - db ..] bs) $ \(j, bj) ->
          MV.modify r (\x -> (x - c * bj) `mod` q) j
      rs <- forM [0 .. db - 1] (MV.read r)
      pure (Uni.fromCoefficients (map toFp rs))
  where
    q = modulusOf (Proxy @p)
    da = deg a
    db = deg b
    bs = map residue (Uni.coefficients b)
    inv = residue (E.quot S.one (Uni.leadingCoefficient b))

-- | @s@ and @t@ with @s a + t b = gcd(a, b)@, the GCD monic, by the
-- extended Euclidean algorithm over the field.
extendedGcdF :: (KnownNat p) => UF p -> UF p -> (UF p, UF p)
extendedGcdF a0 b0 = go a0 b0 S.one S.zero S.zero S.one
  where
    go r0 r1 s0 s1 t0 t1
      | Uni.isZero r1 =
          let c = E.quot S.one (Uni.leadingCoefficient r0)
           in (Uni.scale c s0, Uni.scale c t0)
      | otherwise =
          let (q, r2) = E.quotRem r0 r1
           in go r1 r2 s1 (s0 S.- q S.* s1) t1 (t0 S.- q S.* t1)

-- | The product, each coefficient one dot product of residues reduced
-- once. @poly@'s, over 'Fp''s reducing multiplication, took a hundredth
-- of a second at degree 300, and the Frobenius matrix below needs one
-- such product for each row.
mulF :: forall p. (KnownNat p) => UF p -> UF p -> UF p
mulF a b
  | Uni.isZero a || Uni.isZero b = S.zero
  | otherwise =
      Uni.fromCoefficients
        [ toFp (V.sum (V.zipWith (*) (V.take len (V.drop lo av)) (V.reverse (V.take len (V.drop (k - hi) bv)))))
        | k <- [0 .. da + db],
          let lo = max 0 (k - db)
              hi = min k da
              len = hi - lo + 1
        ]
  where
    av = V.fromList (map residue (Uni.coefficients a))
    bv = V.fromList (map residue (Uni.coefficients b))
    da = deg a
    db = deg b

-- | @b^e mod f@, by repeated squaring.
powMod :: (KnownNat p) => UF p -> Integer -> UF p -> UF p
powMod b0 e0 f = go S.one (remF b0 f) e0
  where
    go acc b e
      | e <= 0 = acc
      | odd e = go (remF (mulF acc b) f) (remF (mulF b b) f) (e `div` 2)
      | otherwise = go acc (remF (mulF b b) f) (e `div` 2)

-- | The formal derivative.
derivativeU :: (Eq a, S.Semiring a) => Uni a -> Uni a
derivativeU p = Uni.fromCoefficients (zipWith (\i c -> S.fromNatural i S.* c) [1 ..] (drop 1 (Uni.coefficients p)))

-- | The squarefree decomposition over 𝔽ₚ (Geddes et al. Algorithm 8.3):
-- monic, pairwise coprime squarefree factors of positive degree with their
-- multiplicities, whose product is the input made monic. Where the
-- derivative vanishes the polynomial is a @p@th power, @g(xᵖ) = g(x)ᵖ@,
-- since the Frobenius map fixes 𝔽ₚ.
--
-- >>> :set -XDataKinds
-- >>> import Cassini.Algebra.Modular (Fp, toFp)
-- >>> map (\(f, k) -> (Uni.coefficients f, k)) (squarefreeFp (Uni.fromCoefficients (map toFp [1, 0, 1]) :: Uni (Fp 2)))
-- [([1,1],2)]
squarefreeFp :: forall p. (KnownNat p) => UF p -> [(UF p, Word)]
squarefreeFp f0
  | deg f == 0 = []
  | Uni.isZero f' = [(g, k * p) | (g, k) <- squarefreeFp (pthRoot f)]
  | otherwise =
      let c = gcdF f f'
          (out, rest) = loop 1 (E.quot f c) c
       in out <> if deg rest > 0 then [(g, k * p) | (g, k) <- squarefreeFp (pthRoot rest)] else []
  where
    f = monic f0
    f' = derivativeU f
    p = fromInteger (modulusOf (Proxy @p)) :: Word
    -- w: the product of the factors of multiplicity at least i; c: what is
    -- left of f once each of them is divided out i − 1 times
    loop i w c
      | deg w == 0 = ([], c)
      | otherwise =
          let y = gcdF w c
              z = E.quot w y
              (out, rest) = loop (i + 1) y (E.quot c y)
           in (if deg z > 0 then (z, i) : out else out, rest)
    pthRoot g = Uni.fromCoefficients [c | (i, c) <- zip [0 :: Integer ..] (Uni.coefficients g), i `mod` toInteger p == 0]

-- | Distinct-degree factorization (von zur Gathen & Gerhard Algorithm
-- 14.3) of a monic squarefree polynomial: each degree @d@ with the product
-- of its irreducible factors of degree @d@, where there are any.
--
-- Each step raises @h = x^(qⁱ⁻¹)@ to the @q@th power modulo @f@. The map
-- @h ↦ hᵠ@ is linear over 𝔽ₚ, so it is computed once as the matrix of the
-- images of @1, x^q, x^(2q), …@ (Berlekamp's @Q@; §14.7's Frobenius by
-- modular composition), and each step is one product with it rather
-- than @log₂ q@ squarings. Degree 300 modulo 10007 took 42 s by repeated
-- squaring. @h@ stays reduced modulo the input: the factor left at each step
-- divides it, so its GCD with @h − x@ is the same.
distinctDegree :: forall p. (KnownNat p) => UF p -> [(UF p, Int)]
distinctDegree f0 = go 1 (frobenius xF) f0
  where
    n = deg f0
    q = modulusOf (Proxy @p)
    -- x^(q j) modulo f₀, for j below n, as residues, n of each
    rows = take n (iterate (\r -> remF (mulF r xq) f0) S.one)
    xq = powMod xF q f0
    padded r = V.fromListN n (map residue (Uni.coefficients r) <> repeat 0)
    -- column k: the coefficient of x^k in each row, so that a coefficient
    -- of the image is one dot product, reduced once
    columns = V.fromList [V.fromListN n (map (fromMaybe 0 . (V.!? k)) paddedRows) | k <- [0 .. n - 1]]
    paddedRows = map padded rows
    frobenius h =
      let hv = padded h
       in Uni.fromCoefficients (V.toList (V.map (toFp . V.sum . V.zipWith (*) hv) columns))
    -- h is x^(q^i) modulo f₀
    go i h f
      | deg f < 2 * i = [(f, deg f) | deg f > 0]
      | otherwise =
          let g = gcdF (h S.- xF) f
           in if deg g > 0
                then (g, i) : go (i + 1) (frobenius h) (E.quot f g)
                else go (i + 1) (frobenius h) f

-- | Equal-degree splitting (Cantor and Zassenhaus; von zur Gathen &
-- Gerhard Algorithm 14.8) of a monic squarefree polynomial whose
-- irreducible factors all have degree @d@: those factors. Each split
-- tries a pseudo-random polynomial @a@ from the seed: in odd
-- characteristic @gcd(a^((qᵈ − 1)/2) − 1, f)@; in characteristic two the
-- trace @a + a² + … + a^(2^(d − 1))@, whose GCD with @f@ splits it with
-- probability one half. The seed makes it deterministic: the same input
-- splits the same way every time.
equalDegree :: forall p. (KnownNat p) => Word64 -> Int -> UF p -> [UF p]
equalDegree seed0 d f0 = go seed0 f0 []
  where
    q = modulusOf (Proxy @p)
    go seed f acc
      | deg f <= d = f : acc
      | otherwise =
          let (a, seed') = randomBelow seed (deg f)
              b = splitter a f
              g = gcdF b f
           in if deg g > 0 && deg g < deg f
                then go (mix seed') g (go (mix (seed' + 1)) (E.quot f g) acc)
                else go seed' f acc
    splitter a f
      | q == 2 = foldl' (S.+) S.zero (take d (iterate (\t -> remF (mulF t t) f) (remF a f)))
      | otherwise = powMod a ((q ^ d - 1) `div` 2) f S.- S.one
    -- a polynomial of degree below n, its coefficients from the generator
    randomBelow seed n =
      let (cs, seed') = foldl' (\(acc, s) _ -> let s' = next s in (toFp (toInteger (mix s') `mod` q) : acc, s')) ([], seed) [1 .. n]
       in (Uni.fromCoefficients cs, seed')

-- | The generator's step: a 64-bit linear congruential generator.
next :: Word64 -> Word64
next s = s * 6364136223846793005 + 1442695040888963407

-- | A mixing of the generator's state into its output (splitmix64's).
mix :: Word64 -> Word64
mix z0 =
  let z1 = (z0 `xor` (z0 `shiftR` 30)) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
   in z2 `xor` (z2 `shiftR` 31)

-- | The complete factorization over 𝔽ₚ: the leading coefficient, and monic
-- irreducible factors with their multiplicities, by degree and then by
-- coefficients from the top. @(0, [])@ for zero.
--
-- >>> :set -XDataKinds
-- >>> import Cassini.Algebra.Modular (Fp, toFp)
-- >>> map (\(f, k) -> (Uni.coefficients f, k)) (snd (factorFp (Uni.fromCoefficients (map toFp [1, 1, 0, 0, 0, 1]) :: Uni (Fp 3))))
-- [([2,1],2),([1,0,2,1],1)]
factorFp :: (KnownNat p) => UF p -> (Fp p, [(UF p, Word)])
factorFp f
  | Uni.isZero f = (S.zero, [])
  | otherwise =
      ( Uni.leadingCoefficient f,
        sortOn
          (\(g, _) -> (deg g, reverse (map residue (Uni.coefficients g))))
          [(h, k) | (g, k) <- squarefreeFp f, (s, d) <- distinctDegree g, h <- equalDegree (fromIntegral (deg s)) d s]
      )

-- | The factorization of an integer polynomial modulo a prime @p@: the
-- leading coefficient, and the monic irreducible factors with their
-- multiplicities, coefficients in @[0, p)@, lowest degree first. 'Nothing'
-- unless @p@ is prime.
factorModular :: Integer -> Uni Integer -> Maybe (Integer, [([Integer], Word)])
factorModular m f
  | m < 2 || not (isPrimeInteger m) = Nothing
  | otherwise = Just $ withPrime m $ \(_ :: Proxy p) ->
      let (u, fs) = factorFp (Uni.mapCoefficients toFp f :: UF p)
       in (residue u, [(map residue (Uni.coefficients g), k) | (g, k) <- fs])

-- | The factorization of an integer polynomial modulo a prime @p@, in any
-- number of variables: the leading coefficient in the monomial order, and
-- the irreducible factors, each with leading coefficient one, with their
-- multiplicities, coefficients in @[0, p)@. 'Nothing' unless @p@ is prime,
-- or for several variables past 'kroneckerLimit' or past the
-- recombination's budget of sub-multisets of the Kronecker image's factors. Several variables are factored by
-- Kronecker substitution over 𝔽ₚ without a squarefree decomposition
-- first, whose characteristic-zero form does not hold here: a repeated
-- factor's image is repeated in the image's factorization, and is found
-- once for each time.
factorModularMulti :: forall v ord. (Ord v, MonomialOrder ord) => Integer -> Multi v ord Integer -> Maybe (Integer, [(Multi v ord Integer, Word)])
factorModularMulti m f
  | m < 2 || not (isPrimeInteger m) = Nothing
  | otherwise = withPrime m $ \(_ :: Proxy p) ->
      let fp = Multi.mapCoefficients toFp f :: Multi v ord (Fp p)
          back = Multi.mapCoefficients residue
       in case Multi.occurring fp of
            [] -> Just (residue (Multi.leadingCoefficient fp), [])
            [v] ->
              let (u, gs) = factorFp (toUniWith v fp)
               in Just (residue u, [(back (fromUniWith fp v g), k) | (g, k) <- gs])
            vs -> do
              let sizes = [fromMaybe 0 (Multi.degreeIn w fp) + 1 | w <- vs]
                  weights = scanl (*) 1 sizes
              guard (product (map toInteger sizes) <= kroneckerLimit)
              let image = foldl' (S.+) S.zero [Uni.monomial (sum [e * w | (u, e) <- es, (w', w) <- zip vs weights, u == w']) c | (es, c) <- Multi.toTerms fp]
                  images = [(g, fromIntegral k) | (g, k) <- snd (factorFp image)]
              guard (withinRecombination images)
              let preimage u =
                    Multi.withVars (Multi.multiVars fp) . Multi.fromTerms $
                      [([(w, (e `div` wt) `mod` d) | (w, wt, d) <- zip3 vs weights sizes], c) | (e, c) <- zip [0 :: Word ..] (Uni.coefficients u), c /= S.zero]
                  factors = kronecker preimage fp images
              Just (residue (Multi.leadingCoefficient fp), runs (map back factors))
  where
    runs :: [Multi v ord Integer] -> [(Multi v ord Integer, Word)]
    runs = \case
      [] -> []
      g : rest -> let (same, other) = partition (== g) rest in (g, 1 + fromIntegral (length same)) : runs other

-- | The recombination of a Kronecker image's factors, each with its
-- multiplicity in the image: each product of a sub-multiset, fewest
-- factors first, mapped back, and kept, normal, if it divides what is
-- left; a found factor's image factors are removed and the same size tried
-- again. What is left when no sub-multiset of at most half the factors
-- divides is irreducible. Sub-multisets, not subsets, so that the image's
-- repeated factors, a power of the variable above all, are not tried once
-- for each way of choosing them.
kronecker :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => (Uni a -> Multi v ord a) -> Multi v ord a -> [(Uni a, Int)] -> [Multi v ord a]
kronecker preimage = go 1
  where
    go s g hs
      | isJust (Multi.constantValue g) = []
      | 2 * s > sum (map snd hs) = [normal g]
      | otherwise = case viaNonEmpty head (mapMaybe (try g) (chooseMultiset s hs)) of
          Just (h, quotient, rest) -> h : go s quotient rest
          Nothing -> go (s + 1) g hs
    try g (chosen, rest) = do
      let h = preimage (foldl' (S.*) S.one [u S.^ k | (u, k) <- chosen])
      guard (isNothing (Multi.constantValue h))
      quotient <- E.divide g h
      Just (normal h, quotient, rest)

-- | The sub-multisets of @k@ elements, each with what is left, elements
-- with their multiplicities.
chooseMultiset :: Int -> [(a, Int)] -> [([(a, Int)], [(a, Int)])]
chooseMultiset k xs
  | k == 0 = [([], xs)]
  | otherwise = case xs of
      [] -> []
      (x, m) : rest ->
        [ ([(x, j) | j > 0] <> chosen, [(x, m - j) | m - j > 0] <> left)
        | j <- [min m k, min m k - 1 .. 0],
          (chosen, left) <- chooseMultiset (k - j) rest
        ]

-- | The number of sub-multisets the recombination may try, @∏ (mᵢ + 1)@,
-- at most 2^14.
withinRecombination :: [(a, Int)] -> Bool
withinRecombination hs = product [toInteger m + 1 | (_, m) <- hs] <= 2 ^ (14 :: Int)

-- | A polynomial in one variable as its dense coefficients, over any
-- coefficients.
toUniWith :: (Eq v, Eq a, S.Semiring a) => v -> Multi v ord a -> Uni a
toUniWith v p = foldl' (S.+) S.zero [Uni.monomial (sum [e | (w, e) <- es, w == v]) c | (es, c) <- Multi.toTerms p]

-- | 'toUniWith''s inverse, laid out as the given polynomial.
fromUniWith :: (Ord v, MonomialOrder ord, Eq a, S.Semiring a) => Multi v ord a -> v -> Uni a -> Multi v ord a
fromUniWith layout v u =
  Multi.withVars (Multi.multiVars layout) (Multi.fromTerms [([(v, i)], c) | (i, c) <- zip [0 ..] (Uni.coefficients u)])

-- | Primality by Miller–Rabin with the primes to 71 as witnesses:
-- deterministic below 3.3·10²⁴, where the first thirteen are enough, and a
-- probable prime beyond, as a modulus past that is. Trial division there
-- would not finish for @Modulus -> 2^89 - 1@.
isPrimeInteger :: Integer -> Bool
isPrimeInteger n
  | n < 2 = False
  | n < 4 = True
  | even n = False
  | otherwise = all witness (filter (< n) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71])
  where
    (s, d) = oddPart (n - 1) 0
    oddPart k e = if even k then oddPart (k `div` 2) (e + 1) else (e :: Int, k)
    witness a =
      let r = powModInteger a d n
       in r == 1 || r == n - 1 || elem (n - 1) (take (s - 1) (drop 1 (iterate (\y -> y * y `mod` n) r)))

-- | @b^e mod m@, by repeated squaring.
powModInteger :: Integer -> Integer -> Integer -> Integer
powModInteger b0 e0 m = go 1 (b0 `mod` m) e0
  where
    go acc b e
      | e <= 0 = acc
      | odd e = go (acc * b `mod` m) (b * b `mod` m) (e `div` 2)
      | otherwise = go acc (b * b `mod` m) (e `div` 2)

-- * Over ℤ

-- | Mignotte's bound (von zur Gathen & Gerhard Corollary 6.33) on the
-- coefficients of any factor of @f@, times @|lc(f)|@: the bound on the
-- candidates the recombination builds, each @lc(f)@ times a product of
-- monic lifted factors.
mignotteBound :: Uni Integer -> Integer
mignotteBound f =
  let n = deg f
      -- ‖f‖₂ rounded up to a power of two: 2^(⌊log₂ Σcᵢ²⌋/2 + 1) exceeds it
      norm2 = 2 ^ (Integer.integerLog2 (sum [c * c | c <- Uni.coefficients f]) `div` 2 + 1) :: Integer
   in abs (Uni.leadingCoefficient f) * 2 ^ n * norm2

-- | The integer polynomial's residues.
toUF :: (KnownNat p) => Uni Integer -> UF p
toUF = Uni.mapCoefficients toFp

-- | The residues' symmetric representatives.
fromUF :: (KnownNat p) => UF p -> Uni Integer
fromUF = Uni.mapCoefficients symmetric

-- | Reduced modulo @m@ to the symmetric range.
modSym :: Integer -> Uni Integer -> Uni Integer
modSym m = Uni.mapCoefficients (symmetricMod m)

symmetricMod :: Integer -> Integer -> Integer
symmetricMod m c = let r = c `mod` m in if 2 * r > m then r - m else r

-- | Multifactor Hensel lifting (von zur Gathen & Gerhard §15.4–§15.5): for
-- @f@ whose leading coefficient @p@ does not divide, and monic @gᵢ@ pairwise
-- coprime modulo @p@ with @f ≡ lc(f) ∏ gᵢ (mod p)@, monic @hᵢ ≡ gᵢ (mod p)@
-- with @f ≡ lc(f) ∏ hᵢ (mod m)@, coefficients in the symmetric range, where
-- @m@ is the first of @p@, @p²@, @p⁴@, … at least the target. The factors
-- are lifted down a balanced tree (§15.5): split into two halves, the two
-- products lifted, then each half split in turn, so each level lifts
-- polynomials whose degrees sum to @deg f@, and there are @log₂ r@ levels.
-- Splitting off one factor at a time lifted a polynomial of nearly full
-- degree at every one of @r − 1@ splits.
--
-- Each split lifts quadratically, by Algorithm 15.10's Hensel step, which
-- lifts the Bézout coefficients with the factors. §5.5 shipped the linear
-- lift first (Geddes et al. Algorithm 6.1, one power of @p@ a step); it
-- took about 65 steps of a full product to pass Mignotte's bound for
-- @x^144 − 1@ modulo 5, for each of 31 splits, and @Factor[x^12 - y^12]@,
-- whose Kronecker image that is, ran 8 s and gave up. The quadratic step
-- needs 7.
henselLift :: forall p. (KnownNat p) => Proxy p -> Integer -> Uni Integer -> [UF p] -> (Integer, [Uni Integer])
henselLift proxy target f0 gs0 = (m, go f0 gs0)
  where
    p = modulusOf proxy
    m = fromMaybe p (find (>= target) (iterate (\k -> k * k) p))
    go f = \case
      [] -> []
      [_] -> [monicMod f]
      gs ->
        let (left, right) = splitAt (length gs `div` 2) gs
            w0 = monic (foldl' (S.*) S.one right)
            u0 = Uni.scale (toFp (Uni.leadingCoefficient f)) (foldl' (S.*) S.one left)
            (s0, t0) = extendedGcdF u0 w0
            (u, w) = liftPair f (fromUF u0) (fromUF w0) (fromUF s0) (fromUF t0) p
         in go u left <> go w right
    -- u times the inverse of its leading coefficient modulo m
    monicMod u = modSym m (Uni.scale (inverseMod (Uni.leadingCoefficient u) m) u)
    -- Algorithm 15.10, repeated: from a ≡ u w, s u + t w ≡ 1 (mod k), w
    -- monic, to the same modulo k²; deg u stays deg a − deg w and w monic
    liftPair a u w s t k
      | k >= m = (u, w)
      | otherwise =
          let k2 = k * k
              e = modSym k2 (a S.- u S.* w)
              (q, r) = divModMonic k2 (s S.* e) w
              u' = modSym k2 (u S.+ t S.* e S.+ q S.* u)
              w' = modSym k2 (w S.+ r)
              b = modSym k2 (s S.* u' S.+ t S.* w' S.- S.one)
              (c, d) = divModMonic k2 (s S.* b) w'
              s' = modSym k2 (s S.- d)
              t' = modSym k2 (t S.- t S.* b S.- c S.* u')
           in liftPair a u' w' s' t' k2

-- | Division by a monic polynomial modulo @k@: quotient and remainder,
-- symmetric. One pass over the dividend's coefficients from the top, in
-- place.
divModMonic :: Integer -> Uni Integer -> Uni Integer -> (Uni Integer, Uni Integer)
divModMonic k a b
  | da < n = (S.zero, modSym k a)
  | otherwise = runST $ do
      r <- V.thaw (V.fromList (Uni.coefficients a))
      qs <- forM [da, da - 1 .. n] $ \i -> do
        c <- symmetricMod k <$> MV.read r i
        when (c /= 0) $ forM_ [0 .. n - 1] $ \j ->
          for_ (bs V.!? j) $ \bj -> MV.modify r (\x -> (x - c * bj) `mod` k) (i - n + j)
        pure c
      rs <- forM [0 .. n - 1] (fmap (symmetricMod k) . MV.read r)
      pure (Uni.fromCoefficients (reverse qs), Uni.fromCoefficients rs)
  where
    n = deg b
    da = deg a
    bs = V.fromList (Uni.coefficients b)

-- | The inverse of @a@ modulo @m@, for @a@ coprime to it.
inverseMod :: Integer -> Integer -> Integer
inverseMod a m = go (a `mod` m) m 1 0 `mod` m
  where
    go r0 r1 s t
      | r1 == 0 = s
      | otherwise = let (q, r2) = r0 `quotRem` r1 in go r1 r2 t (s - q * t)

-- | Zassenhaus' recombination (von zur Gathen & Gerhard Algorithm 15.19,
-- step 8): from monic @hᵢ@ with @f ≡ lc(f) ∏ hᵢ (mod m)@, @m@ past twice
-- 'mignotteBound', the irreducible factors of the primitive squarefree
-- @f@, each primitive with a positive leading coefficient. Subsets are
-- tried by size, a found factor's lifted factors removed; what is left at
-- the end is irreducible.
recombine :: Integer -> Uni Integer -> [Uni Integer] -> [Uni Integer]
recombine m = go 1
  where
    go s f hs
      | deg f == 0 = []
      | 2 * s > length hs = [positive f]
      | otherwise = case firstJust (candidate f) (choose s hs) of
          Just (g, quotient, rest) -> g : go s quotient rest
          Nothing -> go (s + 1) f hs
    candidate f (chosen, rest) = do
      let l = Uni.leadingCoefficient f
          f0 = constantTerm f
          -- the candidate's constant term, from the factors' alone: most
          -- subsets fail here, before any product of polynomials is made.
          -- It must divide l f(0), which says nothing when f(0) is 0, and
          -- a candidate with x in it has constant term 0 then (vzGG
          -- Example 15.4 rules f(0) = 0 out first; applying the test anyway
          -- kept x inside another factor of 240 x + … − 240 x^7)
          c0 = symmetricMod m (foldl' (\acc h -> acc * constantTerm h `mod` m) l chosen)
      guard (f0 == 0 || (c0 /= 0 && (l * f0) `mod` c0 == 0))
      let g = modSym m (foldl' (\acc h -> modSym m (acc S.* h)) (Uni.constant l) chosen)
          g' = positive (primitiveZ g)
      quotient <- divideZ f g'
      Just (g', quotient, rest)
    constantTerm h = fromMaybe 0 (viaNonEmpty head (Uni.coefficients h))
    firstJust k = viaNonEmpty head . mapMaybe k

-- | The ways of choosing @k@ elements, each with what is left, in order.
choose :: Int -> [a] -> [([a], [a])]
choose k xs
  | k == 0 = [([], xs)]
  | otherwise = case xs of
      [] -> []
      y : ys -> [(y : c, r) | (c, r) <- choose (k - 1) ys] <> [(c, y : r) | (c, r) <- choose k ys]

-- | The primitive part over ℤ.
primitiveZ :: Uni Integer -> Uni Integer
primitiveZ f = case foldl' gcd 0 (Uni.coefficients f) of
  0 -> f
  c -> Uni.divideBy c f

-- | With a positive leading coefficient.
positive :: Uni Integer -> Uni Integer
positive f = if Uni.leadingCoefficient f < 0 then Uni.scale (-1) f else f

-- | Exact division over ℤ; 'Nothing' unless the divisor divides.
divideZ :: Uni Integer -> Uni Integer -> Maybe (Uni Integer)
divideZ a b
  | Uni.isZero b = Nothing
  | otherwise = go S.zero a
  where
    n = deg b
    lb = Uni.leadingCoefficient b
    go q r
      | Uni.isZero r = Just q
      | deg r < n = Nothing
      | otherwise = do
          let (c, rest) = Uni.leadingCoefficient r `quotRem` lb
          guard (rest == 0)
          let t = Uni.monomial (fromIntegral (deg r - n)) c
          go (q S.+ t) (r S.- t S.* b)

-- | The irreducible factors over ℤ of a primitive squarefree polynomial of
-- positive degree with a positive leading coefficient, by Zassenhaus'
-- algorithm. The prime is the one of the first three that keep it
-- squarefree and its degree with the fewest modular factors.
factorSquarefreeUni :: Uni Integer -> [Uni Integer]
factorSquarefreeUni f
  | deg f <= 1 = [f]
  | otherwise = case sortOn snd (take 3 [(p, r) | p <- smallPrimes, Just r <- [suitable p]]) of
      [] -> [f]
      (p, r) : _
        | r == 1 -> [f]
        | otherwise -> withPrime p $ \(proxy :: Proxy p) ->
            let gs = map fst (snd (factorFp (toUF f :: UF p)))
                (m, hs) = henselLift proxy (2 * mignotteBound f + 1) f gs
             in recombine m f hs
  where
    -- the number of modular factors, where p keeps f squarefree and its degree
    suitable p
      | Uni.leadingCoefficient f `mod` p == 0 = Nothing
      | otherwise = withPrime p $ \(_ :: Proxy p) ->
          let fp = toUF f :: UF p
           in if deg (gcdF fp (derivativeU fp)) /= 0
                then Nothing
                else -- distinct-degree factorization alone counts them
                  Just (sum [deg g `div` d | (g, d) <- distinctDegree (monic fp)])

-- | The complete factorization of a univariate integer polynomial: the
-- content, signed so that the factors' leading coefficients are positive,
-- and the irreducible primitive factors with their multiplicities.
--
-- >>> map (\(g, k) -> (Uni.coefficients g, k)) (snd (factorUni (Uni.fromCoefficients [-1, 0, 0, 0, 1])))
-- [([-1,1],1),([1,1],1),([1,0,1],1)]
factorUni :: Uni Integer -> (Integer, [(Uni Integer, Word)])
factorUni f =
  let (u, fs) = factorInteger (Multi.fromTerms [([((), fromIntegral i)], c) | (i, c) <- zip [0 :: Int ..] (Uni.coefficients f)] :: Multi () Lex Integer)
   in (u, sortOn (\(g, _) -> (deg g, Uni.coefficients g)) [(toUni () g, k) | (g, k) <- fs])

-- | A polynomial in one variable as its dense coefficients.
toUni :: (Eq v) => v -> Multi v ord Integer -> Uni Integer
toUni v p = Uni.fromCoefficients (go 0 [(sum [e | (w, e) <- es, w == v], c) | (es, c) <- Multi.toTerms p])
  where
    go :: Word -> [(Word, Integer)] -> [Integer]
    go _ [] = []
    go i ts@((e, c) : rest)
      | i == e = c : go (i + 1) rest
      | e < i = go i rest
      | otherwise = 0 : go (i + 1) ts

-- | 'toUni''s inverse, laid out as the given polynomial.
fromUni :: (Ord v, MonomialOrder ord) => Multi v ord Integer -> v -> Uni Integer -> Multi v ord Integer
fromUni layout v u =
  Multi.withVars (Multi.multiVars layout) (Multi.fromTerms [([(v, i)], c) | (i, c) <- zip [0 ..] (Uni.coefficients u)])

-- | The complete factorization over ℤ: a constant @u@ and the irreducible
-- factors, each normal ('UnitNormal'), with their multiplicities, such that
-- @p = u ∏ fᵢ^kᵢ@. A factor in several variables past 'kroneckerLimit' is
-- returned squarefree but perhaps not irreducible. @(0, [])@ for zero.
factorInteger :: (Ord v, MonomialOrder ord) => Multi v ord Integer -> (Integer, [(Multi v ord Integer, Word)])
factorInteger p
  | Multi.isZero p = (0, [])
  | otherwise =
      let fs = merge [(normal g, k) | (f, k) <- snd (squarefree p), g <- irreducibles (primitiveMulti f)]
       in (unitOf p fs, fs)
  where
    irreducibles f = case Multi.occurring f of
      [] -> []
      [v] -> map (fromUni f v) (factorSquarefreeUni (positive (toUni v f)))
      _ -> factorMultivariate f
    -- equal factors from different squarefree factors, as one
    merge = \case
      [] -> []
      (g, k) : rest -> let (same, other) = partition ((== g) . fst) rest in (g, k + sum (map snd same)) : merge other

-- | The primitive part over ℤ of a multivariate polynomial.
primitiveMulti :: Multi v ord Integer -> Multi v ord Integer
primitiveMulti f = case foldl' gcd 0 (Multi.coefficients f) of
  0 -> f
  c -> Multi.mapCoefficients (`div` c) f

-- | The bound on the univariate degree, plus one, of a Kronecker image:
-- @∏ (deg_vᵢ f + 1)@ at most 2^8. The image is factored before the
-- recombination's budget can be checked, and at degree 420,
-- @Factor[x^20 - y^20]@'s, that alone ran past a minute. Past it a factor in several variables is
-- kept whole; within it, at most 2^14 sub-multisets of the image's factors
-- are recombined.
kroneckerLimit :: Integer
kroneckerLimit = 2 ^ (8 :: Int)

-- | The irreducible factors of a primitive squarefree polynomial in several
-- variables, by Kronecker substitution (von zur Gathen & Gerhard Exercise
-- 16.16): @vᵢ ↦ t^(∏_{j<i} Dⱼ)@ with @Dⱼ = deg_vⱼ f + 1@ is a ring
-- homomorphism, injective on polynomials of degree below @Dⱼ@ in each
-- @vⱼ@, so a factor's image is a product of the image's irreducible
-- factors, and is recovered from it. Each product, fewest factors first,
-- is mapped back and kept if it divides. Past 'kroneckerLimit', or with
-- more than 2^14 sub-multisets of the image's factors, the polynomial is
-- returned whole.
-- Linear in a variable and primitive in it, it is irreducible as it is.
-- Homogeneous, it is factored by dehomogenizing, which needs no budget.
factorMultivariate :: (Ord v, MonomialOrder ord) => Multi v ord Integer -> [Multi v ord Integer]
factorMultivariate f
  | any linearPrimitive vs = [f]
  | Just factors <- homogeneous f = factors
  | product (map toInteger sizes) > kroneckerLimit = [f]
  | not (withinRecombination images) = [f]
  | otherwise = kronecker preimage f images
  where
    vs = Multi.occurring f
    sizes = [fromMaybe 0 (Multi.degreeIn v f) + 1 | v <- vs]
    weights = scanl (*) 1 sizes
    linearPrimitive v =
      Multi.degreeIn v f == Just 1 && isJust (Multi.constantValue (fst (contentAndPrimitivePartIn v f)))
    image = foldl' (S.+) S.zero [Uni.monomial (sum [e * w | (u, e) <- es, (v, w) <- zip vs weights, u == v]) c | (es, c) <- Multi.toTerms f]
    images = [(g, fromIntegral k) | (g, k) <- snd (factorUni image)]
    -- the polynomial whose image this is, digit by digit
    preimage u =
      Multi.withVars (Multi.multiVars f) . Multi.fromTerms $
        [ ([(v, (e `div` w) `mod` d) | (v, w, d) <- zip3 vs weights sizes], c)
        | (e, c) <- zip [0 :: Word ..] (Uni.coefficients u),
          c /= 0
        ]

-- | The irreducible factors of a homogeneous primitive squarefree
-- polynomial in several variables; 'Nothing' unless it is homogeneous.
-- With @v@ its last variable, @f ↦ f(…, v = 1)@ maps the factors of @f@ not
-- divisible by @v@ one to one onto the factors of the image, and each
-- factor @h@ of the image back to @v^(deg h) h(…/v)@: the image is factored
-- in one variable fewer, and its factors made homogeneous again, with the
-- power of @v@ the image lost.
homogeneous :: forall v ord. (Ord v, MonomialOrder ord) => Multi v ord Integer -> Maybe [Multi v ord Integer]
homogeneous f = do
  let total es = sum (map snd es)
      degrees = [total es | (es, _) <- Multi.toTerms f]
  top <- viaNonEmpty head degrees
  guard (all (== top) degrees)
  v <- viaNonEmpty last (Multi.occurring f)
  let image = Multi.withVars (Multi.multiVars f) (Multi.fromTerms [([(w, e) | (w, e) <- es, w /= v], c) | (es, c) <- Multi.toTerms f]) :: Multi v ord Integer
      lost = top - foldl' max 0 [total es | (es, _) <- Multi.toTerms image]
      restore h =
        let d = foldl' max 0 [total es | (es, _) <- Multi.toTerms h]
         in Multi.withVars (Multi.multiVars f) (Multi.fromTerms [((v, d - total es) : es, c) | (es, c) <- Multi.toTerms h])
      variable = Multi.withVars (Multi.multiVars f) (Multi.fromTerms [([(v, 1)], 1)]) :: Multi v ord Integer
  Just (replicate (fromIntegral lost) variable <> [restore h | (h, k) <- snd (factorInteger image), _ <- [1 .. k]])

-- | The complete factorization over ℚ: the rational constant, and the
-- irreducible factors, primitive over ℤ and normal, with their
-- multiplicities.
factorRational :: (Ord v, MonomialOrder ord) => Multi v ord Q -> (Q, [(Multi v ord Q, Word)])
factorRational p =
  let (d, pz) = clearDenominators p
      (u, fs) = factorInteger pz
   in (fromInteger u / fromInteger d, [(Multi.mapCoefficients fromInteger f, k) | (f, k) <- fs])
