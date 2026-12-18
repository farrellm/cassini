-- | The polynomial substrate: §7.3's @Algebra@, @Poly@, @Poly.Multi@ and
-- @Poly.Factor@ rows, resultants, and the worked examples of
-- @references/papers/textbooks/geddes_czapor_labahn1992_*.pdf@ ch. 7–8 and
-- @references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf@ ch. 14–15
-- as unit tests (DESIGN.md §5, §10 milestones 2a and 2b).
module Test.Cassini.Poly (tests) where

import Cassini.Algebra.Class (UnitNormal (..))
import Cassini.Algebra.Modular (Fp, residue, toFp)
import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr)
import Cassini.Poly.Convert (fromPolynomial, toPolynomial, variables)
import Cassini.Poly.Factor (distinctDegree, equalDegree, factorFp, factorModularMulti, factorRational, factorUni, henselLift, recombine, squarefree, squarefreeFp, squarefreeRational)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.GCD (Rung (..), gcdRational, gcdUni, gcdWith, prsEuclidean, prsPrimitive, prsSubresultant, rungs)
import Cassini.Poly.Multi (GRevLex, Lex, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Multi.Internal (Monomial (..), MonomialOrder (..))
import Cassini.Poly.Resultant (discriminantIn, prsAndResultant, resultant, resultantIn, resultantLarge, resultantReducing)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Data.Euclidean qualified as E
import Data.Map.Strict qualified as Map
import Data.Ratio ((%))
import Data.Semiring (Ring)
import Data.Semiring qualified as S
import Data.Vector.Unboxed qualified as U
import Test.Kernel (eval, ff, parseInfix, std)
import Test.QuickCheck (Gen, Property, chooseInt, chooseInteger, conjoin, counterexample, cover, elements, forAll, oneof, property, shuffle, sublistOf, suchThat, vectorOf, (.&&.), (===), (==>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

-- | A polynomial over ℚ in generalized variables, as the builtins use.
type P = Multi Expr Lex Q

tests :: TestTree
tests =
  testGroup
    "Poly"
    [ testGroup
        "Algebra (§7.3)"
        [ ringLaws "Integer" (chooseInteger (-20, 20)),
          ringLaws "Q" genRational,
          ringLaws "Uni Integer" (genUni (chooseInteger (-5, 5))),
          ringLaws "Uni Q" (genUni genRational),
          ringLaws "Multi" genMulti,
          ringLaws "Fp 7" (genFp @7),
          ringLaws "Uni (Fp 2)" (genUni (genFp @2)),
          ringLaws "Frac" genFrac,
          unitLaws "Integer" (chooseInteger (-20, 20)),
          unitLaws "Q" genRational,
          unitLaws "Uni Integer" (genUni (chooseInteger (-5, 5))),
          unitLaws "Multi" genMulti,
          unitLaws "Fp 7" (genFp @7),
          unitLaws "Uni (Fp 3)" (genUni (genFp @3)),
          unitLaws "Frac" genFrac,
          testProperty "Multi: evaluating at a point is a ring homomorphism" $
            forAll ((,,) <$> genPoint <*> genMulti <*> genMulti) $ \(pt, p, q) ->
              Multi.evaluate pt (p S.+ q) === Multi.evaluate pt p S.+ Multi.evaluate pt q
                .&&. Multi.evaluate pt (p S.* q) === Multi.evaluate pt p S.* Multi.evaluate pt q,
          testProperty "Frac: evaluating at a point agrees with its numerator and denominator" $
            forAll ((,) <$> genPoint <*> genFrac) $ \(pt, a) ->
              let d = Multi.evaluate pt (Frac.denominatorOf a)
               in Frac.evaluate pt a
                    === if d == S.zero then Nothing else Just (Multi.evaluate pt (Frac.numeratorOf a) / d),
          testProperty "Frac: a non-zero element times its inverse is one" $
            forAll genFrac $
              \a -> a /= S.zero ==> fmap (S.* a) (E.divide S.one a) === Just S.one,
          testProperty "Frac: equality is equality as functions, n₁ d₂ = n₂ d₁" $
            forAll genFracPair $ \(a, b) ->
              cover 20 (a == b) "equal" $
                (a == b) === (Frac.numeratorOf a S.* Frac.denominatorOf b == Frac.numeratorOf b S.* Frac.denominatorOf a),
          testProperty "Frac: polynomialLcm is Multi's lcm up to a constant factor" $
            let product3 = S.product <$> vectorOf 3 (genMulti `suchThat` (not . Multi.isZero))
             in forAll ((,,) <$> product3 <*> product3 <*> product3) $ \(g, a, b) ->
                  let (p, q) = (g S.* a, g S.* b)
                      l = Frac.polynomialLcm p q
                      m = E.lcm p q
                   in cover 20 (Multi.termCount p + Multi.termCount q >= 16) "16 terms or more" $
                        counterexample (show (l, m)) $
                          maybe False (/= S.zero) (E.divide l m >>= Multi.constantValue),
          testCase "Frac: one function in two layouts is stored the same" $
            let d = Multi.variable x S.+ Multi.scale 2 (Multi.variable (expr "y"))
                over vs = Frac.fraction S.one (Multi.withVars (Multi.vars (map expr vs)) d)
                (a, b) = (over ["x", "y"], over ["y", "x"])
             in (a == b, Frac.numeratorOf a == Frac.numeratorOf b, Frac.denominatorOf a == Frac.denominatorOf b) @?= (True, True, True),
          testCase "Q's division by zero is total: a = 0 · 0 + a" $
            (E.quotRem (Q (3 % 4)) (Q 0), E.quot (Q (3 % 4)) (Q 0), E.rem (Q (3 % 4)) (Q 0))
              @?= ((Q 0, Q (3 % 4)), Q 0, Q (3 % 4))
        ],
      testGroup
        "Geddes et al. ch. 7"
        [ testCase "Example 7.3: the Euclidean PRS of Knuth's pair" $
            map Uni.coefficients (drop 2 (prsEuclidean knuthA knuthB))
              @?= [[-9, 0, 3, 0, -15], [-59535, 30375, 15795], [-1654608338437500, 1254542875143750], [12593338795500743100931141992187500]],
          testCase "Example 7.4: the primitive PRS" $
            map Uni.coefficients (drop 2 (prsPrimitive knuthA knuthB))
              @?= [[3, 0, -1, 0, 5], [-49, 25, 13], [-6150, 4663], [1]],
          -- The book prints R₄ = −9326x + 12300. By its own (7.3)–(7.4),
          -- checked against WL 15.0.1's PolynomialRemainder, R₄ is
          -- 9326x − 12300, whose leading coefficient is the principal
          -- subresultant coefficient WL's Subresultants gives, 9326.
          testCase "Example 7.6: the subresultant PRS (R₄'s sign corrected)" $
            map Uni.coefficients (drop 2 (prsSubresultant knuthA knuthB))
              @?= [[9, 0, -3, 0, 15], [-245, 125, 65], [-12300, 9326], [260708]],
          testCase "Example 7.2: Knuth's pair is coprime, by every rung" $
            [Uni.coefficients (gcdUni r knuthA knuthB) | r <- rungs] @?= replicate 5 [1],
          testCase "Example 7.7: a zero resultant and a common factor" $ do
            let a = Uni.fromCoefficients [-2, -1, 1, 3, 3 :: Integer]
                b = Uni.fromCoefficients [5, 1, -3, 1]
            resultant a b @?= 0
            [Uni.coefficients (gcdUni r a b) | r <- rungs] @?= replicate 5 [1, 1],
          testCase "Example 7.15: GCD over ℤ" $
            [ gcdWith r (poly "x^4 + 25x^3 + 145x^2 - 171x - 360") (poly "x^5 + 14x^4 + 15x^3 - x^2 - 14x - 15")
            | r <- rungs
            ]
              @?= replicate 5 (poly "x^2 + 14x + 15"),
          testCase "Example 7.16: GCD in ℤ[x, y, z]" $
            [gcdWith r example716A example716B | r <- [Primitive, Subresultant, Brown, Zippel]] @?= replicate 4 example716C,
          testCase "Example 7.17: GCD in ℤ[x, y, z], monic" $
            [gcdWith r example717A example717B | r <- [Primitive, Subresultant, Brown, Zippel]] @?= replicate 4 example716C,
          -- the modular image's division test once took the contents' GCD
          -- against the primitive parts, and never passed when that GCD had
          -- positive degree in the last variable
          testCase "the modular rungs, with a content of positive degree in the last variable" $
            let c = poly "-1 - 3x^2"
                a = poly "-2 + 3y^2"
                p = a S.* c
                q = poly "x z" S.* a S.* c
             in [gcdWith r p q | r <- rungs] @?= replicate 5 (gcdWith Subresultant p p)
        ],
      testGroup
        "Poly (§7.3)"
        [ testProperty "the one-pass pseudo-remainder is the textbook loop's, over ℤ and over ℚ[x, y, z]" $
            forAll ((,) <$> genSparseUni (chooseInteger (-4, 4)) <*> genSparseUni (chooseInteger (-4, 4))) samePrem
              .&&. forAll ((,) <$> genSparseUni genMulti <*> genSparseUni genMulti) samePrem,
          testProperty "the resultant read off the subresultant PRS is the resultant, over ℤ and over ℚ[x, y, z]" $
            forAll ((,) <$> genSparseUni (chooseInteger (-4, 4)) <*> genSparseUni (chooseInteger (-4, 4))) sameResultant
              .&&. forAll ((,) <$> genUni genMulti <*> genUni genMulti) sameResultant,
          testProperty "for q ≠ 0, p q / q = p" $
            forAll genMulti $ \p -> forAll genMulti $ \q ->
              not (Multi.isZero q) ==> E.divide (p S.* q) q === Just p,
          testProperty "every rung's GCD divides both operands" $
            forAll genRung $ \r -> forAll genWithCommon $ \(p, q) ->
              let g = gcdWith r p q
               in counterexample (show g) $
                    Multi.isZero g || (isJust (E.divide p g) && isJust (E.divide q g)),
          testProperty "the common factor divides every rung's GCD" $
            forAll genRung $ \r -> forAll genMulti $ \c -> forAll genMulti $ \a -> forAll genMulti $ \b ->
              let g = gcdWith r (a S.* c) (b S.* c)
               in Multi.isZero g || isJust (E.divide g c),
          testProperty "gcd · lcm is an associate of p q" $
            forAll genRung $ \r -> forAll genWithCommon $ \(p, q) ->
              associates (gcdWith r p q S.* E.lcm p q) (p S.* q),
          testProperty "the rungs agree: one normal GCD" $
            forAll genWithCommon $ \(p, q) ->
              let gs = [gcdWith r p q | r <- rungs]
               in counterexample (show gs) $ all (== gcdWith Subresultant p q) gs,
          testProperty "the GCD over ℚ computed over ℤ is the GCD over ℚ" $
            forAll genRung $ \r -> forAll genWithCommon $ \(p, q) ->
              let p' = Multi.scale (1 / 3) p
               in gcdRational r p' q === gcdWith r p' q,
          testProperty "the rungs agree with poly's own GCD over ℤ" $
            forAll (genUni (chooseInteger (-4, 4))) $ \a -> forAll (genUni (chooseInteger (-4, 4))) $ \b -> forAll (genUni (chooseInteger (-4, 4))) $ \c ->
              let p = a S.* c
                  q = b S.* c
               in [gcdUni r p q | r <- rungs] === replicate 5 (normal (E.gcd p q))
        ],
      testGroup
        "Poly.Multi (§7.3)"
        [ testProperty "degrevlex is total degree, then the smaller last differing exponent the greater" $
            forAll (chooseInt (0, 5)) $ \n -> forAll (vectorOf n (chooseInt (0, 3))) $ \a -> forAll (vectorOf n (chooseInt (0, 3))) $ \b ->
              let m = Monomial @GRevLex . U.fromList . map fromIntegral
               in compareMonomial (m a) (m b) === (compare (sum a) (sum b) <> compare (reverse b) (reverse a)),
          testProperty "operations agree with the same operations after explicit alignment" $
            forAll genMulti $ \p -> forAll genMulti $ \q ->
              let (layout, _, _) = Multi.align p q
                  p' = Multi.withVars layout p
                  q' = Multi.withVars layout q
               in (p S.+ q === p' S.+ q')
                    .&&. (p S.* q === p' S.* q')
                    .&&. (Multi.varList (Multi.multiVars (p S.+ q)) === Multi.varList layout),
          testProperty "p + q = q + p and p q = q p across layouts" $
            forAll genMulti $ \p -> forAll genMulti $ \q ->
              (p S.+ q === q S.+ p) .&&. (p S.* q === q S.* p),
          testProperty "the left operand's variable order survives" $
            forAll genMulti $ \p -> forAll genMulti $ \q ->
              let left = Multi.varList (Multi.multiVars p)
               in take (length left) (Multi.varList (Multi.multiVars (p S.* q))) === left,
          testProperty "the recursive view round-trips" $
            forAll genMulti $ \p -> forAll (elements pool) $ \v ->
              Multi.fromRecursive v (Multi.asRecursive v p) === p,
          testProperty "fromPolynomial (toPolynomial vs e) round-trips for vs containing e's variables" $
            forAll genMulti $ \p -> forAll (sublistOf [w]) $ \extra -> forAll (shuffle (pool <> extra)) $ \vs ->
              let e = fst (eval std (fromPolynomial p))
                  back = toPolynomial @Lex (Multi.vars vs) e
               in counterexample (toString (ff e)) $
                    (back === Just p) .&&. (fmap (ff . fst . eval std . fromPolynomial) back === Just (ff e)),
          testCase "variables are in canonical order, from the expansion" $
            Multi.varList (variables (expr "Sin[x]^2 + y (x + 1)")) @?= map expr ["Sin[x]", "x", "y"]
        ],
      testGroup
        "squarefree decomposition (§5.5 step 1)"
        [ testProperty "the factors multiply back to the input" $
            forAll genMulti $ \p ->
              let (u, fs) = squarefree p
               in Multi.constant u S.* foldl' (S.*) S.one [f S.^ k | (f, k) <- fs] === p,
          testProperty "each factor is squarefree, and the factors are pairwise coprime" $
            forAll genSquares $ \p ->
              let fs = map fst (snd (squarefree p))
               in property $
                    all (\f -> all (\v -> freeOfIn v (gcdWith Subresultant f (Multi.derivative v f))) (Multi.occurring f)) fs
                      && and [constantGcd f g | (i, f) <- zip [0 :: Int ..] fs, (j, g) <- zip [0 ..] fs, i < j],
          testProperty "a factor decomposes to multiplicity one, and back" $
            forAll genSquares $ \p ->
              let fs = map fst (snd (squarefree p))
                  again f = let (u, gs) = squarefree f in (all ((== 1) . snd) gs, Multi.constant u S.* foldl' (S.*) S.one (map fst gs))
               in all (\f -> again f == (True, f)) fs,
          testProperty "over ℚ through ℤ, the factors multiply back to the input" $
            forAll genSquares $ \p ->
              let p' = Multi.scale (2 / 5) p
                  (u, fs) = squarefreeRational p'
               in Multi.constant u S.* foldl' (S.*) S.one [f S.^ k | (f, k) <- fs] === p',
          testCase "Yun's example: (x − 1)² (x³ + 2x² + 2x + 1)" $
            snd (squarefree (poly "x^5 - x^3 - x^2 + 1")) @?= [(poly "x^3 + 2x^2 + 2x + 1", 1), (poly "x - 1", 2)]
        ],
      testGroup
        "factorization (§5.5 steps 2–4)"
        [ testCase "von zur Gathen & Gerhard Example 14.5: distinct-degree factorization over 𝔽₃" $
            [(coefficientsFp g, d) | (g, d) <- distinctDegree (fp @3 [0, -1, -1, -1, 0, 1, -1, 1, 1])]
              @?= [([0, 1], 1), ([2, 1, 0, 1, 1], 2), ([1, 2, 0, 1], 3)],
          testCase "von zur Gathen & Gerhard Example 14.5 (continued): equal-degree splitting" $
            sort (map coefficientsFp (equalDegree 1 2 (fp @3 [-1, 1, 0, 1, 1]))) @?= [[1, 0, 1], [2, 1, 1]],
          testCase "von zur Gathen & Gerhard Example 15.4: recombination of four linear factors modulo 6473" $
            sort (map Uni.coefficients (recombine 6473 (Uni.fromCoefficients [4, 5, 15, 5, 6]) [Uni.fromCoefficients [-819, 1], Uni.fromCoefficients [605, 1], Uni.fromCoefficients [2632, 1], Uni.fromCoefficients [2977, 1]]))
              @?= [[1, 1, 3], [4, 1, 2]],
          testCase "von zur Gathen & Gerhard Example 15.8: x⁴ − 1 lifted from 𝔽₅ to ℤ/625" $
            let f = Uni.fromCoefficients [-1, 0, 0, 0, 1 :: Integer]
                gs = map fst (snd (factorFp (Uni.mapCoefficients toFp f :: Uni (Fp 5))))
                (m, hs) = henselLift (Proxy @5) 625 f gs
             in (m, sort (map Uni.coefficients hs)) @?= (625, [[-182, 1], [-1, 1], [1, 1], [182, 1]]),
          testCase "Geddes et al. Example 8.16: x¹⁶ + 11x⁴ + 121 is irreducible" $
            snd (factorUni (Uni.fromCoefficients ([121, 0, 0, 0, 11] <> replicate 11 0 <> [1]))) @?= [(Uni.fromCoefficients ([121, 0, 0, 0, 11] <> replicate 11 0 <> [1]), 1)],
          testCase "x³⁰ − 1 is the product of its eight cyclotomic factors" $
            length (snd (factorUni (Uni.fromCoefficients ([-1] <> replicate 29 0 <> [1])))) @?= 8,
          -- recombination tests a candidate's value at 2 against the
          -- input's before dividing; a factor vanishing there is kept
          testCase "x − 2 survives recombination's test at 2" $
            let f = foldl' (S.*) S.one (map Uni.fromCoefficients [[-2, 1], [1, 0, 1], [-2, 0, 0, 0, 1 :: Integer]])
             in map (first Uni.coefficients) (snd (factorUni f)) @?= [([-2, 1], 1), ([1, 0, 1], 1), ([-2, 0, 0, 0, 1], 1)],
          testCase "the Swinnerton-Dyer polynomial of 2, 3 and 5 is irreducible" $
            length (snd (factorUni (Uni.fromCoefficients [576, 0, -960, 0, 352, 0, -40, 0, 1]))) @?= 1,
          testProperty "over 𝔽ₚ, the factors multiply back, and each factors as itself" $
            forAll (genUni (genFp @2)) (factorsFp @2)
              .&&. forAll (genUni (genFp @3)) (factorsFp @3)
              .&&. forAll (genProductFp @101) (factorsFp @101),
          testProperty "over 𝔽₃, the squarefree factors multiply back to the monic input" $
            forAll (genProductFp @3) $ \f ->
              not (Uni.isZero f) ==> foldl' (S.*) S.one [g S.^ k | (g, k) <- squarefreeFp f] === normal f,
          testProperty "over ℤ[x], the factors multiply back, and each factors as itself" $
            forAll genProductZ $ \f ->
              let (u, gs) = factorUni f
               in (Uni.constant u S.* foldl' (S.*) S.one [g S.^ k | (g, k) <- gs] === f)
                    .&&. conjoin [factorUni g === (1, [(g, 1)]) | (g, _) <- gs],
          testProperty "over ℚ in several variables, the factors multiply back, and each factors as itself" $
            forAll genSquares $ \p ->
              let (u, gs) = factorRational p
               in (Multi.constant u S.* foldl' (S.*) S.one [g S.^ k | (g, k) <- gs] === p)
                    .&&. conjoin [factorRational g === (1, [(g, 1)]) | (g, _) <- gs],
          testProperty "modulo 3 in several variables, the factors multiply back" $
            forAll genSquares $ \p ->
              let pz = Multi.mapCoefficients (\(Q c) -> numerator c) p
                  reduce = Multi.mapCoefficients (`mod` 3)
               in case factorModularMulti 3 pz of
                    Nothing -> property True
                    Just (u, gs) -> reduce (Multi.constant u S.* foldl' (S.*) S.one [g S.^ k | (g, k) <- gs]) === reduce pz
        ],
      testGroup
        "resultants"
        [ testProperty "the resultant vanishes exactly on a common factor" $
            forAll (genUni genRational) $ \a -> forAll (genUni genRational) $ \b ->
              (maybe False (> 0) (Uni.degree a) && maybe False (> 0) (Uni.degree b)) ==>
                (resultant a b == 0) === (Uni.degree (gcdUni Subresultant a b) /= Just 0),
          testProperty "reducing by repeated squaring is the subresultant algorithm's resultant" $
            -- b's leading coefficient in x a rational, and a with a power of
            -- x high enough for the squaring to run; past 10 the reference,
            -- dense over ℚ[y, z], grows its coefficients: at 20, the nightly
            -- run's 1000 cases took 12 s to over 100 s
            forAll genMulti $ \a0 -> forAll genMulti $ \b0 -> forAll ((,,) <$> chooseInteger (0, 10) <*> genRational <*> genRational) $ \(k, c, q) ->
              let a = a0 S.+ Multi.scale c (Multi.variable x S.^ k)
                  b = b0 S.+ Multi.scale q (Multi.variable x S.^ (1 + toInteger (fromMaybe 0 (Multi.degreeIn x b0))))
               in q /= 0 ==> resultantReducing (const True) x a b === Just (resultantIn x a b),
          testProperty "the sparse Euclidean resultant over ℚ[x] is the subresultant algorithm's" $
            -- dense never, so every step is the sparse one
            forAll genSparseX $ \a -> forAll genSparseX $ \b ->
              resultantLarge (const True) (const False) (const False) x a b === Just (resultantIn x a b),
          testProperty "the sparse Euclidean resultant, where it answers, is the subresultant algorithm's" $
            -- coefficients in y and z, so a leading coefficient that is not
            -- a constant can stop it
            forAll ((S.+) <$> genMulti <*> genSparseX) $ \a -> forAll ((S.+) <$> genMulti <*> genSparseX) $ \b ->
              let r = resultantLarge (const True) (const False) (const False) x a b
               in cover 30 (isJust r) "answered" (maybe (property True) (=== resultantIn x a b) r),
          testCase "Resultant[x y - 1, x^2 + y^2 - 4, y] eliminates y" $
            resultantIn (expr "y") (poly "x y - 1") (poly "x^2 + y^2 - 4") @?= poly "x^4 - 4x^2 + 1",
          testCase "the discriminant of a x^2 + b x + c" $
            discriminantIn (expr "x") (poly "a x^2 + b x + c") @?= Just (poly "b^2 - 4 a c"),
          testCase "the discriminant of a cubic" $
            discriminantIn (expr "x") (poly "x^3 + p x + q") @?= Just (poly "-4p^3 - 27q^2")
        ]
    ]

-- * Laws

ringLaws :: (Eq a, Show a, Ring a) => String -> Gen a -> TestTree
ringLaws name g =
  testGroup
    name
    [ testProperty "+ is associative and commutative, with identity 0" $
        forAll g $ \a -> forAll g $ \b -> forAll g $ \c ->
          ((a S.+ b) S.+ c === a S.+ (b S.+ c)) .&&. (a S.+ b === b S.+ a) .&&. (a S.+ S.zero === a),
      testProperty "* is associative and commutative, with identity 1" $
        forAll g $ \a -> forAll g $ \b -> forAll g $ \c ->
          ((a S.* b) S.* c === a S.* (b S.* c)) .&&. (a S.* b === b S.* a) .&&. (a S.* S.one === a),
      testProperty "* distributes over +, and 0 annihilates" $
        forAll g $ \a -> forAll g $ \b -> forAll g $ \c ->
          (a S.* (b S.+ c) === (a S.* b) S.+ (a S.* c)) .&&. (a S.* S.zero === S.zero),
      testProperty "negation is the additive inverse" $
        forAll g $
          \a -> a S.+ S.negate a === S.zero
    ]

unitLaws :: (Eq a, Show a, UnitNormal a) => String -> Gen a -> TestTree
unitLaws name g =
  testProperty (name <> ": unit x · normal x = x, unit x is a unit, normal is idempotent") $
    forAll g $ \a ->
      (unit a S.* normal a === a)
        .&&. property (isJust (E.divide S.one (unit a)))
        .&&. (normal (normal a) === normal a)
        .&&. (normal (S.negate a) === normal a)

-- | Associates: each divides the other.
associates :: P -> P -> Property
associates a b = counterexample (show (a, b)) (isJust (E.divide a b) && isJust (E.divide b a) || (Multi.isZero a && Multi.isZero b))

-- | Of degree zero in the variable: a repeated factor of @f@ in @v@ would
-- divide @gcd(f, ∂f/∂v)@ with positive degree in @v@; a factor free of @v@
-- divides it harmlessly.
freeOfIn :: Expr -> P -> Bool
freeOfIn v g = Multi.degreeIn v g == Just 0

constantGcd :: P -> P -> Bool
constantGcd f g = isJust (Multi.constantValue (gcdWith Subresultant f g))

-- * Generators

genRational :: Gen Q
genRational = fmap Q ((%) <$> chooseInteger (-6, 6) <*> chooseInteger (1, 4))

genUni :: (Eq a, S.Semiring a) => Gen a -> Gen (Uni a)
genUni g = do
  k <- chooseInt (0, 4)
  Uni.fromCoefficients <$> vectorOf k g

-- | A univariate polynomial of degree up to 11, about half its
-- coefficients zero, so that a pseudo-remainder meets degree gaps and
-- leading coefficients that vanish part way.
genSparseUni :: (Eq a, S.Semiring a) => Gen a -> Gen (Uni a)
genSparseUni g = do
  k <- chooseInt (0, 12)
  Uni.fromCoefficients <$> vectorOf k (oneof [pure S.zero, g])

sameResultant :: (Eq a, UnitNormal a, Show a) => (Uni a, Uni a) -> Property
sameResultant (a, b) = prsAndResultant a b === (prsSubresultant a b, resultant a b)

samePrem :: (Eq a, S.Ring a, Show a) => (Uni a, Uni a) -> Property
samePrem (a, b) = Uni.pseudoRemainder a b === snd (Uni.pseudoQuotRem a b)

-- | The variables the generated polynomials are in, and one more.
pool :: [Expr]
pool = map expr ["x", "y", "z"]

w :: Expr
w = expr "w"

-- | A small polynomial in up to three of 'pool', laid out in a random
-- order: a variable that does not occur can still be in the layout.
-- | A polynomial in x alone with up to four terms of degree up to 40, so that
-- the sparse reduction meets wide gaps.
genSparseX :: Gen P
genSparseX = do
  k <- chooseInt (0, 4)
  ts <- vectorOf k ((,) <$> chooseInteger (0, 40) <*> genRational)
  pure (foldl' (S.+) S.zero [Multi.scale c (Multi.variable x S.^ e) | (e, c) <- ts])

-- | The variable the resultant laws eliminate.
x :: Expr
x = expr "x"

-- | A rational function, numerator and denominator from 'genMulti'.
genFrac :: Gen (Frac Expr)
genFrac = do
  n <- genMulti
  d <- genMulti `suchThat` (not . Multi.isZero)
  pure (Frac.fraction n d)

-- | Two rational functions: unrelated, or one function built a second time
-- from its numerator and denominator times a common factor, laid out in
-- another order.
genFracPair :: Gen (Frac Expr, Frac Expr)
genFracPair =
  oneof
    [ (,) <$> genFrac <*> genFrac,
      do
        n <- genMulti
        d <- genMulti `suchThat` (not . Multi.isZero)
        k <- genMulti `suchThat` (not . Multi.isZero)
        layout <- Multi.vars <$> shuffle pool
        pure (Frac.fraction n d, Frac.fraction (Multi.withVars layout (n S.* k)) (Multi.withVars layout (d S.* k)))
    ]

-- | Values for some of 'pool', so that a variable the point omits, and is
-- zero at, is common.
genPoint :: Gen (Map Expr Q)
genPoint = do
  vs <- sublistOf pool
  Map.fromList <$> traverse (\v -> (v,) <$> genRational) vs

genMulti :: Gen P
genMulti = do
  layout <- shuffle pool >>= sublistOf
  k <- chooseInt (0, 3)
  ts <- vectorOf k $ do
    es <- traverse (\v -> (v,) . fromInteger <$> chooseInteger (0, 2)) layout
    c <- fromInteger <$> chooseInteger (-3, 3)
    pure (es, c)
  pure (Multi.fromTerms (([(v, 0) | v <- layout], 0) : ts))

-- | Two polynomials with a common factor, most of the time a non-trivial
-- one.
genWithCommon :: Gen (P, P)
genWithCommon = do
  c <- genMulti
  a <- genMulti
  b <- genMulti
  pure (a S.* c, b S.* c)

-- | A polynomial with repeated factors.
genSquares :: Gen P
genSquares = do
  a <- genMulti
  b <- genMulti
  c <- genMulti
  pure (a S.* b S.^ (2 :: Int) S.* c S.^ (3 :: Int))

genRung :: Gen Rung
genRung = elements rungs

genFp :: forall p. (KnownNat p) => Gen (Fp p)
genFp = toFp <$> chooseInteger (0, 200)

-- | A product of two to four small polynomials over 𝔽ₚ.
genProductFp :: forall p. (KnownNat p) => Gen (Uni (Fp p))
genProductFp = do
  k <- chooseInt (2, 4)
  foldl' (S.*) S.one <$> vectorOf k (genUni (genFp @p))

-- | A product of two to four small integer polynomials, some repeated.
genProductZ :: Gen (Uni Integer)
genProductZ = do
  k <- chooseInt (1, 4)
  fs <- vectorOf k (genUni (chooseInteger (-5, 5)))
  r <- chooseInt (1, 2)
  pure (foldl' (S.*) S.one fs S.* foldl' (S.*) S.one (take r fs))

-- | The factorization over 𝔽ₚ multiplies back, its factors are monic, and
-- each factors as itself.
factorsFp :: forall p. (KnownNat p) => Uni (Fp p) -> Property
factorsFp f =
  let (u, gs) = factorFp f
   in (Uni.constant u S.* foldl' (S.*) S.one [g S.^ k | (g, k) <- gs] === f)
        .&&. conjoin [factorFp g === (S.one, [(g, 1)]) | (g, _) <- gs]

-- | A polynomial over 𝔽ₚ from integer coefficients, lowest first.
fp :: forall p. (KnownNat p) => [Integer] -> Uni (Fp p)
fp = Uni.fromCoefficients . map toFp

coefficientsFp :: Uni (Fp p) -> [Integer]
coefficientsFp = map residue . Uni.coefficients

-- * Fixtures

expr :: Text -> Expr
expr = fst . eval std . parseInfix

-- | A polynomial written infix, in its own variables; zero if it is not
-- one, which no expected value here is.
poly :: Text -> P
poly t =
  let e = expr t
   in fromMaybe S.zero (toPolynomial (variables e) e)

knuthA, knuthB :: Uni Integer
knuthA = Uni.fromCoefficients [-5, 2, 8, -3, -3, 0, 1, 0, 1]
knuthB = Uni.fromCoefficients [21, -9, -4, 0, 5, 0, 3]

example716A, example716B, example716C, example717A, example717B :: P
example716A = poly "9x^5 + 2x^4 y z - 189x^3 y^3 z + 117x^3 y z^2 + 3x^3 - 42x^2 y^4 z^2 + 26x^2 y^2 z^3 + 18x^2 - 63x y^3 z + 39x y z^2 + 4x y z + 6"
example716B = poly "6x^6 - 126x^4 y^3 z + 78x^4 y z^2 + x^4 y + x^4 z + 13x^3 - 21x^2 y^4 z - 21x^2 y^3 z^2 + 13x^2 y^2 z^2 + 13x^2 y z^3 - 21x y^3 z + 13x y z^2 + 2x y + 2x z + 2"

-- | Both examples' GCD; WL 15.0.1's PolynomialGCD agrees on 7.16.
example716C = poly "x^3 + 13x y z^2 - 21x y^3 z + 2"

example717A = poly "x^5 + 2y z x^4 + (13y z^2 - 21y^3 z + 3)x^3 + (26y^2 z^3 - 42y^4 z^2 + 2)x^2 + (39y z^2 - 63y^3 z + 4y z)x + 6"

example717B = poly "x^6 + (13y z^2 - 21y^3 z + z + y)x^4 + 3x^3 + (13y z^3 + 13y^2 z^2 - 21y^3 z^2 - 21y^4 z)x^2 + (13y z^2 - 21y^3 z + 2z + 2y)x + 2"
