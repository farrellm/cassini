-- | Gosper's algorithm: §7.3's @Summation@ row, and the worked examples of
-- @references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf@ ch. 5
-- as unit tests (DESIGN.md §6.3, §10 milestone 3a).
--
-- A summand @t(n)@ is given by its ratio @r(n) = t(n+1)/t(n)@, and an answer
-- is @y(n)@ with @z(n) = y(n) t(n)@. The row's law, @z(n+1) − z(n) ≡ t(n)@,
-- is @t(n) (r(n) y(n+1) − y(n) − 1) = 0@, so it is checked as (5.2.2),
-- @r(n) y(n+1) − y(n) = 1@, an identity of rational functions over the
-- coefficient field, exactly.
module Test.Cassini.Summation (tests) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr)
import Cassini.Poly.Convert (toPolynomial, variables)
import Cassini.Poly.Dispersion qualified as Dispersion
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi (Lex, Multi)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Summation.Field (SummationField (..), evaluationPoints, shiftFactorsByGcd)
import Cassini.Summation.Gosper (GosperForm (..), degreeCandidates, gosper, gosperForm, polynomialSolution, solveUpTo)
import Data.Ratio ((%))
import Data.Semiring qualified as S
import Test.Kernel (eval, parseInfix, std)
import Test.QuickCheck (Gen, Property, chooseInt, chooseInteger, counterexample, cover, forAll, oneof, property, vectorOf, (===))
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

-- | ℚ(parameters), the parameters being symbols.
type F = Frac Expr

tests :: TestTree
tests =
  testGroup
    "Summation"
    [ testGroup
        "Summation (§7.3)"
        [ testProperty "a constructed antidifference is found, and satisfies (5.2.2)" $
            findsAntidifference genSummable,
          testProperty "any antidifference found satisfies (5.2.2)" $
            forAll genRatio $ \(num, den) -> case gosper num den of
              Nothing -> cover 10 True "not summable" (property True)
              Just y -> cover 5 True "summable" (satisfies (num, den) y),
          testProperty "over ℚ(a): a constructed antidifference is found, and satisfies (5.2.2)" $
            findsAntidifference genSummableParametric,
          testCase "a zero ratio has no answer" $
            gosper (uq [] :: Uni Q) (uq [1]) @?= Nothing
        ],
      testGroup
        "Petkovšek, Wilf and Zeilberger ch. 5"
        [ testCase "Example 5.2.1: Σ (4k + 1) k!/(2k + 1)!, its factorization and y = −2(2n + 1)/(4n + 1)" $ do
            let r = ratioQ "n" "4n + 5" "2 (4n + 1) (2n + 3)"
            uncurry gosperForm r @?= GosperForm (uq [1 % 4]) (uq [3 % 2, 1]) (uq [1 % 4, 1])
            answer r (ratioQ "n" "-2 (2n + 1)" "4n + 1"),
          testCase "Example 5.3.2: r = (n + 3)/(n (n + 1)) gives a = 1, b = n, c = (n + 1)(n + 2)" $
            uncurry gosperForm (ratioQ "n" "n + 3" "n (n + 1)") @?= GosperForm (uq [1]) (uq [0, 1]) (uq [2, 3, 1]),
          testCase "Example 5.4.1: Σ 1/(k (k + 1)), Case 2 with candidates 0 and 1" $ do
            let r = ratioQ "n" "n" "n + 2"
                form = uncurry gosperForm r
            form @?= GosperForm (uq [0, 1]) (uq [2, 1]) (uq [1])
            degreeCandidates form @?= [0, 1]
            -- x(n) = Cn − 1 with C = 0, so y = b(n − 1) x(n)/c(n) = −(n + 1)
            answer r (ratioQ "n" "-(n + 1)" "1"),
          testCase "Example 5.5.1: Σ k! has no hypergeometric antidifference" $ do
            let r = ratioQ "n" "n + 1" "1"
            degreeCandidates (uncurry gosperForm r) @?= []
            uncurry gosper r @?= Nothing,
          testCase "Example 5.5.2: Σ k k! has z = n!, y = 1/n" $ do
            let r = ratioQ "n" "(n + 1)^2" "n"
            uncurry gosperForm r @?= GosperForm (uq [1, 1]) (uq [1]) (uq [0, 1])
            answer r (ratioQ "n" "1" "n"),
          testCase "§5.5 Out[4]: Σ Binomial[n, k] over ℚ(n) has none" $ do
            let r = ratioF "k" "n - k" "k + 1"
            -- 'poly' reads a failed conversion as zero, for which 'gosper' is
            -- also 'Nothing': rule that out, so the case cannot pass vacuously
            assertBool "the ratio is non-zero" (not (Uni.isZero (fst r) || Uni.isZero (snd r)))
            uncurry gosper r @?= Nothing,
          testCase "§5.5 Out[6]: Σ (−1)^k Binomial[n, k] over ℚ(n), y = −k/n" $
            answer (ratioF "k" "k - n" "k + 1") (ratioF "k" "-k" "n"),
          testCase "§5.5 Out[7]: AMM problem 10229 over ℚ(m), y = −2 (j − 1)(j − m − 1/2)(j + m)/(m (2m + 1))" $
            answer
              (ratioF "j" "(m - j + 1) (1/2 - m - j)" "(1/2 - m + j) (m + j + 1)")
              (ratioF "j" "-2 (j - 1) (j - m - 1/2) (j + m)" "m (2m + 1)"),
          testCase "§5.5 Out[8]–Out[11]: Binomial[2n, n]/4^n summed s times, y = 2n/(2s + 1)" $
            for_ [0 .. 3 :: Integer] $ \s ->
              answer
                (ratioQ "n" ("2n + " <> show (2 * s + 1)) "2n + 2")
                (ratioQ "n" "2n" (show (2 * s + 1))),
          testCase "§5.5 Out[14]: the induction step over ℚ(s), y = 2n/(2s + 1)" $
            answer (ratioF "n" "2n + 2s + 1" "2n + 2") (ratioF "n" "2n" "2s + 1"),
          testCase "§5.5 Out[17]: Gosper's sum over ℚ(b, c, d, e), y = (b n^2 + c n + e)/(d − e)" $
            answer
              (ratioF "n" "b n^2 + c n + d" "b (n + 1)^2 + c (n + 1) + e")
              (ratioF "n" "b n^2 + c n + e" "d - e"),
          testCase "§5.5: Maple's Σ 4^k/Binomial[2k, k], y = (2n − 1)/3" $
            answer (ratioQ "n" "2n + 2" "2n + 1") (ratioQ "n" "2n - 1" "3"),
          testCase "§5.5: Giambruno and Regev's sum over ℚ(n) is Gosper-summable" $ do
            let p i = "(n^3 - 2 " <> i <> " n^2 - 3 n^2 + " <> i <> "^2 n + " <> i <> " n - 4 n + " <> i <> "^2 + 5 " <> i <> " + 6)"
                r =
                  ratioF
                    "i"
                    ("-(n - i - 5) " <> p "(i + 1)" <> " (2n - i - 3) (i + 2) (2n - i - 2)")
                    ("(n - i - 4) " <> p "i" <> " (i + 1) (i + 4) (2n - i - 3)")
            case uncurry gosper r of
              Nothing -> assertFailure "not summable"
              Just y -> assertBool "(5.2.2) fails" (solvesRecurrence r y)
        ],
      testGroup
        "Step 2: the dispersion set"
        [ testProperty "over ℚ, the s_h from the factors are the GCDs' (Step 2.2)" $
            forAll ((,) <$> genRepeated <*> genRepeated) $ \(f, g) ->
              let found@(ss, _, _) = shiftFactors f g
               in cover 20 (not (null ss)) "a shift"
                    . cover 2 (any ((== S.one) . snd) ss) "a shift its predecessors emptied"
                    . cover 5 (any ((> Just 2) . Uni.degree . snd) ss) "an s_h of degree 3 or more"
                    $ found === shiftFactorsByGcd f g,
          testProperty "over ℚ, from the factors, it is the resultant's" $
            forAll ((,) <$> genFactored <*> genFactored) $ \(f, g) ->
              let found = Dispersion.dispersion f g
               in cover 20 (not (null found)) "a shift" (found == Dispersion.resultantShifts Dispersion.integerRoots f g),
          testProperty "over ℚ(a), at two points, it holds the resultant's" $
            forAll ((,) <$> genFactoredF <*> genFactoredF) $ \(f, g) ->
              let found = dispersionSet f g
                  exact = Dispersion.resultantShifts integerRoots f g
               in counterexample (show (found, exact)) $
                    cover 20 (not (null exact)) "a shift" (all (`elem` found) exact),
          -- the first point is a = 2, where the leading coefficients vanish
          testCase "over ℚ(a), a point where a leading coefficient vanishes is skipped" $ do
            let (f, g) = ratioF "n" "(a - 2) n + 1" "(a - 2) (n - 3) + 1"
            assertBool "the ratio is non-zero" (not (Uni.isZero f || Uni.isZero g))
            (dispersionSet f g, Dispersion.resultantShifts integerRoots f g) @?= ([3], [3]),
          -- the points were once on a line, where these vanished at all twenty
          testCase "over ℚ(a, b, c), the points are not on a line" $
            let usable t = length [pt | pt <- evaluationPoints (map expr ["a", "b", "c"]), Frac.evaluate pt (frac t) /= Just 0]
                frac = Frac.fromPolynomial . poly
             in (usable "a - 2 b + c", usable "b - a - 101", usable "c - 2 b + a") @?= (20, 20, 20),
          -- squarefreePart 0 divided by zero
          testCase "the resultant's dispersion set is empty when either polynomial is zero" $
            ( Dispersion.resultantShifts Dispersion.integerRoots S.zero (uq [1, 1]),
              Dispersion.resultantShifts Dispersion.integerRoots (uq [1, 1]) S.zero,
              Uni.squarefreePart (S.zero :: Uni Q)
            )
              @?= ([], [], S.zero),
          -- the resultant has degree 324, and factoring it took 92 s
          localOption (mkTimeout 10_000_000) $
            testCase "nine irreducible quadratics against themselves shifted by 7" $
              let f = S.product [uq [fromInteger (j * j + 3 * j + 1), fromInteger j, 1] | j <- [1 .. 9]]
               in Dispersion.dispersion f (Uni.translate (-7) f) @?= [7]
        ],
      testGroup
        "Step 3: the triangular solve"
        [ testProperty "the candidates ascending give the largest bound's answer" $
            forAll (oneof [genRatio, genWideGap]) $ \(num, den) ->
              let form = gosperForm num den
                  candidates = degreeCandidates form
                  full = viaNonEmpty last candidates >>= solveUpTo form
                  early = case candidates of
                    e : _ : _ -> isJust (solveUpTo form e)
                    _ -> False
               in cover 5 early "solved within the smaller candidate" (polynomialSolution form == full),
          -- a = n² + 1 and b(n − 1) = n² + n + 1 are Case 2b with (B − A)/λ = 1,
          -- so x₁'s pivot vanishes, and L(x) = 0 has no solution of degree 1:
          -- the rows below fix x₁, which is not left free.
          testCase "a vanishing pivot whose unknown the lower rows fix" $
            polynomialSolution (GosperForm (uq [1, 0, 1]) (uq [3, 3, 1]) (uq [1, -5])) @?= Just (uq [5, 1]),
          -- Σ 1/((k + 1)⋯(k + 300)): Case 2b with candidates 0 and 299, and
          -- x = −1/299 a constant: the smaller candidate suffices, 70 μs, where
          -- solving to 299 takes 0.1 s.
          localOption (mkTimeout 10_000_000) $
            testCase "Σ 1/((k + 1)⋯(k + 300)) with a degree bound of 299, y = −(n + 300)/299" $
              answer (uq [1, 1], uq [301, 1]) (uq [-300, -1], uq [299])
        ],
      testCase "translate: p(n + s) by Horner's rule" $
        Uni.translate 2 (uq [1, 0, 1]) @?= uq [5, 4, 1]
    ]

-- * Checks

-- | Every ratio drawn is summable, and the answer satisfies (5.2.2).
findsAntidifference :: (SummationField k, Show k) => Gen (Uni k, Uni k) -> Property
findsAntidifference gen = forAll gen $ \(num, den) -> case gosper num den of
  Nothing -> counterexample "no antidifference found" False
  Just y -> satisfies (num, den) y

-- | The answer is found, satisfies (5.2.2), and is the expected function.
answer :: (SummationField k, Show k) => (Uni k, Uni k) -> (Uni k, Uni k) -> Assertion
answer r expected = case uncurry gosper r of
  Nothing -> assertFailure "not summable"
  Just y -> do
    assertBool "(5.2.2) fails" (solvesRecurrence r y)
    assertBool ("y = " <> show y) (sameFunction y expected)

-- | @r(n) y(n+1) − y(n) = 1@, cleared of denominators.
solvesRecurrence :: (SummationField k) => (Uni k, Uni k) -> (Uni k, Uni k) -> Bool
solvesRecurrence (rn, rd) (yn, yd) =
  let yn1 = Uni.translate S.one yn
      yd1 = Uni.translate S.one yd
   in rn S.* yn1 S.* yd S.- rd S.* yd1 S.* yn == rd S.* yd1 S.* yd

satisfies :: (SummationField k, Show k) => (Uni k, Uni k) -> (Uni k, Uni k) -> Property
satisfies r y = counterexample ("y = " <> show y) (solvesRecurrence r y)

sameFunction :: (SummationField k) => (Uni k, Uni k) -> (Uni k, Uni k) -> Bool
sameFunction (a, b) (c, d) = a S.* d == c S.* b

-- * Inputs

uq :: [Rational] -> Uni Q
uq = Uni.fromCoefficients . map Q

expr :: Text -> Expr
expr = fst . eval std . parseInfix

poly :: Text -> Multi Expr Lex Q
poly t =
  let e = expr t
   in fromMaybe S.zero (toPolynomial (variables e) e)

-- | A polynomial written infix, univariate in the named variable over ℚ of
-- the others.
uniF :: Text -> Text -> Uni F
uniF n t = Uni.mapCoefficients Frac.fromPolynomial (Multi.asRecursive (expr n) (poly t))

-- | The same, over ℚ; a parameter would make it zero, which no input has.
uniQ :: Text -> Text -> Uni Q
uniQ n t = Uni.mapCoefficients (fromMaybe 0 . Multi.constantValue) (Multi.asRecursive (expr n) (poly t))

ratioF :: Text -> Text -> Text -> (Uni F, Uni F)
ratioF n a b = (uniF n a, uniF n b)

ratioQ :: Text -> Text -> Text -> (Uni Q, Uni Q)
ratioQ n a b = (uniQ n a, uniQ n b)

-- * Generators

-- | A ratio that is summable by construction. With @T(n+1)/T(n) =
-- ρ(n) R(n+1)/R(n)@, for @ρ = P/D@ a ratio of products of linear factors and
-- @R@ a polynomial, @t(n) = T(n+1) − T(n) = T(n) S(n)/(D(n) R(n))@ where
-- @S = P R(n+1) − D R(n)@, so @t(n+1)/t(n) = P(n) S(n+1) / (D(n+1) S(n))@.
-- A zero @S@, @T@ constant, is replaced.
genSummable :: Gen (Uni Q, Uni Q)
genSummable = summableFrom 2 genLinearQ

-- | As 'genSummable', with at most one factor in each of @P@, @D@ and @R@:
-- every operation in ℚ(a) reduces by a GCD (§5.3), and two made the
-- property take 35 s.
genSummableParametric :: Gen (Uni F, Uni F)
genSummableParametric = summableFrom 1 genLinearF

summableFrom :: (SummationField k) => Int -> Gen (Uni k) -> Gen (Uni k, Uni k)
summableFrom most linear = do
  p <- productOf (0, most) linear
  d <- productOf (0, most) linear
  r <- productOf (0, most) linear
  maybe (summableFrom most linear) pure (summable p d r)

-- | The ratio @P(n) S(n+1) / (D(n+1) S(n))@ of 'genSummable', 'Nothing' when
-- @S@ or @P@ is zero.
summable :: (SummationField k) => Uni k -> Uni k -> Uni k -> Maybe (Uni k, Uni k)
summable p d r =
  let s = p S.* Uni.translate S.one r S.- d S.* r
   in if Uni.isZero s || Uni.isZero p
        then Nothing
        else Just (p S.* Uni.translate S.one s, Uni.translate S.one d S.* s)

-- | A product of a number of factors in the range.
productOf :: (S.Semiring a) => (Int, Int) -> Gen a -> Gen a
productOf range factor = S.product <$> (chooseInt range >>= (`vectorOf` factor))

-- | As 'genSummable', with @ρ = (n + u)/(n + u + K)@: Case 2b, its
-- @(B − A)/λ@ about @K@, while the constructed solution's degree is about
-- @R@'s, so the smaller candidate often suffices. A zero @S@ is replaced.
genWideGap :: Gen (Uni Q, Uni Q)
genWideGap = do
  u <- chooseInteger (-3, 3)
  k <- chooseInteger (2, 12)
  r <- productOf (0, 2) genLinearQ
  maybe genWideGap pure (summable (uq [fromInteger u, 1]) (uq [fromInteger (u + k), 1]) r)

-- | A product of up to three factors over ℚ, linear or an irreducible
-- quadratic, with small coefficients so that shifts are common.
genFactored :: Gen (Uni Q)
genFactored = productOf (1, 3) factor
  where
    factor = do
      quadratic <- chooseInt (0, 2)
      if quadratic == 0
        then do
          b <- chooseInteger (-3, 3)
          c <- chooseInteger (1, 4)
          pure (uq [fromInteger (b * b + c), fromInteger (2 * b), 1])
        else genLinearQ

-- | As 'genFactored', each factor to a power up to 2, so that a factor
-- can pair at two shifts, and a shift can find what an earlier one left.
genRepeated :: Gen (Uni Q)
genRepeated = productOf (1, 3) ((S.^) <$> genFactored <*> chooseInt (1, 2))

-- | A product of one to three linear factors over ℚ(a).
genFactoredF :: Gen (Uni F)
genFactoredF = productOf (1, 3) genLinearF

-- | A random ratio of products of linear factors over ℚ, summable or not.
genRatio :: Gen (Uni Q, Uni Q)
genRatio = (,) <$> productOf (0, 3) genLinearQ <*> productOf (0, 3) genLinearQ

-- | @α n + β@, @α@ non-zero, with small integer and half-integer
-- coefficients, so that factors often differ by an integer shift.
genLinearQ :: Gen (Uni Q)
genLinearQ = do
  a <- chooseInteger (1, 2)
  b <- chooseInteger (-6, 6)
  pure (uq [b % 2, fromInteger a])

-- | A linear factor in @n@ over ℚ(a), the parameter in its constant term
-- about half the time.
genLinearF :: Gen (Uni F)
genLinearF = do
  l <- genLinearQ
  k <- chooseInteger (0, 1)
  let toF = Uni.mapCoefficients (Frac.fromPolynomial . Multi.constant)
      a = Frac.variable (expr "a")
  pure (toF l S.+ Uni.constant (S.fromIntegral k S.* a))
