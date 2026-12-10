{-# LANGUAGE PatternSynonyms #-}

-- | The integration of rational functions: §7.3's @Integrate@ row, the
-- worked examples of @references/papers/textbooks/bronstein2005_*.pdf@
-- ch. 2 as unit tests, the @Integrate@ and @RootSum@ builtins, and the
-- rational integrands of the Rubi test suite's independent suites
-- (DESIGN.md §6.2, §6.5, §7.8, §10 milestone 3b).
--
-- @D ∘ ∫ ≡ id@ is checked exactly, as an identity in ℚ(x). The rational
-- part is differentiated as a quotient. A logarithmic term
-- @Σ_{R(α) = 0} α log S(α, x)@ differentiates to the sum over the roots of
-- @R@ of @α S_x(α, x)/S(α, x)@, which is the trace from ℚ(x)[t]/(R) to
-- ℚ(x) of @t S_x/S@: @S@ is inverted modulo @R@ over ℚ(x), the product
-- reduced, and the trace of each power @tʲ@ is the power sum @pⱼ@ of
-- @R@'s roots, by Newton's identities. No algebraic number is built.
module Test.Cassini.Integrate (tests) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr, apply, pattern Call, pattern Int_, pattern Plus, pattern Sym, pattern Times)
import Cassini.Core.Symbol (globalSymbol, sList, systemSymbol)
import Cassini.Integrate.Rational (Result (..), hermiteReduce, integrateRational, logPartOf, squarefreeDecomposition)
import Cassini.Poly.Convert (rationalVariables, toRationalFunction)
import Cassini.Poly.Fraction (Frac)
import Cassini.Poly.Fraction qualified as Frac
import Cassini.Poly.Multi (Lex, varList)
import Cassini.Poly.Multi qualified as Multi
import Cassini.Poly.Resultant (prsSubresultant, resultant)
import Cassini.Poly.Uni (Uni)
import Cassini.Poly.Uni qualified as Uni
import Cassini.Script (resolveName)
import Cassini.Structure (freeOf)
import Cassini.Syntax.Parser (parseExpr)
import Data.Euclidean qualified as E
import Data.Ratio ((%))
import Data.Semiring qualified as S
import Data.Text qualified as T
import System.Directory (listDirectory)
import System.FilePath (takeExtension, (</>))
import Test.Kernel (eval, ff, messageNames, parseInfix, std)
import Test.QuickCheck (Gen, Property, chooseInt, chooseInteger, counterexample, forAll, frequency, vectorOf)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

-- | ℚ(x).
type F = Frac Char

tests :: TestTree
tests =
  testGroup
    "Integrate"
    [ testGroup
        "Integrate (§7.3)"
        [ testProperty "D ∘ ∫ ≡ id over generated rational functions" $
            forAll genRational differentiatesBack,
          testProperty "D ∘ ∫ ≡ id over denominators with repeated factors" $
            forAll genRepeated differentiatesBack,
          testCase "the check is not vacuous: an argument with its residue's sign flipped is caught" $ do
            let f = "(x^4 - 3 x^2 + 6)/(x^6 - 5 x^4 + 5 x^2 + 4)"
                r = integrate f
                flipped = r {logPart = [(q, Uni.mapCoefficients (Uni.fromCoefficients . zipWith (*) (cycle [1, -1]) . Uni.coefficients) sx) | (q, sx) <- r.logPart]}
            assertBool "the flipped argument differs" (flipped /= r)
            assertBool "and fails D ∘ ∫ ≡ id" (derivativeOf flipped /= frac (ratQ f)),
          testProperty "the squarefree decomposition multiplies back" $
            forAll genRepeated $ \(_, d) ->
              let qs = squarefreeDecomposition d
                  back = Uni.scale (Uni.leadingCoefficient d) (foldl' (S.*) S.one [q S.^ k | (k, q) <- zip [1 :: Word ..] qs])
               in counterexample (show (map Uni.coefficients qs)) (back == d)
        ],
      testGroup
        "Bronstein ch. 2"
        [ testCase "Example 2.1.2: ∫ 1/(x² + 1)² has rational part x/(2(x² + 1))" $ do
            let r = integrate "1/(x^2 + 1)^2"
            r.rationalPart @?= (uq [0, 1 % 2], uq [1, 0, 1])
            checks "1/(x^2 + 1)^2",
          testCase "Example 2.1.3: ∫ 1/(x³ + x) needs no √−1, as (2.2): log x − log(x² + 1)/2" $
            -- residue 1 at one zero of the denominator, and −1/2 at two
            (integrate "1/(x^3 + x)").logPart
              @?= [(uq [-1, 1], uuq [[], [1]]), (uq [1 % 2, 1], uuq [[1], [], [1]])],
          testCase "Example 2.2.1: Hermite reduction gives g = 1/x + 6x/(x² + 2)² + (3 − x)/(x² + 2) and h = 1/x" $ do
            let (a, d) = ratQ "(x^7 - 24 x^4 - 4 x^2 + 8 x - 8)/(x^8 + 6 x^6 + 12 x^4 + 8 x^2)"
                (g, h) = hermiteReduce a d
            frac g @?= frac (ratQ "1/x + 6 x/(x^2 + 2)^2 + (3 - x)/(x^2 + 2)")
            h @?= (uq [1], uq [0, 1]),
          testCase "Example 2.2.1 with its denominator times 3: Hermite reduction reads A/D, not A/monic(D)" $ do
            let (a, d) = ratQ "(x^7 - 24 x^4 - 4 x^2 + 8 x - 8)/(x^8 + 6 x^6 + 12 x^4 + 8 x^2)"
                (g, h) = hermiteReduce a (Uni.scale 3 d)
            frac g @?= frac (ratQ "(1/x + 6 x/(x^2 + 2)^2 + (3 - x)/(x^2 + 2))/3")
            h @?= (uq [1 % 3], uq [0, 1]),
          testCase "Example 2.2.3: Mack's version gives (8x² + 4)/(x⁵ + 4x³ + 4x) + 3/(x² + 2)" $ do
            let (a, d) = ratQ "(x^7 - 24 x^4 - 4 x^2 + 8 x - 8)/(x^8 + 6 x^6 + 12 x^4 + 8 x^2)"
            frac (fst (hermiteReduce a d)) @?= frac (ratQ "(8 x^2 + 4)/(x^5 + 4 x^3 + 4 x) + 3/(x^2 + 2)"),
          testCase "Examples 2.4.1 and 2.5.1: one sum, over the roots of 4t² + 1, of t log(x³ + 2tx² − 3x − 4t)" $ do
            let (a, d) = ratQ "(x^4 - 3 x^2 + 6)/(x^6 - 5 x^4 + 5 x^2 + 4)"
            -- R = 45796 (4t² + 1)³: each residue is taken at three zeros
            squarefreeDecomposition (rtResultant a d) @?= [uq [1], uq [1], uq [1 % 4, 0, 1]]
            logPartOf a d @?= [(uq [1 % 4, 0, 1], uuq [[0, -4], [-3], [0, 2], [1]])]
            checks "(x^4 - 3 x^2 + 6)/(x^6 - 5 x^4 + 5 x^2 + 4)",
          testCase "Example 2.5.2: (12x + 6)/(x² − 1), and the sum over the roots of t² − 16 of t log(x − 1/2 − 3t/8)" $ do
            let r = integrate "36/(x^5 - 2 x^4 - 2 x^3 + 4 x^2 + x - 2)"
            r @?= Result (uq [6, 12], uq [-1, 0, 1]) [(uq [-16, 0, 1], uuq [[-(1 % 2), -(3 % 8)], [1]])]
            checks "36/(x^5 - 2 x^4 - 2 x^3 + 4 x^2 + x - 2)",
          testCase "Theorem 2.5.1 with a PRS that skips a degree: ∫ 1/(x⁴ + 1), one sum over the roots of t⁴ + 1/256" $ do
            let (a, d) = ratQ "1/(x^4 + 1)"
            -- no member of degree 2, and R has no root of multiplicity 2
            map Uni.degree (uncurry prsSubresultant (rtPair a d)) @?= map Just [4, 3, 1, 0]
            map fst (logPartOf a d) @?= [uq [1 % 256, 0, 0, 0, 1]]
            checks "1/(x^4 + 1)",
          testCase "∫ dx/(x³ − 2) needs ∛2: one sum over the roots of t³ − 1/108" $
            map fst (integrate "1/(x^3 - 2)").logPart @?= [uq [-(1 % 108), 0, 0, 1]]
        ],
      testGroup
        "integrateRational's edges"
        [ testCase "a polynomial integrates term by term" $
            integrate "3 x^2 + 1" @?= Result (uq [0, 1, 0, 1], uq [1]) [],
          testCase "zero integrates to zero" $ integrate "0" @?= Result (uq [], uq [1]) [],
          testCase "a zero denominator is read as one" $
            integrateRational (uq [2]) (uq []) @?= Result (uq [0, 2], uq [1]) [],
          testCase "an improper fraction keeps its polynomial part" $
            checks "(x^4 + 1)/(x^2 - 1)",
          testCase "an input not in lowest terms is reduced first" $
            integrate "(x^2 - 1)/(x - 1)" @?= Result (uq [0, 1, 1 % 2], uq [1]) []
        ],
      testGroup
        "the builtins (§6.5)"
        [ testCase "rational residues give explicit logarithms" $
            evalInfix "Integrate[1/(x^2 - 1), x]" @?= "Plus[Times[Rational[1, 2], Log[Plus[-1, x]]], Times[Rational[-1, 2], Log[Plus[1, x]]]]",
          testCase "algebraic residues stay a RootSum" $
            evalInfix "Integrate[1/(x^2 + 1), x]" @?= "RootSum[Function[Plus[1, Times[4, Power[Slot[1], 2]]]], Function[Times[Slot[1], Log[Plus[Times[2, Slot[1]], x]]]]]",
          testCase "the rational part is a rational times integer polynomials" $
            evalInfix "Integrate[1/(2 x + 1)^2, x]" @?= "Times[Rational[-1, 2], Power[Plus[1, Times[2, x]], -1]]",
          testCase "Integrate is linear, a factor free of x taken out" $
            evalInfix "Integrate[a x + 1/(x + 1), x]" @?= "Plus[Log[Plus[1, x]], Times[Rational[1, 2], a, Power[x, 2]]]",
          testCase "a power of x past the dense limit integrates as a power" $
            evalInfix "Integrate[x^(10^7) + x^(-10^7), x]"
              @?= "Plus[Times[Rational[-1, 9999999], Power[x, -9999999]], Times[Rational[1, 10000001], Power[x, 10000001]]]",
          testCase "a number or a built-in constant is no variable: Integrate::ilim, before threading or nesting" $ do
            let run i = let (o, st) = eval std (parseInfix i) in (ff o, messageNames st)
            map run ["Integrate[x, E]", "Integrate[x, 2]", "Integrate[{x, x^2}, Pi]", "Integrate[x, x, E]"]
              @?= [(o, ["Integrate::ilim"]) | o <- ["Integrate[x, E]", "Integrate[x, 2]", "Integrate[List[x, Power[x, 2]], Pi]", "Integrate[x, x, E]"]],
          testCase "a power of x past the dense limit, times a factor free of x, integrates as a power" $
            evalInfix "Integrate[2 x^(10^7), x]" @?= "Times[Rational[2, 10000001], Power[x, 10000001]]",
          testCase "a power of a linear base integrates as a power, as WL writes it, for k >= 3 or k <= -2" $
            map evalInfix ["Integrate[(2 x + 3)^7, x]", "Integrate[(1 + x)^-5, x]", "Integrate[(1 + x)^(10^6), x]", "Integrate[x + 3 (1 + x)^20, x]"]
              @?= [ "Times[Rational[1, 16], Power[Plus[3, Times[2, x]], 8]]",
                    "Times[Rational[-1, 4], Power[Plus[1, x], -4]]",
                    "Times[Rational[1, 1000001], Power[Plus[1, x], 1000001]]",
                    "Plus[Times[Rational[1, 2], Power[x, 2]], Times[Rational[1, 7], Power[Plus[1, x], 21]]]"
                  ],
          testCase "a square of a linear base is expanded, not integrated as a power, as in WL" $
            evalInfix "Integrate[(1 + x)^2, x]" @?= "Times[Rational[1, 3], Plus[Times[3, x], Times[3, Power[x, 2]], Power[x, 3]]]",
          testCase "a rational function past the dense limit stays" $
            evalInfix "Integrate[1/(x^(2^21) + 1), x]" @?= "Integrate[Power[Plus[1, Power[x, 2097152]], -1], x]",
          testCase "Integrate threads over a list" $
            evalInfix "Integrate[{x, 1/x, 3}, x]" @?= "List[Times[Rational[1, 2], Power[x, 2]], Log[x], Times[3, x]]",
          testCase "several variables, the last innermost" $
            evalInfix "Integrate[x y, x, y]" @?= "Times[Rational[1, 4], Power[x, 2], Power[y, 2]]",
          testCase "an integrand that is no rational function over ℚ stays" $
            evalInfix "Integrate[Sin[x], x]" @?= "Integrate[Sin[x], x]",
          testCase "a parameter in a denominator stays (D43)" $
            evalInfix "Integrate[1/(x + a), x]" @?= "Integrate[Power[Plus[a, x], -1], x]",
          testCase "a definite integral stays" $
            evalInfix "Integrate[x, {x, 0, 1}]" @?= "Integrate[x, List[x, 0, 1]]",
          -- WL 15.0.1 counts a root with its multiplicity
          testCase "RootSum: each rational root by its multiplicity, the rest kept" $
            evalInfix "RootSum[(# - 1)^2 (#^2 + 1) &, Log[x - #] # &]"
              @?= "Plus[Times[2, Log[Plus[-1, x]]], RootSum[Function[Plus[1, Power[Slot[1], 2]]], Function[Times[Log[Plus[x, Times[-1, Slot[1]]]], Slot[1]]]]]",
          testCase "RootSum with no rational root stays" $
            evalInfix "RootSum[#^2 + 1 &, f]" @?= "RootSum[Function[Plus[Power[Slot[1], 2], 1]], f]",
          testCase "RootSum of a polynomial with another variable in it stays" $
            evalInfix "RootSum[#^2 - a &, f]" @?= "RootSum[Function[Plus[Power[Slot[1], 2], Times[-1, a]]], f]",
          testCase "D distributes over a RootSum's form" $
            evalInfix "D[RootSum[#^2 + 1 &, # Log[x - #] &], x]"
              @?= "RootSum[Function[Plus[Power[Slot[1], 2], 1]], Function[Times[Slot[1], Power[Plus[Times[-1, Slot[1]], x], -1]]]]",
          testCase "D undoes Integrate where every residue is rational" $
            evalInfix "Together[D[Integrate[(x^3 + 2)/(x^2 (x - 1)^2 (x + 3)), x], x] - (x^3 + 2)/(x^2 (x - 1)^2 (x + 3))]" @?= "0"
        ],
      rubi
    ]

-- * D ∘ ∫ ≡ id, exactly

-- | Whether the antiderivative found differentiates back to the integrand.
differentiatesBack :: (Uni Q, Uni Q) -> Property
differentiatesBack (a, d) =
  let r = integrateRational a d
   in counterexample (show (Uni.coefficients a, Uni.coefficients d) <> " ↦ " <> show r) (derivativeOf r == frac (a, d))

-- | Assert that the antiderivative differentiates back to the integrand.
checks :: Text -> Assertion
checks f = derivativeOf (integrate f) @?= frac (ratQ f)

-- | The derivative of an antiderivative, in ℚ(x).
derivativeOf :: Result -> F
derivativeOf r =
  let (n, d) = r.rationalPart
      rational = Frac.fraction (inX (Uni.derivative n S.* d S.- n S.* Uni.derivative d)) (inX (d S.* d))
   in foldl' (S.+) rational (map logDerivative r.logPart)

-- | @Σ_{R(α) = 0} α S_x(α, x)/S(α, x)@, as the trace of @t S_x/S@ from
-- ℚ(x)[t]/(R) to ℚ(x).
logDerivative :: (Uni Q, Uni (Uni Q)) -> F
logDerivative (q, s) =
  let qT = Uni.mapCoefficients constantF q
      -- S and S_x as polynomials in t over ℚ(x)
      inT p = foldl' (S.+) S.zero [Uni.scale (xF S.^ k) (Uni.mapCoefficients constantF c) | (k, c) <- zip [0 :: Word ..] (Uni.coefficients p)]
      sT = inT s
      sxT = inT (Uni.derivative s)
      inverse = fst (Uni.extendedGcd (E.rem sT qT) qT)
      e = E.rem (Uni.monomial 1 S.one S.* sxT S.* inverse) qT
   in foldl' (S.+) S.zero [c S.* constantF p | (c, p) <- zip (Uni.coefficients e) (powerSums q)]

-- | The power sums @p₀, p₁, …, p_(n−1)@ of the roots of a polynomial of
-- degree @n@, by Newton's identities.
powerSums :: Uni Q -> [Q]
powerSums q0 =
  let q = Uni.monic q0
      n = Uni.deg q
      -- a(n − i), the coefficient i below the leading one
      below i = Uni.coefficient (fromIntegral (n - i)) q
      go ps k
        | k >= n = ps
        | otherwise =
            let pk = negate (fromIntegral k * below k + sum [below i * p | (i, p) <- zip [1 .. k - 1] (reverse (drop 1 ps))])
             in go (ps <> [pk]) (k + 1)
   in go [fromIntegral n] 1

-- | A rational as an element of ℚ(x).
constantF :: Q -> F
constantF c = Frac.fromPolynomial (Multi.constant c)

-- | @x@.
xF :: F
xF = Frac.variable 'x'

-- | A polynomial in @x@ over ℚ as a polynomial of 'Multi'.
inX :: Uni Q -> Multi.Multi Char Lex Q
inX = Multi.fromRecursive 'x' . Uni.mapCoefficients Multi.constant

-- | A numerator and denominator as an element of ℚ(x).
frac :: (Uni Q, Uni Q) -> F
frac (n, d) = Frac.fraction (inX n) (inX d)

-- | @D@ and @A − tD′@, polynomials in @x@ over ℚ[t].
rtPair :: Uni Q -> Uni Q -> (Uni (Uni Q), Uni (Uni Q))
rtPair a d =
  let t = Uni.monomial 1 S.one :: Uni Q
      overT = Uni.mapCoefficients Uni.constant
   in (overT d, overT a S.- Uni.mapCoefficients (S.* t) (overT (Uni.derivative d)))

-- | The Rothstein–Trager resultant @resultant_x(D, A − tD′)@, made monic.
rtResultant :: Uni Q -> Uni Q -> Uni Q
rtResultant a d = Uni.monic (uncurry resultant (rtPair a d))

-- * Inputs

-- | Read an expression of @x@ as a rational function over ℚ; a test input
-- that is not one fails the test that reads it.
ratQ :: Text -> (Uni Q, Uni Q)
ratQ t = fromMaybe (error ("not a rational function of x over ℚ: " <> t)) (rationalOf x (fst (eval std (parseInfix t))))
  where
    x = Sym (globalSymbol "x")

-- | An expression as a rational function of @x@ alone over ℚ, or of no
-- variable at all.
rationalOf :: Expr -> Expr -> Maybe (Uni Q, Uni Q)
rationalOf x f = do
  let vs = rationalVariables f
  guard (varList vs `elem` [[], [x]])
  (n, d) <- toRationalFunction @Lex vs f
  let toUni p = Uni.fromCoefficients <$> traverse Multi.constantValue (Uni.coefficients (Multi.asRecursive x p))
  (,) <$> toUni n <*> toUni d

-- | 'integrateRational' of an expression of @x@.
integrate :: Text -> Result
integrate = uncurry integrateRational . ratQ

-- | Evaluate infix input in a fresh standard kernel, as FullForm.
evalInfix :: Text -> Text
evalInfix t = ff (fst (eval std (parseInfix t)))

-- | A polynomial over ℚ from its coefficients, lowest first.
uq :: [Rational] -> Uni Q
uq = Uni.fromCoefficients . map Q

-- | A polynomial in @x@ over ℚ[t], each coefficient's coefficients lowest
-- first.
uuq :: [[Rational]] -> Uni (Uni Q)
uuq = Uni.fromCoefficients . map uq

-- | A numerator of degree below 7 and a denominator of degree 1 to 6, with
-- small integer coefficients.
genRational :: Gen (Uni Q, Uni Q)
genRational = do
  a <- genPoly =<< chooseInt (0, 6)
  d <- genPoly =<< chooseInt (1, 6)
  pure (a, if Uni.isZero d then S.one else d)

-- | A denominator that is a product of up to three random factors of
-- degree at most 2, each to a power up to 3, so that Hermite reduction has
-- work.
genRepeated :: Gen (Uni Q, Uni Q)
genRepeated = do
  k <- chooseInt (1, 3)
  factors <- vectorOf k $ do
    f <- genPoly =<< chooseInt (1, 2)
    e <- chooseInteger (1, 3)
    pure (if Uni.isZero f || Uni.degree f == Just 0 then Uni.fromCoefficients [1, 1] else f, e)
  let d = foldl' (S.*) S.one [f S.^ e | (f, e) <- factors]
  a <- genPoly =<< chooseInt (0, 5)
  pure (a, d)

-- | A polynomial of the given degree, at most, with coefficients in −5..5,
-- the leading one weighted away from zero.
genPoly :: Int -> Gen (Uni Q)
genPoly n = do
  cs <- vectorOf n (chooseInteger (-5, 5))
  top <- frequency [(1, pure 0), (6, chooseInteger (1, 5)), (3, chooseInteger (-5, -1))]
  pure (Uni.fromCoefficients (map fromInteger (cs <> [top])))

-- * The Rubi test suite

-- | The Rubi test suite's independent suites (§7.8): every integrand that
-- is a rational function of its variable over ℚ is integrated, by
-- "Cassini.Integrate.Rational" and by the @Integrate@ builtin. The first's
-- answer must differentiate back exactly; the second's must not be left
-- unevaluated, and where it has no @RootSum@, @Together@ of its derivative
-- minus the integrand must be 0. Integrands of any other kind are counted,
-- not tested, and the counts are pinned so that a reader that stops
-- recognising a problem fails rather than shrinks the test.
rubi :: TestTree
rubi = testCase "the Rubi independent suites' rational integrands over ℚ: all solved, D ∘ ∫ ≡ id" $ do
  let dir = "corpus/vendor/rubi"
  files <- sort . filter ((== ".m") . takeExtension) <$> listDirectory dir
  problems <- concat <$> forM files (\f -> map (toText f,) . problemLines . decodeUtf8 <$> readFileBS (dir </> f))
  let parsed = [(f, p) | (f, line) <- problems, Right p <- [parseExpr resolveName line]]
      rational =
        [ (f, integrand, x, nd)
        | (f, Call l (integrand0 : x@(Sym _) : _)) <- parsed,
          l == sList,
          let integrand = fst (eval std integrand0),
          not (freeOf integrand x),
          Just nd <- [rationalOf x integrand]
        ]
  -- the problems, those the reader parses, and those rational over ℚ
  let unparsed = [f <> ": " <> line | (f, line) <- problems, isLeft (parseExpr resolveName line)]
  assertBool (toString (unlines ("unparsed:" : unparsed))) (null unparsed)
  (length problems, length rational) @?= (1869, 271)
  forM_ rational $ \(f, integrand, x, nd) -> do
    let label = f <> ": " <> ff integrand
        r = uncurry integrateRational nd
    assertBool (toString (label <> ": D ∘ ∫ ≢ id")) (derivativeOf r == frac nd)
    let builtin = fst (eval std (apply (systemSymbol "Integrate") [integrand, x]))
    assertBool (toString (label <> ": left unevaluated")) (not (mentions "Integrate" builtin))
    unless (mentions "RootSum" builtin) $ do
      let back = apply (systemSymbol "Together") [Plus [apply (systemSymbol "D") [builtin, x], Times [Int_ (-1), integrand]]]
          checked = ff (fst (eval std back))
      when (checked /= "0") $ assertFailure (toString (label <> ": D of " <> ff builtin <> " minus the integrand is " <> checked))
  where
    mentions name e = not (freeOf e (Sym (systemSymbol name)))

-- | The problems of a Rubi file: the lines that begin with @{@ once its
-- comments are removed, so that a problem commented out upstream, on one
-- line or within a comment of several, is not read.
problemLines :: Text -> [Text]
problemLines = filter ("{" `T.isPrefixOf`) . lines . toText . uncomment (0 :: Int) . toString
  where
    -- WL's comments nest
    uncomment depth = \case
      '(' : '*' : rest -> uncomment (depth + 1) rest
      '*' : ')' : rest | depth > 0 -> uncomment (depth - 1) rest
      c : rest
        | depth == 0 || c == '\n' -> c : uncomment depth rest
        | otherwise -> uncomment depth rest
      [] -> []
