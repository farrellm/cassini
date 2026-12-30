-- | Gröbner bases (DESIGN.md §6.1, §10 milestone 3d): §7.3's @Groebner@
-- row; the worked examples of
-- @references/papers/textbooks/cohen2003_*.pdf@ ch. 8, simplification with
-- side relations, as unit tests; and @GroebnerBasis@ and
-- @PolynomialReduce@ against WL 15.0.1's answers (§6.5).
module Test.Cassini.Groebner (tests) where

import Cassini.Algebra.Rational (Q (..))
import Cassini.Core.Expr (Expr)
import Cassini.Groebner (Selection (..), divide, groebnerBasis, groebnerBasisBy, isGroebnerBasis, reduce, sPolynomial)
import Cassini.Groebner.Convert (convertBasis, groebnerBasisByConversion)
import Cassini.Poly.Convert (toPolynomial)
import Cassini.Poly.Multi (GRevLex, GrLex, Lex, MonomialOrder, Multi)
import Cassini.Poly.Multi qualified as Multi
import Data.Map.Strict qualified as Map
import Data.Semiring qualified as S
import Test.Kernel (eval, evalInfix, messageNames, parseInfix, std)
import Test.QuickCheck (Gen, chooseInt, chooseInteger, counterexample, cover, forAll, property, sublistOf, vectorOf, (.&&.), (===))
import Test.Tasty (TestTree, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, testCase, (@?=))
import Test.Tasty.QuickCheck (testProperty)

tests :: TestTree
tests =
  testGroup
    "Groebner"
    [ testGroup "Groebner (§7.3)" [row "lex" (Proxy @Lex), row "deglex" (Proxy @GrLex), row "degrevlex" (Proxy @GRevLex)],
      conversion,
      cohen,
      testGroup "WL 15.0.1's answers" [testCase (toString input) (evalInfix input @?= evalInfix wl) | (input, wl) <- answers],
      testGroup
        "departures from WL, pinned"
        [testCase (toString input) (assertBool "now agrees with WL: move it to answers" (evalInfix input /= evalInfix wl)) | (input, wl) <- departures],
      testCase "an elimination in a degree order is refused with GroebnerBasis::elmvar" $
        messageNames (snd (eval std (parseInfix "GroebnerBasis[{x^3 - y^2 - z, x^2 - y}, {y, z}, {x}, MonomialOrder -> DegreeReverseLexicographic]"))) @?= ["GroebnerBasis::elmvar"]
    ]

-- * The Groebner row

-- | §7.3's row, in one order: every input reduces to 0 modulo the basis,
-- and every S-polynomial of two basis elements reduces to 0 modulo it
-- (Buchberger's criterion). With it, what makes the basis the reduced one,
-- and Cohen's Figure 8.1's representation.
row :: forall ord. (MonomialOrder ord) => String -> Proxy ord -> TestTree
row name _ =
  testGroup
    name
    [ testProperty "every input reduces to 0 modulo the basis" . forAll (genIdeal @ord) $ \fs ->
        let g = groebnerBasis xyz fs
         in cover 20 (length g >= 2) "a basis of two or more"
              . cover 3 (length g > length fs) "a basis longer than its inputs"
              $ counterexample (show g) (all (\f -> Multi.isZero (reduce xyz f g)) fs),
      testProperty "every S-polynomial of two basis elements reduces to 0" . forAll (genIdeal @ord) $ \fs ->
        let g = groebnerBasis xyz fs
         in counterexample (show g) (isGroebnerBasis xyz g),
      testProperty "the basis is reduced and monic, ascending, and the strategies agree" . forAll (genIdeal @ord) $ \fs ->
        let g = groebnerBasis xyz fs
         in counterexample (show g) $
              reduced g
                && map Multi.leadingCoefficient g == (S.one <$ g)
                && sortOn lead g == g
                && groebnerBasisBy Normal xyz fs == g
                && groebnerBasisBy Oldest xyz fs == g
                && groebnerBasis xyz g == g,
      testProperty "each basis element is in the ideal: it reduces to 0 modulo the inputs' basis" . forAll (genIdeal @ord) $ \fs ->
        -- the inputs reduce to 0 modulo the basis, and the basis modulo the
        -- inputs' own basis: the two generate one ideal
        let g = groebnerBasis xyz fs
         in all (\h -> Multi.isZero (reduce xyz h (groebnerBasisBy Oldest xyz fs))) g,
      testProperty "division: p = Σ qᵢ fᵢ + r, no term of r divisible by a leading monomial" . forAll ((,) <$> genPoly @ord <*> genIdeal @ord) $ \(p, fs) ->
        let (qs, r) = divide xyz p fs
            leads = mapMaybe (fmap fst . Multi.leadingTerm . Multi.withVars xyz) (filter (not . Multi.isZero) fs)
            divisible m = any (and . zipWith (>=) (Multi.exponents m) . Multi.exponents) leads
         in (foldl' (S.+) r (zipWith (S.*) qs fs) === p)
              .&&. counterexample (show r) (not (any divisible (Map.keys (Multi.terms (Multi.withVars xyz r)))))
    ]
  where
    lead = fmap fst . Multi.leadingTerm . Multi.withVars xyz
    -- no element's leading monomial divides any term of another
    reduced g = and [Multi.isZero h || reduce xyz h [k | (j, k) <- zip [0 :: Int ..] g, j /= i] == h | (i, h) <- zip [0 ..] g]

-- * Conversion

-- | The FGLM conversion (§6.1) against Buchberger's algorithm in the target
-- order, and its refusals.
conversion :: TestTree
conversion =
  testGroup
    "conversion between orders (§6.1)"
    [ converts "degrevlex to lex" (Proxy @GRevLex) (Proxy @Lex),
      converts "deglex to degrevlex" (Proxy @GrLex) (Proxy @GRevLex),
      converts "lex to deglex" (Proxy @Lex) (Proxy @GrLex),
      testProperty "the basis by conversion is Buchberger's, whatever the dimension" . forAll (genIdeal @Lex) $ \fs ->
        cover 20 (isNothing (toLex 256 (map inOrder fs))) "not of dimension zero" $
          -- converted without the direct attempt too, which finishes most of these
          groebnerBasisByConversion xyz fs === Just (groebnerBasis xyz fs)
            .&&. maybe (property True) (=== groebnerBasis xyz fs) (toLex 256 (map inOrder fs)),
      localOption (mkTimeout 10_000_000) $
        testCase "an ideal easy in lex and hard by way of degrevlex is found in lex" $ do
          let fs = map Multi.fromTerms [[([('x', 1)], 1), ([('z', 100)], -1), ([('z', 1)], -1)], [([('x', 1)], 1), ([('y', 1)], -1), ([('z', 101)], -1), ([], 1)]] :: [Multi Char Lex Q]
          groebnerBasisByConversion xyz fs @?= Just (groebnerBasis xyz fs),
      testCase "an ideal of positive dimension is refused, and one past the limit" $ do
        toLex 256 [x S.* y S.- S.one] @?= Nothing
        toLex 5 [x S.* x S.- y, y S.* y S.* y S.- S.one] @?= Nothing
        length <$> toLex 6 [x S.* x S.- y, y S.* y S.* y S.- S.one] @?= Just 2,
      testCase "the whole ring, the ideal 0, and a given variable that does not occur" $ do
        toLex 256 [S.one] @?= Just [S.one]
        toLex 256 [] @?= Just []
        toLex 256 [x S.* x S.- S.one] @?= Just [Multi.variable 'x' S.* Multi.variable 'x' S.- S.one],
      testCase "GroebnerBasis takes katsura-5 in lex, out of reach of Buchberger's algorithm there" $
        evalInfix
          "Length[GroebnerBasis[{a^2 + 2 b^2 + 2 c^2 + 2 d^2 + 2 e^2 + 2 f^2 - a, 2 a b + 2 b c + 2 c d + 2 d e + 2 e f - b, b^2 + 2 a c + 2 b d + 2 c e + 2 d f - c, 2 b c + 2 a d + 2 b e + 2 c f - d, c^2 + 2 b d + 2 a e + 2 b f - e, a + 2 b + 2 c + 2 d + 2 e + 2 f - 1}, {a, b, c, d, e, f}]]"
          @?= evalInfix "6"
    ]
  where
    x, y :: Multi Char GRevLex Q
    x = Multi.variable 'x'
    y = Multi.variable 'y'
    toLex :: Int -> [Multi Char GRevLex Q] -> Maybe [Multi Char Lex Q]
    toLex limit = convertBasis limit xyz . groebnerBasis xyz

-- | An ideal's basis in one order, converted, is its basis in the other. A
-- power of each variable is added, so that every ideal has dimension zero.
converts :: forall old new. (MonomialOrder old, MonomialOrder new) => String -> Proxy old -> Proxy new -> TestTree
converts name _ _ = testProperty name . forAll genFinite $ \fs ->
  let expected = groebnerBasis xyz (map inOrder fs) :: [Multi Char new Q]
   in cover 20 (length expected > 1) "not the whole ring" $
        convertBasis 256 xyz (groebnerBasis xyz fs) === Just expected
  where
    genFinite :: Gen [Multi Char old Q]
    genFinite = do
      fs <- genIdeal
      powers <- forM "xyz" $ \v -> do
        k <- chooseInteger (2, 3)
        c <- fromInteger <$> chooseInteger (-2, 2)
        pure (Multi.fromTerms [([(v, fromInteger k)], 1), ([(v, 1)], c)])
      pure (take 1 fs <> powers)

-- | The polynomial in another monomial order.
inOrder :: (MonomialOrder new) => Multi Char old Q -> Multi Char new Q
inOrder = Multi.fromTerms . Multi.toTerms

-- | The variable order of the row.
xyz :: Multi.Vars Char
xyz = Multi.vars "xyz"

-- | A small ideal: two or three polynomials of up to four terms, each
-- variable to at most the second power. Double-exponential worst cases are
-- why it is small (§6.1).
genIdeal :: (MonomialOrder ord) => Gen [Multi Char ord Q]
genIdeal = do
  k <- chooseInt (2, 3)
  vectorOf k genPoly

genPoly :: (MonomialOrder ord) => Gen (Multi Char ord Q)
genPoly = do
  vs <- sublistOf "xyz"
  k <- chooseInt (1, 4)
  ts <- vectorOf k $ do
    es <- traverse (\v -> (v,) . fromInteger <$> chooseInteger (0, 2)) vs
    c <- fromInteger <$> chooseInteger (-3, 3)
    pure (es, c)
  pure (Multi.fromTerms ts)

-- * Cohen ch. 8

cohen :: TestTree
cohen =
  testGroup
    "Cohen ch. 8"
    [ testCase "Example 8.1: u reduces to 0 modulo w² + x² − 1 and y z − 1" $
        reducesTo ["w", "x", "y", "z"] "(y z^2 + x w) (w^2 + x^2 - 1) + (w - z x) (y z - 1)" ["w^2 + x^2 - 1", "y z - 1"] "0",
      testCase "Example 8.2: the basis (8.10)–(8.11), and u reduces to 0 modulo it" $ do
        let fs = ["3 x^2 + 5 x y - 5 x - 2 y^2 + 11 y - 12", "2 x^2 + x y - 5 x - 3 y^2 + 10 y - 7"]
        -- (8.10) as printed lacks the constant term 982, which WL 15.0.1's
        -- GroebnerBasis gives (references/papers/textbooks/CLAUDE.md)
        basisIs ["x", "y"] fs ["258 x + 462 y^3 - 1471 y^2 + 339 y + 982", "66 y^4 - 163 y^3 - 128 y^2 + 217 y + 116"]
        reducesModuloBasis ["x", "y"] ("x (" <> fromMaybe "" (viaNonEmpty head fs) <> ") + y (" <> fromMaybe "" (viaNonEmpty last fs) <> ")") fs "0",
      testCase "Example 8.5: quotients 2 x − y and x, remainder x + y³ − 4 y; and the other divisor order" $ do
        dividesAs ["x", "y"] "x^3 + 2 x^2 y - 5 x + y^3 - 3 y" ["x y - 1", "x^2 + y^2 - 4"] (["2 x - y", "x"], "x + y^3 - 4 y")
        dividesAs ["x", "y"] "x^3 + 2 x^2 y - 5 x + y^3 - 3 y" ["x^2 + y^2 - 4", "x y - 1"] (["x + 2 y", "-y"], "-x - y^3 + 4 y")
        dividesAs ["y", "x"] "x^3 + 2 x^2 y - 5 x + y^3 - 3 y" ["x y - 1", "x^2 + y^2 - 4"] (["x", "y"], "y + x^3 - 4 x"),
      testCase "Example 8.7: (8.18)" $
        dividesAs ["x", "y"] "2 x^3 + 3 x^2 y + x^2 + 2 y^3 + 4 y + 1" ["x y - 1", "x^2 + y^2 - 4"] (["3 x - 2 y", "2 x + 1"], "11 x + 2 y^3 - y^2 + 2 y + 5"),
      testCase "Example 8.8: (8.23), (8.25) and (8.26)" $ do
        dividesAs ["x", "y"] "x^2 + x y + y^2 - 5" ["x y - 1", "x^2 + y^2 - 4"] (["1", "1"], "0")
        dividesAs ["x", "y"] "x^3 y^2 + x^2 y^3 + x y^4 - 5 x y^2" ["x y - 1", "x^2 + y^2 - 4"] (["x^2 y + x y^2 + x + y^3 - 4 y", "0"], "x + y^3 - 4 y")
        dividesAs ["x", "y"] "x^3 y^2 + x^2 y^3 + x y^4 - 5 x y^2" ["x^2 + y^2 - 4", "x y - 1"] (["y^3 + x y^2", "-y"], "-y^5 + 4 y^3 - y"),
      testCase "Examples 8.19, 8.32 and 8.37: the basis, and u reduces to 0 modulo it but not modulo the relations" $ do
        let fs = ["x y - 1", "x^2 + y^2 - 4"]
            u = "2 x y^2 + 7 y - 6 x + x^3 - 2 y^3"
        basisIs ["x", "y"] fs ["-y^3 + 4 y - x", "y^4 - 4 y^2 + 1"]
        dividesAs ["x", "y"] u fs (["y", "x"], "8 y - 2 x - 2 y^3")
        reducesModuloBasis ["x", "y"] u fs "0",
      testCase "Examples 8.31 and 8.36: {x − y, 2 y} is a basis of <x + y, x − y>, and y² x − x y³ reduces to 0 modulo it" $ do
        -- a Gröbner basis, not the reduced one, which is {x, y}
        sameIdeal ["x", "y"] ["x + y", "x - y"] ["x - y", "2 y"]
        basisIs ["x", "y"] ["x + y", "x - y"] ["x", "y"]
        reducesModuloBasis ["x", "y"] "y^2 x - x y^3" ["x + y", "x - y"] "0",
      testCase "Examples 8.44 and 8.46: the reduced basis {x − 2 y − 1, 2 y² + 3 y + 2}" $
        basisIs ["x", "y"] ["x y + x + 1", "x y^2 + y + x^2 + 1"] ["x - 2 y - 1", "2 y^2 + 3 y + 2"],
      testCase "Examples 8.47 and 8.56: u = f₁ + f₂ + x reduces to x modulo the relations, and to Cohen's r modulo the basis" $ do
        let fs = ["2 x^3 y + 3 x^2 + 6", "5 x^2 + x + 3 y^2 + y + 1"]
            u = "2 x^3 y + 8 x^2 + 2 x + 3 y^2 + y + 7"
        dividesAs ["x", "y"] u fs (["1", "1"], "x")
        reducesModuloBasis ["x", "y"] u fs $
          "372290599/827018205 y - 9322645/55134547 y^2 - 71411452/275672735 y^3 - 3725088/21205595 y^5"
            <> " - 53116616/827018205 y^4 - 11653488/275672735 y^7 - 9735948/275672735 y^6 - 97071797/275672735"
        -- {f₆, f₈}, the basis after redundant polynomials are removed
        basisIs
          ["x", "y"]
          fs
          [ "-55134547/958770 x - 647416/266325 y^7 - 540886/266325 y^6 - 8071024/798975 y^5 - 26558308/7190775 y^4"
              <> " - 35705726/2396925 y^3 - 1864529/191754 y^2 + 372290599/14381550 y - 97071797/4793850",
            "900/3551 y^8 + 900/3551 y^7 + 1200/3551 y^6 + 550/10653 y^5 + 3475/3551 y^4 + 6500/3551 y^3"
              <> " - 55325/10653 y^2 - 5400/3551 y + 31125/3551"
          ],
      testCase "Example 8.48: both of Cohen's bases are the one reduced basis's ideal and leading monomials" $ do
        let fs = ["x y + x + z - 3", "x z + y + x^2 + 1", "y + z^2 + x + 2"]
            first' = ["y + z^2 + x + 2", "-2 y + 5 z + z^4 - 2 z^2 - 10", "-5 z^3 + 13 z^2 - z^6 - 2 z^4 + z^5 - 18 z + 20"]
            second' = ["y + z^2 + x + 2", "3 z + 6 y - 7 z^2 - z^4 + 5 z^3 + z^6 - z^5 + 10", "5/3 z^3 - 13/3 z^2 + 1/3 z^6 + 2/3 z^4 - 1/3 z^5 + 6 z - 20/3"]
        sameIdeal ["x", "y", "z"] fs first'
        sameIdeal ["x", "y", "z"] fs second',
      testCase "Examples 8.23 and 8.54: inconsistent relations have the basis {1}" $
        basisIs ["x", "y"] ["x y + x + 2 y + 3", "x y + 2 y + 1"] ["1"],
      testCase "Example 8.55: with √2 and √8, u reduces to 0 modulo either minimal polynomial and the dependence" $ do
        let u = "a1^2 + 2 a2^2 + a1^2 a2^2 - 8 a1 a2 - 2"
        dividesAs ["a1", "a2"] u ["a1^2 - 2", "a2^2 - 8"] (["a2^2 + 1", "4"], "-8 a1 a2 + 32")
        reducesModuloBasis ["a1", "a2"] u ["a1^2 - 2", "2 a1 - a2"] "0"
        reducesModuloBasis ["a1", "a2"] u ["a2^2 - 8", "2 a1 - a2"] "0",
      testCase "Examples 8.57 and 8.59: two circles meeting once; u reduces to 3 y − 6, and u² to 0" $ do
        let fs = ["x^2 - 2 x + y^2 - 4 y + 1", "x^2 + 4 x + y^2 - 4 y + 7"]
        basisIs ["x", "y"] fs ["-6 x - 6", "y^2 - 4 y + 4"]
        reducesModuloBasis ["x", "y"] "2 x + 3 y - 4" fs "3 y - 6"
        reducesModuloBasis ["x", "y"] "(2 x + 3 y - 4)^2" fs "0",
      testCase "the S-polynomial of Example 8.32 is x + y³ − 4 y up to sign" $
        sPolynomial (Multi.vars (map expr ["x", "y"])) (poly ["x", "y"] "x y - 1") (poly ["x", "y"] "x^2 + y^2 - 4") @?= poly @Lex ["x", "y"] "-x - y^3 + 4 y"
    ]

-- | The reduced basis, in lex order on the variables, is the given
-- polynomials made monic, in some order.
basisIs :: [Text] -> [Text] -> [Text] -> Assertion
basisIs vs fs expected =
  sortOn Multi.leadingTerm (groebnerBasis (layout vs) (map (poly @Lex vs) fs)) @?= sortOn Multi.leadingTerm (map (monicOf . poly vs) expected)

-- | The ideals agree and so do their leading monomials: the given
-- polynomials, which Cohen did not inter-reduce, have the reduced basis's.
sameIdeal :: [Text] -> [Text] -> [Text] -> Assertion
sameIdeal vs fs cohens = do
  let g = groebnerBasis (layout vs) (map (poly @Lex vs) fs)
      h = map (poly vs) cohens
  groebnerBasis (layout vs) h @?= g
  assertBool "each of Cohen's reduces to 0" (all (\p -> Multi.isZero (reduce (layout vs) p g)) h)

-- | Cohen's Figure 8.1's quotients and remainder.
dividesAs :: [Text] -> Text -> [Text] -> ([Text], Text) -> Assertion
dividesAs vs u fs (qs, r) = divide (layout vs) (poly @Lex vs u) (map (poly vs) fs) @?= (map (poly vs) qs, poly vs r)

-- | Reduce modulo the relations' basis.
reducesModuloBasis :: [Text] -> Text -> [Text] -> Text -> Assertion
reducesModuloBasis vs u fs r = reduce (layout vs) (poly @Lex vs u) (groebnerBasis (layout vs) (map (poly vs) fs)) @?= poly vs r

reducesTo :: [Text] -> Text -> [Text] -> Text -> Assertion
reducesTo vs u fs r = reduce (layout vs) (poly @Lex vs u) (map (poly vs) fs) @?= poly vs r

layout :: [Text] -> Multi.Vars Expr
layout = Multi.vars . map expr

expr :: Text -> Expr
expr = fst . eval std . parseInfix

-- | A polynomial over ℚ in the given variables, from infix, evaluated
-- first; zero if it is not one, which no expected value here is.
poly :: (MonomialOrder ord) => [Text] -> Text -> Multi Expr ord Q
poly vs t = fromMaybe S.zero (toPolynomial (layout vs) (expr t))

monicOf :: Multi Expr ord Q -> Multi Expr ord Q
monicOf p = Multi.scale (recip (Multi.leadingCoefficient p)) p

-- * The builtins

-- | Inputs whose answer this system reproduces, through the Wolfram Cloud
-- MCP (@$Version@ "15.0.1 for Linux x86 (64-bit) (July 2, 2026)"),
-- 2026-12-13, each input sent as an element of one unheld @List@; WL's
-- answer as it printed it.
answers :: [(Text, Text)]
answers =
  [ -- the milestone's criterion (§10)
    ("PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, {x, y}]", "{{1}, 1 + x}"),
    -- lex, ascending by leading monomial, primitive over ℤ, leading coefficient positive
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}]", "{-1 + 2*y^2, x - y}"),
    ("GroebnerBasis[{x y - 1, x^2 + y^2 - 4}, {x, y}]", "{1 - 4*y^2 + y^4, x - 4*y + y^3}"),
    ("GroebnerBasis[{x y + x + 1, x y^2 + y + x^2 + 1}, {x, y}]", "{2 + 3*y + 2*y^2, -1 + x - 2*y}"),
    ("GroebnerBasis[{x y + x + 2 y + 3, x y + 2 y + 1}, {x, y}]", "{1}"),
    ("GroebnerBasis[{x^2 - 2 x + y^2 - 4 y + 1, x^2 + 4 x + y^2 - 4 y + 7}, {x, y}]", "{4 - 4*y + y^2, 1 + x}"),
    ("GroebnerBasis[{x/2 + y/3, x y - 1}, {x, y}]", "{3 + 2*y^2, 3*x + 2*y}"),
    ("GroebnerBasis[{}, {x}]", "{}"),
    ("GroebnerBasis[{0}, {x}]", "{}"),
    ("GroebnerBasis[{0, x^2 - 1}, {x}]", "{-1 + x^2}"),
    ("GroebnerBasis[{3}, {x}]", "{1}"),
    ("GroebnerBasis[{2 x - 4}, {x}]", "{-2 + x}"),
    ("GroebnerBasis[{x + 1/2}, {x}]", "{1 + 2*x}"),
    -- the forms of the arguments
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}]", "{-1 + 2*y^2, x - y}"),
    ("GroebnerBasis[{x^2 == 1 - y^2, x == y}, {x, y}]", "{-1 + 2*y^2, x - y}"),
    ("GroebnerBasis[x^2 - 1, x]", "{-1 + x^2}"),
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {y, x}]", "{-1 + 2*x^2, -x + y}"),
    ("GroebnerBasis[{Sin[t]^2 + Cos[t]^2 - 1, Sin[t] - Cos[t]}, {Sin[t], Cos[t]}]", "{-1 + 2*Cos[t]^2, -Cos[t] + Sin[t]}"),
    -- the orders
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}, MonomialOrder -> Lexicographic]", "{-1 + 2*y^2, x - y}"),
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}, MonomialOrder -> DegreeReverseLexicographic]", "{x - y, -1 + 2*y^2}"),
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}, MonomialOrder -> DegreeLexicographic]", "{x - y, -1 + 2*y^2}"),
    -- other variables follow the given ones, in canonical order, as variables
    ("GroebnerBasis[{a x + y, x - 1}, {x, y}]", "{a + y, -1 + x}"),
    ("GroebnerBasis[{a x + y, x - b}, {x, y}]", "{a*b + y, -b + x}"),
    ("GroebnerBasis[{a x, x - 1}, {x}]", "{a, -1 + x}"),
    ("GroebnerBasis[{a x - 1, b x - 1}, {x}]", "{a - b, -1 + b*x}"),
    ("GroebnerBasis[{a x + y, b x + y}, {x, y}]", "{a*y - b*y, b*x + y, a*x + y}"),
    ("GroebnerBasis[{y^2 + a x, x y}, {x, y}]", "{y^3, a*x + y^2, x*y}"),
    ("GroebnerBasis[{x^2 + a y, y^2 + a x}, {x, y}, MonomialOrder -> DegreeReverseLexicographic]", "{a*x + y^2, x^2 + a*y}"),
    ("GroebnerBasis[{x^2 + a y, y^2 + a x, a^2 - 1}, {x, y, a}, MonomialOrder -> DegreeReverseLexicographic]", "{-1 + a^2, a*x + y^2, x^2 + a*y}"),
    -- elimination
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}, {x}]", "{-1 + 2*y^2}"),
    ("GroebnerBasis[{x + y, x - y}, {x, y}, {}]", "{y, x}"),
    ("GroebnerBasis[{x + y + z, x - y, z^2 - 1}, {x, y, z}, {x, y}]", "{-1 + z^2}"),
    ("GroebnerBasis[{x - y^2 - z, x^2 - y, z^3 - y z}, {y, z}, {x}]", "{2*z^6 + z^9, y*z - z^3, -y + y^4 + z^2 + 2*z^5}"),
    ("GroebnerBasis[{x - y^2 - z, x^2 - y, z^3 - y z}, {z, y}, {x}]", "{4*y^3 - 5*y^6 + y^9, -y^5 + y^8 + 6*y^3*z, -y + y^4 + 2*y^2*z + z^2}"),
    -- PolynomialReduce is Cohen's Figure 8.1
    ("PolynomialReduce[x^3 + 2 x^2 y - 5 x + y^3 - 3 y, {x y - 1, x^2 + y^2 - 4}, {x, y}]", "{{2*x - y, x}, x - 4*y + y^3}"),
    ("PolynomialReduce[x^3 + 2 x^2 y - 5 x + y^3 - 3 y, {x^2 + y^2 - 4, x y - 1}, {x, y}]", "{{x + 2*y, -y}, -x + 4*y - y^3}"),
    ("PolynomialReduce[2 x^3 + 3 x^2 y + x^2 + 2 y^3 + 4 y + 1, {x y - 1, x^2 + y^2 - 4}, {x, y}]", "{{3*x - 2*y, 1 + 2*x}, 5 + 11*x + 2*y - y^2 + 2*y^3}"),
    ("PolynomialReduce[x^3 y^2 + x^2 y^3 + x y^4 - 5 x y^2, {x y - 1, x^2 + y^2 - 4}, {x, y}]", "{{x - 4*y + x^2*y + x*y^2 + y^3, 0}, x - 4*y + y^3}"),
    ("PolynomialReduce[x^3 y^2 + x^2 y^3 + x y^4 - 5 x y^2, {x^2 + y^2 - 4, x y - 1}, {x, y}]", "{{x*y^2 + y^3, -y}, -y + 4*y^3 - y^5}"),
    ("PolynomialReduce[2 x + 3 y - 4, {1 + x, 4 - 4 y + y^2}, {x, y}]", "{{2, 0}, -6 + 3*y}"),
    ("PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, {y, x}]", "{{1}, 1 + x}"),
    ("PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, {x, y}, MonomialOrder -> DegreeReverseLexicographic]", "{{1}, 1 + x}"),
    ("PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, x]", "{{1}, 1 + x}"),
    ("PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}]", "{{1}, 1 + x}"),
    ("PolynomialReduce[x^2 + 1, x + 1, {x}]", "{{-1 + x}, 2}"),
    ("PolynomialReduce[3 x^2 + 2, {2 x + 1}, {x}]", "{{-3/4 + (3*x)/2}, 11/4}"),
    ("PolynomialReduce[x^2, {}, {x}]", "{{}, x^2}"),
    ("PolynomialReduce[0, {x}, {x}]", "{{0}, 0}"),
    ("PolynomialReduce[Sin[t]^2, {Sin[t]^2 + Cos[t]^2 - 1}, {Sin[t], Cos[t]}]", "{{1}, 1 - Cos[t]^2}"),
    -- an equation is no polynomial: WL leaves these unevaluated, with ::poly
    ("PolynomialReduce[x, {x == 1}, {x}]", "PolynomialReduce[x, {x == 1}, {x}]"),
    ("GroebnerBasis[{x^2 - 1, x == y == z}, {x, y, z}]", "GroebnerBasis[{-1 + x^2, x == y == z}, {x, y, z}]"),
    -- and neither is a conjunction, a disjunction or an inequation, while
    -- another relation, or one inside a function, is a variable
    ("GroebnerBasis[{y, (x || y)^2 + 1}]", "GroebnerBasis[{y, 1 + (x || y)^2}]"),
    ("PolynomialReduce[x && y, {x}, {x}]", "PolynomialReduce[x && y, {x}, {x}]"),
    ("GroebnerBasis[{x < 1, y}, {x, y}]", "{x < 1, y}"),
    ("GroebnerBasis[{x - 1, f[x && y]}, {x}]", "{f[x && y], -1 + x}"),
    -- other variables are coefficients, from ℚ of them
    ("PolynomialReduce[x, {a x - 1}, {x}]", "{{a^(-1)}, a^(-1)}"),
    ("PolynomialReduce[x^2 + a x + b, {x - c}, {x}]", "{{a + c + x}, b + a*c + c^2}"),
    ("PolynomialReduce[x y, {x - 1}, {x}]", "{{y}, y}"),
    ("PolynomialReduce[x y, {y Sqrt[x] - 2}, {y}]", "{{Sqrt[x]}, 2*Sqrt[x]}"),
    -- a reciprocal unrelated to every other variable is a coefficient
    ("PolynomialReduce[1/x + y, {y - 1}, {y}]", "{{1}, 1 + x^(-1)}"),
    ("PolynomialReduce[Sqrt[x] y^2, {Sqrt[x] y - 1}, {y}]", "{{1/Sqrt[x] + y}, 1/Sqrt[x]}"),
    -- a power with an integer coefficient in its exponent is a variable
    ("GroebnerBasis[{E^(2 x) + y, y^2 - 2}, {y}]", "{-2 + E^(4*x), E^(2*x) + y}"),
    ("GroebnerBasis[{2^x - 3}]", "{-3 + 2^x}"),
    ("PolynomialReduce[E^(-x) + y, {y - 1}, {y}]", "{{1}, 1 + E^(-x)}"),
    ("PolynomialReduce[y^3, {x^(-1) y^2 - 1, E^(-z) y - 2}, {y}]", "{{x*y, E^z*x}, 2*E^z*x}"),
    ("PolynomialReduce[x y + y^2, {x - y}, {x, y}]", "{{y}, 2*y^2}"),
    ("PolynomialReduce[x^2 y + a x, {2 x + 3}, {x}]", "{{(2*a - 3*y)/4 + (x*y)/2}, (-3*(2*a - 3*y))/4}"),
    -- modulo a prime: monic, residues in [0, p), the sign of the modulus dropped
    ("GroebnerBasis[{x^2 + y^2 - 1, x - y}, {x, y}, Modulus -> 7]", "{3 + y^2, x + 6*y}"),
    ("GroebnerBasis[{2 x - 1, y^2 - x/3}, {x, y}, Modulus -> 7]", "{1 + y^2, 3 + x}"),
    ("GroebnerBasis[{x^2 - 1}, {x}, Modulus -> -7]", "{6 + x^2}"),
    ("GroebnerBasis[{x^2 - 1}, {x}, Modulus -> 0]", "{-1 + x^2}"),
    ("GroebnerBasis[{x^2 + a}, {x}, Modulus -> 5]", "{a + x^2}"),
    ("GroebnerBasis[{7 x - 1, y}, {x, y}, Modulus -> 7]", "{1}"),
    ("PolynomialReduce[x^3 + 5 x, {3 x - 1}, {x}, Modulus -> 7]", "{{3 + 4*x + 5*x^2}, 3}")
  ]

-- | Inputs where this system departs from WL, each recorded in §6.5 and
-- left unevaluated: a reciprocal among the generalized variables, which WL
-- reads as a variable related to its base's positive power; two powers of
-- one base; a coefficient that is a power of a variable's base; a
-- composite modulus; and a modulus with parameters.
departures :: [(Text, Text)]
departures =
  [ ("GroebnerBasis[{1/x + y, x - 1}, {x, y}]", "{1 + y, -1 + x, -1 + x^(-1)}"),
    ("GroebnerBasis[{E^(-x) - 2, y - 1}]", "{-1 + 2*E^x, -2 + E^(-x), -1 + y}"),
    ("GroebnerBasis[{a^(-2 b) - 1, c}]", "{-1 + a^(2*b), a^(-b) - a^b, c}"),
    ("PolynomialReduce[E^(-x) + 1, {E^(-x) - 2}]", "{{1 + E^x}, 2 + 2*E^x}"),
    ("PolynomialReduce[1/x + y, {y - 1}]", "{{1}, 1 + x^(-1)}"),
    -- GroebnerBasis relates a reciprocal to its base with variables given
    -- too, though the relation shows only at times
    ("GroebnerBasis[{1/x + y}, {y}]", "{x^(-1) + y}"),
    ("GroebnerBasis[{1/x + y, y^2 - 2}, {y}]", "{-1 + 2*x^2, x^(-1) - 2*x, 2*x + y}"),
    -- two powers of one base, which WL relates
    ("GroebnerBasis[{E^x - 2, E^(-x) - 1}, {E^x}]", "{1}"),
    ("GroebnerBasis[{Sqrt[x] - 1, x - 2}, {x}]", "{1}"),
    ("GroebnerBasis[{E^x - 2, E^(x + 1) - 1}]", "{1}"),
    -- a power with a fractional exponent, which WL ties to its base's
    ("GroebnerBasis[{E^(x/2) - 2}]", "{-2 + E^(x/2), 4 - E^x}"),
    ("GroebnerBasis[{x^(3/2) - 8}]", "{-64 + x^3, 8*Sqrt[x] - x^2}"),
    ("GroebnerBasis[{Sqrt[2] x - 1}, {x}]", "{-Sqrt[2] + 2*x}"),
    ("GroebnerBasis[{Sqrt[x] + y}, {y}]", "{Sqrt[x] + y}"),
    -- a coefficient that is a power of a variable's base, which WL does not
    -- divide by
    ("PolynomialReduce[x^2, {Sqrt[x] - 2}, {x}]", "{{0}, x^2}"),
    -- WL answers {3 + x^2}; ℤ/4 is no field
    ("GroebnerBasis[{x^2 - 1}, {x}, Modulus -> 4]", "{-1 + x^2}"),
    -- WL answers {{1 + x}, 1 + a}; no 𝔽ₚ(params)
    ("PolynomialReduce[x^2 + a, {x - 1}, {x}, Modulus -> 5]", "{{1 + x}, 1 + a}")
  ]
