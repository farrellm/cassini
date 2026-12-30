# Revision history for cassini

The changelog is written as changes land, not at release (DESIGN.md §2.9).

## Unreleased

* The inverse hyperbolic functions `ArcSinh`, `ArcCosh`, `ArcTanh`, `ArcCoth`, `ArcSech` and `ArcCsch`: real
  special values, the infinities at `±1` and 0, parity, `Sinh[ArcSinh[x]]` and the other five, and
  derivatives in WL's forms. Values that need `I`, such as `ArcCosh[0]`, stay unevaluated (DESIGN.md §4.11, D21).
* `PrimeQ[3317044064679887385961981]` is `False`, where it was `True`: the number is the least composite
  that passes the 13 witnesses `PrimeQ` used. From it on the witnesses are the 25 primes below 100, so
  `FactorInteger` factors it and `Factor` refuses it as a modulus (DESIGN.md §4.15, regression 0254).
* `FactorInteger` takes about a quarter less time on a number with two large prime factors, omitting the
  differences Brent's §7 shows are redundant (DESIGN.md §4.15).
* Buchberger's algorithm also drops a waiting pair by Gebauer and Möller's criterion B where that does not
  raise the sugar, the "fussy" form of Giovini et al. (DESIGN.md §6.1).
* `GroebnerBasis` in lexicographic order finds the basis in degree reverse lexicographic order and
  converts it, where the ideal has dimension zero (DESIGN.md §6.1, `Cassini.Groebner.Convert`). The
  answers are the same; katsura-5, which ran past two minutes, takes 0.3 s. Lexicographic order is
  tried first, and each order has a budget, so that an ideal easy there and hard in a degree order
  still finishes.
* Benchmarks of two Gröbner bases in lex (`bench/Bench/Groebner.hs`, DESIGN.md §8.5), cyclic-5 and
  katsura-4, whose allocation rises by over 10% if criterion B or its restriction is lost.
* `Together` and `Factor` leave `Infinity^(-1 + n)` in a sum, whose split made the sum 0, and a power such as
  `2^(-10^10 + n)`, whose split computed `2^(10^10)` (DESIGN.md §6.5, regression 0253).
* `Cancel` cancels a factor `x^(a + b)` with a sum that has `x^(-a - b)` in every term, as in WL, so
  `Cancel[(x^(-a - b) y + x^(-a - b) z)/x^(-a - b)]` is `y + z` (DESIGN.md §6.5, regression 0252).
* `Together` leaves `0^(-1 + n)` in a sum as it is, as in WL, where splitting it divided by zero
  (DESIGN.md §6.5, regression 0251).
* The polynomial builtins write out a sum nested in an exponent with the coefficient ±1, so they relate
  `E^(2 a + 2 (b + c))` to its square and its reciprocal, as in WL (DESIGN.md §5.1, regression 0250).
* `Together`, `Factor` and `FactorSquareFree` read `E^(a - b)` in a sum as `E^a/E^b`, as in WL, so
  `Together[y + E^(a - b)]` is `(E^a + E^b y)/E^b` whatever the names are, where it was its input and
  `Together[y + E^(b - a)]` was `E^(-a + b) (1 + E^(a - b) y)` (DESIGN.md §6.5, regression 0249).
* `Exponent` is unevaluated where a whole term is a power with the form in its exponent, as in WL:
  `Exponent[E^(a - x) + x, x]` and `Exponent[E^x + x, x]` were 1, though `Exponent[E^(z - x) + x, x]`
  was unevaluated (DESIGN.md §6.5, regression 0248).
* `GroebnerBasis` and `PolynomialReduce` still take `x^(2 a + 2 b)` for a variable where it is named, as in WL, now
  that it is read as the square of `x^(a + b)`: `GroebnerBasis[{x^(2 a + 2 b) - y, y - 2}, {x^(2 a + 2 b), y}]` is
  `{-2 + y, -2 + x^(2 a + 2 b)}` (DESIGN.md §6.5, regression 0247).
* `Cancel` still cancels a factor `x^(-a - b)` with a sum that has it in every term, as in WL, now that it reads
  the factor as a reciprocal, and cancels `E^(-x)` so too: `Cancel[E^-x y/(E^-x y + E^-x z)]` is `y/(y + z)`,
  where it was its input (DESIGN.md §6.5, regression 0245).
* `Collect` still finds a form that is a product with `x^(2 (a + b))` in it as it is written, as in WL, so
  `Collect[x^(2 (a + b)) z + x^c, x^(2 (a + b)) z, h]` is `x^(2 (a + b)) z h[1] + h[x^c]`
  (DESIGN.md §6.5, regression 0246).
* `GroebnerBasis` reads `x^(-2 a - 2 b)` as the square of `x^(-a - b)`, which WL does not, so
  `GroebnerBasis[{x^(-a - b) + y, x^(-2 a - 2 b) - 2}]` is `{-2 + y^2, x^(-a - b) + y}`
  (DESIGN.md §6.5, regression 0244).
* The polynomial builtins read `x^(2 (-a - b))` as a power of `x^(a + b)`, as they read `x^(-2 a - 2 b)`,
  so `Factor[x^(2 (-a - b)) + 2 x^(-a - b) + 1]` is `x^(-2 a - 2 b) (1 + x^(a + b))^2`, as in WL
  (DESIGN.md §5.1, regression 0241).
* `Exponent` reads a power such as `E^(1 - x)` as a coefficient where it is not a whole term, as in WL, so
  `Exponent[x^2 E^(1 - x), x]` and `Exponent[x^2 E^(-x), x]` are 2 (DESIGN.md §6.5, regression 0242).
* `PolynomialReduce` still reads `x^(-a - b)` as a variable, as `GroebnerBasis` does and as in WL, so
  `PolynomialReduce[x^(-a - b) + y, {y - 1}]` is `{{1}, 1 + x^(-a - b)}` (DESIGN.md §6.5, regression 0243).
* `Cancel` cancels a sum with the reciprocal of a symbolic power in it, as in WL, so
  `Cancel[(E^-x y + y)/(E^-x + 1)]` is `y`, where it was its input (DESIGN.md §6.5, regression 0238).
* `Coefficient`, `Exponent` and `Collect` find a form written as a multiple of a sum, as in WL, so
  `Coefficient[(x^(a + b))^2 y, x^(2 (a + b))]` is `y`, not 0 (DESIGN.md §6.5, regression 0239).
* `GroebnerBasis` still reads a lone `x^(-a - b)` as a variable, as in WL, now that the polynomial
  builtins read it as a reciprocal (DESIGN.md §6.5, regression 0240).
* The polynomial builtins read `E^(-x + y)` as the reciprocal of `E^(x - y)`, as they read `E^(-(x - y))`,
  so `Together[1/(1 + E^(x - y)) + 1/(1 + 1/E^(x - y))]` is 1, as in WL (DESIGN.md §5.1, regression 0237).
* An integer power of a power distributes the `-1` left over a sum in its exponent where the exponent is
  a multiple of the sum, as in WL, so `(x^((a + b)/2))^2 (x^((a + b)/2))^-2` is 1, where it was
  `x^(a + b - (a + b))` (DESIGN.md §4.6, regression 0236).
* An integer power of a power multiplies a sum in its exponent term by term, as in WL, so
  `x^(a + b)/x^(a + b)` is 1, where it was `x^(a + b - (a + b))`, and `(x^(a + b))^2` is
  `x^(2 a + 2 b)`, where it was `x^(2 (a + b))` (DESIGN.md §4.6, regression 0234). Nine more Rubi
  problems are solved, whose answers it could not decide.
* The polynomial builtins read `x^(2 a + 2 b)` as `(x^(a + b))^2` and `x^(-a - b)` as its reciprocal, as
  in WL, so `Factor[x^(2 a + 2 b) - 1]` is `(x^(a + b) - 1) (x^(a + b) + 1)`, where it was its input; and
  `Denominator[x^(-a - b)]` is `x^(a + b)`, where it was `x^(-(-a - b))` (DESIGN.md §5.1, regression 0235).
* `Expand` and `Collect` distribute the exponent of a power that expanding makes, as `ExpandAll` does,
  so `Expand[(y + x^(1 + n))^2 - x^(2 + 2 n)]` is `2 x^(1 + n) y + y^2`, where `x^(2 (1 + n))` was left
  and did not cancel (DESIGN.md §4.12, regression 0231).
* `Collect` keeps a factor of a product whole that has the form only under a root, as in WL, so
  `Collect[x (1 + Sqrt[1 + x])^2, x, h]` is `x h[(1 + Sqrt[1 + x])^2]`, where the square was expanded,
  and `Collect[x (a + b)/Sqrt[1 + x], x, h]` is `x h[(a + b)/Sqrt[1 + x]]`, where the input came back
  without `h` (DESIGN.md §4.12, regression 0232).
* `Collect` finds a symbolic power that is a later form as that form, as in WL, so
  `Collect[a x^(1 + n) + b x, {x, x^(1 + n)}, h]` is `x^(1 + n) h[a] + x h[b]`, where the first form was
  taken out of it (DESIGN.md §4.12, regression 0233).
* `FreeQ` finds a form in a run of a `Flat` head's arguments, as in WL, so `FreeQ[a + b + c, a + c]`
  and `FreeQ[a b c, a _]` are `False`, where they were `True` (DESIGN.md §4.5.3, regression 0228).
* `Collect` tells a power of the form that the input has from one that expanding makes, as in WL, so
  `Collect[(Sqrt[x] + x^n)^2 + c x^(1/2 + n), x, h]` is `x h[1] + Sqrt[x] h[2 x^n] + h[x^(2 n) + c x^(1/2 + n)]`,
  where the second term kept the first's `x^(1/2 + n)` in a coefficient; and it takes the whole part out
  of a fraction in a symbolic exponent, so `Collect[c x^(3/2 + m) + d x^(1/2 + n), x, h]` is
  `x h[c x^(1/2 + m)] + h[d x^(1/2 + n)]` (DESIGN.md §4.12, regressions 0229 and 0230).
* `Collect` finds a power of the form that expanding merged into another, as in WL, so
  `Collect[(Sqrt[x] + x^n)^2, x, h]` is `x h[1] + Sqrt[x] h[2 x^n] + h[x^(2 n)]`, where `x^(1/2 + n)`
  stayed in a coefficient, and `Collect[(y + E^(a + b))^2, E^(a + b), h]` has a group for
  `E^(2 a + 2 b)`; and by a pattern it takes a root of a sum for a form, so
  `Collect[a (1 + x)^(3/2) + b (1 + x)^(3/2), _Power, h]` is `(1 + x)^(3/2) h[a + b]`, where nothing was
  collected (DESIGN.md §4.12, regressions 0223 to 0225).
* `Collect` by a root of a sum finds it in a symbolic exponent, as in WL, so
  `Collect[a (1 + x)^(1/2 + n), Sqrt[1 + x], h]` is `Sqrt[1 + x] h[a (1 + x)^n]`, where it was a
  coefficient (DESIGN.md §4.12, regression 0227).
* `ExpandAll` expands the exponents that expanding makes, so `ExpandAll[(y + x^(1 + n))^2 - x^(2 + 2 n)]`
  is `2 x^(1 + n) y + y^2`, where `x^(2 (1 + n))` was left and did not cancel (DESIGN.md §4.12,
  regression 0226).
* `Collect` keeps a factor of a product whole that has the form only in a symbolic exponent, as in WL,
  so `Collect[(1 + E^x)^2 x, x, h]` is `x h[(1 + E^x)^2]`, where the square was expanded; it takes the
  form out of a multiple of a sum in an exponent, so `Collect[a x^(2 (1 + n)) + b x, x, h]` is
  `x h[b] + x^2 h[a x^(2 n)]`; and it splits a sum's power with an integer in a symbolic exponent, so
  `Collect[(1 + x)^(1 + n), x, h]` is `h[(1 + x)^n] + x h[(1 + x)^n]`. The last two left the form in a
  coefficient (DESIGN.md §4.12, regressions 0220 to 0222).
* `Collect` leaves a sum whole that has the form only in a function's arguments, as in WL, so
  `Collect[(1 + f[x])^2 + x, x, h]` is `x h[1] + h[(1 + f[x])^2]`, where the square was expanded; and
  it finds a root of a product beside the product itself, so
  `Collect[a Sqrt[x y] + b Sqrt[x y] + x y, {x y, Sqrt[x y]}, h]` is `x y h[1] + Sqrt[x y] h[a + b]`,
  where the roots stayed in one coefficient (DESIGN.md §4.12, regressions 0217 and 0218).
* `Collect` by a root of a sum counts only that sum's fractional powers, as in WL, so
  `Collect[a (1 + x) + b (1 + x), Sqrt[1 + x], h]` is `h[a (1 + x) + b (1 + x)]`, where it gave
  `(1 + x) h[a + b]`, and `Collect[a (1 + x) + b Sqrt[1 + x], Sqrt[1 + x], h]` is
  `Sqrt[1 + x] h[b] + h[a + a x]` (DESIGN.md §4.12, regression 0219).
* `Expand` by a pattern keeps a sum free of it whole in a product of three factors or more, so
  `Expand[(a + b) (1 + x) z, x]` is `(a + b) z + (a + b) x z`, where it gave `a z + b z + (a + b) x z`;
  and a pattern with blanks is matched again in what it gave, so `Expand[(1 + x)^2 (1 + y)^2, _Plus]`
  is fully expanded, where a product of two sums was left (DESIGN.md §4.12, regressions 0211 and
  0212).
* `Collect` leaves an improper root whole unless a lower root of the same sum is beside it, so
  `Collect[(1 + x)^(3/2) (a + x), x]` is `a (1 + x)^(3/2) + x (1 + x)^(3/2)`; and by a sum it no
  longer counts a root of the sum as its power or stops at one in a denominator, so
  `Collect[a Sqrt[1 + x] + b (1 + x), 1 + x, h]` is `h[a Sqrt[1 + x]] + (1 + x) h[b]` (DESIGN.md
  §4.12, regressions 0213 and 0214).
* `Exponent` expands a sum that two roots multiply into before it reads the exponents, so
  `Exponent[Sqrt[1 + x] (y Sqrt[1 + x] + z) - x y, x]` is `1/2`, where it counted the `x y` that
  cancels and was 1 (DESIGN.md §6.5, regression 0216).
* `Exponent[Sqrt[1 + Sqrt[E^x]], E^x]` is 0, as in WL, where it was `1/4` (DESIGN.md §6.5,
  regression 0215).
* `Collect` finds a product form before it expands anything, as in WL, so `Collect[(x y + z)^2, x y, h]`
  is `x^2 y^2 h[1] + x y h[2 z] + h[z^2]`, where `x^2 y^2` stayed in a coefficient, and
  `Collect[a x y + b x, {x, x y}]` finds `x y` too; and its third argument is applied where the form
  is a number, so `Collect[a x + b x, 2, h]` is `h[a x + b x]`, where it was dropped (DESIGN.md
  §4.12, regressions 0208 and 0209).
* `Expand[e, patt, {}]` and `Collect[e, x, h, {}]` are evaluated, an empty list of options being none,
  where they stayed as they were (DESIGN.md §4.12, regression 0210).
* `Collect` finds a form that is a sum inside a longer sum, as in WL, so
  `Collect[a (x + y + z) + b (x + y), x + y]` is `(a + b) (x + y) + a z`, where it returned its
  input (DESIGN.md §4.12, regression 0207).
* `Collect` takes the form out of a sum that two roots multiply into, so
  `Collect[(1 + Sqrt[1 + x])^3, x]` leaves no `x` in a coefficient; takes no number for a power of a
  root of it, so `Collect[2 a + Sqrt[2] b, Sqrt[2], h]` is `h[2 a] + Sqrt[2] h[b]`; and stays
  unevaluated for a list of options in the form's place. `Expand` splits a fractional power above 1
  of a power of a sum or a product with one, such as `((1 + x)^2)^(3/2)` (DESIGN.md §4.12,
  regressions 0202 to 0205).
* `Exponent` counts the degree of a sum that two roots multiply into, so
  `Exponent[Sqrt[1 + x] (y Sqrt[1 + x] + z), x]` is 1, not `1/2` (DESIGN.md §6.5, regression 0206).
* `Expand` and `ExpandAll` by an empty list, such as `Expand[(a + b) (c + x), {}]`, expand fully,
  as in WL, where they left every part alone (DESIGN.md §4.12, regression 0201).
* `Exponent` counts a non-integer power as its exponent times its base's degree, as WL does:
  `Exponent[Sqrt[1 + x], x]` is `1/2` and `Exponent[(1 + x)^n, x]` is `n`, where both were 0, and
  `Exponent[1/Sqrt[1 + x], x]` is `-1/2`, where it stayed unevaluated (DESIGN.md §6.5,
  regression 0182).
* `Collect`, `ExpandAll` and `Expand`'s second argument, in WL 15.0.1's forms:
  `Collect[a x + b x + c, x]` is `c + (a + b) x`, `ExpandAll[Sin[(1 + x)^2]]` is
  `Sin[1 + 2 x + x^2]`, and `Expand[(a + b) (c + x), x]` is `(a + b) c + (a + b) x`
  (DESIGN.md §4.12).
* `Collect`, `ExpandAll` and `Expand` thread a list only in a well-formed call, so `Collect[{a, b}]`
  gives one `Collect::argbu` and stays as it is, not `{Collect[a], Collect[b]}`; `ExpandAll` no
  longer counts an option as an argument for `ExpandAll::argt`; `Collect` gives `Indeterminate`
  with `Infinity::indet` where it met one, and takes no number a pattern matches for a form, so
  `Collect[2 a + 2 b, _Integer]` is `2 a + 2 b`. `Collect` returned its input whole for any term
  with a negative exponent or a reciprocal that held the variable, such as `E^-x` or `1/f[x]`; now
  only a form's base under a negative numeric exponent, outside every function, does that, as in
  WL (DESIGN.md §4.12, regressions 0180 and 0181).
* `Collect`, `Expand` and `ExpandAll` find a form with a held argument, so
  `Collect[a Hold[x] + b Hold[x], Hold[x]]` is `(a + b) Hold[x]`; `Collect` takes no option for a
  form, and collects `E^(2 x)` by `E^x`; `ExpandAll[E^-x/(1 + z)]` is `1/(E^x + E^x z)`; and
  `Exponent[Sqrt[1 + E^x], E^x]` is 0 again, as in WL (DESIGN.md §4.12, §6.5, regressions 0183 to
  0187).
* `Collect` takes a form with a number in it, so `Collect[a + 2 x, 2 x, h]` is `h[a] + 2 x h[1]`,
  where it stayed unevaluated; and `Expand` and `ExpandAll` expand a fractional power above 1, so
  `Expand[(1 + x)^(3/2)]` is `Sqrt[1 + x] + x Sqrt[1 + x]` (DESIGN.md §4.12, regressions 0188 and
  0189).
* `Collect` leaves out a group whose terms cancel, where its third argument gave `h[0] x`; takes a
  power that a pattern matches for its base, so `Collect[a x^2 + b x^2 + x^4, _^2, h]` is
  `h[a + b] x^2 + h[1] x^4`; and takes the form out of an exponent that is a sum, so
  `Collect[a x^(1 + n) + b x^(1 + n), x]` is `x (a x^n + b x^n)` (DESIGN.md §4.12, regressions 0190
  to 0192).
* `Integrate` gives one term for a fractional power of a linear argument again:
  `Integrate[(a + b x)^(7/3), x]` was a sum of nested terms once `Expand` expanded such a power
  (DESIGN.md §6.2, regression 0193).
* `ExpandAll` keeps a negative sum in an exponent expanded, so `ExpandAll[E^(-x - y) z]` is
  unchanged, where it gave `E^(-(x + y)) z`; and `Collect` by a power whose exponent is a sum takes
  no multiple of it, so `Collect[a E^(2 x + 2 y) + b E^(2 x + 2 y), E^(x + y)]` is its input, where
  it gave `(a + b) E^(2 (x + y))` (DESIGN.md §4.12, regressions 0194 and 0195).
* `Expand` and `ExpandAll` find a sum or product pattern inside a longer one, so
  `Expand[(a + b) (c + x y z), x y]` is `(a + b) c + (a + b) x y z`; a list of options in the last
  place leaves `Expand`, `ExpandAll` and `Collect` unevaluated, where `Expand` took it for a pattern
  and `Collect` for the coefficients' head; and `Collect` by a pattern that matches a product
  groups by that product (DESIGN.md §4.12, regressions 0196 to 0198).
* `Collect` no longer finds a form that has an earlier product or sum form in a function's
  arguments: `Collect[a f[x y] + b f[x y], {x y, f[x y]}]` is its input, as in WL, where it gave
  `(a + b) f[x y]` (DESIGN.md §4.12, regression 0199).
* `ExpandAll` no longer splits a power of 0 over its exponent's negative terms, as WL does not:
  `ExpandAll[y 0^-x]` put `0^0` in the numerator and was `Indeterminate`, and
  `ExpandAll[0^-x/(1 + z)]` was `1/(0^x + 0^x z)` where WL gives its input (regression 0200).
* `GroebnerBasis` and `PolynomialReduce` no longer let an exponent wrap past a machine word:
  `PolynomialReduce[x^(2^63) y, {y - x^(2^63)}, {y, x}]` had the remainder 1 for `x^(2^64)`. Such a
  call stays unevaluated (DESIGN.md §6.1, regression 0177).
* `GroebnerBasis` read a numeric quantity such as `Pi` or `Log[2]` as a variable, so
  `GroebnerBasis[{Pi x - 1, x - 1}]` gave a basis of two where WL answers `{1}`. A constant symbol
  is now a coefficient, independent of the others as in WL, and the answers whose written form WL
  fixes are given: `{1}`, `{}` after elimination, and a basis of one polynomial. Other bases with
  a constant, and any with a compound one such as `Log[2]`, stay unevaluated (DESIGN.md §6.5,
  regressions 0178 and 0179).
* `Degree`, `GoldenRatio`, `EulerGamma`, `Catalan`, `Glaisher` and `Khinchin` have WL's
  attribute `Constant`, so `Variables` and the polynomial builtins read them as numbers:
  `Variables[GoldenRatio x]` is `{x}`, from `{GoldenRatio, x}`.
* `PolynomialReduce` no longer divides by a coefficient that is 0 but does not look it, such as
  `(Sqrt[2] - 1) (Sqrt[2] + 1) - 1` or `Sin[a]^2 + Cos[a]^2 - 1`, which gave infinities; a
  coefficient that `isZero` shows to be 0 is dropped (DESIGN.md §6.5, regression 0172).
* `PolynomialReduce` with no variables given reads a numeric quantity as a coefficient, as WL does:
  `PolynomialReduce[Sqrt[2] x, {x - Sqrt[2]}]` is `{{Sqrt[2]}, 2}`, from `{{-x}, x^2}`
  (DESIGN.md §6.5, regression 0173).
* `GroebnerBasis` and `PolynomialReduce` read options in a list, which they took for variables, and
  the first of two options for one name counts, not the last, as in WL (DESIGN.md §6.5,
  regression 0174).
* `GroebnerBasis` stays unevaluated when a variable to eliminate is a power related to one in the
  polynomials, such as `E^x` and `E^(x + 1)`, which it left uneliminated (DESIGN.md §6.5,
  regression 0175), and both builtins when a list is among the polynomials, which they read as a
  variable (regression 0176).
* `GroebnerBasis` read a power with a fractional exponent as an independent variable, so
  `GroebnerBasis[{E^(x/2) - 2}]` gave `{-2 + E^(x/2)}` where WL 15.0.1 ties it to `E^x` and
  answers `{-2 + E^(x/2), 4 - E^x}`; `Sqrt[x]`, `x^(3/2)` and `Sqrt[2]` likewise. Each now
  leaves it unevaluated, as a reciprocal does (DESIGN.md §6.5, regression 0171).
* Buchberger's algorithm prunes each new element's pairs by Gebauer and Möller's criteria M and F,
  in place of Geddes's chain criterion, and leaves their criterion B out, which made lex 25 times
  slower (DESIGN.md §6.1): katsura-4 in lex takes 0.12 s, from 1.2 s, and the degree orders are
  unchanged or faster (§8.5).
* `GroebnerBasis` and `PolynomialReduce` read a conjunction, a disjunction or an inequation among
  the generalized variables as a variable, so `GroebnerBasis[{y, (x || y)^2 + 1}]` gave a basis;
  WL 15.0.1 calls it no polynomial. These and an equation now leave either unevaluated with
  `::poly`, or `::poly2` for `PolynomialReduce`'s first argument, as in WL (DESIGN.md §6.5,
  regression 0169).
* `GroebnerBasis` and `PolynomialReduce` no longer answer wrongly when a variable is a power with a
  symbolic negative exponent, two powers of one base share an exponent term, or a coefficient is a
  power of a variable's base. `GroebnerBasis[{E^(-x) - 2, y - 1}]` gave `{-1 + y, -2 + E^(-x)}`,
  `GroebnerBasis[{E^x - 2, E^(x + 1) - 1}]` a basis of two, and
  `PolynomialReduce[x^2, {Sqrt[x] - 2}, {x}]` `{{x^2/(-2 + Sqrt[x])}, 0}`, where WL relates the
  powers; each is now unevaluated (DESIGN.md §6.5, regression 0168). A reciprocal that is a
  coefficient of `PolynomialReduce` and unrelated to its other variables still answers, as in WL:
  `PolynomialReduce[E^(-x) + y, {y - 1}, {y}]` is `{{1}, 1 + E^(-x)}` (regression 0170).
* Gröbner bases and side relations (DESIGN.md §6.1, §6.5, milestone 3d): `Cassini.Groebner` is
  Buchberger's algorithm with both criteria and the sugar strategy, giving the reduced basis over
  any field, and Cohen's division with quotients. `GroebnerBasis` and `PolynomialReduce` take
  `MonomialOrder -> Lexicographic`, `DegreeLexicographic` or `DegreeReverseLexicographic` and a
  prime `Modulus`, and `GroebnerBasis` eliminates variables, in WL 15.0.1's forms;
  `PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, {x, y}]` is `{{1}, 1 + x}`. `cassini-slow`
  times eleven benchmark ideals, and the oracle compares bases with SymPy, and with Singular when
  `CASSINI_SINGULAR` names it. Two powers of one base, such as `E^x` and `E^(-x)`, which WL
  relates, and an equation among the generalized variables leave either builtin unevaluated.
* The tier-1 integration rules (DESIGN.md §6.2 tier 1, §6.5, milestone 3c):
  `Cassini.Integrate.Rules` is a few dozen rules in the Wolfram Language, loaded as built-in
  downvalues of a private head, with natives for their side conditions. `Integrate[f, x]` tries
  rational integration first and the rules after it, so it now integrates polynomials and powers
  of linear bases with parameters, exponentials, logarithms, and sines, cosines, tangents,
  cotangents, secants and cosecants of a linear argument, their powers and products, and a
  polynomial times any of them. Of the 346 problems of the Rubi test suite's independent suites
  in those families, committed before the rules, 341 are solved and checked by `D ∘ ∫ ≡ id` in
  `cassini-slow`; the other five need `PolyLog` (D21).
* The full Rubi test suite, 72,253 problems, is a `cassini-corpus` source under a ratchet
  (§7.8, D58), with 9,175 of its 61,019 in-scope problems solved and none failed: its independent
  suites run from the vendored copy, and `corpus/fetch.sh --rubi` fetches the rest, which a nightly
  job of its own runs under a five-hour budget.
* `isZero` decides more (§5.6). Layer 3‴ writes each base's powers through one variable, so
  `D[(1 + x)^(3/2), x] == 3/2 Sqrt[1 + x]` and `a^(2 k x) == (a^(k x))^2` are `True`; its reading
  is `Cassini.Poly.Convert.commonPowerNumerator`. Layer 3′ first holds each circular or
  hyperbolic function's argument whole, so `Tan[Pi/4 + 3 x]^2 + 1 == Sec[Pi/4 + 3 x]^2` is
  `True`, which expanding the argument lost. Layer 2″ replaces a `RootSum` of a form rational in
  the root by its trace (`Cassini.Poly.Trace`), so `D` of an antiderivative holding one is read
  as the rational function it is, parameters included; the Rubi judge now checks such an answer
  as it checks any other. Layer 2′ writes logarithms of rationals over one coprime basis, so
  `Log[4] == 2 Log[2]` is `True`, and a non-zero linear form in them, `Log[2] + Log[3] == 0`, is
  `False`.
* Fixed: `isZero` could exhaust memory on a product of several powers of sums. Layer 3‴'s budget
  took the largest factor's cost where the expansion multiplies them, so
  `(1 + x)^(81/2) (1 + y)^(81/2) (1 + z)^(81/2) (1 + w)^(81/2) (1 + v)^(81/2) - 1 == 0` did not
  finish; and layer 3′'s first stage expanded `Cos[a]^k` as `(1 - Sin[a]^2)^(k/2)` with no budget,
  so `Cos[5 a]^200 Cos[5 b]^200 Cos[5 c]^200 Cos[5 d]^200 - 1 == 0` did not either. Both stay
  unevaluated, as in WL (§5.6).
* Fixed: `isZero` took tens of seconds on a product of high powers of sines or cosines, as
  `Cos[a]^90 Cos[b]^90 Cos[c]^90 - 1 == 0` did in 38 s: layer 3′'s budget counted each power as
  one term, which `Simplify_trig`'s contraction writes as ⌊n/2⌋ + 1. It now stays unevaluated at
  once, as in WL (§5.6).

* Rational integration (DESIGN.md §6.2 tier 2, §6.5, milestone 3b): `Cassini.Integrate.Rational`
  integrates any rational function over ℚ, by Hermite reduction (Mack's linear version) and the
  Lazard–Rioboo–Trager algorithm, its logarithmic part a formal sum over the roots of polynomials
  over ℚ. The builtin `Integrate[f, x]` is linear and reaches it for a rational function of `x`
  over ℚ, writing each logarithmic term as `RootSum[R(#) &, # Log[S(#, x)] &]`; the new `RootSum`
  evaluates to logarithms at the rational roots of `R`, and `D` distributes over it. Every rational
  integrand over ℚ of the Rubi test suite's independent suites, 271 of them and now vendored in
  `corpus/vendor/rubi/`, is solved and checked by `D ∘ ∫ ≡ id`, exactly.
  The Lazard–Rioboo–Trager step reads the resultant off the subresultant PRS it already runs
  (`Cassini.Poly.Resultant.prsAndResultant`), and `cassini-bench` measures it (§8.5).

* Fixed: `Integrate` expanded a power of a linear base before integrating it, at a cost growing
  faster than `k²`, so `Integrate[(1 + x)^3000, x]` took 3 s and `(1 + x)^1000000` did not finish.
  For `k ≥ 3` or `k ≤ −2` it writes `(a x + b)^(k+1)/(a (k+1))`, as WL 15.0.1 does, also as a term
  of a sum or times factors free of `x` (regression case 0157).
* Fixed: a by-parts integral with a large exponent, such as `Integrate[x^400 E^x, x]` or
  `Integrate[Log[x]^400, x]`, passed `$RecursionLimit` in the tier-1 rules and turned the whole
  input into `TerminatedEvaluation["RecursionLimit"]`. `Integrate` now catches the limit from its
  own rules and stays unevaluated (DESIGN.md §6.2, D59).
* Fixed: the tier-1 rule for `F^v G^w` divided by `D[v, x] Log[F] + D[w, x] Log[G]` without
  checking it, so `Integrate[E^x 2^(-x/Log[2]), x]` was `DirectedInfinity[]` with `Power::infy`.
  The rule now requires the sum not to be zero, and `Integrate` stays unevaluated when the zero
  test proves it is (regression case 0158).
* Fixed: the zero test's layer 3‴ expanded with no bound, so `(Sqrt[x] + 1)^20000 == 0` and
  `(1 + x)^(200001/2) == 0` did not finish, and nor did the integration rules' `EqQ` and `NeQ` on
  them. Each of its expansions is now skipped past a budget, for an undecided answer, as layer 3′'s
  is (regression case 0159).
* Fixed: `(1/2)^x` and `Log[1/2]` stayed as written, so `Log[1/2] + Log[2]` was not 0 and
  `Integrate[2^x (1/2)^x, x]` had a zero denominator. As in WL 15.0.1, `(1/n)^e` is now `n^(-e)`
  for a non-numeric `e`, and `Log[p/q]` is `-Log[q/p]` for `0 < p < q`, so the product is 1 and
  its integral `x` (regression case 0160).
* Fixed: the tier-1 rule for `F^v G^w` still divided by zero when the zero test could not see two
  logarithms of rationals were dependent, so `Integrate[4^x 2^(-2 x), x]` was
  `2^(-2 x) 4^x/(-2 Log[2] + Log[4])`. The zero test now decides a linear form in logarithms of
  rationals both ways, and `Integrate` stays unevaluated (regression case 0162).
* Fixed: the Rubi corpus counted an answer holding a `RootSum` as solved by an exact check that
  integrates the integrand again and never reads the answer, so an answer the tier-1 rules wrote
  around a `RootSum`, for a rational integrand past the dense limit, could be counted solved
  however wrong. The check now applies only when the answer is the one rational integration
  writes, and such an answer is otherwise undecided. No listed problem changed.
* Fixed: in `cassini-corpus`, an exception from one Rubi problem killed its worker thread, and the
  run then waited forever without printing its table or ratchet result. The problem is now recorded
  as failed, and the worker always signals the main thread when it stops.

* Fixed: `D` through a `RootSum` applied every form to one fixed root variable, so a `RootSum`
  nested in another's form conflated the two roots, and the derivative of
  `RootSum[#^2 - 3 &, Function[a, RootSum[#^2 - 5 &, Function[b, a b Log[x - b]]]]]` lost `a`.
  Each level takes a root variable free of its form, bound by name where a nested pure function's
  slot would capture it (regression case 0156).

* Fixed: `Integrate` took a number or a built-in constant as its variable, so `Integrate[x, E]` was
  `E x`. It leaves the call unevaluated with `Integrate::ilim`, before threading or nesting, as WL
  15.0.1 does (regression case 0155).

* Fixed: `Together` returned a sum with no denominator in it as written, so
  `Together[(x + 1)^2 - x^2 - 2 x - 1]` was not 0 and `Together[2 x + 2]` was not `2 (1 + x)`. It
  combines such a sum as it combines any other, its numerator expanded, as WL 15.0.1 does
  (regression case 0154).

* Gosper's algorithm (DESIGN.md §6.3, milestone 3a), as a library: `Cassini.Summation.Gosper` decides
  whether a hypergeometric term, given by its term ratio, has a hypergeometric antidifference, and
  returns it as a rational multiple of the term. It runs over ℚ and over ℚ(v₁, …, vₖ), the instances
  of `Cassini.Summation.Field`'s class, so a summand
  may have parameters, as `Binomial[n, k]` summed over `k` does. The second field is new, as
  `Cassini.Poly.Fraction`. No builtin reaches it yet: the `Sum` surface form waits on `Pochhammer`
  and `Gamma` (D21). Step 2's shifts come from factoring over ℤ, not from a resultant, and over
  ℚ(v₁, …, vₖ) from the parameters' values at two points; Step 3 is solved as a triangular system,
  its degree candidates smallest first. So `Σ 1/((k + 1)⋯(k + 300))` takes 70 μs, two polynomials of
  degree 18 sharing shifted factors 0.04 s, and Giambruno and Regev's sum over ℚ(n) 0.05 s. Over
  two or more parameters a large reduction in ℚ(v₁, …, vₖ) takes Zippel's GCD: a constructed sum
  over ℚ(a, b) that took over 120 s takes 0.5 s.

* Fixed: `Uni.squarefreePart` of zero divided by zero, so `Dispersion.resultantShifts` threw when
  either polynomial was zero; it is zero, and the dispersion set is empty.

* Fixed: over ℚ(v₁, …, vₖ), the integer roots cleared denominators by `Multi`'s `lcm`, always the
  subresultant PRS, not the GCD rung `Frac` chooses (DESIGN.md §5.3). They take
  `Fraction.polynomialLcm`: four denominators over ℚ(a, b) sharing factors of degree 7 took 1.3 s,
  and take 67 ms.

* Fixed: over ℚ(v₁, …, vₖ) in two or more parameters, the twenty points at which the dispersion
  set is taken lay on one line, so a leading coefficient such as `a − 2b + c` vanished at all of
  them and the slow resultant was taken. Each parameter after the first now takes a quadratic
  modulo a prime (DESIGN.md §6.3). Gosper's sum over ℚ(b, c, d, e) allocates 8.5% less.

* Benchmarks of Gosper's algorithm (`bench/Bench/Summation.hs`, DESIGN.md §8.5): Step 3 and Step 2
  over ℚ, and the whole algorithm over ℚ(n), ℚ(a), ℚ(a, b) and ℚ(b, c, d, e), with rows added to
  both baselines.

* CI and the nightly run the benchmarks with `--hide-progress` (DESIGN.md §8.1): tasty's progress
  display allocates on its own thread while a benchmark runs, and the runtime counts it as the
  benchmark's, so a small, slow benchmark's figure moved by kilobytes between runs.

* Refactored for clarity, with no change in behaviour: pattern synonyms `Plus`, `Times` and `Power`
  for the arithmetic forms (DESIGN.md §3.3), in place of about 200 head guards; the factoring
  builtins in their own module, `Cassini.Builtins.Factor`, and the rational term they share with
  `Cassini.Builtins.Polynomial` in `Cassini.Builtins.Polynomial.RationalTerm` (§2.2); and unused
  code removed (`contentIn`, `primitivePartIn`, `parseExprs`).

* Modular methods and factorization (DESIGN.md §5.4–§5.5, milestone 2b): the integers modulo a
  prime as a coefficient; Brown's and Zippel's modular GCDs as the ladder's rungs 4 and 5, which the
  builtins now take for polynomials in several variables, where they run 4–75× faster than the
  subresultant rung; factorization over 𝔽ₚ (Cantor–Zassenhaus) and over ℤ (quadratic Hensel lifting
  and Zassenhaus recombination), and in several variables by Kronecker substitution; and the
  builtins `Factor`, `Factor[…, Modulus -> p]` and `Apart`, in WL 15.0.1's result forms. A new
  nightly suite, `cassini-slow`, runs factorization and the modular GCDs at size.

* Faster recombination and `Apart`: recombination tests a candidate's value at 2 before dividing,
  and divides in place, so `Factor[x^200 - 1]` takes 0.4 s, from 3.2 s, and `Factor[x^15 y^15 - 1]`
  1.2 s, from 15.7 s; `Apart`'s divisions scale by rationals in place, so `Apart[1/((x - 1)^200
  (x + 2)^200), x]` takes 1.2 s, from 8.3 s.

* Fixed: `PolynomialGCD` and `Exponent` stay unevaluated with an option, as the other polynomial
  builtins do, where they read `Modulus -> p` as an operand: `PolynomialGCD[(1 + x)^3, x + x^3,
  Modulus -> 2]` was 1, and `Exponent[1 - x + 2 x^2, x, Modulus -> 2]` applied the rule to the
  exponents.

* Fixed: `PolynomialGCD` and `Exponent` stay unevaluated with an option written with `:>` too, where
  `PolynomialGCD[(1 + x)^3, x + x^3, Modulus :> 2]` was 1.

* Fixed: `Apart` takes a denominator factor's content in its variable out with the factors free of
  it, where `Apart[1/(x^2 y - y), x]` stayed unevaluated.

* Fixed: the modular GCD rungs start an interpolation, or after two failed certifications the
  combination over ℤ, again, where an image Zippel's skeleton fitted wrongly stayed in it and the
  GCD never returned.

* Fixed: `Factor[e, Modulus -> p]` with a denominator that vanishes modulo `p` issues `Factor::nmod`,
  as in WL, where `Factor[x/3, Modulus -> 3]` stayed unevaluated with no message.

* Fixed: `Factor` takes `Modulus :> p` and the first of several `Modulus` options, as WL 15.0.1
  does, where `Factor[x^2 + 1, Modulus :> 2]` stayed unevaluated; and a modulus that is not a prime
  issues `Factor::modp`, as in WL, where `Factor[x^2 - 1, Modulus -> 4]` had no message.

* Fixed: `Factor[e, Modulus -> p]` stays unevaluated past the dense degree limit, as `Factor` over
  ℤ does, where its Frobenius matrix, square in the degree, ran without bound.

* Fixed: `Coefficient` with a number as its form stays unevaluated with `Coefficient::ivar`, as in
  WL, where `Coefficient[3 + x + y, 5]` was 0.

* The polynomial substrate (DESIGN.md §5, milestone 2a): dense univariate and sparse distributed
  multivariate polynomials that carry their variables, the GCD ladder's Euclidean, primitive and
  subresultant rungs with content and primitive part, resultants, discriminants and Yun's
  squarefree decomposition; and the builtins `PolynomialGCD`, `Cancel`, `Together`, `Resultant`,
  `Discriminant`, `Coefficient`, `Exponent`, `Variables` and `FactorSquareFree`, in WL 15.0.1's
  result forms. `Equal` now proves polynomial, rational and trigonometric identities through the
  zero test's new layers: `(x + 1)^2 == x^2 + 2 x + 1` and `Sin[x]^2 + Cos[x]^2 == 1` are `True`,
  where they had stayed unevaluated (WL leaves the first; D54).

* Fixed: an expression whose degree could pass a `Word` is no longer read as a polynomial, where a
  monomial's exponent wrapped and `x^(2^64) == 1` was `True`; and `Resultant` and `Discriminant`
  stay unevaluated when their last argument is not a variable, where `Resultant[x^2 + 1, x^2 - 1,
  x^2]` was 1.

* Fixed: `Equal` no longer hangs on a large symbolic difference that is not an identity. The zero
  test expanded `(x + 1)^20000 == 0` for minutes only to leave it unevaluated; one exact evaluation
  modulo a prime now settles it at once. Its trigonometric layer is skipped past a budget on the
  expansion's size, so `(Sin[x] + 1)^20000 == 0` stays unevaluated at once too.

* Fixed: `TrigExpand` reads a sine's or cosine's argument as written, as WL does, where it expanded
  inside it first: `TrigExpand[Sin[(x + 1)^7]]` and `Simplify[Sinh[Cosh[7 Pi]]]` ran for minutes
  multiplying out multiple angles of binomial coefficients, and stay unchanged at once. `Equal`
  reached the same expansion through the zero test.

* Fixed: `Rational[p, q]` of integers built by evaluation is the number, as in WL: `Apply[Rational,
  {1, 2}]` had stayed an application that printed as `1/2` but was not `SameQ` to it, and
  `Replace[1/2, h_[s___] :> h[s]]` did not give `1/2` back. `Rational[4, 2]` is `2`.

* Fixed: the polynomial builtins no longer refuse a whole input because some exponent in it passes
  a `Word`. The check is now where a polynomial is built, so `Cancel[x^(2^64)/x]` is `x^(2^64 - 1)`
  and `FactorSquareFree[x^(2^64)]` is `x^(2^64)`, as in WL, where both stayed unevaluated. A
  product whose exponents would wrap is still refused.

* Fixed: `PolynomialGCD` and `Together` express their factors over a coprime basis one at a time,
  where they multiplied them into one polynomial first. `PolynomialGCD[x^(2^64 + 1), x^2]` is `x^2`,
  as in WL, where the product's exponent passed a `Word` and the input stayed unevaluated.

* Fixed: `Resultant` answers when one operand's degree is 2^20 or more and the other's leading
  coefficient is a number, as WL does, by reducing the large one modulo the other with repeated
  squaring: `Resultant[1 + x^(2^20), 1 + x^2, x]` is 4, and so is it at 2^40, which WL cannot reach.
  A reduction whose powers grow past 2^10 terms or 2^17 bits stays unevaluated (DESIGN.md §5.4,
  regression case 0133).

* Fixed: rational arithmetic in the polynomial substrate reduced each fraction with Haskell's
  generic `gcd` rather than GMP's, because `semirings`' instances for `Ratio a` are polymorphic and
  were reached unspecialised. Coefficients are now `Cassini.Algebra.Rational.Q`, with instances of
  their own: on 400,000-bit operands a quotient takes 0.15 s where it took 6.6 s, and §8.5's
  trivariate GCDs over ℚ run up to 7× faster. A resultant reduced by squaring may now take 2^22 bits
  when its coefficients are integers, so `Resultant[1 + x^(2^20), x - 2, x]`, `2^(2^20) + 1`, answers
  as in WL (DESIGN.md §5.3, §5.4, regression case 0134).

* Fixed: `Resultant` answers when both operands' degrees are 2^20 or more, by a sparse Euclidean
  step: `Resultant[1 + x^(2^20), 2 + x^(2^20), x]` is 1, as in WL. `PolynomialGCD`, `Cancel`,
  `Together` and `FactorSquareFree` issue `PolynomialGCD::lrgexp` where a GCD past the dense limit
  is refused, as WL does, and `FactorSquareFree` then stays unevaluated, where it returned its
  argument (DESIGN.md §5.4, regression case 0135).

* Fixed: a `Resultant` of sparse operands within the dense limit no longer runs the dense
  algorithm first: `Resultant[1 + x + x^(2^19), 3 + x^(2^18), x]` ran 16 s and printed nothing, and
  now answers at once. The dense algorithm still runs where the sparse reduction refuses (DESIGN.md
  §5.4, regression case 0136).

* Fixed: the infinity pass no longer walks a shared subterm once per path to it. Whether a term is
  infinity-bearing is cached on each node, as its hash is, so `expandTrigRules` over
  `a1 + … + a32`, which had hung since the control-flow track, takes 0.5 ms. The nightly workflow
  now runs every benchmark, failing on a timeout or a missing row (DESIGN.md §3.3, §8.6).

* Fixed: `Q`'s `quotRem`, `quot` and `rem` are total, the quotient by zero being zero and the
  remainder the dividend, where they threw; and the pseudo-remainder indexes its divisor totally,
  which also allocates 5–10% less in a univariate GCD.

* Fix: a semantic comparison in `cassini-corpus`, and in `cassini-oracle`'s SymPy runs, no longer
  passes an output that is the input's argument unchanged where the expected output is not.
  `Cancel`, `Together` and `FactorSquareFree` only rewrite into an equal expression, so `Equal`
  alone passed a `Together` that did nothing on all 19 of its SymPy corpus cases (DESIGN.md §7.5,
  §7.8).

* Fixed: `Cancel`, `Together`, `PolynomialGCD` and `FactorSquareFree` no longer exhaust memory on a
  sum with a content raised to a large power: `(2 + 2 x)^(10^12)` read as `2^(10^12) (1 + x)^(10^12)`.
  Past a bit budget the power is kept as written (DESIGN.md §5.4, regression case 0138).

* Fixed: `PolynomialGCD` keeps a number times a written factor in its factored form, as WL does:
  `PolynomialGCD[2 (1 + x), 4 (1 + x)]` was `2 + 2 x` and is `2 (1 + x)` (regression case 0137).

* Fixed: `Cancel` leaves a power alone as written, as WL does: `Cancel[(2 + 2 x)^5]` was
  `32 (1 + x)^5` and is itself (regression case 0139).

* Fixed: `PolynomialGCD` of a factored input and an expanded one is written over the factored
  input's bases as written, as WL writes it: `PolynomialGCD[(2 + 2 x)^3, 4 + 4 x]` was `4 (1 + x)`
  and is `2 (2 + 2 x)`. More than two inputs are taken pair by pair from the left, as in WL
  (DESIGN.md §5.4, regression case 0140).

* A GCD of polynomials in one variable runs its PRS over the coefficients themselves, not over
  constant polynomials of the recursive view: at degree 600 over ℤ it takes 0.16 s where it took
  0.28 s, and allocates 37% less (DESIGN.md §5.2).
* Fixed: `PolynomialGCD`, `Cancel` and `Together` no longer exhaust memory on a sum of high degree.
  `PolynomialGCD[1 + x^(2^40), x]` asked the GCD's dense recursive view for 2^40 coefficients, and
  `PolynomialGCD[1 + x^16384, 1 + x]`'s pseudo-remainder rescaled the whole remainder at every step.
  The GCD divides out monomial contents first, the pseudo-remainder is one pass (`1 + x^4096` by
  `1 + x` took 27 s and takes 0.05 s), and a degree of 2^20 or more, once the monomial content is
  divided out, leaves the input unevaluated, as WL 15.0.1 does.

* Fixed: the multivariate GCD runs its remainder sequence in the variable of least degree, where it
  took the first variable whatever its degree. `FactorSquareFree` of a trivariate polynomial of
  degree 11 in its first variable and 8 in another took 2.7 s and takes 0.5 s; the same answer.

* Fix: false failures of the numeric laws at 1,000 tests, on seeds 16, 24, 57, 80, 100, 219 and
  2024. Most came from an exact zero that `Test.Numeric`'s `Double` evaluator rounds to about
  ±10⁻¹⁶. `Cot[3π/2] Sinh[8π]` is 0, and came out as 7.6×10⁻⁶. `ArcCot[Cos[3π/2]]` is π/2, and
  came out as −π/2. `Sin[π]^0` and `Log[Sin[π] x]` are undefined, but were compared, and
  `Sin[π]^(1/2)` came out as 10⁻⁸. The evaluator now skips a point with any intermediate value past
  10⁹, or within 10⁻⁸ of where a function is not Lipschitz. Two laws judged a correct answer by too
  coarse a measure. `D`'s finite-difference law extrapolated from a step still too large for the
  difference, and missed by 0.13 a slope `D` had right to twelve digits. The trigonometric laws'
  tolerance ignored cancellation inside a power. `simplifyE`, `D`, `expandTrig` and the zero test
  were right throughout; no regression case, since the fix is to a test.

* Fix: the matcher's soundness law failed falsely on seed 27 at 1,000 tests. `h_[s___]` matches
  `1/2` with `h` bound to `Rational`, as WL does (D37), and instantiating the pattern builds the
  application `Rational[1, 2]`, which prints as the number but is not equal to it. The law now
  reads a canonical `Rational[n, d]` as the number. The matcher was right; no regression case, since
  the fix is to a test.

* Control flow (DESIGN.md §4.13): `If`, `Which`, `Switch`, `Module`, `With`, `Block` (which
  localizes attributes and restores on every exit), `Catch`, `Throw`, `Break`, `Continue`,
  `Return`, `Abort`, `Do`, `While`, `For`, `Until`, `Scan`, `Table`, `Sum` and `Product` over
  numeric iterators, `Nest`, `NestList`, `Fold`, `FoldList`, `FixedPoint`, `FixedPointList` and
  `Print`. An uncaught `Throw`, `Return`, `Break` or `Continue` comes back `Hold`-wrapped.
  `FixedPoint`'s `$IterationLimit::itlim` quotes the configured limit, where it had said 0, and
  `Which::argct` names `Which` and the argument count.

* Logic and comparison (§4.14): `Equal`, `Unequal`, `Less`, `Greater`, `LessEqual`,
  `GreaterEqual`, `SameQ`, `UnsameQ`, `TrueQ`, `And`, `Or` and `Not`; a comparison that cannot be
  decided exactly stays unevaluated. `Expand`, `TrigExpand`, `TrigReduce` and `Simplify` thread
  over equations, inequalities, rules and logic heads as well as lists (D50).

* Numbers (§4.15): the infinity tables in `Plus`, `Times` and `Power`, with infinity-bearing terms
  guarded against cancelling (`x + Infinity - (x + Infinity)` is `Indeterminate`); and `Abs`,
  `Sign`, `Floor`, `Ceiling`, `Round`, `Quotient`, `Mod`, `GCD`, `LCM`, `Binomial`, `Factorial`,
  `Numerator`, `Denominator`, `Max`, `Min`, `PrimeQ` and `FactorInteger`. `GCD` and `LCM` of one
  negative number are positive: `GCD[-3]` is 3, where it had been -3.
  `Binomial[n, k]` of a negative `n` is nonzero for `k <= n` too (`Binomial[-3, -5]` is 6, where
  it had been 0), and a symbolic `n` expands only for `k` up to 5, as WL's does, where every `k`
  had been expanded, `Binomial[n, 10^7]` into ten million factors. An ordering of one argument,
  `Less[x]`, is `True`.

* Lists (D44): `Flatten`, `Partition`, `Array`, `ReplacePart`, `Range`, `MapAt`, `Extract`, `Take`,
  `Drop`, `Thread`, `MapThread`, `Position`, `MapIndexed`, `Riffle`, `Select`, `Sort`, `First`,
  `Last`, `Rest`, `Most`, `Join`, `Append`, `Prepend` and `Reverse`. `ReplacePart` honours a
  negative position beside a pattern rule, where it had been ignored.
  A size or step past a machine integer leaves the call, where it had wrapped: `Partition` by
  `2^63` had crashed the evaluator and by `2^64` hung, as had `Take` with a step of `2^64`;
  `Select` with a bound of `2^64` takes every match, and `Nest` and `FixedPoint` with a count of
  `2^64` stay, where they had returned their argument. `Riffle` cycles a list of separators of any
  other length than n or n - 1, where it had inserted the whole list (`Riffle[{a, b, c}, {x, y, z,
  w}]` is `{a, x, b, y, c}`), and leaves a first argument that is not a list, with `Riffle::listrp`,
  where it had riffled any head. A zero step in `Range`, `Table` or `Do` gives `Range::range` or
  `::iterb` alone, where a `Power::infy` had come first or, in `Range` with symbolic bounds, instead.

* Messages (§4.7, D42): `Message`, `MessageName` and message text (`f::tag = "…"`), `Quiet`,
  `Check`, `Off`, `On` and `General::stop`; `Clear` and `ClearAll` (D41), whose message for a
  non-symbol is `ClearAll::ssym`, where it had been `Clear::ssym`. The count for
  `General::stop` resets as each input starts, so an aborted input or a `:trace` no longer leaves
  the next input fewer repeats, and does not count a message a `Quiet` hid, which had used up a
  repeat the user should have seen: `Do[Quiet[1/0], {4}]; 1/0` shows `Power::infy`.

* Fix: `cassini-oracle` gives each Mathics3 input 30 seconds, by its driver's own `SIGALRM`.
  Mathics3's `evaluate(timeout=…)` never starts a timer, so an input it iterates on
  (`Nest[f, x, 2^64]`) held the suite up for minutes and lost its whole case's output; it is now
  one inconclusive input (DESIGN.md §7.5).

* An assignment evaluates the head of a compound left-hand side, as WL does, inside a condition
  too: after `A = T`, `A[x_] = x^2` is a rule for `T`, where it had gone on `A`. `Head[expr, h]`
  is `h[Head[expr]]`, where it had been `Head::argx`.

* The elementary functions (DESIGN.md §4.11): `Sin` … `Csc`, `Sinh` … `Csch`, `ArcSin` …
  `ArcCsc`, `Exp` and `Log`, with `Pi` and `E`. Special values at multiples of π reduced to the
  first octant, parity, periodicity with a symbolic remainder as WL 15.0.1 does it (D39), inverses,
  `E^(c Log[z]) → z^c`, `Log[b, z]` as `Log[z]/Log[b]`, and every derivative. 306 answers agree with
  WL 15.0.1; `ArcSec[0]` and `ArcCsc[0]` are poles, which the design's table had missed. `D[x^x, x]`
  now evaluates.

* Radicals of rationals (§4.15 steps 1–6): `Sqrt[8]` is `2 Sqrt[2]`, `64^(1/3)` is 4, and
  `Sqrt[2]/2` is `1/Sqrt[2]`, one spelling per value for prime radicands below 1024 (D24).

* `Expand`, `TrigExpand`, `TrigReduce` and `Simplify` (§4.12): Cohen's algebraic expansion,
  trigonometric expansion and contraction, and `Simplify_trig`, circular and hyperbolic. Cohen's
  Examples 7.15–7.18 simplify to 0. `Simplify` is that one strategy (D17); its cost grows steeply
  with the degree of the rationalized numerator. `Expand` threads over a list, as WL's does. None of the four rewrites inside a held
  argument: `Expand[Hold[1 + 1]]` had been `Hold[2]`. `TrigExpand`, `TrigReduce` and `Simplify`
  report a denominator that `Tan`'s substitution makes 0, where they had dropped the substitution
  and carried on. `TrigExpand` of a nested product no longer re-expands every level below each
  node: at depth 40, 30 ms where it took 432 ms. `Log[x, x^2]` stays `Log[x^2]/Log[x]`, as in
  WL, where it had been 2, which is wrong at `x = -1`. `Log[1/2, 0]` is `Infinity`, where every
  `Log[b, 0]` had been `-Infinity`, and `Log[x, 0]` stays. `Simplify` threads over a list, as WL's
  does: `Simplify[{(1 - Cos[x]^2)/Sin[x]^2}]` is `{1}`. `Log[b, z]` is exact for every `z = b^r`
  over positive radicals: `Log[1/2, 1/8]` is 3, where only an integer base had reduced, and
  `Log[Sqrt[2], 8]` is 6, where WL leaves an equal quotient. `TrigExpand` and `TrigReduce` are no
  longer `Listable`, as in WL, where all four are only `Protected`; they thread over a list as
  `Expand` and `Simplify` do. A result a held argument cancels out of is kept:
  `Simplify[Hold[a] (Sin[x]^2 + Cos[x]^2 - 1)]` is 0, where the placeholder had leaked out with
  the unsimplified input. `Log[Sqrt[2], 0]` is `-Infinity` and `Log[1/Sqrt[2], 0]` `Infinity`,
  where a radical base had been left alone. A procedure's `Power::infy` or `Power::indet`
  quotes the `1/0`, `0/0` or `0^0` it met, where it had quoted the whole `Simplify[…]` call.
  `Expand` shares each inner sum's powers in Cohen's `Expand_power`, where it had recomputed
  them once per outer exponent: `Expand[(a+b+c+d)^30]` takes 70 ms and allocates 144 MiB, from
  116 ms and 194 MiB.

* Interning stays off (D2): on `Expand[(a+b+c+d)^30]` the weak table takes 230 ms and 339 MiB
  against 108 ms and 194 MiB. Both benchmark baselines are regenerated with §8.4's new groups.

* The limits leave `TerminatedEvaluation[…]`, as WL does (DESIGN.md §4.3, §4.4, D30). The
  iteration limit cuts in place: `p := q; q := p; p + 1` is
  `1 + TerminatedEvaluation["IterationLimit"]`. The recursion limit emits
  `$RecursionLimit::reclim` once and unwinds to the second evaluation on the path to the cut that
  left the standard chain, which it replaces: `x = x + 1` is
  `1 + TerminatedEvaluation["RecursionLimit"]` and `(r[1]; 7)` is 7, as in WL 15.0.1. Both were
  `Hold[…]` in place, and a runaway could emit its message twice. The `Kernel` effect gains
  `EvaluatePart` and `EvaluateRhs`, and `Unwind` gains `UTerminated`. §4.3's rule,
  stated on 2026-11-11 from probes run through a wrapper that moved every answer out by one
  evaluation, is corrected from forty probes run without it. Regression cases 0010 and 0011
  re-accepted and renamed, 0077 and 0079 new.

* A `Sequence` spliced out of a held position follows WL 15.0.1 (DESIGN.md §4.4). Only a held
  argument that is itself a `Sequence` makes the evaluation start over, flattened, and before any
  rule is tried: with `HoldFirst` and `f[a_, b_] := Hold[a, b]`, `f[Sequence[1+1, 2+2]]` is
  `Hold[1+1, 4]`, not `Hold[1+1, 2+2]`. A held argument shifted by what an unheld one evaluated
  to stays unevaluated: with `HoldRest`, `f[Sequence[], 1+1]` is `f[1+1]`, not `f[2]`. Regression
  case 0036 re-accepted for that row, 0080 new; 0081 pins that the round after such a splice has
  left the standard chain (§4.3), which the PR #27 review had questioned.

* A rational number is `Rational[n, d]` to every compound pattern, as in WL 15.0.1 (§4.5.1, D37):
  `MatchQ[22/7, _[_, _]]` is `True`, and `_[_]` still does not match. Regression case 0072, which
  pinned the atom reading, is renamed and re-accepted; 0066 gains the two `MatchQ`s.

* Less allocation on the evaluator's hot path: the trace flag is read once per evaluation and the
  steps do not call `traceStep` while it is off (D31), and the rungs' symbol lookups are made once a
  round instead of once a rung (D32). The handler's helpers are top-level, since one in its `where`
  was a closure on every kernel operation. With D30, the end-to-end workload allocates about 4% less
  than before; both allocation baselines are regenerated. Regression case 0078 pins that a rule
  defined while an argument is evaluated applies in the same round.

* A nightly workflow (`.github/workflows/nightly.yml`, §2.8, D45) runs `cassini-test` on a random,
  logged QuickCheck seed at ten times the per-commit count under both `intern` settings, and
  `cassini-corpus` and `cassini-oracle` against Mathics3 10.0.1, with the Mathics3 corpus fetched.

* Fix: the `Calculus` law comparing `D` with finite differences failed about one run in a
  thousand, on terms like `g[(c x)^27]` where a central difference's truncation error exceeds the
  tolerance. It now extrapolates from two steps and discards points where the two disagree. The
  evaluator was right; no regression case, since the fix is to a test.

* Renovate keeps the CI's GitHub Actions current (`.github/renovate.json`, DESIGN.md §2.8, D46):
  digest-pinned, one grouped PR a week, minor, patch and digest updates merged once CI passes.
  Toolchain versions and Hackage bounds stay manual.

* `cassini-core/corpus/scope-analysis.md` records what the out-of-scope cases of the Wolfram
  documentation corpus are missing, by feature area, as measured on 2026-11-11: 882 of 111,806
  cases are in scope, and the whole design through Stage 3 reaches about 2,500.
  `corpus/tools/scope_report.py` produces its figures from the corpus index and the registry's names.

* `DESIGN.md`: the deferred decisions were reviewed and nine have answers or a place in the
  milestones, with no change to the code yet. Both limits will leave `TerminatedEvaluation[…]` as WL
  does (D30), a rational subject is `Rational[n, d]` to every compound pattern (D37), and a π
  multiple in a trigonometric argument is reduced as WL 15.0.1 reduces it (D39). `Print`, `Clear`
  and `ClearAll`, `Apart`'s algorithm and the first list builtins are designed (D40, D41, D43,
  D44). A new track, fidelity of the built kernel, carries D30 and D37 with the two allocation
  changes that waited on a baseline regeneration (D31, D32) and the nightly job (D45).
  Message control joins the control-flow track (D42): `Message` and user message text, `Quiet`,
  `Check`, `Off`/`On` and `General::stop`, each as WL 15.0.1 answers.

* `DESIGN.md` corrected after a review against the corpus, the code and Wolfram 15.0.1, with no
  change to the code. Its claims about WL that the kernel contradicted are fixed (special values at
  denominator 8, the `Infinity^0` message tag, what `-1` and other numbers do to a sum, `Block`
  localizing attributes, `--with-repl`'s cabal version), four divergences that were unrecorded or
  filed as undocumented have rows (D30 widened to the iteration limit, D37–D39), and six gaps are
  registered as deferred decisions (D40–D45). `effectful`'s package page is captured for §4.5.2.

* `optics-core`, with `OverloadedLabels`, for changes through a path into the kernel state (DESIGN.md
  §2.3), with no change in behaviour or allocation. `Cassini.Eval.Kernel.symbolEntry` is a symbol's
  entry as a lens, reading an unknown symbol as `emptyInfo`, and `Cassini.Rules.rulesAt` is one
  table. `rulesOf` and `modifyRules` are now `view` and `over` of `rulesAt`, so the four-way case is
  written once. A root `.ormolu` gives ormolu `&`'s fixity and `Optics.Core`'s re-exports (§2.5).

* Fix: `Function[Null, body]` is slot form, as `Function[Null, body, attrs]` is, so
  `Function[Null, #1 + 1][5]` is 6, not a function of a parameter named `Null`. Its derivative keeps
  the `Null` and the attributes (`Function[Null, #^2, HoldAll]'` is `Function[Null, 2 #1, HoldAll]`).
  Application, scoping, the unfilled-slot check and `Derivative` now share one reading of
  `Function`'s forms, `Cassini.Structure.functionForm`. Regression case 0075.
* Fix: a slot-form function's derivative keeps `#0` as `#0`, as WL does, so `(g[#0] #^2 &)'` is
  `2 #1 g[#0] &`, not `g` of the whole function, and a result that mentions the derivative itself
  (`(Hold[#0'] # &)'`) no longer differentiates into a copy of the function. A pure function's
  derivative is also refused, as a definition's is, if it would still mention itself.
  Regression case 0076.
* A clarity refactor, with no change in behaviour or allocation: `Cassini.Core.Expr` gains the
  `Call` pattern (a symbol head and its arguments as a list), `Infinity` and `symbolOf`, which
  replace the head-test idiom and its copies across the library; the kernel gains
  `lookupAttributes`, and `Cassini.Attributes` `isLocked`. The assignment builtins dispatch on a
  `Timing` (`=` or `:=`), not on their names as strings. `Cassini.Structure.rebuildChanged` is the
  one copy of "rebuild only what changed", but for `substituteFree`'s, which splices runs.
* Milestone 1c, calculus in the kernel (DESIGN.md §4.9, §4.10, §4.13, §10):
  * Pure functions (`Cassini.Builtins.Control`): `Function` in slot and named form applies as a
    built-in subvalue, with `Slot`, `SlotSequence`, `Function::slotn`, `Function::slots` and
    `Function::fpct`; `CompoundExpression`. Substitution respects scoping constructs, renaming a
    construct's names to `x$` as WL does (`Cassini.Structure.substituteFree`, which a rule's
    right-hand side now uses too).
  * `D` as a table of built-in downvalues (`Cassini.Builtins.Calculus`): several variables,
    `{x, n}`, gradients, lists, the sum, product, power and chain rules; `Derivative`'s subvalues
    add orders and differentiate pure functions, numbers, `List` and functions given by user
    downvalues. `Derivative` is not `Protected`, so a user's derivative is an ordinary subvalue.
  * The infix parser (`Cassini.Syntax.Lexer`, `.Parser`) over a precedence table that the
    printer (`Cassini.Syntax.Pretty`) shares, with message formatting; `parse (pretty e) ≡ e` is a
    property.
  * The interactive loop (`Cassini.REPL`): `In[n]`/`Out[n]`, `%`, messages, `:trace`, `:timing`,
    `:fullform`, line editing and history, and Ctrl-C as an abort at the next evaluation step
    (`runKernelInterruptible`), a second one thrown at once. Script mode and the loop record
    each input (`In`, `Out`, `$Line`), so `%` works in scripts too, and an input ending in `;`
    records the value before the semicolon.
  * Expreduce (vendored) and Mathics3 (fetched by `corpus/fetch.sh`) join `cassini-corpus`, each
    with an extractor, an adapter and a ratchet.
  * Benchmarks of deep `D` and of `//.` against 10, 100 and 1000 rules; the end-to-end workload
    gains parsing, printing and differentiation, and both baselines are regenerated.
  * Regression cases 0055–0058 seed the criterion, renaming and `%`; 0059–0070 pin the triage's
    fixes below and the 1c behaviours the corpora checked.
  * Fix: `Protect` of something that is not a symbol or a name emits `Protect::pssl`
    (regression case 0059).
  * Fix: `Symbol["name"]` makes the symbol, and `Symbol::symname` refuses a string that is not a
    name (regression case 0060).
  * Fix: `Rational[n_, d_]` matches a fraction (regression case 0066).
  * Fix: under a `OneIdentity` head, a compound pattern whose arguments are all `Optional`, such as
    `a_. + b_.`, matches a subject without its head (regression case 0067).
  * Fix: a `Verbatim[h]` pattern head matches its arguments in order, without `h`'s `Flat` and
    `Orderless` (regression case 0068).
  * Fix: `ReplaceList` with a negative count stays, with `ReplaceList::innf`, and takes
    `Infinity` as no limit (regression case 0070).
  * Fix: a named pure function's derivative, `Function[x, x^2]'`, is taken in fresh variables, so
    a global value of `x` no longer leaves it unevaluated (regression case 0071).
  * Fix: only a literal `Rational` head sees a fraction as `Rational[n, d]`; `_[_, _]` no longer
    matches `1/2` (regression case 0072).
  * Fix: `substituteFree` traverses a scoping construct's inside once, not twice, so filling
    slots under nested pure functions is linear, not exponential, in their depth.
  * Fix: `:trace` is interruptible like any input, and a second Ctrl-C during it no longer ends
    the loop.
  * Fix: `D` differentiates a compound head that depends on the variable, as WL does:
    `D[f[x][y], x]` is `f'[x][y]`, not 0, while `D[x[t], x]` stays 0 (regression case 0073).
  * Fix: string escapes are WL's, not Haskell's, in both parsers: `"\101"` is `"A"` (octal), `\.hh`,
    `\:hhhh` and `\|hhhhhh` are read, and `\SOH`, `\&` and `\x41` are errors. Both printers write
    control characters as escapes (regression case 0074).

* Milestone 1b, the matcher (DESIGN.md §4.5, §10):
  * Sequence matching (`Cassini.Pattern.Sequence`): `__`, `___`, `Repeated` with its counts,
    `Optional` with explicit and built-in defaults, and blanks under `Flat` heads, shortest run
    first.
  * Commutative matching (`Cassini.Pattern.Commutative`): Krebber's five steps under `Orderless`
    heads, each distinct mapping once.
  * `match` dispatches among the matchers by the subject head's attributes; `OneIdentity` with
    `Optional` defaults; a `Flat` head's rules apply to a run of its arguments, in definitions and
    in the `Replace` family (`matchRuleOrRun`).
  * `MatchQ`, `Cases`, `Replace`, `ReplaceAll`, `ReplaceRepeated` and `ReplaceList`, with their
    operator forms (`Cassini.Builtins.Pattern`).
  * The matcher laws over sequence blanks and `Orderless`/`Flat` heads, Krebber's examples as unit
    tests, regression cases 0042–0046 and the oracle's `patterns` cases.
  * Fixes from the corpus triage, each with a regression case (0047–0048):
    * `Optional` takes what its pattern takes, a sequence or a `Flat` run, and an absent one binds
      its default without matching it;
    * `Replace` matches a `Flat` head's expression whole; only `ReplaceAll` applies a rule to a run.
  * The `RuleIndex` (`Cassini.Pattern.Net`), keyed on the first argument's head, built because
    §8.3's net sweep found no break-even to wait for; `Cassini.Rules` consults it for down-values.
  * Benchmarks of the matcher (`bench/Bench/Pattern.hs`, §8.3), and the end-to-end workload extended
    with pattern replacement; both baselines regenerated. D11 measured, not fired.
  * Fix: a sequence variable's binding splices into the argument list it is substituted into, as
    WL's does, so `ReplaceRepeated` keeps matching an unevaluated result and `Hold` sees the
    spliced arguments (regression case 0049).
  * Fix: a compound pattern with an `Optional` argument, such as `n_. x_`, matches a subject
    without its head, as `OneIdentity` allows, as a definition's first argument and among an
    `Orderless` head's arguments: neither the rule index nor the commutative matcher's step 3
    excludes it by head any more (regression case 0050).
  * Fix: a name bound by a sequence variable to a run of one argument agrees with the same name
    bound to that argument alone, so `f[x__, x_]` matches `f[a, a]` (regression case 0051).
  * Fix: a sequence object against one expression, rather than an argument list, takes it as a
    run of one, so `MatchQ[a, __]` is `True` and `Cases[{1, a}, __]` is `{1, a}` (regression
    case 0052).
  * Fix: `Repeated[p, Infinity]` is read as `Repeated[p, {1, Infinity}]`, not as a literal
    expression (regression case 0053).
  * Fix: a `Flat` head's rule whose left-hand side carries a condition, `f[a, b] /; t`, applies to
    a run of the arguments as an unconditioned one does, in definitions and in `ReplaceAll`
    (regression case 0054).
  * A rule table's index changes in place instead of being rebuilt, and files a rule with no
    pattern object under its whole left-hand side, so a memoising definition is linear, not
    quadratic: `f[1]` … `f[8000]` take 0.6 s, from 64 s (DESIGN.md §4.5.5).
* Fix: three flaky property tests. `genExpr` could build an exponent such as `Power[5, 13]`, and
  `genBAE` a factorial of a factorial, and evaluating those exactly hung the `Eval` and `Simplify`
  laws or ran them out of memory. Exponents and factorial operands are now small numbers or terms
  with a symbol in them. And `Test.Numeric` skips the periodic test functions at arguments too
  large to keep the tolerance, a false failure of "simplify preserves numeric value". These were
  test defects, not evaluator bugs, so there is no regression case; exact arithmetic's missing
  size limit is deferred as D33 (DESIGN.md §7.3, §11.2).
* Split into three packages under one `cabal.project` (DESIGN.md §2.1, D7): `cassini-prelude`,
  `cassini-core` (the library, its test suites and benchmarks) and `cassini-repl` (the `cassini`
  executable). Script mode is renamed `Cassini.REPL` → `Cassini.Script` and stays in core;
  `Cassini.REPL` is reserved for the interactive loop. Consumers depend on `cassini-prelude` by its
  bare name, and `scripts/check-common-stanzas.sh` keeps the per-package `common` stanzas equal.
* Milestone 1a, the evaluator (DESIGN.md §4, §10):
  * Attributes as a bitmask (`Cassini.Attributes`).
  * Rules, the four tables and the ladder (`Cassini.Rules`).
  * The `Kernel` effect with its pure and `IO` interpreters (`Cassini.Eval.Kernel`), and messages
    (`Cassini.Eval.Message`).
  * The standard evaluation sequence, step by step, with its fixed point and both limits
    (`Cassini.Eval`).
  * The pattern view and the syntactic matcher, over `logict` inside `MatchT`
    (`Cassini.Pattern`, `.Match`, `.Syntactic`), and the `RuleIndex` interface (`.Net`).
  * Cohen's automatic simplification (`Cassini.Simplify.Automatic`).
  * The arithmetic, structural and assignment builtins, and the registry (`Cassini.Builtins.*`).
  * FullForm, read and printed (`Cassini.Syntax.FullForm`).
  * Script mode: `runScript`, `traceScript`, and `cassini --script`/`--trace` (`Cassini.REPL`, now `Cassini.Script`).
  * The regression corpus and golden traces (`test/regress/`, `test/trace/`).
  * Benchmarks of the fixed point, automatic simplification and the end-to-end workload, and CI
    step 8, the allocation gate on the end-to-end workload (`bench/check-allocation.py --only`).
  * `cassini-corpus` over the Wolfram documentation corpus: the scope rule, the ratchet
    (`corpus/passing/wolfram.txt`) and the divergence manifest (`corpus/divergences.txt`).
  * Fixes from the corpus triage, each with a regression case (0014–0020):
    * level specifications and operator forms for `Map`, `Apply` and `Level`;
    * part assignment;
    * `Evaluate` inside a hold;
    * conditions on a rule's right-hand side;
    * multi-argument `Power`;
    * names and lists in `Protect` and `Unprotect`;
    * arity messages for `Head` and `Length`;
    * `Part` with no index.
  * `cassini-oracle`, differential testing against Mathics3, with its whitelist
    (`oracle/divergences.txt`); D30 registered for the recursion cut.
  * The four rule tables are a record, not an `EnumMap`, which drops `enummapset` and its
    `aeson` dependency.
  * Fix: a message from an unevaluated subterm was emitted again each time a sibling changed its
    parent (regression case 0013).
  * Fixes from the review of the milestone 1a PR, each with a regression case (0021–0025):
    * a condition on an assignment's left-hand side defines a rule for its head;
    * rules with one left-hand side and different right-hand-side conditions coexist, and `Unset`
      removes them all;
    * `Unset` refuses a protected symbol;
    * `Unevaluated` is restored on the argument it came from.
  * Fixes from the second review of the milestone 1a PR, each with a regression case (0026–0029):
    * a right-hand-side condition that fails tries the next match, and own values honour one;
    * a `Part` index beyond a machine integer is out of range, not wrapped;
    * a blank's head constraint makes a rule more specific, so `f[x_Integer]` precedes `f[x_]`;
    * list assignment recurses into nested lists.
  * Fix: automatic simplification nested a product in a product, or a sum in a sum, when like
    factors or terms collected into one (unit tests in `Test.Cassini.Simplify.Automatic`).
  * `SetAttributes` and `ClearAttributes` no longer evaluate their attributes twice.
  * Fixes from the third review of the milestone 1a PR, each with a regression case (0031–0034):
    * a condition on an upvalue's or tag assignment's left-hand side no longer hides its
      arguments' tags;
    * `HoldPattern` neither makes a rule more specific nor makes `f[2]` and `HoldPattern[f[2]]`
      two rules;
    * the attribute names are `System`` symbols;
    * `Part` of `{}` or `f[]` is `Part::partw`, not `Part::partd`.
  * Fixes from triaging the corpus cases the attribute names brought into scope, each with a
    regression case (0035–0036):
    * `Attributes` takes a name, and `Attributes[s] = {…}` replaces the attributes;
    * `Unprotect` on a `Locked` symbol is `Protect::locked`;
    * a `Sequence` spliced under `HoldFirst` or `HoldRest` goes round again, so an argument it
      moves out of the held position is evaluated.
  * Fixes from the fourth review of the milestone 1a PR, each with a regression case (0037–0038):
    * `Part` with `All` or a list of indices on an atom is `Part::partd`, not the atom's head
      applied to nothing;
    * an argument `Evaluate` forced in a held position is not evaluated again when a `Sequence`
      splices it out of that position, so its messages are emitted once.
  * Fix: a part assignment whose index is not a part specification, such as `m[[x]] = 1`, is
    `Set::pkspec1`, not `Set::partw` (regression case 0039).
  * Fix: an index that is not a part specification is `Part::pkspec1`, not `Part::pkspec`, and
    `Part` and part assignment check every index before taking a part, so it wins over an index
    out of range or an atom (regression cases 0039–0040).
  * Part assignment takes `All` (regression case 0041).
  * The `Kernel` effect's operations are generated by `effectful-th`'s `makeEffect`, not written
    by hand; their signatures gain `HasCallStack`.
  * `cassini-corpus` and `cassini-oracle` no longer count two different outputs as equal because
    neither reads as FullForm.
  * The Wolfram documentation extractor holds the arguments of a symbol the example gave a hold
    attribute, rather than evaluating them while normalizing (D27).
* Stage 0 (DESIGN.md §3, §10):
  * Exact numbers (`Cassini.Number`).
  * Interned symbols (`Cassini.Core.Symbol`).
  * The abstract `Expr`, with pattern synonyms and smart constructors.
  * Hash-only and weak-table interning behind the `intern` flag (`Cassini.Core.Intern`).
  * Cohen's canonical order, extended to every term (`Cassini.Core.Order`).
  * `recursion-schemes` traversal and `rewriteM`.
  * Cohen's structural operators (`Cassini.Structure`).
* Tooling (DESIGN.md §2.3–§2.8):
  * The `cassini-prelude` sublibrary.
  * The full warning set.
  * `.hlint.yaml` layering rules with fixtures.
  * The `cassini-test` suite.
  * Doctests.
  * `cassini-bench` with committed baselines.
  * CI.
* Fixes after the Stage 0 review:
  * `neg` and `isInteger` handle a raw, unnormalized `NRat`: `neg` normalizes its result, and
    `isInteger (NRat (4 % 2))` is `True`.
  * Every node, whether built by a smart constructor or a fold's `embed`, goes through one
    function, so construction cannot drift between the two.
  * `Cassini.Core.Intern` is private to `Cassini.Core.**` under the layering rules.
  * The allocation gate allows 1 KiB of absolute slack (`--slack`), so near-zero baselines do not
    fail on noise.
  * CI's Haddock step uses the same cabal flags as the other steps.
  * Tests that could not fail now can: the `Power[x]` kind test, the sort property, and the
    linear-time equality test.
  * `lint/check-layering.sh` stops on a fixture hlint cannot parse, or when hlint is missing,
    instead of passing an allowed fixture vacuously.
  * DESIGN.md §8.1 and `bench/check-allocation.py` say how baselines are built (plain
    `cabal bench`), and that allocation under the `intern` flag varies by a few percent.
  * Both benchmark baselines are regenerated with plain `cabal bench` at the current code, and
    D2's figures are rewritten from them. The decision, provisionally off, stands.
