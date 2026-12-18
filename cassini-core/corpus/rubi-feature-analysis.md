# What the Rubi suite's problems need

A measurement, taken 2026-12-17, of which features each problem of the Rubi test suite
(`DESIGN.md` §7.8) needs, and how cassini fares on each kind. It was taken at commit `337e9f075`,
with the suite fetched at its pinned commit `32b79ce`.

This file is a snapshot, not a ratchet. Nothing reads it, and the figures go stale as `Integrate`
gains rules. It records no decision. Where a figure bears on one, the decision belongs in
`DESIGN.md` §11.2, and the work in `ROADMAP.md`.

**Most of what is unsolved has an elementary antiderivative, and most of that has a radical in
the integrand.** The largest blocks that need something cassini does not plan to have are elliptic
integrals (8,729 problems) and hypergeometric functions (4,282).

## Method and limits

- **Outcomes come from a full run.** `cassini-corpus --source rubi --verbose`, run from
  `cassini-core/` at that commit, took 215 s on eight threads. It gave 61,019 problems in scope:
  9,178 solved, 384 undecided, 51,457 unsolved, none failed, and none not run. Those are the counts
  the run reports, and they match `corpus/passing/rubi.txt`.
- **Problems are read as `Test.Rubi` reads them**: the same files, in the same order, with the
  same IDs and the same scope rule. `corpus/tools/rubi_features.py` reproduces the run's in-scope
  count for every folder.
- **Features are read from names**, as `corpus/scope-analysis.md` reads them: the script holds one
  regular expression per feature area, and the first match wins.
  - An **out-of-scope** problem is classed by the names in its integrand that the registry does
    not define.
  - An **unsolved** problem is classed by the non-elementary functions in Rubi's own answer. If
    there are none, it is classed by the integrand's shape: a radical, or a symbolic exponent. Both
    shapes are regular expressions over the text.
- **Every problem is counted once**, under the first feature, in the tables' row order, that
  applies to it. So a problem whose answer has both an elliptic and a hypergeometric function
  counts as elliptic. The group totals do not depend on that order; the per-feature rows do. The
  last table counts each feature wherever it occurs.
- **Rubi's answer is one antiderivative, not the only one.** Some hypergeometric answers with a
  symbolic exponent reduce to elementary functions for particular values. So the non-elementary
  rows are upper bounds.
- **An `If` in an answer is not a conditional result.** Rubi's answers use
  `If[$VersionNumber<9, …]` to choose an answer by WL version; 508 lines have one. No answer in the
  suite uses `Piecewise` or `ConditionalExpression`, so D22 blocks nothing here.

## Where the 72,253 problems go

| Outcome | Problems | % |
| :--- | ---: | ---: |
| Solved | 9,178 | 12.7 |
| Undecided: a gap in `isZero` (§5.6) | 384 | 0.5 |
| Out of scope: the integrand names a function cassini does not define | 11,234 | 15.5 |
| Unsolved: Rubi's answer needs a non-elementary function | 19,410 | 26.9 |
| Unsolved: Rubi gives no antiderivative either (`Unintegrable`, `CannotIntegrate`) | 2,664 | 3.7 |
| Unsolved: Rubi's answer is elementary | 29,383 | 40.7 |

## The partition, by folder

The folders are numbered as upstream: 0 independent test suites, 1 algebraic functions, 2
exponentials, 3 logarithms, 4 trigonometric functions, 5 inverse trigonometric functions, 6
hyperbolic functions, 7 inverse hyperbolic functions, 8 special functions.

| Group | Feature | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Total |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
|  | Solved | 697 | 5861 | 49 | 44 | 2527 |  |  |  |  | 9178 |
|  | Undecided |  | 9 |  |  | 375 |  |  |  |  | 384 |
| Out of scope: the integrand needs | Inverse hyperbolic functions |  |  |  | 6 |  |  |  | 6551 |  | 6557 |
| Out of scope: the integrand needs | Complex numbers (`I`) | 3 | 74 |  | 2 | 1918 | 480 | 315 |  |  | 2792 |
| Out of scope: the integrand needs | Error and Fresnel functions | 2 |  |  |  |  |  |  |  | 529 | 531 |
| Out of scope: the integrand needs | Lambert W (`ProductLog`) |  |  |  |  |  |  |  |  | 398 | 398 |
| Out of scope: the integrand needs | Trigonometric and hyperbolic integrals (Si, Ci, Shi, Chi) |  |  |  |  |  |  |  |  | 272 | 272 |
| Out of scope: the integrand needs | Gamma family |  |  |  |  |  |  |  |  | 234 | 234 |
| Out of scope: the integrand needs | `PolyLog` |  |  |  | 26 |  |  |  |  | 198 | 224 |
| Out of scope: the integrand needs | Exponential and logarithmic integrals (Ei, Eₙ, li) |  |  |  |  |  |  |  |  | 208 | 208 |
| Out of scope: the integrand needs | `Zeta` |  |  |  |  |  |  |  |  | 13 | 13 |
| Out of scope: the integrand needs | Other (`F0`), or an inexact number (D9) |  |  | 5 |  |  |  |  |  |  | 5 |
| Unsolved: Rubi's answer needs | Elliptic integrals and functions | 5 | 3811 |  |  | 4493 | 97 | 323 |  |  | 8729 |
| Unsolved: Rubi's answer needs | Hypergeometric functions (2F1, AppellF1) | 25 | 1898 | 10 | 34 | 2031 | 163 | 120 |  | 1 | 4282 |
| Unsolved: Rubi's answer needs | `PolyLog` | 29 |  | 67 | 1149 | 456 | 970 | 435 |  |  | 3106 |
| Unsolved: Rubi's answer needs | Error and Fresnel functions | 3 |  | 139 | 103 | 303 | 324 | 195 |  |  | 1067 |
| Unsolved: Rubi's answer needs | Trigonometric and hyperbolic integrals (Si, Ci, Shi, Chi) | 7 |  |  | 12 | 335 | 231 | 270 |  |  | 855 |
| Unsolved: Rubi's answer needs | Complex numbers (`I`) | 5 | 7 |  |  | 469 |  | 36 |  |  | 517 |
| Unsolved: Rubi's answer needs | Gamma family | 3 |  | 134 | 99 | 147 | 23 | 89 |  |  | 495 |
| Unsolved: Rubi's answer needs | Exponential and logarithmic integrals (Ei, Eₙ, li) | 29 |  | 147 | 171 | 6 |  | 6 |  |  | 359 |
| Unsolved | Rubi gives no antiderivative | 4 | 31 | 91 | 389 | 702 | 1058 | 364 | 1 | 24 | 2664 |
| Unsolved, elementary answer: the integrand has | A radical | 627 | 10561 | 69 | 221 | 4547 | 458 | 757 |  | 7 | 17247 |
| Unsolved, elementary answer: the integrand has | Neither a radical nor a symbolic exponent | 312 | 2922 |  | 197 | 3860 | 746 | 1931 |  | 56 | 10024 |
| Unsolved, elementary answer: the integrand has | A symbolic exponent | 118 | 523 | 254 | 632 | 303 | 35 | 238 |  | 9 | 2112 |
|  | **Total** | 1869 | 25697 | 965 | 3085 | 22472 | 4585 | 5079 | 6552 | 1949 | 72253 |

## Each feature, wherever it occurs

| Feature | Integrands naming it | Answers naming it | Unsolved answers naming it | Out of scope or unsolved, as first blocker |
| :--- | ---: | ---: | ---: | ---: |
| Elliptic integrals and functions | 0 | 8,955 | 8,729 | 8,729 |
| Inverse hyperbolic functions | 6,557 | 18,621 | 11,663 | 6,557 |
| Hypergeometric functions | 0 | 5,140 | 4,341 | 4,282 |
| `PolyLog` | 224 | 4,656 | 3,123 | 3,330 |
| Complex numbers (`I`) | 2,940 | 6,262 | 3,039 | 3,309 |
| Error and Fresnel functions | 531 | 2,059 | 1,101 | 1,598 |
| Trigonometric and hyperbolic integrals | 272 | 1,613 | 943 | 1,127 |
| Gamma family | 234 | 818 | 523 | 729 |
| Exponential and logarithmic integrals | 208 | 720 | 376 | 567 |
| `ProductLog` | 398 | 398 | 0 | 398 |
| `Zeta` | 14 | 7 | 0 | 13 |

An inverse hyperbolic function in an answer blocks nothing, since a logarithm can stand in for
it. In an integrand it puts the problem out of scope.

The symbols that out-of-scope integrands name and the registry lacks, by the number of problems
naming each: `I` 2,940, `ArcTanh` 2,630, `ArcCoth` 1,237, `ArcSinh` 1,128, `ArcCosh` 1,023,
`ProductLog` 398, `ArcSech` 290, `ArcCsch` 249, `PolyLog` 224, `Gamma` 208, `ExpIntegralE` 134,
`FresnelS` 109, `FresnelC` 109, `Erf` 105, `Erfi` 105, `Erfc` 103, `SinIntegral` 68,
`CosIntegral` 68, `SinhIntegral` 68, `CoshIntegral` 68, `ExpIntegralEi` 61, `PolyGamma` 18,
`Zeta` 14, `LogIntegral` 13, `LogGamma` 9, `F0` 4.

## What the figures say about the plan

These are readings of the tables against `DESIGN.md` and `ROADMAP.md`. They are not decisions.

- **The largest solvable pool is algebraic.** There are 17,247 unsolved problems whose integrand
  has a radical and whose answer is elementary: 10,561 in folder 1 and 4,547 in folder 4. Rubi
  reaches them by substitution rules, not by the algebraic case of Risch, which §6.2 rules out.
  That makes them the Rubi-coverage track's work.
- **Four families need functions that `DESIGN.md` does not plan**, 14,536 problems in all:
  - elliptic integrals, 8,729;
  - hypergeometric functions, 4,282;
  - the trigonometric and hyperbolic integrals, 1,127;
  - `ProductLog`, 398.

  D21 names none of them. The Rubi-coverage track requires every in-scope problem to be solved or
  listed in `divergences.txt` with a D-number, so these need a row to be listed under.
- **The inverse hyperbolic functions are the cheapest gain in scope**: 6,557 problems, nearly all
  of folder 7. Scope is not the same as solved.
- **Complex numbers reach 3,309 problems**: 2,792 out of scope, mostly folder 4's
  `(a + I a Tan[x])^n` family, and 517 whose answer needs `I`.
- **Among D21's functions, `PolyLog` is the largest**, at 3,330 problems. Next come `Erf` and the
  Fresnel functions (1,598), the Gamma family (729), and the exponential integrals (567).
- **Rubi gives no antiderivative for 2,664 in-scope problems.** There is no reference answer for
  them, so they are divergences rather than gaps in `Integrate`.
- **The 384 undecided are all in folders 1 and 4**, and §10's 3c paragraph already names their
  cause: the zero test's budget on sines and cosines whose arguments are in a ratio.
