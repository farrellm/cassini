# Roadmap: the pull requests that finish `DESIGN.md`

Written 2026-12-17, after PR #44 (milestone 3d). This file orders the work and nothing more. It
does not decide anything. Each PR below answers its `DESIGN.md` rows in that PR (rule 2), adds a
**Done** paragraph to §10 the way 3a–3d did, and then removes its own entry here. When the last
entry is gone, delete this file.

## What is left

Stage 0, Milestone W, all of Stage 1, Stage 2, and Stage 3's milestones 3a–3d are done. What is
left comes from five places in `DESIGN.md`:

1. **§10's Stage 3 tracks**: Zeilberger, F4, `Solve`, `Series`, `Limit`, Rubi coverage,
   transcendental Risch, linear algebra and vector calculus (the last two in §6.6). Each already has its done-when criterion in §10's table.
2. **Work that 3a and 3d named and put off.** The `Sum` builtin for a symbolic bound (§6.3, §6.5,
   D21) and simplification with side relations inside `Simplify` (§6.1's acceptance test, D17).
3. **Builtins listed in §2.2 and §6.5 that do not exist yet**: `Series`, `Normal`, `Limit`,
   `Solve`, and `Sum`/`Product` with a symbolic bound. (`Coefficient`, `Exponent`, `Variables`,
   `Resultant` and `Discriminant` are already built, and A1 built `Collect` and `ExpandAll`.)
4. **Deferred decisions whose triggers the work above will fire**: D17, D20, D21, D22, D43, D54,
   D57 and D60. A PR that fires one of them answers that row (§11.2: an answer, not a deletion).
5. **Gaps that `DESIGN.md` records but no milestone or track schedules**, where the work above
   leans on them: definite integrals (§6.5), multivariate factorization by Hensel lifting (D56),
   Cohen's `Simplify_exp` (§4.11, D17), and the evaluator's settled-subterm marker and recursion
   depth (D14, D47). Their triggers have fired or are near; they are B3, D4, P1 and K1.

One thing is **not scheduled**: inexact numbers (D9). Its trigger has not fired; it has an
entry at the end of this file so that the cases waiting on it have somewhere to point.

Two things are **out of scope on purpose**, and nothing below should creep into them. The
algebraic case of Risch is not a roadmap item (§6.2). Karr/Schneider difference-field summation is
not scheduled (§6.3).

## Order and dependencies

```
A5 exact constant values (D60) ───────────────────────────────────── (independent)
A2 inverse hyperbolic fns ──► F1 Rubi coverage stream (folders 6–7)
A3 Gamma/Pochhammer (D21a) ──► A4 Sum/Product, symbolic bound
B1 Simplify side relations (D17) ─► B3 Simplify_exp
B2 F4 ─────────────────────► (optional speedup for C3)
C1 complex numbers (D20) ──► C3 Solve, polynomial ──► (D57 radicals in E1)
C2 Solve, linear ──────────► C3
D1 Series library+builtin ─► D2 Series, elementary ─► D3 Limit ─► D4 definite integrals
P1 multivariate Hensel lifting (D56) ─────────────────────────────── (independent)
P2 one reading of a symbolic power (§5.1) ─────────────────────────── (independent)
K1 settled-subterm marker, recursion depth (D14, D47) ─────────────── (independent)
L1 Dot/Inner/Outer/Transpose (D36, D44) ─► L2 Det/Inverse/LinearSolve ─► C2 Solve, linear
L2 + C1 + C3 ─► L4 eigenvalues
L3 Grad/Div/Curl/Laplacian ───────────────────────────────────────── (independent)
E1 RootSum radicals / Rioboo real form (D57)
E2 rational integration over ℚ(params) (D43, D57) ─► R1…R5 Risch
X1 unplanned special functions: D-rows for Rubi's divergences ─────── (independent)
S1 Zeilberger (library)
R1 towers ─► R2 primitive ─► R3 hyperexponential ─► R4 hypertangent ─► R5 builtin + NotElementary (D21b)
```

The suggested order follows §10's own rule for Stage 3: cheapest first, and each PR after the one
whose machinery it reuses. Within that, the order is **A → B1 → C → D → S1 → E → R**, with P1, P2, K1 and L3 wherever there is
room. L1 and L2 come before C2, since C2's elimination is L2's. F1 runs
alongside everything else, and B2 can go anywhere after 3d. The phases do not block each other
except where an arrow says so, so two people can take two letters at once.

## Every PR, whatever it builds

This is CLAUDE.md's rule 5 and §2.8, repeated here so that no entry below has to say it again:

- `DESIGN.md` changes in the same PR. That means the §10 Done paragraph, an answer in every §11.2
  row the PR fires, and the departures it found, each recorded in its own section.
- Every bug fixed gets a numbered case in `cassini-core/test/regress/` and a `CHANGELOG.md` line.
- Goldens are read before they are accepted.
- The PR passes under both `intern` settings with `-Werror`: `cassini-test`, `hlint`, `ormolu`,
  the layering fixtures, the common stanzas, the Haddock floor and the doctests.
- Any module that implements a published algorithm names its source in its header (rule 4).
- The result forms are read off WL 15.0.1 and pinned in a test, as 2a–3d did (§6.5).
- Wolfram corpus pages that come into scope get triaged. The ratchet only rises, and nothing in
  it breaks.

---

## Phase A — cheap builtins and the special functions they unblock

### A2. Inverse hyperbolic functions

- **Waits for:** nothing. D21 says they "would join §4.11 by its pattern".
- **Scope:** `ArcSinh` … `ArcCsch` get downvalues, special values, parity and `Derivative`
  subvalues in `Cassini.Builtins.Elementary` and `Cassini.Simplify.Elementary`. `TrigExpand` and
  `TrigReduce` leave them alone unless WL doesn't.
- **Done when:** the elementary-track property rows cover them, and their Wolfram pages are
  triaged.
- **Also:** this PR records D21's partial answer for the elementary half. Rubi folder 7's scope
  goes from 1 problem to most of 6,552: 6,557 Rubi integrands name an inverse hyperbolic function
  (`corpus/rubi-feature-analysis.md`). The PR records the new in-scope counts. Solved counts
  must not fall. Rules for these functions are F1's work, not this PR's.
- **Size:** medium.

### A3. `Gamma`, `Pochhammer` and `Factorial` of a symbol (D21, first half)

- **Waits for:** nothing.
- **Scope:** the functions themselves, with no numerics (D9 still holds):
  - exact values at integers and half-integers;
  - `Pochhammer[a, n]` for an integer `n`, expanded as a product;
  - the shift identities that Gosper's closed forms need;
  - `FunctionExpand`-style rewriting only as far as `Sum` needs it.
- **Done when:** the forms are pinned against WL 15.0.1, and the corpus pages are triaged.
- **DESIGN.md:** D21 answered for `Gamma`/`Pochhammer`. `Erf`, `Ei` and `PolyLog` stay deferred
  until R5.
- **Size:** medium.

### A4. `Sum` and `Product` with a symbolic bound

- **Waits for:** A3. Uses 3a's `Cassini.Summation.Gosper`.
- **Scope:** `Sum[t, {k, a, n}]` for a hypergeometric `t`:
  1. Compute the ratio `t(k+1)/t(k)` as a rational function over `Q` or `Frac v`. If `t` is not
     hypergeometric, the call stays unevaluated.
  2. Run Gosper.
  3. Write `z(n) = y(n) t(n)` as a closed form, using A3's functions.
  4. Apply the bounds.

  Products of hypergeometric terms get their own `Product` rule. §6.3 says the builtin must bound
  Gosper's time ("What is left of Step 3's cost"); this PR picks that bound, a cap on `d`, and
  records it in §6.3.
- **Done when:** `Sum` reproduces the closed forms of 3a's worked examples through the builtin, each
  checked by `T(n+1) − T(n) − t(n)` being `isZero`-`Just True`. Inputs with no hypergeometric
  antidifference stay unevaluated. The `Sum` pages are triaged.
- **Size:** medium–large.

### A5. The constants' exact values (D60)

- **Waits for:** nothing.
- **Scope:** the exact half of D60. These are not floating-point values, which are D9's.
  - **`Degree` inside the elementary functions.** A rational multiple of `Degree` is read as `π/180`
    by §4.11's rules for a rational multiple of `Pi`, so `Sin[60 Degree]` is `Sqrt[3]/2`
    (`wolfram/Sin/BasicExamples/2`). `Degree` on its own stays a symbol, as WL leaves it.
  - **`GoldenRatio` as `(1 + Sqrt[5])/2`,** reached through an `isZero` layer (§5.6), not through
    automatic evaluation. That way `GroebnerBasis` still sees a symbol (§6.5), and `Equal` and
    `Simplify` can still decide identities such as
    `Simplify[1 + 1/GoldenRatio - GoldenRatio]` is `0` (`wolfram/MatchQ/BasicExamples/3`).
- **Done when:** the corpus cases that `divergences.txt` lists under D60 pass and join the ratchet,
  or are moved under D9 or D21 with a reason.
- **DESIGN.md:** D60 answered, with its D9 and D21 remainders saying where they wait.
- **Size:** small.

## Phase B — the Gröbner payoff

### B1. `Simplify` with side relations (D17)

- **Waits for:** 3d.
- **Scope:** `Simplify[e, rels]`, where `rels` are polynomial equations. The method is Cohen ch. 8:
  normal form modulo the relations' Gröbner basis, taken through `PolynomialReduce`. Once that
  exists there is a second strategy beside `Simplify_trig`, so D17 fires. This PR picks the
  complexity measure that chooses between the two strategies, and records it in §4.12.
- **Done when:** `Simplify[x^2 + y^2 + x, x^2 + y^2 == 1]` gives `1 + x`, as §6.1's acceptance test
  states, and Cohen ch. 8's side-relation simplification examples reproduce through `Simplify`.
- **DESIGN.md:** D17 answered, and §4.12's Simplify described as having two strategies.
- **Size:** medium.

### B2. F4 (track)

- **Waits for:** 3d.
- **Scope:** add F4 to `Cassini.Groebner` behind the same interface as Buchberger, a strategy
  beside `groebnerBasisBy`. Each step builds a Macaulay matrix and reduces it with sparse linear
  algebra; ishii2018 is the Haskell reference. F5 is not planned.
- **Done when:** F4's reduced bases equal Buchberger's on all of §8.5's ideals, and the
  Buchberger/F4 ratio is recorded in §8.5's table. katsura-5 in lex and cyclic-7 in degrevlex are
  retried under the two-minute timeout, and their result is recorded either way.
- **Also:** a property test holds F4 to Buchberger's basis. The PR decides which algorithm is the
  default and records the reason in §6.1.
- **Size:** large.

### B3. Cohen's `Simplify_exp` (D17's other strategy)

- **Waits for:** B1, which settles the measure that chooses between strategies.
- **Scope:** §4.11 explains why `Expand_exp` and `Contract_exp` are not implemented as automatic
  rules: an exponential-expanded form cannot survive evaluation. Inside `Simplify` that does not
  apply, so this PR adds `Simplify_exp`: rationalize, then contract the exponentials in the
  numerator and the denominator. It becomes a third strategy under B1's measure. There is still no
  `ExpExpand` builtin, which matches WL.
- **Done when:** the worked examples of `Simplify_exp` in Cohen's §7.2 reproduce through
  `Simplify`, and `Simplify`'s exponential cases on the Wolfram pages are triaged.
- **Size:** medium.

## Phase C — `Solve`

### C1. Complex numbers (D20, D19)

- **Waits for:** nothing. This PR comes first in the phase because C3 cannot answer `x^2 + 1 == 0`
  without it, and that is D20's trigger. It also matters to the Rubi suite: `I` puts 2,792 of its
  integrands out of scope, mostly folder 4's `(a + I a Tan[x])^n` family, and 517 more answers
  need it (`corpus/rubi-feature-analysis.md`).
- **Scope:** this PR makes the decision D20 left open: a Gaussian-rational `Number` constructor in
  the reserved slot (§3.1), or a symbolic `I` with `I^2 → -1`. Then it builds:
  - `Complex[a, b]` atoms, following D37's reading;
  - `Re`, `Im`, `Conjugate`, `Abs` and `Arg` on exact values;
  - `DirectedInfinity` with complex directions.

  D19 (`E^(I π) → -1`, `TrigToExp` and `ExpToTrig`) is in scope only if it comes nearly free.
  Otherwise it is recorded as still deferred. The same goes for `Log[-r] → I π + Log[r]`, which
  §4.11 says waits on complex numbers.
- **Done when:** the `Number` laws in §7.3 hold over the new constructor under both precisions, and
  the corpus pages are triaged.
- **Risk:** this touches the canonical order (§3.5) and automatic simplification (§4.6). Run the
  §8.6 allocation gate before deciding.
- **Size:** large.

### C2. `Solve`, linear systems

- **Waits for:** L2.
- **Scope:** new module `Cassini.Solve` (§2.2), using L2's fraction-free elimination
  (`Cassini.Matrix`, §6.6). The library returns a triangular system. The `Solve` builtin in
  `Cassini.Builtins.Polynomial` turns that into `{{x -> a, …}}` (§6.5).
  - An inconsistent system gives `{}`.
  - An underdetermined one leaves the free variables free, as WL does.
  - Parametric systems are not split into cases (§6.5). D22 is checked and kept, unless a case in
    scope forces it.
- **Done when:** the track's criterion holds for linear systems. Every returned solution,
  substituted back, makes each equation's difference `isZero`-`Just True`. That check is a property
  test over random systems.
- **Size:** medium.

### C3. `Solve`, polynomial equations and systems

- **Waits for:** C1, C2 and 3d. B2 makes it faster but is not required.
- **Scope:**
  - **Univariate:** factor with `Factor`, solve the linear and quadratic factors in radicals
    (complex roots come from C1), and leave higher-degree irreducible factors as `Root` objects or
    unevaluated. Which of those two is recorded in §6.5.
  - **Systems:** a lex Gröbner basis, then back-substitution through the triangular form.
  - Using `Solve` fires D54, which asks whether an identity is left as an equation; this PR answers
    it.
- **Done when:** the track criterion holds over the whole of `Solve`'s scope, as a property row
  and on `Solve`'s triaged Wolfram pages.
- **Size:** large.

## Phase D — `Series` and `Limit`

### D1. `Series` over rational functions

- **Waits for:** 2a.
- **Scope:** new module `Cassini.Series`, a truncated power series type used as a coefficient
  ring, built on §5.2's representations. It handles Laurent series, meaning a negative `nmin`. The
  builtin side adds:
  - `Series[f, {x, x0, n}]`, returning `SeriesData[x, x0, coeffs, nmin, nmax, den]`;
  - printing with `O[x]^n`, and the `O` head itself;
  - `Normal`;
  - arithmetic on two `SeriesData` values, truncated to the smaller order (§6.5).
- **Done when:** for arithmetic and rational functions, the coefficients agree with repeated `D`
  at the expansion point, as a property row in §7.3.
- **Size:** medium.

### D2. `Series` of elementary functions

- **Waits for:** D1.
- **Scope:**
  - composition with the known series of `Exp`, `Log`, `Sin` and the other circular, hyperbolic and
    inverse functions;
  - expansion at a point where `f` has a pole or a log singularity, as far as Laurent plus `Log[x]`
    terms reach;
  - Puiseux exponents (`den > 1`) for radicals.

  Whether essential singularities stay unevaluated is recorded in §6.4.
- **Done when:** the `Series` track criterion holds over elementary functions, and `Series`' pages
  are triaged.
- **Size:** medium–large.

### D3. `Limit`

- **Waits for:** D2.
- **Scope:** new module `Cassini.Limit`. A limit at a finite point is the leading term of the
  series. A limit at `±Infinity` substitutes `x → 1/x` first. `Direction` is supported. The answer
  is a value or a `DirectedInfinity` (§4.15); anything the series cannot decide stays unevaluated,
  never a guess (§6.5). The incompleteness is documented in §6.4. If a Gruntz-style
  most-rapidly-varying-subexpression method is wanted, that is a separate decision, recorded as
  such.
- **Done when:** every value it returns agrees with the test evaluator approaching the point (the
  track criterion), and `Limit`'s pages are triaged.
- **Size:** medium.

### D4. Definite integrals

- **Waits for:** D3. E1 is not required, but makes the answers readable.
- **Scope:** `Integrate[f, {x, a, b}]`, which §6.5 currently leaves unevaluated. The plan is an
  antiderivative from tiers 1–3, then `Limit` at each endpoint, with infinite endpoints included.
  The part that needs most care is checking for poles and branch cuts inside `[a, b]`. Where that
  check cannot decide, the call stays unevaluated rather than answering wrongly (§6.5's "never a
  guess"). A parameter that would need a case split stays unevaluated as well; that is D22's
  trigger, and this PR checks it.
- **Done when:** each answer agrees with the test evaluator's numerical quadrature, as a property
  row, and the definite-integral examples on `Integrate`'s Wolfram pages are triaged.
- **Size:** medium–large.

## Phase S — summation

### S1. Zeilberger (track)

- **Waits for:** 3a.
- **Scope:** new module `Cassini.Summation.Zeilberger`, creative telescoping over a
  `SummationField`. It uses Gosper's machinery with unknown coefficients for the recurrence. It
  returns the recurrence and its certificate. It is a library only, as 3a was: a definite `Sum`
  would need a solver for the recurrences (Hyper), which no section of `DESIGN.md` schedules. If
  a definite-sum builtin is wanted, it needs a decision in §6.3 first.
- **Done when:** the source's Zeilberger chapter's worked examples reproduce, each certificate
  verified exactly, and a `Zeilberger` property row is added to §7.3.
- **Size:** medium.

## Phase E — integration output and parameters

### E1. `RootSum` radicals and the real form (D57, first half)

- **Waits for:** 3b. C1 is needed only if radicals with `I` are wanted.
- **Scope:**
  - `RootSum` writes the roots of a quadratic factor as radicals, as WL does.
  - Rioboo's algorithm (§6.2, D57) gives `Integrate` real arctangents, so that
    `Integrate[1/(x^2 + 1), x]` is `ArcTan[x]`.
  - A `rationalRoots` function is shared with `Cassini.Poly.Dispersion` (D57's note).
  - Symmetric-function sums of a polynomial form, so that `RootSum[#^3 - 2 &, #^2 &]` is `0`.
- **Done when:** D57's own examples match WL 15.0.1, and the Rubi ratchet does not fall. It should
  rise: the PR records the new per-folder counts against 3c's table.
- **Size:** medium.

### E2. Rational integration and `Apart` over ℚ(v₁, …, vₖ) (D43, D57, second half)

- **Waits for:** 3a's `Frac v`.
- **Scope:** `integrateRational` and `Apart` over `Frac v`, so a parameter may appear in any
  denominator: `Integrate[1/(x^2 + a), x]`, and `Apart[1/((a + x) (b + x) (c + x)), x]`. The cost
  is the risk (§5.3: every operation reduces by a multivariate GCD), so this PR adds a benchmark
  in §8.5.
- **Done when:** the `Integrate` row also passes over ℚ(a), the D43 corpus cases pass or carry a
  reason, and the Rubi counts are recorded.
- **Why now:** R1–R5 need it. Integrands in a tower carry the tower's generators as parameters
  (D57's trigger).
- **Size:** medium–large.

## Phase R — transcendental Risch (track; §6.2 tier 3)

The reading is Bronstein ch. 3 and ch. 5–8 (§6.2). R1 creates a new module,
`Cassini.Integrate.Risch`. Each PR checks every result by `D ∘ ∫ ≡ id` and reproduces the worked
examples of the chapters it covers.

### R1. Differential fields and monomial extensions (ch. 3)

- **Scope:**
  - Towers `K(t₁, …, tₙ)`, with `tᵢ` primitive (a `Log`), hyperexponential (an `Exp`) or
    hypertangent (a `Tan`).
  - Reading an `Expr` integrand into a tower, and the structure theorems that keep the generators
    algebraically independent.
  - The derivation, plus the canonical and splitting factorizations.
- **Done when:** ch. 3's examples reproduce, and the tower reader passes a property test that
  rebuilds the `Expr` it read.
- **Size:** large.

### R2. The primitive case, with limited integration (ch. 5, ch. 7)

- **Done when:** ch. 5's primitive-case examples reproduce, `D ∘ ∫ ≡ id` holds on every answer, and
  the non-elementary ones return `NotElementary`.
- **Size:** large.

### R3. The hyperexponential case and the Risch differential equation (ch. 5, ch. 6)

- **Done when:** ch. 6's RDE examples reproduce, along with ch. 5's hyperexponential ones.
- **Size:** large.

### R4. The hypertangent case and the coupled system (ch. 5, ch. 8)

- **Done when:** ch. 8's examples reproduce, along with ch. 5's hypertangent ones.
- **Size:** large.

### R5. `Integrate` tier 3, and the special functions it needs (D21, second half)

- **Scope:** `Integrate` tries tier 1, then tier 2, then tier 3, and records the dispatch in §6.2.
  - A `NotElementary` result leaves the call unevaluated. Where the source names the answer, `Erf`
    or `Ei` is written instead; that fires D21's second trigger, and this PR adds those functions
    and their derivatives.
  - `PolyLog` is decided here as well. It is what would solve 3c's five unsolved tier-1 problems,
    and it is the largest of D21's functions in the Rubi suite: 3,330 problems need it, against
    1,598 for `Erf` and the Fresnel functions, 729 for the Gamma family and 567 for the
    exponential integrals (`corpus/rubi-feature-analysis.md`).
- **Done when:** the Risch track's criterion is met in full. The Rubi per-folder counts are
  recorded; folders 2 and 3 should move most.
- **Size:** medium.

## Phase P — factorization

### P1. Multivariate factorization by evaluation and Hensel lifting (D56)

- **Waits for:** nothing. This is 2b's own follow-up.
- **Scope:** `Cassini.Poly.Factor` factors in several variables by substitution today, and
  gives up past its limits, keeping the polynomial whole (§5.5, D56). This PR adds the next step
  that §5.5 and D56 name: evaluate at a point, factor the univariate image, then lift the factors
  by multivariate Hensel lifting. Univariate recombination is still exponential. Van Hoeij is a
  separate decision, recorded in D56 either way.
- **Done when:** D56's 29 corpus cases pass or carry a narrower reason, `Factor` gives a complete
  factorization wherever the old limits used to fire, and §8.5 records the cost against the old
  method.
- **Also:** C3 (solving systems) and E2 (parameters) both factor in several variables, so they
  benefit from this.
- **Size:** large.

### P2. One reading of a symbolic power (§5.1)

- **Waits for:** nothing. Found in PR #48's review.
- **Why:** `Cassini.Poly.Convert` reads a power through its exponent in two steps. `symbolicPower`
  takes out one integer, and `symbolicRoot` repeats it until nothing is left. A number times a sum is
  not distributed first, so one power is read two ways: `Factor[(x^(1/2 + n))^2 - 1]` is
  `-1 + x^(1 + 2 n)`, and `Factor[x^(2 (1/2 + n)) - 1]` is `(-1 + x^(1/2 + n)) (1 + x^(1/2 + n))`.
  WL 15.0.1 gives `-1 + x^(1 + 2 n)` for both.
- **Scope:** make `exponentTerms` distribute a number over a sum, and have `symbolicRoot` take the
  signed integer content of those terms once, in place of `symbolicPower` and the repetition.
  `reciprocalPower`, `splitPower`, and `Groebner`'s `related` and `fractionalPower` then read the same
  terms. A rational multiple stays D55's.
- **Done when:** both inputs above give WL's answer, in a new regression case; 0235, 0237, 0241 and
  0243–0249 still pass; and no ratchet case breaks.
- **Risk:** `isZero` reads powers through this too, so the full Rubi run has to come before the merge.
- **Size:** small.

## Phase K — the evaluator

### K1. The settled-subterm marker and the recursion depth (D14, D47)

- **Waits for:** nothing.
- **Scope:** both rows are about what the evaluator counts and what it evaluates again, so they
  go in one PR.
  - **D14:** mark an expression as already evaluated, so the fixed point stops re-evaluating
    settled subterms. That closes §4.4's partial fix for repeated messages, and stops a `RootSum`
    being factored on every evaluation (D57).
  - **D47:** settle what `$RecursionLimit` counts, from probes against WL, so a deep but finite
    input stops hitting the limit where WL does not.
- **Done when:** `Plus[Part[{1, 2}, 3], x, x]` emits `Part::partw` once, as WL does, with a new
  regression case for it next to 0013, which pins the case already fixed; D47's 1022-level `Length` example evaluates; and §8.4's
  fixed-point rows record the change. Any allocation regression fails CI as usual.
- **Risk:** this is the evaluation sequence, which the step order and the rule ladder make fragile
  (rule 5). Regression cases go in first.
- **Size:** medium–large.

## Phase L — linear algebra and vector calculus (§6.6)

### L1. `Dot` and the structural matrix builtins (D36, D44)

- **Waits for:** nothing.
- **Scope:**
  - the `.` syntax in the parser and printer, which answers D36 for `Dot`;
  - `Dot` on vectors and matrices of compatible depth, with `Dot::dotsh` for a shape mismatch;
  - `Inner` and `Outer`, which answers D44 for the two;
  - `Transpose`, `IdentityMatrix`, `DiagonalMatrix`, `Tr` and `Cross`.

  No elimination yet: all of these are structure.
- **Done when:** the forms are pinned against WL 15.0.1, and the pages are triaged into the
  ratchet.
- **Size:** small–medium.

### L2. `Cassini.Matrix` and the elimination builtins

- **Waits for:** L1.
- **Scope:** new module `Cassini.Matrix`, Bareiss's fraction-free elimination over ℤ and over
  `Multi v Lex Q` (§6.6), with the pivot test through `isZero` that §6.6 describes. On top of it:
  `Det`, `Inverse` (`Inverse::sing` when singular), `LinearSolve`, `RowReduce`, `MatrixRank`,
  `NullSpace` and `CharacteristicPolynomial`.
- **Done when:** the linear-algebra track's criterion holds without its eigenvalue part. That is,
  the `Matrix` row (§7.3) passes, and the pages of the elimination builtins are triaged. §8.5 gains
  a determinant benchmark over integer and parametric matrices, which tells D61 and the modular
  determinant (§6.6) whether they are needed.
- **Size:** medium–large.

### L3. `Grad`, `Div`, `Curl` and `Laplacian`

- **Waits for:** nothing. `D` already does the gradient, Jacobian and Hessian (§4.9).
- **Scope:** the four operators as rules over `D`'s list forms, in Cartesian coordinates only.
  Coordinate systems wait on D62.
- **Done when:** the vector-calculus track's criterion holds: the `VectorCalculus` row (§7.3)
  passes, and the four pages are triaged, with their coordinate-system cases listed under D62.
- **Size:** small.

### L4. `Eigenvalues` and `Eigenvectors`

- **Waits for:** L2, C1 and C3.
- **Scope:** the roots of `CharacteristicPolynomial` by C3's univariate solver, with complex roots
  from C1. Eigenvectors come from L2's `NullSpace` of `m − λI` at each root. A root C3 leaves
  unsolved leaves the call unevaluated, or gives `Root` objects if C3 chose them.
- **Done when:** the linear-algebra track's criterion holds in full, including a property that
  `m.v ≡ λ v` for every pair returned.
- **Size:** medium.

## Phase F — Rubi coverage (track, continuous)

**F1** is a stream of small PRs, not a single one. Its goal is §10's: every in-scope problem is
solved or listed in `divergences.txt` with a D-number or `pending §N`; none fails; none is
undecided. Each PR records its per-folder deltas against 3c's table, and the solved count only
rises. `corpus/rubi-feature-analysis.md` (2026-12-17) says what each unsolved problem needs. In
rough order of yield:

1. **Folder 4's undecided problems.** These come from the 3′ budget on sines and cosines whose
   arguments are in ratio (§5.6). This is zero-test work: the target is zero undecided problems.
2. **Algebraic integrands.** 17,247 unsolved problems have a radical in the integrand and an
   elementary answer: 10,561 in folder 1 and 4,547 in folder 4. The work is tier-1 rules for
   `(a + b x)^(p/q)` and binomial forms, by substitution. This is the largest pool.
3. **The 10,024 unsolved problems with an elementary answer, and neither a radical nor a
   symbolic exponent**, mostly in folders 4, 1 and 6. These are rule families on the 3c pattern;
   R2–R4 reach some of them.
4. **Folders 5 and 6** (inverse trigonometric and hyperbolic functions, 0 solved): the rule
   families for those integrands. Folder 6 also needs A2.
5. **Folder 7**, after A2.
6. **Folders 2 and 3**: whatever R5 leaves unsolved, plus tier-1 families past D59's recursion
   limit, if a case calls for one.
7. **Folder 8**: special functions, each one opened by a corpus measurement as D21 requires.
8. **The 2,664 problems for which Rubi gives no antiderivative** (`Unintegrable`,
   `CannotIntegrate`) have no reference answer. List them in `divergences.txt` under the row that
   X1 opens, so they stop counting as gaps.

D58's trigger (a nightly run longer than an hour) is checked on every F1 PR. More rules will
lengthen the run.

## Phase X — the special functions no design covers

### X1. Record the four unplanned families as deferred decisions

- **Waits for:** nothing. This PR changes `DESIGN.md` only.
- **Why:** 14,536 problems of the Rubi suite need one of four families of functions that
  `DESIGN.md` does not plan and D21 does not name (`corpus/rubi-feature-analysis.md`):
  - elliptic integrals (`EllipticF`, `EllipticE`, `EllipticPi`): 8,729 problems;
  - hypergeometric functions (`Hypergeometric2F1`, `AppellF1`): 4,282;
  - the trigonometric and hyperbolic integrals (`SinIntegral`, `CosIntegral`, `SinhIntegral`,
    `CoshIntegral`): 1,127;
  - `ProductLog`: 398.

  The Rubi-coverage track asks for every in-scope problem to be solved or listed with a D-number,
  and there is no row these can be listed under.
- **Scope:** decide, for each family, whether it is a deferred decision with a trigger or out of
  scope as the algebraic case of Risch is (§6.2). Elliptic integrals mostly come from radicals of
  cubics and quartics, which is close to that case. Then:
  - widen D21 or open new rows, with triggers;
  - open a row for the problems Rubi itself does not integrate (F1 item 8);
  - list each affected problem in `divergences.txt` under its row.
- **Done when:** every unsolved in-scope problem whose Rubi answer needs one of these families, or
  that Rubi does not integrate, is listed under a D-number. The track's "solved or listed" count
  is recorded.
- **Size:** small (`DESIGN.md` and the manifest only).

## Not scheduled — inexact numbers (D9)

D9's trigger is "when they are needed", and nothing above needs inexact numbers. This entry exists
so the work has a shape when the trigger fires. Waiting on it, as of this writing:

- D60's numerical half: comparisons such as `2 < Khinchin < 3`, and `Round[Glaisher^100]`. The
  corpus lists these cases under D9.
- D15, a numerical layer in `isZero`. D15 waits on interval arithmetic with certified bounds, not
  just on floating-point values.

The scope, once the trigger fires:

- a constructor in `Number`'s reserved O-7 slot (§3.1), with its place in the canonical order
  (§3.5) and in automatic simplification (§4.6);
- `N` with a precision;
- numerical values for `Pi`, `E` and D60's constants.

D15 would be a follow-up after that. This is large, and it touches the same places C1 does, so if
both are wanted, decide the `Number` representation for both at once.
