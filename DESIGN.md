# Cassini — Design

A computer algebra system for Haskell: a Wolfram-Language-style term rewriting kernel with an exact
numeric and polynomial substrate underneath it.

This document is the architecture: what to build, in what order, with which boundaries, and how each
piece is tested and measured. It is ahead of the code — Stage 0 and milestones 1a–1c are built
(§10), and nothing after them is — so where the two disagree, this document is the intent and the
code is behind.

## 0. Scope and conventions

### 0.1 What this covers

All four build stages, at design depth:

| Stage | Substance | §  |
| :---- | :--- | :--- |
| 0 | Exact numbers, the `Expr` representation, interning, canonical order, traversal | [§3](#3-stage-0--foundations) |
| 1 | In three milestones (§10): 1a attributes, rule tables, the evaluation sequence, automatic simplification; 1b the pattern matcher; 1c pure functions, `D`, surface syntax. Not gating: elementary functions, control flow, logic, radicals and integer functions | [§4](#4-stage-1--the-kernel) |
| 2 | Polynomials, GCD, zero testing and their builtins (2a); modular GCD and factorization (2b) | [§5](#5-stage-2--the-polynomial-substrate) |
| 3 | Gröbner bases, integration, summation; exact linear algebra and vector calculus | [§6](#6-stage-3--the-hard-algorithms) |

Plus the cross-cutting plans: [testing](#7-testing), [benchmarking](#8-benchmarking),
[risks](#9-risks), [milestones](#10-milestones).

### 0.2 What this does not cover

Inexact numerics (arbitrary-precision floating point, interval arithmetic): the representation
reserves a slot (§3.1) and D9 records the trigger, but the algorithms are out of scope. Likewise
notebooks, graphics, a package/context system beyond what the evaluator needs, and parallelism. Each
is noted where the design must not foreclose it.

### 0.3 Citations

Design claims are justified by sources in `references/`, cited **by path**:

> Automatic simplification follows `references/papers/textbooks/cohen2003_*.pdf` §3.2.

This document does **not** restate facts *about* a source — edition, page count, who proved what
first. Those live in `notes/cas-haskell.md` and `notes/cas-haskell-bibliography.md`, where
`notes/CLAUDE.md` rule 4 tracks each across six files; a seventh copy would be a seventh thing to get
silently wrong. The exception is where a source's *content* is the design — the thirteen evaluation
steps, the ASAE conditions, the order relation, the five commutative-matching phases. Those are
transcribed, and marked as such, because a design that only pointed at them would not be
implementable.

### 0.4 Reading order

`notes/cas-haskell.md` first; it is the research this rests on and is not repeated here. Then §1–§2
for shape, then the stage being built.

---

## 1. Architecture

### 1.1 The central decision: two layers, differently typed

The system is **two libraries that meet at one bridge**, and they make opposite typing choices on
purpose.

**The rewriting kernel is untyped.** One `Expr` sum type; everything is `head[args]`. Every
production Wolfram-alike works this way, and the Haskell attempt to do otherwise
(`references/papers/haskell/olah_hasksymb_readme.html`) concluded that variables cannot be put into
types without dependent types. The kernel's job is uniform traversal and matching over a
heterogeneous term language, and a typed AST fights that at every step.

**The algebra layer is typed where types pay.** The coefficient ring and the monomial order are type
parameters, so a lex-ordered polynomial cannot meet a grevlex one and a ℤ coefficient cannot be
divided as if it were in ℚ (`references/papers/haskell/ishii2018_*.pdf`). **The variables are
runtime data carried by each polynomial**, and every operation aligns its operands' variables before
combining them (§5.2). Types cannot do this job here. Type-level arity misses the dangerous case —
ℚ[x,y] and ℚ[y,z] are both arity 2, and combining them by position is silently wrong — and Ishii's
type-level variable labels (`LabPoly`, §2.3 of the paper) cannot name a generalized variable such as
`Sin[x]` (§5.1), which is an `Expr`, not a type-level string. D13.

**The bridge is explicit and lossy in one direction** (§5.1): recognizing an `Expr` as a polynomial
in given variables can fail and returns `Maybe`; going the other way always succeeds.

This split is the design's most consequential commitment. It exists to prevent failure mode (a) in
`notes/cas-haskell.md`: "trying to make the core type-safe and drowning in type-level machinery".

### 1.2 Layers and the dependency rule

```
                       ┌─────────────────────────────────────┐
  L5  Frontend         │ Syntax.Lexer/.Parser/.FullForm/     │
                       │ .Pretty · REPL                      │
                       └────────────────┬────────────────────┘
                       ┌────────────────┴────────────────────┐
  L4  Builtins         │ Builtins.* · Simplify.*             │──┐
                       │ Integrate.Rules                     │  │
                       └────────────────┬────────────────────┘  │
                       ┌────────────────┴────────────────────┐  │  (L4 only)
  L3  Evaluation       │ Eval · .Kernel · .Message · Rules   │  │
                       └────────────────┬────────────────────┘  │
                       ┌────────────────┴────────────────────┐  │
  L2  Matching         │ Pattern.* · Attributes              │  │
                       └────────────────┬────────────────────┘  │
                       ┌────────────────┴────────────────────┐  │
  L1  Terms            │ Core.Expr · .Intern · .Order        │  │
                       │ .Symbol · .Traversal · Structure    │  │
                       └────────────────┬────────────────────┘  │
                       ┌────────────────┴────────────────────┐  │
  L0  Numbers          │ Number · Number.Integer             │  │
                       └────────────────┬────────────────────┘  │
                                        │                       │
                       ┌────────────────┴────────────────────┐  │
  A   Algebra (side)   │ Algebra.* · Poly.* · Zero           │◀─┘
                       │ Groebner · Summation.* · Solve      │
                       │ Integrate.Rational, .Risch          │
                       │ Series · Limit                      │
                       └─────────────────────────────────────┘
```

**Imports go down, never up, and never sideways into `A` except from L4.** The algebra tower hangs
off `Number` and knows nothing about `Expr`, which keeps the polynomial code testable without a
kernel and the kernel testable without polynomials.

**Two modules of `A` are bridges, and the only exceptions.** `Cassini.Poly.Convert` imports
`Cassini.Core.Expr`, because recognizing a polynomial requires seeing an `Expr`; `Cassini.Zero`
imports `Cassini.Eval.Kernel`, because deciding zero requires evaluating (§5.6). Nothing else in `A`
is in §2.6's `within` lists, so the rest cannot see an `Expr` and compiles without the kernel.

**One seam in L3 is visible from L2.** The matcher evaluates side conditions (§4.5.2), so it names
the `Kernel` effect, whose constructors name `SymbolInfo` from `Cassini.Rules`. The effect
*declaration* and the rule tables are the bottom of L3 and importable by `Cassini.Pattern.*`; the
evaluation *sequence* in `Cassini.Eval` is not. §4.3 explains how code below it still evaluates.

### 1.3 Two shapes of computation

Everything in the kernel is one of two things, and conflating them is the classic mistake:

- **Rewriting** — a rule table plus a strategy. Nondeterministic (a pattern may match many ways),
  effectful (side conditions evaluate), unpredictable in cost.
- **Canonicalization** — a total function to a normal form. Deterministic, terminating, bounded by
  term size.

`Plus`, `Times` and `Power` are canonicalized (§4.6); everything else is rewritten. Canonicalization
is installed *as* the built-in rules for those three heads, so the evaluator sees one mechanism — but
the code behind that seam is a total function with an idempotence law, not a rule set with a
fixed-point loop.

---

## 2. Repository and package layout

### 2.1 Three packages

A root `cabal.project` lists three packages, each in a directory of its own name:

| Package | Holds |
| :--- | :--- |
| `cassini-prelude` | `Cassini.Prelude` (§2.3), the prelude every other package builds against. |
| `cassini-core` | The library, L0–L5 below the interactive loop, including script mode (`Cassini.Script`); the `intern` flag (§3.4); every test suite and the benchmark suite (§7, §8). |
| `cassini-repl` | The `cassini` executable and, from milestone 1c, `Cassini.REPL`, the interactive loop (§4.10). |

The repository root keeps what spans packages: this document, `notes/`, `references/`, `lint/`,
`scripts/`, `.hlint.yaml` and CI. **Paths in this document under `src/`, `src-intern/`, `test/`,
`test-support/`, `bench/`, `corpus/` and `oracle/` are relative to `cassini-core/`**, which is also
the directory cabal runs that package's suites in, so the suites' relative paths are these.

**Why split, and why there.** The trigger is dependency divergence, not size. The interactive loop
wants terminal dependencies (line editing, history) that nothing else does, and a user of the
rewriting kernel should not pay for them. The prelude is the one thing every package needs, so it
is its own package rather than a sublibrary of one of them. Script mode stays in `cassini-core`
because the test suites, the oracle, the corpus and the benchmarks all run scripts. The rule still
holds for what comes next: when the algebra tower (`A`, §1.2) wants dependencies the kernel does
not, `cassini-algebra` becomes a fourth package so that a user of the kernel does not pay for
Gröbner bases. D7.

The layering of §1.2 is per module, not per package, and §2.6 enforces it across all three.

### 2.2 Module tree

Every module has one job. `Internal` modules expose representations; their non-`Internal` siblings
expose the API (the `containers`/`vector` convention).

| Module | Charter |
| :--- | :--- |
| **L0** | |
| `Cassini.Number` | Exact rationals over `Integer`: normalization, arithmetic, numeric order. |
| `Cassini.Number.Integer` | Integer roots, trial division, strong pseudoprimality, `factorInteger` (§4.15). No `Expr`. The elementary-functions track built the first two, which §4.15's radicals need. |
| **L1** | |
| `Cassini.Core.Symbol` | Interned symbol names with contexts. `Text`-backed, `Int`-compared. |
| `Cassini.Core.Expr` | The `Expr` API: smart constructors, pattern synonyms, accessors. **No representation.** |
| `Cassini.Core.Expr.Internal` | The representation: node shape, cached hash, intern id, cached flags, `Eq`. Imported only by `Cassini.Core.*`. |
| `Cassini.Core.Intern` | The hash-consing table, private behind the one exported `intern`. Two implementations behind a flag (§3.4). |
| `Cassini.Core.Order` | `compareCanonical`, Cohen's order relation extended to all terms. The kernel's *only* ordering. |
| `Cassini.Core.Traversal` | Base functor, `recursion-schemes` instances, `rewriteM`. |
| `Cassini.Structure` | Structure-based operators: `exprKind`, `part` and `atPart` over `argIndex`, `numberOfParts`, `construct`, `freeOf`, `substitute`; and `substituteFree`, the substitution that knows scoping constructs (§4.13). |
| **L2** | |
| `Cassini.Attributes` | The attribute set as a bitmask, and the predicates the evaluator asks it. |
| `Cassini.Pattern` | The pattern language as a view over `Expr`, plus `Subst`. |
| `Cassini.Pattern.Match` | The matcher's public face: `matchOne`, `matchAll`, and the `MatchT` monad. |
| `Cassini.Pattern.Syntactic` | Structural matching, no attributes. |
| `Cassini.Pattern.Sequence` | `BlankSequence`/`BlankNullSequence` distribution over a flat argument list. |
| `Cassini.Pattern.Commutative` | The five-phase `Orderless` matcher (§4.5.4). |
| `Cassini.Pattern.Net` | `RuleIndex`: candidate retrieval for rule lookup, keyed on the first argument's head (§4.5.5). Never imports `Pattern.Match`. |
| **L3** | |
| `Cassini.Rules` | `Rule`, `RuleSet`, `SymbolInfo`, the four rule tables and the ladder. |
| `Cassini.Eval.Kernel` | The `Kernel` effect, `KernelState`, and the two interpreters, parameterized by the evaluation sequence (§4.3). |
| `Cassini.Eval` | The standard evaluation sequence, the fixed-point loop, and the knot-tied interpreters. |
| `Cassini.Eval.Message` | The `Message` type and emission. Formatting is L5's job. |
| **L4** | |
| `Cassini.Simplify.Automatic` | Cohen's automatic simplification: `Plus`, `Times`, `Power` to canonical form. |
| `Cassini.Simplify.Elementary` | Automatic rules for the elementary functions: special values, parity, periodicity, `E^(c·Log[z])` (§4.11). |
| `Cassini.Simplify.Rational` | Algebraic expansion, `Expand_main_op`, rationalization, numerator and denominator over ASAEs (§4.12); expansion with respect to a pattern and `ExpandAll`'s procedure. |
| `Cassini.Simplify.Collect` | `Collect`'s procedure and its forms, over `.Rational`'s expansion (§4.12). |
| `Cassini.Simplify.Trig` | Trigonometric expansion, contraction and `Simplify_trig`, circular and hyperbolic (§4.12). |
| `Cassini.Simplify.Numeric` | Radical normalization of rational bases and the infinity pass for `Plus`/`Times`/`Power` (§4.15). |
| `Cassini.Builtins` | Registry assembly — one `KernelState` with every builtin installed, and the attribute-only symbols the evaluator relies on (`Hold` and its relatives, `Sequence`, `Unevaluated`, the pattern heads, the atom heads, and `Symbol["name"]`). |
| `Cassini.Builtins.Define` | The `Definition` each builtin module exports (a symbol, its attributes, its native rules), and the helpers they share. |
| `Cassini.Builtins.Arithmetic` | `Plus`, `Times`, `Power`, `Divide`, `Subtract`, `Minus`, `Sqrt` (which evaluates to `Power[x, 1/2]`, as in WL), and the infinities as symbols: `ComplexInfinity` evaluates to `DirectedInfinity[]` and `Infinity` to `DirectedInfinity[1]`, as WL's outputs show. Comparison is `Builtins.Logic`'s. |
| `Cassini.Builtins.Structural` | `Head`, `Part`, `Length`, `Apply`, `Map`, `Level`, `FreeQ`. |
| `Cassini.Builtins.List` | List construction and manipulation. First, the builtins the corpus measures as most wanted (D44): `Flatten`, `Partition`, `Array`, `ReplacePart`, `Range`, `MapAt`, `Extract`, `Take`, `Drop`, `Thread`, `MapThread`, `Position`, `MapIndexed`, `Riffle`, `Select`, `Sort`; and the basics they are used with: `First`, `Last`, `Rest`, `Most`, `Join`, `Append`, `Prepend`, `Reverse`. `Table` is §4.13's iterator. |
| `Cassini.Builtins.Pattern` | `MatchQ`, `Cases`, `Replace`, `ReplaceAll`, `ReplaceRepeated`, `ReplaceList`. `RuleDelayed` has no rules, only attributes, so `Cassini.Builtins` defines it beside `Rule`; `ReplaceList` is here because it is the language's way to see every match (§4.5.2). |
| `Cassini.Builtins.Assign` | `Set`, `SetDelayed`, `UpSet`, `UpSetDelayed`, `TagSet`, `TagSetDelayed`, `Unset`, `Attributes`, `SetAttributes`, `ClearAttributes`, `Protect`, `Unprotect`; with the control-flow track, `Clear` and `ClearAll` (§4.13, D41). |
| `Cassini.Builtins.Elementary` | `Sin` … `Csc`, `Sinh` … `Csch`, `ArcSin` … `ArcCsc`, `ArcSinh` … `ArcCsch`, `Exp`, `Log`: downvalues and `Derivative` subvalues (§4.11). |
| `Cassini.Builtins.Simplify` | `TrigExpand`, `TrigReduce`, `Simplify` (§4.12), and the internal ``Cassini`TrigZero`` that `isZero` evaluates (§5.6). |
| `Cassini.Builtins.Control` | `Print` (§4.7), `Function`, `CompoundExpression`, `If`/`Which`/`Switch`, `Module`/`Block`/`With`, `Catch`/`Throw`, `Do`/`While`/`For`/`Until`, `Scan`, iterators (`Table`, `Do`, `Sum`, `Product`), `Nest`/`Fold`/`FixedPoint` (§4.13). 1c built `Function`, `Slot`, `SlotSequence` and `CompoundExpression`, and the control-flow track the rest. |
| `Cassini.Builtins.Message` | `Message`, `MessageName`, `Quiet`, `Check`, `Off`, `On`, and `General` as the symbol that holds shared message text (§4.7, D42). With the control-flow track. |
| `Cassini.Builtins.Session` | `In`, `Out` and `$Line`, and `recordLine`, which the front ends call after each input (§4.10). |
| `Cassini.Builtins.Logic` | `Equal` and the orderings, `SameQ`, `TrueQ`, `And`/`Or`/`Not` (§4.14). |
| `Cassini.Builtins.Integer` | `Abs`, `Sign`, `Floor`, `Ceiling`, `Round`, `Mod`, `Quotient`, `GCD`, `LCM`, `Binomial`, `Factorial`, `Max`, `Min`, `PrimeQ`, `FactorInteger`, `Numerator`, `Denominator` (§4.15). |
| `Cassini.Builtins.Calculus` | `D`, `Derivative`, `Integrate`, `Series`, `Normal`, `Limit`, `Sum`, `Product`; `RootSum` (§6.5). 1c built `D` and `Derivative` (§4.9); 3b built `Integrate`, over ℚ's rational functions, and `RootSum`. |
| `Cassini.Builtins.Polynomial` | `Expand` (built with the elementary-functions track, as `Cassini.Simplify.Rational`'s `algebraicExpand`), `ExpandAll`, `Collect`, `Cancel`, `Together`, `PolynomialGCD`, `Coefficient`, `Exponent`, `Variables`, `Resultant`, `Discriminant`, `Solve` (§6.5). |
| `Cassini.Builtins.Polynomial.Groebner` | `GroebnerBasis` and `PolynomialReduce` (§6.1, §6.5), and the option values `MonomialOrder` names. Built at 3d. |
| `Cassini.Builtins.Factor` | `Factor`, with and without `Modulus`, `FactorSquareFree` and `Apart` (§5.5, §6.5). |
| `Cassini.Builtins.Polynomial.RationalTerm` | What the two modules above share: the refusal that leaves a call unevaluated, and the rational term, each factor kept as written beside its polynomial, which `Cancel`, `Together`, `PolynomialGCD`, `Factor` and `Apart` read an input into and write back. No builtins of its own. |
| `Cassini.Builtins.LinearAlgebra` | `Dot`, `Inner`, `Outer`, `Transpose`, `IdentityMatrix`, `DiagonalMatrix`, `Tr`, `Cross`, `Det`, `Inverse`, `LinearSolve`, `RowReduce`, `MatrixRank`, `NullSpace`, `CharacteristicPolynomial`, `Eigenvalues`, `Eigenvectors`; and `Grad`, `Div`, `Curl`, `Laplacian` (§6.6). |
| `Cassini.Integrate.Rules` | The tier-1 integration rule set and its loader (§6.2). **L4 despite its namespace**: it names `Expr`, `Cassini.Rules` and the surface syntax exactly as `Cassini.Builtins.*` does. |
| **L5** | |
| `Cassini.Syntax.Lexer` | Tokens. |
| `Cassini.Syntax.Parser` | Infix surface syntax to `Expr`. |
| `Cassini.Syntax.FullForm` | `Plus[a, Times[2, b]]` — read and print. The golden-test format. |
| `Cassini.Syntax.Pretty` | Infix output with precedence-driven parenthesization; message formatting. |
| `Cassini.Script` | Script mode: `runScript` and `traceScript`, FullForm in and out (§4.10, §7.4). In `cassini-core`, because every suite runs scripts. |
| `Cassini.REPL` | The read-eval-print loop, `In[]`/`Out[]` (§4.10), from milestone 1c; the executable's body. The one L5 module in `cassini-repl`. |
| **A** | |
| `Cassini.Algebra.Class` | The coefficient-tower classes `semirings` does not supply (§5.3): from 2a, `UnitNormal`. |
| `Cassini.Algebra.Rational` | `Q`, ℚ as a coefficient: `Rational` with `semirings` instances of its own (§5.3). |
| `Cassini.Algebra.Modular` | `Fp p`, the integers modulo a type-level prime, with its field instances and `UnitNormal`; `withPrime` brings a prime chosen at run time to the type, and the two lists of primes the modular algorithms draw from (§5.3, §5.4, §5.5). From 2b. |
| `Cassini.Poly.Uni` | Dense univariate over a coefficient ring; over a field, the monic GCD, squarefree part and lowest terms that the summation algorithms share (§6.3), from 3a. |
| `Cassini.Poly.Multi` | Sparse distributed multivariate carrying its variables; operations align them (§5.2). Monomial order a type parameter. Evaluation at a point, a variable the point omits zero (from 3a). `.Internal` is the positional core for aligned inputs, with `Vars`, `Monomial` and the orders; the `Multi` record and its instances are here (§5.2). |
| `Cassini.Poly.Convert` | The `Expr` ↔ polynomial bridge (§5.1). |
| `Cassini.Poly.Dispersion` | Integer roots over ℚ and the dispersion set: over ℚ from the factors over ℤ, with the factors each shift shares, over any field from the resultant given its integer roots (§6.3). From 3a. |
| `Cassini.Poly.GCD` | The GCD ladder (§5.4), and the dispatcher's choice of rung. |
| `Cassini.Poly.GCD.Modular` | Rungs 4–5 over ℤ: Brown's dense modular GCD and Zippel's sparse interpolation, one CRT driver with two strategies for the image in 𝔽ₚ (§5.4). From 2b. |
| `Cassini.Poly.Factor` | Squarefree, finite-field, Hensel, recombination, Kronecker substitution (§5.5). Squarefree (Yun) from 2a; the rest is 2b's. |
| `Cassini.Poly.Fp` | Univariate polynomials over 𝔽ₚ on the residues: remainder, product and the Euclidean algorithms that `Factor` and `GCD.Modular` share, and their seeded generator (§5.4–§5.5). From 2b. |
| `Cassini.Poly.Fraction` | `Frac v`, ℚ(v₁, …, vₖ): rational functions in named variables as a coefficient field, numerator and denominator in `Multi v Lex Q`, for the parameters of Gosper's algorithm (§5.3, §6.3), with its parameters and its value at a point, `Nothing` where the denominator vanishes, and an LCM of polynomials by its own GCD rung. Under `Poly`, not `Algebra`, because it is built on `Poly.Multi` and `Poly.GCD`: every `Algebra` module sits below `Poly`. From 3a. |
| `Cassini.Poly.Resultant` | Resultants and subresultant PRS. |
| `Cassini.Zero` | The layered zero test (§5.6). The other bridge. Layers 1–2, rational only (§4.8), from the control-flow track, for `Equal`; layers 3 and 3′ from 2a. |
| `Cassini.Groebner` | Buchberger, then F4 (§6.1). |
| `Cassini.Groebner.Convert` | A basis converted from one order to another by linear algebra, for an ideal of dimension zero, and the basis in lex by way of degrevlex (§6.1). |
| `Cassini.Integrate.Rational`, `.Risch` | Rational and transcendental integration (§6.2). |
| `Cassini.Summation.*` | Gosper, Zeilberger (§6.3). `.Gosper` from 3a. |
| `Cassini.Summation.Field` | `SummationField`, the coefficient fields the summation algorithms share, with its instances for `Q` and `Frac v` (§6.3); apart from Gosper, so that Zeilberger need not import it. From 3a. |
| `Cassini.Series`, `Cassini.Limit` | Truncated power series as a coefficient ring over §5.2's representations, and series-based limits (§6.4); `Cassini.Builtins.Calculus` converts to `SeriesData` and back (§6.5). |
| `Cassini.Solve` | Fraction-free elimination and Gröbner-based polynomial systems (§6.4); returns triangular systems of polynomials, not `Expr` rules; `Solve` converts (§6.5). Its linear part is `Cassini.Matrix`'s elimination. |
| `Cassini.Matrix` | Dense matrices over a coefficient domain, and the fraction-free elimination that determinant, rank, null space, row reduction, inverse and linear solve share (§6.6). No `Expr`. |

### 2.3 The prelude

`relude` is the prelude, wired in through cabal `mixins`. It re-exports mtl's `State`/`Reader`
vocabulary, and fifteen of those names — `State`, `get`, `put`, `modify`, `gets`, `state`,
`runState`, `evalState`, `execState`, `Reader`, `ask`, `asks`, `local`, `runReader`, `withReader` —
collide one for one with `Effectful.State.Static.Local` and `Effectful.Reader.Static`. Fixing that
with qualified imports in fifty modules is fifty chances to get it wrong, so it is fixed once, in a
package of its own (§2.1):

```cabal
-- cassini-prelude/cassini-prelude.cabal
library
  import:           warnings, extensions
  exposed-modules:  Cassini.Prelude
  build-depends:    relude
  mixins:
      relude (Relude as Prelude)
    , relude
  default-language: GHC2024

-- cassini-core/cassini-core.cabal, and every other consuming stanza
library
  import:           warnings, extensions
  build-depends:    base, cassini-prelude, effectful, ...
  mixins:
      base            hiding (Prelude)
    , cassini-prelude (Cassini.Prelude as Prelude)
  ...
```

Every stanza that consumes the prelude carries the same two `mixins` lines. Verified against GHC
9.12.4 and cabal 3.16.1.0:

- **The bare name `cassini-prelude`**, in both `build-depends` and `mixins`, now that it is a
  package. While it was an internal sublibrary of the single package, cabal required the qualified
  `cassini:cassini-prelude` in both places and rejected the bare one as *unknown package*.
- **The prelude package depends on `relude` alone, through two `mixins` lines.** Without
  `relude (Relude as Prelude)`, GHC's implicit `import Prelude` has nothing to resolve to (*Could not
  load module 'Prelude'*); base's `Prelude` must not be visible beside it, because relude
  *redefines* `show`, `lines`, `error` and others and the re-export becomes ambiguous. Relude's
  third recommended line, `base hiding (Prelude)`, is unnecessary here: `Cassini.Prelude` imports
  nothing from `base`, so `base` is not a dependency and its `Prelude` is not in scope at all.
  The bare `relude` line keeps `import Relude hiding (…)` possible. Consumers, which do import
  from `base`, carry `base hiding (Prelude)` instead of a third line.
- **The subtraction survives.** Inside `Cassini.Prelude` the hidden names are back in scope via the
  implicit `Prelude`, but `module Relude` exports only names in scope qualified as `Relude.…`, which
  `hiding` denies. A consumer gets *Not in scope* for `put` and may define its own `one`.

```haskell
module Cassini.Prelude (module Relude) where

import Relude hiding
  ( -- collides name-for-name with Effectful.State.Static.Local
    State, get, put, modify, gets, state, evalState, execState, runState
    -- collides name-for-name with Effectful.Reader.Static
    -- (its withReader is effectful's reinterpreter, not mtl's)
  , Reader, ask, asks, local, runReader, withReader
    -- no effectful counterpart, but the kernel has no transformer stack (§4.3):
    -- a module that wants one says so in its own import list
  , StateT, MonadState, modify', evalStateT, execStateT, runStateT
  , ReaderT, MonadReader, runReaderT
    -- collides with this project's vocabulary
  , one        -- Relude.Container.One's singleton; we want the ring constant
  , Undefined  -- Relude.Debug's marker type; we want Cohen's Undefined (§4.6)
  )
```

The list was checked against the export lists of `Relude.Monad.Reexport`, `Effectful.Reader.Static`
and `Effectful.State.Static.Local`, and is grouped by reason. In the source the grouping is a
comment above the import, because ormolu sorts import lists. **The last group will grow**; where
relude's meaning is unrelated to ours it is subtracted here, not dodged by renaming domain types.

Consequences:

- **`Text` is the string type**; `String` only where a dependency demands it.
- **`show` is `ToText`-polymorphic.** `Show` is for GHCi and test output; `Cassini.Syntax.Pretty` is
  the rendering path.
- **No partial functions** — no `head`, `fromJust`, `!!`. Indexing (`Part`, argument access) returns
  `Either` with a message, as the language requires anyway (§4.7).
- **No `unsafePerformIO`.** Two modules import `System.IO.Unsafe` explicitly: `Cassini.Core.Symbol`,
  for the symbol table (§3.2), and `Cassini.Core.Intern`, in each of its two implementations (§3.4).
  One more uses an unsafe primitive: `Cassini.Core.Expr.Internal`, whose `Eq` tests pointer
  equality first (§3.4). `grep -rlE 'System.IO.Unsafe|reallyUnsafe' src src-intern`, run in
  `cassini-core/`, listing exactly those four files is a complete audit of the tree's unsafety.
- **Record dot reads; an optic changes a value through a path.** `r.field` is the house default
  for reading. A change that is a function of the old value, or that goes through more than one
  level or a map entry, is an `optics-core` optic with `OverloadedLabels`:
  `st & symbolEntry s % rulesAt k %~ insertRule r`, not a nested record update that names each
  level twice and spells out the map's missing-key case. A record update stays where it *sets*
  fields, one or several (`k {ksMessages = mempty, ksTrace = mempty}`), which an optic would only
  lengthen. Labels come from `deriving stock (Generic)`. optics-core resolves a label only where the
  field's selector is in scope, so a type exported without its fields stays abstract: outside
  `Cassini.Rules`, `#ownValues` does not type-check. An optic on a hot path is `INLINE`. Out of
  line, `rulesOf` and the kernel's symbol lookup built the optic as a closure on every call, and
  the end-to-end benchmark allocated 13% more (§8). `optics-core` and not `lens` (§11.1): optic
  kinds are distinct types, so a type error names the kind (a getter where a lens was wanted)
  instead of a failed `Functor` constraint. It also has no Template Haskell and none of `lens`'s
  dependency closure.

### 2.4 Compiler, warnings and extensions

GHC 9.12.4, cabal 3.16, `default-language: GHC2024`. A `common` stanza carries the warning set,
which is not relaxed per module:

```cabal
common warnings
  ghc-options:
    -Wall -Wcompat -Widentities
    -Wincomplete-record-updates -Wincomplete-uni-patterns
    -Wmissing-export-lists -Wpartial-fields -Wredundant-constraints
```

CI adds `-Werror` from the command line (§2.8) rather than in the cabal file, which Hackage rejects.

**`-Wunused-packages` is not in the set**, because under §2.3's prelude it cannot be satisfied.
GHC decides it from import names before compiling, and misses two kinds of use: a package used
only through the mixin-renamed implicit `Prelude` (`cassini-prelude`, in every stanza), and `base`
used only through modules that GHC 9.12's `base` re-exports from `ghc-internal` (`Text.Show`,
`System.IO.Unsafe`). Both are reported unused, and `-Werror` fails the build. Dependency hygiene
is a review item until GHC resolves renamed and re-exported modules for this check.
`-Wmissing-export-lists` is the load-bearing warning: every module states its interface, which is
what makes §1.2's layering checkable and the `Internal` convention meaningful.

Extensions are declared per module, so that a module's header says what it needs — with two
exceptions, project-wide in a second `common` stanza imported by every stanza (the prelude
package's included) as `import: warnings, extensions`:

```cabal
common extensions
  default-extensions:
    OverloadedRecordDot
    OverloadedStrings
```

**The test for the project-wide tier is whether a per-module pragma would still carry
information.** Both would appear in nearly every header (`Text` everywhere; `r.field` as the house
default) and so say nothing there. `OverloadedRecordDot` is *not* in GHC2024: without it `r.rName`
parses as `r . rName` and fails as a confusing type error.

**Both stanzas are copied into each package's `.cabal` (§2.1), and a script keeps the copies
equal.** A `.cabal` file cannot import a `common` stanza from another file, and a `cabal.project`
cannot carry `default-extensions`. Even if it could, ormolu reads extensions from the `.cabal`
file nearest the source file, not from the project (§2.5). `scripts/check-common-stanzas.sh`
fails when any package's two stanzas differ from `cassini-core`'s, and CI runs it (§2.8 step 5).

Per module, as needed: `PatternSynonyms` and `ViewPatterns` (§3.3), `TypeFamilies` (every `type
instance` — `Base Expr` in §3.6, `DispatchOf Kernel` in §4.3 — and the algebra tower), `DerivingVia`
(§4.1), `OverloadedLabels` (where a module uses optics labels, §2.3; it fails the first-tier test,
since a few modules do and most never will). `DataKinds`, `GADTs`, `LambdaCase` and `DerivingStrategies` are already in GHC2024, and
neither they nor the two project-wide extensions are ever declared: `-Wall` does not warn on a
redundant pragma, so one is invisible noise claiming a need the module does not have. (Checked by
compiling one-line modules against bare `-XGHC2024`.)

### 2.5 Formatting and lint

`ormolu` and `hlint` (with a committed `.hlint.yaml`), both run in CI in check mode.

**`ormolu` because it has no style configuration.** There is nothing to write, revisit or argue
about in review, which is the whole value being bought.

**The root `.ormolu` carries fixities and re-exports, not style.** ormolu knows the operator
fixities of the Hackage packages a `.cabal` file depends on, but two facts here escape it, and
without them it breaks `st & #a % #b %~ f` at every operator:

```
infixl 1 &
module Optics.Core exports Optics.Optic
module Optics.Core exports Optics.Operators
```

`&` reaches every module through the mixin-renamed `Prelude` (§2.3). ormolu takes that for
`base`'s, which has no `&`, so it falls back to the default `infixl 9`. `Optics.Core` re-exports
its operators from the modules ormolu has fixities for, and ormolu does not follow re-exports. The
optics operators get re-export lines rather than fixity overrides, because an override applies in
every module. `%` is also `Data.Ratio`'s (`infixl 7`), and three modules import that one. **Never
write `module Prelude exports …`**: it replaces ormolu's whole idea of `Prelude`, and `==`, `elem`
and `++` lose their fixities. ormolu finds the file by walking up from each source file, so one
copy at the root serves all three packages. A module that declares an operator of its own adds its
fixity here. (All verified with ormolu 0.8.0.2.)

**Ormolu must see the cabal file; never pass `--no-cabal`.** It reads `default-extensions` from the
`.cabal` file, resolving `common` stanza imports. With `--no-cabal` it parses `r.rName` without
`OverloadedRecordDot` and *rewrites the source* to `r . rName`, silently changing its meaning.
(Verified with ormolu 0.8.0.2.) It finds the cabal file by walking up from each source file, so
`ormolu --mode check $(git ls-files '*.hs')` at the root reads each package's own `.cabal`.

**hlint does not read the cabal file at all**, so `.hlint.yaml` passes the project-wide
extensions as `arguments`. Without them hlint parses `(f x).field` as composition and suggests
`f x . field`, which changes the meaning.

### 2.6 Layering, enforced

§1.2's rule is a lint rule, so that breaking it fails CI rather than being noticed in review.
`.hlint.yaml`:

```yaml
- modules:
    # 1. The evaluation sequence is above matching: nothing below L3 may import it.
    - name: [Cassini.Eval, Cassini.Eval.Message]
      within: [Cassini.Eval.**, Cassini.Simplify.**, Cassini.Builtins.**,
               Cassini.Integrate.Rules, Cassini.Syntax.**, Cassini.Script, Cassini.REPL,
               Main, Test.**, Bench.**]
    # 2. The Kernel effect and the rule tables are the vocabulary L2 needs for side
    #    conditions (§4.5.2). Cassini.Rules is deliberately absent: Eval.Kernel imports it.
    - name: [Cassini.Eval.Kernel, Cassini.Rules]
      within: [Cassini.Pattern.**, Cassini.Eval.**,
               Cassini.Simplify.**, Cassini.Builtins.**, Cassini.Integrate.Rules,
               Cassini.Syntax.**, Cassini.Script, Cassini.REPL, Cassini.Zero, Main, Test.**, Bench.**]
    # 3. The algebra tower does not see Expr; Poly.Convert and Zero are the bridges.
    #    Every L1 module whose API is over Expr is named, not just the type's own.
    - name: [Cassini.Core.Expr, Cassini.Core.Order, Cassini.Core.Traversal, Cassini.Structure]
      within: [Cassini.Core.**, Cassini.Structure, Cassini.Attributes,
               Cassini.Pattern.**, Cassini.Rules, Cassini.Eval.**,
               Cassini.Simplify.**, Cassini.Builtins.**, Cassini.Integrate.Rules,
               Cassini.Syntax.**, Cassini.Script, Cassini.REPL, Cassini.Zero, Cassini.Poly.Convert,
               Main, Test.**, Bench.**]
    # 4. The representation is private to the core, and to the interning-agreement test.
    #    The intern table builds nodes, so it is private to the core outright: only
    #    Internal's mkNode calls it.
    - name: Cassini.Core.Expr.Internal
      within: [Cassini.Core.**, Test.Cassini.Core.Intern]
    - name: Cassini.Core.Intern
      within: [Cassini.Core.**]
    # 5. L4 and L5 are the top: nothing below them, and nothing in A, may import them.
    #    L5 spans two packages: Cassini.Script is cassini-core's script mode, and
    #    Cassini.REPL is cassini-repl's interactive loop (§2.1).
    - name: [Cassini.Simplify.**, Cassini.Builtins.**, Cassini.Syntax.**, Cassini.Script, Cassini.REPL]
      within: [Cassini.Simplify.**, Cassini.Builtins.**, Cassini.Integrate.Rules,
               Cassini.Syntax.**, Cassini.Script, Cassini.REPL, Main, Test.**, Bench.**]
    # 6. Nondeterminism is private to the matcher's monad (§4.5.2).
    - name: [Control.Monad.Logic, Control.Monad.Logic.Class]
      within: [Cassini.Pattern.Match]
```

Rules 1 and 2 split L3 at §1.2's seam. Rule 5 guards the top of the stack: without it nothing stops
`Cassini.Zero` importing `Cassini.Simplify.Automatic`, and GHC would not object, since that is not a
cycle. `Main`, `Test.**` and `Bench.**` appear throughout because `hlint .`, run at the root, walks
every package's suite directories and `cassini-repl/app/`. The rules are by module name, so one
config covers all three packages. §4.11–§4.12's modules need no rule of their own: `Cassini.Simplify.**` and
`Cassini.Builtins.**` already place them, and they import only downward within L4
(`Simplify.Trig` → `.Elementary`, `.Rational`; `.Rational` → `.Elementary`, for its node constructors;
`.Collect` → `.Rational`, `.Elementary`; `.Elementary` → `.Numeric`; `.Numeric` → `.Automatic`;
`Builtins.Arithmetic` → `Simplify.Elementary`, for
`simplifyPowerE` and `simplifyProductE`). The same holds for
§4.13–§4.15 and §6.5: `Cassini.Number.Integer` sees no `Expr`, and `Cassini.Solve` is in `A`, where
rule 3 keeps it off `Expr` and `Cassini.Builtins.Polynomial` converts its results.

The hlint behaviours this depends on (checked against fixture modules and hlint's
`Hint/Restrict.hs`, which matches module names with `filepattern` after turning `.` into `/`):

- **`within` is an allow-list with no negation**, so every rule says "who may".
- **`within` lists union across rules whose `name` matches the same module**, so rules name disjoint
  sets: rule 1 names `Cassini.Eval.Message` rather than `Cassini.Eval.**`, which would overlap
  rule 2 and admit the matcher to the sequence, and rule 3 must not name `Cassini.Core.Expr.*`, which
  would re-admit everyone to `.Internal`.
- **`Foo.*` is exactly one component; `Foo.**` is `Foo` and all descendants.** `Test.*` would miss
  `Test.Cassini.Core.Order`, hence `**` everywhere.
- **Bare `Foo` does not match `Foo.Bar`**, hence rule 6 names `Control.Monad.Logic.Class` too.

CI checks the config with fixture modules — at least one at `Test.Cassini.…` depth, where the
`*`/`**` mistake hides: `Cassini.Poly.Uni` importing `Cassini.Core.Expr` is reported and
`Cassini.Poly.Convert` is not; `Cassini.Poly.Uni` importing `Cassini.Core.Intern` is reported;
`Cassini.Pattern.Commutative` importing `Control.Monad.Logic` is
reported and `Cassini.Pattern.Match` is not; `Cassini.Zero` importing `Cassini.Simplify.Automatic`
is reported and `Cassini.Builtins.Polynomial` is not.

The fixtures are one-import modules in `lint/fixtures/reported/` and `lint/fixtures/allowed/`, and
`lint/check-layering.sh` asserts that hlint reports every import in the first set and none in the
second. They break the rules on purpose, so the tree-wide run excludes them:
`hlint --ignore-glob='lint/fixtures/**' .`.

### 2.7 Documentation

Haddock on every export. A module implementing a published algorithm names its source in the module
header, which lets a reader check the implementation against its justification and makes this
document's citations checkable from the other end:

```haskell
-- | Automatic simplification of sums, products and powers.
--
-- Source: @references/papers/textbooks/cohen2003_*.pdf@ §3.2 (procedure
-- @Automatic_simplify@ and its subordinate operators).
module Cassini.Simplify.Automatic (simplify, isASAE) where
```

### 2.8 CI

`.github/workflows/ci.yml`, `haskell-actions/setup`, **one GHC: 9.12.4**.

1. `cabal build --enable-tests --enable-benchmarks --ghc-options=-Werror all`
2. `cabal test cassini-test` (unit, property, golden)
3. `cabal test -f intern cassini-test` — the same suite with the interning flag flipped (§3.4), so
   both implementations of `Cassini.Core.Intern` are compiled and tested on every commit
4. doctests: `cabal repl --with-repl=doctest --repl-options=-Wno-missing-export-lists lib:cassini-core`
   (§7.6), under each `intern` setting
5. `hlint --ignore-glob='lint/fixtures/**' .`, plus `lint/check-layering.sh` (§2.6) and
   `scripts/check-common-stanzas.sh` (§2.4)
6. `ormolu --mode check $(git ls-files '*.hs')` — no `--no-cabal` (§2.5)
7. `cabal haddock --haddock-quickjump`, with a scripted floor on haddock's documented-percentage:
   `scripts/check-haddock.py`, at 100% for every module except `Cassini.Prelude`, whose exports are
   relude's
8. the benchmark gate (§8.6), from milestone 1a: the `bench` job runs the end-to-end workload under
   each `intern` setting (`cabal bench cassini-bench`, named, because the root is no package's
   directory) and checks its allocation with `bench/check-allocation.py --only All.EndToEnd`

Steps 1–7 are Stage 0's exit condition (§10); step 8 needs an evaluator to measure. Every cabal
command in the workflow takes the same `--enable-tests --enable-benchmarks --ghc-options=-Werror`,
so that no step reconfigures the build and the `intern` build is held to `-Werror` too. A
command-line `-f intern` reaches `cassini-core` whichever target is named, because cabal applies it
to every local package that declares the flag (checked in `plan.json`, cabal 3.16.1.0). The
dependencies carry `^>=` bounds at the versions CI first resolved. Step 2 names
its suite rather than `all`, which would pull the slow suite into every commit. A nightly job runs
`cassini-oracle`, `cassini-corpus`, the random-seed property run and `cassini-slow`
(§7.1, §7.3, §7.8). It is `.github/workflows/nightly.yml` (D45), built in the fidelity track: daily, on
demand, and on a pull request that changes the file, so a change to it is seen working. One job
runs `cassini-test` under each `intern` setting at ten times the per-commit QuickCheck count, on a
seed it draws and prints before the run and in the step summary, so a failure is reproduced with
`--quickcheck-replay=SEED` whatever the log shows after it. The other installs Mathics3 at the
oracle's pinned 10.0.1, runs `corpus/fetch.sh`, then `cassini-corpus` and `cassini-oracle`.
`cassini-slow` joined at 2b, after the random-seed run under each setting. Its `cassini-corpus` covers the vendored and
fetched corpora only: the Wolfram documentation corpus is never on a CI runner (§7.9), so its
ratchet stays a developer-machine check.

**One compiler, because the version bound says so.** `base ^>=4.21.2.0` admits only GHC 9.12, so a
wider matrix would be jobs failing at dependency resolution, read as flaky and then ignored.
Widening the bound and the matrix is one deliberate change: every `Cassini.Prelude` subtraction must
hold across both `relude` builds, and each compiler needs its own benchmark baseline (§8.6). D12.

**Renovate moves the actions and nothing else** (`.github/renovate.json`, D46). The workflow's
actions are pinned to digests and grouped into one PR a week. Minor, patch and digest updates merge
once CI passes; a major waits for review. Everything else is a decision, not an update: the
toolchain versions in the workflow's `env` move with the bound above (D12), and an ormolu or hlint
bump changes what passes. Hackage dependencies already resolve to the newest version their `^>=`
bounds admit, since nothing freezes the plan, so only the breaking majors are left to propose, and
those are weighed against the dependency budget (§11.1).

### 2.9 Versioning

PVP. `CHANGELOG.md` is written as changes land, not at release. Until `1.0`, `Expr`'s representation
is explicitly unstable and the `Internal` modules carry no compatibility promise — which keeps the
interning decision (§3.4) reversible.

---

## 3. Stage 0 — foundations

A term representation that is cheap to build, compare and traverse, over an exact numeric tower.
Nothing here evaluates anything. This is the stage most likely to be rushed and the most expensive
to get wrong, because every later layer is written against these types.

**Exit criterion:** large expressions can be constructed, compared and traversed at measured cost,
`compareCanonical` passes its order laws, and §2.3–§2.8's tooling exists. See §10.

### 3.1 Numbers

```haskell
-- | Cassini.Number
data Number
  = NInt  !Integer
  | NRat  !Rational   -- ^ invariant: denominator > 1, reduced, sign on numerator
  deriving stock (Eq, Show)

-- | Numeric order, not constructor order.
instance Ord Number where compare = compareNumber

compareNumber :: Number -> Number -> Ordering
```

**`Ord Number` is not derived.** The derived instance compares constructor position first, so
`NInt 5 < NRat (3 % 2)`: total, and wrong. O-1 (§3.5) needs numeric `<`, and a derived `Ord` in
scope is how the wrong one gets used by accident. The `NRat` invariant keeps derived `Eq` correct,
so `Eq` is derived and `Ord` is not.

**`Integer` is the starting point, logged as revisitable (D1).** Under `ghc-bignum`, `Integer` is
`IS Int# | IP ByteArray# | IN ByteArray#`: word-sized values are unboxed and GMP is reached only for
large ones, so the small-integer fast path a naive `mpz_t` wrapper lacks is already there
(`notes/cas-haskell.md` §"University course materials and worked build-logs"). Stage 2's polynomial
benchmarks are where that would first stop holding.

**`Rational` is `Ratio Integer`, but normalization is ours to schedule.** `%` pays a `gcd` on every
operation; `Cassini.Number` may batch it (normalize a sum of *n* rationals once) where measurement
shows that wins, since sums of rationals are the hottest operation in automatic simplification.

**Inexact numbers are absent** (D9). When they arrive they are a third constructor, and
`compareCanonical` must place them without disturbing the existing order; O-7 puts every number
before every non-number, which leaves room.

Cohen's `Simplify_RNE` is `simplifyRNE :: Expr -> Maybe Number` in `Cassini.Simplify.Automatic`
(§4.6), **not here**: it takes an `Expr`, and L0 cannot import L1. `Cassini.Number` owns the
arithmetic it calls — exact `+`, `*`, `^`, and division returning `Nothing` on a zero divisor.

### 3.2 Symbols

```haskell
-- | Cassini.Core.Symbol
data Symbol = Symbol { symId :: {-# UNPACK #-} !Int, symContext :: !Text, symName :: !Text }
instance Eq  Symbol where (==)    = (==)    `on` symId

-- | Map-key order only: interning order, therefore session-dependent.
instance Ord Symbol where compare = compare `on` symId

-- | Cohen's O-2: the only symbol comparison any output may depend on.
compareSymbolName :: Symbol -> Symbol -> Ordering
compareSymbolName = comparing symName <> comparing symContext
```

**`Ord Symbol` is allocation order**: right for a `Map Symbol` key (an `Int` compare in the hottest
loop), wrong for anything a user sees, because which symbol got the smaller id depends on what the
session interned first. If O-2 used it, `Plus[b, a]` would sort differently in a `--script` run and
in a REPL that had already mentioned `b`, and golden files would pass or fail on history. So O-2
calls `compareSymbolName`, and **any output produced by folding a `Map Symbol`** (`Names[]`, a
printed `Subst`) sorts with it first.

`compareSymbolName` compares **names first, context second**: Cohen's O-2 is on names, and
context-first would sort every ``Global` `` symbol before every ``System` `` one (`x` before `Pi`).
`Text` code-point order agrees with O-2's `0-9 < A-Z < a-z` on ASCII.

Symbols are interned unconditionally — cheap, obviously correct, and it buys `Int` comparison for
every rule lookup. The table is a global `IORef (HashMap (Text, Text) Symbol)` keyed on context and
name, plus a counter, behind `unsafePerformIO`/`NOINLINE`. It is append-only, so
lookup-or-allocate is one `atomicModifyIORef'`. This makes `Cassini.Core.Symbol` the second
module that imports `System.IO.Unsafe` (§2.3), compiled with `-fno-full-laziness -fno-cse` as
§3.4's table is.
Contexts (``System`Plus``, ``Global`x``) are carried from the start; retrofitting a namespace means
touching every rule key.

### 3.3 `Expr` — abstract, with pattern synonyms

The representation lives in `Cassini.Core.Expr.Internal` and is not exported past
`Cassini.Core.*`:

```haskell
-- | Cassini.Core.Expr.Internal
data Expr = Expr
  { exprHash  :: {-# UNPACK #-} !Int     -- ^ cached structural hash
  , exprId    :: {-# UNPACK #-} !Int     -- ^ intern id, or 'notInterned'
  , exprFlags :: {-# UNPACK #-} !Int     -- ^ cached properties of the whole term
  , exprKey   :: !(IORef ())             -- ^ weak-pointer key (§3.4); one shared
                                         --   dummy when interning is off
  , exprShape :: !Shape
  }

data Shape
  = SNumber !Number
  | SString !Text
  | SSymbol !Symbol
  | SApp    !Expr !(Vector Expr)   -- ^ head and arguments, mirroring FullForm
```

**`exprFlags` caches what a pass asks of every node it builds.** Its one bit so far is
infinity-bearing (§4.15): `infinitySum` and `infinityProduct` ask it of every operand of every sum
and product, and a walk to answer it visits a shared subterm once per path to it. On
`expandTrigRules`'s DAG over `a1 + … + a32`, linear in size with a tree of 2^31 terms, that walk
hung (§8.6). `flagsShape` computes the bits from the children's, as `hashShape` computes the hash,
in both interning implementations, so `infinityBearing` is O(1). The field costs one word per node:
measured 2026-12-03 against the uncached walk, 7–9% more allocation on the pure-construction
microbenchmarks, 0–3% on the simplifier's, and 0.3% on §8.6's workload; the `Expand` swell rows
allocate 10–12% less, no longer walking their sums, and `expandTrigRules` over `a1 + … + a16` takes
0.17 ms where it took 25 ms.

`Cassini.Core.Expr` exports the type abstractly, with **bidirectional pattern synonyms** and a
`COMPLETE` pragma:

```haskell
-- | Cassini.Core.Expr
module Cassini.Core.Expr
  ( Expr
  , pattern Num, pattern Str, pattern Sym, pattern App
  , pattern Call, pattern Int_, pattern Rat_, pattern Infinity
  , pattern Plus, pattern Times, pattern Power
  , mkNumber, mkString, mkSymbol, mkApp, apply
  , exprHead, exprArgs, exprArity, symbolOf, infinityBearing
  ) where

pattern Num :: Number -> Expr
pattern Num n <- (exprShape -> SNumber n) where Num n = mkNumber n

pattern App :: Expr -> Vector Expr -> Expr
pattern App h as <- (exprShape -> SApp h as) where App h as = mkApp h as

{-# COMPLETE Num, Str, Sym, App #-}
```

Callers write ordinary, exhaustiveness-checked pattern matches:

```haskell
derivative :: Symbol -> Expr -> Expr
derivative x = \case
  Sym s | s == x -> one
        | otherwise -> zero
  Num _ -> zero
  App (Sym f) args -> ...
```

But every *construction* goes through `mkNumber`/`mkString`/`mkSymbol`/`mkApp`, which compute the
hash and consult the intern table. **That is the point:** the interning decision lives in four smart
constructors, not at every call site, so §3.4 can change without a repository-wide edit.

`SApp` stores the head apart from the arguments. `Part[expr, 0]` returns the head, but the head is
read on every evaluation step and arguments are indexed far less often, so `exprHead` stays a field
access; `Cassini.Structure.part` restores the 0-index convention at the API boundary. On an atom,
`exprHead` is WL's `Head`: the symbol `Integer`, `Rational`, `String` or `Symbol`.

`Call f xs` is `App (Sym f) as` with the arguments as a list, for the language's fixed forms:
`Call c [p, test] | c == sCondition` reads as the form it matches, where the `App` spelling needs a
second guard to convert and destructure the vector. Code that wants the arguments as a vector, for
lengths, slices or bulk maps, matches `App`. `Call` is not for the evaluator's or the matcher's
per-node paths: Haskell matches a pattern before its guard, so `Call c [p, test]` lists the
arguments of every symbol-headed node it is tried on, and a `Call h as` with several guards
allocates the lazy list for each node. There the head is tested first, `App (Sym c) as | c ==
sCondition, [p, test] <- V.toList as`, and the allocation gate (§8.6) holds the line. `Call` is
`INLINE`: an out-of-line matcher allocates its continuation at every match.

`Infinity` is `DirectedInfinity[1]`, the bound that level specifications, `Repeated` and
`ReplaceList` all accept.

`Plus ts`, `Times fs` and `Power b e` are the arithmetic forms, the ones the simplifier, the
polynomial bridge and the builtins match most. They test the head before they list the arguments,
the way `Infinity` does, so they cost no list on a node of another head, and they read as the
form: `Power b (Int_ k) | k > 0`, not `Call p [b, Int_ k] | p == sPower, k > 0`. `Power` matches
exactly two arguments, so a test of the head alone, at any arity, stays a `Call` with a guard. It
reads the two in place after an arity test, with no list at all: a list pattern `[b, e]` is built
whole before a nested pattern on `b` can fail, and as a `Call` it cost `Expand`'s swell rows 2% more
allocation than the guards it replaced; in place they allocate 3% less. Built
through, each is `apply`, with no flattening and no simplification; `mkPlus` and `mkTimes` handle
one and no operands. The evaluator's and the matcher's per-node paths keep the `App (Sym c) as`
spelling, and `Cassini.Simplify.Automatic` keeps its `exprKind` dispatch. No other symbol gets a
synonym: `Rule` would collide with `Cassini.Rules`' type, and a synonym for every head would only
rename `Call`.

`Int_` is bidirectional. `Rat_` matches only: building a fraction goes through
`Cassini.Number.fromRational'`, which normalizes `4/2` to an integer. A bidirectional `Rat_` would
build terms it does not match. `NRat` is still an exported constructor, so node construction
applies `Cassini.Number.normalize` as well: a raw `NRat (2 % 1)` would otherwise be a node unequal to
`2` that `compareCanonical` calls `EQ` to it. That happens once, in `Internal`'s `mkNode`, which
the `mk*` constructors and §3.6's `embed` both call: two copies of the construction policy would
let a fold build a node `mkNumber` never would.

Arguments are a boxed `Vector`: `Orderless`, `Flat` and `Listable` all want bulk operations with
known lengths, and a list makes every arity check O(n). Consing onto the front becomes O(n), which
matters in the sequence matcher, so `Cassini.Pattern.Sequence` works on O(1) slices.

### 3.4 Interning — designed to be switchable

`notes/cas-haskell.md` recommends hash-consing from day one; failure mode (e) is not doing it. This
design takes the destination but commits in two steps, because a global weak table is real
complexity to carry through every early bug.

**Step 1 (day one): cached hashes.** Every node stores its structural hash. Nearly free, needs no
`IO`, and most of the win on the comparison-heavy paths (`Orderless` sorting, rule lookup,
`MatchQ`).

**Step 2 (gated on measurement): the intern table**, a global weak-value hash table, so the collector
can reclaim nodes nothing references:

```haskell
-- | Cassini.Core.Intern
internTable :: MVar (HashMap Int [(Int, Weak Expr)])  -- keyed by hash, bucketed;
                                                      -- the Int is the entry serial 'reap' deletes
{-# NOINLINE internTable #-}
internTable = unsafePerformIO (newMVar mempty)

intern :: Shape -> Expr
```

**Equality never trusts the table.** `Eq` is defined once, in `Cassini.Core.Expr.Internal`, and is
the same whichever implementation is active:

```haskell
!x == !y = isTrue# (reallyUnsafePtrEquality# x y)                   -- same heap object
      || (exprId x == exprId y && exprId x /= notInterned)          -- same interned node
      || (exprHash x == exprHash y && exprShape x == exprShape y)   -- else hash, then structure
```

The same heap object proves equality, equal ids prove equality, unequal hashes prove inequality, and
only a hash collision or a duplicate node reaches the structural comparison. The pointer test can
report a false "different" (the collector moves objects), never a false "same", so a miss only falls
through. Ids alone would be wrong: `System.Mem.Weak` warns that weak pointers on ordinary Haskell
values are "particularly fragile" — the compiler may duplicate or unbox the key — so an entry can be reaped while its node is live, and the next `intern` of that shape then
gives an equal term a second id. With the definition above that costs a duplicate node, never an
answer, and `Eq` does not depend on the flag.

**The pointer test is for the hash-only build**, where every node is `notInterned`. Without it, a
term compared with itself, or with a term sharing its subterms, is walked in full at every level,
because the derived `Eq Shape` recurses through this `Eq`; a term built by repeated self-sharing
costs time exponential in its node count. With it, each shared subterm costs one comparison. It does
not help equal terms built apart, which stay the table's argument (D2). The bangs matter: the primop
does not force its arguments, so without them `==` is lazy, every caller's strictness is lost, and
`compareCanonical`'s arguments are passed as thunks; measured, that more than doubled its
allocation. Forcing also keeps the test from missing on a thunk and its value.

To make premature reaps rare as well as harmless, the weak pointer is keyed on a **primitive** object
the node carries — `exprKey`, a unit `IORef` allocated by `intern` and reachable only through the
node — not on the `Expr` itself: `mkWeak#` on the `IORef`'s underlying `MutVar#`, as `mkWeakIORef`
does, with the `Expr` as the value. Every copy of the node shares that `IORef`, so the key lives
exactly as long as some copy does. The extra word per node is part of what §8.2's A/B measures.

**Weak references reclaim the node, not the entry.** A dead `Weak` stays in its bucket, so each
weak pointer gets a finalizer `reap h n` (bucket key and entry serial, both `Int`s) that deletes its
own entry, and lookups drop dead entries as they scan. Neither alone suffices: finalizers lag, and
lookup visits only the buckets it is asked for.

**The table is an `MVar`, because finalizers are a second writer** on their own thread, and
`intern`'s critical section allocates the weak pointer, which is `IO` and must not be retried — so
`modifyMVar`, not `atomicModifyIORef'`.

The mechanism needs immutable terms and a collector that traces through weak references, which is
Haskell's model — our observation from `references/papers/haskell/zhu2025_hash_consing.pdf`, not the
paper's.

Also:

- **`unsafePerformIO` with `NOINLINE`, and `-fno-full-laziness -fno-cse` on the module** — the
  standard global-variable idiom, safe while only `intern` touches the table, so `intern` is the
  module's only export.
- **The switch is a cabal `manual` flag `intern`, default off**, selecting between two
  `hs-source-dirs` that implement the same one-function interface: hash-only (every node
  `notInterned`) and the weak table. CI builds and tests both (§2.8). They are `src-intern/hash`
  and `src-intern/weak`, and both hash with `Cassini.Core.Expr.Internal.hashShape`, so the hash
  does not depend on the flag.
- **`intern` forces the shape's hash before taking the `MVar`.** Hashing forces every child to
  WHNF. A child left as a thunk is a pending `intern`, and forcing it inside the critical section
  would deadlock on the table.
- **`Cassini.Core.Intern` imports the representation through `Internal.hs-boot`.**
  `Internal` must import `intern`, because §3.6's `embed` lives there, and `intern` builds
  `Internal`'s types. The boot file declares the two types in full, and must be kept in step with
  the module.
- **The gate is a number.** §8.2 runs the same workload with the flag on and off. At Stage 0 the
  workload is a constructor-built expression-swell proxy; the decision closes when §8.4's real
  `Expand` workload exists, with the elementary-functions track (§10). Interning ships if it wins
  there on both time and allocation; either way the result is recorded as D2. **Closed 2026-11-18:
  it loses on both, and stays off** (D2, §8.4).

### 3.5 Canonical order

**The kernel has exactly one ordering, and it is not `deriving Ord`.** Derived `Ord` compares by
constructor position — `NRat (1%2)` and `NInt 1` never compare numerically — and it would have to be
replaced later at the cost of every golden file.

`Cassini.Core.Order` implements Cohen's order relation ◁:

```haskell
-- | Cassini.Core.Order
--
-- Source: @references/papers/textbooks/cohen2003_*.pdf@ §3.1, Definition 3.26
-- (rules O-1 … O-13) and Figure 3.9.
compareCanonical :: Expr -> Expr -> Ordering
```

The rules, transcribed because they are the specification. "Kind" is Cohen's: constant, symbol,
product, sum, power, factorial, function.

| Rule | Case | Order |
| :--- | :--- | :--- |
| O-1 | both constants | numeric `<` |
| O-2 | both symbols | lexicographic — `compareSymbolName` (§3.2), never `Ord Symbol` |
| O-3 | both products, or both sums | compare last operands, then next-to-last, …; if one runs out first, it is smaller (O-3-3) |
| O-4 | both powers | bases; if equal, exponents |
| O-5 | both factorials | operands |
| O-6 | both functions | names; if equal, arguments left to right; if one argument list is a prefix of the other, the shorter first (O-6-2c) |
| O-7 | constant vs anything else | the constant first |
| O-8 | product vs power/sum/factorial/function/symbol | compare `u` with the one-operand product `·v` (recur into O-3) |
| O-9 | power vs sum/factorial/function/symbol | compare `u` with `v^1` (recur into O-4) |
| O-10 | sum vs factorial/function/symbol | compare `u` with the one-operand sum `+v` (recur into O-3) |
| O-11 | factorial vs function/symbol | if the operand is `v`, then `v` first; else compare `u` with `v!` |
| O-12 | function vs symbol | if the function's name is `v`, then `v` first; else compare the name with `v` |
| O-13 | otherwise | `not (v ◁ u)` — the swap |

**O-3's and O-6's length tiebreaks are load-bearing in Cohen's text.** Without O-6-2(c), `g[x]`
against `g[x, y]` satisfies no rule, falls to O-13, and swaps back and forth forever. The
implementation below cannot diverge that way, because O-13 is applied by kind rank, at most once.
A dropped tiebreak would then reach O-T, which orders by arity and gives the same answer. What
§7.3's laws catch is rules that disagree with one another. Making products compare left to right
among themselves, but right to left against other kinds, fails transitivity within a few hundred
generated triples and on `everyKind`'s exhaustive triples.

Cohen defines ◁ only for *distinct ASAEs* (Definition 3.26), but `compareCanonical` must be a total
order on every `Expr`: step 9 sorts the arguments of any `Orderless` head, held or not, and `Ord
Expr` keys maps. The extension takes four additions, placed so the transcribed rules are undisturbed:

| Rule | Case | Order |
| :--- | :--- | :--- |
| O-S1 | both strings | lexicographic on the `Text` |
| O-S2 | string vs any non-constant | the string first |
| O-K | kind classification | `Plus` and `Times` heads, `Power` with exactly two arguments and `Factorial` with exactly one have their Cohen kinds; any other application is a *function*, including one whose head is itself an application (`f[x][y]`) |
| O-T | the rules above say "equal" but the terms differ | a fixed structural order: kind rank, then arity, then arguments pairwise by `compareCanonical` |

- **Strings.** Cohen has none, and with O-13 as fallback an uncovered pair does not answer wrongly —
  it *diverges*: `compareCanonical (Str "a") (Str "b")` would swap forever. **Every pair of kinds
  must be covered by a rule other than O-13.** The order becomes numbers < strings < everything
  else, leaving O-7's slot for inexact numbers untouched.
- **Kinds.** A curried head has no name, so O-6/O-12 compare heads with `compareCanonical` —
  well-founded, since the head is a strict subterm. A `Power` without exactly two arguments has no
  base and exponent, so it is a function, and likewise a `Factorial` without exactly one operand
  for O-5.
- **The tiebreak.** On non-ASAEs O-8 and O-9 equate distinct terms (`Times[x]` vs `x` compares `·x`
  with `·x`; `Power[x, 1]` vs `x` compares `x^1` with `x^1`), which would make `Ord Expr` disagree
  with `Eq` and a `Map Expr` conflate keys. O-T fires only then, so on ASAEs Cohen's order is
  unchanged.
- **How the two compose.** `compareCanonical u v` is `cohen u v <> structural u v`. Here `cohen`
  is O-1…O-13 and O-S1–O-S2, and it recurs into itself, not into `compareCanonical`. On non-ASAEs
  it is therefore a *preorder*: `Times[x]` and `x` are equivalent, so `Plus[Times[x], y]` and
  `Plus[x, y]` are too. O-T, which is itself a total order, refines it lexicographically. That
  composition is transitive whenever `cohen` is a preorder, and recurring into `compareCanonical`
  instead would mix the two orders inside one comparison and lose the argument. O-T's
  "arguments pairwise" includes the head, and between atoms of one kind it compares their values.

O-3 compares from the right, so `a·x² ◁ x³` and polynomials come out in increasing degree. O-13
makes the table triangular; the implementation is one case per rule plus a `flip`-and-invert, not
every cell of the kind-by-kind table.

`Ord Expr` is `compare = compareCanonical`, or it is not defined at all. There is no third option
where both exist, because that is how the wrong one gets used.

**Stage 0 does not define it.** The instance must sit with the type in
`Cassini.Core.Expr.Internal`, since `-Wall`'s orphan warning is not relaxed per module (§2.4), and
`compareCanonical` lives above that, in `Cassini.Core.Order`. Nothing in Stage 0 keys a map on
`Expr`. The first `Map Expr` adds the instance to `Internal` through a `{-# SOURCE #-}` import of
`compareCanonical`, the mechanism §3.4 already uses for `intern`. **Milestone 2a added it**, for the
polynomial bridge's variables (§5.1), with `Cassini/Core/Order.hs-boot` naming `compareCanonical`
over `Internal.hs-boot`'s `Expr`.

### 3.6 Traversal

`Cassini.Core.Traversal` provides a base functor and `recursion-schemes` instances:

```haskell
data ExprF r = NumberF !Number | StringF !Text | SymbolF !Symbol | AppF !r !(Vector r)
  deriving stock (Functor, Foldable, Traversable)
type instance Base Expr = ExprF

instance Recursive Expr where
  project e = case exprShape e of
    SNumber n -> NumberF n
    SString t -> StringF t
    SSymbol s -> SymbolF s
    SApp h as -> AppF h as

instance Corecursive Expr where
  embed = \case
    NumberF n -> mkNumber n
    StringF t -> mkString t
    SymbolF s -> mkSymbol s
    AppF h as -> mkApp h as
```

**The instances and `ExprF` live in `Cassini.Core.Expr.Internal`**, not `Cassini.Core.Traversal`.
Anywhere but the type's own module they are orphans (§2.4), and `embed` calls `intern` through the
boot-file cycle §3.4 describes. So `embed` cannot call `mkNumber` and the rest, which live above
`Internal`; it calls `Internal`'s `mkNode` (§3.3), as they do, which is the same thing.
`Cassini.Core.Traversal` re-exports `ExprF` and owns `rewriteM`.

**`recursion-schemes` over `uniplate`** (D3), for one reason: `embed` goes through the smart
constructors, so every `cata`/`ana`/`para` maintains the hash and the intern id. With `uniplate`'s
`transform`, rebuilding is the caller's business, and one caller that forgets leaves a stale hash
that still "works". For the same reason both instances are written out: the `Generic` defaults do
not fit a record carrying a hash and an id, and rebuilding the record by hand is the same bug.

For "rewrite everywhere until fixed", `Cassini.Core.Traversal` exports
`rewriteM :: (Monad m) => (Expr -> m (Maybe Expr)) -> Expr -> m Expr`, written as direct recursion
over `project`/`embed`. It cannot be built on `apo`, whose coalgebra is pure, and `recursion-schemes`
5.2.3 has no monadic apomorphism. The monadic shape is required, because the callers that want this
are the ones whose rewrite step evaluates (§4.3).

`Foldable`/`Traversable` on `ExprF` give `Cassini.Structure` most of its implementation for free.

### 3.7 Structure-based operators

`Cassini.Structure` implements Cohen's primitive expression operators — `Kind`, `Operand`,
`Number_of_operands`, `Construct`, `Free_of`, `Substitute`, `Sequential_substitute`,
`Concurrent_substitute` (`references/papers/textbooks/cohen2002_*.pdf` §3.2 for the first four,
§3.3 for the rest):

```haskell
-- | Cassini.Structure
exprKind      :: Expr -> Kind                           -- O-K (§3.5)
part          :: Expr -> Int -> Either PartError Expr   -- 0 is the head
argIndex      :: Int -> Integer -> Maybe Int            -- WL index to 0-based slot
atPart        :: Integer -> (Expr -> Maybe Expr) -> Expr -> Maybe Expr
numberOfParts :: Expr -> Int
construct     :: Expr -> Vector Expr -> Expr
freeOf        :: Expr -> Expr -> Bool
substitute    :: Expr -> Expr -> Expr -> Expr           -- in u, t -> r
substituteSeq :: Expr -> [(Expr, Expr)] -> Expr
substituteAll :: Expr -> [(Expr, Expr)] -> Expr         -- concurrent
```

These are the Haskell API and the backing for WL's structural builtins: `Head`, `Part`, `Length` and
`Apply` in `Cassini.Builtins.Structural` are thin bindings over them. `FreeQ` and `ReplaceAll` are
**not** thin bindings: in WL their second argument is a *pattern*, and L1 cannot reach the matcher.
`freeOf` and `substitute` are their fast path when the argument contains no pattern objects, and for
`FreeQ` no `Flat` head either (§4.5.3); the
general case goes through the matcher in L4 (`ReplaceAll` lives in `Cassini.Builtins.Pattern`).

`part` returns `Either` because `Part` out of range must produce a message, not a crash (§4.7).
Negative indices count from the end, as in WL, and `argIndex` is the one place that rule is
written: `part` reads through it, `atPart` rewrites one part through it, and `Extract`, `MapAt`,
`ReplacePart`, `Take`, `Drop` and part assignment go through those two. Each had its own copy
once, and `ReplacePart` beside a pattern rule had none, which is how its negative positions came
to be missed (regression cases 0111–0112). `substitute` compares complete subexpressions
structurally, which is where interning pays: equal interned nodes compare by id, and unequal ones
almost always by hash. Subtrees with no occurrence are returned as they are, not rebuilt.

**One departure from Cohen: an application's head is a subexpression.** Cohen's operators are not
operands, so `Free_of` and `Substitute` never look at them. WL's `FreeQ[f[x], f]` is `False` and
`ReplaceAll` rewrites heads, and these functions are those builtins' fast path. So `freeOf` and
`substitute` visit heads.

---

## 4. Stage 1 — the kernel

A Wolfram-Language-subset evaluator: attributes, four rule tables, the standard evaluation sequence,
a pattern matcher, automatic simplification, differentiation, and enough surface syntax to type at
it.

**Exit criterion:** `Plus[a, Plus[b, a]]` flattens, sorts and *collects* to `2a + b` (milestone 1a);
the full matcher reproduces Krebber's commutative examples (1b); `D` gets the product and chain
rules right (1c). See §10.

### 4.1 Attributes

```haskell
-- | Cassini.Attributes
newtype AttributeSet = AttributeSet Word32
  deriving newtype (Eq)
  deriving (Semigroup, Monoid) via (Ior Word32)   -- Data.Bits: union of attribute sets

data Attribute
  = Orderless | Flat | OneIdentity | Listable | NumericFunction
  | HoldFirst | HoldRest | HoldAll | HoldAllComplete
  | SequenceHold | Protected | Constant | ReadProtected
  | NHoldFirst | NHoldRest | NHoldAll | Locked | Stub | Temporary
```

A bitmask, because the evaluator asks several attribute questions per step and a `Set` allocation
per question is not acceptable in that loop. The monoid is bitwise-or via `Data.Bits.Ior`: `Word32`
has no `Semigroup` of its own, so `deriving newtype` would not compile, and naming `Ior` says which
bitwise monoid is meant. The evaluator calls named predicates
(`holdsArgument :: AttributeSet -> Int -> Int -> Bool` — attributes, index, arity), not raw bit
tests, so the `HoldFirst`/`HoldRest` index arithmetic lives in one place.

The constructor list is the language's whole attribute table, including those nothing reads yet:
`Attributes[Plus]` must report what the language reports, and an attribute without a bit is a
`SetAttributes` that silently drops its argument. Nineteen names leave thirteen spare bits.

`OneIdentity` is not an evaluator attribute: it affects matching only, and is consumed in
`Cassini.Pattern.Commutative` and `.Sequence`.

### 4.2 Rules and the four tables

```haskell
-- | Cassini.Rules
data Rule = Rule
  { ruleLhs         :: !Expr          -- ^ the pattern
  , ruleBody        :: !RuleBody
  , ruleSpecificity :: !Specificity
  , ruleOrigin      :: !Origin        -- ^ which rung of the ladder this rule is on
  }

data RuleBody
  = Immediate !Expr                -- ^ from '=' (Set): RHS evaluated once, at definition
  | Delayed   !Expr                -- ^ from ':=' (SetDelayed): RHS evaluated per application
  | Native    !BuiltinId           -- ^ a Haskell implementation; 'Builtin' origin only

newtype BuiltinId = BuiltinId Int
  deriving newtype (Eq, Ord)

-- | Steps 10-13 (§4.4), in order: the only order the tables are visited in.
ladder :: Expr -> [(ValueKind, Origin)]
ladder e = [(UpValue, User), (UpValue, Builtin), (down, User), (down, Builtin)]
  where
    down = case e of
      App (App _ _) _ -> SubValue   -- h[...][...]
      _               -> DownValue  -- h[e1, ...]

data ValueKind = OwnValue | DownValue | UpValue | SubValue
  deriving stock (Eq)

data Origin = User | Builtin
  deriving stock (Eq, Ord, Enum, Bounded)

data RuleSet                             -- ^ ordered; first applicable wins
  -- each rule under (specificity, insertion number), in a RuleIndex (§4.5.5),
  -- and by left-hand side for redefinition and Unset

data Values = Values      -- ^ one field per ValueKind
  { ownValues, downValues, upValues, subValues :: !RuleSet }

data SymbolInfo = SymbolInfo
  { siAttributes :: !AttributeSet
  , siValues     :: !Values
  }
```

Four tables, one per `ValueKind`, keyed by symbol. `OwnValues` is included so that `x = 5` falls
out of the same machinery rather than being an evaluator special case.

**`Native` exists because builtins must be installable**: `Plus`, `Part`, `Map` and `Factor` are
not `Expr`-to-`Expr` rewrites. **It holds an id, not a function**, because a function field would
mention `Kernel`, and `Cassini.Eval.Kernel` already imports `Cassini.Rules`. `KernelState` holds the
implementations, assembled by `Cassini.Builtins` (L4); the interpreter resolves the id (§4.3). A
dangling id is a construction bug, not a user-reachable failure.

**The ladder is four rungs, not two axes.** Sorting a table by specificity alone would let a specific
*user* downvalue beat a general *built-in* upvalue, the inversion steps 11–12 forbid. So
`applicableRules` takes one `(ValueKind, Origin)` rung and scans only that origin's rules;
specificity orders rules *within* a rung, never across. `ladder` is the only list steps 10–13
may iterate (§7.3 checks it).

**The tables are a record, not a map keyed by `ValueKind`.** The first version was an
`EnumMap ValueKind RuleSet`. A map has a key order, and derived `Ord` put `DownValue` before
`UpValue`, so walking the map in key order *was* the inversion. That order could be warned
against, never removed. A record has no order, and `rulesOf`/`modifyRules` select a field by
`ValueKind`. Four keys never needed a map. The map also cost a dependency: `enummapset` 0.7.3
depends on `aeson`, which had become the largest dependency of the kernel.

**Which tables a rung reads.** The upvalue rungs consult, in argument order, the `UpValues` of each
argument's head symbol (or of the argument, if it is a symbol). The lower rungs read `DownValues[h]`
for `h[e₁, …]` and `SubValues[h]` for `h[…][…]` — never both, which is why `ladder` takes the
expression: a constant `DownValue` would send `f[x][y]` to a table where `f[x_][y_] := x + y` can
never match. `OwnValues` is not on the ladder; §4.4's bare-symbol guard applies it, heads included,
since step 2 evaluates `h` by a recursive `evaluate`.

`insertRule` orders each table by specificity at definition time, insertion order breaking ties.
Specificity is a coarse structural measure (fewer blanks, more literal structure) and does not claim
WL's exact behaviour: where it cannot decide, definition order does, and that is documented. A
blank's head constraint is literal structure, so `f[x_Integer]` is tried before `f[x_]` whichever
was defined first, as in WL.

### 4.3 The kernel effect

The kernel monad is `effectful`, as **a custom, dynamically dispatched effect**:

```haskell
-- | Cassini.Eval.Kernel
data Kernel :: Effect where
  LookupSymbol   :: Symbol -> Kernel m SymbolInfo
  ModifySymbol   :: Symbol -> (SymbolInfo -> SymbolInfo) -> Kernel m ()
  EmitMessage    :: Symbol -> MessageTag -> [Expr] -> Kernel m ()
  Evaluate       :: Expr -> Kernel m Expr     -- ^ the knot; counts depth (below)
  Iterations     :: Kernel m Int              -- ^ remaining fuel in this fixed point
  SpendIteration :: Kernel m ()
  WithFuel       :: Int -> m a -> Kernel m a  -- ^ run with a fresh budget, then restore
  LookupBuiltin  :: BuiltinId -> Kernel m (Maybe BuiltinFn)  -- ^ resolve a Native rule
  TraceStep      :: Text -> Expr -> Kernel m ()              -- ^ a golden-trace entry
  KernelConfig   :: Kernel m EvalConfig                      -- ^ the limits, for fixpoint
  EvaluatePart   :: Expr -> Kernel m Expr     -- ^ steps 2-3's evaluate, on the chain (below)
  EvaluateRhs    :: Expr -> Kernel m Expr     -- ^ a rule's right-hand side, continuing (below)
  -- designed, not yet built:
  EmitOutput     :: [Expr] -> Kernel m ()     -- ^ Print's arguments, queued (§4.7)
  Quietly        :: MessageFilter -> m a -> Kernel m a       -- ^ Quiet (§4.7)
  Checking       :: m a -> Kernel m (a, [(Symbol, MessageTag)])  -- ^ Check: what was generated

makeEffect ''Kernel   -- evaluate :: (HasCallStack, Kernel :> es) => Expr -> Eff es Expr, …
```

**The operations are generated by `effectful-th`'s `makeEffect`**, one function per constructor,
each taking its constructor's Haddock comment. The hand-written alternative is a `send . Op`
wrapper per operation, twelve at 1a. Generating them keeps an operation in one place, which is
what adding one touches (1a added three, below). The generated signatures add `HasCallStack`;
that was measured against the hand-written wrappers on every §8 benchmark and changed allocation
by less than 0.2%. Two consequences: every constructor needs a comment, or its function is
documented as "Perform the operation …", which the Haddock floor counts as covered; and the splice
goes below every type `Kernel` mentions, because a splice ends a declaration group.

Kernel code is constraint-polymorphic over what it needs, e.g.
`matchOne :: (Kernel :> es) => Expr -> Expr -> Eff es (Maybe Subst)`.

**Three operations were added when the code was written.** `LookupBuiltin` resolves a `Native`
rule's id. `KernelState` holds the implementations (§4.2), and the rung that finds the rule has
only the effect to reach them through. A dangling id answers `Nothing`, and no rule fires.
`TraceStep` is the recording point for §7.4's golden traces. It is a no-op unless
`EvalConfig.trace` is set; since the fidelity track, steps 2–9 do not call it at all unless it is,
reading the flag once per evaluation and carrying it on `Node` (D31). `KernelConfig` gives
`fixpoint` the iteration limit to seed `WithFuel` with, and the sequence the trace flag. The
fidelity track added two more (D30): `EvaluatePart`, as designed, and `EvaluateRhs`, which the
design had not foreseen, because a rule's right-hand side continues an evaluation rather than
starting one (below). The handler's helpers are top-level functions, not a `where` under it: a
helper there is a closure allocated on every operation the handler runs, and `descend` there cost
7% of the end-to-end workload's allocation. An implementation is a `newtype BuiltinFn = BuiltinFn (forall es.
(Kernel :> es) => Expr -> Eff es (Maybe Expr))`, which answers `Nothing` when it does not apply.
The interpreters also discharge the `Unwind`/`CatchUnwind` pair of §4.13 from the start, because a
user rule's rung catches `Return` (§4.4).

**`Evaluate` is what makes §1.2's layering hold.** The matcher (`/;`, `?f`) and `Cassini.Zero` must
evaluate but may not import the sequence (§2.6, rule 1), and a constraint grants the effect's
operations, not `Cassini.Eval`'s functions. So evaluation is an *operation* that the interpreter
implements with the real sequence.

**The interpreters take the sequence as an argument**, because they live in `Cassini.Eval.Kernel`
and the sequence lives above it in `Cassini.Eval`:

```haskell
-- | The evaluation sequence, supplied by Cassini.Eval.
newtype Sequence = Sequence (forall es. (Kernel :> es) => Expr -> Eff es Expr)

runKernelIO   :: (IOE :> es)
              => Sequence -> EvalConfig -> IORef KernelState
              -> Eff (Kernel : es) a -> Eff es (Either Unwind a)

runKernelPure :: Sequence -> EvalConfig -> KernelState
              -> Eff (Kernel : es) a -> Eff es (Either Unwind a, KernelState)
```

`Cassini.Eval` ties the knot (`runKernelPure (Sequence evalSequence)`) and exports the closed
versions; matcher tests can supply a stub. This works because an `effectful` handler receives
`Kernel :> localEs` for the call site, so `Evaluate`'s handler runs the sequence there via
`localSeqUnlift`. **All subterm evaluation goes through `evaluate`, or its variants
`evaluatePart` and `evaluateRhs` (below), never directly through `evalSequence`**, so the depth
count cannot be bypassed.

`runKernelPure` is `reinterpret (runReader cfg . runState s0 . runErrorNoCallStack) handler`,
introducing and discharging `Reader EvalConfig`, `State KernelState` and `Error Unwind` (§4.13).
`runKernelIO` uses the caller's `IORef` in place of `State`, so it returns no state.

**Two limits, per the language.** "`$RecursionLimit` limits the maximum depth of the evaluation
stack […] `$IterationLimit` limits the maximum length of any particular evaluation chain"
(`references/papers/wolfram-language/wolfram_ref_evaluation_of_expressions.html`).

- **Iterations are per fixed point.** Each `fixpoint` (§4.4) opens a `WithFuel` seeded from
  `EvalConfig` and restores the caller's budget on exit. One budget per REPL input would measure
  total work instead: every subterm's fixed point spends at least one iteration, so a terminating
  `Expand[(a+b+c+d)^10]` would exhaust the default 4096 on node count alone.
- **Depth is counted by `Evaluate`'s handler**, around the sequence. At `$RecursionLimit` it emits
  `$RecursionLimit::reclim` once and unwinds with `UTerminated "RecursionLimit"` (§4.13), and one
  evaluation on the way out is replaced whole by `TerminatedEvaluation["RecursionLimit"]`, as in WL
  (`wolfram/$RecursionLimit/BasicExamples/1`: `x = x + 1` gives
  `Plus[1, TerminatedEvaluation["RecursionLimit"]]`). D30, answered.
  **Which evaluation is replaced: the second on the path to the cut that leaves the standard
  chain.** An evaluation is on the chain while it only evaluates its head (step 2) and its unheld
  arguments (step 3) and rearranges them. It leaves the chain when it goes on by any other route: a
  rule fires (its right-hand side continues the same evaluation), an own value fires, a builtin's
  result goes round again, a builtin evaluates a held argument (`Block`, `CompoundExpression`), or
  step 5 splices a held `Sequence` and the evaluation starts over (§4.4): with `HoldFirst`,
  `f[Sequence[1, r[1]]]` is `f[1, TerminatedEvaluation[…]]`, where `f[1, r[1]]` keeps its `1 +`
  (regression case 0081, probed 2026-11-17 after the PR #27 review read that splice as a
  rearrangement on the chain). Splicing what an unheld argument evaluated to is a rearrangement.
  Follow the path from the input to the cut; the first evaluation on it to leave the chain is kept,
  and the second is replaced. So with `r[n_] := 1 + r[n + 1]`, `r[1]` is
  `1 + TerminatedEvaluation[…]` (`r[1]` leaves first, `r[2]` second);
  `{1, f[g[r[1]]], 3}` is `{1, f[g[1 + TerminatedEvaluation[…]]], 3}`; `r[1][y]` is
  `(1 + TerminatedEvaluation[…])[y]`; `(r[1]; 7)` is `7` (`CompoundExpression` leaves first,
  `r[1]` second); a `w[]` defined as `{a, r[1]}` is `{a, TerminatedEvaluation[…]}`; with
  `q[n_] := g[h[q[n + 1]]]`, `q[1]` is `g[h[TerminatedEvaluation[…]]]`, since `h[…]` never leaves
  the chain; and `x = x + 1` is `1 + TerminatedEvaluation[…]`, because `Set`'s result is the first
  and `x`'s own value the second. With no second, nothing on the way out is replaced and the
  top-level entry answers `TerminatedEvaluation[…]` for the whole input.
  **What the depth counts differs from WL, D47.** Here every evaluation the handler runs is one
  level, argument descent included, so 1022 nested `g[…]` around `f[]` reach the default limit;
  WL 15.0.1 evaluates 100 nested `k[1 + …]`, or `h[…]` with `h[x_] := {x}` firing at every level,
  under a limit of 20.
  The rule is inferred, not documented: it fits every one of some forty inputs run against
  WL 15.0.1 on 2026-11-16 through the Wolfram Cloud MCP, each alone or as an element of an unheld
  `List`, which leaves an input on the chain; regression cases 0010, 0011, 0077 and 0079 pin
  them, 0079 the probes that tell a right-hand side continuing its evaluation from a new one.
  **It replaces a rule this bullet stated on 2026-11-11**, "the outermost evaluation off the
  chain", from thirty inputs run through the same endpoint with several lines to a call. That
  endpoint evaluates a multi-line call inside an evaluation of its own that has already left the
  chain, which moves every answer out by one: the old examples (`(r[1]; 7)` whole,
  `{1, f[g[TerminatedEvaluation[…]]], 3}`) reproduce that way and no other, and a single-line
  `x = x + 1` there is `1 + TerminatedEvaluation[…]`, as in the corpus, where the multi-line form
  gives `TerminatedEvaluation[…]`.
  **How.** The handler's `Reader` carries, beside the depth, how many enclosing evaluations have
  left the chain (0, 1, or 2 for "two or more") and whether the current one has. Which operation
  asks for an evaluation says which: steps 2 and 3 of a first round, and the top-level entry, use
  `EvaluatePart`, which does not leave the chain; everything else, a builtin, a rule's condition,
  and steps 2 and 3 of a round after a rewrite, uses `Evaluate`, which has left it, so what it
  asks for has one more enclosing evaluation off the chain. A user rule's right-hand side
  continues the evaluation whose rule fired, so the rung evaluates it with `EvaluateRhs`, which
  counts depth as `Evaluate` does but is the same evaluation to the chain, already left. Only an
  evaluation entered with exactly one enclosing evaluation off the chain, and not a continuation,
  can be the one replaced, so only its handler installs a catch. It catches if it has itself left
  the chain by the time the unwind arrives, which is so exactly when the unwind comes out of an
  evaluation it asked for with two off the chain: so `UTerminated` carries that count from where
  it was thrown, and a catch that does not take it rethrows it unchanged. Nothing rewrites the
  count on the way out, and nothing needs to: it never falls going inward, so under a catch it is 1
  or 2, and when it is not 2 it is the catch's own 1. The sequence needs
  no operation of its own for any of this, and the cost is a `tryError` per evaluation one off the
  chain (§8.4's results). The top-level entry catches what reaches it. Nothing else catches
  `UTerminated`: `Block` and the depth and fuel brackets observe it only to restore and rethrow,
  as they do `UAbort`.
  **One divergence remains, and it is about which limit fires.** A user rule's rung evaluates its
  right-hand side by a recursive `evaluate` (§4.4), so `f[x_] := f[x + 1]` deepens the stack here
  and ends at `$RecursionLimit`, where WL runs it as one chain to `$IterationLimit`. Every step of
  that chain is a continuation, so nothing on the way out is replaced, and `f[1] + 1` is
  `TerminatedEvaluation["RecursionLimit"]` where WL's is `1 + TerminatedEvaluation["IterationLimit"]`.
  D30's row keeps that.
- **Interrupts arrived with the loop (1c).** `runKernelInterruptible` is `runKernelIO` with an
`IORef Bool` that `Evaluate`'s handler polls on entry, clearing it and raising `UAbort Interrupt`
(§4.13); the other two interpreters' poll is `pure False`. `Cassini.Eval` exports it as
`runEvalInterruptible`.

**Where the two counters live.** Depth is in the handler's own `Reader`, changed with `local`,
  which restores it however the inner evaluation exits: §4.13's second option. Fuel is
  handler-local `State`, not `KernelState`, because it belongs to the fixed point being run, not to
  the session. `WithFuel` saves it, runs the inner computation under `tryError`, restores it and
  rethrows.

**`Abort` is for `Abort[]` and interrupts**, which happen in production, and the REPL reports one
as `$Aborted`. An interrupt is polled for, not thrown asynchronously (§4.13). `Throw`, `Break`, `Continue` and `Return` travel the same `Error` channel, as
constructors of `Unwind` beside `UAbort`, through two more operations (§4.13). So both interpreters
return `Either Unwind a`: an interpreter runs any `Eff (Kernel : es) a`, and with `a` polymorphic it
has no `Expr` to turn an uncaught `Throw` into, while the rule against partial functions rules out
pretending one cannot arrive. Matcher tests with a stub `Sequence`, and property tests that call an
interpreter directly, can see any constructor. `Cassini.Eval`'s top-level entry catches the
non-abort ones and converts them (§4.13), so from the REPL's side only `Left (UAbort _)` occurs.

**Why this and not `ReaderT Env IO` with `IORef`s.** The property tests run `runKernelPure` under
`runPureEff`, which cannot discharge `IOE`, so the type checker guarantees the evaluator under test
is a pure function from a state and an expression to a state and an expression — testable,
shrinkable and reproducible. `IOE` appears only in `runKernelIO` and the REPL.

`Reader EvalConfig` holds the knobs fixed during evaluation (the two limits, output form); `State
KernelState` holds the symbol table, builtin implementations and pending messages, in
`Effectful.State.Static.Local` because the kernel is single-threaded (D6).

### 4.4 The standard evaluation sequence

**Transcribed** from `references/papers/wolfram-language/wolfram_ref_evaluation.html`, "The
Standard Evaluation Sequence". The numbering is this repository's; see
`references/papers/wolfram-language/CLAUDE.md` for how it relates to the page's unnumbered bullets.

For `h[e₁, …, eₙ]`:

1. If the expression is a raw object (number, string), leave it unchanged.
2. Evaluate the head `h`.
3. Evaluate each element `eᵢ` in turn.
4. If `h` has `HoldFirst`/`HoldRest`/`HoldAll`/`HoldAllComplete`, skip evaluation of certain elements.
5. Unless `h` has `SequenceHold` or `HoldAllComplete`, flatten out all `Sequence` objects among the `eᵢ`.
6. Unless `h` has `HoldAllComplete`, strip the outermost of any `Unevaluated` wrappers among the `eᵢ`.
7. If `h` has `Flat`, flatten out all nested expressions with head `h`.
8. If `h` has `Listable`, thread through any `eᵢ` that are lists.
9. If `h` has `Orderless`, sort the `eᵢ` into order.
10. Unless `h` has `HoldAllComplete`, apply **user** upvalues for `h[f[…], …]`.
11. Apply **built-in** upvalues associated with `f`.
12. Apply **user** downvalues (and subvalues) for `h[e₁, …]` or `h[…][…]`.
13. Apply **built-in** downvalues (and subvalues) for the same.

Then the fixed point: every time the expression changes, start over.

```haskell
-- | Cassini.Eval
evalSequence :: (Kernel :> es) => Expr -> Eff es Expr
evalSequence = fixpoint step
  where
    -- Steps 1 and 0 are guards on the other twelve, not stages before them.
    -- A 'Round' is a result and whether it is already a fixed point (below).
    step e
      | evalStep1Raw e = pure (Round e True)
      | Sym s <- e     = (`Round` False) <$> evalStep0Own s   -- OwnValues
      | App h as <- e  = do
          n <- evalStep2Head h as
                 >>= evalStep34ArgsHold               -- step 4 gates step 3
                 >>= evalStep5Seq >>= evalStep6Uneval >>= evalStep7Flat
          evalStep8List n >>= \case
            Left threaded -> pure (Round threaded False)
            Right n' -> evalStep9Order n' >>= evalStepIndet >>= \case
              Left indeterminate -> pure (Round indeterminate False)
              Right n'' ->
                -- the four rungs, in ladder order; the first that fires wins
                firstJustM (\rung -> rung n'' (nodeExpr n''))
                           [userUp, builtinUp, userDown, builtinDown]
                  <&> fromMaybe (Round (restoreUneval n'') (not n''.nodeUnheld))
```

The steps pass a `Node` (the head, its attributes, the arguments, and what steps 5 and 6 did to
them), not an `Expr`, so that the expression is built once, for the rungs. When no rule fires, the
last line restores what step 6 stripped and reports the round as a fixed point unless step 5 moved
a held argument (both below). The code is the authority on the spelling; this is its shape.

Each step is a named function with its own unit test and golden trace, and the easy mistakes below
become structurally impossible once the steps are separate values in a fixed order.

**Six places where the code is not the list read literally:**

- **Step 1 is a guard.** A raw object has no head and no argument list to compute a held-position
  mask from; as a link it would hit a partial function on every literal.
- **A bare symbol is a second guard, "step 0".** The source's sequence covers `h[e₁, …]`, but
  `evaluate` reaches every symbol too. `evalStep0Own` applies `OwnValues[x]`, which steps 10–13 (keyed
  on heads) never can, and the fixed point re-enters with the result, so `x = y; y = 5; x` reaches
  `5`. Without it, `x = 5; x` returns `x`.
- **Steps 3 and 4 are one pass.** The split of the source's third bullet describes two things to
  implement, not two passes: evaluating everything and then deciding what was held would give
  `Hold[2]` for `Hold[1+1]`. `evalStep4Hold` computes the mask and `evalStep3Args` consumes it; the
  golden traces still record two entries.
- **"The attributes of `h`" (steps 4–9) is a function of the head, not a symbol lookup.** A symbol
  head supplies its own attributes; a head `Function[_, _, attrs]` supplies `attrs`, one attribute
  or a list (§4.13); any other compound head supplies none. One function, `headAttributes`, answers
  for every step, so no step can forget the `Function` case.
- **`evalStepIndet` sits between steps 9 and 10**, and is not on the source's list: when `h` has
  `NumericFunction` and some `eᵢ` is `Indeterminate`, the result is `Indeterminate` (§4.15). It
  follows step 8, so `Sin[{Indeterminate, 0}]` threads first, and precedes all four rungs, so no rule,
  user or built-in, up or down, sees an `Indeterminate` argument of a numeric function. This is what
  keeps Cohen's `Plus` from collecting `Indeterminate - Indeterminate` to 0 (§4.15).
- **A user rule evaluates its own right-hand side** (steps 10 and 12). Read literally, a rung
  returns the instantiated right-hand side and the fixed point evaluates it next round, so no
  computation corresponds to "applying the rule" and there is nothing for `Return` to exit. Here,
  when a user rule fires, the rung calls `evaluateRhs` on the right-hand side inside `CatchUnwind`
  (`evaluate`, but the same evaluation to the recursion limit's unwinding, §4.3),
  turns a caught `UReturn v` into `v`, rethrows every other unwind, and hands the result to the fixed
  point, whose next round finds it settled. This is the catch point of §4.13's `Return`. Built-in
  rungs (11, 13) are Haskell and return as the list says; a pure function applies at step 13 and
  so does not catch `Return` (§4.13).

**The traps the sequence exists to prevent:**

- **Attribute order is `Flat` → `Listable` → `Orderless`** (steps 7–9). The companion tutorial's
  coarser summary lists them in another order; it summarizes *what* happens, not the sequence.
- **`Sequence` splicing precedes `Unevaluated` stripping** (steps 5–6).
- **Rule application is a four-way ladder** (steps 10–13): user upvalues → built-in upvalues → user
  downvalues → built-in downvalues. So **built-in upvalues beat user downvalues** (§4.2).

**No step may branch on `Hold`, `HoldComplete`, `HoldForm` or `ReleaseHold`.** They are attributes
plus ordinary definitions, and a patch adding such a branch is a bug. Two things are not violations:

- **Step 6 is `Unevaluated`'s implementation**, the one step that names it. (Its argument arrives
  unevaluated because `Unevaluated` has `HoldAllComplete`, not because a step special-cases it.)
  Step 6 records what it stripped, and **if no rule in steps 10–13 fires, the wrappers are
  restored**, so `f[Unevaluated[1+1]]` evaluates to itself. It records each value with its
  position, and restores by position while every value is still where it was, so
  `f[a, Unevaluated[a]]` keeps its wrapper on the second argument. Once steps 7–9 have moved
  arguments, it restores by value, on the first equal argument.
- **The two limits *construct* a wrapper** (§4.3): `TerminatedEvaluation`. Building the wrapper is
  not branching on it.

**Two more things the list leaves implicit:**

- **`Evaluate` overrides a hold.** Step 3 evaluates a held argument anyway when it is
  `Evaluate[…]`, unless `h` has `HoldAllComplete`. So `Hold[Evaluate[1+1]]` is `Hold[2]` and
  `HoldComplete[Evaluate[1+1]]` stays. This keys on the wrapper, as step 6 keys on `Unevaluated`.
  It is not a branch on `Hold`.
- **Steps 8 and `evalStepIndet` can finish early.** A threaded list, or `Indeterminate`, is a new
  expression. The step returns it, the rungs do not run, and the fixed point evaluates it next
  round.

**What the golden trace records** (§7.4). A step is recorded when it applies, with the expression
it leaves:

- step 2 when the head changed, step 3 when an argument changed, and step 4 when anything is held;
- steps 5 and 6 when they splice or strip;
- steps 7 and 9 whenever `h` has the attribute, even when nothing moves;
- step 8 when it threads, and `evalStepIndet` when it fires;
- a rung when a rule fires: a built-in's result, or a user rule's right-hand side before the rung
  evaluates it.

Recording 7 and 9 unconditionally is what lets a trace show the step order on `Plus[a, Plus[b, a]]`,
which flattens to an already sorted list. Each entry carries its evaluation depth, so subterm
evaluations nest.

**The fixed point is fuelled.** `fixpoint` opens its own `WithFuel` (§4.3), spends one iteration per
round, and on exhaustion emits `$IterationLimit::itlim` and returns
`TerminatedEvaluation["IterationLimit"]` in place of the expression. Non-termination is a user
error, so it gets a message, not an exception. Unlike the recursion limit this cut is in place,
with no unwinding: in WL 15.0.1, `f[n_] := f[n + 1]; f[1] + 1` gives
`1 + TerminatedEvaluation["IterationLimit"]` even inside a `Block` (through the Wolfram Cloud MCP),
and here `p := q; q := p; p + 1` gives the same (regression case 0011). Until the fidelity track
(§10) the code returned the expression in `Hold`, the older language's behaviour. The rounds after
the first that did not settle have left the standard chain, so `fixpoint` tells them so, and
their steps 2 and 3 evaluate with `Evaluate`, not `EvaluatePart` (§4.3). D30.

**Re-evaluation cost.** Read literally, "start over" re-evaluates already-settled subterms on every
round, walking whole subtrees. WL avoids this by marking expressions evaluated against a global
definitions epoch. Stage 1 ships the literal version; the marker is D14.

**One round is skipped, because it cannot change anything.** A round reports whether its result is
already a fixed point. It is one in two cases. If no rule fired, steps 2–9 only evaluated the parts
and rearranged them, and another round would try the same rules on the same expression. One
rearrangement is not settled. **A held argument that is a `Sequence`**, not forced by `Evaluate`,
is spliced, flattened through any `Sequence` inside it, and the evaluation starts over on the
result before any rule is tried; its parts are held or not by where they now sit. WL answers
`f[1+1, 4, 6]` for `f[Sequence[1+1, 2+2], 3+3]` with `HoldFirst`
(`wolfram/HoldFirst/PropertiesAndRelations/5`), and `Hold[1+1, 4]` for `f[Sequence[1+1, 2+2]]`
once `f[a_, b_] := Hold[a, b]` is defined. **What an unheld argument evaluated to is spliced in the
same round**, and an argument it shifts out of a held position stays as step 3 left it: with
`HoldRest`, `f[Sequence[], 1+1]` is `f[1+1]`. Both are WL 15.0.1, probed 2026-11-17 (regression
cases 0036 and 0080). Until then any held argument step 5 moved into an unheld position went
round again, which gave `f[2]` there, and tried the rules before the restart. If a user
rule fired, its rung evaluated the right-hand side to a fixed point itself. A built-in's result, an
own value, a threaded list and `Indeterminate` still go round again. This is not D14's marker. It
was forced by a visible bug, not by cost. An unevaluated subterm that emits a message, such as
`Part[{1, 2}, 3]`, emitted it again every time a sibling's evaluation changed the parent. The 1a
end-to-end workload showed `Part::partw` twice, and regression case 0013 pins it.
**The fix is partial.** A built-in's result still goes round again, and so does any subterm left
unevaluated beside it: `Plus[Part[{1, 2}, 3], x, x]` collects `x + x` into `2 x`, and the next
round emits `Part::partw` a second time, where WL emits it once. Closing that gap means knowing
which subterms are settled, which is a marker, so it waits on D14.

### 4.5 Pattern matching

The hard engineering, and the part with no off-the-shelf Haskell answer.

#### 4.5.1 The pattern language

Patterns are `Expr`s, as in WL — `Blank[]` is a symbol applied to nothing — with a view type for the
matcher:

```haskell
-- | Cassini.Pattern
data PatternView
  = PBlank      !(Maybe Expr)                 -- ^ _h
  | PBlankSeq   !(Maybe Expr)                 -- ^ __h  (one or more)
  | PBlankNull  !(Maybe Expr)                 -- ^ ___h (zero or more)
  | PNamed      !Symbol !PatternView          -- ^ x:patt, x_
  | PCondition  !PatternView !Expr            -- ^ patt /; test
  | PTest       !PatternView !Expr            -- ^ patt ? f
  | PAlternative ![PatternView]               -- ^ p | q
  | PRepeated   !PatternView !(Int, Maybe Int)
  | POptional   !PatternView !(Maybe Expr)
  | PLiteral    !Expr
  | PCompound   !PatternView !(Vector PatternView)
  | PExcept     !PatternView !(Maybe PatternView)  -- ^ Except[c], Except[c, p]
  | PHold       !PatternView                      -- ^ HoldPattern[p]
  | PVerbatim   !Expr                             -- ^ Verbatim[e]: e literally, blanks too

viewPattern :: Expr -> PatternView
```

`Subst` is a `Map Symbol Binding`, where a binding is one expression or a sequence, because
sequence variables bind runs of arguments.

A blank's head constraint is an `Expr`, not a `Symbol`. `_h` compares `h` with the subject's
`Head`, and a head can be compound (`_f[x]`).

`HoldPattern[p]` matches as `p` does; its point is evaluation, not matching — `HoldPattern` has
`HoldAll`, so a rule's left side keeps the structure the user wrote ("you need to wrap HoldPattern
around r[x_] to prevent it from being evaluated",
`references/papers/wolfram-language/wolfram_ref_evaluation_of_expressions.html`). Rule tables need
it as soon as a left-hand side would evaluate, so it is Stage 1. `Except[c, p]` "represents any
expression that matches p but not c", with `Except[c]` meaning `Except[c, _]`; `Verbatim[e]`
requires "that expr be matched exactly as it appears, with no substitutions for blanks", and
"does not maintain expr in an unevaluated form" — so, unlike `HoldPattern`, it has no hold
attribute (`wolfram_ref_except.html`, `wolfram_ref_verbatim.html`).

**The sequence objects, as built at 1b.** Each element of a compound pattern's argument list takes
a run of the subject's arguments, and `argRange` says how long: a blank one, `__` one or more,
`___` any, `Repeated[p, spec]` by its spec, and `Optional` none or what its pattern takes. The spec
forms are `n` (at most `n`), `{n}` (exactly) and `{m, n}`, with `n` possibly `Infinity` in either
(WL calls `Repeated[_, Infinity]` and `Repeated[_, {1, Infinity}]` identical,
`mathematica.stackexchange.com/a/7904`). Against one expression rather than an argument list, as in
`MatchQ[a, __]` or each part `Cases` tries, a sequence object takes it as a run of one, and a name
binds the expression itself, so `Replace[a, x__ :> x]` is `a`. WL's `MatchQ[3 + x, __]` is `True`
(`mathematica.stackexchange.com/q/314446`); until the 1b review a sequence object alone matched
nothing (regression case 0052). Under a `Flat` head a blank takes one or more too, and a run of
more than one binds the head over the run: with `f` `Flat`, `f[x_, c]` matches `f[a, b, c]` with `x = f[a, b]`. A run of exactly one is tried
as `f[a]` first and then `a`, or as `a` only if the head also has `OneIdentity`
(`wolfram/OneIdentity/PropertiesAndRelations/2`, `wolfram/Flat/PropertiesAndRelations/5`). That is
all `OneIdentity` does to a run. Its other use is the fallback for `Optional`: a compound pattern
whose head has `OneIdentity`, and all of whose arguments but one are `Optional`, matches a subject
that is not an application of that head, as its one required argument does
(`MatchQ[x, n_. x_]`; `wolfram/OneIdentity/BasicExamples/1`).

`Optional[p, d]` takes `d` when no argument is left for it; `Optional[p]` takes the head's built-in
default, which exists only for `Plus` (0), `Times` (1) and `Power`'s exponent (1). User defaults
(`Default[f] = v`) are not implemented. An absent `Optional` binds its name to the default without
matching the default against the pattern, so `t[x_, type:("I" | "II"):"none"]` matches `t[1]`
(`wolfram/Optional/Scope/3`). `Longest` and `Shortest` are not implemented.

**Three gaps the 1c corpora found.** A compound pattern whose arguments are *all* `Optional`
falls back too: one argument takes the subject, the last first, the rest their defaults, so `x`
matches `b_. x_.` with `b = 1` and `x_.^m_.` with `m = 1` (Mathics3's tests; WL documents only the
one-required-argument case). A rational number is `Rational[p, q]` to a compound pattern whose head is
literally `Rational`, so `Rational[n_, d_]` matches `22/7` (`wolfram/Rational/Scope/7`); to any other
compound pattern it is an atom, so `_[_, _]` does not match it. **That second half was wrong, and is withdrawn** (D37,
answered): WL 15.0.1 gives `True` for `MatchQ[22/7, _[_, _]]` and `{Rational, 22, 7}` for
`Replace[22/7, h_[a_, b_] :> {h, a, b}]`, and `False` for `_[_]` (through the Wolfram Cloud MCP).
So to *every* compound pattern a rational subject is `Rational[n, d]`: its head is matched against
the symbol `Rational` and its argument patterns against the numerator and denominator. Only
matching sees this. The number is still an atom to `Length`, `Part`, `Map` and to the traversal
of `ReplaceAll` and `Cases`, which do not descend into it: `Cases[{1/2}, _Integer, Infinity]` is
`{}` and `1/2 /. 2 -> 3` is `1/2`. The matcher builds `Rational[n, d]` for a rational subject of
any compound pattern; the fidelity track (§10) brought this, and regression cases 0066 and 0072
pin it, the latter renamed from the atom reading it used to pin. The converse is the evaluator's:
`Rational[p, q]` of integers evaluates to the number `p/q`, reduced, as WL 15.0.1's does
(`Rational[4, 2]` is `2`; over zero it is `Divide`'s answer). So `Apply[Rational, {1, 2}]`, and a
rule that rebuilds the `Rational[n, d]` it matched a fraction as, give back the atom: one that
stayed an application printed as `1/2` but was not `SameQ` to it. The FullForm parser reads a
literal one as the number already, where WL leaves a held `Rational[1, 2]` an application; nothing
here depends on the difference. Regression case 0129. And a `Verbatim[h]` head matches its
arguments in order without `h`'s `Flat` and `Orderless`, since `Verbatim` matches "with no
substitutions for blanks or other transformations" (`wolfram_ref_verbatim.html`); Expreduce and
Mathics3 agree. Regression cases 0066–0068.

#### 4.5.2 The matcher monad, and why nondeterminism cannot be an effect

**No `effectful` handler can enumerate matches.** `Eff es` is `Env es -> IO a`, so a handler cannot
suspend the rest of the computation and resume it more than once. `effectful`'s README says so
(`references/papers/haskell/effectful_hackage.html`, "Any downsides?"), names a branch-collecting
`NonDet` as the casualty, and points to libraries such as `conduit` and `list-t` used alongside
`Eff`. `Effectful.NonDet` is accordingly `Maybe`-shaped
(left-catch: `a :<|>: b` runs `b` only if `a` calls `Empty`), but `ReplaceList`, `//.`, `Cases` and
Krebber's algorithm need *every* match.

So nondeterminism is a transformer over `Eff` — `Eff`, not `Identity`, because `/;` evaluates its
test under the current substitution (via `evaluate`, §4.3) and `?f` applies a function.

**`MatchT` is a newtype, not a synonym**, so that `logict` is not in scope in all four matchers; the
export list and §2.6's rule 6 make the containment a property of the module graph:

```haskell
-- | Cassini.Pattern.Match
newtype MatchT es a = MatchT (LogicT (Eff es) a)
  deriving newtype (Functor, Applicative, Monad, Alternative, MonadPlus)

-- The three functions the rest of the matcher may know about.
liftMatch    :: Eff es a -> MatchT es a          -- MatchT . lift; the kernel call
observeFirst :: MatchT es a -> Eff es (Maybe a)  -- observeManyT 1, lazily
observeAll   :: MatchT es a -> Eff es [a]        -- observeAllT

match    :: (Kernel :> es) => PatternView -> Expr -> Subst -> MatchT es Subst

matchOne :: (Kernel :> es) => Expr -> Expr -> Eff es (Maybe Subst)
matchOne p s = observeFirst (match (viewPattern p) s mempty)

matchAll :: (Kernel :> es) => Expr -> Expr -> Eff es [Subst]
matchAll p s = observeAll (match (viewPattern p) s mempty)
```

`deriving newtype` needs no pragma: `GeneralisedNewtypeDeriving` is in GHC2021 and
`DerivingStrategies` in GHC2024.

**The matchers are written by open recursion, so none of them imports `MatchT`.**
`Cassini.Pattern` defines a record of what a matcher needs from its monad:

```haskell
data MatchOps m = MatchOps
  { recur       :: PatternView -> Expr -> Subst -> m Subst  -- ^ hand a subpattern back
  , evalM       :: Expr -> m Expr                           -- ^ side conditions
  , matchesM    :: PatternView -> Expr -> Subst -> m Bool   -- ^ for Except; commits to nothing
  , attributesM :: Expr -> m AttributeSet                   -- ^ the subject head's (1b)
  }

matchSyntactic :: (MonadPlus m) => MatchOps m -> PatternView -> Expr -> Subst -> m Subst
```

`match` in `Cassini.Pattern.Match` ties the knot: `match = matchSyntactic ops`, with
`recur = match`. Two other designs were rejected. If the matchers imported `MatchT`, then `match`
dispatching to them would be an import cycle. A boot file for the cycle would need to name
`LogicT` outside the one module rule 6 allows. The open recursion also makes containment stronger
than the newtype alone: no matcher can name `logict`'s types, because no matcher sees the monad.
1b's `Sequence` and `Commutative` take the same record, and `match` dispatches among them: a
compound pattern's head is matched first, then its arguments go to `Commutative` if the subject's
head is `Orderless`, to `Sequence` if it is `Flat` or any argument pattern takes a run, and
position by position otherwise. **`attributesM` was added at 1b** because that dispatch, and
`Flat`'s runs, depend on the subject head's attributes, which only the kernel knows.

**Rule application is the matcher's too.** `matchRule r e` is a rule's instantiated right-hand side
for each match under which it applies, `lhs :> rhs /; test` trying the next match where the test
fails. The rule is a `PreparedRule`, read once by `prepareRule lhs body`: its left-hand side's
`PatternView`, its body, and `matchRuleOrRun`'s run forms, so that neither the evaluator, which
tries a rule on every evaluation, nor `ReplaceAll`, which tries it on every subexpression, reads
the pattern again. A `Rule` carries one, built lazily by `mkRule`; until the 1b review each try
called `viewPattern` and each `Flat` node built the run forms anew. It moved from `Cassini.Eval` at 1b so that the `Replace` family uses the
same code as the rule tables. `matchRuleOrRun` adds `Flat`'s runs (§4.5.3). `matchWith` takes a
`MatchConfig`, whose one knob turns off §4.5.4's steps 1–2 for §8.3's measurement; evaluation never
sets it.

**A sequence binding splices where it is substituted.** `applySubst` puts a `__` variable's run
into the argument list it lands in, not `Sequence[…]` for evaluation to splice later, and keeps
`Sequence[…]` only where the variable is the whole replacement, as WL does
(`mathematica.stackexchange.com/q/1929` and its answer a/1933, with WL's outputs). Until 1b's
end-to-end workload found it, `ReplaceRepeated`, which does not evaluate between rounds, stopped
matching after one round (regression case 0049).

**Those three functions and five instances are the whole surface a replacement backend must
reproduce** (D11, §9.2). Laziness is part of it: `matchOne` stops at the first success rather than
computing every match, and matches are exponential in number in general.

**All matcher state lives in the `Subst` threaded through `match`, never in an effect.** A failed
branch is abandoned by dropping a value, so nothing is rolled back and `effectful`'s `OnEmptyPolicy`
question never arises. The guarantee covers the matcher, not side conditions:
`MatchQ[3, _?((z = 5; IntegerQ[#]) &)]` writes `z` on a branch that may fail, and the write stays, as
in WL. So §7.3's "matching leaves `KernelState` unchanged" law is stated for side-condition-free
patterns, which is all `genPattern` builds.

#### 4.5.3 Staging

Four matchers, one interface, added in order:

1. **`Cassini.Pattern.Syntactic`** — structural, no attributes: blanks, names, conditions,
   alternatives, literals. Every later matcher calls back into it.
2. **`Cassini.Pattern.Sequence`** — `BlankSequence`/`BlankNullSequence` over a flat argument list:
   distributing *n* arguments among *m* sequence variables, over `Vector` slices so a candidate
   distribution copies nothing.
3. **`Cassini.Pattern.Commutative`** — `Orderless` heads (§4.5.4).
4. **`Cassini.Pattern.Net`** — candidate retrieval. 1b's measured crossover said to build an
   index, and the `RuleIndex` is built; Krebber's many-to-one net is not (§4.5.5, §10).

**Order, as built at 1b.** Matches are enumerated in WL's order, because `Replace` takes the first
and `ReplaceList` shows them all. In an argument list, earlier patterns take shorter runs first,
except `Optional`, which takes its argument when there is one. Under `Orderless`, a variable takes
subjects in subject order, and a run takes sub-multisets by size and then lexicographically by
position, each in subject order. Both orders are WL's: `wolfram/Orderless/PossibleIssues/1`,
`wolfram/Flat/PossibleIssues/1`, and `ReplaceList[Hold[b + a], Hold[x___ + y___] -> {{x}, {y}}]`
quoted with WL's output in `mathematica.stackexchange.com/q/187537`.

**`Flat` heads' rules apply to runs.** With `f` `Flat`, `f[a, b, c, d, e] /. f[b, c, d] -> x` is
`f[a, x, e]`, and with `Orderless` too the run may be any sub-multiset (`wolfram/Flat/Scope/2`,
`/3`). This is rule application, not matching: `MatchQ` and `Replace` see the whole expression
(`wolfram/Flat/PossibleIssues/4`). `matchRuleOrRun` matches `f[ps] -> r` as
`f[ps, post__] -> f[r, post]` and then `f[pre__, ps, post___] -> f[pre, r, post]` after the whole
has failed (`f[ps, rest__]` under `Orderless`), with variables in a private context. A left-hand
side `f[ps] /; t`, or one in `HoldPattern`, has run forms too, each keeping the condition; one under a
name, a `PatternTest` or an `Except` has none yet, though WL applies `s:(a + b) -> g[s]` to
`a + b + c`. The run is
never the whole: with nothing around it, it would only repeat the failed match of the whole, on
every rule the evaluator tries on a `Flat` head. `ReplaceAll`, `ReplaceRepeated` and the
evaluator's rule tables use it, and so does `FreeQ`, as in WL 15.0.1: `FreeQ[a + b + c, a + c]` is
`False`, where `Cases`, `Count` and `MemberQ` do not find `a + c` (regression 0228). For definitions the corpus is silent, and Mathics3 applies them to
a leading run only. Runs at any position were chosen to agree with `ReplaceAll`.

#### 4.5.4 Commutative matching: the five phases

Trying all *n!* permutations is correct and unusable. **Transcribed** from the ordering in
`references/papers/pattern-matching/krebber2017_ac_matching_thesis.pdf` §3.3.1, which does cheap
submatches first so expensive ones face a smaller search space. Given multisets `P` of pattern
arguments and `S` of subject arguments:

1. **Constant patterns** (ground terms). If `P ∩ G` is not a sub-multiset of `S`, fail; otherwise
   remove the matched pairs from both. Cheap, and prunes hard.
2. **Already-bound variables.** For each `x` in the substitution, its binding repeated once per
   occurrence in `P` must be contained in `S`; remove it or fail.
3. **Non-variable patterns.** Group patterns and subjects by head — only equal heads can match —
   and chain the submatches in `MatchT`, since patterns sharing a variable are not independent.
   Then **repeat phase 2**, because new bindings exist.
4. **Regular variables.**
5. **Sequence variables** — the most expensive, facing the smallest remaining problem.

Phases 1–2 are what make this tractable in practice, and the ones most tempting to skip in a first
version. They are not optional.

**Every phase stays in `MatchT`; none may call `matchOne`**, which commits to a first submatch and
leaves later phases nothing to backtrack into. With `P = {g[x_], x_, y_}` against
`S = {g[1], g[2], 2}`, phase 3 via `matchOne` binds `x = 1` (the first `g` in canonical order), the
repeated phase 2 finds no `1` among `{g[2], 2}`, and the match fails — although `x = 2, y = g[1]`
matches.

**Equal subjects are one mapping.** Of several equal subjects only the first is tried for a
pattern, and a run is chosen by how many of each value it takes, so `h[a, a]` against `h[x_, y_]`
is one match, not two. This is Krebber's algorithm (§3.3: brute force "will result in enumerating
equivalent matches multiple times"; §3.3.2 enumerates distributions "without duplicate results"),
and his examples are 1b's criterion. **WL repeats them**: with `h` `Orderless`,
`ReplaceList[h[a, a], h[x_, y_] -> {x, y}]` is `{{a, a}, {a, a}}` in WL 15.0.1 (through the Wolfram
Cloud MCP; neither the corpus nor Stack Exchange documents it), and Mathics3 repeats them too. One
mapping stays, as D38, and the oracle lists it.

Complexity: general AC matching is NP-complete, and linear AC matching (no repeated variable) is
polynomial (`references/papers/pattern-matching/benanav1987_complexity_of_matching_problems.pdf`).
The practical general algorithm, a hierarchy of bipartite matching problems, is
`references/papers/pattern-matching/eker1995_associative_commutative_matching.pdf`; phase 3's
head-grouping is its cheap approximation, and the full construction is where phase 3 goes when it
becomes the bottleneck.

#### 4.5.5 The discrimination net, and when to build it

The plan was "not now", and 1b's measurement overturned it (below). `Cassini.Pattern.Net` existed
from the start as an interface — a `RuleIndex` that `Cassini.Rules` consults for *candidate* rules,
whose first implementation returned all of them — so that an index later was a new module rather
than a refactor. It only retrieves candidates; the matcher
confirms them in `Cassini.Eval`. It must not import `Cassini.Pattern.Match`, or
`Rules → Net → Match → Eval.Kernel → Rules` is a cycle.

The trigger is measured (§8.3), and the measurement answers the question
`references/papers/pattern-matching/krebber2017_ac_matching_thesis.pdf` ch. 4–5 poses: **the
break-even is in the number of subjects matched, not the size of the pattern set**, because the net's
construction cost must be amortized. A large rule table alone is not the signal.

**Measured at 1b (2026-10-10; GHC 9.12.4, hash interning, one developer machine), and built.** The
prototype was the cheapest index that discriminates at all: each rule keyed on the head of its
left-hand side's first argument, with rules whose first argument is a blank, a sequence, an
alternative or a condition kept as wildcards, and candidates merged back into table order. A
compound first argument with an `Optional` argument is a wildcard too: under a `OneIdentity` head,
`n_. x_` matches what `x_` matches, whatever its head, so `g[n_. x_]` must be a candidate for
`g[y]`. The commutative matcher's step 3 groups by head under the same exception; both ask
`requiredHead`. Against
fifty rules `f[gi[x_], y_]` for one head, it took 2.0 µs and 8.6 KB per subject, where trying the
rules in order took 38 µs and 122 KB. The ratio held from 1 subject to 10000. Building it costs less
than one failed match, so **there is no break-even to wait for: it crosses over below one
subject**, which is below any volume the evaluator generates. So it is built, as the `RuleIndex`.
`Cassini.Rules` keeps one on every table, and consults it for down-values only, and not
when the symbol is `Orderless` or `Flat`, where any argument may come first. Up-values are keyed
by some argument, not the head, so they need a different key. A property checks that the
candidates are a superset of the matching rules, in table order (§7.3).

**Changed in the 1b review (2026-10-10): the index is incremental, and files ground rules
whole.** As first built, the index was rebuilt from the table on the first lookup after any
change, and keyed a rule with no pattern object by its first argument's head. A memoising
definition, `f[n_] := f[n] = …`, defeats both: each call inserts a rule and then looks one up, so
each call rebuilt an index of every rule so far, and every `f[k]` sat in the one `Integer` bucket,
so each lookup tried them all. With `insertRule`'s own scan for a rule to replace, computing
`f[1]` … `f[8000]` took 64 s, growing faster than quadratically. Now each rule sits under a key
that is its place in the table, `(specificity, insertion number)`, with a redefinition keeping
its key, so the index is a set of ordered maps, merged on lookup, and a change is logarithmic. A
rule whose left-hand side has no pattern object can match only an expression equal to it, so it is
filed under the whole left-hand side and is a candidate for that expression alone. The table also
keeps its rules by left-hand side, seen through `HoldPattern`, so redefinition and `Unset` find
theirs by hash. The same 8000 calls take 0.59 s, linear in the number of rules. A property checks
inserts and removals against the table kept as a list, as it was before.

This is not Krebber's many-to-one net, which also shares the work of matching among the
candidates. That remains the next step if a profile shows matching against large rule tables
dominating. Tables are per symbol, so it needs one symbol with many rules, such as §6.2's tier-1
integration rules.

### 4.6 Automatic simplification

The "boring" part that is the hard part — failure mode (b) in `notes/cas-haskell.md`.
`Cassini.Simplify.Automatic` implements Cohen's algorithm
(`references/papers/textbooks/cohen2003_*.pdf` §3.2), a procedure tree rather than one function:

```haskell
-- | Cassini.Simplify.Automatic
simplify :: Expr -> Either Undefined Expr   -- ^ Cohen's Automatic_simplify (recursive)

-- the subordinate operators, each separately tested
simplifyRNE       :: Expr -> Maybe Number                       -- Simplify_RNE (§3.1)
simplifyRational  :: Number -> Either Undefined Number
simplifyPower     :: Expr -> Expr -> Either Undefined Expr      -- base, exponent
simplifyIntPower  :: Expr -> Integer -> Either Undefined Expr   -- SINTPOW
simplifyProduct   :: Vector Expr -> Either Undefined Expr       -- SPRD
simplifyProductRec:: [Expr] -> Either Undefined [Expr]          -- SPRDREC
simplifySum       :: Vector Expr -> Either Undefined Expr
simplifySumRec    :: [Expr] -> Either Undefined [Expr]
simplifyQuotient  :: Expr -> Expr -> Either Undefined Expr
simplifyDifference:: Vector Expr -> Either Undefined Expr
simplifyFactorial :: Expr -> Either Undefined Expr
simplifyFunction  :: Expr -> Vector Expr -> Either Undefined Expr

-- | Why the answer is undefined, so the builtin can choose the result and message.
data Undefined
  = DivisionByZero     -- ^ 0^w, w < 0
  | ZeroToZero
  | Pole               -- ^ Tan[π/2], Csc[0], … (§4.11)
  | LogOfZero          -- ^ Log[0] (§4.11)
  | ZeroDenominator    -- ^ a denominator contracted to 0, numerator not (§4.12)
  | ZeroOverZero       -- ^ numerator and denominator both contracted to 0 (§4.12)
```

Signature notes:

- `simplifyPower` is binary, as `Power` is; only `simplifyFunction` is variadic.
- The `*Rec` operators are the merge steps, where like terms are collected by calling
  `simplifyPower` and `simplifySum` — which can answer `Undefined`, so they return `Either`.
- `simplifyRNE` has one failure, division by zero, so it uses `Maybe`; callers map `Nothing` to
  `Left DivisionByZero`.
- `Undefined` carries its cause because the builtin maps it to different results: `1/0` is
  `ComplexInfinity` with `Power::infy`, `0^0` is `Indeterminate` with `Power::indet` (§4.7). The
  constructor list grows with the operators; the last four belong to §4.11–§4.12.

**The normal form is a specification.** Cohen calls it an ASAE, and `isASAE :: Expr -> Bool`
implements the definition directly. It is exported, not test-only: it is the postcondition the
property tests assert. **Transcribed** from `references/papers/textbooks/cohen2003_*.pdf` §3.1,
Definition 3.21:

| Rule | An ASAE is |
| :--- | :--- |
| ASAE-1 | an integer |
| ASAE-2 | a fraction in standard form |
| ASAE-3 | a symbol other than `Undefined` |
| ASAE-4 | a product of **two or more** operands such that: (1) each is an ASAE and is an integer other than 0 or 1, a fraction, a symbol, sum, power, factorial or function — **not a product**; (2) at most one is a constant; (3) no two have the same base; (4) they are in ◁ order |
| ASAE-5 | a sum of **two or more** operands such that: (1) each is an ASAE and is an integer other than 0, a fraction, a symbol, product, power, factorial or function — **not a sum**; (2) at most one is a constant; (3) no two have the same term; (4) they are in ◁ order |
| ASAE-6 | a power `v^w` such that: (1) `v` and `w` are ASAEs; (2) `w` is not 0 or 1; (3) if `w` is an integer, `v` is a symbol, sum, factorial or function; (4) if `w` is not an integer, `v` is not 0 or 1 |
| ASAE-7 | a factorial whose operand is any ASAE **except a non-negative integer** — so `(−3)!` is one and `3!` is not |
| ASAE-8 | a function with **one or more** operands, each an ASAE |

Here *base*/*exponent* read a non-power `u` as `u^1`, and *term* reads a product's non-constant part
(Cohen's `base`, `exponent`, `term` operators, same section). So `x^1`, `2^3`, `(x^2)^3`, `(x·y)^2`
and `1·x` are **not** ASAEs, while `(x·y)^(1/2)` and `(x^(1/2))^(1/2)` are.

**Two contracts the source states, which become two property tests:**

- For a basic algebraic expression `u`, `simplify u` is an ASAE or `Undefined`.
- **For an ASAE `u`, `simplify u` returns `u`.** Stronger than `simplify . simplify ≡ simplify`,
  because it also asserts that `isASAE` and `simplify` agree about what "simplified" means.

**Three departures from the source, the first two found when the code was written:**

- **SPOW-2 is restricted to numeric exponents.** Cohen makes `0^w` `Undefined` for every `w` that
  is not a positive number, so `0^x` would be `Undefined`. WL leaves `0^x` alone, and a symbolic
  exponent is not known to be non-positive. So `simplifyPower` decides `0^w` only for a numeric `w`.
  `isASAE` admits `0^w` for a non-numeric `w`, against ASAE-6-4, so that both contracts still hold
  of the pair. A property test found the disagreement.
- **MPRD-3-2 can leave two constants.** It adjoins a merged factor where the merge happened. Two
  radicals of one base can merge to a number behind an existing coefficient, as in
  `3·2^(1/2)·2^(1/2)`, whose merge gives `[3, 2]` against ASAE-4-2. `simplifyProduct` multiplies
  the constants of a merged list into one leading constant. Before §4.15's radicals this is rare,
  because only a product of radicals with one base reaches it.
- **SINTPOW-4 multiplies a sum in the exponent term by term.** Cohen makes the exponent of
  `(x^s)^n` the product `s·n`, so `(x^(a + b))^(-1)` was `x^(-(a + b))`, which `x^(a + b)` does not
  cancel: the exponents' sum has the terms `a`, `b` and `a + b`. WL 15.0.1 gives `x^(-a - b)`, and
  `x^(2 a + 2 b)` for the square (added 2026-12-25, regression 0234). It goes one level deep and only
  where the exponent is a sum: `(x^(c (a + b)))^2` is `x^(2 c (a + b))`, and an exponent written
  `2 (a + b)` stays, in both. `isASAE` is unchanged, and admits either form. D29's `-1` is not
  touched: `x^(-(a + b))` as written still stays here. But an integer power of a power distributes a
  `-1` over a sum in the exponent, before and after multiplying: the square of `x^(a + (c + d)/2)` is
  `x^(2 a + c + d)`, and `x^(-2 a - (c + d))` would not cancel it. So it does where the exponent is
  a multiple of a sum: `(x^((a + b)/2))^(-2)` is `x^(-a - b)` (regression 0236).

**And one divergence from WL, kept because it is Cohen's:** `-1` does not distribute over a
sum (`-(c + d)` stays). WL distributes `-1`, and the corpus shows it; it leaves any other number
alone, so `2·(a + b)` stays in both. D29.

`base` and `exponent` are exported as `powerBase` and `powerExponent`, and `const` as
`constPart`, because the prelude has an `exponent` and `const`.

**Where this attaches to the evaluator.** The built-in downvalues for `Plus`, `Times` and `Power`
(step 13) call `simplifySum`, `simplifyProduct` and `simplifyPower` on their arguments — **not** the
recursive `simplify`. By step 13 the arguments have already been evaluated, and so simplified, by
step 3; calling `simplify` would re-traverse every subtree on every round. The recursive `simplify`
is for the Haskell API and the property tests. From the evaluator's side this is a rule like any
other; from its own side, a total function with a normal form — §1.3 made concrete. `Power`'s
downvalue also tries `simplifyExpPower` on the result, and the elementary heads attach the same way
(§4.11); `Simplify.Automatic` itself stays Cohen's, but for the departures above.

### 4.7 Failure, messages, and `Undefined`

**The evaluator never throws on user error.** A malformed expression evaluates to itself and emits
a message: `Part[{1,2},5]` returns `Part[{1,2},5]` and emits `Part::partw`. In a rewriting system
"no rule applied" and "the input was wrong" are the same situation, and there is no stack to unwind
to.

```haskell
-- | Cassini.Eval.Message
data Message = Message { msgSymbol :: !Symbol, msgTag :: !MessageTag, msgArgs :: ![Expr] }
```

Messages accumulate in `KernelState` and are drained and formatted by the REPL (L5; formatting needs
the pretty-printer). The two limits are not errors either: both leave a `TerminatedEvaluation[…]`
with a message (§4.3, §4.4, D30).

**Output is the same shape as messages** (D40, answered). `Print[e₁, …]` evaluates its arguments and
returns `Null`, and the kernel does not write anything: a `Kernel` operation, `EmitOutput`, appends
the evaluated arguments to the queue that holds the messages, so that the two stay in the order
they happened, and the pure interpreter stays pure. The front end drains the queue and formats
each entry: the loop prints a `Print`'s arguments run together, in the infix syntax, on a line of
their own, and script mode writes `Print[k]: <FullForm of the argument list>` after the input's
`Message[k]:` lines, so the existing goldens do not change (§7.4). `Print` is `Protected` and
nothing else, as in WL. The corpus counts `Print` cells and does not compare them (§7.9).

**Message control** (D42, answered) is `Cassini.Builtins.Message`, with the control-flow track. Each
rule below is WL 15.0.1's answer to a probe run through the Wolfram Cloud MCP on 2026-11-11, and
each probe is a regression case.

- **Text.** `f::tag` is `MessageName[f, "tag"]` (`HoldFirst`), and `f::tag = "text"` stores the text
  with `f`, in a fifth field of `SymbolInfo` beside the four value kinds. `Set`, `SetDelayed` and
  `Unset` dispatch on a `MessageName` left-hand side, and ignore `Protected`: `Sin::foo = "hi"` is
  allowed. `f::tag` evaluates to its text if it has one and stays as it is otherwise. `Clear`
  leaves message text, `ClearAll` removes it, and `Block` does not localize it
  (`Block[{f}, f::a]` is still the text), so §4.13's `Block` saves attributes and values only.
- **`Message[f::tag, e₁, …]`** (`HoldFirst`) emits `f::tag` with the evaluated `eᵢ` and returns
  `Null`. The text is `f`'s own, else `General::tag`'s, else the kernel's template for the tag
  (§4.10), else the message is still emitted, with "-- Message text not found --". `Message`
  resolves the text when it emits and the `Message` record carries it, so formatting, which stays
  L5's, reads no state. An argument that is not a message name stays unevaluated with
  `Message::name`.
- **`Off[f::tag]` and `On[f::tag]`** (`HoldAll`) change a set of switched-off messages in
  `KernelState`, which lasts for the session. A switched-off message is not emitted at all.
- **`Quiet[expr]`** (`HoldAll`) evaluates `expr` and shows none of its messages;
  `Quiet[expr, {f::tag, …}]` hides only those named. The result is unchanged.
- **`Check[expr, failexpr]`** (`HoldAll`) is `expr`'s value if no message was generated in
  evaluating it, and `failexpr`, evaluated, otherwise; `Check[expr, failexpr, {f::tag, …}]` looks
  only for those named.
- **How the two nest.** A message counts as generated for every `Check` around it, out to the
  nearest `Quiet` that covers it, and no further: `Check[Quiet[1/0], err]` is `ComplexInfinity`,
  `Quiet[Check[1/0, err]]` is `err`, and `Check[Check[1/0, inner], outer]` is `outer`. A message
  that is switched off triggers no `Check`.
- **`General::stop`.** The third time one message is generated in an input, `General::stop` follows
  it, and that message is not shown again for the rest of the input, though a `Check` still sees
  it. A message a `Quiet` covers is not counted, so `Do[Quiet[1/0], {4}]; 1/0` still shows
  `Power::infy`, as WL 15.0.1 does. Until the control-flow track's review this read "the count
  ignores `Quiet`", which got WL wrong: a hidden message used up a repeat the user should have
  seen, with no `General::stop` to say why. `Off[General::stop]` turns this off. It is here and not a display
  nicety because the corpus's expected messages show it (42 cases).

Two operations carry the scoping, because both must end however their body exits. `Quietly`
and `Checking` push a frame in the handler's `Reader`, with `local`, as the recursion depth is
kept (§4.13). `EmitMessage`'s handler then does, in order: drop the message if it is switched off;
record it for each `Checking` frame, innermost outward, stopping at a `Quietly` frame that covers
it; unless a `Quietly` frame covered it, count it for `General::stop`, in a per-input table that the front ends reset as each input
starts, through `evaluateInput` (and `:trace` directly), so that an input that aborts before
`recordLine` leaves the next a fresh count; and queue it unless a `Quietly` frame covered it or
`General::stop` has. Messages the kernel itself emits go through the same handler, so `Quiet` and `Check` see `Part::partw` and
a user's `f::bad` alike.

Not here: `Quiet`'s three-argument form, `Off[]` and `On[]` without a name or with a symbol,
message groups, `$MessageList` and `Messages`, and the language argument of `f::tag::lang`. Each
stays unevaluated.
`Error Unwind` (§4.13) is reserved for control transfer — `Throw`, `Break`, `Continue`, `Return` — and for
what genuinely stops evaluation: `Abort[]` and interrupts.

**Built with the control-flow track** (§10), as above, with these departures in how:

- The queue holds `Emitted`, a message or one `Print`'s arguments, so the two stay in order (D40).
  `Message` gained the resolved text as a fourth field, `Maybe Expr`: the symbol's, else
  `General`'s, else `Nothing`, and the front end's template. Text with no template and none set
  prints "-- Message text not found --" and the arguments.
- The frames are a list in the handler's `Reader`, innermost first, as planned; a `Check` frame is
  numbered, and what it has seen is a set of numbers in a `State` of the handler's own, so the
  frame's mark is dropped however its body exits. The kernel's own messages (`$RecursionLimit::reclim`)
  go through the same handler. `SwitchMessage` and `ResetMessageCounts` are the two operations
  `Off`/`On` and `evaluateInput` need; nothing else writes the switched-off set or the counts.
- `General::stop` is queued after the third message and carries `MessageName[f, "tag"]`; a
  `Quiet` that covers the message covers it too.
- A result a builtin evaluated inside its own scope is **settled**: `Quiet`, `Check` and `Catch`
  return `` Cassini`Settled[v] ``, which the rung unwraps and does not send round the fixed point
  again (§4.4). Evaluated again outside the `Quiet`, `Quiet[Part[{1}, 2]]`'s value would emit
  `Part::partw` after all, and a caught `Throw`'s value could throw again. `Block` is not settled:
  its value is evaluated again after the restore, as WL's is (`x = 5; Block[{x}, x]` is 5).

Cohen's `Undefined` and the language's result-plus-message meet at one point: `simplify` returns
`Either Undefined Expr`, and `Cassini.Builtins.Arithmetic` turns a `Left` into `ComplexInfinity` or
`Indeterminate` plus the matching message, according to its cause (§4.6).
`Cassini.Builtins.Elementary` and `.Simplify` do the same for the causes they add: `Pole` is
`ComplexInfinity` and `LogOfZero` is `DirectedInfinity[-1]`, both silent as in WL, and
`ZeroDenominator` and `ZeroOverZero` are mapped as `1/0` and `0/0` are: `ComplexInfinity` with
`Power::infy`, and `Indeterminate` with `Power::indet`. That is what WL gives for the same inputs,
because its own evaluation meets the `1/0` or `0/0`, and it needs no new message name. For the
same reason a procedure builtin's message (`Expand`, `Simplify`, `TrigExpand`, `TrigReduce`) quotes
the `1/0`, `0/0` or `0^0` the procedure met, not the call: `Simplify[1/(Sin[x]^2 + Cos[x]^2 - 1)]`
reports `Infinite expression 1/0`. Keeping `simplify` in
`Either` rather than in the effect is what lets it be tested as a pure function.

### 4.8 Zero testing is not available here

Stated in Stage 1 because it bounds Stage 1: **there is no general algorithm for deciding whether a
symbolic expression is zero** (`references/papers/foundations/richardson1968_*.pdf`). Automatic
simplification must never *need* a zero test it cannot perform. Cohen's algorithm is written to that
constraint — it decides zero only for rational numbers and structurally identical operands — and the
design's job is not to add a rule that quietly requires more. Until milestone 2a (§5.6, §10),
`Cassini.Zero` exported only the rational case: built with the control-flow track for `Equal`, it
decided exact numbers (layer 1) and the evaluated difference (layer 2's structural identity, which
was a number or nothing). Milestone 2a added layers 3 and 3′, behind the same signature.

### 4.9 Differentiation

`D` is easy; the design point is how it is built. **`D` is a rule table, not a Haskell `case` on
`Expr` shape**: the sum, product and chain rules are built-in downvalues on `D`, derivatives of
known functions are subvalues on `Derivative` (`Derivative[1][Sin]` is `Cos[#]&`; §4.11 has the
table), and a user's own
function extends it by definition. That exercises the whole engine — patterns, attributes, the
subvalue rung, upvalues — while the engine is still small enough to debug. A Haskell `case` would
work sooner and test nothing.

Scope: chain and product rules, `Derivative[n]` for repeated differentiation, and user-extensible
derivatives. The acceptance test is in §10.

**As built at 1c.** `Cassini.Builtins.Calculus` installs ten built-in downvalues on `D`, tried in
order, each answering `Nothing` when it does not apply: `D[f]` is `f`; several variables
differentiate in turn; `{x, n}` takes one derivative at a time, so each is evaluated before the
next, and `{{x, y, …}}` and `{{x, y, …}, n}` the gradient, a row per function for a list of
functions (`wolfram/D/Scope/BasicUses/10`); a list threads; then the constant, variable, sum,
product, power and chain rules. A rule's result has `D` inside it, which the fixed point
evaluates, so the recursion is the evaluator's. The chain rule produces
`Derivative[0, …, 1, …, 0][h][g₁, …]` times `D[gᵢ, x]` for each `gᵢ` that depends on `x`; when `h` is
itself `Derivative[ns][f]` it raises the order in place, so `D[f'[x], x]` is `f''[x]`. A compound
head that depends on `x` adds the term `D[h, x][g₁, …]`, so `D[f[x][y], x]` is `f'[x][y]`; a symbol
head is a function's name and not an occurrence of `x`, so `D[x[t], x]` and `D[x[y][z], x]` are 0.
Both are WL 15.0.1's answers, evaluated through the Wolfram Cloud MCP. Variables may
be expressions (`D[f[x]^2, f[x]]`); a number as the variable leaves `D` unevaluated, since WL's
message for it is not in the corpus.

`Derivative` is **not `Protected`**, as in WL (`Attributes[Derivative]` is `{NHoldAll,
ReadProtected}` in 14.1, `wolfram/HoldAll/PropertiesAndRelations/12`, and `{NHoldAll}` in 15.0.1), so `Derivative[1][f] = 3 #^2 &` and
`f'[x_] := …` are ordinary user subvalues, keyed on `Derivative` (§4.2). Its two built-in
subvalues add orders (`Derivative[1][Derivative[2][f]]` is `Derivative[3][f]`; all zeros is `f`)
and differentiate a definition: a pure function (one with named parameters keeps them:
`Function[x, x^2]'` is `Function[x, 2 x]`, `wolfram/Function/Scope/ReturnAPureFunctionAsAResult/1`;
in slot form `#0` stays `#0`, not the function it names, so `(g[#0] #^2 &)'` is `2 #1 g[#0] &`, as
in WL 15.0.1),
a number (`1'` is `0 &`), `List`, `Plus`, `Times` and `Power`, and a symbol with user downvalues,
whose definition is applied to fresh variables and differentiated (`f[x_] := x Cos[x]` makes `f'`
a pure function, `wolfram/Derivative/Scope/1`). The last applies only when the definition matches
the fresh variables: otherwise the chain rule would produce `Derivative[ns][f]` again and the rule
would recur on it. A user's subvalue for `Derivative[1][f]` is on rung 12 and wins over both.

**Two things wait.** An exponent that depends on the variable needs `Log`, which is §4.11's, so
`D[2^x, x]` stays unevaluated until the elementary-functions track: emitting a `System`Log` the
registry does not define would print as `Log` and differ from the `Log` a user types. And `D`'s
results are in the form its rule table builds, which is not always WL's: for `D[g[x]^3/4, {x, 2}]`
WL keeps `1/4` outside a sum, equal in value (D35).

### 4.10 Surface syntax and the REPL

Needed beyond ergonomics for the regression corpus (§7.4) and for golden files a person can read.

`Cassini.Syntax.Lexer` and `.Parser` use `megaparsec`: a hand-rolled parser is not where this
project's difficulty should go, and its error messages are worth the dependency. The precedence
table is data, in one place, driving both the parser and `Cassini.Syntax.Pretty`, so the two cannot
disagree about how `a /. b -> c` parses; a round-trip property (§7.3) enforces it.

Stage 1 subset: numbers, strings, symbols with contexts, `f[...]`, `{...}`, `a[[i]]`, arithmetic and
comparison operators, `=`/`:=`/`^=`/`^:=`, `->`/`:>`, `/.`/`//.`, `/;`, `?`, `|`,
`_`/`__`/`___` with names and head constraints, `&`/`#`, `@`/`//`/`~f~`, and `;`. Deferred: `Span`,
string patterns, named characters, boxes, anything notebook-shaped (D36).

`Cassini.Syntax.FullForm` is the canonical machine-readable form, separate from `.Pretty`. **All
golden files are FullForm**, because pretty output changes whenever precedence handling improves,
and that must not invalidate hundreds of regression cases.

`Cassini.REPL` fills the `cassini` executable: `In[n]`/`Out[n]`, `%`, message display, `Trace`,
timing, and a `--script` mode that reads FullForm and writes FullForm. The script mode is a library
function in `cassini-core`, `Cassini.Script.runScript :: Text -> IO Text`, which the golden tests
call directly; the interactive loop is `cassini-repl`'s (§2.1).

**The parser, as built at 1c.** `Cassini.Syntax.Lexer` holds the token parsers (comments nest,
operators are read longest first, a real literal is an error, D9) and `Cassini.Syntax.Parser` a
precedence-climbing parser over `operators`, the table, whose precedences are WL's `Precedence`
values; `&&` is given 217 against `||`'s 215, since WL's parser binds it tighter though
`Precedence` reports 215 for both. The parse is WL's as Mathics3 reproduces it, checked by unit
tests against Mathics3 10.0.1's `FullForm[Hold[…]]`: a product written with operators is spliced
into the product around it (`-a b` is `Times[-1, a, b]`, `a b/c` is `Times[a, b, Power[c, -1]]`),
one in parentheses is not, and chains of one comparison are one call while mixed ones are
`Inequality`. **Two departures**, so that every expression has a printed form that reads back as
itself: an integer literal over a positive integer literal is the rational number (`1/2` is
`Rational[1, 2]`, as FullForm's `Rational[1, 2]` reads as the number), and negating a product
whose first factor is a positive number negates that number (`a - 2 b` is `Plus[a, Times[-2, b]]`,
not WL's `Plus[a, Times[-1, 2, b]]`). Both differ from WL only where evaluation is held. Beyond the
subset above it reads `=.`, `/:`, `..`, `...`, `x:p` and `p:v`, `'`, `!` both ways, `&&`, `||`,
`<>`, `::`, `@@`, `@@@` (as `Apply[f, x, {1}]`, as Mathics3 reads it; WL 15.0.1 reads
`MapApply[f, x]`, which evaluates to the same thing and differs only where held), `/@`, `//@`, `++`, `--` and
`+=` and its kin, and `%`, `%%` and `%n`. A string's escapes are WL's, in the infix syntax and in
FullForm alike: `\"`, `\\`, `\b`, `\f`, `\n`, `\r`, `\t`, three octal digits (`\101`), `\.hh`,
`\:hhhh` and `\|hhhhhh`, with `\'` kept as written and any other escape an error, as WL 15.0.1 reads
them (through the Wolfram Cloud MCP). Both printers write a control character as its escape. Named
characters, in names or strings, character escapes in names, a string's box escapes (`\<`, `\!`, …),
`Span`, `Dot` and associations are parse errors (D36). `incomplete` says whether an input failed only for
ending too soon, which is how the loop knows to read another line.

**The printer.** `Cassini.Syntax.Pretty` reads the same table and prints an operator form only
where the parser builds exactly that expression from it, and the bracket form everywhere else:
`Times[a, Power[b, -1]]` is `a/b`, but `Times[3, Power[2, -1]]` is `3 2^-1`, since `3/2` reads as
the number, and a product inside a product is parenthesized, since the parser would splice it.
The round-trip property runs over `genExpr` and over a generator of every operator form; it found
`Out[-1]` printed as `%` (which is `Out[]`) and `f'[x]` printed as an atom where `?` would bind
tighter. Messages print as `symbol::tag: text`, from a template table for the messages the kernel
emits, keyed by full name where the arguments differ between symbols.

**The session.** `Cassini.Builtins.Session` defines `In`, `Out` and `$Line`, and `recordLine`, which
the front ends call after each input: `In[k]` holds the input, `Out[k]` its result, and `$Line`
becomes `k + 1`. `Out[]` and `Out[-k]` are built-in downvalues counting back from `$Line`, so `%`
works in script mode too, where the Wolfram corpus's examples use it. An input ending in `;`
gives `Null` but records the value before the semicolon, as WL does: after `n = 2^200;`, `%` is
`2^200` (`wolfram/CompoundExpression/BasicExamples/3`); `Cassini.Script.evaluateInput` is that
rule, and both front ends use it.

**The loop.** `Cassini.REPL` reads with `haskeline` (line editing, history in
`~/.cassini_history`), continues an incomplete input on the next line, and prints messages, then
`Out[n]= ` and the result unless it is `Null`. A syntax error uses no number. Its commands are
`:trace expr` (the evaluation steps of §7.4's traces, printed in the infix syntax), `:timing`,
`:fullform` and `:quit`; `Trace` and `Timing` as builtins are not in Stage 1. Interrupts are §4.13's:
SIGINT's handler sets a flag, which `runKernelInterruptible`'s `Evaluate` polls (§4.3), so the
input gives `$Aborted`; a second Ctrl-C while the flag is still set is thrown asynchronously, and
the loop says the session state is no longer guaranteed. GHC delivers that exception only between
foreign calls, so a single enormous multiplication still finishes first; a builtin that loops
without evaluating, such as `//.`, is reached only by the second Ctrl-C. Ctrl-C at the prompt
discards the line.

### 4.11 Elementary functions

| Group | Heads | Automatic rules (this section) | Transformations (§4.12) |
| :--- | :--- | :--- | :--- |
| Circular | `Sin`, `Cos`, `Tan`, `Cot`, `Sec`, `Csc` | special values, parity, periodicity | expansion, contraction, `Simplify` |
| Hyperbolic | `Sinh`, `Cosh`, `Tanh`, `Coth`, `Sech`, `Csch` | values at 0, parity, `Sinh[ArcSinh[x]] → x` | expansion, contraction, `Simplify` |
| Inverse circular | `ArcSin`, `ArcCos`, `ArcTan`, `ArcCot`, `ArcSec`, `ArcCsc` | special values, parity, `Sin[ArcSin[x]] → x` | none |
| Inverse hyperbolic | `ArcSinh`, `ArcCosh`, `ArcTanh`, `ArcCoth`, `ArcSech`, `ArcCsch` | real special values, infinities, parity | none |
| Exponential | `Exp`, `Log` | `Exp[u] → E^u`; values of `Log`; `E^(c·Log[z]) → z^c` | none: contraction is automatic |

Each head is `Listable`, `NumericFunction` and `Protected`. `Pi` and `E` are `Constant` symbols
with no value; nothing here computes a digit of either (§0.2).

**The exponential is a power.** `Exp[u]` evaluates to `Power[E, u]`, as in WL, and two consequences
follow, both wanted. Cohen's product merge already collects `E^x·E^y` to `E^(x+y)` (same base,
SPRDREC), and SINTPOW folds `(E^x)^n` to `E^(n·x)` for integer `n` only (a sum `x` term by term, §4.6) — so the two
contraction rules (`references/papers/textbooks/cohen2002_*.pdf` §7.2, (7.27)–(7.28)) are applied
during automatic simplification, and only where they are valid over ℂ. That gives properties 1 and
2 of Definition 7.8, not property 3: automatic simplification does not expand, so `E^x·(E^x + E^y)`
stays, and reaching `E^(2x) + E^(x+y)` takes an explicit `Expand`. An exponential-expanded form
(Definition 7.1) cannot survive evaluation, because `E^x·E^y` re-merges; so `Expand_exp` and
`Contract_exp` (Figs. 7.2, 7.4, 7.5) are not implemented, and there is no `ExpExpand` — which is
also WL's position. What `Contract_exp` would add beyond `Expand`, rationalizing and contracting
numerator and denominator, is Cohen's `Simplify_exp`, which D17 names as a second strategy.

**The automatic rules are not in `Cassini.Simplify.Automatic`.** Cohen's `Simplify_function` is
the identity apart from propagating `Undefined` — "there are no function transformations in our
algorithm" (`references/papers/textbooks/cohen2003_*.pdf` §3.2) — and §4.6's contract depends on
that: `Sin[0]` is an ASAE, so `simplify` must return it unchanged. The elementary rules are a second
pure layer above Cohen's:

```haskell
-- | Cassini.Simplify.Elementary
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §7.2 ("Automatic
-- Simplification of Trigonometric Functions", transformations 1–5 and Fig. 7.9).

-- | One elementary-function node whose arguments are already simplified.
-- 'Nothing': no rule applies, and the node is in normal form.
simplifyElementary :: Symbol -> Vector Expr -> Maybe (Either Undefined Expr)

-- | @E^(c·Log[z]) → z^c@, tried on the result of 'simplifyPower' (base, exponent).
simplifyExpPower   :: Expr -> Expr -> Maybe (Either Undefined Expr)

-- | 'simplify' with the two above, §4.15's 'Cassini.Simplify.Numeric' passes
-- (radicals, coefficient merge, infinities and their guards) and §4.4's
-- 'Indeterminate' rule, applied at every node, bottom-up.
simplifyE          :: Expr -> Either Undefined Expr

-- | An ASAE on which no elementary or §4.15 rule fires; or such a product with
-- two unmerged factors on one infinity-bearing base (§4.15's one undecided case).
isElementaryNormal :: Expr -> Bool
```

It attaches to the evaluator as §4.6 does: each head's built-in downvalue (step 13) calls
`simplifyElementary`, and `Power`'s calls `simplifyExpPower` after `simplifyPower`.

**As built, `simplifyE` is one node at a time.** `nodeE h args` normalizes a node whose arguments
are normal, which is what §4.12's algorithms need when they build an intermediate: Cohen's
operator for the head, then this section's and §4.15's rules. When a rule rewrites the node, the
parts of the result that are new are normalized in turn, and the parts it took from the arguments
(the arguments and their operands two levels down) are not revisited. That is what makes a sum
of two shared subterms cost what its new nodes cost, not what the subterms do: `expandTrigRules`
returns a DAG whose tree is exponential (§8.4). `Plus` and `Times` operands are spliced and sorted
in ◁ order first, as steps 8–9 do before the evaluator calls the builtin: Cohen's merges accept
any order, but are quadratic on unsorted operands (§8.4). §4.15's infinity pass runs in
`simplifyE` too, at the same three nodes, since the control-flow track built it. `Plus`,
`Times` and `Power` also run §4.15's passes, and `simplifyE` runs the same ones at the same nodes.
Without them, Cohen's sum merge inside a §4.12 algorithm would build `2·2^(-1/2)`, which the
evaluator rewrites to `2^(1/2)`, and like terms spelled the two ways would not cancel. The evaluator
and `simplifyE` therefore agree on every built-in, and §4.12's algorithms use `simplifyE` wherever
Cohen's procedures assume an expression is automatically simplified on construction. User rules on
`Sin` are not consulted inside those algorithms; they see the result, which the builtin returns to
the fixed point (§4.4).

**The rules** follow Cohen's list of automatic trigonometric transformations
(`references/papers/textbooks/cohen2002_*.pdf` §7.2). Its Fig. 7.9 shows Maple, Mathematica and
MuPAD disagreeing, so each rule names the column it reproduces, and those rows are unit tests
(§7.2):

- **Special values.** An argument `r·π`, `r` rational, is reduced by the head's period and
  symmetries to `[0, π/4]` — Cohen's item 3 and the MPL column's `Sin[15π/16] → Sin[π/16]`, taken
  one step further by the cofunction, as WL 15.0.1 does: `Sin[3π/8] → Cos[π/8]`,
  `Sin[5π/16] → Cos[3π/16]`. It is the next bullet's reduction with nothing beside the π term. For
  denominators 1, 2, 3, 4 and 6 a table then gives the value. Outputs are ASAEs, one spelling per
  value: `Sin[π/3] → (1/2)·3^(1/2)`, `Sin[π/4] → 2^(-1/2)`, `Tan[π/6] → 3^(-1/2)`. Poles
  (`Tan[π/2]`, `Cot[0]`, `Sec[π/2]`, `Csc[0]`) are `Left Pole`. The hyperbolic heads have only
  their values at 0, with `Coth[0]` and `Csch[0]` poles. WL also evaluates denominators 5, 10
  and 12 (`Sin[π/12]`, `Cos[π/5]`), though not 8 or 16: `Sin[π/8]` stays as it is in WL 15.0.1
  (through the Wolfram Cloud MCP). They are not in the table, and §7.5 lists this as a
  divergence, for two reasons. Some values are nested radicals (`Sin[π/5] = (5/8 - 5^(1/2)/8)^(1/2)`),
  which §4.15 does not normalize at all. Others are flat but outside §4.15's
  canonical class: `Sin[π/12] = (6^(1/2) - 2^(1/2))/4` has a radicand with two prime factors
  (D24), so the inverse tables could not rely on its spelling. `Cos[π/5] = (1 + 5^(1/2))/4` is
  flat and canonical, and could join the table; it is left out so that a denominator is in or
  out as a whole, not value by value.
- **Parity.** When the argument's **first operand in ◁ order has a negative coefficient**, odd
  heads (`Sin`, `Tan`, `Cot`, `Csc`, their hyperbolic counterparts, `ArcSin`, `ArcTan`, `ArcCot`,
  `ArcCsc`, `ArcSinh`, `ArcTanh`, `ArcCoth`, `ArcCsch`) pull the sign out and even ones (`Cos`,
  `Sec`, `Cosh`, `Sech`) drop it. This reproduces the Mathematica column: `Sin[-x] → -Sin[x]`,
  `Sin[x-1] → -Sin[1-x]`, and `Sin[1-x]` is left alone, since ◁ puts the constant first. `ArcCos`, `ArcSec`, `ArcCosh` and `ArcSech` have no parity
  and are left alone.
- **Periodicity with a symbolic remainder.** In an argument `x + r·π`, write `r = k/2 + s` with `k`
  an integer and `|s| ≤ 1/4`, taking the even `k` when `|s| = 1/4`. The `k·π/2` is removed by
  Cohen's item 4, which swaps the head for its cofunction when `k` is odd and sets the sign:
  `Sin[x + π/2] → Cos[x]`, `Cos[x + 2π] → Cos[x]`, `Tan[x + π] → Tan[x]`. What is left is
  `s·π`, and it stays: `Sin[x + 2π/3] → Cos[x + π/6]`, `Sin[x + 7π/3] → Cos[x - π/6]`, which
  parity then turns into `Cos[π/6 - x]`, since ◁ puts the π term first. Each step is an identity
  over ℂ, and the range is closed under negation, so parity cannot push `s` back out. **This is
  WL's rule, not Cohen's Mathematica column** (D39, answered): Fig. 7.9's 2002 Mathematica leaves
  `Sin[x + 2π/3]` alone and its MPL column gives `Cos[x + π/6]`, which is item 3 applied to sums;
  WL 15.0.1 gives that and goes on to the first octant. The rule was read off WL 15.0.1's answers
  for `Sin`, `Cos` and `Tan` of `x + kπ/12`, `k = 1 … 12`, and a dozen more (through the Wolfram
  Cloud MCP), which are unit tests. It also buys a canonical form the earlier rule lacked:
  `Sin[x + 2π/3]` and `Cos[x + π/6]` were two spellings of one value, and like terms in them did
  not collect. One difference of spelling is left: parity looks at the first operand in ◁ order,
  so beside a symbol that sorts before `Pi`, such as `A`, a negative `s` stays
  (`Sin[A - π/6]`).
- **No function transformations** (Cohen's item 5). `Sin[x]/Cos[x]` stays; it does not become
  `Tan[x]` as in WL. That transformation is the inverse of `Trig_substitute`, so with it in
  automatic simplification `Simplify` could never see a `Tan` as a quotient. Cohen's footnote 9,
  on his description of Fig. 7.10, says his Mathematica implementation omits `Trig_substitute` for
  this reason, and his appraisal of `Simplify_trig` reports that it then fails Example 7.18's
  difference. A known divergence from WL, recorded as D16.
- **Inverses.** `Sin[ArcSin[x]] → x`, and likewise for the other five. The inverse tables are the
  forward tables read backwards onto the principal ranges, and they recognize an argument only in
  the spelling the forward table emits: `ArcSin[2^(-1/2)] → π/4`. Automatic simplification alone
  leaves `(1/2)·2^(1/2)` a different expression from `2^(-1/2)`; §4.15's radical normalization
  makes the two one spelling for prime radicands, and the tables rely on that and on nothing
  stronger, since pretending to a canonical form that does not exist is how a table becomes
  wrong. `ArcSin[Sin[x]] → x` is not a rule: it is false off the principal branch. `ArcSec[0]` and
  `ArcCsc[0]` are poles, `Left Pole`, as WL 15.0.1 gives `ComplexInfinity` for both: they are
  `ArcCos[1/x]` and `ArcSin[1/x]` at `x = 0`. The table above did not have them; the track's unit
  tests, which compare 270 inputs with WL 15.0.1's answers, found them.
- **Inverse hyperbolic functions.** `Sinh[ArcSinh[x]] → x`, and likewise for the other five;
  `ArcSinh[Sinh[x]]` stays, for the reason `ArcSin[Sin[x]]` does. The special values are the real
  ones: `ArcSinh[0]`, `ArcTanh[0]`, `ArcCosh[1]` and `ArcSech[1]` are 0. At a real singularity
  the answer is WL's: `ArcTanh[1]`, `ArcCoth[1]` and `ArcSech[0]` are `Infinity`, parity makes
  `ArcTanh[-1]` and `ArcCoth[-1]` `-Infinity`, and `ArcCsch[0]`, which has no one direction, is
  `Left Pole`. `ArcTanh[1]` is a value, `Right Infinity`, not a cause in `Undefined`, so §4.15's
  infinity pass works on it. The values WL writes with `I` stay unevaluated until there are complex
  numbers (D20): `ArcCosh` at `-1`, `±1/2` and 0 (`ArcCosh[0]` is `I π/2`), `ArcSech` at `-1` and
  `±2`, `ArcCoth[0]`, and the values at imaginary arguments, such as `ArcSinh[I/2]`.
- **Exponential and logarithm.** `E^(c·Log[z]) → z^c` for numeric `c`: the principal `z^c` is
  *defined* as `E^(c·Log[z])`, so this is an identity. `Log[1] → 0`; `Log[E^r] → r` for rational
  `r`, with `Log[E] → 1` the case `r = 1`; `Log[0]` is `Left LogOfZero`. `Log[E^x]` for symbolic
  `x` is left alone. `Log[p/q] → -Log[q/p]` for `0 < p < q`, and `(1/n)^e → n^(-e)` for an integer
  `n > 1` and a non-numeric `e`, a sum negated term by term, both as WL 15.0.1 writes them
  (`Log[1/2]` is `-Log[2]`, `(1/3)^(-a - b)` is `3^(a + b)`; `Log[3/2]` and `(2/3)^x` stay). Without
  them `Log[1/2] + Log[2]` was not 0 and `2^x (1/2)^x` not 1, and the tier-1 rule for `F^v G^w`
  (§6.5) divided by the first, which the zero test could not decide. WL's `Log[-r] → I π + Log[r]`
  waits on complex numbers. **The two-argument form** is a definition, as in WL, which rewrites it on
  evaluation (`wolfram/HoldPattern/BasicExamples/3`): `Log[b, z] → Log[z]/Log[b]`, except that
  `Log[b, b^r] → r` for rational `r` where that is an identity. Every power of a positive radical
  qualifies: `b` and `z` positive rationals times positive integers to rational powers, whose
  exponent vectors over a coprime basis of their integers are proportional (`Log[10, 1000] → 3`,
  `Log[1/2, 1/8] → 3`, `Log[Sqrt[2], 1/2] → -2`, as in WL 15.0.1). WL 15.0.1 reduces a radical
  case only where `Log[z]` and `Log[b]` cancel after its one-argument rules, leaving
  `Log[2, Sqrt[8]]` as `Log[2 Sqrt[2]]/Log[2]` and `Log[Sqrt[2], 8]` as `2 Log[8]/Log[2]`; ours
  gives `3/2` and `6`, equal values in a simpler form, so that which pairs reduce does not depend
  on spelling. Only an integer base above 1 and an integer or unit-fraction `z` had qualified,
  which left `Log[1/2, 1/8]` a quotient beside `Log[4, 8] → 3/2` (regression case 0088). A power
  written as `b^r` with `b` symbolic qualifies only for `Pi` or `E` (`Log[Pi, Sqrt[Pi]] → 1/2`),
  or for `-1 < r ≤ 1`, because `Log[b^r] = r·Log[b]` needs `r·Arg[b]`
  in `(-π, π]`: `Log[x, x^2]` stays a quotient, being 0, not 2, at `x = -1`. Base 1 divides by
  `Log[1] = 0`, so `Log[1, z]` is `Left ZeroDenominator` and `Log[1, 1]` `Left ZeroOverZero`,
  which §4.7 maps to `Power::infy` and `Power::indet`; WL 15.0.1 gives the same results, but its
  message for `Log[1, 1]` is `Divide::indet`. `Log[b, 0]` is `-∞/Log[b]`, whose direction is
  `Log[b]`'s sign: `Left LogOfZero` for a base known above 1 (a rational, `Pi`, `E`, or a positive
  radical whose factors all have positive exponents, such as `Sqrt[2]`), `Infinity` for one known in
  `(0, 1)` (a rational, or a positive radical whose factors all have negative exponents), and left
  alone otherwise, where WL 15.0.1 gives `Log[x, 0]` as
  `-∞/Log[x]`; reading every base's `Log[0]` as `LogOfZero` had made `Log[1/2, 0]` `-∞`
  (regression case 0085). Base 0 is left alone until §4.15's infinity pass
  exists, where WL gives `Log[0, 0]` as `Indeterminate`. Added with the track, from the corpus.

**Every rule is an identity over ℂ.** The kernel works in ℂ, as WL does, so a transformation that
holds only for real arguments is applied neither automatically nor by any builtin in §4.12.
Excluded by this, each right for reals and wrong for some complex input: `Log[E^x] → x`; the log
expansions and contractions of Cohen's §7.1 and §7.2 exercises (`Log[a·b] → Log[a] + Log[b]` and
kin); `(E^x)^w → E^(w·x)` for non-integer `w`, where Cohen's footnote to (7.4) gives the
counterexample; and anything `PowerExpand`-shaped. Admitting them needs a way to say "`x` is real"
(D18). Everything in §4.12 — addition, multiple-angle and power-reduction formulas — is a
polynomial identity in `E^(iθ)` and qualifies.

**Termination.** Each rule produces a value, strictly removes the π term from an argument, moves
the π coefficient into its reduced range (`[0, 1/4]` for a constant argument, `|s| ≤ 1/4`
otherwise), or makes the argument's leading coefficient non-negative. Periodicity can
hand parity a negative argument (`Sin[π - x] → -Sin[-x]`, then `Sin[x]`), so the measure is
lexicographic. First comes the number of π terms, which periodicity decreases and no rule
increases. Second is whether `r` is out of range, which the reductions clear and parity leaves
clear. Last is whether the leading coefficient is negative, which parity clears without touching
the first two. So `simplifyE` is total, and "no elementary rule fires on its own
output" is a property test (§7.3).

**Poles and `Log[0]`** are two more causes in §4.6's `Undefined`, `Pole` and `LogOfZero`; §4.7
says what each becomes.

**Derivatives** are `Derivative[1]` subvalues (§4.9), installed by `Cassini.Builtins.Elementary`
alongside each head's downvalues, so one module holds everything the system knows about a function:

| f | f′ | f | f′ | f | f′ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Sin` | `Cos[#]&` | `Sinh` | `Cosh[#]&` | `ArcSin` | `1/Sqrt[1-#^2]&` |
| `Cos` | `-Sin[#]&` | `Cosh` | `Sinh[#]&` | `ArcCos` | `-1/Sqrt[1-#^2]&` |
| `Tan` | `Sec[#]^2&` | `Tanh` | `Sech[#]^2&` | `ArcTan` | `1/(1+#^2)&` |
| `Cot` | `-Csc[#]^2&` | `Coth` | `-Csch[#]^2&` | `ArcCot` | `-1/(1+#^2)&` |
| `Sec` | `Sec[#] Tan[#]&` | `Sech` | `-Sech[#] Tanh[#]&` | `ArcSec` | `1/(#^2 Sqrt[1-#^-2])&` |
| `Csc` | `-Cot[#] Csc[#]&` | `Csch` | `-Coth[#] Csch[#]&` | `ArcCsc` | `-1/(#^2 Sqrt[1-#^-2])&` |
| `ArcSinh` | `1/Sqrt[1+#^2]&` | `ArcTanh` | `1/(1-#^2)&` | `ArcSech` | `-1/(# (1+#) Sqrt[(1-#)/(1+#)])&` |
| `ArcCosh` | `1/(Sqrt[#-1] Sqrt[#+1])&` | `ArcCoth` | `1/(1-#^2)&` | `ArcCsch` | `-1/(#^2 Sqrt[1+#^-2])&` |
| `Log` | `1/#&` | | | | |

`ArcCosh`'s and `ArcSech`'s are not `1/Sqrt[#^2-1]` and `-1/(# Sqrt[1-#^2])`: under principal
roots both have the wrong sign for `# < -1`. WL's forms, used here, are right there too.

`Exp` has no row. `D` of `E^u` is `Power`'s rule, `E^u·Log[E]·D[u]`, and is `E^u·D[u]` only because
`Log[E] → 1` fires — a dependency between two sections, stated so that a change to one does not
quietly break the other.

### 4.12 Trigonometric transformations and `Simplify`

Three builtins in `Cassini.Builtins.Simplify`, each a thin wrapper over one pure module:

| Builtin | Algorithm (`cohen2002_*.pdf`) | Output satisfies |
| :--- | :--- | :--- |
| `TrigExpand[e]` | `Expand_trig` (Fig. 7.3), then algebraic expansion | trig-expanded, below |
| `TrigReduce[e]` | `Contract_trig` (Figs. 7.6–7.8) | trig-contracted, below |
| `Simplify[e]` | `Simplify_trig` (Fig. 7.10) | numerator and denominator each trig-contracted |

```haskell
-- | Cassini.Simplify.Trig
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §7.1 (Expand_trig),
-- §7.2 (Contract_trig, Simplify_trig), §5.2 (Trig_substitute).
expandTrig       :: Expr -> Either Undefined Expr
contractTrig     :: Expr -> Either Undefined Expr
expandTrigRules  :: Expr -> Either Undefined (Expr, Expr)  -- (sin A, cos A), Fig. 7.3; exported for §8.4
trigSubstitute   :: Expr -> Either Undefined Expr  -- TRIGSUB-1..4 and their hyperbolic counterparts
simplifyTrig     :: Expr -> Either Undefined Expr
isTrigExpanded   :: Expr -> Bool
isTrigContracted :: Expr -> Bool
```

`Either`, because expansion or contraction can turn a denominator into 0
(`1/(Sin[2x] - 2 Sin[x] Cos[x])`), and Cohen's §7.1 Exercise 7 and §7.2 Exercise 8 have the
procedures return `Undefined` when it does; the builtins map it as §4.7 does. `trigSubstitute`
normalizes each node it rebuilds, so it can meet one too, and passes it on: falling back to its
input would hand the next procedure a `Tan` it has no rule for, and drop the message. Every intermediate expression is built with
`simplifyE` (§4.11), which is how Example 7.17's `Cos[x + π/6]` expands into terms whose `Cos[π/6]`
becomes a number mid-algorithm. **Expansion reads a sine's or cosine's argument as it is written**,
as WL 15.0.1's `TrigExpand` does (D51): the sum and multiple-angle formulas take the argument's
own sums, its integer multiples, and a number times a sum, which distributes (`Sin[(x + y)/2]`,
`Sin[2 (x + y)]`), and nothing inside the argument is expanded or walked. `Sin[x (y + z)]`,
`Sin[(1 + x)^7]` and `Sin[x + Sin[2 y]]`'s inner `Sin[2 y]` stay as written. Expanding inside first,
as §7.1 Exercise 8 reads, multiplies out: `Sin[(x + 1)^7]` becomes multiple angles of `21 x^5`,
`35 x^4` and the rest, and `Sinh[Cosh[7 Pi]]` multiple angles of `Cosh[Pi]`'s binomial
coefficients. Either has millions of terms, and both ran for minutes in `TrigExpand`, `Simplify`
and `Equal`. That reading is one function, `Cassini.Structure.angleTerms`, which gives the argument
as rational multiples of angles: expansion takes it, Definition 7.4's test reads it, and layer 3′'s
budget bounds an expansion's size by it (§5.6), so the three cannot disagree about which arguments
expand. It sits at L1 because `Cassini.Zero` may not import L4. Contraction still expands the arguments it rebuilds, so `Simplify` still sees
`Sin[(x + 1)^2]` and `Sin[x^2 + 2 x + 1]` as one. The builtins pass the procedures their evaluated argument as it
is: the evaluator's normal form is `simplifyE`'s (§4.11), so normalizing it again would only
rebuild it. `Expand_trig` runs bottom up and algebraically expands each node it rebuilds; the
operands below are expanded already, so the expansion takes them, and their operands, as they are
(`algebraicExpandFrom`) instead of walking them again. On a nested product that is the difference
between each level costing its own terms and costing every level below it too (§8.4).

**What a head holds stays held.** The procedures are pure and cannot read attributes, so on their
own they descend into every argument: `Expand[Hold[1 + 1]]` would be `Hold[2]`, where WL 15.0.1
leaves it, and leaves `Function[x, (1 + x)^2]` and `TrigExpand[Hold[Sin[a + b]]]` alone too. So the
builtins, `Expand` with them, run each procedure through `Cassini.Builtins.Held.outsideHeld`: every
argument a head's `HoldAll`, `HoldFirst`, `HoldRest` or `HoldAllComplete` holds is swapped for an
opaque `Cassini`Private`Held[k]`, equal arguments for the same `k`, and swapped back afterwards. The
procedure sees a held argument as an atom, as WL does (`Expand[(a + Hold[1 + 1])^2]` multiplies it
out), and each sum or product a placeholder sat in is sorted again, since the arguments and their
placeholders need not sort alike. Passing the attributes into the procedures instead would change
every signature above for the sake of the builtins.

**The normal forms, transcribed** from Definitions 7.4 and 7.11, each extended to the hyperbolic
pair as Cohen's §7.1 Exercise 9 and §7.2 Exercise 9 do:

| Form | Every … |
| :--- | :--- |
| trig-expanded (Def. 7.4, strengthened per §7.1 Exercise 8 outside the arguments, D51) | argument of a `Sin`, `Cos`, `Sinh` or `Cosh` is neither a sum, nor a product with an integer operand, nor a number times a sum; **and** every complete subexpression outside such an argument is in algebraic-expanded form. Inside one, anything goes |
| trig-contracted (Def. 7.11) | product has at most one circular operand (`Sin`, `Cos`) and at most one hyperbolic operand (`Sinh`, `Cosh`); power with a positive integer exponent has none of the four as its base; complete subexpression is in algebraic-expanded form |

Neither mentions `Tan` and the other seven: `TrigExpand` and `TrigReduce` apply `trigSubstitute`
first, so `TrigReduce[Tan[x]]` is `Sin[x]/Cos[x]`, and with no function transformations (§4.11) it
stays that way.

**The formulas Cohen leaves to exercises**, for `n` a positive integer. Negative `n` goes through
parity first (§7.1 Exercise 5). Each identity was checked numerically when this section was written,
and each is a unit test.

Addition, Cohen's (7.11)–(7.12), and the hyperbolic pair of §7.1 Exercise 9:

```
sin(θ+φ)  = sin θ cos φ + cos θ sin φ        sinh(θ+φ) = sinh θ cosh φ + cosh θ sinh φ
cos(θ+φ)  = cos θ cos φ − sin θ sin φ        cosh(θ+φ) = cosh θ cosh φ + sinh θ sinh φ
```

Multiple angle, Cohen's (7.20)–(7.21), and the hyperbolic pair from §7.1 Exercise 9's
`cosh(nθ) ± sinh(nθ) = (cosh θ ± sinh θ)ⁿ`:

```
cos(nθ)  = Σ_{j even} (−1)^(j/2)     C(n,j) cosⁿ⁻ʲθ sinʲθ
sin(nθ)  = Σ_{j odd}  (−1)^((j−1)/2) C(n,j) cosⁿ⁻ʲθ sinʲθ
cosh(nθ) = Σ_{j even}                C(n,j) coshⁿ⁻ʲθ sinhʲθ
sinh(nθ) = Σ_{j odd}                 C(n,j) coshⁿ⁻ʲθ sinhʲθ
```

Product to sum, Cohen's (7.30)–(7.32), and their hyperbolic counterparts:

```
sin θ sin φ = (cos(θ−φ) − cos(θ+φ))/2        sinh θ sinh φ = (cosh(θ+φ) − cosh(θ−φ))/2
cos θ cos φ = (cos(θ+φ) + cos(θ−φ))/2        cosh θ cosh φ = (cosh(θ+φ) + cosh(θ−φ))/2
sin θ cos φ = (sin(θ+φ) + sin(θ−φ))/2        sinh θ cosh φ = (sinh(θ+φ) + sinh(θ−φ))/2
```

Power reduction, sums over `j = 0 … n`. Cohen's (7.35)–(7.36) fold each sum at `n/2`, which gives
two cases per function; the unfolded form is one formula per parity, and §4.11's parity rule does
the folding on construction (`cos(−2θ) → cos(2θ)`, and the middle term's `cos(0) → 1`):

```
cosⁿθ  = 2⁻ⁿ Σ C(n,j) cos((n−2j)θ)
sinⁿθ  = (−1)^⌊n/2⌋ 2⁻ⁿ Σ (−1)ʲ C(n,j) cos((n−2j)θ)     n even
       = (−1)^⌊n/2⌋ 2⁻ⁿ Σ (−1)ʲ C(n,j) sin((n−2j)θ)     n odd
coshⁿθ = 2⁻ⁿ Σ C(n,j) cosh((n−2j)θ)
sinhⁿθ = 2⁻ⁿ Σ (−1)ʲ C(n,j) cosh((n−2j)θ)              n even
       = 2⁻ⁿ Σ (−1)ʲ C(n,j) sinh((n−2j)θ)              n odd
```

**Cohen's structure, kept:** `Expand_trig_rules` returns the pair `(sin A, cos A)`, as in
Fig. 7.3, and its hyperbolic twin returns `(sinh A, cosh A)`. Expanding a function of a sum of `n`
symbols then costs 2(n−1) rule applications instead of 2ⁿ⁻¹−1 (§7.1 Exercise 6); §8.4 gates it.
The contraction procedures use `Expand_main_op`, not a full `Algebraic_expand`, as Fig. 7.7 does,
to avoid the redundant recursion Cohen describes.

**The choice the hyperbolic extension forces, fixed here:** `Separate_sin_cos` (§4.2 Exercise 12)
splits a product's operands three ways, not two: circular factors, hyperbolic factors, the rest.
`Contract_trig_product` runs on each group separately, so nothing contracts `Sin[x] Sinh[y]`.

**`Simplify` is `Simplify_trig`, and it is not WL's `Simplify`.** Fig. 7.10: `trigSubstitute`,
`Rationalize_expression`, then expand and contract the numerator and denominator separately. A
denominator that contracts to 0 is `Left ZeroDenominator`, or `Left ZeroOverZero` if the
numerator contracted to 0 as well. Cohen's line 7 returns `Undefined` without looking at the
numerator, and the split is ours, so that §4.7 can map each as `1/0` and `0/0` are mapped. Like
`Expand`, and like WL 15.0.1's, `Simplify` threads over a list without being `Listable`:
`Rationalize_expression` stops at a `List`, so `Simplify[{(1 - Cos[x]^2)/Sin[x]^2}]` would
otherwise not be `{1}` (regression case 0086). `TrigExpand` and `TrigReduce` thread the same way,
through the same `Cassini.Builtins.Held.overList`, and are not `Listable` either: all four are
only `Protected` in WL 15.0.1 (regression case 0089). One mechanism matters because WL threads
all four over equations, inequalities and logic heads too (D50, answered with the control-flow
track: `overList` threads over `List`, `Equal`, `Unequal`, the four orderings, `Rule`, `And`, `Or`
and `Not`, so `Expand[(1 + x)^2 == a]` is `1 + 2 x + x^2 == a`). Cohen's appraisal is the specification of its limits, stated here
so that they are read as the contract and not reported as bugs. It proves identities well when asked
about a difference — Example 7.18's left side minus `Tan[4x]` gives 0 — but leaves a larger form
than necessary otherwise: the same left side alone is unchanged. And it cannot see that two
differently spelled arguments are equal, so `Sin[(x+1)/(x+2)]^2 + Cos[(1+1/x)/(1+2/x)]^2` is not 1.
WL's `Simplify` searches over transformations scored by a complexity measure; with one strategy
there is nothing to search. The name is bound anyway, because it is the one users type; D17 records
when that changes.

Two departures from Fig. 7.10, both small. A denominator that contracts to a number is distributed
over the numerator: rationalization gives the numerator integer coefficients, and a number does
not distribute over a sum on its own (D29), so `n/16` would otherwise stay `(1/16)·(16a + 16b)`
where WL gives `a + b` (`wolfram/Cos/PropertiesAndRelations/2`). And `Expand_trig_rules` recurses
on the list of a sum's terms, not on the sum `A − Operand(A, 1)` of Cohen's line 3, which builds
the rest of the sum at every level and makes the construction quadratic in the number of terms;
the pairs are the same.

**`Simplify`'s cost is the contract too.** It grows steeply with the degree of the rationalized
numerator in sines and cosines, since expansion multiplies out every multiple angle and
contraction then works through each term: `Rationalize_sum` takes no least common multiple, so
each quotient's denominator multiplies every other term. On one developer machine, a product of
four functions of arguments like `x - y - π/6` takes about 0.4 s, and with a fifth,
`Sinh[-3x - y + π/6]`, 6 s, about a million node constructions. A slow `Simplify` on such an input
is the algorithm working, not a regression; §7.3's law for it draws from a generator with a degree
budget for that reason.

**The support it needs, and where it lives.** `Contract_trig` and `Simplify_trig` call
`Algebraic_expand`, `Expand_main_op`, `Rationalize_expression`, `Numerator` and `Denominator`
(`references/papers/textbooks/cohen2002_*.pdf` §6.4–6.5). They are pure procedures on ASAEs that
need no polynomial substrate, so they are Stage 1, in `Cassini.Simplify.Rational`; the `Expand`
builtin (§2.2) is `algebraicExpand`. They build every intermediate with `simplifyE`, not `simplify`,
which is why `.Rational` imports `.Elementary` (§2.6). `Contract_trig` expands through them
(`Expand_main_op`, Fig. 7.7 lines 1, 13 and 15), so with plain `simplify` an expansion of
`2·(2^(-1/2)·Cos[x] + …)` would build `2·2^(-1/2)·Cos[x]`, which never meets the evaluator's
`2^(1/2)·Cos[x]`, and a difference that is zero would not contract to 0. `Together` is not among them: it cancels common factors, which
needs §5.4's GCD.

**`Expand[e, patt]`, `ExpandAll` and `Collect`** are built on the same procedure, `Collect` in a
module of its own, `Cassini.Simplify.Collect`, since its rules are WL's and not Cohen's.
Cohen states none of them, so their forms are WL 15.0.1's, read off its answers on 2026-12-18 and
pinned in `test/Test/Cassini/PolynomialWL.hs`:

- **Expansion with respect to a pattern** (`algebraicExpandIn`) is `Algebraic_expand` with an
  opacity predicate: a part free of everything the pattern matches is returned as it is and is
  never distributed over. A sum that is not free is distributed whole, its free terms included.
  So `Expand[(a + b) (c + x), x]` is `(a + b) c + (a + b) x`, but `Expand[(x + a + b)^2, x]` is
  fully expanded, and `Expand[(x + (a + b)^2)^2, x]` keeps `(a + b)^4`. A free sum is one factor
  until the whole product is expanded, so `Expand[(a + b) (1 + x) z, x]` is
  `(a + b) z + (a + b) x z` (regression 0211). "Free" is structural
  (`freeOf`), so `Expand[(1 + x)^2, x^2]` leaves the square alone, as WL does; but a sum or product
  is found in a longer one, so `Expand[(a + b) (c + x y z), x y]` distributes (regression 0196).
  An empty list, nested or not, leaves nothing alone, so `Expand[e, {}]` is `Expand[e]`
  (regression 0201). A pattern with blanks stands for the subexpressions it matches in the input,
  found by the matcher before the pure procedure runs, and the call is repeated on its result until
  that is settled: `_Plus` matches the `1 + 2 x + x^2` that `(1 + x)^2` became, so
  `Expand[(1 + x)^2 (1 + y)^2, _Plus]` is fully expanded, as in WL (regression 0212). The test reads a part with its held arguments put back, so `Hold[x]` is
  found, and is not free of `x` (regression 0183).
- **Fractional powers** (`expandRootsIn`). `Expand` and `ExpandAll` go past Cohen's procedure, whose
  result can fail to be expanded where an exponent is a fraction (his (6.43)). A sum to a fraction
  above 1 gives up its integer part, so `Expand[(1 + x)^(3/2)]` is
  `Sqrt[1 + x] + x Sqrt[1 + x]`, and a sum that two roots multiply into is expanded again. A power
  of a sum, and a product with either, are split as a sum is (regression 0203). `Collect` goes past
  it too, but only for a sum whose powers in the expansion are not all powers of an improper one,
  which is WL 15.0.1's rule, read off its answers on 2026-12-23: `(1 + x)^(3/2)` stays a coefficient,
  in `(1 + x)^(3/2) (a + x)` too, and splits beside `Sqrt[1 + x]` (regressions 0202 and 0213). It was
  wherever Cohen's procedure changed something, which split the root in that product. The trigonometric procedures and the zero test keep `algebraicExpand`
  (regression 0189).
- **`ExpandAll`** (`expandAll`) rebuilds bottom up through `nodeE`, heads, function arguments and
  exponents included, and expands each node it rebuilds with its operands known to be expanded,
  as `Expand_trig` does. Unlike `Expand`, it expands denominators. A power to a negative integer
  `-n` is expanded as `1/b^n`. A product is written as Cohen's `Numerator` over his `Denominator`
  (Definition 6.48), the rational's denominator included, and its expanded numerator is
  distributed over the expanded denominator. The denominator takes a symbolic exponent's negative
  terms too, which Cohen's does not: `ExpandAll[E^(a - x)/(1 + z)]` is `E^a/(E^x + E^x z)`
  (regression 0186). A denominator that expands to no sum is left where it was, so
  `ExpandAll[E^(-x - y) z]` is unchanged (regression 0194). So `ExpandAll[1/(2 (1 + x))]` is `1/(2 + 2 x)`, and
  `ExpandAll[(1 + x)^2/(y (1 + y))]` has three terms over `y + y^2`. A lone negative rational power stays:
  `ExpandAll[(1 + x)^(-3/2)]` is unchanged. An exponent that expanding makes is expanded too:
  `(x^((1 + n)/2))^3` is `x^(3/2 (1 + n))` to automatic simplification, which distributes only over an
  exponent that is itself a sum (§4.6), and `x^(3/2 + 3/2 n)` in the answer (regression 0226 has the
  whole-sum case). `Expand` and `Collect` do the same, but only to a power the input does not have
  (`distributeNew`, regression 0231): `Expand[x^(2 (1 + n)) y]` is its input. Held arguments stay out of reach, through
  `outsideHeld`, as for `Expand`.
- **`Collect[e, {f₁, f₂, …}, h]`** (`collect`) groups by the first form and collects each
  coefficient by the rest. `h` is applied to the coefficients the last form leaves, including
  `x^0`'s; with an empty list of forms, the input is returned as it is, without `h`, but a number,
  which is no form, gives `h` of it (regression 0209). A form `x^k` divides
  the exponents by `k`, so `x^3` is a group of its own under `x^2`. A product form groups a term
  only when every base has exactly the form's exponent; a number in it is one more base, so `2 x` groups `2 x y` and not
  `x` (regression 0188), but the 2 of `2 a` is no power of the form `Sqrt[2]` (regression 0204). A product form gets a symbol in
  the same way as a sum, below, before anything is expanded, so `(x y + z)^2` has `x^2 y^2` as a
  group of its own by `x y` (regression 0208); it is not looked for under a root. A form that is
  a sum to an integer power is one base, found in a longer sum too, as WL finds it: `standIn` puts a
  symbol for it in the expression and in the other forms before any grouping, and the answer's
  coefficients get the sum back before `h` (regression 0207). It was one opaque base found only
  whole until 2026-12-21, which left `a (x + y + z) + b (x + y)` uncollected by `x + y` though
  `Expand`'s second argument found the sum there. The replacement goes as `ReplaceAll` does, so a sum
  with all the form's terms is searched no deeper, and `2 x + 2 y + z` has no `x + y`; it enters
  powers and exponents but no function's arguments and nothing under a root, so by `x + y`,
  `Sqrt[x + y]` is a coefficient and `1/Sqrt[x + y + z]` stops nothing (regression 0214). The base of any root form is kept as
  written, so `{x y, Sqrt[x y]}` finds both (regression 0218). A root of a sum, `Sqrt[x + y]`, is
  found only as a fractional power of just that sum, and has rules of its own (`groupedByRoot`,
  regression 0219). An expression with no such power outside functions, or a factor of a product
  without one, is a coefficient as it is, so by `Sqrt[1 + x]`, `a (1 + x) + b (1 + x)` is whole; any
  other is expanded, over every sum in it. A fractional power gives its whole part to the
  coefficient, so `a (1 + x)^(3/2)` is `Sqrt[1 + x]` times `a + a x`, and `a/Sqrt[1 + x]` is
  `Sqrt[1 + x]` times `a/(1 + x)`, unless the numerators of all the sum's fractional exponents and
  the form's have a common factor: by `(1 + x)^(2/3)`, `(1 + x)^(4/3)` is a group. Until 2026-12-24
  whole powers of the sum counted as powers of the root, which this section wrongly gave as WL's
  rule. Only a
  numeric exponent counts, an integer in a sum included, so `x^(1 + n)` is `x` times `x^n`: `x^n`, `Sin[x]` and `Sqrt[1 + x]` are coefficients. A form that is
  itself a symbolic power counts the rational multiples of its exponent, so `E^(2 x)` is `E^x`'s
  second power (regression 0185), and `E^(x + y)` is `E^x` times `E^y` (regression 0192); one whose
  exponent is a sum counts only itself, so `E^(2 x + 2 y)` is a coefficient of `E^(x + y)`
  (regression 0195). A power to a symbolic exponent that is another of the forms is found as that
  form, not split: by `{x, x^(1 + n)}`, `x^(1 + n)` is not `x` times `x^n` (regression 0233). A group
  whose terms cancel is left out, `h` and all (regression 0190). A power a pattern matches stands
  for its base, so `_^2` groups by `x` where it matches `x^2` (regression 0191), and a product it
  matches is a product form (regression 0198). WL takes a product or sum form out of functions'
  arguments too, so a form with one there is dropped: by `_Times`, `a f[x y] + b f[x y]` has the
  form `x y` only. A lone base is dropped for any such form, a product or sum for an earlier one or
  one the same pattern matches (regression 0199). A sum is expanded
  with respect to the form's bases and its terms grouped, but for a term that is a power of the form
  times factors with the form in no more than a function's arguments: `(1 + f[x])^2` is a coefficient
  of `x` whole, while `(1 + E^f[x])^2` is expanded (regression 0217). A product is split into its free factors
  and the rest; only the rest is expanded and grouped, and the free factors multiply each group's
  coefficient. That is why `Collect[(a x + b x)/(c + d), x]` is `((a + b) x)/(c + d)`, while the
  same product inside a sum gives `a/(c + d) + b/(c + d)`. A term with a base in a denominator, at
  any level of the recursion, makes `Collect` return its input whole. In a denominator means under a negative numeric exponent and outside every
  function and symbolic exponent: `1/(1 + x)` and `1/Sqrt[1 + x]` stop it, while `1/f[x]`,
  `1/(1 + E^x)`, `E^-x` and `x^-n` are coefficients, as in WL (regression 0181).
  A factor of a product is free by the same measure: with the form in no more than a function or a
  symbolic exponent it is a coefficient whole, so `(1 + E^x)^2 x` has the coefficient `(1 + E^x)^2`
  by `x`, though a sum with that term is expanded (regression 0220). In the product that is
  collected a root of anything but the base hides the form too: `x (1 + Sqrt[1 + x])^2` has the
  coefficient `(1 + Sqrt[1 + x])^2` and `x/Sqrt[1 + x]` has `1/Sqrt[1 + x]`, though in a sum the one
  is expanded and the other stops the collection (regression 0232). An integer in a symbolic
  exponent counts as outside it, also where a number multiplies the sum: `x^(2 (1 + n))` is `x^2`
  times `x^(2 n)` (regression 0221). A sum to such a power gives up a positive integer, so
  `(1 + x)^(1 + n)` is `(1 + x)^n + x (1 + x)^n`, which `Expand` leaves, and a negative one is a
  denominator (regression 0222).
  WL groups factors before it multiplies them, so a power that only expanding makes is still found:
  `x^(1/2 + n)` is `Sqrt[x]` times `x^n` in the expansion of `(Sqrt[x] + x^n)^2`, though a coefficient
  where the input has it (regression 0223), and so is the square of `E^(a + b)` (regression 0224). Here
  the two are told apart by a symbol put for each such power the input has, outside functions, before
  anything is expanded (`standForPowers`), so `(Sqrt[x] + x^n)^2 + c x^(1/2 + n)` has both
  (regression 0229). Until 2026-12-25 one such power in the input, even in a function's argument, kept
  them all whole. The input's own are multiplied together apart from a term's other factors. A
  fraction in their exponents then gives up its whole part, unless the numerators of all the input's have
  a common factor: `c x^(3/2 + m) + d x^(1/2 + n)` has `x` times `c x^(1/2 + m)`, and
  `c x^(3/2 + n) + x` keeps `x^(3/2 + n)` (regression 0230). It is the rule of a sum's improper
  roots, above. A root of a sum that a pattern matches is a root form, not
  its base (regression 0225). By a root of a sum, a fraction in a symbolic exponent is a root too:
  `a (1 + x)^(1/2 + n)` is `Sqrt[1 + x]` times `a (1 + x)^n` (regression 0227).
  This is not `Exponent`'s rule (§6.5), and the two are not to be merged: for `x` plus `1/f[x]`,
  `1/(1 + E^x)` or `1/(c + x^n)` WL's `Exponent` stays unevaluated where its `Collect` collects,
  and for `x + 1/Sqrt[1 + x]` it answers where `Collect` stops.
  Nine departures are pinned in `PolynomialWL.hs`, one of them `ExpandAll`'s. WL distributes a free sum over a power with the
  form in its base or exponent, so by `x` the coefficient of `(p + q) E^x + w x` is `E^x p + E^x q`,
  where this gives `E^x (p + q)`. By `x` it keeps the `(1 + f[x])^2` of `(1 + f[x])^2 (1 + x)^2 + x`
  whole, where this expands it. By `x^n` it expands `(a + b) (1 + x)^2`, and by `x y` it expands
  `(1 + Sqrt[x y])^2`, where this keeps both; WL keeps some such sums, by a rule not yet found. By
  `{x + y, E^x}` it finds `E^x` in `E^(x + y)`, where `standIn` has put `x + y`'s symbol. By
  `{x + y, Sqrt[x + y]}` it expands the whole part of `a (x + y)^(3/2)` in `a (x + y)^(3/2) + b (x + y)`,
  where this gives `h[a (x + y)]`. By `x` it splits the `(1 + x)^(1 + n)` beside `(1 + x)^(3/2)`, where
  this keeps both. By `{y, x}` it takes `x` out of the `c x^(3/2 + m)` of
  `c x^(3/2 + m) + d y x^(1/2 + n) + y^2`, a coefficient by `y` that is a free product here. And
  `ExpandAll` by `_Plus` leaves an `x` in both parts of `(a x + b x)^(3/2)/(x^2 (a + x y)^2)`, where
  the repeated pass of regression 0212 cancels it.

Neither `Collect` nor `ExpandAll` is `Listable` in WL (both are `{Protected}`), and neither is here.
Each threads its first argument over lists, equations, inequalities, rules and logic heads, as
`Expand` does (D50), through `Cassini.Builtins.Held.overFirst`, which is `overList` for a builtin
with further arguments. Only a call with the right number of arguments before its options is
threaded, so `Collect[{a, b}]` is one `Collect::argbu` and stays as it is, as in WL (regression
0180). An option (`Modulus`, `Trig`) is not counted as an argument or taken for `Collect`'s form
(regression 0184), and leaves all three
unevaluated, as `Modulus` does elsewhere (D56); so does a list of options in the last place
(regression 0197) or in the form's (regression 0205), though an empty one there after `Collect`'s
form is no option and no head, and one after `Collect`'s head or `Expand`'s pattern is dropped
(regression 0210). A number a `Collect` pattern matches is no form.

**Exponential–trigonometric conversion is not here.** `TrigToExp` and `ExpToTrig` need `I` with
`I^2 → -1` and exact complex arithmetic, which `Number` does not have (§3.1); D19.

### 4.13 Pure functions, control flow and scoping

The language is more than algebra, and a missing control structure blocks the algebra: every
`Derivative` subvalue in §4.11 is a pure function, so `D`'s chain rule cannot produce an answer
until `Function` applies. `Cassini.Builtins.Control` owns this section.

**Sources.** `references/papers/wolfram-language/wolfram_ref_evaluation_of_expressions.html`
specifies `Function` with attributes (section "Attributes"), `If`/`Which`/`Switch`, `TrueQ` and
`&&` (section "Conditionals"), `Do`/`While`/`For`/`Nest`/`FixedPoint` and `Catch`/`Throw` ("Loops
and Control Structures"), and iterator evaluation ("Evaluation in Iteration Functions"). Scoping is
in `wolfram_ref_modularity_and_naming.html` — the chapter now holding "How Modules Work", "Blocks
and Local Values" and "Variables in Pure Functions and Rules" — and the exact rules are in the
reference pages' "Details": `wolfram_ref_module.html`, `_block.html`, `_with.html`,
`_function.html`, `_return.html`, `_throw.html`, `_catch.html` and `_break.html`, all in the same
directory. **The captured examples show inputs, not outputs** (the outputs are images), so a rule
below that rests only on what an example returns is marked as such.

**Pure functions.** `Function` has `HoldAll`. `Function[params, body][args]` and
`Function[body][args]` apply as a **built-in subvalue** on `Function` (step 13's `h[…][…]`), by
substituting into the held body: named parameters for `Function[{x, …}, …]` and for the
single-parameter `Function[x, …]`, and `#n`, `##n` and `#0` for slot form, which is also what
`Function[Null, body, attrs]` uses ("represents a function in which the parameters in body are given
using # etc.", `wolfram_ref_function.html`). `Function[Null, body]` is slot form too, with or without
the attributes: `Null` is never a parameter (WL 15.0.1; regression case 0075).
`Cassini.Structure.functionForm` is the one reading of these forms, which application, scoping,
the unfilled-slot check and `Derivative` share; while each had its own, application bound `Null` as a
parameter and `Derivative` dropped it. In slot form, arguments beyond the highest slot are
ignored, per the same page. Two
points the evaluator must get right:

- **Attributes of a compound head.** The source sets up "pure functions which behave as if they
  carry attributes" with `Function[vars, body, {attr₁, …}]`, e.g. `Listable`. So wherever §4.4
  consults "the attributes of `h`" (steps 4–9), a head of the form `Function[_, _, attrs]` supplies
  `attrs`, which may be one attribute or a list (`wolfram_ref_function.html`). Every other
  compound head supplies none. §4.4's `headAttributes` is where this lives.
- **Substitution respects scoping.** Substituting into a body passes through nested `Function`,
  `Module`, `With` and rule-delayed right-hand sides, and a bound variable of the inner construct
  that would capture a free symbol of the substituted value is renamed (`y` → `y$`). This is
  `Cassini.Structure.substitute` extended by one scoping-aware case, not a second substitution
  function.

**Substitution, as built at 1c.** It is a second function after all, `substituteFree`, because the
first must stay literal: `ReplaceAll` substitutes "without any renaming"
(`wolfram_ref_modularity_and_naming.html`), and its fast path is `substitute`. `substituteFree`
substitutes for symbols and, for slot form, slots, and knows the scoping constructs the page lists:
`Function`, `With`, `Module`, and `->`, `:>`, `=` and `:=`, whose local names are their pattern
names. It has two modes, per the page. **`Shielding`** is `Function` and `With`: a construct's own
names shield its inside, and every one of them is renamed to `x$` when the substitution changes
the inside, "more liberally than is strictly necessary". **`Literal`** is a rule's right-hand
side, which WL instantiates "effectively … using the /. operator": every occurrence is replaced,
the construct's own names included (so `mkfun[var_, body_] := Function[{var}, body]` works), and
only its other names are renamed. So `applySubst`, the matcher's instantiation, is
`substituteFree Literal`, and `Binding` moved down to `Cassini.Structure` with it. **Filling slots
renames nothing**: WL gives `Function[Function[v, f[#, v]]][x]` as `Function[v, f[x, v]]`, where
substituting a named parameter renames `v` (`wolfram/Slot/PossibleIssues/1`). `##n` fills up to one
past the last argument, where it is empty; beyond that it stays, with `Function::slots`
(`wolfram/SlotSequence/PossibleIssues/1`). The renaming examples on the page are unit tests, and
the `Control` row's capture law runs `Function[x, Function[y, b]][a][v]` against substituting both
at once.

**`CompoundExpression` arrived with 1c**, ahead of this track, because the parser's `;` needs it
and the corpora's inputs use it. It evaluates each argument but the last and returns the last
unevaluated, for the fixed point to evaluate once, so a message the last argument emits is emitted
once. The rest of this section is still the track's.

**Sequencing and conditionals.** `CompoundExpression` (`;`, `HoldAll`) evaluates its arguments in
order and returns the last. `If` (`HoldRest`) follows the source exactly: when the test is neither
`True` nor `False`, `If[test, t, f]` stays unevaluated and the four-argument `If[test, t, f, u]`
takes `u`. `Which` evaluates tests in turn; `Switch` matches its first argument against each form
with `matchOne` (§4.5.2). `If`, `Which` and `Switch` never treat an undecided test as `False`:
they stay unevaluated, or take `If`'s fourth argument. Constructs that must decide in order to
proceed treat anything but `True` as failure: `TrueQ` by definition (§4.14); `While` and `For`,
per the source ("As soon as the loop test fails to be True, While and For terminate",
`wolfram_ref_evaluation_of_expressions.html`, "Loops and Control Structures"); and the matcher's
`Condition` and `PatternTest` (§4.5), where only `True` admits a match.

**Scoping.**

- **`Module[{x, …}, body]`** renames each local to a fresh `x$n` and evaluates the renamed body —
  "Module creates a symbol with name xxx$nnn … The number nnn is the current value of
  $ModuleNumber", incremented "every time any module is used". Renaming skips occurrences that are
  "local variables in scoping constructs", and the new symbols carry `Temporary`.
  `n` is `$ModuleNumber`, a counter in `KernelState`, **not** the intern table's allocation
  counter (§3.2): under `runKernelPure` the names must be a function of the initial state, or the
  §7.3 determinism law fails and golden files record session history.
- **`With[{x = v, …}, body]`** substitutes the evaluated `v` into the held body before evaluating
  it — the same scoping-aware substitution as `Function`. `With[{x := v}, …]` "inserts the
  unevaluated form" of `v`, and `With[def₁, def₂, expr]` is `With[def₁, With[def₂, expr]]`
  (`wolfram_ref_with.html`).
- **`Block[{x, …}, body]`** is dynamic ("values assigned to x, y, … are cleared. When the execution
  of the block is finished, the original values of these symbols are restored"; initial values are
  evaluated before the clear): it saves each symbol's attributes and its
  own, down, up and sub values (§4.2's four kinds), but not its message text (§4.7) — clears them or sets the own-value, evaluates the
  body, and **restores on every exit**, including `Throw`, `Break` and `Abort[]`.
  Restoration uses the unwinding operations below; it is the one place state changes are undone.
  Clearing only own-values would be wrong: `Block[{f}, f[x_] := …; …]` must leave `f`'s old
  down-values in place afterwards, and the idiom `Block[{Print}, …]` works because the builtin's
  definitions are cleared too (`Print` is §4.7's). The page says "Block affects only the values of symbols, not their
  names", and does not say whether attributes are localized. They are: in WL 15.0.1
  `Block[{Plus}, Attributes[Plus]]` is `{}`, and an attribute set or cleared inside the block is
  undone on exit (through the Wolfram Cloud MCP). So the attributes are saved, cleared and restored
  with the values, and a regression case pins it.
- **Iterators** (`Table`, `Do`, `Sum`, `Product`) localize the iteration variable as `Block` does —
  the source: "the first step … is to make the value of i local. Next, the limit imax … is
  evaluated. The expression f is maintained in an unevaluated form, but is repeatedly evaluated".
  One parser for the iterator forms `{n}`, `{i, imax}`, `{i, imin, imax}`, `{i, imin, imax, di}` and
  `{i, list}`, shared by all four; `Sum` and `Product` fall back to §6.3 only when a bound is
  symbolic.
- **`Nest`, `NestList`, `Fold`, `FoldList`, `FixedPoint`** are ordinary downvalues over
  `evaluate`. `FixedPoint` compares with `SameQ` and is bounded by `$IterationLimit` (§4.3), so it
  cannot loop forever.

**Taking definitions back.** `Clear[s₁, …]` removes each symbol's own, down, up and sub values and
leaves its attributes and message text; `ClearAll[s₁, …]` removes those too. Both have `HoldAll`, return
`Null`, and skip a symbol they may not touch with a message while clearing the rest:
`Clear::wrsym` or `ClearAll::wrsym` for a `Protected` symbol, else `ClearAll::locked` for a
`Locked` one, and `Clear::ssym` for an argument that is not a symbol. These are WL 15.0.1's answers
(through the Wolfram Cloud MCP). They live in `Cassini.Builtins.Assign`, beside `Unset`. A string
argument is a name pattern in WL, which waits on D34, and `Remove` stays deferred (D41).

**Non-local exits need two operations on the `Kernel` effect** (§4.3). `Throw`, `Break`, `Continue`,
`Return` and `Abort[]` unwind to the nearest handler, and a handler must be able to observe an
unwind in order to restore state and rethrow:

```haskell
-- | Cassini.Eval.Kernel — added to 'Kernel'
  Unwind      :: Unwind -> Kernel m a                 -- ^ Throw, Break, Continue, Return, Abort[]
  CatchUnwind :: m a -> Kernel m (Either Unwind a)    -- ^ Catch, loops, Block's restore

data Unwind = UThrow !Expr !(Maybe Expr) !(Maybe Expr)  -- ^ value, tag, Throw's third argument
            | UBreak | UContinue
            | UReturn !Expr                                 -- ^ D23, answered below
            | UTerminated !Text !Int                        -- ^ a limit; §4.3, D30
            | UAbort !Abort
```

The interpreters discharge `Error Unwind` and return `Either Unwind a` (§4.3). `Catch` catches `UThrow`
(matching the tag against its form, re-evaluating the tag each time it is compared, per
`wolfram_ref_catch.html`; `Catch[expr, form, f]` returns `f[value, tag]`) and rethrows anything
else. The one-argument `Catch[expr]` catches only an untagged `Throw[value]`: "Throw[value, tag] is
caught only by Catch[expr, form], where tag matches form" (`wolfram_ref_throw.html`), so a tagged
throw passes it by; `Do`, `While`, `For` and `Until` catch `UBreak` and `UContinue` — the loops
`wolfram_ref_break.html` names ("Break[] exits the nearest enclosing Do, For, Until or While");
`Block` catches everything, restores, and rethrows. **Nothing handles `UAbort`.** Three things
observe it, each only to restore and rethrow: `Block`, the kernel's own depth and fuel bookkeeping
(below), and the top-level entry, which hands it on as `Left (UAbort _)`. So `Abort[]` still stops
evaluation (§4.7). `Break[]` makes its loop return `Null`. An uncaught `UThrow` reaching the top of
a REPL input becomes an unevaluated `Throw` with a message ("An error is generated and an
unevaluated Throw is returned"), or, for `Throw[value, tag, f]`, `f[value, tag]`; a stray `Break[]`
or `Continue[]` likewise. **"Unevaluated" is wrapped in `Hold`**: the result is
`Hold[Throw[value]]`, `Hold[Break[]]`, `Hold[Continue[]]`. A bare `Throw[value]` would be a trap
here, because evaluating it again — `%`, or `r = …; r` — raises `UThrow` again, far from where it
was thrown. `Hold` is what WL itself prints: `Throw[1]` at the top is `Hold[Throw[1]]` with
`Throw::nocatch` in WL 15.0.1 (through the Wolfram Cloud MCP; the captures do not show it), and a
regression case pins it. `Break[]` and `Continue[]` at the top were not checked. The conversion is in `Cassini.Eval`'s top-level entry, which wraps
the input's evaluation in `CatchUnwind` and so has an `Expr` to build; the interpreter only
reports what escaped. The message tags are not in the captures; `Throw::nocatch` is WL 15.0.1's.
`KernelState` changes made before an unwind persist: "no matter the order of effects, state updates
made within the `catchError` block before the error happens always persist" (effectful-core
2.6.1.0, `Effectful.Error.Static`; `Effectful.State.Static.Local` says the same of exceptions).
`Block` is the explicit exception. Both facts get regression cases.

**The kernel's own bookkeeping must survive a caught unwind.** Before §4.13, an unwind ended the
evaluation, so nothing after it read the recursion depth or the fuel budget. Now `Catch`, the loops
and rule application catch unwinds and carry on. So `Evaluate`'s depth count and `WithFuel`'s
budget restore (§4.3) are bracketed: each catches, restores and rethrows, as `Block` does, or else
the depth is held in `Reader` and changed with `local`. A decrement written after the inner call
would be skipped by every caught `Throw`, and a loop of them would push the depth up until
`$RecursionLimit` fired on a shallow computation. The brackets catch `UAbort` too: under
`runKernelIO` the state is the REPL session's `IORef`, so an `Abort[]` deep in a recursion would
otherwise leave the depth raised for the next input. §7.3 states it as a law.

**An interrupt becomes `UAbort` at a safe point, not by an asynchronous throw.** Under
`runKernelIO`, Ctrl-C arrives as an asynchronous exception, which `Error Unwind` never sees. If it
propagated as one, `Block` could not restore, and the REPL session's `IORef` would keep `Block`'s
cleared values. So the REPL's interrupt handler only sets a flag. `Evaluate`'s handler polls the
flag on entry and, if it is set, clears it and raises `UAbort` through the ordinary channel. An
interrupt is then an `Abort[]` at the next evaluation step, and every guarantee above covers it.
A long pure computation below the kernel, such as `factorInteger` or a Gröbner basis, never reaches
a poll. So a **second** Ctrl-C while the flag is still set is thrown asynchronously. The REPL
reports that it skipped `Block` restoration, and the session state is not guaranteed.
`runKernelPure` has no interrupts. **The polling arrives with the REPL (milestone 1c).** Script mode,
1a's only front end, installs no interrupt handler, and `Interrupt` exists as an `Abort` constructor
only.

**`Return` is a fourth unwind, `UReturn Expr`** (D23, answered). `wolfram_ref_return.html`:
"Return[expr] exits control structures within the definition of a function, and gives the value
expr for the whole function", and "Return exits only the innermost construct in which it is
invoked" — its example returns from a `Do` loop inside `g` "but not the function g". So `UReturn`
is caught by whichever is innermost of a loop (`Do`, `While`, `For`, `Until`, `Scan`, which then
yields the value) and a **user-rule application**, which then yields the value as the rule's
result. A user rule's application is a delimited computation only because §4.4 makes its rung
evaluate the right-hand side itself (steps 10 and 12); that is where the catch sits. A pure
function is applied by a built-in rung and does not catch `Return`, so `f[x_] := (Return[1]&[];
2)` gives `f[0]` as `1`, not `2`. Whether WL's `Function` catches `Return` is not on
the page; WL 15.0.1 gives `1` too (through the Wolfram Cloud MCP), and a regression case pins it.
What an uncaught `Return`
becomes at the top is not on the page. Here it is `Hold[Return[expr]]`, held for the same reason
as an uncaught `Throw`: in this design evaluating `Return[expr]` unwinds, so a bare one would fire
again when the result is reused. WL prints `Return[expr]` unheld (`Return[3]` at the top is
`Return[3]` in WL 15.0.1, through the Wolfram Cloud MCP), because its `Return` is a value that
constructs strip rather than an unwind. That is a divergence, and §7.5 lists it. The top-level
entry converts it like the other non-abort unwinds. The page's first "Possible Issues" example has
no captured output, so what `If` alone does with a `Return` inside a compound body is taken from
the prose; WL 15.0.1 agrees with the reading here (`f[x_] := (If[True, Return[1]]; 2)` gives `f[0]`
as `1`), and a regression case pins it.

**Built with the control-flow track** (§10): everything above, in `Cassini.Builtins.Control`, with
`Clear` and `ClearAll` in `.Assign`. Regression cases 0092–0097 and 0105–0108 pin the behaviours
taken from prose. The departures, each WL 15.0.1's answer through the Wolfram Cloud MCP unless it
says otherwise:

- **Results evaluated in a scope are settled** (§4.7): `Catch`'s value, like `Quiet`'s and
  `Check`'s, does not go round the fixed point again. The other constructs return their chosen
  branch or substituted body unevaluated, for the fixed point to evaluate once, as
  `CompoundExpression` does.
- **An iterator localizes its variable once per loop**, not once per value: `Block`'s save, clear
  and restore around the whole loop, and an own value set per step. The values are computed from
  `(imax - imin)/di` evaluated, so symbolic bounds a whole number of steps apart iterate
  (`Table[i, {i, x, x + 2}]`). `Table[expr, n]` takes a bare count, as WL's does; any other
  non-list iterator stays, with `Table::nliter` (`wolfram/Table/PossibleIssues/2`). An iterator to
  `Infinity` has an endless list of values, which only `Do` takes, to be ended by `Break[]` or
  `Return[v]` (`wolfram/Do/Scope/8`). A `Break[]` or `Return[v]` ends every level of a nested `Do`.
- **A scoping construct's malformed locals** leave it unevaluated, with `Module::lvset` for an
  assignment to something that is not a symbol and `Module::lvsym` otherwise (`With` and `Block`
  likewise).
- **`Clear` and `ClearAll`** take lists of symbols and names, as WL's do (`Clear[{x, "y"}]`); a name
  with a metacharacter is a string pattern and leaves the call (D34). `Protected` is checked before
  `Locked`: `ClearAll[List]` is `ClearAll::wrsym`. Built-in rules are not the session's to clear,
  and stay.
- **An assignment evaluates the head of its left-hand side** (§4.2, `Cassini.Builtins.Assign`),
  inside a `Condition` too, and its arguments unless the head holds them; a bare symbol is not
  evaluated. After `A = T`, `A[x_] = x^2` is a rule for `T`. 1a had left the head alone, a bug
  the Mathics3 corpus found (regression case 0106).
- `$ModuleNumber` is an own value in the symbol table, so it starts at 1 in every fresh kernel.
- `Sum` and `Product` take numeric iterators only, and leave anything else for §6.3; `FixedPoint`
  past `$IterationLimit` emits `$IterationLimit::itlim` and gives its last value.

### 4.14 Logic and comparison

`Cassini.Builtins.Logic`. The language's comparisons are three-valued, and a symbolic system must
leave undecided comparisons alone: "the condition x==y does not yield True or False unless x and y
have specific values" (`wolfram_ref_evaluation_of_expressions.html`, "Conditionals").

- **`Equal`** (`==`) is `True` when the arguments are identical. Arguments that are not
  numeric expressions are compared structurally first: two distinct strings, or two lists of
  different lengths, are `False`, and two lists of equal length are `Equal` elementwise, `True`
  only if every pair is and `False` if any pair is. Otherwise it asks `isZero` (§5.6)
  about their difference `d`: `Just True` gives `True`, and **`Nothing` leaves `lhs == rhs`
  unevaluated**. `Just False` gives `False` **only when `d` contains no free symbol**. Otherwise
  it too leaves the comparison unevaluated. The reason is that §5.6's `Just False` means "not
  identically zero", which layer 3 proves for `x - y` because `x` and `y` are free. That is not
  "unequal at the current values", and reading it as such would make `x == y` evaluate to `False`,
  against the source just quoted. This is where §5.6's refusal to collapse `Nothing` into
  `Just False` becomes visible: `Sqrt[2] == 1` stays unevaluated, because no exact layer can prove
  a difference involving `2^(1/2)` nonzero (§5.6 layer 3); WL answers `False` numerically, and here
  that waits on D15. `Unequal` is its negation under the same three values.
- **`Less`, `Greater`, `LessEqual`, `GreaterEqual`** decide exactly on rationals and stay
  unevaluated on anything else, including real constants such as `Pi` — deciding `Pi > 3` needs
  certified numerics (D9).
- **`SameQ`** (`===`) and `UnsameQ` are structural `==` on `Expr`: always `True` or `False`.
  **`TrueQ`** is `True` only for `True` — "unless expr is manifestly True, TrueQ[expr] effectively
  assumes that expr is False".
- **`And`, `Or`** have `HoldAll` and evaluate left to right, stopping at the first `False` (for
  `And`; the source: "evaluate until one of the exprᵢ is found to be False") or `True` (for `Or`).
  Arguments that evaluate to the identity element are dropped; if non-Boolean arguments remain, the
  result is `And`/`Or` of those. **`Not`** evaluates `True` and `False` and leaves anything else.
  No further Boolean simplification: normal forms for Boolean expressions are not in scope.

**Built with the control-flow track** (§10), in `Cassini.Builtins.Logic`, over `Cassini.Zero`'s
rational layer (§4.8), and stronger from milestone 2a with no change to the module: `isZero`'s
layers 3 and 3′ prove `(x + 1)^2 == x^2 + 2 x + 1` and `Sin[x]^2 + Cos[x]^2 == 1` `True`. **WL
15.0.1 does not**: its `Equal` leaves `(1 + x)^2 == 1 + 2 x + x^2` unevaluated until it is expanded
(`wolfram/Equal/Scope/SymbolicEqualities/2`), and decides only what evaluation already makes
identical. This design decides more, deliberately (D54); a `Just False` still leaves the comparison
alone, so the departure only ever turns an unevaluated equation into `True`, never a `False`. The
departures:

- `Equal` evaluates the difference under a `Quiet` of its own: the difference is the comparison's
  working, and `Infinity == -Infinity` must not report `Infinity::indet`. `Indeterminate` equals
  nothing, itself included: `Indeterminate == Indeterminate` stays, as in WL
  (`wolfram/Indeterminate/PossibleIssues/4`). A string and a number are unequal.
- A chain decides pairwise: `a == b == c` is `False` if one adjacent pair is, `True` if every one
  is; `1 < 2 < x` stays whole, where WL reduces it to `2 < x`, and `3 < 1 < x` is `False`, since
  a numeric adjacent pair fails.
- The orderings decide on `±Infinity` with the rationals: `Infinity > 5` is `True`.
- `And` and `Or` keep repeated arguments, as WL does (`And[z, y, y, x]`,
  `wolfram/And/Scope/4`), and `Not` leaves `Not[a == b]` and `Not[Not[a]]` alone: WL rewrites
  them, and they are §4.14's Boolean simplification, listed in the corpus.

### 4.15 Numbers beyond arithmetic

Three gaps that a user meets in the first minute: radicals, infinities, and the integer functions.
The integer algorithms are L0 — `Cassini.Number.Integer`, no `Expr` — and their `Expr`-level rules
are a pure L4 module, `Cassini.Simplify.Numeric`, attached to the builtins as §4.6 and §4.11 are.

**Radicals of rationals.** Cohen's SPOW-5 returns `v^w` unchanged when no earlier rule applies
(`references/papers/textbooks/cohen2003_*.pdf` §3.2), so `4^(1/2)` stays `4^(1/2)`. `Power`'s
downvalue therefore tries a radical rule after `simplifyPower`, as it tries `simplifyExpPower`
(§4.11). For a rational base and a non-integer rational exponent `a/b`:

1. **Sign:** a negative base `−n`, `n > 0` and `n ≠ 1`, becomes `(−1)^(a/b)·n^(a/b)` — an identity for the
   principal power, since `log(−n) = log n + iπ` for `n > 0`. The base `−1` is excluded. Only step
   3 applies to it, and step 1 would otherwise rewrite `(−1)^(a/b)` to itself times `1^(a/b)`
   without end. Bases between −1 and 0 are included: `(−1/2)^(1/2)` becomes `(−1)^(1/2)·(1/2)^(1/2)`,
   and step 2 then gives `(−1)^(1/2)·2^(−1/2)`, one spelling with its positive counterpart.
2. **Fraction:** `(p/q)^(a/b)` becomes `p^(a/b)·q^(−a/b)`, valid for positive rationals.
3. **Integer part of the exponent:** `n^(a/b)` with `|a| > b` becomes `n^k·n^(r/b)`, `k` and `r`
   from `a = k·b + r` with `k` truncated toward zero, so `r` keeps the sign of `a` and
   `0 < |r| < b`: `2^(3/2) → 2·2^(1/2)`, `2^(-3/2) → (1/2)·2^(-1/2)`. Truncation, not floor, is
   what keeps §4.11's `2^(-1/2)` a fixed point of step 6.
4. **Perfect powers:** a radicand `n = m^j`, `j > 1`, becomes `m^(j·a/b)`, which Cohen's SPOW and
   step 3 then settle: `4^(1/2) → 2`, `4^(1/3) → 2^(2/3)`. The integer root algorithm of
   `references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf` §9.5 is tried for each prime
   `j ≤ log₂ n`, and the first hit is taken. The maximal `j` is not searched for: the result is a
   new power, which evaluation re-enters: `64^(1/3)` takes `j = 2` to `8^(2/3)`, and step 4 again
   gives `2^2 = 4`, the fixed point a maximal `j = 6` would have reached in one step.
5. **Perfect-power factors:** `b`-th powers of primes below a bound `B` are pulled out by trial
   division (§19.2 of the same): `8^(1/2) → 2·2^(1/2)`.
6. **Coefficient merge** — in `Times`, not `Power`: Cohen's product merge never combines a rational
   coefficient with a power, because `1/2` is a number and not `2^(-1)`, so without this step
   `(1/2)·2^(1/2)` (what `Sqrt[2]/2` evaluates to) and `2^(-1/2)` (§4.11's `Sin[π/4]`) are both
   normal forms of one number. For each factor `p^e` with `p` a prime below `B` and `e` a
   non-integer rational, the coefficient's `p`-adic multiplicity `v` moves into the exponent and
   the total `v + e` is split again as in step 3: `(1/2)·2^(1/2) → 2^(-1/2)`,
   `(1/3)·3^(1/2) → 3^(-1/2)`, while `(1/2)·3^(1/2)` and `2·2^(1/2)` are already fixed points.
   This is WL's own convention, from memory rather than the corpus (`Sqrt[2]/2` evaluates to
   `1/Sqrt[2]`); an oracle case pins it.

**Built with the elementary-functions track** (§10), which needs them: steps 1–6, with `B = 1024`
(D24), and `integerRoot`, `isPerfectPower` and trial division in `Cassini.Number.Integer`. The
infinity pass and the integer builtins below were built with the control-flow track, as recorded at
the end of this section. One answer differs from WL
15.0.1, which keeps `Sqrt[2/3]` as `(2/3)^(1/2)` where step 2 gives `2^(1/2)·3^(-1/2)`. Step 2 is
kept for now, because the canonical form below depends on prime radicands; D49 holds the question,
and `oracle/cases/elementary.in` the input.

Each step is valid over ℂ for the principal branch, which §4.11 requires. The result is canonical
for radicals whose radicand is a prime below `B`, or a power of one: the total exponent of each
such prime is determined by the number, and steps 3, 4 and 6 spell it one way. It is **canonical
only relative to `B`** beyond that: a square factor of a prime above `B` stays inside the radical,
and a radicand with two or more distinct prime factors is neither split into primes nor merged with
the coefficient (`(1/2)·6^(1/2)` stays). Nor is `(−1)^(−1/2)` equated with `−(−1)^(1/2)`. So
two spellings of one number can survive and `isZero` layer 2 will not equate them. Full
factorization would close that at unbounded cost; the bound is a decision (D24). Cohen's product
merge does the rest — `2^(1/2)·2^(1/2)` has one base and merges to 2 — and nothing here combines
unlike bases (`2^(1/2)·3^(1/2)` stays). This is what gives §4.11's inverse tables their "one
spelling per value" for prime radicands: `ArcSin[Sqrt[2]/2]` evaluates its argument to
`2^(-1/2)` and reaches the table.

**Infinities and `Indeterminate`.** Sources: `wolfram_ref_numbers.html`, section "Indeterminate and
Infinite Results", and `wolfram_ref_directedinfinity.html`/`wolfram_ref_indeterminate.html`, all in
`references/papers/wolfram-language/`. §4.7 produces `ComplexInfinity`, `DirectedInfinity[-1]` and
`Indeterminate`, and to Cohen they are symbols — so without a rule `1 + ComplexInfinity` is a
well-formed ASAE sum. `Infinity` is `DirectedInfinity[1]` and `ComplexInfinity` is
`DirectedInfinity[]`; directions are `±1` until there are complex numbers (D20). `Plus`, `Times` and
`Power` run an infinity pass **before** Cohen's operators, implementing the extended-real and
Riemann-sphere tables. In the table `d` and `e` are directions, `±1`; `ComplexInfinity` is named
wherever a row covers it:

| Expression | Result |
| :--- | :--- |
| finite number `+` `DirectedInfinity[d]`; finite number `+` `ComplexInfinity` | `DirectedInfinity[d]`; `ComplexInfinity` |
| `DirectedInfinity[d] + DirectedInfinity[d]` | `DirectedInfinity[d]` |
| `DirectedInfinity[d] + DirectedInfinity[−d]`, `ComplexInfinity + ComplexInfinity`, `ComplexInfinity + DirectedInfinity[d]` | `Indeterminate`, `Infinity::indet` |
| nonzero number `c` `·` `DirectedInfinity[d]` | `DirectedInfinity[sign(c)·d]`; `ComplexInfinity` unchanged |
| `DirectedInfinity[d] · DirectedInfinity[e]` | `DirectedInfinity[d·e]`; `ComplexInfinity` if either is |
| `0 · DirectedInfinity[…]` | `Indeterminate`, `Infinity::indet` |
| `DirectedInfinity[…]^n`, integer `n > 0` | the product row, `n` times |
| `DirectedInfinity[1]^r`, `ComplexInfinity^r`, non-integer rational `r > 0` | `Infinity`; `ComplexInfinity`. `DirectedInfinity[-1]^r` is left unevaluated: its direction `(−1)^r` is not `±1` (D20) |
| `DirectedInfinity[…]^r`, rational `r < 0`; in particular `1/DirectedInfinity[…]` | `0` |
| `DirectedInfinity[…]^0` | `Indeterminate`, `Infinity::indet`. Without this row, Cohen's SINTPOW-2 would give `1` |
| `c^Infinity`, rational `c`: `c > 1`; `c < −1`; `|c| < 1`; `c = ±1` | `Infinity`; `ComplexInfinity`; `0`; `Indeterminate`, `Infinity::indet` |
| `c^(−Infinity)` | as `(1/c)^Infinity`; `0^(−Infinity)` is `ComplexInfinity` |
| `c^ComplexInfinity`, any rational `c`, `0` included | `Indeterminate`, `Infinity::indet`. Without the `0` case, `0^ComplexInfinity` would reach Cohen's SPOW-2, whose `Undefined` has no cause in §4.6 to map |
| `Infinity^Infinity`; `Infinity^(−Infinity)` | `ComplexInfinity`; `0`. Other infinite bases with infinite exponents are left unevaluated |
| `Indeterminate` as an argument of any `NumericFunction` head | `Indeterminate` |

In a product with non-numeric factors, the rows apply to the numbers and the infinities, and the
other factors stay (D25): `2·x·Infinity → x·Infinity`, while `0·x·Infinity` is `Indeterminate`.
Sums work the same way: the rows apply to the numeric and infinite terms, and every other term
stays. `2 + x + Infinity → x + Infinity`, and `x + Infinity - Infinity` is `Indeterminate`, since
the pass sees `Infinity` and `DirectedInfinity[-1]` whatever else is in the sum.

The table's rows follow the sources' prose ("If you try to find the difference between two infinite
quantities, you get an indeterminate result"; "A message is produced whenever an operation first
yields Indeterminate"). The captures' outputs are images, so the product, power and exponent rows
and every message tag were checked against WL 15.0.1, one input per row, through the Wolfram Cloud
MCP. Every row agrees, and WL goes further on the one row that leaves forms unevaluated
(`ComplexInfinity^Infinity` and `(-Infinity)^Infinity` are `ComplexInfinity` there). The run
corrected the `^0` row's tag: `Infinity^0` and `ComplexInfinity^0` emit
`Infinity::indet`, and `Power::indet` is `0^0`'s alone. Each row is a regression case when the
track lands (§10).

The last row is not the infinity pass's: it holds for every `NumericFunction` head
(`wolfram_ref_indeterminate.html`: "If Indeterminate appears in the argument of any function with
attribute NumericFunction, the result will be Indeterminate"), so it is one evaluator rule, keyed on
the attribute, not a case in each builtin: §4.4's `evalStepIndet`, after step 9 and before every
rule rung. `Sin[Indeterminate]` reaches it, not `Cassini.Simplify.Elementary`. **`Plus`, `Times`
and `Power` carry `NumericFunction`**, as in WL, and they must: without it `Indeterminate -
Indeterminate` reaches Cohen's sum merge and collects to 0, the very example
`wolfram_ref_numbers.html` gives of arithmetic laws that are "suspended in the case of
Indeterminate". `simplifyE` applies the same rule at every node, so it and the evaluator still
agree (§4.11).

**Only numbers are absorbed — a deliberate divergence from WL.** `x + Infinity` stays as it is. WL
absorbs symbols too (`wolfram_ref_directedinfinity.html`: "Finite or symbolic quantities are
absorbed", with `DirectedInfinity[z] + x` as the example). Here `x` may itself be infinite, and
absorbing it would be the kind of rule §4.8 forbids — one that quietly assumes something about
`x`. D25 records this. `compareCanonical` needs no change: the heads are symbols and `DirectedInfinity[…]` is a
function, both already ordered.

**What is not absorbed must be guarded.** Keeping `x + Infinity` as an ordinary term exposes it to
Cohen's identity transformations, which assume every term is finite: like-term collection sends
`y·(x + Infinity) - y·(x + Infinity)` to 0, the same-base merge sends `(x + Infinity)/(x + Infinity)`
to `(x + Infinity)^0`, and SINTPOW-2 sends that, and `(x·Infinity)^0`, to 1. Each is a finite
answer to an indeterminate form — the same quiet assumption D25 exists to refuse, made in the other
direction. So the pass also recognizes **infinity-bearing** expressions: `DirectedInfinity[…]`
itself, a sum with an infinity-bearing term, a product with an infinity-bearing factor, and a power
whose base is infinity-bearing and whose exponent is a positive rational. (An infinity inside a
function argument or an exponent does not count: `Sin[x + Infinity]` is not infinite.) Before
Cohen's operators run, it applies three more rows, each giving `Indeterminate`:

| Node | Guarded case | Result |
| :--- | :--- | :--- |
| `Plus` | two infinity-bearing terms with the same term part (Cohen's `Term`, what his sum merge compares) whose coefficients have opposite signs, a `DirectedInfinity[-1]` factor counting as a sign, as in `u - u` and `2u - u` | `Indeterminate`, `Infinity::indet` |
| `Times` | two factors with the same infinity-bearing base (Cohen's `Base`) whose exponents are rationals of opposite sign, as in `u·u^(-1)` | `Indeterminate`, `Infinity::indet` |
| `Power` | an infinity-bearing base with exponent 0 | `Indeterminate`, `Infinity::indet`, as the `^0` row above |

Like terms and like bases with coefficients or exponents of one sign merge as Cohen merges them:
`u + u → 2u` and `u·u → u^2` hold for an infinite `u`. One case is left alone rather than decided: an
infinity-bearing base under two exponents that are not both rationals (`u^x·u^(-x)`), whose merge
is sound or not according to the signs of values the kernel does not have. The pass hands Cohen's
operator the other factors and appends those two unmerged, in ◁ order, so the product is not an
ASAE; `isElementaryNormal` admits exactly this exception. The sources give the principle, not the
rows: "The usual laws of arithmetic simplification are suspended in the case of Indeterminate"
(`wolfram_ref_numbers.html`), and an infinite quantity is where they would fail first. §7.3 states
it as a property.

**Integer and rational functions** — `Cassini.Builtins.Integer`, evaluating on exact numbers and
leaving symbolic arguments alone:

| Builtin | Rule | Note |
| :--- | :--- | :--- |
| `Abs`, `Sign` | exact on rationals | symbolic arguments need assumptions (D18) |
| `Floor`, `Ceiling`, `Round` | exact on rationals | `Round` breaks ties to even |
| `Quotient`, `Mod` | `Quotient[m, n] = Floor[m/n]`; `Mod` has the sign of `n` | so `m = n·Quotient[m, n] + Mod[m, n]` always |
| `GCD`, `LCM` | integers | `PolynomialGCD` is §5.4's |
| `Binomial`, `Factorial` | non-negative integer arguments | `Factorial` is Cohen's `simplifyFactorial` (§4.6) |
| `Numerator`, `Denominator` | Cohen's `numerator`/`denominator` (§4.12) | on rationals and general expressions |
| `Max`, `Min` | `Flat`, `Orderless`; numeric arguments collapse to the extreme | symbolic arguments remain |
| `PrimeQ` | strong pseudoprimality test, fixed witnesses (vzGG §18.3) | deterministic, so `runKernelPure` stays a function. With the first 13 primes as witnesses it is a proof below ψ₁₃ = 3317044064679887385961981 ≈ 3.3·10²⁴, the least composite that passes them all (`references/papers/textbooks/sorenson_webster2017_*.pdf` Theorem 1.1). From ψ₁₃ on the witnesses are the 25 primes below 100, since the first 13 called ψ₁₃ itself prime (regression case 0254, 2026-12-28); a fixed witness set has constructible strong pseudoprimes, so `PrimeQ` there is "probable prime" |
| `FactorInteger` | trial division, then Pollard's rho with a fixed sequence of seeds (vzGG §19.2, §19.4) | `{{p, e}, …}` with every `p` prime (probable prime above `PrimeQ`'s bound). It factors completely, as WL's does, so its time is unbounded on hard inputs. A partial answer would break the contract. Interrupting it needs §4.13's second Ctrl-C |

`Cassini.Number.Integer` exports the algorithms (`integerRoot`, `trialFactor`, `isProbablePrime`,
`factorInteger`), each citing its section in the module header (§2.7). Randomized algorithms run
with fixed seeds throughout: the evaluator under test is a pure function (§4.3), and a
nondeterministic `FactorInteger` would make that false.

**Built with the control-flow track** (§10): the infinity pass in `Cassini.Simplify.Numeric`,
which `Plus`, `Times`, `Power` and `simplifyE` run first, and the table's builtins in
`Cassini.Builtins.Integer`. Every row of both tables is a regression case (0098–0100). The
departures:

- **Cancellation is looked for through numeric multiples of sums.** The `Plus` guard spreads a term
  `c·(t₁ + t₂ + …)` over its terms before comparing, so `x + Infinity - (x + Infinity)`, whose
  second term is `-1·(x + Infinity)` (D29 keeps it a product), is `Indeterminate`; the spreading is
  for finding the cancellation only, never the result. Two infinity-bearing terms with a
  `ComplexInfinity` in one term part are `Indeterminate` whatever their signs, since it has none.
- An `Undefined` cause, `InfinityIndeterminate`, carries the pass's answer to the builtin, which
  emits `Infinity::indet` with the node.
- **`DirectedInfinity` normalizes its direction**: a rational to its sign, and `0` or
  `Indeterminate` to `ComplexInfinity`.
- **The integer table grew where an identity needs no assumption.** `Abs` and `Sign` are exact on
  products of rationals, `Pi`, `E` and positive bases to rational powers, whose sign is known
  (`Abs[Sqrt[3]]` is `Sqrt[3]`), and use `Abs[Abs[z]] = Abs[z]`, `Abs[c·z] = |c|·Abs[z]` and their
  `Sign` counterparts, as WL 15.0.1 does (`Sign[-2 x]` is `-Sign[x]`). `Floor`, `Ceiling`,
  `Round`, `Abs` and `Sign` of `±Infinity` are as WL gives them. `Quotient[m, 0]` is
  `ComplexInfinity` with `Quotient::infy`, and `Quotient[0, 0]` and `Quotient[m, 0, d]` are
  `Indeterminate` with `Quotient::indet`. `GCD` and `LCM` combine their numeric arguments and leave
  the rest (`LCM[5, 6, c]` is `LCM[30, c]`). `Binomial[n, k]` with a symbolic `n` and a
  non-negative integer `k` is the product `n(n-1)…(n-k+1)/k!`, as WL expands it. `Max` and `Min`
  drop repeated arguments.
- **`Numerator` and `Denominator` read signs as WL does**, not as Cohen's operators: a power whose
  exponent is a negative number *or a product with a negative coefficient* is in the denominator,
  and a sum in an exponent splits by its terms' signs (`Numerator[E^(x - 1/y)]` is `E^x`,
  `wolfram/Exp/PropertiesAndRelations/5`). Cohen's operators stay what §4.12's procedures use.
- **`FactorInteger`'s rho batches its gcds**, one per 64 steps, and uses Brent's cycle detection,
  omitting the differences his §7 shows are redundant: those at most half a stretch from its
  checkpoint (`references/papers/textbooks/brent1980_*.pdf` §5, §7). The omission, added 2026-12-28, took 27% off
  a script factoring three integers of 25 and 26 digits. A
  14-digit prime factor still needs ten million steps, so `FactorInteger[10^50 + 3]` takes longer
  than the corpus's five seconds, as the table's note expects.

---

## 5. Stage 2 — the polynomial substrate

Everything hard in a CAS runs on polynomial arithmetic and GCD. Building integration or
factorization before this is solid is failure mode (c), the ordering error that kills projects.

**Exit criterion:** correct multivariate GCD and content/primitive part on non-trivial inputs, and a
zero test that never answers `Just` wrongly (milestone 2a); factorization over ℤ (2b). See §10.

### 5.1 The bridge

`Cassini.Poly.Convert` is the only module in `Cassini.Poly.*` that sees an `Expr` (§1.2), and it is
deliberately asymmetric:

```haskell
-- | Cassini.Poly.Convert
--
-- Source: @references/papers/textbooks/cohen2002_*.pdf@ §6.2 (general polynomial
-- expressions), §6.5 (general rational expressions).

-- Generalized variables are /expressions/, not symbols — @Sin[x]@ and @x@ both
-- qualify — so the bridge instantiates 'Multi''s variable type at 'Expr', whose
-- 'Ord' is 'compareCanonical' (§3.5).

toPolynomial   :: (MonomialOrder ord) => Vars Expr -> Expr -> Maybe (Multi Expr ord Q)
fromPolynomial :: (MonomialOrder ord) => Multi Expr ord Q -> Expr

isPolynomialGPE :: Vars Expr -> Expr -> Bool
degreeGPE       :: Vars Expr -> Expr -> Maybe Integer
coefficientGPE  :: Expr -> Integer -> Expr -> Maybe Expr   -- variable, degree, subject
variables       :: Expr -> Vars Expr                        -- in compareCanonical order
```

**Recognition can fail; construction cannot.** Whether a subexpression is a variable or a
coefficient depends on the variable list: `Sin[x]` is a variable in `Sin[x]^2 + 1`. The library does
not guess; the builtins (`Cassini.Builtins.Polynomial` and `.Factor`) guess once, so `Factor[x^2-1]`
needs no variable list.

**The variables are `Expr`s**, because a `Symbol` cannot name `Sin[x]`. `variables` returns them in
`compareCanonical` order, never the session-dependent `Ord Symbol` (§3.2), so the default layout is
deterministic across sessions. `fromPolynomial` needs no variable argument: the polynomial carries
its variables (§5.2), which is what makes a mismatch between a polynomial and "its" variable list
unrepresentable rather than a check each caller must remember.

**As built at 2a**, the bridge reads an expression two ways. Cohen's `isPolynomialGPE`, `degreeGPE`
and `coefficientGPE` read it as it stands. `variables` and `toPolynomial` read it as the polynomial
it expands to, multiplying out as they go, because that is what `PolynomialGCD` and its siblings
need: `PolynomialGCD[(x + 1)^2, x^2 - 1]` is a question about polynomials in `x`. So `variables`
departs from Cohen's Definition 6.19 at VAR-4, where a sum that is a factor of a product is a
variable of its own; here its variables are. Two more readings were added for the rational
builtins and `isZero`:

- `rationalVariables` and `toRationalFunction` read an expression as a quotient of polynomials,
  Cohen's §6.5: a power with any non-zero integer exponent contributes its base's variables. A base
  raised to a negative power that is the zero polynomial fails recognition, since the expression is
  undefined there. `nonZeroAtSample` reads it the same way, but evaluates it modulo a prime at a
  point instead of building it, for `isZero`'s shortcut (§5.6). "The same way" is by construction:
  `toPolynomial`, `toRationalFunction` and `nonZeroAtSample` are one fold, `readRational`, over a
  `Target` that supplies the ring operations. A polynomial target has no inverses, a quotient of
  polynomials inverts a non-zero numerator, and a residue mod p inverts a unit. D54's soundness
  needs the residue to be read from the same quotient `toRationalFunction` builds, and a grammar
  change in one hand-kept copy and not the other would have broken that silently.
- **A power whose exponent is an integer multiple of a symbolic one is a power of one generalized
  variable**: `E^(2 x)` is `(E^x)^2` and `E^(-x)` is `(E^x)^-1`. `(b^e)^k = b^(k e)` holds for every
  principal power, so this is sound for `isZero`, and it is what lets
  `Cancel[(E^(2 x) + 2 E^x + 1)/(E^x + 1)]` be `1 + E^x`, as in WL and SymPy. A sum is such a multiple
  where its terms' coefficients are integers with a common factor, or its first term that is not a
  number has a negative one, which picks one of `x^(a - b)` and its inverse `x^(-a + b)` for the
  variable (regression 0237): `x^(2 a + 2 b)` is `(x^(a + b))^2` and `x^(-a - b)` is
  `(x^(a + b))^-1`, the forms §4.6 gives an integer power of `x^(a + b)` (regression 0235). The
  reading is taken as far as it goes, so `x^(2 (-a - b))` is `(x^(a + b))^-2` too (regression 0241).
  A sum left with the coefficient ±1 is written out: `x^(2 a + 2 (b + c))` is `(x^(a + b + c))^2` (regression 0250). A rational
  multiple is not read this way yet: `x` is not `(x^(1/2))^2` (D55).

### 5.2 Representations

Two, both parameterized by coefficient type:

```haskell
-- | Cassini.Poly.Uni — dense, coefficients ascending, no trailing zeros.
-- A newtype over @poly@'s 'VPoly' (§5.3).
newtype Uni a = Uni (VPoly a)

-- | Cassini.Poly.Multi — sparse distributed, carrying its variables
newtype Vars v = Vars (Vector v)                -- ordered, no duplicates: the exponent layout

newtype Monomial ord = Monomial (Vector Word)   -- exponents, positionally per 'Vars'
  deriving newtype (Eq)

class MonomialOrder ord where
  compareMonomial :: Monomial ord -> Monomial ord -> Ordering

instance (MonomialOrder ord) => Ord (Monomial ord) where
  compare = compareMonomial

data Multi v ord a = Multi { mVars :: !(Vars v), mTerms :: !(Map (Monomial ord) a) }
```

**Dense univariate** because fast univariate arithmetic and the modular and Hensel algorithms want
it. **Sparse distributed multivariate** because a CAS's multivariate polynomials are overwhelmingly
sparse, and Gröbner bases (§6.1) need a distributed representation with an explicit order anyway.

**Every polynomial carries its variables, and every binary operation aligns them** (D13). The
variable type `v` is a parameter with `Ord v`, so the algebra tower never names `Expr`; the bridge
instantiates it (§5.1). The rules:

- **Equal `Vars`: the fast path.** No reindexing; comparing a handful of variables is O(k).
- **Otherwise the result's variables are the left operand's, followed by the right operand's extras
  in the right operand's order**, and both are reindexed to that layout — a runtime
  `canonicalMap` (`references/papers/haskell/ishii2018_*.pdf` §2.3). So `+`, `*`, `divide` and `gcd`
  are total, with no `Either` and no partial function (§2.3), and ℚ[x,y] and ℚ[y,z] combine in
  ℚ[x,y,z] instead of by position. The left operand is never reordered, so a variable order a caller
  chose survives.
- **`Eq` aligns before comparing**, so `p + q == q + p` although the two layouts may differ. Layout
  never reaches output: `fromPolynomial` goes back through evaluation.
- **`zero` and constants have empty `Vars`** and align with anything, which gives the `semirings`
  instances clean identities.
- **Hot loops are positional.** `Cassini.Poly.Multi.Internal` holds the aligned-input core that
  Gröbner reduction and the GCD rungs run on; algorithm modules align once at entry, then stay
  positional.

**No stored recursive representation**, but a recursive **view**:
`asRecursive :: (Ord v) => v -> Multi v ord a -> Uni (Multi v ord a)` — univariate in the *named*
main variable, over the remaining ones — and its inverse, computed on demand. The PRS rungs of §5.4
are univariate algorithms, and this view is how they apply to multivariate inputs without
maintaining two representations. `Uni` itself stays variable-free; the caller of the view knows the
main variable.
Where only one variable occurs, the GCD skips the view and runs over `Uni a` itself: over the view,
every coefficient operation is one on a constant `Multi`, a map. At degree 600 over ℤ that took
0.28 s and 789 MB; directly, 0.16 s and 495 MB.

**As built at 2a.** `Monomial` is an unboxed `Vector Word`, and its arithmetic does not check for
overflow: past `maxBound` an exponent wraps, and `x^(2^64)` would be `1`. So the check is where an
exponent the input chose meets a monomial. `Multi.timesChecked`, `powerChecked` and
`productChecked` refuse a product or power whose exponents would pass `maxBound`. The readers in
`Cassini.Poly.Convert`, and the builtins that multiply polynomials they read, build through them
and nothing else. A pre-walk that refused any input whose degree *could* pass a `Word` came first.
It needed a call at each entry point, and it refused `Cancel[x^(2^64)/x]`, whose answer needs no
such polynomial. The algorithms of §5.4–§5.5 use the unchecked `Semiring` operations: their
degrees are bounded by their inputs', except a resultant's, which is bounded by products of them.
The `Multi` record itself is in
`Cassini.Poly.Multi`, not `.Internal`: its `GcdDomain` instance must sit with the type (`-Worphans`,
§2.4) and calls the ladder's default rung, which is above it, so `Cassini.Poly.Multi.hs-boot` and
`Cassini.Poly.GCD.hs-boot` break that cycle as §3.4's boot file breaks `intern`'s. `.Internal` holds
`Vars`, `Monomial`, the orders (`Lex`, `GrLex`, `GRevLex`) and the positional core on aligned terms.
The recursive view keeps the layout in its coefficients, with the main variable's exponent zero,
so `fromRecursive` restores a polynomial unchanged. `UnitNormal` (§5.3) makes a polynomial's
leading coefficient normal, and which term leads depends on the layout, so two layouts of one
polynomial can normalize to different associates; the laws of §7.3 compare GCDs as associates or
on one layout for that reason.

The monomial order is a type parameter (`references/papers/haskell/ishii2018_*.pdf`), because mixing
lex and grevlex polynomials is a real bug that types prevent. **The parameter sits on `Monomial`**, so
that `Ord` — hence the `Map`'s order, hence the leading term — is determined by it; on `Multi` alone
it would not reach the key type, where it does its work. Orders compare exponent vectors
positionally, which is sound because alignment makes each position mean the same variable in both
operands.

### 5.3 Build or buy

| Option | For | Against |
| :--- | :--- | :--- |
| **`poly` + `semirings`**<br>`references/papers/haskell/poly_hackage.html` | `Vector`-backed, Karatsuba multiplication, `GcdDomain`/`Euclidean`/`Field` already defined, actively maintained | Its classes are not the full tower; multivariate support is a flag; the representation is its choice |
| **Kmett's `algebra`**<br>`references/papers/haskell/algebra_hackage.html` | The finest-grained hierarchy available, with the `Numeric.Domain.*` chain `Domain → IntegralDomain → GCDDomain → UFD → PID → Euclidean` a coefficient tower wants | Large, slow maintenance cadence |
| **`numeric-prelude` / `numhask`**<br>`references/papers/haskell/numhask_hackage.html` | Principled `Num` replacements, axioms as QuickCheck properties | Whole-prelude commitments, and the prelude budget is spent on relude (§2.3) |
| **Local `Cassini.Algebra.Class`** | Exactly the classes used; no dependency risk | Reinvention; the laws must be written anyway |

**Recommendation: `poly` + `semirings`, with a thin local `Cassini.Algebra.Class`** for what
`semirings` does not supply (D5). `poly` is the only option that is fast, maintained and already
integrated with a class hierarchy.

`Num` is not used for coefficients, for the reasons
`references/papers/haskell/numeric_prelude_hackage.html` gives that still hold: it defines no
semantics for its operations, mixes representation-specific operations (`toInteger`, `decodeFloat`)
into a semantic interface, and is too coarse — defining `+` forces `*`. (Its other complaint,
`Eq`/`Show` superclasses, has not applied since base 4.5.)

**The switching cost:** `Cassini.Poly.Uni` is a newtype over `VPoly`, not a re-export, so replacing
`poly` means rewriting that module, not the GCD and factorization code above it.

**`Uni` is element-strict** (from 3a). `VPoly`'s vector is boxed, and `poly`'s ring operations leave
its coefficients as thunks, each holding its operands. An algorithm that updates a polynomial step by
step then holds every earlier step: Gosper's Step 3 (§6.3) at `d = 1000` reached 426 MB of
residency. So `Uni`'s `Semiring`, `Ring` and `Euclidean` instances are written out, not derived, and
they, the constructors, `shifted` and `derivative` evaluate every coefficient of what they return.
Step 3 at `d = 1000` then holds 1.3 MB, where forcing only its own residuals held 51 MB, and no
benchmark row allocates more than 0.3% beyond its baseline; several allocate 3–8% less. The
operations of `GcdDomain` stay derived: `poly`'s `gcd` is the reference §8.5 measures, not a step
of an algorithm here.

**`Cassini.Algebra.Class` as built at 2a is one class**, `UnitNormal` (`unit`, `normal`), the unit
normal element of `references/papers/textbooks/geddes_czapor_labahn1992_*.pdf` §2.3. `semirings`
defines `gcd` only up to a unit: its `GcdDomain (Ratio a)` answers 1 for every pair, and its `divide`
by zero is a runtime error, which the ladder never calls. A canonical associate is what makes the
rungs' answers one polynomial rather than associates, and a content divide out exactly. Its
instances are `Integer`, `Q`, `Uni a` and `Multi v ord a`; `poly`'s own `GcdDomain` on `Uni`
is kept, as §8.5's reference.

**ℚ is `Q`, not `Rational`** (`Cassini.Algebra.Rational`): a newtype over `Rational` with its own
`Semiring`, `Ring`, `GcdDomain`, `Euclidean`, `Field` and `UnitNormal`, each applying `Rational`'s
operations at the concrete type. `semirings`' instances for `Ratio a` are polymorphic in `a`, and
only `Semiring` is specialised at `Integer`. The `Ring (Ratio a)` dictionary builds its `Semiring`
superclass unspecialised, so code constrained by `Ring` or `UnitNormal`, which is every algorithm
in the substrate, multiplied and divided rationals through base's generic `reduce`. Its `gcd` is
Euclid over an `Integral` dictionary, one `rem` at a time, where the rewrite to GMP's `integerGcd`
fires only at a known `Integer`. On 400,000-bit operands a product reached through `Ring` took
3.9 s against 0.13 s through `Semiring`, and a `Multi` quotient 4.8 s; over `Q` both take 0.15 s.
`Q`'s `Show` is `Rational`'s, so a polynomial prints as it did.

**ℚ(v₁, …, vₖ) is `Frac v`** (`Cassini.Poly.Fraction`, from 3a): a numerator and a denominator
in `Multi v Lex Q`, reduced by `gcdRational` and scaled so that the denominator's leading coefficient
is one, with `Semiring`, `Ring`, `GcdDomain`, `Euclidean`, `Field` and `UnitNormal` as `Q` has them.
Which term leads depends on the layout (§5.2), so it is taken with the denominator's variables in
ascending order, whatever the layout it was computed in: one function is stored as one numerator and
one denominator, and `Eq` compares them. Every operation reduces by a multivariate GCD: it is a field
for an algorithm's parameters, `n` in `Binomial[n, k]` summed over `k`, not for heavy arithmetic.
The GCD is the dispatcher's rung (§5.4) for operands of 16 terms or more between them, and the
subresultant PRS's below that: most reductions are small, and there Zippel's primes and
interpolation cost more than they save, half as long again on Gosper's sum over ℚ(b, c, d, e). In
one variable the dispatcher picks the subresultant rung anyway; in two, a constructed summable ratio
over ℚ(a, b) took over 120 s by the subresultant PRS and takes 0.5 s by Zippel's. An LCM of
denominators, which `Frac v`'s integer roots take (§6.3), goes through the same choice
(`polynomialLcm`), not `Multi`'s `lcm`, which is always the subresultant PRS's: over ℚ(a, b), four
denominators sharing factors of degree 7 took 1.3 s by `lcm` and take 67 ms.
Gosper's examples over ℚ(n), ℚ(m) and ℚ(b, c, d, e) (§6.3) are why it exists; the `Algebra` row
covers it.

**`poly` is built with its `sparse` flag off.** Only its dense univariate `VPoly` is used —
multivariate polynomials are `Cassini.Poly.Multi` (§5.2) — and the flag, on by default, enables
"sparse and multivariate polynomials, incurring a larger dependency footprint"
(`references/papers/haskell/poly_hackage.html`).

### 5.4 GCD

A ladder, cheapest first, each rung a separate function with the same signature so a dispatcher can
choose:

1. **Euclidean** over a field. Correct; catastrophic coefficient growth over ℚ.
2. **Primitive PRS** — content and primitive part at every step. Correct, still slow.
3. **Subresultant PRS** — the standard remedy for coefficient explosion, and the default for small
   problems. Shares `Cassini.Poly.Resultant` with §6, whose resultants name the variable they
   eliminate rather than taking "the first".
4. **Brown's modular algorithm** — dense multivariate, via evaluation/interpolation and CRT.
5. **Zippel's sparse interpolation** — sparse multivariate; the right answer for the inputs a CAS
   actually sees.

Rungs 1–3 are univariate; for multivariate inputs they run over the recursive view (§5.2), with
coefficient GCDs computed recursively. That is enough for Stage 2's correctness criterion
(milestone 2a). Rungs 4–5 are milestone 2b (§10), where §8.5's benchmark starts to matter: they are
the first place an asymptotically better algorithm is slower on small inputs and the dispatcher has
to choose.

Sources: `references/papers/textbooks/geddes_czapor_labahn1992_*.pdf` ch. 7 for the pipeline,
`references/papers/textbooks/vonzurgathen_gerhard2013_*.pdf` for modular and fast-arithmetic depth,
`references/papers/textbooks/zippel1993_*.pdf` for rung 5.

`content` and `primitivePart` are exported: factorization and `Together`/`Apart` need them
independently.

**As built at 2a**, each rung is a polynomial remainder sequence over `Uni r` for any `UnitNormal r`
(Geddes et al. Definition 7.1), and the GCD is the normal GCD of the contents times the normal
primitive part of the sequence's last member. Rung 1 is therefore the **Euclidean PRS** of Example
7.3 — pseudo-remainders, no content removed — rather than Euclid over a field: the multivariate
inputs run over coefficients that are polynomials, which have no field to run over, and in ℚ[x] the
two agree up to units. It is the reference the other rungs agree with, not a rung a dispatcher
would choose. Rung 3's sequence is Example 7.6's, with (7.3)–(7.4)'s signs, which
for that example's R₄ differ from the book's printed one (`references/papers/textbooks/CLAUDE.md`
records the misprint; the unit test follows the formulas). The resultant is computed by the subresultant
algorithm in the coefficient domain throughout (`references/papers/textbooks/cohen_h1993_*.pdf` Algorithm 3.3.7).

**The main variable is the one of least degree** in the two operands, the first in the layout on a
tie. It changes the cost, not the answer: the result is made unit normal on the aligned layout
(§5.2). A sequence in a variable of high degree is long, and its coefficients grow at every step;
taking the layout's first variable whatever its degree, a squarefree decomposition's
`gcd(f, ∂f/∂y)`, of degree 12 in `y` and 8 in `x` and `z`, cost ten to twenty times what it does in
`x` or `z`, and `FactorSquareFree` of such an input took seconds (regression case 0128).
Rungs 4–5 choose their own evaluation variables, at 2b.

**As built at 2b**, rungs 4–5 are `Cassini.Poly.GCD.Modular`'s, over ℤ: Brown's MGCD and PGCD
(Geddes et al. Algorithms 7.1–7.2), and Zippel's sparse interpolation for the image in 𝔽ₚ
(Geddes et al. §7.5; `references/papers/textbooks/zippel1993_*.pdf` §14.2 and §15.3), sharing one driver. The driver takes
primes below 2³¹, descending, that divide neither operand's leading coefficient, combines the images
by the CRT, and discards an image whose leading monomial is larger than another's, the unlucky
prime's sign; once the combined image stops changing it is checked by trial division over ℤ, and the
next prime is taken if that fails. "Leading" is lexicographic over the variables that occur, in
layout order, which is what an evaluation preserves; the ladder's own order (§5.2) need not be lex.
In 𝔽ₚ, Brown's image recurses on the last occurring variable, by evaluation, a degree bound and
Newton interpolation, then a division test; one that fails past the degree bound means a wrong
image was interpolated, which more points never remove, so the interpolation starts again. Zippel's takes its monomial skeleton from the previous
image and solves for the coefficients from linear systems overdetermined by one point; a skeleton
that does not fit, or an image with more than one top monomial in the main variable, falls back to
the dense image, and after two failed certifications over ℤ the driver starts its combination
again, since a wrongly fitted image stays in it modulo its prime, and runs dense for the rest.
Over ℚ they run as the other rungs do, on the integer associates. A coefficient domain reaches them
through the class `ModularCoefficient`, which ℤ and ℚ are; `gcdMulti`, behind `Multi`'s
`GcdDomain`, stays the subresultant rung, so its boot signature is unchanged.

**The dispatcher** (`dispatch`) takes Zippel's rung when two or more variables occur in the operands
and the subresultant rung in one, on §8.5's crossover: in ℤ[x] the subresultant rung is 2–5× faster
than either modular rung at every degree to 96, and in ℤ[x, y, z] the modular rungs are level at
total degree 2, 4–5× faster at 3 and 75× at 5. Brown's and Zippel's are within a quarter of each other on
those dense inputs; Zippel's is chosen because sparse inputs are the ones a CAS sees. The builtins
take it through `gcdQ`, inside `denseDegreeLimit`.

**Over ℚ, the ladder runs over ℤ.** A `Multi` over `Q` reduces a fraction by an integer GCD at
every coefficient operation. Over `Rational`, before `Q` (§5.3), that GCD was base's generic one,
and §8.5's trivariate GCDs ran ten times faster over ℤ with a quarter of the allocation. Over `Q`
the GCD is GMP's and the gap is about 2× (0.079 s against 0.039 s at total degree 3), which still
pays for clearing denominators. So `gcdRational` and `squarefreeRational` clear denominators, run
over `Integer`, and map back; the builtins use them.
The generic `gcdWith` stays, and §7.3's laws hold the two to one answer.

**The recursive view is dense, so a degree is a length.** `Multi.asRecursive` builds a `Uni` with
one coefficient per power of its variable, and `gcd(1 + x^(2^40), x)` asked for 2^40 of them. Two
things keep that in bounds. `gcdWith` divides out each operand's monomial content `x^μ` first, and
multiplies the GCD's back, `x^min(μp, μq)`. That is exact because no variable divides both remaining
parts, and it means `x^(2^40) (1 + x)` is a polynomial of degree one to the view. And the builtins
take the GCD only within `denseDegreeLimit`, which is WL 15.0.1's: an operand whose degree in some
variable, its monomial content divided out, is 2^20 or more makes `PolynomialGCD` stay
unevaluated, `Cancel` and `Together` return their input, and `FactorSquareFree` stays
unevaluated when its cancellation needs such a GCD. WL does the same at the same degree, and so
does this, each with `PolynomialGCD::lrgexp`, once for each term `Cancel` leaves
(regression cases 0132 and 0135). `PolynomialGCD[x + x^(2^20), 1 + x]` is `1 + x` in both, and
`PolynomialGCD[1 + x^(2^20), x]` stays unevaluated in both. The builtins carry the refusal up as
an `Either`, `LargeExponent` against `NotApplicable`, since only the first is WL's message; a sum
read deeply carries it beside its reading, as a sum whose GCD was refused is opaque.

Yun's algorithm divides out no monomial content, and `FactorSquareFree` returns its input, without
a message, when a degree is 2^20 or more as it stands. WL's own rule is not a degree:
`FactorSquareFree[1 + x^(2^20)]` is the input in both, but WL leaves
`FactorSquareFree[x^2 + 2 x^(2^20 + 1) + x^(2^21)]` unevaluated with `FactorSquareFree::lrgexp`,
where this returns the input. Without the guard Yun's algorithm takes 1 s on the first and more
than a minute on the second, so the guard stays. `Discriminant` refuses past 2^20 too, where WL
computes it, with a `PolynomialGCD::lrgexp` on the way: its value is `res(p, p′)`, and
`Discriminant[1 + x^(2^20), x]` is `(2^20)^(2^20)`, 6.3 million digits, past any bit budget of the
reduction below, so it is not routed through it.

**A power's content is within a bit budget.** A term's factors are read with each sum's rational
content taken out, so `(2 + 2 x)^k` reads as `2^k (1 + x)^k`, and at `k = 10^12` computing `2^k`
exhausted memory in `Cancel`, `Together`, `PolynomialGCD` and `FactorSquareFree`. A power whose
coefficient would pass `contentPowerBits`, 2^22, the reduction's integer budget below, is kept as
written, an opaque factor. `Cancel[(2 + 2 x)^(10^12)]` is then its input, as in WL. WL's own
`Together` and `FactorSquareFree` run out of time on that input, so returning it is a choice, not a
match. `PolynomialGCD[(2 + 2 x)^(10^12), 1 + x]` stays unevaluated, where WL answers `1 + x`: the
GCD of the contents needs `2^(10^12)`'s factors, and finding them without computing it would be a
special case for one shape of input (regression case 0138).

**A resultant past the limit reduces by squaring.** WL has no limit on `Resultant`. It goes dense,
in time linear in the degree: 0.07 s at 2^20 and 1.3 s at 2^24, and at 2^40 it exhausts memory.
Dense here, the subresultant algorithm took 36 s at 2^20. When one operand is past the limit and
the other, `b`, has a rational leading coefficient `c` in the variable, `resultantReducing`
reduces the large one, `a`, modulo the monic `b / c`. Each `xᵏ` is reduced by repeated squaring.
Then `res(a, b) = (−1)^(mn) c^m res(b / c, a mod (b / c))`, at a cost in `a`'s term count and
`log m`, not `m`, so `Resultant[1 + x^(2^40), 1 + x^2, x]` is 4, where WL cannot answer
(regression case 0133). A reduced power can still be large: `x^(2^40)` modulo `x − 2` is
`2^(2^40)`, and modulo `x^2 + y + 1` it has `2^39 + 1` terms. So each power, as it is made, must be
within the dense limit and within 2^10 terms, or the input stays unevaluated. The bound is checked
on each power as it is made, so it must also bound the next product: two powers of 2^10 terms
multiply in about 2^20 coefficient products. Its bits are bounded too, by budgets measured so that
every input tried answers or stays unevaluated within 0.2 s. With integer coefficients a power may
take 2^22 bits, and its terms times its bits at most 2^25: one large integer multiplies in GMP's
subquadratic time, so `Resultant[1 + x^(2^20), x − 2, x]`, `2^(2^20) + 1`, answers as in WL, and
`2^(2^22) + 1` in 0.2 s (regression case 0134). Many mid-sized coefficients multiply pairwise in
schoolbook time, hence the product bound. With a fraction among them a power may take only 2^17
bits, because every product also reduces its fractions by a GCD, which costs far more than the
product: at 2^19 one such input took 2.3 s to refuse.

**Both operands past the limit reduce by a sparse Euclidean step** (`resultantLarge`). `a mod b̂`
is made from `a`'s powers of the variable, each by repeated squaring, with products kept sparse
and reduced modulo `b̂` one leading term at a time, and `res(b̂, a mod b̂)` follows by the same
step until an operand is small and dense enough for `resultantReducing`: of degree below 2^10, or
with a term for every 16 degrees. Within the dense limit is not cheap enough, since the dense view
costs its degree squared a product: `Resultant[1 + x^(2^20), x^(2^20 − 1) + x^(2^20), x]`, whose
first remainder is `1 − x^(2^20 − 1)`, ran past ten minutes when that remainder went dense, and
takes milliseconds sparse. The reductions may spend 2^20 term operations in all. So
`Resultant[1 + x^(2^20), 2 + x^(2^20), x]` is 1, as in WL (regression case 0135). A leading
coefficient that is not a number still refuses, past the limit.

**Within the limit, sparse operands reduce sparsely too.** The dense subresultant algorithm's cost
is in the degree, not the terms: `Resultant[1 + x + x^(2^19), 3 + x^(2^18), x]` ran 16 s and printed
nothing. So operands within the limit go to `resultantLarge` too, which takes the dense algorithm
itself only where both are cheap to view densely; it is now 0.03 s (regression case 0136). Within
the limit the dense algorithm answered whatever the cost, so where the sparse reduction refuses, at
a leading coefficient that is not a constant or at its budget, the dense algorithm still runs:
nothing that answered stops answering, and what was slow stays slow. A resultant's degree in the
other variables can exceed its operands', but not a `Word`: every path keeps each operand's degrees
below 2^20, so a result's stay below 2^41. §7.3 laws hold `resultantReducing` and
`resultantLarge` to `resultantIn`.

**The pseudo-remainder is one pass.** The textbook loop, `r := lc(b) r − c x^k b`, copies and
rescales the whole remainder at every step. Dividing by a linear `b` was therefore quadratic in
`deg a`, and the lazy coefficients held a chain of thunks per step. `1 + x^4096` by `1 + x` took 27 s,
and `1 + x^16384` exhausted memory. `Uni.pseudoRemainder` changes only the `deg b` coefficients a
step touches, and defers the factor `lc(b)` the step applies to the rest. Each coefficient
records the step it was last brought up to date at, and catches up by a power of `lc(b)` when it is
next read. That is O(deg a · deg b) ring operations in O(deg a) space: 0.05 s for `1 + x^4096`, and
about 10 s at the limit's `x + x^(2^20)`. `pseudoQuotRem` keeps the textbook loop, and a §7.3 law
holds the two to one remainder.

### 5.5 Factorization

The pipeline for ℤ[x], each stage a module-level function:

1. **Squarefree decomposition** (Yun's algorithm, characteristic 0). Cheap, and required by
   everything downstream including integration (§6.2), which is why it lands here.
2. **Factorization over 𝔽ₚ** for a prime `p` that keeps the input squarefree and its degree — distinct-
   and equal-degree splitting (Cantor–Zassenhaus), with Berlekamp for small `p`.
3. **Hensel lifting** from mod `p` to mod `pᵏ`. The subtle part; ship the linear lift first.
4. **Recombination** (Zassenhaus). Exponential in the number of modular factors in the worst case —
   a known, accepted Stage 2 limitation.
5. **van Hoeij / LLL** — the fix for step 4's worst case. Out of scope for Stage 2, with the
   interface shaped so it drops in.

Multivariate factorization reduces to univariate by evaluation plus multivariate Hensel lifting
(`geddes_czapor_labahn1992_*.pdf` ch. 8).

**What each prefix delivers.** Steps 1–2 give `FactorSquareFree` and `Factor[…, Modulus -> p]`
(with the characteristic-*p* variant of step 1), testable alone by reconstruction (§7.3). They do
**not** factor over ℤ: modular factors mean nothing over the integers until lifted and recombined,
so integer `Factor` needs steps 3–4, with a rational-root test for linear factors as the cheap
interim. Steps 3–4 are where the schedule slips; knowing what the prefix buys makes stopping there a
decision.

**`Apart` is built on this pipeline** (D43, answered). For `u/v` in one main variable over ℚ:
divide, so that the polynomial part comes out first; factor `v` over ℚ into powers of irreducibles
(steps 1–4); and split the proper part over those coprime factors by the extended Euclidean
algorithm, then each prime-power term by repeated division, which is
`references/papers/textbooks/cohen2003_*.pdf` §4.4's `Partial_fraction` procedures. The divisions
are of a polynomial with coefficients in the other variables by one over ℚ, in place, scaling by
the divisor's rationals: as products with the divisor lifted to ℚ[others] they grew as the cube
of the degree, and `Apart[1/((x - 1)^200 (x + 2)^200), x]` took 8.3 s where it takes 1.2 s. An irreducible
factor stays whole, so `Apart[1/(x^3 - 2)]` is unchanged, as in WL. It needs no more than
rung 1's extended Euclid over ℚ[x] and `Factor`, which is why it lands with 2b. Other symbols in
the coefficients need a coefficient field of rational functions, and until there is one such an
input is left unevaluated.

**As built at 2b**, steps 1–4 for ℤ[x], and multivariate factorization by a cheaper route than the
paragraph above names. Sources: `geddes_czapor_labahn1992_*.pdf` §8.2 and §6.4–§6.5,
`vonzurgathen_gerhard2013_*.pdf` §14.2–§14.3, §14.6, §15.4–§15.6 and Exercise 16.16, cited from
the module.

- **Over 𝔽ₚ:** `Fp p` (§5.3, `Cassini.Algebra.Modular`), squarefree decomposition with the `p`th
  root where the derivative vanishes (Geddes et al. Algorithm 8.3), distinct-degree factorization
  (vzGG Algorithm 14.3), and Cantor–Zassenhaus equal-degree splitting (Algorithm 14.8), with the
  trace map in characteristic 2. **Berlekamp is not built**: with the trace map, Cantor–Zassenhaus
  covers every `p`, small ones included, and a second algorithm would be a second thing to test.
  The random choices come from a fixed-seed splitmix generator, so a factorization is the same every
  run. Distinct-degree factorization raises to the `q`th power by Berlekamp's matrix of the
  Frobenius map, built once, rather than by repeated squaring at every step: degree 300 modulo 10007
  took 42 s the first way and takes 6 s, almost all of it Euclid's algorithm at each step. The
  multiplication, remainder and GCD it runs are its own, over the residues with one reduction a
  coefficient; `poly`'s, over `Fp`'s reducing arithmetic, cost ten times as much.
- **The prime** is the one, of the first three that keep the input squarefree and its degree, whose
  distinct-degree factorization counts the fewest factors (Geddes et al. Example 8.17's heuristic).
- **Hensel lifting is quadratic**, not linear as step 3 says to ship first: vzGG's Algorithm 15.10,
  which lifts the Bézout coefficients with the factors, on a balanced factor tree (§15.5). The
  linear lift shipped first, and lifting `x^144 − 1`'s 32 factors modulo 5 past Mignotte's bound
  took 10.8 s, about 65 steps of a nearly full product for each of 31 splits off one at a time; the
  quadratic lift on the tree takes 0.06 s.
- **Recombination** is Zassenhaus' subset search with the constant-term pretest of vzGG Example
  15.4, against Mignotte's bound (vzGG Corollary 6.33) times the leading coefficient. A candidate
  that passes must also have its value at 2 divide the input's, an integer test that rejects most
  of the candidates the constant-term test cannot: when every factor's constant term is ±1, as the
  cyclotomic factors' are, it rejects none. What passes both is tried by exact division in place,
  stopping at the first quotient coefficient that is not an integer. It stays exponential in the
  number of modular factors, the accepted limitation step 4 names. `x^144 − 1`, 15 factors over ℤ
  from 32 modulo 5, took 3.5 s while trial division multiplied out each quotient term, nine
  tenths of it there; it takes 0.16 s. `x^15 y^15 − 1`, whose Kronecker image is `t^255 − 1`,
  took 15.7 s and takes 1.2 s. Both are in `cassini-slow` (§7.1).
- **Several variables** go by Kronecker substitution (vzGG Exercise 16.16), not by evaluation and
  multivariate Hensel lifting: the polynomial maps to one variable by `x_i ↦ t^(w_i)`, with weights
  past each degree, the image is factored, and sub-multisets of its factors are mapped back and
  tried by trial division. Two shortcuts come first. A polynomial linear and primitive in some
  variable is irreducible. A homogeneous one is dehomogenized in its last variable, factored in one
  fewer, and each factor made homogeneous again, which needs no budget: `x^20 − y^20`'s Kronecker
  image has degree 420, and factoring it ran past a minute. The substitution itself is bounded,
  since the image's degree and its factors' subsets both grow fast: an image of degree past 2^8,
  `kroneckerLimit`, or with more than 2^14 sub-multisets to try, leaves the polynomial as one
  factor. The answer is then still a factorization, and factoring it again returns it, but not a
  complete one (D56). Evaluation and multivariate Hensel lifting are the way past it.
- **Modulo `p` in several variables** is the same substitution over 𝔽ₚ, without a squarefree
  decomposition first, whose characteristic-zero form does not hold there.

### 5.6 Zero testing

The module whose type signature is the design:

```haskell
-- | Cassini.Zero
--
-- Source: @references/papers/foundations/richardson1968_*.pdf@ — for the class of
-- expressions over the rationals, π, ln 2, a variable, @+ - *@, composition, and
-- @sin@/@exp@/@abs@, the predicate @E = 0@ is undecidable.
isZero :: (Kernel :> es) => Expr -> Eff es (Maybe Bool)
```

The `Kernel` constraint is required: layer 2 needs automatic simplification, which it reaches by
evaluating (`evaluate`, §4.3). `Cassini.Zero` may not import `Cassini.Simplify.Automatic` or
`Cassini.Eval` (§2.6, rules 1 and 5).

**`Maybe Bool` has three inhabitants, and all three are used.** `Just True` and `Just False` are
proofs. `Nothing` is "I do not know", returned honestly rather than collapsed into `Just False` —
the collapse that turns an incomplete simplifier into a wrong one.

The layers, tried in order:

1. **Exact numbers.** Decidable, immediate.
2. **Structural identity** after automatic simplification. Proves `Just True` only; sound, not
   complete.

   2″ and 2′ (PR 42's review) rewrite the evaluated expression for layer 3, in that order; each is
   an identity, so what layer 3 proves of the rewrite holds of the input.

   2″. **`RootSum` traces.** Every `RootSum[R, F]` whose `R` is a polynomial over ℚ and whose form
   `F`, applied to a fresh root, is a rational function of the root over the field of the other
   generalized variables, none of which depends on the root, is replaced by its value in that
   field: the trace of `F` from `K[t]/(R)` to `K`, each root counted with its multiplicity
   (`Cassini.Poly.Trace`). `F = N/D` is one polynomial in `t` after inverting `D` modulo `R`, and
   the trace of `tʲ` is the power sum `pⱼ` of `R`'s roots, by Newton's identities; a `D` not prime
   to `R` leaves the sum, since a term of it is undefined. `D` of an antiderivative that
   `Integrate` wrote with `RootSum`s is such a sum, so layer 3 reads it as the rational function
   it is. No algebraic number is built.

   2′. **Logarithms of rationals.** Every `Log` of a positive product of rational powers of
   rationals is written over one coprime basis of the integers in them, which is computed by gcds
   alone, with no factoring: `Log[4] - 2 Log[2]` is 0, and `Log[6]` is `Log[2] + Log[3]`. For
   `q > 0` and real `s`, `Log[q^s] = s Log[q]` and `Log[p q] = Log[p] + Log[q]` on the principal
   branch. The logarithms of pairwise coprime integers past 1 are linearly independent over ℚ, by
   unique factorization, and Baker's theorem on linear forms in logarithms
   (`references/papers/foundations/baker1975_*.pdf` Theorem 2.1) makes `1` and them linearly
   independent over the algebraic numbers. That is what lets layer 3 prove such a form
   non-zero.
3. **Polynomial normal form.** For expressions recognizable as polynomials or rational functions in
   their generalized variables (§5.1), normalize. A zero normal form proves `Just True`. **A nonzero
   normal form proves `Just False` only when every generalized variable is a free symbol** — no
   value, not a built-in constant — **or one of 2′'s logarithms, with numerator and denominator of
   degree at most 1 in those jointly.** At a point of the free symbols where a coefficient is not
   0, such a numerator is a non-zero linear form over ℚ in 1 and the logarithms, which Baker's
   theorem makes non-zero; a product of two, `Log[2] Log[3] - 1`, is past what is known
   (Schanuel's conjecture), and falls through. Other generalized variables can be algebraically dependent:
   `Sin[x]^2 + Cos[x]^2 - 1` has a nonzero normal form in `{Sin[x], Cos[x]}` and is zero, as does
   `I^2 + 1` in `{I}`, and whether π and e are algebraically independent is an open problem.
   Otherwise, fall through. A `Just False` from this layer means **not identically zero**. For
   an expression with a free symbol it does not mean "nonzero at the symbol's eventual value", so
   §4.14's `Equal` does not read it that way.

   3′. **Trigonometric.** If some generalized variable has a circular or hyperbolic head (§4.11),
   evaluate `` Cassini`TrigZero[e] `` (§4.12). That is a protected, internal head whose built-in
   downvalue runs two stages. The first holds each argument whole: the functions are written as
   sines and cosines by `trigSubstitute`, the numerator is read as a polynomial in them, and every
   `Cos[a]^k` and `Cosh[a]^k`, `k ≥ 2`, is rewritten by `Cos[a]^2 = 1 - Sin[a]^2` and
   `Cosh[a]^2 = 1 + Sinh[a]^2`. The second runs `simplifyTrig`, the same function the `Simplify`
   builtin wraps. It goes through
   its own head so that a user's definition on `Simplify`, or a `Block[{Simplify}, …]`, cannot
   change what `isZero` proves. A result of 0 proves `Just True`: every step of either stage is
   an identity over ℂ, so `e` is zero wherever it is defined — the same
   standard layer 3 applies to `x/x - 1`. Anything else, `Indeterminate` included, falls through;
   this layer never proves `Just False`. It is what decides `Sin[x]^2 + Cos[x]^2 - 1`. It needs no
   new import: `Cassini.Zero` reaches it by evaluating, exactly as layer 2 reaches automatic
   simplification. The first stage decides `Sin[a]^3 = Sin[a](1 - Cos[a]^2)` at `a = π/12 - 3x`,
   which the second loses: it expands `Sin[π/12 - 3x]` by the sum formula into `Sin[π/12]` and
   `Cos[π/12]`, which evaluate to radicals, and its reduction does not recover the identity. In
   the first stage, two arguments that differ by a constant are dependent variables, so nothing
   it fails to prove is false.

   **As built at 3c, and folded in PR 42's review.** 3c built the first stage as a layer of its
   own, 3″, in `Cassini.Zero`, with a copy of `trigSubstitute`'s circular half and no hyperbolic
   one, so an undecided trigonometric input paid for three expansions. The review moved it into
   `TrigZero`'s downvalue (`Cassini.Simplify.Trig.zeroByAtoms`), where it reuses
   `trigSubstitute`. The stages keep 3c's two budgets: the first is counted with each circular or
   hyperbolic function a single term, and when only it is within its budget, `isZero` evaluates
   `` Cassini`TrigZero[e, False] ``, which runs the first stage alone.

   3‴ comes before 3′; the first to prove zero decides, and neither proves `Just False`.

   3‴. **Common powers.** If some generalized variable is a power whose exponent is not an
   integer, the expression is read again (`Cassini.Poly.Convert.commonPowerNumerator`), with every
   power `b^e` written through one fresh variable per base `b` and per
   non-numeric part `m` of a term `c m` of `e`: `t = b^(m/Q)`, `Q` the least common denominator of
   those `c`s, so `b^(c m) = t^(c Q)`; and where `m` is 1, `t^Q` is reduced to `b`. Under principal
   powers `b^(p/Q) = (b^(1/Q))^p` and `b^(m₁ + m₂) = b^m₁ b^m₂` hold identically, so a zero
   numerator proves `Just True`. This is what decides an antiderivative with `(1 + x)^(3/2)` in it
   against an integrand with `Sqrt[1 + x]`, and `a^(2 k x) = (a^(k x))^2`; layer 3 reads each power
   as a variable of its own. The reading is pure, a second reader beside
   `toRationalFunction` with no evaluation between its steps, because it is D55's: `Together`
   and `FactorSquareFree` reading `x` as `(x^(1/2))^2` is this reading, which they do not use yet.
4. **`Nothing`.**

**As built at 2a.** Layer 3 reads the evaluated expression with `rationalVariables` and
`toRationalFunction` (§5.1) and tests the numerator. A "free symbol" is a symbol that is neither
`Protected` nor `Constant` and has no own value; built-in constants (`Pi`, `E`) and protected system
symbols are not, so `Pi - 3` and `E^2 - 1` are `Nothing`. **An expression with an infinity or
`Indeterminate` anywhere in it stops after layer 2**: a polynomial identity says nothing about
`Infinity - Infinity`. Layer 3′ evaluates `` Cassini`TrigZero `` inside a `Quiet` of its own, since its
messages are the test's working, and `Cassini.Zero` exports the symbol, which
`Cassini.Builtins.Simplify` gives its downvalue.

**Neither layer may cost more than the answer is worth** (D54). Before expanding, layer 3 evaluates
the difference exactly at a fixed point modulo the prime 2⁶¹ − 1, each generalized variable given
its own value, without expanding (`nonZeroAtSample`, §5.1's `Cassini.Poly.Convert`). Reduction mod
p is a ring map on the rationals whose denominators p does not divide, so when no rational and no
base raised to a negative power vanishes mod p, a non-zero residue proves the numerator is not the
zero polynomial. Layer 3's outcome is then known without the expansion: `Just False` if every
generalized variable is free, else on to 3′. Only a zero residue, which a non-identity reaches only
by vanishing at the point, pays for the expansion, so proving a large identity still costs what the
proof costs, and that is accepted. Before the check, `(x + 1)^20000 == 0` expanded for minutes to
reach "not identically zero" and stay unevaluated, and an `If` or `While` testing it hung with it.
Layer 3′'s `Simplify_trig` expands and reduces at a cost no sample can avoid, since a non-zero
residue in `{Sin[x], Cos[x]}` proves nothing about `Sin[x]^2 + Cos[x]^2 - 1`. It is skipped, for
`Nothing`, when a structural bound on the expansion's terms times its degree passes 5,000. The
bound reads a sine's or cosine's argument as §4.12's expansion does: `Sin[n₁θ₁ + … + nₖθₖ]` has at
most 2ᵏ⁻¹ ∏(⌊|nᵢ|/2⌋ + 1) terms of degree Σ|nᵢ|, so `Sin[1000000 x] == 0` is not expanded either. Within
that budget every input measured took under a second, and past it the time climbs steeply:
`(Sin[x] + Cos[y] + Sin[z])^16` took 0.7 s, its 32nd power 13 s. Layer 3‴ has a budget of its own,
checked before each of its two expansions, the substitution's and the reduction's after it. It
passed 3c's review without one, and `(Sqrt[x] + 1)^20000 == 0`, read as `(t + 1)^20000`, did not
finish, nor did `(1 + x)^(200001/2) == 0`, which the reduction `t² = 1 + x` makes
`t (1 + x)^100000`; the rules' `EqQ` and `NeQ` (§6.5) hung with them. The budget bounds only the
largest integer power of a sum, by the same terms-times-degree bound with each circular function a
single term, at 10⁶; within a product the factors' bounds multiply, since the expansion multiplies
their terms. Taking the largest factor's instead, as PR 42 first did, let
`(1 + x)^(81/2) … (1 + v)^(81/2) - 1 == 0`, five powers each within the budget, expand about 41⁵
terms until the process died (regression case 0163). A power is the short notation for a long expansion; a sum of products is
written out, and an antiderivative's derivative is one. Bounding the whole expression failed on
both sides: 3′'s 5,000 on the original expression left 207 solved Rubi problems undecided, and 10⁶
on each expansion's input left 12, whose expansions took 0.2 s at a bound of 1.7·10⁶, while
`(t + y + z)^200`, at 4·10⁶, took 28 s. Within the budget every power measured took under three
seconds, `(t + w + y + z)^40` the slowest at 2.1 s. As for layer 3, a large written-out identity
still costs its expansion (D54). Layer 3′'s first stage has a budget of its own too: its gate
counts `Cos[a]^k` as one term, but the reduction makes it `(1 - Sin[a]^2)^⌊k/2⌋` times at most
`Cos[a]`, of ⌊k/2⌋ + 1 terms, so `zeroByAtoms` bounds the reduced numerator's terms, each monomial
the product of those counts, at 10⁵ before it reads it. Without the bound
`Cos[5 a]^200 Cos[5 b]^200 Cos[5 c]^200 Cos[5 d]^200 - 1 == 0`, 101⁴ terms, did not finish
(regression case 0164). Near the bound, `Cos[a]^90 Cos[b]^90 Cos[c]^90 - 1` at 97,336 terms, the
stage takes 0.35 s; the Rubi suite's trigonometric folder reaches 25,794, and a bound of 20,000
left four of its solved problems undecided. The second stage, `Simplify_trig`, has a second bound
beside the 5,000: its contraction writes each power of a sine or cosine as ⌊|n|/2⌋ + 1 multiple
angles, which the expansion's bound counts as one term, so `Cos[a]^90 Cos[b]^90 Cos[c]^90 - 1 == 0`,
46³ terms after contraction, took 38 s (regression case 0165). A bound on those terms, at 2,500,
runs the first stage alone past it. `Simplify_trig` took 1.4 s at 2,744 terms and 3 s at 4,913; of
the Rubi trigonometric problems it proves, the most is 2,042. Folding the count into the 5,000's
terms-times-degree bound instead left 126 solved Rubi problems undecided. Skipping a layer that proves only `Just True` is never a wrong
answer. Every layer's answers are checked by §7.3's `Zero`
row against the numeric test evaluator, at 1,000 tests on four random seeds.

**There is no random-evaluation layer yet.** It would help only where layer 3 cannot decide — the
transcendental cases — and those do not evaluate to exact numbers at rational points. In exact
arithmetic it would be redundant with layer 3's decisions, which is why layer 3's modular sample
above is a shortcut to the answer layer 3 would give, not a layer of its own; in floating point,
unsound. A sound `Just False` from
numerical evaluation needs certified interval bounds, out of scope per §0.2: D15, waiting on D9.
(Returning `Just True` from agreement at sample points is the classic soundness bug, at any
precision.)

Every caller must handle `Nothing`, in practice by leaving the expression alone: a simplifier that
cannot prove a denominator non-zero does not cancel it. An SMT backend (`sbv`/Z3) for polynomial side
conditions is D10 — not adopted; heavy dependency, narrow payoff.

---

## 6. Stage 3 — the hard algorithms

Where hobby projects stall. The response is to sequence these last, accept partial coverage
explicitly, and — for integration — ship a useful thing before the complete thing.

### 6.1 Gröbner bases

```haskell
-- | Cassini.Groebner
-- | The 'Vars' argument is the variable order, which lex and elimination orders
-- depend on; inputs are aligned to it once, at entry (§5.2).
groebnerBasis :: (Field a, MonomialOrder ord, Ord v)
              => Vars v -> [Multi v ord a] -> [Multi v ord a]
reduce        :: (Field a, MonomialOrder ord, Ord v)
              => Vars v -> Multi v ord a -> [Multi v ord a] -> Multi v ord a
-- | Quotients, one per divisor, and the remainder (PolynomialReduce).
divide        :: (Field a, MonomialOrder ord, Ord v)
              => Vars v -> Multi v ord a -> [Multi v ord a] -> ([Multi v ord a], Multi v ord a)
groebnerBasisBy :: (Field a, MonomialOrder ord, Ord v)
              => Selection -> Vars v -> [Multi v ord a] -> [Multi v ord a]
data Selection = Normal | Sugar | Oldest
-- | 'Nothing' where a total degree could pass a Word, for input whose exponents are unbounded.
groebnerBasisChecked :: (Field a, MonomialOrder ord, Ord v)
              => Vars v -> [Multi v ord a] -> Maybe [Multi v ord a]
divideChecked :: (Field a, MonomialOrder ord, Ord v)
              => Vars v -> Multi v ord a -> [Multi v ord a] -> Maybe ([Multi v ord a], Multi v ord a)
```

**Buchberger first**, with both Buchberger criteria for discarding S-pairs and the selection
strategy (normal strategy: smallest lcm first) as a parameter. Sources:
`references/papers/term-rewriting/baader_nipkow1998_*.pdf` ch. 8 for the rewriting view — Gröbner
bases *are* completion, which is what connects them to §4 — and
`references/papers/textbooks/geddes_czapor_labahn1992_*.pdf` ch. 10 for the algorithm as an
implementer wants it.

**As built at 3d.** The basis is the *reduced* one: monic, each element's terms irreducible by the
others, ascending by leading monomial, so it is unique for the ideal and order, and two bases are
compared by `==`. Pairs are pruned as each element joins, by Gebauer and Möller's criteria in
Becker and Weispfenning's subalgorithm UPDATE (`references/papers/textbooks/gebauer_moller1988_*.pdf`
§3.4, `references/papers/textbooks/becker_weispfenning1993_*.pdf` Table 5.7):
of a new element's pairs, one whose lcm another's divides is dropped, one of several with equal
lcms kept, and then one with coprime leading monomials (Buchberger's first criterion).

**Gebauer and Möller's criterion B is applied in its "fussy" form** (2026-12-28), from the appendix of
`references/papers/textbooks/giovini1991_*.pdf`. B drops a waiting pair `(f, g)` when the new
element `h`'s lead divides its lcm, and that lcm differs from those of `(f, h)` and `(g, h)`; the
fussy form does so only when neither of those two has the greater sugar. It is a restriction of B,
so it drops only pairs B may. In one run over six of §8.5's ideals it took cyclic-5 in lex from 26 ms
to 19 ms and was within 7% of no B on the others. The paper's fussy form of M, and raising
a remainder's sugar at the reduction steps that pass it, as its §2 defines sugar, were tried in the
same run and gave no reliable gain, so neither is built: a remainder keeps its pair's sugar.

**Unrestricted, B was left out** (2026-12-17), because it trades a pair of low sugar for two of higher. In
lex that made katsura-4 25 times slower: 3.3 s for its basis against 0.13 s without B, and 1.2 s
under the criteria it replaced (the first, and Geddes's chain criterion at selection, Algorithm
10.4). The degree orders barely move: cyclic-6 in degrevlex is 0.66 s with B and 0.83 s without.
Counted by reduction steps, about 90% of the work before went into pairs that reduce to 0. The
criteria removed few of them in the degree orders (katsura-6: 140 such pairs down to 131), so the
rest are pairs no criterion of this kind detects, which is F5's ground. Geddes's chain criterion
cannot be put back beside M: it reads a pair missing from the queue as reduced, and M drops pairs
unreduced, so that combination failed `cassini-slow` on cyclic-4, cyclic-5 and cyclic-6. Reduction is Cohen's
Figure 8.1, the leading term of the first divisor that divides it: that is the order WL's
`PolynomialReduce` divides in, so `divide` gives WL's quotients, not just its remainder.

**Degrees are checked**, as `timesChecked` checks a product (§5.2): reduction raises exponents, and
`x^(2^63) y` modulo `y − x^(2^63)` is `x^(2^64)`, which wrapped to 1. Each step compares the
shift's total degree with the divisor's, one comparison a step, and the builtins stay unevaluated
where a `Word` could be passed. A parameter of `PolynomialReduce` past exponent 2³² is refused,
since `Cassini.Poly.Fraction` does not check its products.

**Sugar is the default selection, not the normal strategy.** The normal strategy, smallest lcm
first, made katsura-4 in lex grow to 266 elements and run past 120 s; the sugar strategy (a pair's
degree as if the inputs were homogenized, smallest first, oldest on a tie:
`references/papers/textbooks/giovini1991_*.pdf` §2) did it in 1.4 s, 0.12 s with the pair criteria
above, and is no slower on the
degree orders. The three are a parameter (`groebnerBasisBy`), and a property test holds them to the
same reduced basis.

**A lex basis is found by way of degrevlex** (2026-12-28), `Cassini.Groebner.Convert`: Buchberger in
degrevlex, then the FGLM conversion, `references/papers/textbooks/becker_weispfenning1993_*.pdf` §9.1
(Table 9.3, CONVGROBNER). It needs an ideal of dimension zero. The quotient then has a finite basis,
the monomials no leading monomial divides, and taking monomials upward in the new order, the first
to depend linearly on those before it modulo the ideal gives the next element. Two departures from
the table: the next monomial is the least of a set of candidates, which serves any order, and normal
forms come from a lazy table of the variables' multiplication, not from reduction. katsura-5, which
Buchberger does not finish in lex in 120 s, takes 0.3 s.

`GroebnerBasis` uses it for `Lexicographic`, elimination and `Modulus` included, through
`groebnerBasisByConversion`; `groebnerBasis` stays Buchberger in every order, so that the tests have
one to hold the other to. The reduced basis is unique, so no answer changes. Buchberger in lex goes
first where:

- the inputs' leading monomials are pairwise coprime. They are a basis already, by Buchberger's first
  criterion, while a degree order can need a long one: without this, `{x − z³⁰ − z, y − z³¹ + 1}`
  took 53 ms, not 0.04 ms;
- it finishes within a budget of 5,000 terms added up in reductions (`groebnerBasisWithin`).
  Coprimality alone misses ideals as easy in lex: `{x − z¹⁰⁰ − z, x − y − z¹⁰¹ + 1}` took 27 s, not
  0.05 ms, and `{x − z⁶⁰ − z, x y − z⁷ + 1, z⁸⁰ − z + 3}` ran past 60 s, not 2 ms. Where the budget
  runs out it has cost up to about 10 ms (katsura-4 and -5, cyclic-5 and -6).

After that comes the conversion, whose basis in degrevlex has a budget too, of 80,000 terms: that
basis can be out of reach where lex only just passes 5,000. Without it, `{x + f, x³ − y + z⁶¹}`, `f` of
60 terms in `z`, ran past 40 s, not the 0.02 s of lex alone. Where both budgets run out, each is tried
once more, with 20,000 and 1,280,000, which katsura-6 and cyclic-6 need in degrevlex. Buchberger in lex
with no budget is last, where those run out too, or the conversion refuses:

- the ideal is not of dimension zero, once the degrevlex basis shows it;
- the quotient has more than 256 monomials, as the work grows with the cube of their number and the
  coefficients with it.

Before that budget, on 528 pseudo-random ideals in three or four variables, with 1.5 s for each, the
two gave the same basis on all 454 that both finished, conversion alone finished 14, and neither
finished 60. The most it lost was 0.07 s. The cost past that is the lex basis's own coefficients:
katsura-6 has 64 standard monomials and coefficients of up to about 4,000 characters, and its
conversion takes 13 s.

**F4 second**, replacing the S-pair reduction loop with sparse linear algebra over a Macaulay matrix:
a larger implementation behind the same interface, with
`references/papers/haskell/ishii2018_*.pdf` as the reference for doing it in Haskell. F5 is not
planned.

The payoff is not `GroebnerBasis[...]` as a feature but **simplification with side relations**
(`references/papers/textbooks/cohen2003_*.pdf` ch. 8): reducing an expression modulo algebraic
relations, which is how `Simplify` handles `x^2 + y^2 == 1`. That is this section's acceptance test.

Double-exponential worst-case complexity is not a bug to fix. It is why the property tests use
small, hand-chosen ideals and the benchmarks carry a timeout
(`references/papers/haskell/ishii2018_*.pdf` §3.2 makes the same point).

### 6.2 Integration — three tiers, deliberately

**Tier 1: a rule-based integrator**, the most opinionated Stage 3 choice. A Rubi-style ordered
decision tree of integration rules (`references/papers/cas-architecture/rich_rubi_vision.html`) —
thousands of ordered rules with side conditions, applied by a rewriting engine with a fixed point —
is exactly what this architecture runs, and Symbolica and Symja took this route
(`references/papers/cas-architecture/symbolica_2_2_symbolic_integration.html`,
`references/papers/cas-architecture/symja_readme.html`). `Cassini.Integrate.Rules` is a rule set
loaded into the ordinary tables; the work is the loader, the rule syntax and the side-condition
vocabulary. A few hundred hand-written rules — polynomials, rational functions with one linear
denominator, exponentials, logarithms, basic trigonometric forms — cover most of what a person
types. Porting the full Rubi corpus is a separate project, its scale recorded in
`notes/cas-haskell.md`.

**As built at 3c.** The rules are a few dozen, not a few hundred: one per reduction formula or
substitution rather than Rubi's one per integrand shape, because the evaluator's own `Expand`,
`TrigReduce` and `D` do the work Rubi writes out as rules. They are text in the infix syntax,
`Int[lhs…, x_Symbol] := rhs /; condition`, one a line in `Cassini.Integrate.Rules`, loaded at
startup as built-in downvalues of a private head `` Cassini`Integrate`Int ``, so the matcher, the
rule index and the ladder (§4.2, §4.5) are the rewriting engine and there is no other.

- **The loader** parses each rule with `Cassini.Syntax.Parser` and resolves a name to `System``
  only when the registry defines it and it is not one of the vocabulary's; every other name,
  pattern variables included, is in `` Cassini`Integrate` ``, so no rule can read a user's symbol.
  A left-hand side is not evaluated, as `SetDelayed` would evaluate its arguments, so it is written
  in evaluated form: `x_^-1`, since `1/x_` reads as `Times[1, Power[x_, -1]]` and matches nothing.
  A rule that does not read is skipped, and `cassini-test` checks that none is. **Kept in PR 42's
  review**, which asked for a rule that does not read to fail when `standardState` is built: the
  rules are a constant, so the test's check is complete, and the build cannot fail without
  `error` in a value every suite and the REPL start from (§2.3, no partial functions) or Template
  Haskell to parse the rules at compile time, which the project does not use. CI runs the check
  on every commit, as it runs every other test that a constant is right.
- **Order** is the ladder's: within the built-in rung, specificity, then definition order. Rubi
  orders its rules by hand; here the conditions are written to be exclusive where order would
  matter, and the catch-alls (`Int[u_, x_Symbol]` that rewrites `Tan`, `Cot`, `Sec` and `Csc`
  into sines and cosines, that linearizes by `TrigReduce`, or that expands) have one blank, so they
  are tried before any rule with more, such as `Int[v_^m_., x_Symbol]`. Each must therefore leave
  alone what those rules take: the one that expands does so by `ExpandIntegerPowers`, since
  `Expand` would split `(a + b x)^(7/3)` into roots (regression 0193).
- **The side-condition vocabulary** is natives in the same context: `IntegerQ`, `OddQ`, `EvenQ`,
  `IGtQ`, `ILtQ` on integers; `EqQ` and `NeQ` by `isZero` of the difference (§5.6), so `NeQ[m, -1]`
  holds for a symbol `m`; `LinQ` and `PolyQ`, a polynomial of degree 1 and any polynomial in `x`;
  `TrigPowersQ` and `TrigQuotientQ`, which say whether `TrigReduce` or a substitution takes a
  product of sines and cosines; `ExpandIntegerPowers`, which is `Expand` without its expansion of
  roots (§4.12); and `FreeFactors` and `NonfreeFactors`. They are WL's names where
  WL has the predicate, but never WL's symbols: `System`IntegerQ` is not defined, and a
  vocabulary name resolves to its own context whatever the registry later defines.
- **`Integrate[f, x]` tries tier 2 first**, then evaluates `Int[f, x]`; the answer is the
  integral when no `Int` is left in it, and otherwise the call stays. So a rational function over
  ℚ keeps 3b's answer and forms, and a rule never sees one whole. `Int`'s one native downvalue,
  after the rules, is the same tier-2 integration, which is how a substitution reaches it for a
  subproblem in the new variable.
- **The families and their methods.** Linearity, and the factors free of `x` out of a product;
  powers of `x` and of a linear `v`; a polynomial times a power of `v` or of `Log[v]`, by
  substituting `t = v` and expanding; `F^v` and `F^v G^w`, and a power of `x` times `F^v` by
  parts; `Log[v]^n` and `x^m Log[c x]^n` by parts; sines and cosines of a linear `v`, a power of `x`
  times one by parts, non-negative powers and products linearized by `TrigReduce`; `Sin^m Cos^n`
  with an odd power by `t = Cos[v]` or `t = Sin[v]`, both even with one negative by writing the
  other in it, both negative by `t = Tan[v]`, and a negative even power alone by its reduction
  formula; and a power of `x` times a quotient of sines and cosines by parts.
- **A generic answer** for a symbolic exponent, `∫xⁿ = x^(n+1)/(n+1)`, as WL gives it (D22).
  A guard on a divisor is `!EqQ[…, 0]`, not `NeQ`, as Rubi's is: `NeQ` holds only on
  `isZero`'s `Just False`, which `Log[a] + 2 Log[b]` never gets, so `∫ a^x b^(2x)` would stay
  where WL answers it, generically. The guard is right where `isZero` decides: a divisor of
  logarithms of rationals with rational coefficients is decided both ways (§5.6's layer 2′), so
  `∫ 4^x 2^(-2x)`, whose divisor `-2 Log[2] + Log[4]` is 0, stays unevaluated rather than divide
  by it. Before 2′ it did divide (PR 42's review; regression case 0162).
- **Depth.** A reduction by parts or by a reduction formula is one more evaluation of `Int`
  inside the last, so `x^400 E^x`, `Log[x]^400` and `x^400 Sin[x]` pass `$RecursionLimit`. That is
  the rules' failure, not the input's: `Integrate` evaluates `Int` under a `Check` for
  `$RecursionLimit::reclim` inside a `Quiet` of it (§4.7), so the limit is seen where it happened,
  whether it unwinds or leaves a `TerminatedEvaluation["RecursionLimit"]` in the value (§4.3), and
  `Integrate` stays unevaluated. Until PR 42's review the value was searched for that
  `TerminatedEvaluation` instead, and a search cannot tell the rules' from one the integrand
  carried in. Closed-form sums for those families, which WL's answers are, wait on D59.

**Tier 2: rational functions, done properly** — a complete algorithm for a decidable subproblem,
finite work with a definite end. `references/papers/textbooks/bronstein2005_*.pdf` ch. 2: Hermite
reduction for the rational part, then Rothstein–Trager or Lazard–Rioboo–Trager for the logarithmic
part. It depends on §5.4's subresultant PRS and §5.5's squarefree decomposition, the concrete reason
Stage 2 comes first.

```haskell
-- | Cassini.Integrate.Rational

-- | Numerator, denominator (non-zero). Total: see below. The variable is not an
-- argument — 'Uni' is variable-free, and the builtin supplies it when converting back.
integrateRational :: Uni Q -> Uni Q -> Result

data Result = Result
  { rationalPart :: (Uni Q, Uni Q)             -- ^ numerator, denominator
  , logPart      :: [(Uni Q, Uni (Uni Q))]     -- ^ (R(t), S(t, x)): Σ over roots α of R of
  }                                            --   α·log S(α, x); S's outer variable is x
```

**It is total; a `NotElementary` case would be a lie in the type.** By partial fractions every
rational function has an elementary antiderivative — a rational part plus logarithms — and Hermite
plus Rothstein–Trager always find it. The log part's constants may be algebraic, hence the RootSum
form `(R(t), S(t, x))` rather than (constant, argument) pairs: no algebraic-number type is needed.
`NotElementary` becomes real in tier 3, where it is an outcome.

**As built at 3b.** The coefficient type is `Q`, §5.3's `Rational`, and `S`'s outer `Uni` is in
`x`, its coefficients polynomials in `t`: that is how the subresultant PRS of `D` and `A − tD′`
computes it, over ℚ[t]. The polynomial part is divided off first and integrated term by term.
Hermite reduction is Mack's linear version (§2.2 of the source), which finds the squarefree
factorization of the denominator as it goes, one deflation of `gcd(D, D′)` per step, and needs no
partial fractions. The logarithmic part is Lazard–Rioboo–Trager (§2.5): `R` is the resultant, its
squarefree factors `Qᵢ` by Yun's algorithm, and `S` for `Qᵢ` the PRS member of degree `i` in `x`,
or `D` itself when `i = deg D`. There is no fallback for a `Qᵢ` with no member of degree `i`: the
theorem's proof shows the `i`-th subresultant has degree exactly `i` and is similar to a unique
`Rₘ`, `m ≥ 1`, so a degree the PRS skips is never a multiplicity of `R`'s roots (`∫ 1/(x⁴ + 1)`'s
PRS skips degree 2, pinned in the tests). A fallback would be a wrong logarithm, not a safe default.
Two choices the source leaves open:

- **`S` is made primitive in `x` over ℚ[t]**, the `pp_x(R_m)` of Theorem 2.5.1, in place of the
  algorithm's division by `gcd(A_j, Q_i)^j` over the squarefree factors `A_j` of `S`'s leading
  coefficient. The theorem's proof shows `pp_x(R_m)(α, x)` is a GCD of degree `i`, so its leading
  coefficient does not vanish at `α`; one GCD of `S`'s coefficients replaces a squarefree
  decomposition and a GCD per factor.
- **`S` is reduced modulo `Qᵢ` and made monic there**, by the inverse of its leading coefficient
  modulo `Qᵢ` (the source's optional normalization, its Exercise 2.7). So Example 2.5.1's
  `−214αx³ + …` is `x³ + 2αx² − 3x − 4α`, and a rational residue's logarithm has a monic argument.
- **`R` is read off the same PRS** that gives the `S`s, as the source's `SubResultant` returns
  both: `Cassini.Poly.Resultant.prsAndResultant` takes the resultant from the last member's
  subresultant scale, by scalar work alone, where `resultant` would run a second sequence. A
  property test holds it to `resultant` over ℤ and ℚ[x, y, z]. On §8.5's integrands it saves 16–22%
  of the allocation where the PRS is the cost.

The answer's denominator is monic and coprime to its numerator, each `R` monic and squarefree, and
the roots of different `R`s distinct: `Σ` counts each residue once.

**Tier 3: the transcendental Risch algorithm.** `bronstein2005_*.pdf` ch. 5 is the algorithm and
its primitive, hyperexponential, hypertangent and nonlinear cases, and ch. 6 the Risch differential
equation. They do not stand alone: differential fields and monomial extensions are ch. 3, the
primitive case calls ch. 7's limited integration problem, and the hypertangent case ch. 8's
coupled differential system. So the reading is ch. 3 and 5–8. Large and structured; this is where
the schedule ends.

**The algebraic case is out of scope, not a backlog item.** No implementer's textbook covers it
(`notes/cas-haskell.md` §"Caveats"; `references/bronstein-volume-2/` holds what there is), so it
is a specialist project of its own rather than a milestone, and must not appear on a roadmap as a
matter of effort.

The repository does hold an account of it: `book/`, a reconstruction of the unwritten second volume
of `bronstein2005_*.pdf`, built by `./book/build.sh` into `book/build/volume2.pdf`. It is the place
to read what the decision is a decision about, and it does not change the decision. It is not the
implementer's textbook whose absence the paragraph above records: it is a first draft assembled from
the literature, read by no one but its writer, and its own §17.4 lists what it cites without proof
and what it only summarises, the mixed algebraic–transcendental case above all. Its worked
integrals are in `book/data/test-integrals.tsv`, in Wolfram Language syntax; no test suite reads
that file.

### 6.3 Summation

`Cassini.Summation.Gosper` (indefinite hypergeometric summation) and `.Zeilberger` (creative
telescoping for definite sums), from `references/papers/textbooks/petkovsek_wilf_zeilberger1996_*.pdf`.
Both are compact, resting on polynomial GCD, resultants and linear algebra over ℚ, so they are
available as soon as §5.4 lands — the cheapest real Stage 3 capability, and a good first target.

**Gosper as built at 3a.** `Cassini.Summation.Gosper` takes a hypergeometric term `t(n)` as its
ratio `r(n) = t(n+1)/t(n)`, numerator and denominator in `Uni k`, and returns `y(n) = b(n−1) x(n) /
c(n)`, numerator and monic denominator, such that `z(n) = y(n) t(n)` satisfies `z(n+1) − z(n) =
t(n)`, or `Nothing`, which proves no hypergeometric `z` does. That is the book's `GosperFunction`;
writing `y(n) t(n)` as a closed form is the `Sum` builtin's, and waits on D21.

```haskell
class (Eq k, Field k, UnitNormal k) => SummationField k where
  integerRoots  :: Uni k -> [Integer]            -- distinct, ascending
  asInteger     :: k -> Maybe Integer
  dispersionSet :: Uni k -> Uni k -> [Integer]   -- Step 2.1; default resultantShifts integerRoots
  shiftFactors  :: Uni k -> Uni k -> ([(Integer, Uni k)], Uni k, Uni k)
                                                 -- Step 2.2: each s_h, and p, q; default by GCDs

gosperForm         :: SummationField k => Uni k -> Uni k -> GosperForm k   -- Step 2
degreeCandidates   :: SummationField k => GosperForm k -> [Integer]        -- Step 3.1
polynomialSolution :: SummationField k => GosperForm k -> Maybe (Uni k)    -- Step 3.2
solveUpTo          :: SummationField k => GosperForm k -> Integer -> Maybe (Uni k)
gosper             :: SummationField k => Uni k -> Uni k -> Maybe (Uni k, Uni k)
```

- **Over any field of characteristic zero with integer roots.** Most of the source's worked
  examples have parameters, so the coefficient field is a class, `Cassini.Summation.Field`'s, which
  Zeilberger will share, with two instances: `Q`, whose
  integer roots are the linear factors over ℤ (`factorUni`) with a root in ℤ; and `Frac v` (§5.3),
  where a rational `h` is a root of the numerator only if it is a root of every coefficient of a
  monomial in the parameters, so of their GCD in ℚ[h] — §5.3's argument for a transcendental `α`.
  Its algebraic case, Example 5.3.1's ℚ(√2), has no field here and is not built.
- **Step 2's shifts by factorization over ℚ, and over ℚ(v₁, …, vₖ) at points.** The shifts `h ∈ ℕ`
  at which `f(n)` and `g(n+h)` share a factor, the dispersion set, are taken ascending, so that `c`
  has least degree (Corollary 5.3.2), and `b`, `c` are monic: the canonical form of Theorem 5.3.1,
  which the unit tests compare exactly. As §5.3 gives it, the set is the non-negative integer roots
  of `Resultantₙ(f(n), g(n+h))` over `Uni (Uni k)`, with `f` and `g` replaced by their squarefree
  parts (`resultantShifts`, which takes the field's integer roots, and with them is the class's
  default). Over ℚ that is slow: the resultant has degree
  `deg f · deg g`, and finding its integer roots factors it, so degree 18 took 92 s. `Q` takes
  §5.3's end's alternative instead. It factors `f` and `g` over ℤ, and an irreducible `u` of degree
  `m` is `v(n+h)` only if `h = (u_{m−1} − v_{m−1})/(m v_m)`, one shift to check per pair: 0.04 s.
  Both, and ℚ's integer roots, are in `Cassini.Poly.Dispersion`, not in Gosper, for the summation
  algorithms after it.
  A property test holds the two to the same answer. Over ℚ(v₁, …, vₖ) that alternative would need
  a factorizer, and there is none, but the resultant there is slower still: 2 s of Giambruno and
  Regev's sum over ℚ(n). So `Frac v` gives the parameters rational values, at a point where no
  denominator and neither leading coefficient in `n` vanishes. There the resultant's value is the
  resultant of the values, so `Q`'s dispersion set of the values contains every true shift. It may
  hold others, but they are harmless: Step 2 takes `gcd(p(n), q(n+h))` at each shift, and at one
  of those it is 1. The sets at two points are intersected, which drops most of them. The points
  are a fixed sequence, so the result is deterministic. The first parameter takes `2 + 37j` at the
  `j`th, and each other a quadratic in `j` and its position modulo the prime 1009
  (`evaluationPoints`): values affine in `j`, as they were at first, put all twenty points on one
  line, so a leading coefficient such as `a − 2b + c` vanished at every one. If twenty points fail,
  the resultant is the fallback. Giambruno and Regev's sum takes 0.05 s. A property test checks that the resultant's set
  is contained in it.
- **Step 2's factors `s_h` from the factorization over ℚ.** At each shift `h`, ascending, the source
  takes `s_h = gcd(p(n), q(n+h))` and divides it out of `p`, and `s_h(n−h)` out of `q`, before the
  next (`shiftFactors`, by default those GCDs). Over ℚ the pairs `u = v(n+h)` that gave the
  dispersion set already give them: `s_h` is the product over its pairs of `u^min(eᵤ, eᵥ)`, the
  multiplicities that smaller shifts left, which is exactly what the GCDs find. A property test
  holds the two to the same answer. It is a third faster than the GCDs on degree 36 with shifts 3
  and 7, but that step was a small part of Step 2 there. `Frac v` takes the GCDs, since it has no
  factorizer.
- **Step 3 by undetermined coefficients** over `k`, as a triangular system. A rational summand's
  antidifference is not unique: for Example 5.4.1 it is `x(n) = −1`, `y(n) = −(n + 1)`; the unknown
  a solution leaves free is zero. `L(nⁱ)`, for `L(x) = a(n) x(n+1) − b(n−1) x(n)`, has its top
  coefficient in row `i + s`, never zero in Cases 1 and 2a, and in Case 2b `λ(i − (B − A)/λ)`, zero
  at one `i` at most. So the system is solved from the top degree down, in `O(d²)` operations: that
  unknown is carried as a parameter, and the rows left without a pivot either fix it or leave it
  free. Each step's residual is evaluated, because `Uni` is element-strict (§5.3); left as thunks,
  each would hold the one before, 426 MB at `d = 1000`. The candidates are tried ascending (`solveUpTo`), the first solution taken, because
  Case 2b's `(B − A)/λ` can be large when `x` is not. Under the largest bound the unknowns above a
  smaller one have non-zero pivots, and a solution within it is the one that sets them to zero, so
  the answer is the largest bound's, which a property test checks. A large `(B − A)/λ` costs only
  when the solution needs that degree: `Σ 1/((k + 1)⋯(k + K))` takes 70 μs at any `K`, and a
  solution of degree 1000 takes 1 s. `b(n−1)` is shifted once, for every candidate and for the
  answer, which saves 8% of Gosper's sum over ℚ(b, c, d, e). The columns `L(nⁱ)` are not shared
  between candidates, and `(n + 1)ⁱ` is not built from `(n + 1)ⁱ⁻¹`: at degree 60, keeping the
  columns nearly doubled the bytes the collector copied and saved nothing, and building the rows
  from each other allocated 11% more than the closed form.
- **What is left of Step 3's cost is the answer's size.** When `x(n)` needs degree `d`, it has
  `d + 1` coefficients of about `d log d` bits each, and the solve is `O(d²)` operations on numbers
  that size, a factor of `d` above its output. A different representation might close that gap,
  but a better solver would not. Such inputs need Case 2b, a wide gap, and a solution that needs
  it. The usual large-degree sums, such as `Σ (k + 1)⋯(k + K)`, get their degree through `c`
  instead, which is cheap. Where one does arise, the compact closed form is a `Pochhammer` symbol,
  which is the `Sum` builtin's (D21), not the solver's. **For that builtin:** `$RecursionLimit` and
  `$IterationLimit` (§4.3) count evaluation steps, and a call into this library is one step, so
  nothing bounds its time. A ratio such as `(n + 1)/(n + 10⁶ + 1)`, with a solution that needs that
  degree, would run unbounded. The builtin decides what bounds it, for example a cap on `d` past
  which `Sum` stays unevaluated, or `TimeConstrained` if it exists by then.

Difference-field summation (Karr, and Schneider's Sigma extending it) is a separate track of
comparable size to Risch, reaching nested sums and products Gosper–Zeilberger cannot. Sources:
`references/papers/textbooks/karr1981_*.pdf` and `references/papers/textbooks/schneider2007_*.pdf`
(the readable entry point). Not scheduled; the module boundary exists so it has somewhere to go.

### 6.4 The rest of Stage 3, briefly

`Solve` (linear systems by fraction-free Gaussian elimination, which is §6.6's, polynomial systems
by Gröbner),
`Series` (truncated power series as a coefficient ring, reusing §5.2), and `Limit` (series-based,
with documented incompleteness). Each is a module with a stated dependency on the substrate; none is
on the critical path. §10 gives each a track with its own criterion.

### 6.5 Surface forms

Every algorithm in §5–§6 needs a builtin, and a builtin needs a result form a user can read and the
kernel can evaluate. The algorithm modules in `A` never see an `Expr` (§1.2), so each builtin below
converts at the boundary, in L4.

| Builtin | Algorithm | Result form, and what the form must settle |
| :--- | :--- | :--- |
| `GroebnerBasis[polys, vars]` | §6.1 | a list of polynomials; the monomial order is an option naming §5.2's order type. As built at 3d, WL 15.0.1's forms: `MonomialOrder -> Lexicographic` (the default), `DegreeLexicographic` or `DegreeReverseLexicographic`; the variables given, then the expressions' other generalized variables in canonical order, all as variables but the constant symbols, which are coefficients (below); an equation as its difference; `GroebnerBasis[polys, vars, elims]` in lex with `elims` first, keeping the elements free of them, and in a degree order `GroebnerBasis::elmvar` and unevaluated. Each element primitive over ℤ with a positive leading coefficient, ascending by leading monomial. `Modulus -> p` for a prime `p` (0 is none, the sign dropped): monic, residues in `[0, p)`; an input with a denominator divisible by `p` stays unevaluated, as WL's does |
| `PolynomialReduce[p, basis, vars]` | §6.1 | `{quotients, remainder}`; the surface form of "simplification with side relations" (§10). As built at 3d: with no `vars`, every variable in canonical order but the numeric quantities (`Sqrt[2]`, `Pi`), which are coefficients, as in WL 15.0.1; otherwise the other variables are coefficients in ℚ(params), each written as content × primitive numerator × primitive denominator⁻¹, as WL writes them. `MonomialOrder` as for `GroebnerBasis`; `Modulus -> p` without parameters only |
| `Resultant[p, q, x]`, `Discriminant[p, x]` | §5.4's `Cassini.Poly.Resultant` | a polynomial in the remaining variables |
| `Collect`, `Cancel`, `ExpandAll` | §4.12's `Cassini.Simplify.Collect` and `.Rational`; `Cancel` needs §5.4 | expressions; `Cancel` removes only the common factors the GCD finds. `Collect` and `ExpandAll` take WL 15.0.1's forms, which §4.12 states |
| `Solve[eqns, vars]` | §6.4, in `Cassini.Solve` | `{{x -> a, …}, …}`, one rule list per solution. Degenerate and parametric systems (a coefficient that may be zero) are not split into cases: that needs conditional results (D22) |
| `Sum`, `Product` | §4.13's iterators; §6.3 when a bound is symbolic | a closed form, or the input unevaluated; Gosper's closed forms are hypergeometric terms, which need `Pochhammer`/`Gamma` (D21); and nothing bounds Gosper's time, which the builtin must (§6.3, "What is left of Step 3's cost") |
| `Series[f, {x, x0, n}]` | §6.4 | `SeriesData[x, x0, coeffs, nmin, nmax, den]`, printed with `O[x]^n`; `Normal` drops the order term. Arithmetic on two `SeriesData` truncates to the smaller order |
| `Limit[f, x -> a]` | §6.4 | a value, a `DirectedInfinity` (§4.15), or the input unevaluated — never a guess |
| `Integrate` (tier 2) | §6.2's `integrateRational` | its log part is `RootSum[Function[t, R(t)], Function[t, t·Log[S(t, x)]]]`, which evaluates to explicit logarithms at the roots of `R`'s linear factors over ℚ and stays symbolic over the rest; `D` of a `RootSum` distributes over its second argument. Built at 3b, below |

`RootSum` is the one new head here with evaluation rules of its own: the form above is what makes
`integrateRational`'s totality (§6.2) printable without an algebraic-number type.

**The table is here, but not all of it is Stage 3.** Builtins whose algorithms are Stage 2's —
`Resultant`, `Discriminant`, `Cancel`, and with them `PolynomialGCD`, `Together`, `Factor` and
`Apart` — land with milestones 2a and 2b (§10), so the polynomial substrate reaches a user when it is
built, not a stage later. The result forms are fixed together, in one place, either way.

**Milestone 2a's result forms**, each read off WL 15.0.1's answers through the Wolfram Cloud MCP
and pinned in `test/Test/Cassini/PolynomialWL.hs`. An input is read in all its generalized
variables in canonical order (§5.1), so none of these takes a variable list but the ones WL's do.
Coefficients in a result are over ℤ: a polynomial is its rational content times a primitive integer
polynomial, signed so that its leading coefficient in lexicographic order over the variables in
canonical order is positive.

- **`PolynomialGCD`** of expanded polynomials is expanded with the GCD of their contents
  (`PolynomialGCD[2 x^2 - 2, 4 x + 4]` is `2 + 2 x`); of factored ones, or of rational functions, it
  is taken factor by factor over a coprime basis of all their factors and keeps that form
  (`PolynomialGCD[2 (1 + x) (2 + x), 4 (1 + x)]` is `2 (1 + x)`), the GCD of quotients being the
  numerators' GCD over the denominators' LCM. A sum is expanded and a number times a sum,
  `2 (2 + 2 x)`, is factored. Of one factored input and one expanded polynomial it is written over
  the factored input's bases as written, not their primitive parts: `PolynomialGCD[(2 + 2 x)^3, 4 +
  4 x]` is `2 (2 + 2 x)`. A number `c ≠ 1` written in the factored input takes `gcd(c, content p)`
  out of both first; each base `b` to the power `k` then gives, up to `k` times and while it is not
  constant, `gcd(b, q)` with content `gcd(content b, content q)`, `q` being what is left of the
  expanded input; the GCD of the two leftovers' contents completes it. So `PolynomialGCD[(2 + 2 x)^3,
  6 + 6 x]` is `2 + 2 x` but `PolynomialGCD[2 (2 + 2 x), 6 + 6 x]` is `2 (1 + x)`. This is no rule WL
  documents: it was fitted to about forty of WL's answers and holds on every one, and it is the
  whole of what regression case 0140 pins. A denominator whose content is not ±1 takes the
  factor-by-factor form instead, as WL's answer to `PolynomialGCD[(2 + 2 x)^2/(3 + 3 y), 4 + 4 x]`
  does. More than two inputs of both kinds are taken pair by pair from the left, so their order
  changes the form: `PolynomialGCD[(2 + 2 x)^3, 4 + 4 x, 6 + 6 x]` is `2 (1 + x)` and
  `PolynomialGCD[(2 + 2 x)^3, 6 + 6 x, 4 + 4 x]` is `2 + 2 x`, in WL and here.
- **`Cancel`** works term by term on a sum, leaves a power alone as written (`Cancel[(2 + 2 x)^5]` is
  itself, where `Together` gives `32 (1 + x)^5`), and in a term of several factors rewrites only a
  factor that took part in a cancellation or a sum whose content is not ±1: `Cancel[1/((x - 1) (x + 1))]` is unchanged, and
  `Cancel[(2 - 2 x)/(1 + x)]` is `-2 (-1 + x)/(1 + x)`. The content stays a factor
  (`(3 (1 + x))/2`), and `-1` times a single sum is written as the negated sum, as WL's evaluator
  writes it, since this one keeps `-(1 + x)` (D29). A sum in it is not put over one denominator, so
  the reciprocal of a symbolic power there is a variable of its own, where §5.1 reads it through its
  base: `Cancel[(x^(-a - b) y + y)/(x^(-a - b) + 1)]` is `y` (regression 0238). A factor that is such a
  reciprocal is read through its base first, and what is left of it then as that variable, so that it
  cancels with the sum: `Cancel[x^(-a - b) y/(x^(-a - b) y + x^(-a - b) z)]` is `y/(y + z)` (regression 0245).
  A factor `x^(a + b)` is read as that variable's reciprocal in the same way (regression 0252).
- **`Together`** puts a sum over the least common multiple of its terms' denominators, written over a
  coprime basis of their factors by GCD refinement, never by factoring:
  `Together[a/(x^2 - 1) + b/(x - 1)]` has the denominator `(-1 + x) (1 + x)`. The numerator is
  expanded, and keeps its sign when its content is ±1 (`(1 - x^2 - x^3)/(1 + x)`); other content is
  taken out with the leading coefficient's sign (`-2 (-16 - 14 x + x^2)`). A term with nothing to
  combine keeps the factors it was written with. A power in a sum whose exponent has terms of both
  signs is read as a quotient, `E^(a - b)` as `E^a/E^b`, by `Factor` and `FactorSquareFree` too, as in
  WL 15.0.1: `Together[y + E^(a - b)]` is `(E^a + E^b y)/E^b` (`readSplit`, regression 0249, 2026-12-28).
  §5.1's reading takes one of `E^(a - b)` and its inverse for the variable by the order of the names,
  so the answer's form depended on them. A power of 0 or of
  an infinity is not split, nor one of a number past `contentPowerBits` (regressions 0251 and 0253). A negative term with a fraction, `x^((a - b)/2)`, still gives no
  denominator, for D55's reason.
- **`Resultant`** and **`Discriminant`** are expanded polynomials in the remaining variables. A
  discriminant of a non-zero constant `c` is `1/c^2`, WL's answer outside the polynomial ring.
- **A form that is a symbolic power** is compared, by `Coefficient`, `Exponent` and `Collect`, with the
  numbers in its exponent distributed: `x^(2 (a + b))` finds the `x^(2 a + 2 b)` that `(x^(a + b))^2`
  is (§4.6), and `Collect` writes it so, as in WL 15.0.1 (regression 0239). A product form of `Collect`'s is
  found only as it is written, exponents too (regression 0246).
- **`Coefficient`** and **`Exponent`** read the expansion's terms; a denominator containing the form
  leaves `Exponent` unevaluated, and any other factor is a coefficient. A power with the
  form in its exponent, `E^x` or `E^(-x)`, leaves it unevaluated too, but only as a whole term, and not
  where the form is a symbolic power itself: `Exponent[E^x + x, x]` is unevaluated and
  `Exponent[x^2 E^(-x), x]` is 2 (regressions 0242 and 0248). `Exponent[0, x, h]` is `h[]`,
  `-Infinity` for `Max`. A non-integer power, which expanding leaves, counts its exponent times its
  base's degree, as in WL 15.0.1: `1/Sqrt[1 + x]` has `-1/2` and `(1 + x^2)^n` has `2 n`. The base is
  read as it is written, so `Sqrt[(1 + x)^2 - x^2]` has 1, and a reciprocal in it is a coefficient.
  A symbolic power of the form in such a base (`Sqrt[x + x^n]`) leaves the call unevaluated, since
  WL's answers there follow no one rule (regression 0182). A form that is itself a symbolic power
  has degree 0 in such a base: `Exponent[Sqrt[1 + E^x], E^x]` is 0 (regression 0187), and so has a
  root of it, as in `Sqrt[1 + Sqrt[E^x]]` (regression 0215). A sum that two
  roots multiply into, the `1 + x` of `(y + Sqrt[1 + x])^3`, counts its degree too (regression 0206).
  It is expanded first, though no root is split, so that its terms cancel with the others:
  `Exponent[Sqrt[1 + x] (y Sqrt[1 + x] + z) - x y, x]` is `1/2`, not 1 (regression 0216).
- **`Variables`** looks inside sums, products, lists and powers: a rational power contributes its
  base's variables, a symbolic one is a variable unless its base is numeric, and a sum in a
  symbolic exponent splits (`b^(2 c + 2 d)` gives `b^c` and `b^d`).
- **`FactorSquareFree`** puts its argument over one denominator, cancels, and decomposes numerator
  and denominator by Yun's algorithm, with integer primitive factors and the content in front.
- `Cancel`, `Together` and `FactorSquareFree` thread over equations, inequalities and logic heads,
  as `Expand` does (D50); all nine but `Variables` are `Listable`, as in WL.

The forms WL has that 2a does not build are D55.

**Milestone 2b's result forms**, read off WL 15.0.1 the same way (2026-12-03), and pinned with 2a's
in `test/Test/Cassini/PolynomialWL.hs`: 115 answers for `Factor` and `Apart`, with five pinned
departures.

- **`Factor`** puts its argument over one denominator, cancels, and factors each polynomial factor of
  numerator and denominator over ℤ (§5.5), in the generalized variables `FactorSquareFree` reads.
  Irreducible factors are primitive with a positive leading coefficient in lexicographic order over
  the variables in canonical order, equal factors gathered into powers, the rational content in
  front. `-1/d` times a single sum is written as the negated sum over `d`, so `Factor[1 - x]` is
  `1 - x` and `Factor[1/2 - x]` is `(1 - 2 x)/2`, but `Factor[2 - 2 x]` is `-2 (-1 + x)`. A power
  with a huge exponent stays a power: `Factor[(x^2 + 4 x + 4)^10000000 (x^2 + 1)]` is
  `(2 + x)^20000000 (1 + x^2)`. Inexact coefficients are not read, where WL factors them.
- **`Factor[e, Modulus -> p]`** factors numerator and denominator over ℤ modulo `p`, cancels their
  common factors, and puts the quotient of their leading coefficients in front, coefficients in
  `[0, p)`: `Factor[2 x^2 + 2, Modulus -> 3]` is `2 (1 + x^2)`. A modulus of 0 is none, a negative
  one is its absolute value, a numerator that vanishes modulo `p` gives 0, a denominator that
  does leaves the call unevaluated with `Factor::nmod`, as WL's does, and a modulus that is not a
  prime, or one that is not a number, leaves it unevaluated; WL ignores a symbolic modulus.
- **`Apart[e, x]`** writes the polynomial part one term per power of `x`, and each fraction's
  numerator over ℤ, its content taken out when it is not one, with its leading coefficient's sign:
  `Apart[(x/2 + 1/3)/((x^2 + 1) (x - 1))]` is `5/(12 (-1 + x)) + (1 - 5 x)/(12 (1 + x^2))`. Factors
  of the denominator free of `x` are factored and multiplied into every term, a factor's content
  in `x` among them, so `Apart[1/(x^2 y - y), x]` decomposes as `Apart[1/(y (x^2 - 1)), x]` does
  (regression case 0150); a denominator in which
  `x` does not occur is returned factored. The default `x` is the last generalized variable in
  canonical order, so `Apart[Sin[x]/(x^2 - 1)]` decomposes in `x` where WL's `Variables` order
  (D8) makes it leave the input. A denominator factor whose primitive part in `x` has another
  variable is left unevaluated (D43), as is an option in place of `x`.
- Like the others, both are `Listable` and thread over equations, inequalities and logic heads.
  `PolynomialGCD` and `Exponent` with an option, `->` or `:>`, stay unevaluated: each had read
  `Modulus -> p` as an operand (regression cases 0145 and 0149).

The forms WL has that 2b does not build are D56.

**Milestone 3b's result forms**, checked against WL 15.0.1 through the Wolfram Cloud MCP (2026-12-09),
and pinned in `test/Test/Cassini/Integrate.hs`.

- **`Integrate[f, x]`**, `x` a symbol, is linear: a sum integrates term by term when every term
  does, and factors free of `x` come out of a product, so `Integrate[a x + 1/(x + 1), x]` is
  `a x^2/2 + Log[1 + x]`. What it integrates is a term free of `x`, a power `x^k` for an integer
  `k ≠ −1` (as a power, so `x^(10^7)` is not stopped by the dense limit), a power `(a x + b)^k` of a
  linear base over ℚ for `k ≥ 3` or `k ≤ −2`, written `(a x + b)^(k+1)/(a (k+1))` as WL writes it
  and not expanded first, at a cost growing faster than `k²` (WL expands `k = 2`, and so does the
  rational case; WL sometimes clears a rational coefficient out of the base, `(2 + x)^6/192` for
  `(x/2 + 1)^5`, and sometimes not, so the base is kept as written), and a rational function of
  `x` alone over ℚ, read as `Apart` reads one and integrated whole by `integrateRational`. The
  rational part is a rational times a quotient of primitive integer polynomials,
  `Integrate[1/(2 x + 1)^2, x]` being `-1/(2 (1 + 2 x))` as in WL; each logarithmic term is
  `RootSum[R(#) &, # Log[S(#, x)] &]`, `R` primitive over ℤ. Anything else stays unevaluated: a
  parameter in a denominator (D43, D57), a definite integral, any other head, and a rational
  function past the dense limit. `Integrate[{f, g}, x]` threads, and `Integrate[f, x, y]`
  integrates in `y` first, as WL nests a multiple integral. A variable that is a number or a
  symbol with the `Constant` attribute, `Integrate[x, E]`, leaves the call with `Integrate::ilim`,
  checked before it threads or nests, as WL does. `Integrate` is `Protected` and `ReadProtected`,
  as in WL.
- **`RootSum[f, g]`** applies `f` to a fresh variable, reads the value as a polynomial over ℚ, and
  factors it (§5.5). Each rational root `r` of multiplicity `k` gives `k g[r]`, as WL counts roots;
  the product of the other factors stays `RootSum[h, g]`, and with no rational root the call is
  left as it is. So `RootSum[(# - 1)^2 (#^2 + 1) &, Log[x - #] # &]` is
  `2 Log[-1 + x] + RootSum[1 + #^2 &, Log[x - #] # &]`, where WL writes the quadratic's roots too
  (D57). A value with another variable in it, or that is no polynomial, leaves the call. `RootSum` is
  `Protected`, as in WL.
- **`D[RootSum[f, g], x]`**, for `f` free of `x`, is `RootSum[f, D[g[#], x] &]`, the derivative taken
  in a fresh variable and evaluated, then made the slot again: `D[RootSum[#^2 + 1 &, # Log[x - #] &],
  x]` is `RootSum[#^2 + 1 &, #/(x - #) &]`. WL writes the roots of that quadratic out as well.

The forms WL has that 3b does not build are D57.

**Milestone 3c's result forms**, three checked against WL 15.0.1 through the Wolfram Cloud MCP
(2026-12-10) and pinned in `test/Test/Cassini/Integrate.hs`: `Integrate[Sin[x], x]` is `-Cos[x]`,
`Integrate[x^n, x]` is `x^(1 + n)/(1 + n)` (D22), and `Integrate[E^(2 x), x]` is `E^(2 x)/2`, as
in WL. What the rules integrate (§6.2) is no longer left unevaluated, so 3b's "a parameter in a
denominator stays" now holds for a denominator that is not a power of a linear one:
`Integrate[1/(x + a), x]` is `Log[a + x]`, as in WL, and `Integrate[1/(x^2 + a), x]` stays. Other
forms are the rules' own. `Integrate[Log[x], x]` is `-x + x Log[x]`, as the 14.1 documentation
shows it (`wolfram/Log/Scope/Integration/1`), where WL 15.0.1 writes `x (-1 + Log[x])`.
`Integrate[Tan[x], x]` is `-Log[Cos[x]]`, as in WL, but `Integrate[Sec[x], x]` is
`(Log[1 + Sin[x]] - Log[-1 + Sin[x]])/2` where WL 15.0.1 writes `ArcCoth[Sin[x]]`, and a power of
a sine or cosine comes back in sines and cosines, never in `Tan` or `Sec`. Each of these forms
was checked in WL 15.0.1 through the Wolfram Cloud MCP on 2026-12-11. Each is checked by `D ∘ ∫ ≡ id`, not by its form (§7.8). An integral whose
antiderivative needs a D21 function, `∫ x Tan[x]`, whose answer has `PolyLog`, stays
unevaluated.

**Milestone 3d's result forms** are in the table's first two rows, each checked against WL 15.0.1
through the Wolfram Cloud MCP (2026-12-13) and pinned in `test/Test/Cassini/Groebner.hs`. What
WL has that they do not, each left unevaluated:

- **A reciprocal as a variable.** WL reads `1/x` in `GroebnerBasis[{1/x + y, x - 1}, {x, y}]` as
  a variable tied to `x` and answers `{1 + y, -1 + x}`; this reads no reciprocal at all, since a
  polynomial over ℚ has none, rather than read it as a fresh symbol and lose the relation. A
  reciprocal is any power `isDenominator` takes for a denominator, a symbolic negative exponent
  included: WL ties `E^(-x)` to `E^x` and `a^(-2 b)` to `a^b` the same way. WL's `GroebnerBasis`
  ties a reciprocal to its base with variables given too, though the relation shows in the basis
  only at times (`GroebnerBasis[{1/x + y}, {y}]` is `{x^(-1) + y}`, and
  `GroebnerBasis[{1/x + y, y^2 - 2}, {y}]` is `{-1 + 2 x^2, x^(-1) - 2 x, 2 x + y}`), so
  `GroebnerBasis` reads none, but for a power whose exponent is a sum, `x^(-a - b)`, which WL's
  does not tie to `x^(a + b)` (regression 0240, 2026-12-26), nor does its `PolynomialReduce`
  (regression 0243). Two negative powers of one `x^(a + b)` are related here and not in WL, by
  decision (2026-12-27): `x^(-2 a - 2 b)` is the square of `x^(-a - b)` (§5.1), so
  `GroebnerBasis[{x^(-a - b) + y, x^(-2 a - 2 b) - 2}]` is `{-2 + y^2, x^(-a - b) + y}`, where WL
  15.0.1 keeps the two as independent variables, `{-2 + x^(-2 a - 2 b), x^(-a - b) + y}`. The
  relation is an identity, `(x^s)^2 = x^(2 s)`, so WL's form only misses `y^2 = 2`, and reading them
  apart would take an exception to the reading `Factor` needs (regression 0244). A multiple that is
  named is a variable of its own, `x^(2 a + 2 b)` too, as in WL (regression 0247), but `GroebnerBasis`
  reads none named beside `x^(a + b)`, whose square it is. WL's
  `PolynomialReduce` reads a reciprocal that is not among the
  variables given, and whose base no other variable is a power of, as a coefficient of its own,
  and so does this: `PolynomialReduce[1/x + y, {y - 1}, {y}]` is `{{1}, 1 + x^(-1)}`. Without
  variables given WL relates it there too, and this reads none (2026-12-17).
- **A fractional power as a variable.** WL's `GroebnerBasis` ties a power with a fractional
  coefficient in its exponent (`exponentTerms`) to its base's, as it ties a reciprocal, given
  variables or not, and again the relation shows only at times: `GroebnerBasis[{E^(x/2) - 2}]` is
  `{-2 + E^(x/2), 4 - E^x}`, `GroebnerBasis[{Sqrt[x] + y}, {y}]` is `{Sqrt[x] + y}`, and it reads
  `Sqrt[2]` as an algebraic number, so `GroebnerBasis[{Sqrt[2] x - 1}, {x}]` is
  `{-Sqrt[2] + 2 x}`. So `GroebnerBasis` refuses every such power, the cases WL happens to answer
  as independent variables would included. An integer coefficient is a variable, as in WL
  (`E^(2 x)`, `2^x`), and `PolynomialReduce` reads a radical as a coefficient, as WL does
  (2026-12-17).
- **A numeric quantity**, such as `Pi`, `Log[2]` or `Sin[1]`: WL's `GroebnerBasis` reads it as a
  number, so `GroebnerBasis[{Pi x - 1, x - 1}]` is `{1}`. A *compound* one is refused: WL relates
  it to others (`{Log[2] x - 1, Log[4] x - 2}` keeps `-2 + x Log[4]`, and `Sin[1]^2 + Cos[1]^2 - 1`
  is 0 to it), which needs `isZero` inside Buchberger's algorithm. *Constant symbols* (`Pi`, `E`,
  `Degree`, `GoldenRatio`, `EulerGamma`, `Catalan`, `Glaisher`, `Khinchin`, each with WL's
  `Constant`) WL takes to be independent, even `Degree` and `Pi`: `{Degree x - 1, Pi x - 180}` is
  `{1}`. So the basis is computed over ℚ(constants). WL's written form there depends on its
  computation's path (`{Pi x - Pi, 1 - x}` is `{1 - x}`, `{1 - x, Pi x - Pi}` is `{-1 + x}`, and
  `{Pi x^2 - Pi, x^2 + x - 2}` is `{1 - x}` where over ℚ the ideal is `{-1 + x}`), so only the
  answers whose form is fixed are given: `{1}`; `{}` where no element is free of the variables to
  eliminate; and the basis of one non-zero polynomial with a variable, which is itself, its sign
  kept, divided by its content over ℤ[constants] (the GCD of its coefficients, signed positive in
  lex order over the constants in canonical order, times the rational content left) and each
  coefficient expanded: `{(Pi - E) x + E - Pi}` is `{1 - x}`, `{-(Pi + 1) x + 1}` is
  `{1 + (-1 - Pi) x}`. Any other basis, one with no variable (`{Pi}` is `{Pi}` in WL) and `Modulus`
  stay unevaluated. Checked in WL 15.0.1 through the Wolfram Cloud MCP on 2026-12-17.
- **Two powers of one base** through a common monomial of their exponents, as §5.6's layer 3‴
  splits an exponent into terms (`exponentTerms`): `E^x` and `E^(-x)`, `E^x` and `E^(1 + x)`, or
  `x` and `Sqrt[x]`. WL relates them, and `GroebnerBasis[{E^x - 2, E^(-x) - 1}]` and
  `GroebnerBasis[{E^x - 2, E^(x + 1) - 1}]` are `{1}` there; read as independent variables they
  would give a basis of two, so `GroebnerBasis` refuses them. `E^x` and `E^y` stay two variables,
  as in WL. `PolynomialReduce` does not relate two of its variables, and neither does WL
  (`PolynomialReduce[E^x, {E^(-x) - 1}]` is `{{0}, E^x}` in both), but a coefficient that is a
  power of a variable's base would be divided by as if free of it: WL gives
  `PolynomialReduce[x^2, {Sqrt[x] - 2}, {x}]` as `{{0}, x^2}`, so `PolynomialReduce` refuses it.
  `GroebnerBasis` compares the variables to eliminate too: WL eliminates `E^(1 + x)` with `E^x`.
  Checked in WL 15.0.1 through the Wolfram Cloud MCP on 2026-12-17.
- **A relation that WL calls no polynomial.** An equation, an inequation, a conjunction or a
  disjunction among the generalized variables, such as `PolynomialReduce[x, {x == 1}, {x}]` or
  `GroebnerBasis[{(x || y)^2 + 1}]`, leaves either builtin unevaluated with `::poly` naming the
  input, or `::poly2` naming the variables for `PolynomialReduce`'s first argument, as in WL. WL
  reads the other relations, `x < 1` and `!x`, and one inside a function, `f[x && y]`, as
  variables, and so does this. One departure: with no variables given, WL's `::poly2` names
  variables of its own reading (`{x, y}` for `PolynomialReduce[x && y, {x}]`), which this does
  not reproduce, so it stays silent there.
- **Related coefficients** of `PolynomialReduce`, such as `Sin[a]` and `Cos[a]` or the powers of
  `Sqrt[2]`, are independent in ℚ(params), so a coefficient that is 0 can look non-zero there.
  `isZero` is asked about each coefficient with a parameter that is no symbol, and a zero is dropped
  before dividing; WL answers the same. An undecided one is kept (2026-12-17).
- **A list among the polynomials.** WL's `PolynomialReduce` threads over one and its
  `GroebnerBasis` reads its elements; this leaves either unevaluated (2026-12-17).
- **The other options**: a weight matrix or `EliminationOrder` for `MonomialOrder`,
  `ParameterVariables`, `CoefficientDomain`, `Method`, `Sort` and `Tolerance`. Options may come in a
  list, and the first of two for one name counts, as in WL. The corpus lists
  the pages' cases as divergences.
- **A composite modulus**, which WL accepts (`GroebnerBasis[{x^2 - 1}, {x}, Modulus -> 4]` is
  `{3 + x^2}`): ℤ/4 is no field, and Buchberger's algorithm needs one. And `PolynomialReduce` with
  a modulus and parameters, which would need coefficients in 𝔽ₚ(params).

### 6.6 Linear algebra and vector calculus

Exact linear algebra over the coefficient domains of §5.3, and the vector-calculus operators over
`D`. Neither is a hard algorithm, and neither is on the critical path. They are here because a
user of a computer algebra system expects them, and because §6.4's `Solve` needs the elimination
anyway. §10 gives each a track.

**A matrix is a list of lists, as in WL.** There is no array type in `Expr` and no new atom: a
vector is a `List`, a matrix a rectangular `List` of `List`s of equal length, and a builtin that
needs a matrix checks the shape and otherwise leaves the call unevaluated with WL's message
(`Det::matsq`, `Dot::dotsh`). So every structural builtin (`Part`, `Map`, `Thread`) already works
on matrices, and `Listable` arithmetic is already elementwise addition and scalar multiplication.
`SparseArray` and packed arrays are not built (D61).

**The algorithm is fraction-free elimination**, in `Cassini.Matrix` (layer A), over an integral
domain: `geddes_czapor_labahn1992_*.pdf` ch. 9, Algorithm 9.1, Bareiss's single-step form. Every
division in it is exact, so over ℤ, or over `Multi v Lex Q` for entries polynomial in parameters,
the intermediate entries stay polynomial and of bounded size, and no GCD is taken per step, which
is §5.3's cost over `Frac v`. The last pivot is the determinant. Rank, null space, row-reduced
echelon form, inverse and linear solve all come from the same elimination, with the back-solve
done in the field of fractions only at the end. `Cassini.Solve`'s linear systems (§6.4) are this
module's. A modular determinant by CRT (`vonzurgathen_gerhard2013_*.pdf` §5.5), which the modular
GCD's machinery (§5.4) would supply, is not built unless §8.5 shows Bareiss's cost on integer
matrices to be the limit.

**Entries are read as the polynomial builtins read an input**: the matrix's generalized variables
(§5.1), in canonical order, become the parameters, and the entries are read into `Frac v` and
their denominators cleared row by row. So a pivot is zero only if it is zero as a rational
function in those variables, and `Sin[x]` and `Cos[x]`, two variables to that reading, can give a
pivot that is zero by an identity but looks non-zero. This is the same problem as
`PolynomialReduce`'s related coefficients (§6.5), with the same answer: a candidate pivot with a
generalized variable that is not a symbol is asked of `isZero` (§5.6); `Just True` skips it, and
`Nothing` leaves the builtin unevaluated rather than answer from a pivot that may be zero.

**Builtins** (`Cassini.Builtins.LinearAlgebra`), with WL 15.0.1's forms read off and pinned when
they are built, as §6.5's were:

- **Structure, no elimination**: `Dot` (which needs the `.` syntax, D36) on vectors and matrices of
  any compatible depth, `Inner` and `Outer` (D44), `Transpose`, `IdentityMatrix`,
  `DiagonalMatrix`, `Tr` and `Cross`.
- **Elimination**: `Det`, `Inverse` (`Inverse::sing` and unevaluated for a singular matrix),
  `LinearSolve`, `RowReduce`, `MatrixRank`, `NullSpace`.
- **Spectral**: `CharacteristicPolynomial` is `Det[m - x IdentityMatrix[n]]`, as WL defines it,
  which needs nothing new. `Eigenvalues` and `Eigenvectors` are the roots of that
  polynomial, which needs `Solve` over a univariate polynomial and complex numbers (§6.4, D20),
  and are built only after both.
- **Not built**: `Norm` and anything that takes `Abs` of an entry (which waits on D20 for
  complex entries), matrix functions (`MatrixExp`, `MatrixPower` of a symbolic exponent), and
  the decompositions (`LUDecomposition`, `QRDecomposition`, `JordanDecomposition`), each of which
  needs a reason before it gets a design.

**Vector calculus sits on `D`, which already has the forms it needs** (§4.9): `D[f, {{x, y, z}}]`
is the gradient, a list of functions gives the Jacobian, and `{{x, y, z}, 2}` the Hessian. `Grad`,
`Div`, `Curl` and `Laplacian` are rules over those forms, in Cartesian coordinates only, with `Curl`
in two and three dimensions as WL defines it. A coordinate system as a third argument
(`"Spherical"`, `"Cylindrical"`) is not built (D62).

---

## 7. Testing

In a CAS, "it ran without crashing" says almost nothing. The tests are the specification, in six
kinds that catch different failures.

### 7.1 Layout and harness

`tasty` throughout, the suite tree mirroring `src/`, all in `cassini-core/` (§2.1):

```
test/
  Main.hs                     -- the fast suite: unit + property + golden
  Test/Cassini/Number.hs
  Test/Cassini/Core/Expr.hs
  Test/Cassini/Core/Order.hs
  Test/Cassini/Core/Intern.hs
  Test/Cassini/Pattern/Syntactic.hs
  Test/Cassini/Pattern/Sequence.hs
  Test/Cassini/Pattern/Commutative.hs
  Test/Cassini/Eval.hs
  Test/Cassini/Simplify/Automatic.hs
  Test/Cassini/Syntax.hs
  Test/Cassini/Poly/...
  Test/Gen.hs                 -- shared generators (§7.3)
  Test/Golden.hs              -- the regression driver (§7.4)
  Test/Numeric.hs             -- test-only evaluator, in two precisions (§7.3)
  regress/                    -- the regression corpus (§7.4)
oracle/
  Main.hs                     -- the differential suite (§7.5)
slow/
  Main.hs                     -- Gröbner, factorization, integration at size
  Test/Slow/...
corpus/
  Main.hs                     -- the imported corpora (§7.8–§7.9)
```

Each suite is its own cabal stanza with its own `hs-source-dirs`, because they have different run
times and different reasons to fail:

| Suite | Contents | Runs |
| :--- | :--- | :--- |
| `cassini-test` | unit, property, golden | every commit, both interning settings; must take seconds |
| doctests (not a suite; §7.6) | Haddock examples | every commit |
| `cassini-oracle` | differential against external systems | nightly, and wherever the externals are present |
| `cassini-corpus` | other systems' test cases and Wolfram's documentation examples, under a ratchet (§7.8) | nightly, over whichever corpora are present |
| `cassini-slow` | Gröbner, factorization, integration at size | nightly |

A suite that takes minutes stops being run; the fast suite's job is to be run compulsively.
"Nightly" is D45's job, which runs all three; `cassini-slow` holds factorization and the modular GCD
rungs at size, from 2b, each case under a timeout of its own.

### 7.2 Unit tests

`tasty-hunit`. **Unit tests are worked examples lifted from the sources, and each cites where it came
from**, so the expected values were computed by someone else before the implementation existed:

```haskell
-- Source: cohen2003 §3.1, Example 3.23 (an ASAE and four non-ASAEs)
asaeExamples :: TestTree
asaeExamples = testGroup "ASAE-5 (sums)"
  [ testCase "2x + 3y + 4z is an ASAE"           $ isASAE [expr| 2*x + 3*y + 4*z |] @?= True
  , testCase "1 + (x + y) + z violates ASAE-5-1" $ isASAE ... @?= False
  ...
  ]
```

Harvests worth doing:

- **Cohen** §3.1: the ASAE examples and non-examples (Examples 3.22–3.25) and the order examples
  (`a·x² ◁ x³`, `(1+x)³ ◁ (1+y)`, `m! ◁ n`); §3.2's worked simplifications.
- **Wolfram's** evaluation traces from *Evaluation of Expressions* — each also a golden trace
  (§7.4) — and its worked examples under "Conditionals" and "Loops and Control Structures"
  (`If[x == y, a, b]` staying unevaluated, the `Switch` and `Do` examples) for §4.13–§4.14.
- **Krebber** §3.3's commutative-matching examples, including the one with six candidate mappings
  and exactly one match, a precise test of whether the phases prune correctly.
- **Bronstein** ch. 2's worked Hermite reductions and Rothstein–Trager examples.
- **Cohen** `cohen2002_*.pdf` ch. 7: Examples 7.5–7.7 (expansion), 7.12–7.14 (contraction), 7.15–7.18
  (`Simplify`, each to 0), and (7.18)/(7.19); Fig. 7.9's rows for §4.11's automatic rules, each
  tagged with the column it reproduces.

Plus the ordinary kind: every edge case gets a test, and every bug gets one (§7.4).

### 7.3 Property tests

`tasty-quickcheck`, not `hedgehog`: QuickCheck's `Arbitrary` is what the ecosystem's generators
(including `poly`'s) are written against, and hand-written shrinkers for the few types that matter
are the smaller cost (D4).

**The generators decide whether any of this pays.** `Test/Gen.hs`:

- `genExpr :: Int -> Gen Expr` — size-bounded valid expressions over a **small fixed symbol pool**,
  the budget split among arguments. With fresh symbols everywhere no two subterms are equal, and
  every test that depends on collecting like terms passes vacuously. Every term must evaluate in
  bounded time, and exact arithmetic makes that a constraint on the generator (D33): an exponent,
  and a factorial's operand, is a number of magnitude at most 2 or a term with a symbol in it, so
  that a numeric exponent stays below 4⁶ however deep the powers nest. Unrestricted, the generator
  occasionally built `Power[4/3, Power[5, 13]]`, a number of about 150 million digits, and the
  `Eval` laws hung or ran out of memory about once in 10 to 30 runs (found 2026-10-10). `genBAE`
  bounds its factorial operands the same way, after `Factorial[Plus[1, Factorial[16]]]` hung the
  `Simplify` laws.
- `genASAE :: Int -> Gen Expr` — already-simplified expressions, for the idempotence law.
- `genPattern :: Expr -> Gen Expr` — a pattern *derived from* a subject by replacing subterms with
  blanks, so it matches by construction; random patterns almost never match anything. It builds no
  side conditions (§4.5.2).
- `shrinkExpr` — replace a node by a child, shrink numbers toward zero, drop arguments. Without it
  counterexamples are unreadable and get ignored.

**Numeric checks use a test-only evaluator.** Several laws compare values at random points, and most
expressions do not evaluate to exact rationals there (`2^(1/2)`, `Sin[1/3]`). `Test/Numeric.hs`
evaluates an `Expr` at a point twice, in `Double` and in 256-bit MPFR (`rounded`, §11.1), skips the
point where the two disagree by more than the tolerance, and gives the high-precision value. The
high-precision pass reads a value within 10⁻⁴⁰ of zero as an exact zero: rounding at 256 bits leaves
about 10⁻⁶⁸ of a value up to 10⁹, and `Cot[3π/2]` and `Sin[π]` are exact zeros, which `Double` rounds
to about ±10⁻¹⁶. So that pass sees the pole, the `0^0` or the `Log[0]` the expression has, and wherever
the difference matters, at any point where a function is not Lipschitz, the passes disagree and the
point is skipped. `ArcCot[Cos[3π/2]]` is π/2 but −π/2 on the far side; `Sin[π]^0` is `0^0`, which is
undefined, but `(10⁻¹⁶)^0` is 1; and `Sin[π]^(1/2)` is 0, but 10⁻⁸ in `Double`s. The same comparison
skips a periodic function of an argument too large for `Double` to keep its value, and a sum that
cancels past `Double`'s digits. The evaluator once listed each of these by hand, as thresholds within
10⁻⁸ of a pole or a jump and beyond 10⁶ in a periodic argument; the second precision replaces the list.
What remains by hand is semantic: no intermediate value past 10⁹, so that what is compared is in the
range the tolerance is relative to; real values only; and the domains of the inverses and `Log`.

Two laws compare more than one value. `D`'s finite-difference law discards a point where its two
steps' differences disagree by more than a tenth of the tolerance: where the step is not yet small
enough for the error to fall as its square, extrapolation does not remove the error. The trigonometric
laws compare to a relative tolerance of 10⁻⁹, tighter than the others: their expansions have terms
near 10⁹ that cancel to hundreds, which the high-precision values keep exactly.

It lives in the test tree because it is a heuristic oracle, not a decision
procedure — which is exactly why the library's zero test has no such layer (§5.6).

**The law table.** Each row is a property; the last column is what justifies its cost.

| Layer | Property | Catches |
| :--- | :--- | :--- |
| `Number` | `+`/`*`/`^` agree with `Rational`; `compareNumber` agrees with `compare` on `toRational` across both constructors | normalization and sign errors; a constructor-order `Ord` (§3.1) |
| `Core.Order` | `compareCanonical` is reflexive, antisymmetric, transitive and terminates — over generated expressions *and* pairwise over one hand-written value of every kind (constant, string, symbol, product, power, sum, factorial, function, curried-head function, malformed `Power`) | an O-13 case wrong; a kind pair no rule covers, which diverges (§3.5) |
| `Core.Order` | `compareCanonical x y == EQ ⟺ x == y` | O-8/O-9 equating distinct non-ASAEs without the O-T tiebreak |
| `Core.Order` | `sortBy compareCanonical` is a permutation of its input | dropped or duplicated `Orderless` operands |
| `Core.Intern` | `==` agrees with a reference structural equality; `hash` agrees with `==` — under both flag settings | interning divergence (§3.4) |
| `Core.Traversal` | `cata embed ≡ id` | a traversal that does not rebuild through the smart constructors |
| `Structure` | `substitute u t t ≡ u`; `freeOf u t` implies `substitute u t r ≡ u` | subexpression comparison errors |
| `Attributes` | `AttributeSet` is a commutative idempotent monoid; `holdsArgument` agrees with a naive reference on every (attributes, index, arity) | `HoldFirst`/`HoldRest` off-by-one |
| `Rules` | `insertRule` keeps the set sorted by specificity with insertion order breaking ties; inserts and removals agree with the table kept as a list (§4.5.5); `applicableRules` visits rungs in `ladder` order | rule shadowing ("my definition is ignored"); a redefinition that adds a rule instead of replacing one; a rung visited out of ladder order, the inversion of §4.2 |
| `Simplify` | `simplifyRNE` agrees with `Rational`, and is `Nothing` exactly on division by zero | normalization and sign errors |
| `Simplify` | `simplify u` satisfies `isASAE` or is `Left` | the postcondition, directly |
| `Simplify` | **for an ASAE `u`, `simplify u ≡ u`** | the source's own contract; stronger than idempotence |
| `Simplify` | `simplify` preserves numeric value (test evaluator) | a canonical form that is canonical but wrong |
| `Simplify.Elementary` | `simplifyE u` satisfies `isElementaryNormal` or is `Left`; for elementary-normal `u`, `simplifyE u ≡ u`; `simplifyE` preserves numeric value | a parity or periodicity rule that fires on its own output; a special-value table entry that is wrong (§4.11) |
| `Simplify.Trig` | `expandTrig` output satisfies `isTrigExpanded` and `contractTrig`'s satisfies `isTrigContracted`; each is idempotent and preserves numeric value | a transcribed formula with a wrong sign; a procedure that stops before its normal form (§4.12) |
| `Simplify.Trig` | `simplifyTrig` preserves numeric value wherever the input is defined | a cancellation that is not an identity |
| `Simplify.Numeric` | radical normalization preserves numeric value and is idempotent; two products of rationals and radicals whose radicands are primes below `B` or their powers with equal numeric value normalize identically; `integerRoot n b` is exact exactly on perfect powers; the infinity pass agrees with the extended-real table on every pair from a fixed set of finite and infinite values; for generated infinity-bearing `u`, `u - u`, `2u - u`, `u/u` and `u^0` evaluate to `Indeterminate`, and no evaluation turns an infinity-bearing input finite by cancellation | a sign or branch error in steps 1–3 of §4.15; a table cell wrong; Cohen's identity transformations cancelling an infinity D25 left unabsorbed |
| `Number.Integer` | `m ≡ n·Quotient m n + Mod m n` with `Mod` taking the sign of `n`; `factorInteger` multiplies back and every factor passes `isProbablePrime`; `isProbablePrime` agrees with trial division below 10⁶ | floor-versus-truncate division; a composite witness set |
| `Control` | `Function[x, b][a]` evaluates as `b` with `a` substituted, capture-free on generated nested scopes; `Block` leaves every localized symbol's attributes and its own, down, up and sub values as it found them on normal exit, `Throw`, `Break` and `Abort[]`; `Module`'s fresh names depend only on the initial `KernelState`; after any caught `Throw`, `Break`, `Continue` or `Return`, the recursion depth and fuel budget equal their values before the catching construct, and after an `Abort[]` they equal their values before the top-level input; an uncaught `Throw`, `Break`, `Continue` or `Return` comes back `Hold`-wrapped, and evaluating that result raises nothing | variable capture; a `Block` that leaks on unwind; session-dependent names; depth or fuel leaking through an unwind or an abort; an uncaught `Throw` that fires again when its result is reused (§4.13) |
| `Message` | `Quiet[e]` evaluates to what `e` does; `Check[e, f]` is `f` exactly when `e` generates a message that is neither switched off nor inside a covering `Quiet`; after `Quiet` or `Check` exits by a value, a `Throw` or an `Abort[]`, a message emitted next is shown, and seen by an enclosing `Check`, as it was before | a quiet or check frame leaking through an unwind; a `Check` that reads the queue instead of what was generated (§4.7) |
| `Logic` | `Equal a b` is `True` only when `isZero (a − b)` is `Just True`, and `False` only when it is `Just False` and `a − b` has no free symbol; `x == y` for distinct free `x`, `y` stays unevaluated; `And`/`Or` never evaluate an argument after the deciding one | a comparison that turns "don't know", or "not identically zero", into `False` (§4.14) |
| `Pattern` | soundness: every `σ` from `matchAll p s` satisfies `applySubst σ p ≡ s` modulo attributes, and reading a canonical `Rational[n, d]` as the number, since a fraction is `Rational[n, d]` to every compound pattern (§4.5.1, D37) | the whole matcher, in one line |
| `Pattern` | completeness: `genPattern` output always matches its subject | phases 1–2 over-pruning |
| `Pattern` | for side-condition-free patterns, matching leaves `KernelState` unchanged except for messages | the backtracking rule (§4.5.2) |
| `Pattern` | `matchOne ≡ listToMaybe <$> matchAll` | the observation functions diverging |
| `Pattern` | the `RuleIndex`'s candidates for an expression include every rule that matches it, in table order (§4.5.5) | an index that drops a rule, or reorders specificity |
| `Eval` | `evaluate . evaluate ≡ evaluate` | a non-converging fixed point |
| `Eval` | evaluation under `runKernelPure` is deterministic given the same initial state | hidden `IO` dependence |
| `Syntax` | `parse (pretty e) ≡ Right e`; `parseFullForm (fullForm e) ≡ Right e` | the precedence table and printer disagreeing (§4.10) |
| `Algebra` | ring/field axioms on every coefficient type | the axioms types do not check |
| `Poly` | for `q ≠ 0`, `p * q / q ≡ p`; `gcd p q` divides both, and `gcd * lcm` associates with `p * q` | every GCD rung, uniformly |
| `Poly` | all implemented GCD rungs return associates of one another | rung 4/5 bugs, with rung 3 as reference |
| `Poly.Multi` | operations on operands with different `Vars` agree with the same operations after explicit alignment; `p + q == q + p` across layouts; `fromPolynomial (toPolynomial vs e)` round-trips for any `vs` containing `e`'s variables | reindexing errors, and a fast path that skips alignment it needed (§5.2) |
| `Poly.Factor` | factors multiply back to the input; factoring any factor returns it unchanged | recombination errors |
| `Zero` | `Just True` ⇒ the test evaluator gives 0 at random points; `Just False` ⇒ it gives nonzero somewhere | the soundness bugs §5.6 exists to prevent |
| `Calculus` | `D` agrees with finite differences of the test evaluator | sign and chain-rule errors |
| `Groebner` | every input reduces to 0 modulo the basis; all S-polynomials of basis pairs reduce to 0. As built at 3d, in each of the three orders, over ideals of two or three random polynomials in up to three variables: also that the basis is reduced, monic and ascending, the same under all three selection strategies and fixed by a second run, that each element reduces to 0 modulo the inputs' basis, and that `divide`'s quotients and remainder sum back to its input with the remainder irreducible | Buchberger's criterion, as a property |
| `Summation` | Gosper's antidifference `T` satisfies `T(n+1) − T(n) ≡ t(n)`: checked as `r(n) y(n+1) − y(n) = 1`, exactly, over terms constructed summable — over ℚ and over ℚ(a) — which must be found, and over random ratios, whose answers when found must satisfy it | the self-verifying trick, one section early |
| `Integrate` | `D (integrate f) ≡ f`: checked exactly in ℚ(x), not by `isZero`, which cannot see through a `RootSum`. The rational part is differentiated as a quotient, and each logarithmic term is the trace from ℚ(x)[t]/(R) to ℚ(x) of `t S_x/S`, `S` inverted modulo `R` and the trace of `tʲ` the power sum of `R`'s roots by Newton's identities, so no algebraic number is built. Over generated rational functions, and over denominators that are powers of random factors | everything |
| `Matrix` | over integer matrices and matrices polynomial in one parameter, square of size up to 5: `Det[a.b] ≡ Det[a] Det[b]`; `Det` by elimination equals `Det` by minor expansion; `a.Inverse[a] ≡ IdentityMatrix[n]` when `Det[a] ≠ 0`; `a.LinearSolve[a, b] ≡ b`; `MatrixRank[a] + Length[NullSpace[a]]` is the number of columns; `RowReduce` is idempotent and its non-zero rows span the same space | the elimination's exact divisions, and the pivot test |
| `VectorCalculus` | over generated scalar and vector fields of elementary functions in three variables: `Curl[Grad[f]] ≡ 0`, `Div[Curl[v]] ≡ 0` and `Div[Grad[f]] ≡ Laplacian[f]`, each `isZero`-`Just True` | the operators against each other, through `D` |

Where a row says `≡` between results of different algorithms, it means `isZero (a − b) == Just True`;
`Nothing` is reported as inconclusive, not as a pass.

**Stage 3 is testable because it is self-verifying.** Differentiating an antiderivative, differencing
an antidifference, and the S-test for a Gröbner basis each check an expensive algorithm with a cheap
one, so those tests can be generated rather than hand-written.

**Determinism.** CI passes a fixed `--quickcheck-replay` seed and prints it on failure. The nightly
job (§2.8, D45) runs a random seed, drawn and printed first, at ten times the count; a failure
there becomes a regression case (§7.4) with the seed recorded, or, when the law itself was wrong, a
fix to the law.

### 7.4 Regression tests

`tasty-golden`, over a text corpus:

```
test/regress/
  0001-orderless-flatten-collect.in
  0001-orderless-flatten-collect.expected
  0002-builtin-upvalue-beats-user-downvalue.in
  0002-builtin-upvalue-beats-user-downvalue.expected
  ...
```

Each `.in` is a script of FullForm expressions, one per line. A whole-line WL comment `(* … *)` is
not an input, so a case can cite its source. Each `.expected` is **§7.9's format**, which
`runScript` adopted when it landed: `Out[k]: <FullForm>`, or `Out[k]: -` for `Null`, then one
`Message[k]: symbol::tag` line per message. The corpus adapter therefore needs no translation.
Trace cases add `Trace[k]: <step>: <FullForm>` lines before each output, indented by depth (§4.4). `Test/Golden.hs` discovers cases with `findByExtension` and runs them through
`Cassini.Script.runScript` (§4.10), so a case exercises the FullForm reader, the evaluator and the
printer together, and adding one is adding two files. FullForm, not pretty output, so that printer
improvements invalidate nothing.

**The protocol** (also CLAUDE.md rule 5):

1. **Every fixed bug adds a numbered case, in the same commit as the fix.** The four-way ladder, the
   `Flat`/`Listable`/`Orderless` order and the matcher's phase order are all things a
   plausible-looking refactor breaks silently.
2. **Goldens are read before they are accepted.** `--accept` makes it trivial to enshrine a bug; a
   person reads the diff, and the commit message says why the new output is right.
3. **Cases are named for the behaviour, not the bug** — `0002-builtin-upvalue-beats-user-downvalue`,
   not `0002-issue-17`.

**One test-only builtin.** Every golden case runs against the standard builtins plus a built-in
upvalue on ``Test`up``, which answers `"builtin upvalue"` for any expression with a ``Test`up[…]``
argument. 1a's builtins have no upvalue of their own, and
`0002-builtin-upvalue-beats-user-downvalue` needs one. `Test/Golden.hs` installs it through
`runScriptWith`. The unit test of the rung order installs one built-in rule on each rung the same
way.

**Golden evaluation traces.** A second set, `test/trace/`, records the *step sequence* for chosen
expressions:
which of the thirteen steps fired, in order, and the expression after each. A refactor that reorders
`Flat` and `Orderless` gives correct-looking answers for most inputs and a visibly wrong trace for
all of them.

**Seeded corpus.** Every §7.2 worked example that spans more than one module goes in as a golden case
from the start, so the suite has something to regress against before the first bug. The trace set
seeds with the `Trace` inputs of *Evaluation of Expressions* that 1a's builtins cover. Its outputs
are images, so those traces were read by hand against the page's prose.

### 7.5 Differential testing against external systems

`cassini-oracle` runs Cassini and an external CAS on the same inputs and compares. It **skips** when
the external is absent, so it never breaks a clean checkout. The pattern is Ishii's — shell out to a
trusted implementation from inside a property, where the property cannot be stated internally
(`references/papers/haskell/ishii2018_*.pdf` §3.2, with Singular for Gröbner bases).

| External | Compares | Notes |
| :--- | :--- | :--- |
| Mathics3 | evaluator semantics, attributes, rule precedence | the closest thing to a reference implementation of the language |
| SymPy | simplification, factorization, integration | different normal forms, so compared semantically |
| Singular | Gröbner bases | Ishii's choice, and the fastest correct reference |

**Comparison is semantic.** Two CASs rarely agree on printed form, so the oracle checks
`isZero (ours - theirs)` and reports `Nothing` as inconclusive, for human review, not as failure. A
suite that cries wolf gets turned off.

Two structural divergences from WL are deliberate, and a reader of a Mathics3 transcript will meet
them first: `Sin[x]/Cos[x]` is not rewritten to `Tan[x]` (D16), and `x + Infinity` stays a sum
instead of absorbing `x` (§4.15, D25). Where a rational multiple of π lands is not one of them:
§4.11 follows WL 15.0.1 for constant arguments and for sums (D39), though what Mathics3 does with
either is for the first oracle run. The
second is not absorbed by semantic comparison, since `isZero` cannot prove `x + Infinity` equal to
`Infinity`; the oracle harness whitelists it. Neither is a bug. The second would be one
without §4.15's guards, which stop Cohen's cancellations from turning the unabsorbed term into a
finite answer; an oracle case where WL says `Indeterminate` and this system says a number is a
bug, not a whitelisted divergence.

Smaller divergences follow from the same sections. `Sin[π/12]` and the other special values at
denominators 5, 10 and 12 stay unevaluated (§4.11). `2^(1/2)·3^(1/2)` does not become
`6^(1/2)`, and `(1/2)·6^(1/2)` stays as it is (§4.15, D24). And comparisons that WL decides
numerically, such as `Sqrt[2] == 1` and `Pi > 3`, stay unevaluated (§4.14, D9, D15). `isZero`
cannot equate either side of any of these, so semantic comparison does not absorb them, and the
harness whitelists all three kinds. Two more are structural and listed per case: an uncaught
`Return[expr]` comes back as `Hold[Return[expr]]` where WL prints it unheld (§4.13), and
`f[x_] := f[x + 1]` ends at the recursion limit where WL's ends at the iteration limit (D30).

**The externals arrive with the milestones they check** (§10): Mathics3 with 1a, SymPy with 2a,
Singular with 3d.

**The Singular side, as built at 3d.** `oracle/sympy/groebner.in` runs through SymPy's side like
the other SymPy scripts, its `groebner` and `reduced` writing a basis as WL writes it (§6.5).
When `CASSINI_SINGULAR` names a Singular executable, the same script runs again with each
`GroebnerBasis` computed by Singular's `std` under `option(redSB)`, in the ring of the variables
with `lp`, `Dp` or `dp` for the three orders; SymPy only reads its answer. Singular is a system
package, not a Python one, so it is off unless named, as the other sides are off without their
interpreters.

**The Mathics3 harness, as built at 1a.** `cassini-oracle` runs every script in `oracle/cases/` and
every regression case in `test/regress/` twice. Cassini runs it through `runScript`.
`oracle/mathics_eval.py` runs it in one Mathics3 session, under the interpreter
`CASSINI_MATHICS_PYTHON` names, and writes the same script format (§7.4). Cases that need a
test-only builtin are skipped. Each input gets one verdict:

- **agree:** structurally equal up to `Orderless` order, or a difference that Cassini evaluates
  to 0;
- **disagree:** the difference is a nonzero number, or the message names differ;
- **inconclusive:** anything else. Until 2a's zero test that included every symbolic difference,
  and also an input on which Mathics3 raises a Python exception or runs past 30 seconds. Mathics3
  10.0.1 raises on an endless own-value chain (`RecursionError`), and its `Part` assignment fails
  on a list of indices. The limit is the driver's own `SIGALRM`: Mathics3's `evaluate` takes a
  `timeout` and never starts a timer, so until the control-flow track's review one input that
  iterated (`Nest[f, x, 2^64]`) held the suite up for minutes and lost its whole case's output.

`oracle/divergences.txt` lists known disagreements by case and input. Its reason is a D-number, or
`Mathics3` where Mathics3 departs from WL. Such an entry cites the corpus case documenting WL's
answer, or says the answer is from memory. Only an unlisted disagreement fails the suite. When the
harness first ran, over 127 inputs, 107 agreed, 15 were listed and 5 were inconclusive, all from
Mathics3's own failures; §10 has the counts at each milestone's completion.
Eleven of those 15 were Mathics3 departing from WL's documented behaviour (`Protect`'s result,
`Evaluate` inside `Hold`, `Power[x, y, z]`, `argx`). That is why the corpus is the higher authority
for 1a's builtins.

**The SymPy harness, as built at 2a.** `oracle/sympy_eval.py` reads FullForm calls of the
polynomial builtins, translates their arguments (numbers, symbols, `Plus`, `Times`, `Power`,
`Rational`, `Sin`, `Cos`, `E`) and runs SymPy's `gcd`, `cancel`, `together`, `resultant`,
`discriminant`, `sqf`, `coeff` or `degree`, under `CASSINI_SYMPY_PYTHON` or else the Mathics3
interpreter, which has SymPy as a dependency. Its cases are `oracle/sympy/`, and each side skips
alone when its system is absent. SymPy's normal forms are not WL's, so its runs compare outputs
alone, never messages, and almost always semantically. **The semantic comparison became `Equal`**
for both externals at 2a: `True`, which is `isZero` of the difference (§5.6), agrees, where until
then only a difference that evaluated to 0 did. Its first run: 37 SymPy inputs, all agreeing.
`Cancel`, `Together` and `FactorSquareFree` only rewrite into an equal expression, so `Equal` alone
cannot fail them: one that returned its argument would agree on every input. So in SymPy's runs
equal outputs disagree where ours is the input's sole argument as evaluated and theirs is not
(`leftAsArgument` in `test-support/Test/Script.hs`). Mathics3's runs do not check it: they compare
the regression cases, where a no-op is often WL's own answer, and Mathics3 leaving a call such as
`TrigExpand[Hold[…]]` unevaluated is equal to ours once evaluated; nine inputs would disagree there
on WL's side.

The Rubi problem corpus is the aspirational end state for `Integrate`; its size and timings are
vendor-reported figures recorded in `notes/cas-haskell.md`, not measurements of this system. §7.8
imports its test suite, which is a static corpus and not an oracle: the answers are already written
down.

### 7.6 Doctests

Every exported function with non-obvious behaviour carries a runnable Haddock example, and those
examples are tests — cheap, and the fix for expression examples that go stale when the normal form
changes. They run on every commit (§2.8, step 4).

**They are not a test-suite stanza: the risk this section carried was real.** `doctest`
interprets sources through the GHC API, and nothing hands an executable cabal's `mixins`
renaming, without which `Prelude` does not resolve to `Cassini.Prelude`. Of the two ways of
borrowing cabal's own flags, `cabal repl --with-compiler=doctest` fails: cabal then builds the
`cassini-prelude` dependency with doctest as its compiler (*unrecognized option
`--make'*). `cabal repl --with-repl=doctest lib:cassini-core`, which cabal 3.16 added for this purpose,
swaps the program only for the repl session and works. Answered on the first build, with doctest
0.25.0.

`--repl-options=-Wno-missing-export-lists` is needed because each example's `import` line is
compiled as an interactive module, which has no export list. The flag is the session's, not a
module's, so §2.4's rule that the warning set is not relaxed per module still holds. Imports an
example needs beyond its module's own go in a `-- $setup` block.

### 7.7 Coverage

HPC via `cabal test --enable-coverage`, reported but **not gated on a percentage**: the matcher's
branch count is dominated by combinatorial cases that a handful of tests reach and a hundred more
would not improve. The checked signals are *uncovered top-level functions*, and *uncovered branches
in `Cassini.Eval` and `Cassini.Simplify.Automatic`*, where an unexercised branch is alarming.

### 7.8 Imported corpora

Other systems have already written down thousands of expected results for the language and the
algorithms this design implements. They were computed before this implementation existed, which is
§7.2's reason for trusting worked examples, at a scale no hand harvest reaches. They are also other
systems' opinions, so they arrive with a scope rule, a divergence manifest and a ratchet; without
those they are a wall of red, and a suite that is mostly red gets turned off.

| Corpus | Holds | Disposition | Joins at (§10) |
| :--- | :--- | :--- | :--- |
| Expreduce, `expreduce/resources/*.m` | `ESameTest[expected, expr]` cases, grouped by builtin, inline with its definitions | vendored | 1c |
| The Rubi test suite, `RuleBasedIntegration/MathematicaSyntaxTestSuite` | `{integrand, x, steps, answer}` | `0 Independent test suites/` vendored, as `corpus/vendor/rubi/` at 3b; the rest fetched, for size, at the same commit | 3b; the full suite 3c |
| Mathics3, `test/` | `check_evaluation(input, expected)` pytest calls | fetched | 1c |
| SymPy's test suite | Python asserts | generated: a script run under SymPy writes chosen cases out as WL, and its output is vendored | 2a, 2b |
| Wolfram's documentation examples | the reference pages' input and output cells | extracted from the documentation notebooks that come with a licence, never committed (§7.9) | W; runs from 1a |

**Disposition follows licence** (D26); the licences are recorded per system in
`notes/cas-haskell-bibliography.md` §5. A permissively licensed corpus is *vendored*: copied into
`corpus/vendor/<source>/` at a pinned upstream commit, with the upstream `LICENSE` beside it and a
`SOURCE` file naming the commit and the command that fetched it. Any other corpus is *fetched*:
`corpus/fetch.sh` clones it at its pinned commit into gitignored `corpus/fetched/`, and the suite
skips a source that is absent, as `cassini-oracle` does. A corpus too large to vendor is fetched
whatever its licence. Of a fetched corpus, the repository holds only case IDs.

Not taken: Symja's and Maxima's test files, which cover the ground of Mathics3's and SymPy's; and
FriCAS's `.input` files, which are sessions without asserted results.

```
corpus/
  Main.hs                     -- the cassini-corpus driver
  Test/Corpus/<Source>.hs     -- one adapter per corpus: its format to sessions
  fetch.sh                    -- pinned clones of the fetched corpora
  tools/                      -- extractors that run outside cabal (§7.9, SymPy's generator)
  vendor/<source>/            -- committed, each with LICENSE and SOURCE
  fetched/                    -- gitignored
  wolfram-docs/               -- gitignored (§7.9)
  passing/<source>.txt        -- the ratchet: IDs of the cases known to pass
  divergences.txt             -- case ID, and the D-number (or "pending §N") that explains it
```

The tools are Python scripts: the Wolfram documentation extractor (§7.9), Mathics3's pytest reader
and SymPy's generator. None is a cabal dependency (§11.1): they produce data, and the suite reads
data.

**Expected values given as printed text are normalized by their own system.** Mathics3's are
strings such as `"34 / 15"`, which parse to `Times[34, Power[15, -1]]`, not `Rational[34, 15]`. Its
extractor therefore runs under Mathics3, reading the test files with Python's `ast` rather than
importing them, and has Mathics3 parse and evaluate each expected string once and write FullForm.
§7.9 applies the same kind of normalization to Wolfram's outputs, restricted there to arithmetic. Normalizing with Cassini's own
evaluator would let a bug reproduce on both sides and pass. Some Mathics3 cases carry a note that
Mathics3 departs from WMA; those are dropped, since they document Mathics3 rather than the language.

**An adapter turns a corpus into sessions.** A session is a sequence of inputs, each with an
optional expected output and expected messages, evaluated in one fresh kernel; that is §7.4's golden
format, so the same `runScript` runs it. A case ID is stable and carries no content: source, file,
position, as in `expreduce/pattern/MatchQ/7` or `wolfram/With/BasicExamples/2`.

**The scope rule** keeps a young system from drowning. A case is *in scope* when every `System``
symbol it mentions is defined in the `Cassini.Builtins` registry and, while D9 stands, it holds no
inexact number; the rest are counted and not run.
Scope grows by itself as builtins land, and in-scope over total, per source, is the report's
headline: it is how much of the language the system claims.

**The ratchet** replaces pass/fail. `cassini-corpus` fails when an in-scope case listed in
`passing/` fails. A case that newly passes is reported, and a person adds it to the list after
reading it, with the same discipline as goldens (§7.4). A case that fails for a deliberate reason
goes in `divergences.txt` with its D-number and is reported as a divergence, not a failure; this is
§7.5's whitelist, kept per case. When a D-number is answered, its divergence entries are
re-examined in the same change.

**A failure can also be scheduled.** Triage meets cases whose behaviour a later milestone or track
implements: radicals and infinities are §4.15's, but their pages mention only 1a's builtins, so
they are in scope at 1a. They are not divergences, and leaving them unlisted would hide them among
failures nobody has looked at. So `divergences.txt` also takes the reason `pending §N`, naming the
section whose work implements the behaviour. The report counts these entries with the
divergences. When that work lands, its pending entries are re-examined in the same change, and
each is either removed or turned into a D-number.

**Comparison, per corpus:**

- **Expreduce, Mathics3, Wolfram documentation: structural.** Actual and expected FullForm must be
  identical up to the order of arguments under `Orderless` heads. Both sides are put in canonical
  order without evaluating either: the order is D8's known divergence, and not worth an entry per
  case. Messages compare by `symbol::tag`, never by text.
- **Rubi: semantic.** `D` of Cassini's answer, minus the integrand, must be `isZero`-`Just True`, as
  in §7.5. The corpus's own answer is not compared; two correct antiderivatives can differ by a
  constant and routinely differ in form. The step count is ignored. A case whose answer needs a D21
  function is out of scope by the scope rule, not a failure, when its integrand mentions one; when
  only the answer does, it is reported as unsolved, not failed.
- **Rubi, as built at 3b**, is not yet a `cassini-corpus` source. Milestone 3b's criterion is about
  one class, the rational functions over ℚ, and is all of them, not a ratchet: so
  `test/Test/Cassini/Integrate.hs` reads the vendored independent suites in `cassini-test`, takes
  every integrand that is a rational function of its variable over ℚ (271 of the 1,869 problems,
  a count SymPy's own reading of the files agrees with, pinned with it), and checks `D ∘ ∫ ≡ id` on
  each exactly, by §7.3's `Integrate` row, as well as that the builtin answers and, where its answer
  has no `RootSum`, that `Together` of its derivative minus the integrand is 0. A problem
  commented out upstream, on one line or inside a comment of several, is not read. The semantic
  comparison above, as a source with a ratchet, is 3c's, whose rules reach beyond one class.
- **Rubi, the full suite, from 3c**, is a `cassini-corpus` source. At the vendored commit it holds
  72,253 problems in 215 files, counted as `cassini-test` counts the independent suites. That is the
  1,869 vendored problems, and 70,384 more in eight folders filed by Rubi's rule families: algebraic
  functions (25,697), exponentials (965), logarithms (3,085), trigonometric functions (22,472),
  inverse trigonometric (4,585), hyperbolic (5,079), inverse hyperbolic (6,552) and special
  functions (1,949). `corpus/fetch.sh` clones the repository at that commit into
  `corpus/fetched/rubi/`; the vendored folder is read from `corpus/vendor/rubi/`, so it runs
  without a fetch. A case ID is the folder path upstream (the vendored problems keep
  `0 Independent test suites`), the file without its `.m` and the problem's index in it, counted from 1 over the problems read, so
  a problem commented out upstream takes none, with each
  space written as `_`, because `passing/` and `divergences.txt` end an ID at the first space:
  `rubi/4_Trig_functions/4.1_Sine/4.1.1.1_(a+b_sin)^n/12`. Each problem is one session,
  `Integrate[integrand, x]`, compared semantically as above under the corpus's five-second limit;
  an answer holding a `RootSum` is checked the same way, since `isZero` reads `D` of one through
  its traces (§5.6's layer 2″). **Until PR 42's review** `isZero` could not, and such an answer was
  checked as §7.3's `Integrate` row checks one, exactly in ℚ(x), when it was the answer
  `Integrate`'s rational case writes, and was *undecided* otherwise. That check integrated the
  integrand again and never read the answer, so it needed a test-only export from
  `Cassini.Builtins.Calculus` to tell whose answer it was, and it could not read an answer the
  tier-1 rules wrote around a `RootSum`, or one with a parameter, `(a x + b)/(1 + x^2)` (D57).
  Reading the answer removed both.
  A problem the ratchet holds as solved runs instead under a grace limit of four times that,
  twenty seconds, because wall clock on a shared runner varies from run to run (D27 records the
  five-second limit moving counts) and a solved problem near the limit would otherwise fail the
  ratchet at random; noise is a fraction of the limit, and a fourfold slowdown is not noise.
  The run reports each problem in one of five ways, and a sixth, *not run*, past D58's budget:
  - out of scope, by the scope rule, applied to the integrand alone;
  - *unsolved*, left unevaluated, or answered with a D21 function or past its limit;
  - *solved*, with its answer checked; a ratchet problem solved past five seconds and within the
    grace limit is also counted *slow*, which is reported and does not fail;
  - *undecided*, with an answer whose check `isZero` cannot decide, returning `Nothing`;
  - *failed*, with an answer that is wrong.

  A failure is a bug and is never listed in `divergences.txt`. An undecided problem is not a
  failure, for §7.5's reason, that a suite which cries wolf gets turned off, and is not listed
  either: it is a gap in the zero test, not in `Integrate`, and the target is none. Each is a case
  for `isZero`'s layers (§5.6) to come to decide, and the per-folder undecided counts are reported
  beside the solved ones. Solved over in-scope, per folder, is this source's headline, beside the
  scope rule's in-scope over total, and the ratchet holds the solved IDs: a solved problem that
  becomes anything else fails the ratchet, undecided and past the grace limit included, except
  *not run*, which D58 reports in its own count. Speed is gated by the benchmarks (§8), not here. The check in `cassini-test` stays: it
  covers the rational class completely, and the ratchet holds only what has passed. The nightly
  cost of the full run is D58's.
- **Rubi, as built at 3c.** `corpus/Test/Corpus/Rubi.hs` is the source, with a runner of its own:
  a problem is one evaluation, not a session, and its comparison is the check, not a script's
  output. The reader and the check are `test-support/Test/Rubi.hs`, shared with `cassini-test`'s
  rational problems (3b) and `cassini-slow`'s tier-1 list (§10, 3c). The exact check in ℚ(x) of
  `integrateRational`'s result, `test-support/Test/Integrate.hs`, is `cassini-test`'s alone.
  - **The scope rule reads names.** The parser resolves a name the registry does not define to
    `Global``, so a WL function Cassini lacks is recognised by its spelling: a name of more than one
    character that begins with a capital, or `I`. Rubi's parameters are single letters (`a`, `m`,
    `A`, `F`), so none is mistaken. An inexact number does not parse (D9), and a problem that does
    not parse is out of scope, and counted as unreadable; at the vendored commit there is one,
    `x/E^(0.1*x)`, and `--verbose` names it.
  - **`corpus/fetch.sh --rubi`** clones the suite at the vendored commit; without the flag the
    script fetches Mathics3's suite alone, so the nightly corpus job does not pull Rubi in.
  - **Threads.** Problems run on as many threads as the runner has cores (`--jobs N` to say
    otherwise), each in a kernel of its own, so the run is a pool and not a sequence.
  - **Any failed problem fails the run**, listed or not: a failure is a bug and is never a
    divergence, so nothing would be gained by waiting for it to be in the ratchet.
  - **The ratchet** is `corpus/passing/rubi.txt`, the solved IDs. The per-folder table the run
    prints, in scope over total and the five outcomes, is what §10 records.
- **SymPy: structural, or semantic where the generator marks the case**, for results whose normal
  form SymPy does not share with WL (partial-fraction order, factor order, sign normalization).

**Expreduce and Mathics3, as built at 1c.** Both extractors run under Mathics3 and import the
Wolfram extractor's parser and normalizer. A case's input stays the source's own text, read at run
time by Cassini's infix parser, so the corpora test the parser too; a case's scope symbols are those
of every input up to its own, since a session's state carries.

- **Expreduce** is vendored as `corpus/vendor/expreduce/` (`resources/*.m` without the Rubi rule
  files, its `LICENSE`, and a `SOURCE` naming the commit and the commands), and
  `corpus/tools/extract_expreduce.py` writes its sessions to `cases/`, committed with it. Its
  runner evaluates each `Tests`Name` block's `ESimpleExamples`, `EFurtherExamples` and `ETests`
  in order in one state, so each block is a session, split at `EResetState[]`, and each `ESameTest`
  a case; known failures, string tests and inexact tests are not cases. `ESameTest` evaluates both
  sides, and some tests put the call on the expected side, so Mathics3 evaluates the expected value
  fully, as the stand-in for Expreduce. A name the modules define in WL, or one named for Expreduce
  (`ExpreduceOrderlessFn`), is one of its builtins and counts as a `System`` symbol, so a case that
  needs Expreduce's own definitions is out of scope.
- **Mathics3** is fetched by `corpus/fetch.sh` at the commit of its 10.0.1 release and read by
  `corpus/tools/extract_mathics_tests.py` with `ast` into the gitignored `corpus/fetched/mathics/`.
  Each test function's `check_evaluation` cases, in source order, are a session, split where a case
  resets. Dropped: rows and arguments that are not literals, and the cases after one in a session;
  functions that also evaluate outside `check_evaluation`; skipped tests; regular expressions and
  raw strings; and cases whose failure message notes a departure from WMA. The inputs are never run
  in Mathics3, since some create and delete files, so each expected string is evaluated in a session
  where no input has run, unless it names an operation with side effects, which makes it unusable.
  A held expected value is compared there by its printed form, which hides arithmetic's spelling, so
  its arithmetic is normalized as the Wolfram corpus's outputs are.
- Neither names its messages by `symbol::tag`, so neither compares messages; `Null` is written `-`.
- **Divergence reasons grew** at 1c: `§N` for a section's documented choice the source departs
  from (an enumeration order), `Expreduce` or `Mathics3` for a source departing from WL with the
  evidence beside the entry, and `undocumented` for an answer neither the corpus nor Stack Exchange
  shows, where the evaluator's stands. The control-flow track added `stale`: the page shows an
  older release's answer, and WL 15.0.1 gives the evaluator's (`Head[Sequence[a, b]]` is
  `b[Symbol]` since `Head` took a second argument).
- **A session runs only to its last input in scope** (control-flow track). An input past it cannot
  change an output compared, and one that needs a builtin Cassini lacks can loop forever: Mathics3's
  `While[True, If[…, Return[…], i++]]` did, with `Increment` absent, and timed out the session's
  passing cases.

**SymPy, as built at 2a.** SymPy's tests are Python asserts over its own API, so its corpus is
generated rather than extracted: `corpus/tools/generate_sympy.py` holds inputs chosen from
`sympy/polys/tests/test_polytools.py` and `test_rationaltools.py` — the GCD, `cancel`, `together`,
resultant, discriminant and `sqf` tests, 62 cases, each citing its test function — and, run under
SymPy 1.14.0, writes each as a FullForm WL call with SymPy's answer as its expected output. The
output is vendored in `corpus/vendor/sympy/` with SymPy's licence and a `SOURCE` naming the
version and the command. The index gains a seventh column, `structural` or `semantic`; a semantic
case passes when Cassini evaluates `Equal` of the expected and actual outputs to `True`, which is
`isZero` of their difference (§5.6), so SymPy's `(1 + (x + 1)^2)/(x + 1)^2` and WL's expanded
numerator agree, and unless the actual output is the input's argument unchanged where the expected
one is not, as for the oracle (§7.5). A `Together` that returned its input passed all 19 of its
semantic cases before that check and fails them all after it. Its one failure on first run was `cancel((E^(2x) + 2E^x + 1)/(E^x + 1))`, which
§5.1's symbolic powers now read.

**Imported cases do not replace regression cases.** When one catches a bug, the fix still adds a
numbered `test/regress/` case (§7.4): a corpus can be re-pinned, and the regression corpus must not
lose a case when it is.

Each milestone records its in-scope pass count per source on completion (§10), as it records its
benchmark baselines, in `corpus/passing/`'s commit history.

### 7.9 The Wolfram documentation corpus

The reference pages' examples are the largest body of expected WL behaviour there is, written by the
language's owner. They are not open. Wolfram's Terms of Use forbid scraping and bulk downloading its
websites (`references/papers/wolfram-language/wolfram_terms_of_use.html`), and the web pages carry
each output only as an image. **So the corpus is extracted from the documentation notebooks that come
with a Mathematica licence, and is never committed or distributed**
(`references/papers/wolfram-language/wolfram_mathematica_license.html`; D27). A developer who wants
it regenerates it from their own copy, as the `references/` corpus is re-fetched.

**No Wolfram kernel is involved.** `corpus/tools/extract_wolfram_docs.py NOTEBOOK_DIR
corpus/wolfram-docs` is Python, and uses Mathics3 where a kernel would parse and normalize. It:

1. **Finds the reference pages by content.** A page is a notebook whose header cell reads
   `BUILT-IN SYMBOL`, and its symbol is the first word of its window title (`Plus (+)`). Recognizing
   pages by content rather than path lets the extractor read an installation's `Documentation/`
   tree or the unpacked offline documentation installer, whose file names are opaque keys.
2. **Reads each notebook** with a tolerant parser of its `Notebook[…]` expression, after removing
   the file format's backslash-newline line continuations.
3. **Splits the examples into sessions.** After the `PrimaryExamplesSection` cell, a session starts
   at each `ExampleSection` or `ExampleSubsection` heading and at each `ExampleDelimiter`, whose
   content is `$Line = 0`: the documentation's own fresh session. Outputs pair with inputs by
   `CellLabel` (`In[k]:=`, `Out[k]=`), and messages by `During evaluation of In[k]:=`.
4. **Flattens boxes to input text.** `RowBox` joins its tokens with spaces. `SuperscriptBox`,
   `FractionBox`, `SqrtBox` and `RadicalBox` become `^`, `/`, `Sqrt` and a fractional power.
   `StyleBox` and `AdjustmentBox` are transparent. `InterpretationBox` yields its second argument,
   which is the expression itself rather than a display of it. A few long names (`\[ImaginaryI]`,
   `\[ExponentialE]`, `\[LeftDoubleBracket]`) are spelled out. A multi-line input cell is one
   `In[k]` with one `Out[k]`; when every line but the last ends in `;`, it becomes one
   `CompoundExpression`, which has the same value. Every other box is unusable, and the box names
   the reason. That covers graphics, `SubscriptBox`, `TraditionalForm`, grids, summary boxes, and
   `TemplateBox` displays such as `Quantity`, `DateObject` and `Entity`.
5. **Parses the text with Mathics3's parser and writes the input's FullForm.** Inputs are never
   evaluated.
6. **Normalizes each output.** Flattened boxes lose the canonical spelling: the output `1/2` parses
   to `Times[1, Power[2, -1]]`, not `Rational[1, 2]`. So each output is evaluated once in Mathics3,
   with every head except arithmetic (`Plus`, `Times`, `Power`, `Sqrt`, `Rational`, `Complex`,
   `DirectedInfinity`, `List` and a few spellings of them) renamed to an inert copy that keeps only
   the original's `Hold*` attributes. A symbol the example's own inputs give a hold attribute
   (`SetAttributes[h, HoldFirst]`, or `Attributes[h] = {…}`) is `HoldAll` there: Mathics3 does not
   know the page's attributes, and WL's output already evaluated what it did not hold. Only
   arithmetic re-canonicalizes, a held argument stays as displayed, and Mathics3 cannot evaluate
   further an output that WL left unevaluated. An output is unusable in any of these cases:
   - a second evaluation changes it;
   - normalization takes more than five seconds, or Mathics3 raises an error on it;
   - its label names a display form other than `InputForm` or `FullForm` (`Out[k]//MatrixForm=`);
   - it contains a `Module` local such as `x$123`, whose number depends on the history of the kernel
     that built the page (§4.13).
7. **Reads messages as `symbol::tag`** from their `MessageTemplate`. `Print` cells are counted, not
   compared. A page still unfinished after five minutes, which only a hang inside compiled code
   causes, is killed and counted as an extractor failure; `run.txt` lists each one.
8. **Writes** `corpus/wolfram-docs/<Page>/<Section>[/<Subsection>]/<n>.in` and `.expected` for every
   case whose inputs are all usable, plus `index.tsv` for every case and `run.txt` (the counts and
   the reasons, tallied, and the documentation's version). `index.tsv` gives each case's ID,
   status and counts, whether it holds an inexact number, the reasons, and the `System`` symbols
   its inputs and outputs mention, which is what the scope rule (§7.8) reads. Mathics3 files a
   System symbol it does not implement under `Global``, so "System" here means Mathics3's or any
   symbol with a reference page. A System symbol with neither, such as `ChartElementData`, passes
   for a user symbol; triage catches the rare case this lets into scope.

   `<Page>` is the page's own documentation URL, not its title, because a few functions have
   variant pages under one title (`blockchain/BlockchainData-Bitcoin` beside `BlockchainData`).
   Three pages ship twice under one URL; the copy tagged with the `Mathematica` paclet is kept.

**What the adapter translates** (§7.4 fixed the golden format to be this one):

- An expected file numbers its inputs as the documentation page did, so a one-input case can
  hold `Out[67]`. Every input has exactly one `Out` line, so the adapter pairs the *k*-th label
  in order with input *k*.
- Message symbols are written as the notebook displays them, so `Infinity::indet` arrives as
  `\[Infinity]::indet`. That is a normalizer defect, and D27's row records it. The adapter
  rewrites it until the next extractor run fixes it.

A `.in` file holds one FullForm input per line. A `.expected` file holds, for each input, a line
`Out[k]: <FullForm>`, or `Out[k]: -` for an input with no output, or `Out[k]: ?<reason>` for an
unusable output, followed by one `Message[k]: symbol::tag` line per message. §7.4's golden format
is this one, adopted when `runScript` landed.

**The expected outputs are the published outputs, not re-evaluations.** Nothing runs an example's
inputs; the only evaluation is the arithmetic normalization of step 6.

**The normalization is Mathics3's arithmetic, not Wolfram's**; that is the cost of having no kernel
(D27). It is confined to arithmetic applied to what was already a WL fixed point, but it is not the
same system. A normalizer defect surfaces as a case that fails in Cassini and whose expected value,
read against the page, is not what the page shows. Triage then fixes the extractor; it does not add
a divergence entry.

Because the output is FullForm, this corpus runs from 1a, before the infix parser exists. It also
reaches what the web captures could not: a behaviour §4.13–§4.15 takes from prose alone can be
checked against a documented output, wherever the pages carry an example of it. The tutorial
notebooks (*Evaluation of Expressions* and its neighbours) are a second pass, which needs a page
recognizer for tutorials; their examples overlap the §7.2 harvest, which keeps its hand-cited cases.

---

## 8. Benchmarking

### 8.1 Harness

`tasty-bench`: it shares `tasty`'s command line and tree vocabulary, adds nearly no dependencies, and
has baseline comparison, which turns benchmarking from an activity into a gate.

```
bench/
  Main.hs            -- the aggregate suite
  Bench/Core.hs
  Bench/Matcher.hs
  Bench/Eval.hs
  Bench/Simplify.hs
  Bench/Poly.hs
  Bench/EndToEnd.hs
  baseline/          -- committed CSV baselines, one per GHC version
```

Compiled with `-O2` and `-with-rtsopts=-T`, so allocation and residency are reported beside time.
For a term rewriter **allocation is the story**: regressions show up as bytes long before seconds,
and allocation is deterministic for a given compiler and flags, where time is not.

The flags are `--baseline`, `--fail-if-slower`, `--fail-if-faster` and `--csv` (confirmed against
`tasty-bench` 0.5.1). **`--fail-if-slower` thresholds time only**, though the CSV has an allocation
column, so the allocation gate is ours: `bench/check-allocation.py BASELINE CURRENT`, which fails
when a benchmark's `Allocated` exceeds its baseline by more than 10% and by more than 1 KiB (§8.6).
The absolute slack is for the near-zero baselines: several benchmarks allocate nothing per
iteration, or a few bytes of stack growth, and against 0 any allocation is an infinite percentage.
Baselines are named
`ghc-<version>-<hash|intern>.csv`, because the interning flag changes every allocation figure.

**Baselines come from plain `cabal bench`.** The stanza's `-O2` covers the benchmark code only;
the library is built at cabal's default optimization, as in every other build. A library built at
`-O2` (`cabal bench -O2`) can move allocation figures by large factors: on one Stage 0 build,
equality of equal terms built apart allocated 43 bytes per iteration at `-O2` and 512 KiB at the
default, so a baseline from one setting fails the gate under the other. Under the `intern` flag
allocation also varies by a few percent from run to run, with garbage-collection timing, which the
10% threshold absorbs.

**Runs hide tasty's progress display (`--hide-progress`).** The runtime's `allocated_bytes` counts
every thread, and the display allocates on its own thread while a benchmark runs, more the longer
it runs and the slower the machine, so a benchmark of a few milliseconds that allocates little
reads kilobytes more on some runs. canopy's gate, which copies this one, failed on it (2026-12-07):
hiding the display took two such benchmarks' spread over ten runs from 1.2–2.1 KB to about
300 bytes. The end-to-end workload allocates far too much for it to reach the gate, but the
nightly's microbenchmarks, reported against the 1 KiB slack, are where it shows.

### 8.2 Core (Stage 0)

The suite that decides interning (§3.4), and so the first written:

- Construct a large expression tree bottom-up.
- Structural equality on two large equal expressions, and on two differing at the last leaf (the
  case the hash cache should make fast).
- `compareCanonical` on pairs of increasing depth.
- `sortBy compareCanonical` on 10, 100, 1000 arguments.
- `substitute` over a deep tree.
- **An expression-swell proxy**: the expanded form of `(a+b+c+d)^n` built directly with the smart
  constructors, since `Expand` does not exist yet.
- **The A/B**: all of the above with the `intern` flag on and off, on the same inputs — time,
  allocation and residency. Residency is what shows whether the table reclaims.

**The gate** (D2): interning ships if it wins on expression swell on both time and allocation. The
Stage 0 run uses the proxy and is provisional; the decision closes against §8.4's real `Expand`
workload, which arrives with the elementary-functions track (§10), and the numbers are recorded in
§11.2 either way. It closed there, off (D2).

### 8.3 Matcher

Designed to answer specific questions rather than produce a number:

- Syntactic matching, pattern and subject of increasing size.
- Sequence variables: *k* variables against *n* arguments, over a grid, recording **allocation per
  match** as well as time — `MatchT`'s continuation-passing interior degrades by allocating, and time
  alone cannot separate the monad from the search space. This is the measurement D11 turns on.
- Commutative matching at arity 3, 5, 8, 12, with and without phases 1–2, which measures their
  pruning directly.
- An adversarial pair: a linear AC pattern (polynomial) against a non-linear one (NP-complete) at the
  same size.

**The net question** (§4.5.5): sweep the **number of subjects** matched against a fixed pattern set
— 1, 10, 100, 1000, 10000 — for the one-to-one matcher and a prototype net. Run once, record the
crossover, and build the net if and only if the crossover is below the volume the evaluator actually
generates.

**Results at 1b** (2026-10-10; GHC 9.12.4, hash interning, one developer machine; the baselines in
`bench/baseline/` carry every row):

- Syntactic: 3.1 µs at 4 arguments, 41 µs at 64, linear in the pattern.
- Sequence grid: allocation per match is flat, 5.0–5.5 KB and 1.2–1.7 µs once there are more than a
  handful of matches, from 31 matches (`k = 2`, `n = 32`) to 4495 (`k = 4`, `n = 32`). Small cells
  cost more per match (9–20 KB) only because setup is shared by fewer matches. The grid does not
  show `MatchT` degrading with depth or count; see D11.
- Commutative, steps 1–2 on: flat at 17–22 KB from arity 3 to 12. Off: 23 KB to 151 KB, and 6.2 µs to
  41 µs, so at arity 12 the two steps prune by a factor of 7 in both.
- Adversarial, 8 arguments: the linear pattern has 204 matches (1.0 ms) and the non-linear one 12
  (81 µs), at the same 5–7 µs and 16–20 KB per match. At this size the difference is the number of
  matches, not the search for them.
- The net question: §4.5.5.

### 8.4 Evaluator and simplifier

- **Fixed-point convergence**: expressions needing 1, 5, 20 rounds — also the D14 trigger, since
  re-evaluating settled subterms shows up here first.
- **Expression swell**: `Expand` of `(a+b+c+d)^n` for growing `n` — the canonical stress case, and
  where structure sharing pays or does not.
- **Deep `D`**: repeated differentiation of a nested product, which exercises the rule engine
  rather than the arithmetic.
- **`//.` against 10, 100, 1000 rules**.
- **Automatic simplification**: sums and products of 10, 100, 1000 terms, with and without like
  terms, separating sort cost from merge cost. The terms arrive in scrambled order. On that input
  `simplifySum` and `simplifyProduct` are quadratic in the number of distinct operands: SPRDREC-3
  merges one operand at a time into the simplified rest. At 1000 terms that is about 50 ms and
  120 MB, against 1 ms and 3 MB when the terms are alike. The evaluator always reaches them after
  step 9 has sorted the arguments, where each merge stops at the first comparison, so the
  quadratic case is the Haskell API's, not the evaluator's.
- **Results at 1c** (2026-10-11; GHC 9.12.4, hash interning, one developer machine). Deep `D`, the
  `n`th derivative of `f[x] g[x^2] h[x f[x]]` with unknown functions: 4.8 ms and 10 MB at order 2,
  41 ms and 94 MB at 4, 213 ms and 493 MB at 6, growing with the number of product-rule terms, which
  collecting keeps polynomial. `//.` over 40 parts: 0.5 ms at 10 rules, 3.9 ms at 100, 28 ms and
  102 MB at 1000, linear in the rules, since a replacement rule list is tried in order on every part
  and is not indexed as a definition's rules are (§4.5.5).
- **Results at the fidelity track** (2026-11-16; GHC 9.12.4, one developer machine), against 1c's
  baselines, hash interning first and the weak table second. The end-to-end workload: −4.0% and
  −3.2% allocation. Deep `D`: −4.2 to −4.6% and −3.6 to −4.0%. Fixed point: −1.2 to −3.4% and −1.1
  to −3.1%. `//.`: +0.1 to +1.1% and +0.2 to +1.2%. The parts, measured in turn on hash interning:
  D31 alone −0.7%; D30 then +1.8% net of D31 (about +2.5% alone) once the handler's helpers left its
  `where`, and +8 to 9% before (+14% for a first version that wrapped every node's rungs in a
  higher-order operation); D32 then −5.6%. D30's remaining cost is mostly the `tryError` an
  evaluation one off the chain installs (about 1%), and the larger `Env`.
- **Trigonometric expansion**, in two parts, because the obvious one cannot see what it is meant
  to guard. `TrigExpand[Sin[a₁ + … + aₙ]]` for growing `n` is the end-to-end cost, baselined; but
  its output has 2ⁿ⁻¹ terms, so its allocation is exponential under either recursion, and the naive
  recursion's re-expansion adds only about a factor of `n` on top, which a baseline at fixed `n`
  catches as a jump and a curve does not show. The pair recursion is gated separately:
  `expandTrigRules (a₁ + … + aₙ)` alone, before algebraic expansion. With the pair returned, each
  level builds a constant number of new nodes over shared subterms, so allocation is linear in `n`;
  the naive recursion's 2ⁿ⁻¹−1 rule applications make it exponential, and that curve is what the
  gate catches.
- **Results at the elementary-functions track** (2026-11-18; GHC 9.12.4, one developer machine),
  hash interning first and the weak table second. `Expand[(a+b+c+d)^n]`: 4.5 and 8.4 ms at
  `n = 10`, 33 and 63 ms at 20, 108 ms and 194 MiB against 230 ms and 339 MiB at 30 (D2).
  `TrigExpand[Sin[a₁ + … + aₙ]]`: 0.16 ms, 1.0 ms and 6.1 ms at `n = 4, 6, 8`, hash only, growing
  with the 2ⁿ⁻¹ terms. `expandTrigRules` alone: 132 KB, 333 KB, 903 KB and 2.7 MB at
  `n = 8, 16, 32, 64`, which is about `n^1.5`, not the linear allocation predicted above. The
  difference is Cohen's order: O-3 compares the nested sums at each level operand by operand, so
  each comparison costs the level's depth. Before the recursion took the sum's terms as a list
  (§4.12), it was 151 KB to 3.8 MB. The gate is against the exponential naive recursion, which at
  `n = 64` could not finish, and this is far from that. The end-to-end workload allocates 1.0% and
  0.8% less than at the fidelity track's baselines, with `Times` and `Power` now running §4.15's
  passes; it does not grow with this track, as §8.6 plans growth at 2a.
- **`TrigExpand` of a nested product**, `(…((x + a₁ + Sin[b₁ + c]) y₁ + a₂ + …) y₂ …) yₙ`, is the
  bottom-up pass's own cost (§4.12): each level's sum is multiplied out one level up, so a pass that
  re-expanded each node's operands from scratch pays for every level below again. Baselined at
  `n = 10, 20, 40`. Measured when it was added (2026-11-18, hash interning): 1.4 ms, 6.0 ms and
  30 ms, allocating 2.4, 11 and 59 MB; re-expanding from scratch it had been 4.9 ms, 40 ms and
  432 ms, allocating 10 MB, 91 MB and 1.0 GB.

### 8.5 Polynomial

GCD and multiplication across the ladder (§5.4), measured against `poly`'s own operations as a
reference, so "our GCD is slow" can be told apart from "polynomial GCD is slow". Sized to cross the
point where the modular algorithm overtakes subresultant PRS, because that crossover is the
dispatcher's input.

**As built at 2a** (`bench/Bench/Poly.hs`), over rungs 1–3 and `poly`'s own `GcdDomain` and
multiplication, on fixed pseudo-random inputs with a common factor of a third of their degree. In
ℤ[x] the subresultant rung is within 1.5× of `poly`'s GCD at degree 24 (0.32 ms against 0.22) and
4.5× at degree 6, where the PRS's set-up dominates; the Euclidean rung runs only at degree 6, past
which its coefficients explode. `Multi`'s multiplication is 4× `Uni`'s at degree 64. The
trivariate GCDs are run over ℚ and over ℤ on the same inputs, which is D1's measurement: at total
degree 3 the subresultant rung takes 0.079 s over ℚ and 0.039 s over ℤ, and the primitive rung
0.27 s and 0.040 s (§5.4). Before `Q` (§5.3) the same runs over ℚ took 0.31 s and 1.8 s.

`toPolynomial` is measured too, on an expanded `(a + b + c + d + 1)^n` and on a product of powers of
sums (§5.1). Its leaves, the variables, numbers, 0 and 1, are built in the target layout, so every
sum and product meets equal layouts and none is reindexed. Building each in its own layout, as
first built, cost 15 ms and 20 MB for the 1001 terms at `n = 10`; it now costs 9 ms and 17 MB.
`toRationalFunction` builds its leaves the same way.

**At 2b**, all five rungs run on the same inputs, ℤ[x] to degree 96 and ℤ[x, y, z] to total degree
5, the primitive rung only to 24 and 3, past which it takes seconds. In ℤ[x] the subresultant rung
stays ahead: 0.17 ms at degree 24 against Zippel's 0.51 and Brown's 0.54, and 3.0 ms at 96 against
5.9 and 7.3, where `poly`'s own GCD takes 44 ms. In ℤ[x, y, z] the modular rungs are level with
it at total degree 2 (2.7 ms against 3.1 and 3.4), ahead at 3 (7.5 ms and 9.7 against 40), and
far ahead at 5 (45 ms and 42 against 3.2 s and 8 GB allocated). That crossover is the dispatcher's
(§5.4): one variable, subresultant; more, Zippel. Factorization at size is `cassini-slow`'s: each
case there checks its answer and fails past its timeout, at two minutes.

**Gosper's algorithm** (§6.3, `bench/Bench/Summation.hs`), added after 3a so that the changes to
its substrate are measured: one row for each step that has had a cost worth guarding, each input a
case `Test.Cassini.Summation` checks the answer of. Over ℚ, Step 3 is `Σ 1/((k + 1)⋯(k + 300))`
(70 μs, Case 2b with candidates 0 and 299) and a wide gap, `ρ = (n + 1)/(n + 41)` with a solution
of degree 3 (0.63 ms); Step 2 is the dispersion set of nine irreducible quadratics against
themselves shifted by 7 (13 ms, where their resultant has degree 324). Over ℚ(v), every operation
reducing by a multivariate GCD (§5.3), Giambruno and Regev's sum over ℚ(n) takes 42 ms and a
constructed summable ratio over ℚ(a), with two linear factors in each of `P`, `D` and `R`, 0.10 s.
Two rows guard the choice of GCD rung (§5.3): Gosper's sum over ℚ(b, c, d, e), whose GCDs are small
and stay on the subresultant PRS (1.6 ms), and a constructed ratio over ℚ(a, b) with two factors in
`P`, whose GCDs take Zippel's rung (0.5 s; over 120 s without it).

**Rational integration** (§6.5, `bench/Bench/Integrate.hs`), added after 3b: `integrateRational`
on Bronstein's Example 2.5.1 (0.38 ms), `1/(x⁸ + 1)` (0.17 ms, a PRS that skips degrees),
`x²/(x¹⁰ + x³ − x + 1)` (7.8 ms, the PRS over ℚ[t] of a dense denominator of degree 10, which is
where the time goes) and `1/(x² + 1)⁶` (0.24 ms, Hermite reduction over five deflations).

Gröbner bases live in `cassini-slow`, benchmarked on a small fixed set of ideals **with a timeout** —
a double-exponential benchmark without one eventually becomes a hang. The number to watch is the
Buchberger/F4 ratio on the same inputs, not absolute time.

**As built at 3d**, `slow/Test/Ideals.hs` holds eleven ideals over ℚ, each checked against WL
15.0.1's basis size and largest total degree, by `isGroebnerBasis`, and by every input reducing
to 0, under the suite's two-minute timeout. Buchberger with the sugar strategy and the pair criteria
of §6.1, the basis alone, on one machine (2026-12-17):

| Ideal | Order | Basis | Time |
| :--- | :--- | ---: | ---: |
| cyclic-4 | degrevlex, lex | 7, 6 | under 1 ms each |
| katsura-3 | lex | 4 | 1 ms |
| katsura-4 | degrevlex | 13 | 6 ms |
| Cohen Example 8.47 | lex | 2 | under 1 ms |
| cyclic-5 | degrevlex | 20 | 18 ms |
| cyclic-5 | lex | 11 | 28 ms |
| katsura-4 | lex | 5 | 0.12 s |
| katsura-5 | degrevlex | 22 | 56 ms |
| katsura-6 | degrevlex | 41 | 0.83 s |
| cyclic-6 | degrevlex | 45 | 0.71 s |

katsura-5 in lex and cyclic-7 in degrevlex ran past 120 s and are left out; katsura-5 in lex
still does with the pair criteria, with criterion B, in either form, or without. cyclic-7 waits for F4.

**By conversion** (§6.1, 2026-12-28) the suite also holds two bases in lex. Buchberger's criterion is
out of reach on their coefficients, so each is checked to lie in the ideal, and its leading monomials
to leave as many monomials undivided as the quotient's dimension. The sizes and dimensions are
Singular 4.4.1's, by its own `fglm`:

| Ideal, in lex | Basis | Dimension | degrevlex | Conversion |
| :--- | ---: | ---: | ---: | ---: |
| katsura-5 | 6 | 32 | 57 ms | 0.22 s |
| cyclic-6 | 17 | 156 | 0.71 s | 50 ms |

**Two of them are also in `cassini-bench`** (`bench/Bench/Groebner.hs`, 2026-12-28), one for each side
of §6.1's fussy criterion B, from the generators in `test-support/Test/Inputs.hs` that `cassini-slow`
uses. Each figure is the time and the allocation of one basis, under hash interning:

| Ideal, in lex | As built | Without B | B unrestricted |
| :--- | ---: | ---: | ---: |
| cyclic-5 | 18 ms, 59 MB | 28 ms, 83 MB | 18 ms, 50 MB |
| katsura-4 | 0.10 s, 50 MB | 0.11 s, 67 MB | 3.2 s, 182 MB |

Losing B, or its restriction, therefore passes the 10% threshold in the nightly report. Like every
microbenchmark they are advice, not a gate (§8.6); the nightly fails only if one times out. A third
row is katsura-5 in lex by conversion.

### 8.6 End-to-end, and the regression gate

One fixed workload — parse, evaluate and print a script exercising simplification,
differentiation, pattern replacement and polynomial arithmetic — measured as a single number.

**The workload grows by milestone, and the gate is on from 1a** (§10). At 1a it is a FullForm script
of automatic simplification and user rules through `runScript`; 1b adds the pattern builtins over
sequence variables, `Orderless` sums and definitions that need them (43 MB allocated, from 1a's
22 MB); 1c adds infix parsing, printing and differentiation: thirteen infix inputs with pure
functions, user derivatives and repeated and partial `D`, and every output printed by
`Cassini.Syntax.Pretty` (106 MB); and 2a polynomial arithmetic: six infix inputs of
`PolynomialGCD`, `Cancel`, `Together`, `Resultant`, `FactorSquareFree` and an `Equal` that
`isZero`'s layer 3 decides (137 MB under hash interning, 160 MB under the weak table). A gate that waited for the full workload would be off
through Stage 1, the most refactor-heavy stretch of the project. Each extension is a deliberate
baseline regeneration, with the commit message saying what the workload gained.

**This is the number CI gates on.** Microbenchmarks are advisory: noisy, sensitive to compiler and
machine, and gating on them produces flaky builds that get disabled.

- **Allocation is the hard gate**: fail above the committed baseline by more than 10%. Allocation
  does not depend on the machine, so any machine's baseline is valid for the same GHC and flags.
  `check-allocation.py --only All.EndToEnd` restricts the check to this workload. The
  microbenchmarks stay in the same CSV, and in the same baselines, as advice.
- **Time is gated (`--fail-if-slower 10`) only against a baseline produced on the same runner
  class** — generated by a CI job and committed deliberately. A developer-machine baseline would
  make it flaky or meaningless, so until one exists, time is reported, not gated.

Baselines live in `bench/baseline/`, one per GHC version (cross-version comparison is meaningless),
and are regenerated deliberately, with the commit message saying why, **from a complete run**. A
benchmark that times out writes no row, and the 2026-11-29 regeneration kept the old rows for two
that did: `expandTrigRules` over `a1 + … + a32` and `a64` had hung since 2026-11-21, when the
infinity pass's uncached walk arrived (§3.3's `exprFlags`), and CI, which runs EndToEnd alone, did
not see it. So `check-allocation.py` fails a baseline row the run lacks, and the nightly workflow
runs every benchmark under both `intern` settings with `--advisory`, which reports the
microbenchmarks' allocation without gating it and fails only on a timeout or a missing row.

### 8.7 What is not measured

No headline comparison against Mathematica, SymPy or Symbolica. Cross-system performance needs
equivalent workloads and tuning, and a number produced without both is marketing. The oracle suite
(§7.5) uses those systems for *correctness*, which they can answer.

---

## 9. Risks

### 9.1 The five documented ways this fails

`notes/cas-haskell.md` names five failure modes for exactly this project. Each maps to the decision
that addresses it:

| Failure mode | Addressed by |
| :--- | :--- |
| (a) Making the core type-safe and drowning in type-level machinery | §1.1 — untyped kernel, typed algebra, one explicit bridge; §2.6's lint keeps them apart |
| (b) Underestimating automatic simplification | §4.6 — Cohen's full procedure tree, `isASAE` as an executable postcondition, the ASAE-idempotence law (§7.3) |
| (c) Building integration/factorization before the substrate | §5 before §6; §6.2's rational tier depends on §5.4 and §5.5 |
| (d) Ignoring matcher performance until the rule set is large | §4.5.5 — the `RuleIndex` interface from day one; the net built on a measured crossover (§8.3) |
| (e) No memoization or structure sharing | §3.3–§3.4 — cached hashes from day one, interning behind smart constructors with a measured gate; D14 for evaluation memoization |

### 9.2 Risks this design introduces

- **The `unsafePerformIO` intern table**, and the symbol table beside it (§3.2), which has the same
  idiom but no weak references. Mitigations: `Cassini.Core.Intern` exports one function;
  the module is compiled with `-fno-full-laziness -fno-cse`; `Eq` never trusts the table (§3.4), so
  a premature reap or lost race costs sharing, not correctness; both flag settings are tested on
  every commit. Residual risk: a GHC change to weak-pointer behaviour degrading sharing silently —
  which §8.2's residency line is there to notice.
- **`logict` inside `MatchT` under deep backtracking.** `LogicT`'s continuation-passing structure
  over a non-trivial base monad can allocate heavily, and its `forall r` quantification blocks the
  specialization that makes `Eff`'s bind cheap. Mitigation: §8.3's allocation-per-match grid. The
  fallback (D11) has two rungs, cheapest first:

  1. Swap the newtype's interior to `logict-sequence`, whose `Seq`-based representation has
     different asymptotics under left-nested `>>=`. One module, no new correctness burden.
  2. Hand-roll the continuation type, specialized to `Eff es` and `INLINE`d:

     ```haskell
     newtype MatchT es a = MatchT
       { runMatchT :: forall r. (a -> Eff es r -> Eff es r) -> Eff es r -> Eff es r }
     ```

     It must reproduce `liftMatch`, `observeFirst`, `observeAll` and the five instances, and nothing
     else — in particular not `msplit` or fair disjunction, which the §4.5.4 phases never call for.
     A bounded amount of backtracking-monad correctness to own, which is why it is second.

  Both are one-module changes because `MatchT` is a newtype and §2.6's rule 6 confines `logict` to
  its module.
- **Pattern-synonym indirection.** `COMPLETE`-annotated view patterns cost nothing at `-O2` and
  something at `-O0`, slowing the test suite. Accepted: §3.4's reversibility is worth more.
- **The dependency posture.** `relude` + `effectful` + `mixins` is less familiar to Haskell
  contributors than `base` + `mtl`, and lengthens the first build. Accepted for §4.3's payoff: a
  kernel that runs without `IOE`.
- **Cohen's order is not WL's.** `compareCanonical` is Cohen's O-1…O-13, well specified but not what
  Mathematica's `Sort` produces, so the oracle suite will see ordering differences. Mitigation:
  semantic comparison (§7.5); ordering fidelity is a documented non-goal (D8).

### 9.3 The undecidability ceiling, as a design constraint

There is no general algorithm for deciding whether a symbolic expression is zero
(`references/papers/foundations/richardson1968_*.pdf`), so every real simplifier is heuristics with a
best-effort contract. This is not a risk to mitigate but a constraint that shapes three decisions:
`Cassini.Zero` returns `Maybe Bool` and callers must handle `Nothing` (§5.6); canonical forms are
promised only where they exist — rational numbers, polynomials and rational functions in independent
variables (§4.6, §5.2); and `Simplify` is documented as best-effort. The failure prevented is an
incomplete simplifier quietly becoming a *wrong* one by treating "could not prove it non-zero" as
"it is zero".

---

## 10. Milestones

Each milestone has an acceptance criterion that is a *behaviour*, the tests that encode it, and,
where it has them, the numbers it records on completion — benchmark baselines in `bench/baseline/`,
decisions in §11.2.

**Stages are split where one criterion would hide most of the work.** Stage 1 carried one criterion
that exercised a small part of its gating set, and Stage 2 one that said nothing about factorization
or about what a user can type. The milestones within a stage gate in order. **Tracks** are the work
that gates nothing, each stating what it waits for and when it is done. **Milestone W** stands
outside the stages: it builds test data, not code, and gates only in that 1a and later milestones
triage against what it produces.

### Stage 0

**Done when** large expressions can be constructed, compared and traversed at measured cost,
`compareCanonical` passes its order laws, **and the tooling that enforces the rules exists**. The
tooling is here because every later stage is written under it; added afterwards, it is a cleanup of
everything already written.

- Tooling: `cassini.cabal` per §2.4 — the `common` stanzas, the `cassini-prelude` sublibrary and its
  `mixins` (§2.3; a package of its own since the split of §2.1), and the `intern` manual flag selecting §3.4's two source directories;
  `.hlint.yaml` per §2.6, with its fixtures; CI (§2.8) green on steps 1–7 with `-Werror`. Step 8
  arrives with 1a.
- §7.6's doctest risk answered on this first build, and §2.8 step 4 and §7.6 edited to say which
  form survived.
- Tests: the `Number`, `Core.Order`, `Core.Intern`, `Core.Traversal` and `Structure` rows of §7.3,
  under both interning settings, over `Test/Gen.hs`'s `genExpr` and `shrinkExpr`; Cohen's order
  examples as unit tests.
- Benchmark: §8.1's harness and §8.2 in full, with the provisional interning A/B recorded against D2.

**Done 2026-10-04** (PR #10), with CI green on steps 1–7 under `-Werror` in both `intern`
settings. The departures it found are recorded in their sections:
- the warning set (§2.4);
- hlint's extensions (§2.5);
- the unsafety audit (§2.3, §3.2);
- the boot-file cycle and where the traversal instances live (§3.4, §3.6);
- `Ord Expr` and the O-T composition (§3.5);
- heads as subexpressions (§3.7);
- the doctest form (§7.6);
- the provisional D2.

### Milestone W — the Wolfram documentation corpus

Needs the documentation notebooks that come with a Mathematica licence, and Mathics3; it does not
need Cassini or a Wolfram kernel. So it waits for nothing in the code and runs alongside Stage 0. It should: 1a is the first milestone that can use it, and it is more use as
a corpus waiting there than as a corpus assembled afterwards.

**Done when** `extract_wolfram_docs.py` (§7.9) has run over every reference page in the installed
documentation, and `run.txt` accounts for every example on every page: extracted, or unusable with
its reason. The goal is *as many examples as possible*, and this makes it countable. The measure is
coverage of the documentation, not of Cassini: examples with a usable input and output, over all
examples, recorded in D27's row with the Mathematica version.

- The first-run corrections to §7.9's assumed cell styles and structure made, per D27.
- `corpus/wolfram-docs/` confirmed untracked by `git status` after a run.
- The tutorial notebooks' second pass is not gating.

**Done 2026-09-28**, over Mathematica 14.1's documentation. Every example on all 6,552 pages is
extracted or has a recorded reason, with no extractor failures; the counts are in D27's row.

### Stage 1

Three milestones, each a working evaluator a size larger than the last, then tracks.

#### 1a — the evaluator

Attributes (§4.1), the rule tables and ladder (§4.2), the `Kernel` effect and both interpreters
(§4.3), the evaluation sequence (§4.4), the syntactic matcher (§4.5.3, step 1), automatic
simplification (§4.6), messages (§4.7), `Builtins.Arithmetic`, `.Structural` and `.Assign`, and
`Cassini.Syntax.FullForm` with `runScript` (§4.10). The last is here so that the regression corpus
(§7.4) starts with the code it guards. `Builtins.Arithmetic` and `.Structural` were missing from this
list, though the corpus triage below names both and the criterion needs `Plus`.

**Done when** `Plus[a, Plus[b, a]]` flattens, sorts and collects to `2a + b`, and its golden trace
shows step 7 before step 9.

That criterion is four features at once: `Flat` flattening (step 7), `Orderless` sorting (step 9),
Cohen's `Simplify_sum_rec` merge, and the fixed-point loop. Flattening and sorting to `Plus[a, a, b]`
is the easy half; **collecting like terms is automatic simplification proper**, and the half worth
gating on.

- Tests: the `Attributes`, `Rules`, `Simplify` and `Eval` rows of §7.3; the `Syntax` row's FullForm
  half; the `Pattern` rows over syntactic patterns; the Wolfram evaluation traces as golden traces;
  Cohen §3.2's worked simplifications; the seeded corpus (§7.4), including
  `0002-builtin-upvalue-beats-user-downvalue`.
- Benchmark: §8.4's fixed-point and automatic-simplification rows baselined; the §8.6 gate on, over
  its 1a workload.
- The oracle harness (§7.5) arrives here, with Mathics3: evaluator semantics are where it is most
  informative, and where this stage's behaviour is most easily got subtly wrong.
- Corpus: `cassini-corpus` arrives (§7.8) with its scope rule, ratchet and divergence manifest, over
  milestone W's corpus, which is FullForm and so needs no parser. Every in-scope failure on the
  pages of this milestone's builtins (`Builtins.Arithmetic`, `.Assign`, `.Structural`, and the
  attributes) is triaged: passing, a `divergences.txt` entry, or a fix with its regression case.
  The in-scope pass count is recorded.

**Done 2026-10-09** (PR #12), with CI green on steps 1–8 under `-Werror` in both `intern`
settings, step 8's allocation gate included.

Corpus and oracle at completion:

- **Corpus:** 624 of the 111,806 Wolfram documentation cases are in scope. 535 pass and are the
  ratchet; 24 are in `divergences.txt` (D14, D20, D25, D29, and `pending` §4.5.3, §4.11, §4.13 and
  §4.15); 65 fail on pages outside this milestone. 47 of the 624 came into scope when the
  attribute names became `System`` symbols, after a PR review found they were not; their triage
  fixed an evaluator bug (§4.4's settled round), three gaps in `Attributes` and `Unprotect`, and a
  normalizer defect (D27).
- **Oracle:** 173 of 204 inputs agree with Mathics3 10.0.1. 23 are listed and 8 are inconclusive,
  all from Mathics3's own exceptions.

The departures it found are recorded in their sections:

- the three added kernel operations, the idempotent recursion cut, and where depth and fuel live
  (§4.3);
- the skipped settled round, `Evaluate` in a held position, what the trace records, and rule
  conditions (§4.4, D14);
- `MatchOps` open recursion and the `Expr` head constraint (§4.5.1–§4.5.2);
- SPOW-2 and `isASAE` on `0^w`, MPRD's second constant, and D29 (§4.6);
- the golden format and the test-only upvalue (§7.4);
- the oracle harness (§7.5);
- `pending §N` entries and the adapter's translations (§7.8–§7.9, D27);
- the quadratic merge on unsorted input (§8.4);
- D30, WL's `TerminatedEvaluation`.

#### 1b — the matcher

The sequence and commutative matchers (§4.5.3 steps 2–3, §4.5.4), side conditions through the
kernel (§4.5.2), and `Builtins.Pattern`.

**Done when** Krebber's commutative examples match exactly as the source says — including the one
with six candidate mappings and exactly one match — and §4.5.4's `{g[x_], x_, y_}` against
`{g[1], g[2], 2}` finds `x = 2, y = g[1]`.

- Tests: the `Pattern` rows of §7.3 in full, with `genPattern` over `Orderless` heads and sequence
  variables.
- Benchmark: §8.3 in full; the discrimination-net crossover recorded (§4.5.5), and the net built only
  if it says so; allocation per match on the sequence-variable grid recorded against D11.
- Corpus: the Wolfram pages of `Builtins.Pattern` and the pattern objects (`Blank` and its
  sequences, `Condition`, `Alternatives`, `Except`, `Verbatim`, `OneIdentity`) triaged as in 1a.

**Done 2026-10-10** (PR #14). Krebber's four examples are unit tests citing the thesis (§3.3,
§3.3.1 twice, §3.3.2), with §4.5.4's: the six-mapping example finds exactly one match, and
`{g[x_], x_, y_}` finds `x = 2, y = g[1]`. The §7.3 laws run over sequence blanks and heads that are
`Orderless`, `Flat`, both or neither, with the new rule-index row.

Corpus and oracle at completion:

- **Corpus:** 744 of the 111,806 cases are in scope, up from 624. 658 pass and are the ratchet,
  123 of them new; 25 are in `divergences.txt`; 61 fail on pages outside this milestone. Every
  in-scope case on the pages of `Builtins.Pattern` and the pattern objects passes or is listed:
  `RepeatedNull[p, {0, Infinity}]`'s undocumented exception (§4.5.1) and a D27 numbering defect.
  `wolfram/Flat/PropertiesAndRelations/2`, pending §4.5.3 since 1a, passes. The triage fixed
  `Optional` (runs, and binding an absent default unmatched) and `Replace`'s whole-expression
  match, regression cases 0047–0048.
- **Oracle:** 240 of 299 inputs agree with Mathics3 10.0.1; 40 are listed and 19 inconclusive.
  Every 1b input that disagrees is listed with WL's documented answer from the corpus or from
  Stack Exchange, except equal `Orderless` subjects, which are §4.5.4's choice.

The departures it found are recorded in their sections:

- `MatchOps.attributesM`, `matchRule` and `matchRuleOrRun`, and sequence bindings spliced on
  substitution (§4.5.2, regression case 0049, found by the end-to-end workload);
- the sequence objects' ranges, `Flat` runs and `OneIdentity`, and `Optional`'s defaults (§4.5.1);
- WL's enumeration order, and `Flat` rules applying to runs in `ReplaceAll` and definitions but not
  `Replace` (§4.5.3);
- equal subjects as one mapping (§4.5.4);
- the `RuleIndex`, built because the crossover is below one subject (§4.5.5);
- §8.3's results, and D11 measured and not fired.

#### 1c — calculus in the kernel

Pure-function application (§4.13's `Function`), `D` (§4.9), and the rest of §4.10's Stage 1 syntax:
the infix parser, `Cassini.Syntax.Pretty` and the REPL.

**Done when** `D` gets the product and chain rules right through user definitions: `D[f[x] g[x], x]`
gives both product-rule terms, and after `Derivative[1][f] = 3 #^2 &`, `D[f[x^2], x]` evaluates to
`6 x^5`. The criterion uses user-defined derivatives so that it needs neither §4.11's table nor a
built-in function; the `Function` in it is why **pure-function application gates Stage 1** — every
`Derivative` subvalue is one.

- Tests: the `Syntax` row in full; the `Calculus` row over arithmetic expressions (the elementary
  functions join with their track).
- Benchmark: §8.4's deep-`D` and `//.` rows baselined; the §8.6 workload gains parsing, printing and
  differentiation.
- Corpus: with the infix parser, Expreduce (vendored) and Mathics3 (fetched) join `cassini-corpus`
  (§7.8), and every in-scope case from either, over 1a–1c's builtins, is triaged as in 1a. The
  Wolfram pages of `D`, `Derivative` and `Function` are triaged too.

**Done 2026-10-11** (PR #15). `D[f[x] g[x], x]` gives both product-rule terms, and
after `Derivative[1][f] = 3 #^2 &`, `D[f[x^2], x]` is `6 x^5`: regression cases 0055–0056 and the
`Calculus` group's unit tests. The `Syntax` row runs in full, `parse (pretty e) ≡ Right e` over
`genExpr` and over a generator of every operator form; the `Calculus` row compares `D` with central
differences of the test evaluator, which learned the derivatives of its test functions; and the
`Control` row's `Function` law, the capture-free substitution, runs too. Both suites pass under both
`intern` settings, with `-Werror`, `hlint`, `ormolu`, the layering fixtures, the Haddock floor
and the doctests.

Corpus and oracle at completion:

- **Wolfram:** 882 of the 111,806 cases are in scope, up from 744. 797 pass and are the ratchet,
  139 of them new; 32 are in `divergences.txt`; 53 fail on pages outside this milestone. Every
  in-scope case on the pages of `D`, `Derivative`, `Function`, `Slot`, `SlotSequence`,
  `CompoundExpression`, `Out` and `$Line` passes or is listed. Four `pending §4.13` entries for
  `Function` pass and are gone.
- **Expreduce:** 400 of its 2,193 cases are in scope; 382 pass and 18 are listed (D20, D25, D29,
  §4.15, §4.5.3, Expreduce's own departures, `undocumented`).
- **Mathics3:** 103 of its 1,727 cases are in scope; 94 pass and 9 are listed (§4.15, §4.5.3, D36,
  Mathics3's departures, `undocumented`).
- **Oracle:** 297 of 366 inputs agree with Mathics3 10.0.1; 50 are listed and 19 inconclusive,
  none of them new.

The triage fixed `Protect::pssl`, `Symbol["name"]` and `Symbol::symname`, three matcher gaps
(`Rational[n_, d_]`, all-`Optional` compound patterns, `Verbatim` heads) and `ReplaceList`'s
count, regression cases 0059–0070, and it found the extractors' own defects first: a case's scope
must include its session's earlier inputs, `Null` is written `-`, and Mathics3's test functions
are read in source order.

The departures it found are recorded in their sections:

- `substituteFree` beside a literal `substitute`, its two modes, and slots renaming nothing
  (§4.13); `CompoundExpression` ahead of its track (§4.13);
- `D`'s table, `Derivative` unprotected, and `Log` waiting (§4.9, D35);
- the parser's two departures, the printer's round trip, the session's history, `;` and `%`, and
  the loop's interrupts (§4.10, §4.3, D33 answered);
- the matcher's three gaps (§4.5.1);
- the Expreduce and Mathics3 extractors, and the new divergence reasons (§7.8, D34, D36);
- §8.4's deep `D` and `//.` results, and §8.6's workload.

#### Track: fidelity of the built kernel (D30–D32, D37, D45)

Waits for nothing; 1a–1c are built, and this brings them up to what the design now says. It comes
first among the tracks, because the others' regression cases and baselines are recorded on top of
it. **Done when**:

- **The limits (D30).** Both leave `TerminatedEvaluation[…]`: the iteration limit in place, the
  recursion limit by `UTerminated` and `EvaluatePart` (§4.3, §4.4), with its message once per
  runaway. The inputs that fixed the unwinding rule are regression cases, regression case 0010 is
  re-accepted with the commit saying why, and D30's corpus and oracle entries are re-examined:
  what is left should be only the cases where the two systems hit different limits.
- **Rationals as subjects (D37).** `MatchQ[22/7, _[_, _]]` is `True` and `_[_]` does not match;
  regression case 0066 gains them.
- **The baselines move once (D31, D32).** D30 changes the evaluator's allocation, so both
  baselines are regenerated here, and the two changes that were waiting for that ride along: the
  trace flag read once a round (D31, measured), and the rungs' lookups collected once a round
  (D32), which is measured first and kept only if it saves.
- **The nightly job (D45).** A scheduled workflow runs the fast suite on a random QuickCheck seed
  at a larger count, `cassini-corpus` over the vendored Expreduce corpus and the fetched Mathics3
  one, and `cassini-oracle`, with Mathics3 installed at the pinned 10.0.1. `cassini-slow` joins it
  when it has a test (2b).

Not in it: D38's equal `Orderless` subjects, which trades WL's counts against Krebber's
enumeration and is still open.

**Done 2026-11-17.** Both limits leave `TerminatedEvaluation[…]` (regression cases 0010, 0011,
0077 and 0079), and a fraction is `Rational[n, d]` to every compound pattern (0066, 0072). Both suites pass
under both `intern` settings with `-Werror`, `hlint`, `ormolu`, the layering fixtures, the Haddock
floor and the doctests, and on four random seeds at the nightly's count.

- **D30's rule was wrong, and is corrected** (§4.3): the evaluation replaced is the second on the
  path to the cut that leaves the standard chain, not the first. The answer of 2026-11-11 was read
  from probes sent through the Wolfram Cloud MCP several lines to a call, which evaluates them
  inside an evaluation of its own; some forty probes sent one input per call fit the corrected
  rule, and the old answers reproduce only the other way.
- **Corpus and oracle:** the corpus counts do not move (882 in scope, 797 passing, 32 listed, 53
  failing out of this milestone's pages; Expreduce and Mathics3 as at 1c). Of D30's two entries,
  one stays D30 and one, an older-language output, is now `§4.3`. The oracle: 320 of 430 inputs
  agree with Mathics3 10.0.1, 85 are listed and 25 inconclusive, none new. Mathics3 aborts an input
  at `$RecursionLimit` and keeps the atom reading of a fraction, so the new cases are listed as its
  departures, with WL 15.0.1's answers in the cases.
- **The baselines moved once**, with D31 and D32 taken: the end-to-end workload allocates 4.0% less
  under hash interning and 3.2% less under the weak table than at 1c's baselines (§8.4).
- **The nightly job** is `.github/workflows/nightly.yml` (§2.8). Running the suite at its count
  first found the `Calculus` row's finite-difference law failing about one run in a thousand on
  its own truncation error; the law now extrapolates and discards points it cannot judge.

The departures it found are recorded in their sections:

- `EvaluateRhs`, the chain carried in the handler's `Reader`, and the catch only one off the chain
  (§4.3); the handler's helpers at top level (§4.3);
- the rungs' lookups after step 9, not at step 2 (D32, regression case 0078).

#### Track: elementary functions (§4.11–§4.12)

Waits for 1c. **Done when** Cohen's Examples 7.15–7.18 simplify to 0, Fig. 7.9's rows reproduce as
§4.11 specifies, and §4.11's periodicity rule reproduces WL's answers for `Sin`, `Cos` and `Tan` of
`x + kπ/12` (D39) — and, once 2a has landed, when `isZero` returns `Just True` for
`Sin[x]^2 + Cos[x]^2 - 1`.

- Tests: the `Simplify.Elementary` and `Simplify.Trig` rows of §7.3; the `Calculus` row over
  elementary expressions; the §7.2 harvest from `cohen2002_*.pdf` ch. 7.
- Benchmark: §8.4's trigonometric expansion, baselined; §8.4's expression swell on `Expand`, which is
  `Cassini.Simplify.Rational`'s `algebraicExpand` (§4.12) and so arrives with this track. **D2 closes
  here**, on that workload, not at a stage boundary.
- Corpus: every corpus's in-scope cases for `Builtins.Elementary` and `Builtins.Simplify`, triaged.
  Expect D16, D18, D19 and D20 to account for most divergence entries here; one that none of them
  explains is a finding.

**Done 2026-11-18, but for the clause that waited for 2a, which closed with 2a on 2026-11-29:
`isZero` returns `Just True` for `Sin[x]^2 + Cos[x]^2 - 1` by layer 3′, a unit test in
`Test.Cassini.Zero`.** Cohen's Examples 7.15 and 7.16 contract
to 0, 7.17 simplifies to 0 by expansion then contraction while contraction alone leaves Cohen's
three terms, and 7.18's difference simplifies to 0 while its left side alone is unchanged, as the
appraisal says. Fig. 7.9's rows reproduce as §4.11 specifies, and `Sin`, `Cos` and `Tan` of
`x + kπ/12` agree with WL 15.0.1 for every `k` (D39). `isZero` does not exist before 2a, so its
clause is open; `Simplify[Sin[x]^2 + Cos[x]^2 - 1]` is already 0. Both suites pass under both
`intern` settings with `-Werror`, `hlint`, `ormolu`, the layering fixtures, the Haddock floor and
the doctests. The whole fast suite passes at the nightly's count of 1,000 tests a law on four
random seeds under both settings, and on CI's fixed seed. One `-f intern` run during development
failed without its output being kept; it did not recur in any later run, which the
nightly will keep watching.

- **Tests.** The `Simplify.Elementary` row, with coverage that most inputs are defined and each
  family of rules fires; the `Simplify.Trig` rows; the radical half of the `Simplify.Numeric` row;
  the `Calculus` row over elementary expressions; and a law that the evaluator and `simplifyE`
  agree. 282 unit tests hold 306 of WL 15.0.1's answers, through the Wolfram Cloud MCP: the circular
  functions at every tabled multiple of π, the inverses at every value their tables emit, the
  hyperbolic values at 0, the logarithm, parity, Fig. 7.9's rows, and the `x + kπ/12` table.
  Cohen's chapter 6 and 7 examples are unit tests, cited.
- **Benchmarks.** §8.4's `Expand` swell and both trigonometric expansions are baselined, and D2
  closes on the swell: interning stays off.
- **Corpus.** The Wolfram corpus has 1,096 cases in scope (882 at the fidelity track), 950
  passing, 94 listed and 52 failing, all 52 from before the track (53 at the fidelity track);
  Expreduce 436, 416 and 20; Mathics3 116, 99 and 17. 193 newly passing cases were read and added,
  and five `pending` entries pass and are gone. Every failure the track brought into scope is
  listed: D16 21, D17 4, D19 2, D20 2, D27 2, §4.12 2, Mathics3's normalizer 6 (it spells
  `1/Sqrt[3]` as `Sqrt[3]/3`), and D48 38, the WL features on these pages no track builds. D18
  explained none: no case needed a real-only identity. The oracle: 495 inputs, 373 agree with
  Mathics3 10.0.1, 97 listed and 25 inconclusive, as before, with none disagreeing; the 40 new
  inputs are `oracle/cases/elementary.in`, and its eight that Mathics3 cannot settle are listed with
  WL's answers.

The departures it found are recorded in their sections:

- the two-argument `Log`, and the poles of `ArcSec` and `ArcCsc` at 0 (§4.11);
- `simplifyE` built a node at a time, without revisiting reused subterms (§4.11);
- a numeric denominator distributed by `Simplify`, `Expand_trig_rules` on a list of terms, and
  `Simplify`'s cost stated as its contract (§4.12);
- §4.15's radicals built here, with `B = 1024` (§4.15, D24), and WL keeping `Sqrt[2/3]` whole,
  which step 2 does not (D49, open);
- `expandTrigRules`' allocation near `n^1.5`, not linear (§8.4).

#### Track: control flow, logic, numbers and lists (§4.13–§4.15)

Waits for 1c. **Done when** its §7.3 rows pass and the regression corpus pins the behaviours §4.13
takes from prose alone (a `Return` inside `If` in a compound body; an uncaught `Return` at the top;
the uncaught-`Throw` message and its `Hold` wrapper; whether `Block` localizes attributes; whether a
pure function catches `Return`) and §4.15's infinity rows. Each was checked against WL 15.0.1 on
2026-11-11, and §4.13 and §4.15 now say what it answered; the regression cases pin those answers.

`Equal` is done here over §4.8's rational-only `isZero`, and gets stronger at 2a with no change to
`Cassini.Builtins.Logic`: `(x + 1)^2 == x^2 + 2 x + 1` stays unevaluated until then, which is
§4.14's contract working, not a gap in it.

- Also here, each answered on 2026-11-11: message control, with `General::stop` (§4.7, D42), whose
  §7.3 row is the `Message` one, and whose third-repeat rule means re-reading every golden and
  corpus entry with a message repeated in one input; `Print` and the output queue (§4.7, D40); `Clear` and
  `ClearAll` (§4.13, D41); and `Cassini.Builtins.List`'s first builtins (§2.2, D44), which ride
  with `Table`. The list builtins were chosen by measurement over the Wolfram corpus's 65,608
  usable exact cases, of which 882 are in scope now. This track's control, logic and integer
  builtins alone bring that to 1,357, the list builtins to 1,676 and the message builtins to 1,699 (computed from `index.tsv`
  and the registry's names on 2026-11-11; in scope is not passing). The count is recorded again
  when the track lands.
- Corpus: every corpus's in-scope cases for `Builtins.Control`, `.Logic`, `.Integer` and `.List`, triaged.
  Each behaviour listed above as taken from prose alone is checked against milestone W's corpus
  where a page documents it, and a regression case that disagrees with a documented output is
  corrected, not whitelisted.

**Done 2026-11-25.** The §7.3 rows pass: the `Control` row in full, `Message`, `Logic`,
`Number.Integer`, and the infinity half of `Simplify.Numeric`, each at the nightly's count of 1,000
tests a law as well as CI's. Regression cases 0092–0108 pin the behaviours §4.13 takes from prose
(a `Return` inside `If` in a compound body, an uncaught `Return` and `Throw` at the top, `Block`
localizing attributes, a pure function not catching `Return`), §4.15's infinity rows, and §4.7's
message control, each with the answer WL 15.0.1 gave on 2026-11-11; none disagreed with a
documented output. `Equal` stands on the rational layer, and `(x + 1)^2 == x^2 + 2 x + 1` stays.
Both suites pass under both `intern` settings with `-Werror`, `hlint`, `ormolu`, the layering
fixtures, the Haddock floor and the doctests, and the end-to-end workload's allocation is within
the gate (+1.0% under hash interning and +0.7% under the weak table, against the
elementary-functions track's baselines, which stand).

- **Corpus.** With the track's builtins defined, 2,047 Wolfram cases are in scope, where D44's
  measurement predicted 1,699: the list builtins' pages bring their own examples in, beyond the
  cases D44 counted. 1,719 pass (950 at the elementary-functions track), 276 are listed and 52
  fail, all 52 from before the track. Expreduce: 830 in scope, 771 passing, 59 listed; Mathics3:
  222, 205 and 17. 1,231 newly passing cases were added after a person read a sample of them;
  sixteen `pending §4.15` entries pass and are gone, as is `wolfram/Sequence/PossibleIssues/1` from
  the ratchet (it shows an older release's `Head::argx`; WL 15.0.1 has `Head[expr, h]`). The track's
  listings: D53 83 (the forms it does not build, below), §4.14 44 (Boolean simplification, chiefly
  Expreduce's `Simplify` of logic), D9 30, `pending §6.3` 29 (symbolic and infinite `Sum` and
  `Product`), D18 10, D27 9, D34 6, D20 5, Mathics3 4, §4.15 3, and one or two each of `stale`,
  Expreduce, D42, D29, §4.13, D36, §4.3, §4.10 and §3.5.
- **Oracle.** 745 inputs: 573 agree with Mathics3 10.0.1, 131 are listed and 41 inconclusive, as
  many as before the track; none disagree. The new inputs are `oracle/cases/control.in` and the
  regression cases; every new listing is a D-number, §4.13's held `Return`, or a Mathics3
  departure with WL's answer beside it.

The departures it found are recorded in their sections:

- message text resolved at emission, `Print` on the message queue, and results settled inside a
  scope (§4.7);
- iterators localizing once per loop, `Do` to `Infinity`, `Table`'s bare count, malformed locals,
  `Clear` over lists and names, `Protected` before `Locked`, and the head of a left-hand side
  evaluated, a 1a bug (§4.13, regression case 0106);
- `Equal`'s quiet difference and `Indeterminate`, chains, and `And`/`Or` keeping repeats (§4.14);
- cancellation through numeric multiples of sums, `DirectedInfinity`'s normalization, the integer
  identities that need no assumption, and WL's `Numerator` and `Denominator` (§4.15);
- D50 answered; D53 opened;
- the corpus runner stopping at a session's last input in scope, and the `stale` reason (§7.8).

### Stage 2

#### 2a — the substrate

`Cassini.Algebra.Class`, `Poly.Uni`, `Poly.Multi`, `Poly.Convert`, GCD rungs 1–3 with content and
primitive part (§5.4), `Poly.Resultant`, squarefree decomposition (§5.5 step 1), and `isZero`'s
layers 2 and 3 (§5.6); layer 3′ lands when both 2a and the elementary track have. **With their
builtins**: `PolynomialGCD`, `Cancel`, `Together`, `Resultant`, `Discriminant`, `Coefficient`,
`Exponent`, `Variables` and `FactorSquareFree`, in the result forms §6.5 fixes. A stage whose work
reaches a user only a stage later has no user-visible way to be wrong in the meantime.

**Done when** multivariate GCD and content/primitive part are correct on non-trivial inputs — the
worked examples of `geddes_czapor_labahn1992_*.pdf` ch. 7 as unit tests — and `isZero` never returns
`Just` wrongly; visibly, `Cancel[(x^2 - 1)/(x - 1)]` is `1 + x` and `(x + 1)^2 == x^2 + 2 x + 1` is
`True`.

- Tests: the `Algebra`, `Poly`, `Poly.Multi` and `Zero` rows of §7.3, including GCD-ladder agreement
  over rungs 1–3, which is what makes rungs 4 and 5 safe to add.
- Benchmark: §8.5 over rungs 1–3, against `poly`'s own operations; D1 checked against the profile;
  the §8.6 workload gains polynomial arithmetic.
- The oracle gains SymPy.
- Corpus: SymPy's generated cases for GCD, `Cancel`, `Together`, resultants and squarefree
  decomposition vendored (§7.8); they and the Wolfram pages of this milestone's builtins are
  triaged.

**Done 2026-11-29.** Geddes et al.'s ch. 7 examples are unit tests: Knuth's pair's Euclidean,
primitive and subresultant PRSs (Examples 7.3, 7.4, 7.6, with 7.6's printed sign corrected, §5.4),
7.7's zero resultant, 7.15's GCD over ℤ, and 7.16's and 7.17's GCDs in ℤ[x, y, z], by every rung.
`isZero` never returned `Just` wrongly in §7.3's `Zero` row at 1,000 tests on four random seeds;
`Cancel[(x^2 - 1)/(x - 1)]` is `1 + x` and `(x + 1)^2 == x^2 + 2 x + 1` is `True`, which WL 15.0.1
leaves unevaluated (D54). The elementary track's last clause closed: `Sin[x]^2 + Cos[x]^2 - 1` is
`Just True` by layer 3′. Both suites pass under both `intern` settings with `-Werror`, `hlint`,
`ormolu`, the layering fixtures, the Haddock floor and the doctests.

- **Tests.** The `Algebra` row over `Integer`, `Rational`, `Uni` and `Multi`, with `UnitNormal`'s
  laws; the `Poly` rows, the rungs agreeing as one normal GCD and with `poly`'s over ℤ, and the ℤ
  route agreeing with the generic one; the `Poly.Multi` row; squarefree decomposition multiplying
  back with squarefree, pairwise coprime factors; the `Zero` row; and 173 of WL 15.0.1's answers
  for the nine builtins, through the Wolfram Cloud MCP, with two pinned departures.
- **Benchmarks.** §8.5 as recorded there, and D1 checked against `perf` and kept, with the ladder
  moved onto ℤ for ℚ inputs (§5.4); D13's trigger did not fire. Every existing benchmark is within
  the gate; the §8.6 workload gained polynomial arithmetic and both baselines were regenerated. Two
  rows, `expandTrigRules alone` at 32 and 64 terms, run past tasty-bench's 100-second timeout on
  this machine, on the milestone's parent commit too, and keep their earlier baselines.
- **Oracle.** 875 inputs: 690 agree, 137 are listed and 48 inconclusive, none disagreeing; the one
  new inconclusive, `Variables`' order (D8), is listed after the run. SymPy
  arrived, with `oracle/sympy/`'s 37 inputs all agreeing, and the semantic comparison became
  `Equal`. The new Mathics3 inputs are `oracle/cases/polynomial.in` and regression cases
  0121–0123.
- **Corpus.** Wolfram: 2,126 cases in scope (2,047 at the control-flow track), 1,787 passing, 287
  listed, 52 failing, all 52 from before; Expreduce 917, 853 and 64; Mathics3 222, 205 and 17;
  SymPy, new, 62 and all 62. 69 Wolfram, 82 Expreduce and 62 SymPy cases were added after a person
  read them. Listed: D54 1, D55 10, `Expreduce` 4 (`Exponent` of a rational function, which WL
  leaves), `Mathics3` 1 and §4.11 1; `wolfram/Riffle/BasicExamples/2`, which PR 33 fixed, left D53.

The departures it found are recorded in their sections:

- `Ord Expr`, through a boot file (§3.5);
- the bridge's expanded reading, its rational reading, and symbolic powers (§5.1);
- the `Multi` record beside its instances, and layout-dependent normalization (§5.2);
- `UnitNormal` as the whole of `Cassini.Algebra.Class` (§5.3);
- rung 1 as the Euclidean PRS, the book's sign, and the ladder over ℤ for ℚ (§5.4);
- the free-symbol test and the infinity guard in `isZero` (§5.6);
- the builtins' result forms (§6.5); SymPy in the oracle and the corpus (§7.5, §7.8);
- D1 and D13 checked; D54 and D55 opened.

#### 2b — modular methods and factorization

GCD rungs 4–5 (§5.4), and factorization over ℤ (§5.5 steps 2–4), with `Factor`, `Factor[…, Modulus
-> p]` and `Apart`, by §5.5's partial-fraction procedure (D43). Multivariate factorization (§5.5's
last paragraph) is a follow-on, not gating.

**Done when** `Factor` over ℤ[x] multiplies back and returns every factor unchanged when factoring it
again, and rungs 4–5 return associates of rung 3's answers.

**Stopping after §5.5 steps 1–2 is allowed, and is a decision**, recorded in this section with
integer `Factor` limited to the rational-root interim — §5.5 says why that prefix is where the
schedule slips.

- Tests: the `Poly.Factor` row of §7.3; the `Poly` rows over all five rungs.
- Benchmark: §8.5 across the ladder, with the subresultant/modular crossover recorded for the
  dispatcher; factorization at size in `cassini-slow`.
- Corpus: SymPy's generated factorization cases and the Wolfram pages of `Factor` and `Apart`,
  triaged.

**Done 2026-12-04**, past the allowed stop: steps 1–4 for ℤ[x], and several variables by Kronecker
substitution rather than as a follow-on (§5.5). `Factor` over ℤ[x] multiplies back and factors each
of its factors to itself, at 100 tests a run of the `Poly.Factor` row and 5,000 once; so do 𝔽ₚ's,
at 2, 3 and 101, and ℚ's in several variables. Rungs 4 and 5 return rung 3's normal GCD exactly, in
the `Poly` rows over ℤ[x] and ℤ[x, y, z], in Geddes et al. Examples 7.16 and 7.17, and in
`cassini-slow` at total degree 4; Brown's and Zippel's agree at 7. Every check passes under both
`intern` settings with `-Werror`: `cassini-test`, `hlint`, `ormolu`, the layering fixtures, the
common stanzas, the Haddock floor and the doctests.

- **Tests.** The `Algebra` row's ring and unit laws over `Fp 7`, `Uni (Fp 2)` and `Uni (Fp 3)`; the
  `Poly.Factor` row as above; vzGG's Examples 14.5 (distinct- and equal-degree factorization over
  𝔽₃), 15.4 (recombination modulo 6473) and 15.8 (`x⁴ − 1` lifted to ℤ/625), and Geddes et al.'s
  Example 8.16, irreducible, as unit tests; and 115 of WL 15.0.1's answers for `Factor` and `Apart`,
  with five pinned departures (§6.5). Regression cases 0141–0148. The run at 5,000 tests found
  two bugs that 100 did not: recombination's constant-term pretest, applied when `f(0)` is 0, kept
  `x` inside another factor (0147); and the modular image's division test, taken against the
  primitive parts with the contents' GCD in the candidate, looped forever when that GCD had
  positive degree in the last variable (0148).
- **Benchmarks.** §8.5 as recorded there, the crossover making the dispatcher (§5.4). The §8.6
  workload is within the gate, +0.7% and +0.4% allocation, so the baselines stand; the new §8.5 rows
  are reported, not gated. `cassini-slow` is new, eight cases in about a minute, and nightly (D45).
- **Oracle.** 1,027 inputs: 824 agree, 145 are listed and 58 inconclusive, none disagreeing. The
  new Mathics3 inputs are regression cases 0141–0148; the one new listing is 0145's `Exponent`,
  which Mathics3 gets wrong as this evaluator did.
- **Corpus.** Wolfram: 2,191 cases in scope, 1,813 passing, 326 listed, 52 failing, all 52 from
  before; Expreduce 922, 855 and 67; Mathics3 230, 212 and 18; SymPy 80 and all 80, 18 of them new:
  `Factor` and `Apart` from `test_polytools.py` and `test_partfrac.py`, `test_factor_large`'s powers
  of huge exponent among them. 26 Wolfram, 2 Expreduce, 7 Mathics3 and 18 SymPy cases were added
  after a person read them. Listed: D56 29, D43 4, D55 1, D48 1, and `Mathics3` 8, seven of them its
  normalizer writing `1/(4 (1 + x))` as `1/(4 + 4 x)`, which WL's own FullForm, checked, does not.
  The `Modulus` symbol's arrival brought every page's `Modulus` example into scope, and two of them
  were wrong answers from 2a's builtins, not missing options: `PolynomialGCD` and `Exponent` read
  the option as an operand (0145). A third, from the Mathics3 session `Apart` brought in, was
  `Coefficient` of a number (0146).

The departures it found are recorded in their sections:

- `Fp` and the `withPrime` reflection (§2.2, §5.5);
- the modular rungs' lex leading monomial, `ModularCoefficient`, and the dispatcher (§5.4);
- Berlekamp not built, the Frobenius matrix, quadratic Hensel lifting on a tree, Kronecker
  substitution with its shortcuts and limits (§5.5);
- `Factor`'s and `Apart`'s result forms, and options left unevaluated (§6.5);
- `cassini-slow` (§7.1, §8.5, D45);
- D43 and D55 answered and deferred again; D56 opened.

### Stage 3

**Deliberately partial.** Four independent milestones, each worth reaching alone, in the order
recommended: cheapest first, and each after the one whose machinery it reuses. None gates another
except as stated.

#### 3a — Gosper (§6.3)

Waits for 2a. **Done when** `Cassini.Summation.Gosper` reproduces the worked examples of
`petkovsek_wilf_zeilberger1996_*.pdf`'s Gosper chapter, including those with no hypergeometric
antidifference, and its `Summation` row passes. This is the library milestone: the `Sum` surface
form for a symbolic bound needs `Pochhammer`/`Gamma`, and so fires D21.

**Done 2026-12-07.** `Cassini.Summation.Gosper` reproduces every worked example of the Gosper chapter
of `petkovsek_wilf_zeilberger1996_*.pdf` but one, as unit tests: Examples 5.2.1, 5.3.2 and 5.4.1,
the factorization and the degree candidates compared exactly; 5.5.1, `Σ k!`, and §5.5's
`Σ Binomial[n, k]` over ℚ(n), the two with no hypergeometric antidifference, `Nothing`; 5.5.2; and
§5.5's sessions, `(−1)^k Binomial[n, k]` over ℚ(n), AMM problem 10229 over ℚ(m), `Binomial[2n,
n]/4^n` summed one to four times, the induction step over ℚ(s), Gosper's own sum over ℚ(b, c, d,
e), Maple's `Σ 4^k/Binomial[2k, k]` and Giambruno and Regev's sum over ℚ(n), each answer `y`
checked against (5.2.2) and, where the book's closed form fixes it, against that. The one not
reproduced is Example 5.3.1, integer roots over ℚ(√2), an algebraic field there is not (§6.3). The
`Summation` row passes, at 100 tests a run and 1,000 on three seeds. Every check passes under both
`intern` settings with `-Werror`: `cassini-test`, `hlint`, `ormolu`, the layering fixtures, the
common stanzas, the Haddock floor and the doctests.

- **Tests.** The `Summation` row (§7.3): constructed summable ratios over ℚ and over ℚ(a), each
  answer found and satisfying (5.2.2), and random ratios over ℚ, any answer found satisfying it;
  about 16% of those are summable. The `Algebra` row gains `Frac`. The ℚ(a) property draws at most
  one linear factor each where the ℚ one draws two: with two it took 35 s a run, every operation in
  ℚ(a) reducing by a multivariate GCD (§5.3).
- **No oracle or corpus work**: the milestone names none, and nothing a user types reaches Gosper
  until the `Sum` builtin does. Benchmarks came after it, to measure its follow-ups (§8.5).

The departures it found are recorded in their sections:

- `Frac`, ℚ(v₁, …, vₖ) as a coefficient field (§2.2, §5.3);
- Gosper over a `SummationField`, Step 2 by factorization over ℚ and at points over
  ℚ(v₁, …, vₖ), Step 3's free unknowns, and the algebraic case not built (§6.3);
- the `Summation` row checked as (5.2.2), exactly (§7.3);
- D21 answered and deferred again.

#### 3b — rational integration (§6.2 tier 2)

Waits for 2a. `integrateRational`, `RootSum` (§6.5) with `D` distributing over it, and `Integrate`
dispatching to it. **Done when** `integrateRational` is complete for rational functions, verified by
the `Integrate` row (`D ∘ ∫ ≡ id`) over generated rational functions and by Bronstein ch. 2's worked
examples. `RootSum` resolves to explicit logarithms only as far as factorization over ℚ reaches:
the rational-root interim before 2b, full `Factor` after. The rational integrands of the Rubi test
suite's independent suites (§7.8) are all solved, each checked by `D ∘ ∫ ≡ id`: a complete
algorithm has no excuse on a problem in its class.

**Done 2026-12-09.** `Cassini.Integrate.Rational` integrates every rational function over ℚ, and
the `Integrate` row passes, at 100 tests a run and 1,000 on three seeds, over generated rational
functions and over denominators with repeated factors, each answer checked exactly. Bronstein ch.
2's worked examples reproduce as unit tests: 2.1.2's rational part; 2.1.3's integral with no
`√−1` in it, `log x − log(x² + 1)/2`; 2.2.1's and 2.2.3's Hermite reductions, the classical one's
`g` and Mack's; 2.4.1 and 2.5.1's resultant, `45796 (4t² + 1)³`, and argument
`x³ + 2αx² − 3x − 4α`; and 2.5.2's whole answer. The chapter's other worked examples run other
algorithms on the same integrands (Horowitz–Ostrogradsky, Czichowski, full partial fractions,
Rioboo's real form), none of them built, and those integrands' answers pass `D ∘ ∫ ≡ id`. All 271
rational integrands over ℚ of the Rubi suite's independent suites are solved, each checked
exactly, by the library and through the builtin. `RootSum` resolves to logarithms at the rational
roots of its polynomial, by `Factor`'s factorization, and `D` distributes over it. Every check
passes under both `intern` settings with `-Werror`: `cassini-test`, `hlint`, `ormolu`, the
layering fixtures, the common stanzas, the Haddock floor and the doctests; the corpus ratchet gains
twelve Wolfram cases, two of them real passes (`FreeQ/Applications/2`, `Apart/Applications/1`).

- **Tests.** `test/Test/Cassini/Integrate.hs`: the `Integrate` row (§7.3), the worked examples, the
  builtins' forms (§6.5), and the Rubi suite's rational integrands (§7.8), whose counts are pinned
  so that a reader that stops recognising a problem fails rather than shrinks the test.
- **A bug the Rubi check found**: `Together` left a sum with no denominator as written, so
  `Together[D[ans, x] - f]` was not 0 for a polynomial integrand. Regression case 0154.
- **No benchmarks, oracle or corpus triage**: the milestone names none. The Wolfram `Integrate`
  pages are in scope now, and their failures are the tier-1 rule set's to triage (3c).

The departures it found are recorded in their sections:

- the result type over `Q`, Mack's Hermite reduction, and `S` primitive in `x` and monic modulo
  `Qᵢ` (§6.2);
- `Integrate`'s and `RootSum`'s forms, and what WL has that they do not (§6.5, D57);
- the `Integrate` row checked exactly in ℚ(x) (§7.3);
- the Rubi suite vendored, and checked in `cassini-test` rather than as a ratchet (§7.8).

#### 3c — the tier-1 rule set (§6.2 tier 1)

Waits for 1b and the elementary track. **Done when** `Cassini.Integrate.Rules` solves a committed
problem list — **written before the rules**, drawn from the Rubi test suite (§7.8) for the
families §6.2 names — with each answer checked by `D ∘ ∫ ≡ id` in `cassini-slow`. The number solved
is the recorded number; conditional answers such as `∫xⁿ` wait on D22. The full Rubi suite also
joins `cassini-corpus` (§7.8) under its ratchet, with no failed problem. Its solved, undecided
and in-scope counts per folder are recorded here, against which every later milestone or track
that changes `Integrate` records its own.

**Done 2026-12-10.** The problem list is `slow/tier1-problems.txt`, committed before the rules: the
346 problems of the vendored independent suites that `slow/Test/Tier1.hs` classifies as tier 1's,
18 polynomial, 33 with one linear denominator, 42 exponential, 28 logarithmic and 225
trigonometric, the classifier pinned against the list. Before the rules, rational integration
solved 42 of them. **The recorded number is 341 of 346**, none undecided and none failed; the five
unsolved need `PolyLog` (D21), `∫ x Tan[x]` among them. Reaching it took two layers of `isZero`
(§5.6, 3‴ and 3″; PR 42's review folded 3″ into 3′), without which right answers were undecided.

The full Rubi suite, with `corpus/passing/rubi.txt` holding the 9,092 solved, ran in 275 s on eight
threads, none past the budget and none failed. In scope is over all problems in the folder;
*slow* counts ratchet problems past five seconds (D58):

| Folder | In scope | Solved | Undecided | Unsolved | Slow |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 0 Independent test suites | 1,864 / 1,869 | 696 | 1 | 1,167 | 0 |
| 1 Algebraic functions | 25,623 / 25,697 | 5,780 | 90 | 19,753 | 4 |
| 2 Exponentials | 960 / 965 | 49 | 0 | 911 | 0 |
| 3 Logarithms | 3,051 / 3,085 | 44 | 0 | 3,007 | 0 |
| 4 Trig functions | 20,554 / 22,472 | 2,523 | 376 | 17,655 | 10 |
| 5 Inverse trig functions | 4,105 / 4,585 | 0 | 0 | 4,105 | 0 |
| 6 Hyperbolic functions | 4,764 / 5,079 | 0 | 0 | 4,764 | 0 |
| 7 Inverse hyperbolic functions | 1 / 6,552 | 0 | 0 | 1 | 0 |
| 8 Special functions | 97 / 1,949 | 0 | 0 | 97 | 0 |
| **Total** | **61,019 / 72,253** | **9,092** | **467** | **51,460** | **14** |

The 467 undecided are `isZero`'s gaps (§5.6), of two kinds: a rational integrand with
parameters, answered with a `RootSum` that §7.8's exact check over ℚ cannot read; and sines and
cosines of `c + d x` in high powers or with arguments in a ratio, `Sin[a + b x]` beside
`Sin[2 a + 2 b x]`, which 3″ reads as independent and 3′ skips for its budget. That budget is the
gap: the check of `∫ Sin[a + b x]^3 Sin[2 a + 2 b x]^3`, undecided, is 0 under `Simplify`,
which has no budget. Folder 7's scope
was one problem because no inverse hyperbolic function was defined then (they are since
2026-12-30, below), so their names looked System's and were out of scope; the same holds for most
of folder 8. A problem solved within five
seconds on one run and not on another is why the ratchet's grace limit exists: 14 such ran past
five seconds here, all inside twenty.

**After PR 42's review** the ratchet holds 9,175. §5.6's layer 2″ reads a `RootSum` through its
trace, so the first kind of undecided is gone: 83 problems newly solved, 81 of them in folder 1,
whose undecided fell from 90 to 9, one in folder 0 (`(a x + b)/(1 + x^2)`, D57) and one in folder 4.
Two of the 83, checked again in WL 15.0.1 by `FullSimplify` of `D` of the answer minus the
integrand, are 0 there too. The second kind remains.

**From 2026-12-25** the ratchet holds 9,188, and folder 1 has no undecided problem. Its last nine were
symbolic powers such as `x^m (a + b x^(2 + 2 m))^3`, whose answers had exponents such as
`1 + m + 2 (2 + 2 m)`, which did not cancel against the integrand's. SINTPOW-4's departure (§4.6)
writes `5 + 5 m`. One more, in folder 4, is `∫ Sec[c + d x]^2 Sin[c + d x]^2 (a + a Sin[c + d x])^2`,
which takes about five seconds, so only some runs solved it before the ratchet's limit applied to it.

The Wolfram documentation corpus (§7.9), extracted from 14.1, gains ten cases: the integration
examples of `Sin`, `Cos`, `Tan`, `Exp` and `Log`, `Integrate`'s first basic example, and four
more of `Integrate`'s, each equal to the documented output. No ratchet case of any source broke.

**On 2026-12-27** the Rubi ratchet gained 25 problems, 3 in folder 1 and 22 in folder 4, solved close
to the time limit, so that only some runs counted them: they take from three to nine seconds, nearly
all of it in the check and not in `Integrate`, and one outside the ratchet has five. The 23 more that take from ten to
twenty are left out, since the grace limit would not cover them on a slower run.

- **Tests.** `cassini-test` checks that every rule reads, three answers against WL 15.0.1, and one
  integrand per family by `D ∘ ∫ ≡ id`; `test/Test/Cassini/Zero.hs` covers the two new layers.
- **No bug fixed, so no regression case**: the run found no failed problem, and the rules and
  layers are new behaviour.
- **No benchmark**: the milestone names none. Loading the rules into `standardState` moved the
  end-to-end workload's allocation by +0.3%, and the `Integrate` group's by none.

The departures it found are recorded in their sections:

- rules one per method rather than Rubi's one per integrand shape, the private head and its
  vocabulary, and tier 2 first (§6.2);
- the forms the rules give, and a parameter in a linear denominator now integrated (§6.5, D57);
- the zero test's layers 3‴ and 3″ (§5.6);
- the Rubi source's own runner, its scope by names, and failure on any failed problem (§7.8);
- the generic answer kept (D22).

#### 3d — side relations (§6.1)

Buchberger, `GroebnerBasis` and `PolynomialReduce`. Waits for 2a. **Done when**
`PolynomialReduce[x^2 + y^2 + x, {x^2 + y^2 - 1}, {x, y}]` gives quotients `{1}` and remainder
`x + 1`, Cohen ch. 8's worked examples of simplification with side relations reproduce, and the
`Groebner` row passes. Reaching `Simplify` itself waits on D17.

- Benchmark: §8.5's Gröbner ideals in `cassini-slow`, with their timeout. The oracle gains Singular.
- Corpus: the Wolfram pages of `GroebnerBasis` and `PolynomialReduce`, triaged. Basis order and
  normalization follow WL's documented outputs or carry a divergence entry.

**Done 2026-12-13.** `Cassini.Groebner` is Buchberger with both criteria and the sugar strategy,
giving the reduced basis, and Cohen's reduction with quotients; `GroebnerBasis` and
`PolynomialReduce` are its builtins, in WL 15.0.1's forms (§6.5). `PolynomialReduce[x^2 + y^2 +
x, {x^2 + y^2 - 1}, {x, y}]` is `{{1}, 1 + x}`. Every worked example of Cohen's chapter 8 with a
computed answer reproduces (Examples 8.1–8.59), as does the `Groebner` row, at 1000 tests in each
order.

- **Tests.** `test/Test/Cassini/Groebner.hs`: the `Groebner` row (§7.3), Cohen's examples, and 63
  answers of WL 15.0.1 through the builtins.
- **A misprint in the source**: Cohen's Example 8.2 prints `(8.10)` without its `+ 982`; WL agrees
  with the computation, and `references/papers/textbooks/CLAUDE.md` records it.
- **Benchmark**: §8.5's table, in `cassini-slow`. The normal strategy's blow-up in lex is why sugar
  is the default (§6.1).
- **Oracle**: `oracle/sympy/groebner.in` against SymPy, and against Singular when it is named
  (§7.5). All 20 inputs agree with SymPy, and Singular's 13 bases (Singular 4.4.1, Arch's
  `extra/singular`) are identical to SymPy's.
- **Corpus**: 19 in scope of the two pages' 36 cases; 16 pass, and three are divergences: a weight
  matrix and `ParameterVariables` (§6.5), and a stale answer from 14.1's variable order. With
  `Modulus/Scope/3` and one case each of `PolynomialQuotient`'s and `PolynomialRemainder`'s pages,
  19 join the ratchet. No ratchet case of any source broke.
- **D17 considered, not answered**: `PolynomialReduce` is the side-relation half of a second
  strategy, but nothing yet reads `x^2 + y^2 == 1` as a side relation inside `Simplify`, so
  `Simplify` still has one strategy and needs no measure.

The departures it found are recorded in their sections:

- the reduced basis, Cohen's reduction order, and sugar as the default (§6.1);
- the builtins' forms, and the reciprocal, options and moduli they do not take (§6.5);
- the `Groebner` row's extra properties (§7.3);
- the Singular side behind a variable (§7.5).

#### `Collect`, `ExpandAll` and `Expand[e, patt]` (§4.12)

**Done 2026-12-18.** `Collect[e, x]`, `Collect[e, {x, y}]` and `Collect[e, x, h]`, `ExpandAll[e]`
and `ExpandAll[e, patt]`, and `Expand`'s second argument, which D48 had listed as unbuilt. All
three are in `Cassini.Builtins.Polynomial` over `Cassini.Simplify.Rational` and
`Cassini.Simplify.Collect`, in WL 15.0.1's forms
(§4.12).

- **Tests.** `test/Test/Cassini/PolynomialWL.hs` gains 158 answers of WL 15.0.1: 112 for `Collect`,
  19 for `Expand`'s second argument and 27 for `ExpandAll`. Four laws join `Simplify.Trig`'s rows
  in `test/Test/Cassini/Simplify/Trig.hs`. With nothing opaque, `algebraicExpandIn` is
  `algebraicExpand`. Expansion with respect to `x`, `expandAll` and `Collect` by `x` and by
  `{x, y}` each preserve numeric value. 71 more answers for `Collect` by a sum joined on
  2026-12-21, five of them pinned as departures.
- **Not `Listable`.** The plan called both builtins `Listable`, but WL gives them `{Protected}`
  only and threads the first argument itself (§4.12). So `Collect[{…}, {x, y}]` reads `{x, y}` as
  two forms, not as a second list to thread over.
- **Messages.** `Collect::argb` and `Collect::argbu` for no argument or one, and
  `ExpandAll::argt` for none or more than two, with WL's texts.
- **Corpus.** 21 Wolfram cases join the ratchet: ten of `Collect`'s, four of `ExpandAll`'s, five
  of `Expand`'s, and one each from the `ExpandNumerator` and `ExpandDenominator` pages. One
  Expreduce case (`power/ExpandAll/1`) joins it too. Six cases are listed instead. Two pass
  `Simplify` as `h` where WL's `Simplify` factors (D17). Three use the `Modulus` option (D56).
  `ExpandAll/Applications/1` compares two `Expand` results that WL leaves unevaluated and this
  evaluator decides (D54). No ratchet case of any source broke.
- **D48 answered in part**, for `Expand`'s second argument.

#### Inverse hyperbolic functions (§4.11, D21)

**Done 2026-12-30.** `ArcSinh`, `ArcCosh`, `ArcTanh`, `ArcCoth`, `ArcSech` and `ArcCsch` join
`Cassini.Simplify.Elementary` and `Cassini.Builtins.Elementary` by §4.11's pattern, which answers
D21 for the elementary half. `TrigExpand` and `TrigReduce` have no rule for them, as for the inverse
circular functions.

- **Tests.** The `Simplify.Elementary` row (§7.3) draws its heads from every elementary function,
  so its laws cover the six, with a coverage floor of their own. The special values, parity,
  inverses and derivatives are unit tests that cite the Wolfram documentation page each is
  read from. Each derivative is also compared with a difference quotient at real points on
  each side of 0 where the function is real.
- **Forms are 14.1's.** They were read off the documentation corpus (§7.9), not WL 15.0.1:
  the Wolfram Cloud was down for maintenance on the day.
- **Corpus.** 42 Wolfram cases come into scope: 22 pass and join the ratchet. Nine are listed: D48 six
  (a function of an infinity), D20 two (values with `I`) and D17 one. The other eleven are
  integrals of these functions and one of `ArcCsc`, unevaluated like `ArcSin`'s: the Rubi-coverage
  track's work, and for a definite one §6.5's. No ratchet case of any source broke.
- **Rubi.** Folder 7's scope goes from 1 problem to 6,420 of 6,552, and folder 3's from 3,051 to
  3,057, for a total of 67,444 of 72,253. All 6,425 new problems are unsolved, since no rule names
  these functions yet. The solved count is unchanged at 9,213, the undecided at 375, and none failed.

#### Tracks

None of these is on the critical path (§6.4); each has a criterion so that "done" is not a feeling.

| Track | Waits for | Done when |
| :--- | :--- | :--- |
| Zeilberger (§6.3) | 3a | the worked examples of the source's Zeilberger chapter, each certificate verified |
| F4 (§6.1) | 3d | its reduced bases equal Buchberger's on §8.5's ideals; the Buchberger/F4 ratio recorded |
| `Solve` (§6.4) | 2a; 3d for polynomial systems | every returned solution, substituted back, makes each equation's difference `isZero`-`Just True` |
| `Series` (§6.4) | 2a; the elementary track for elementary functions | coefficients agree with repeated `D` at the expansion point, over arithmetic and elementary functions |
| `Limit` (§6.4) | `Series` | every value it returns agrees with the test evaluator approaching the point; anything else stays unevaluated |
| Rubi coverage (§7.8) | 3c | every in-scope problem of the full Rubi suite is solved, or listed in `divergences.txt` with a D-number or `pending §N`; none fails, and none is undecided. Unsolved is not an answer, and undecided is a gap in `isZero` to close. Until then the per-folder counts are the measure of `Integrate`: the solved only rise |
| Linear algebra (§6.6) | 2a; `Solve` and D20 for eigenvalues | the `Matrix` row (§7.3) passes; the builtins' forms are pinned against WL 15.0.1; and the Wolfram pages of `Dot`, `Transpose`, `Det`, `Inverse`, `LinearSolve`, `RowReduce`, `MatrixRank` and `NullSpace` are triaged into the ratchet |
| Vector calculus (§6.6) | the elementary track | the `VectorCalculus` row (§7.3) passes, and the Wolfram pages of `Grad`, `Div`, `Curl` and `Laplacian` are triaged, their coordinate-system cases listed as D62 |
| Transcendental Risch (§6.2 tier 3) | 3b | `bronstein2005_*.pdf` ch. 5–6's worked examples (§6.2 lists the chapters they rest on); `D ∘ ∫ ≡ id` on every result; `NotElementary` on the source's non-elementary examples — whose answers, such as `Erf`, fire D21 |

The algebraic case of Risch is not a milestone at all (§6.2).

---

## 11. Appendix

### 11.1 Dependency budget

Boring and maintained over clever and abandoned. Every dependency is here because a decision in this
document requires it.

| Package | For | Layer |
| :--- | :--- | :--- |
| `relude` | the prelude (§2.3) | all |
| `effectful-core` | the kernel effect and its interpreters (§4.3). The core package, not `effectful`: everything used (dynamic dispatch, static `Reader`, `State` and `Error`) is in it | L2+ |
| `effectful-th` | the kernel effect's operations, generated by `makeEffect` (§4.3); brings `template-haskell` and `th-abstraction` | L2 |
| `text`, `vector`, `containers`, `unordered-containers`, `hashable`, `deepseq` | representation; `NFData` for benchmarks | L0–L2 |
| `logict` | matcher nondeterminism, confined to one module (§4.5.2) | L2 |
| `recursion-schemes` | traversal that rebuilds through smart constructors (§3.6) | L1 |
| `optics-core` | changes through a path into the kernel state and a symbol's tables, with `Generic`-derived labels (§2.3) | L3+ |
| `megaparsec` | surface syntax (§4.10) | L5 |
| `haskeline`, `unix` | the interactive loop's line editing and history, and its SIGINT handler (§4.10); in `cassini-repl` only (D7) | L5 |
| `poly`, `semirings` | polynomial substrate and coefficient classes (§5.3) | A |
| `tasty`, `tasty-hunit`, `tasty-quickcheck`, `tasty-golden`, `tasty-bench` | §7, §8 | test |
| `rounded` | the numeric laws' second precision, 256-bit MPFR beside `Double` (§7.3); binds the C library MPFR, which CI installs. Test-only: the library's numbers stay exact (D9) | test |

Deliberately *not* dependencies: `enummapset`, whose `EnumMap` held the four rule tables until a
record replaced it (§4.2); `lens`, for which `optics-core` stands in (§2.3). The structure
operators stay a dozen functions over `Expr`, not optics: their contract is WL's, with WL's
messages; `uniplate` (§3.6); `sbv` (D10); `symengine` (FFI to a fast external core would settle the
two-layer question by outsourcing it, and this project is the exercise of not doing that);
`vector-sized`/`singletons` for type-level arity (D13), which is also why `poly`'s `sparse` flag is
off (§5.3).

Outside cabal altogether: `doctest`, an installed executable that `cabal repl --with-repl` runs
(§7.6); and the corpus tools of §7.8–§7.9, which are Python scripts, two of which need Mathics3.
None of them is a build dependency.

### 11.2 Deferred decisions

Each is a decision with a trigger, not something to rediscover. When a trigger fires, the row gets an
answer, not a deletion.

| # | Decision | Trigger to revisit |
| :--- | :--- | :--- |
| D1 | `Integer` over a custom bignum (§3.1). **Checked 2026-11-29 at milestone 2a, and stands.** `perf` over §8.5's GCDs puts most of the time in GMP's division and `integerRem`, but it is `Ratio`'s reduction of every ℚ coefficient by an integer GCD, not bignum overhead: the same trivariate GCDs over ℤ ran ten times faster with a quarter of the allocation, and the builtins now run the ladder over ℤ (§5.4). A custom bignum would speed the same divisions, not remove them. **Rechecked 2026-12-02:** most of that reduction was base's generic `gcd`, reached unspecialised through `semirings`' `Ratio` instances; with ℚ as `Q` (§5.3) the gap over ℤ is 2×, and `perf` on a dense resultant puts the time in GMP's multiplication, so `Integer` still stands | milestone 2b's modular rungs (§8.5) showing `Integer` arithmetic dominating with ℚ out of the loop |
| D2 | Interning on or off (§3.4). **Answered 2026-11-18: off.** On §8.4's real `Expand` workload, `(a+b+c+d)^30`, hash-only takes 108 ms and allocates 194 MiB, and the weak table takes 230 ms and 339 MiB: the table loses the gate on both counts, by more than on the proxy. It still wins residency (60 MiB peak over the whole run, against 105 MiB). The row as it stood: **Provisionally off, 2026-10-04**, on §8.2's proxy (GHC 9.12.4, plain `cabal bench` as §8.1 requires, one developer machine; figures from `bench/baseline/ghc-9.12.4-{hash,intern}.csv` as regenerated 2026-10-06). The weak table loses the gate on both counts. For the `(a+b+c+d)^30` swell, hash-only takes 26 ms and allocates 31 MiB, and the table takes 36 ms and allocates 70 MiB. The table wins residency, with peak memory of 16 MiB against 82 MiB over the whole run, and it wins equality of equal terms built apart, 2.5 ns against 784 µs on a depth-14 tree. It also builds that tree in about the same time and deep-`substitute`s it in under 60% of the time, but it allocates about twice as much doing either. Most of the table's allocation is one `IORef`, one `Weak` and one `HashMap` path copy per new node. | a workload where residency, not time or allocation, is the limit, or a GHC release that changes the table's per-node cost |
| D3 | `recursion-schemes` over `uniplate` (§3.6) | traversal showing up in the §8.4 profile |
| D4 | QuickCheck over Hedgehog (§7.3) | shrinking quality becoming the reason counterexamples go uninvestigated |
| D5 | `poly` over Kmett's `algebra` (§5.3) | Gröbner work at Stage 3 needing the `Numeric.Domain.*` chain |
| D6 | `Effectful.State.Static.Local` over `.Shared` (§4.3) | any move toward parallel evaluation |
| D7 | Single package over multi-package (§2.1). **Answered 2026-10-09:** three packages, `cassini-prelude`, `cassini-core` and `cassini-repl`, each in its own directory under one `cabal.project`. The trigger fired early, on the frontend rather than the algebra tower: milestone 1c's interactive loop brings terminal dependencies the kernel should not carry, and the prelude, which every package needs, became a package rather than a sublibrary of one of them. Script mode stays in `cassini-core` as `Cassini.Script`, because every suite runs scripts. The common stanzas are copied per package and checked equal (§2.4) | the algebra tower's dependency footprint diverging, which makes `cassini-algebra` a fourth package (§2.1) |
| D8 | Cohen's canonical order over WL fidelity (§9.2) | oracle-suite false positives becoming the dominant failure |
| D9 | Inexact numbers absent from `Number` (§3.1) | when they are needed; the O-7 slot is reserved |
| D10 | SMT-backed zero testing not adopted (§5.6) | polynomial side conditions needing more than layer 3 decides |
| D11 | `logict` inside `MatchT` over a hand-rolled continuation type (§4.5.2, §9.2). **Measured 2026-10-10 (1b), trigger not fired:** on §8.3's sequence-variable grid allocation per match is flat at 5.0–5.5 KB from 31 to 4495 matches, and does not grow with the number of variables (§8.3's results). Most of it is the substitution map and the bindings, which any monad would build. `logict` stays | §8.3's allocation per match growing with the number of matches or the depth of backtracking on the grid, or a profile putting `LogicT`'s binds ahead of the matchers' own work |
| D12 | Single-GHC CI, pinned to `base ^>=4.21.2.0` (§2.8) | GHC 9.14 reaching a Stackage LTS, or a Hackage upload needing a wider bound; widening the bound and the matrix is one change |
| D13 | **Decided 2026-09-23:** polynomials carry their variables at runtime and every operation aligns them (§1.1, §5.2). Type-level arity is not adopted — it cannot catch same-arity mixing (ℚ[x,y] with ℚ[y,z]) — and type-level labels cannot name generalized variables. **Checked 2026-11-29 at milestone 2a:** in `perf` over §8.5's GCDs, `align` is 0.05% of the samples and monomial comparison 0.6% | §8.5 profiles showing alignment or reindexing cost dominating |
| D14 | No evaluated-expression marker; the fixed point re-evaluates settled subterms (§4.4). A round that fires no rule, or fires a user rule, is already known to be a fixed point and is not repeated, unless step 5 spliced a held `Sequence`, which starts over. That is §4.4's bug fix for repeated messages, not the marker. The fix is partial: a built-in's result goes round again with its unevaluated siblings, so `Plus[Part[{1, 2}, 3], x, x]` emits `Part::partw` twice, where WL emits it once (found 2026-10-09 in the PR #12 review) | §8.4's fixed-point benchmark showing re-evaluation dominating; or a message repeated by a built-in's round becoming an oracle or corpus divergence |
| D15 | No numerical layer in `isZero` (§5.6) | D9 delivering interval arithmetic with certified bounds |
| D16 | No `Sin[x]/Cos[x] → Tan[x]` in automatic evaluation, unlike WL: it would undo `Trig_substitute` inside `Simplify` (§4.11) | wanting WL's `Tan` spelling in output — answered first by a rewrite in `Cassini.Syntax.Pretty`, not by an evaluation rule |
| D17 | `Simplify` is Cohen's `Simplify_trig`, one fixed strategy, not WL's search under a complexity measure (§4.12) | a second strategy existing — Gröbner side relations (§6.1), or Cohen's `Simplify_exp` (`cohen2002_*.pdf` §7.2 Exercise 4) — so that choosing between them needs a measure |
| D18 | Identities that hold only over ℝ are not applied: log expansion and contraction, `Log[E^x] → x`, `(E^x)^w → E^(w·x)` for non-integer `w`, `PowerExpand` (§4.11) | an assumptions mechanism that can state "`x` is real" |
| D19 | No `TrigToExp`/`ExpToTrig`, and no `E^(I π) → -1` (§4.12) | exact complex numbers in `Number` (§3.1), a neighbour of D9 |
| D20 | No complex numbers: `I` is a symbol, and `Re`, `Im`, `Conjugate`, `Arg` and `DirectedInfinity` directions other than `±1` are absent. The open choice is a Gaussian-rational `Number` constructor versus symbolic `I` with `I^2 → -1` | D19's trigger; or `Solve` needing the roots of a quadratic with negative discriminant |
| D21 | No special functions beyond §4.11: `Gamma`, `Pochhammer`, `Erf`, `Ei`, `PolyLog` absent. **Answered in part 2026-12-30, for the inverse hyperbolic functions** (`ArcSinh` … `ArcCsch`), which are elementary and joined §4.11 by its pattern (§10). The special functions stay deferred. **Fired 2026-12-07 at milestone 3a, and deferred again:** 3a is the library milestone, and `Cassini.Summation.Gosper` returns the rational `y(n)` of `z(n) = y(n) t(n)`, which needs no special function. `Pochhammer` and `Gamma` are needed to write `z(n)` as a closed form, which is the `Sum` builtin's work for a symbolic bound (§6.5), and that is not built | the `Sum` builtin for a symbolic bound (§6.5) being built — Gosper's closed forms need `Pochhammer`/`Gamma` first; transcendental Risch (§6.2) proving a result non-elementary, where `Erf`/`Ei` would be the answer |
| D22 | No conditional results (`ConditionalExpression`, `Piecewise`): a generic answer is returned, e.g. `∫xⁿ` assumes `n ≠ -1`. **Considered 2026-12-10 at milestone 3c, and kept:** the tier-1 rules (§6.2) return the generic answer, as WL 15.0.1's `Integrate[x^n, x]` does, `x^(1 + n)/(1 + n)`; a side condition `NeQ[n, -1]` holds for a symbol `n`, because `isZero` proves `n + 1` not identically zero. No rule needed to report a split, so the trigger did not fire | tier-1 integration rules (§6.2) or `Solve` (§6.5) needing to report a case split rather than drop it |
| D23 | **Confirmed 2026-11-11** against WL 15.0.1: `f[x_] := (If[True, Return[1]]; 2)` gives `f[0]` as `1`, and a `Return` in a `Do` inside `g` exits the loop and not `g`, as §4.13 reads the page. **Answered 2026-09-25:** `Return` is `UReturn`, caught by the innermost loop or user-rule application, per `wolfram_ref_return.html` (§4.13) | the regression case for `Return` inside `If` in a compound body disagreeing with §4.13 |
| D24 | Radical normalization extracts prime-power factors, and merges coefficients, only for primes below a bound `B`, **set at 1024 with the elementary-functions track**, which built §4.15's steps 1–6, and does not split radicands with two or more distinct prime factors (§4.15), so it is canonical only for radicands that are a prime below `B` or a power of one | an oracle (§7.5) or zero-test case failing because two spellings of one radical survived |
| D25 | Infinities absorb only numbers: `x + Infinity` stays a sum, where WL gives `Infinity` (`wolfram_ref_directedinfinity.html`), because `x` may itself be infinite (§4.15, §4.8). The unabsorbed terms are guarded against Cohen's cancellations, which would otherwise assume them finite; one case, an infinity-bearing base under non-numeric exponents, is left unmerged (§4.15) | an assumptions mechanism that can state "`x` is finite" (with D18's), or oracle comparisons (§7.5) where the whitelist entry dominates |
| D26 | Imported corpora are vendored only when permissively licensed and small enough to commit; any other corpus is fetched at a pinned commit, and the repository holds only its case IDs (§7.8) | a corpus's licence changing; or the test suites being shipped in a package, where fetched corpora must stay optional |
| D27 | **First run 2026-09-28.** The corpus comes from the documentation notebooks that come with a Mathematica licence (here the 14.1 offline documentation installer), read by `corpus/tools/extract_wolfram_docs.py` with no Wolfram kernel; Mathics3 10.0.1 parses and normalizes in its place (§7.9). It is never scraped from `reference.wolfram.com` and never committed. The run confirmed §7.9's reading of the notebooks and recorded, from Mathematica 14.1's documentation: 6,552 built-in symbol pages, 111,806 examples, 240,983 inputs and 199,497 outputs. Of these, 90,137 examples have every input usable, and those examples hold 85,555 usable outputs (the unusable examples hold about 19,800 more, which nothing can run); most of the loss is graphics, which is out of scope anyway. The five-second limit makes the output count vary by a few between runs | written permission from Wolfram, which would allow a shared copy; a change to either held terms page; a normalizer defect found in triage (§7.9); a new documentation version, which re-runs the extractor and records its counts here. **Trigger fired 2026-10-09 (1a triage):** the extractor writes a message symbol as the notebook displays it (`\[Infinity]::indet`). `cassini-corpus`'s adapter translates it, and the extractor is fixed at the next documentation run, which re-runs it anyway. **Fired again 2026-10-09 (1a triage, after the attribute names became `System`` symbols):** the normalizer evaluated arithmetic held by an attribute the example set on its own symbol, so `SetAttributes[h, HoldFirst]; h[1+1, 2+2, 3+3]` was expected as `h[2, 4, 6]`. Fixed in the extractor (§7.9 step 6) and re-run over the same 14.1 notebooks, under Mathics3 10.0.1 and CPython 3.14: 38,160 examples ok and 85,558 usable outputs (from 38,157 and 85,555). Of the 29 changed files, 13 are that fix (the `Hold*`, `NHold*`, `SetAttributes`, `MapApply`, `ComapApply`, `Complex` and `Rational` pages), and 16 are run-to-run variation: three outputs that timed out before, memory addresses or a version string in eleven garbage outputs, and two `Plus` terms ordered differently by the new Python |
| D28 | `structural` (O-T) recurs through `compareCanonical`, so each level re-runs `cohen` over a child its parent's `cohen` has just walked (§3.5). Two distinct terms that Cohen's rules call equal, differing d levels down, cost O(n·d), not O(n). Only unsimplified terms reach O-T. The likely fix keeps the relation: O-T has already checked equal kind and arity, and for those every kind's rule compares all child pairs, so a parent's `EQ` means every child pair is Cohen-equal and O-T can recur into `structural` directly. That needs the invariant stated in `Cassini.Core.Order` and a property checking the two versions agree | `compareCanonical` prominent in a §8.4 profile, or deep unsimplified terms in matching or `Orderless` sorting |
| D29 | `-1` does not distribute over a sum. `-(c + d)` stays a product, as Cohen's ASAE has it (ASAE-4 admits a sum among the factors). WL distributes `-1`: `-(c + d)` evaluates to `-c - d`, and `a + b - (c + d)` to `a + b - c - d`. **Narrowed 2026-11-11:** this row said any rational number; WL 15.0.1 leaves `2·(a + b)` and `2·(a + b) + c` as they are, so only `-1` diverges. Distributing would put an expansion rule into automatic simplification, which §4.6 keeps to Cohen's operators, but for an integer power of a power whose exponent is a sum (2026-12-25). Expansion is `Expand`'s job (§4.12) | `Expand` arriving with the elementary-functions track, when the two normal forms can be compared on real workloads; or this entry's corpus and oracle divergences becoming the dominant kind |
| D30 | **Built 2026-11-17, and the rule corrected (§4.3).** Both limits leave `TerminatedEvaluation[…]`, the iteration limit in place, the recursion limit by replacing the second evaluation on the path to the cut that leaves the standard chain, not the outermost, as the answer below said. That answer was read from probes run through an endpoint whose multi-line calls add an evaluation of their own; forty probes run without it fit the corrected rule, and regression cases 0010, 0011, 0077 and 0079 pin them. The message is emitted once. Mathics3 aborts such inputs, so the oracle lists them as its departure. Of the two corpus entries, `wolfram/SetDelayed/PossibleIssues/3` stays D30 (which limit fires), and `wolfram/Set/PossibleIssues/2` is the page's older-language output, `§4.3`. Cost: with D31 and D32 alongside it, the end-to-end workload allocates 4% less than before the track (§8.4). **Answered 2026-11-11: follow WL, in the fidelity track (§10).** Both limits leave `TerminatedEvaluation[…]`. The iteration limit's is in place. The recursion limit's replaces the outermost evaluation off the standard chain, a rule inferred from some thirty inputs run against WL 15.0.1, which is the evidence this row was waiting for (§4.3). The message is then emitted once. **What stays a divergence:** a user rule's right-hand side is evaluated recursively here (§4.4), so `f[x_] := f[x + 1]` ends at `$RecursionLimit` where WL's ends at `$IterationLimit`. The row as it stood, for the record: Both limits cut in place, as `Hold[e]`, and evaluation continues outward (§4.3, §4.4). **Widened 2026-11-11 to the iteration limit:** WL 15.0.1 puts `TerminatedEvaluation["IterationLimit"]` where the chain ran out and carries on around it (`f[n_] := f[n + 1]; f[1] + 1` is `1 + TerminatedEvaluation["IterationLimit"]`), so there the cut is in the same place and only its spelling differs. For the recursion limit, WL 14.1 replaces the runaway evaluation whole with `TerminatedEvaluation["RecursionLimit"]` (`wolfram/$RecursionLimit/BasicExamples/1`, `PropertiesAndRelations/1`). The corpus shows the result but not the rule that decides which evaluation is replaced. Mathics3 aborts the input. The in-place cut also emits `$RecursionLimit::reclim` twice for one runaway evaluation: `r[n_] := r[n + 1]; Length[{r[1]}]` gives `1` with the message once where step 3 cuts the argument and again where the rule's right-hand side is cut. WL emits it once. How many messages there are follows from which evaluation is replaced, so it is fixed with the unwinding rule, not before it (found 2026-10-09 in the PR #12 review) | a rule application that does not deepen the stack when its right-hand side is the whole result, which is D14's territory; or the residual divergence dominating D30's corpus entries |
| D31 | **Taken 2026-11-17, in the fidelity track:** steps 2–9 read the flag from `Node`, set once per evaluation, and call `traceStep` only when it is on. Measured alone on master: 0.7% less end-to-end allocation, 0.4% on deep `D`, 0.8–2.2% on the fixed-point rows, as before. **Scheduled 2026-11-11:** taken in the fidelity track (§10), whose D30 change regenerates both baselines anyway, which is this row's trigger. With tracing off, steps 2–9 still call `traceStep` and build the expression it would record. The handler drops it, but the effect call and the expression are paid for, on every `Flat` and `Orderless` node among others. Equality tests that guard some of these calls are not the cost: `Eq Expr` answers from the pointer, intern id or hash. Measured 2026-10-09 (GHC 9.12.4, hash interning, one developer machine): reading the flag once a round in `fixpoint` and carrying it on `Node` saves 0.7% of the end-to-end workload's allocation and 0.8–2.2% on the fixed-point benchmarks, with time inside the noise. A no-op `traceStep` bounds the saving at 1.5% and 3.6–6.4%. Gating the traces where rules fire saved nothing more. Not taken, for a change that small, because it means regenerating both allocation baselines | the evaluation sequence prominent in a §8.4 profile, or a benchmark baseline regenerated for another reason, when the change can ride along |
| D32 | **Taken 2026-11-17, in the fidelity track:** the sequence looks up the arguments' tag symbols and the expression's own tag once a round, after step 9, and hands them to the four rungs. Measured on top of D30 and D31: 5.6% less end-to-end allocation, 6.6–7.0% on deep `D`, 1.4–4.1% on the fixed-point rows. The head's `SymbolInfo` from step 2 is not reused, as this row proposed: step 3 can define rules for the head (`f[f[x_] := 7; 1]`), and a lookup made before it would miss them; regression case 0078 pins that, as WL 15.0.1 answers. The lookups are one snapshot for the round, so a definition made while rungs 10–12 run, by the side effect of a rule's condition, is seen by the later rungs only in the next round; kept, since only a condition that defines rules for the expression being rewritten and then fails can tell (found in the PR #27 review). **Scheduled 2026-11-11:** measured in the fidelity track (§10), with D31, and taken there if it saves. Steps 10–13 recompute, rung by rung, what the node already has (§4.2). Both upvalue rungs (10 and 11) collect the arguments' tag symbols and look each one up, and both downvalue rungs (12 and 13) look up the head symbol that step 2 already looked up for its attributes. For k tagged arguments that is about 2k+2 extra effect calls and symbol-table lookups per node per round, on the hottest path. Collecting the tags once per round and carrying the head's `SymbolInfo` on `Node` would remove them. Not measured. Not taken in the PR #12 review (2026-10-09), for D31's reason: it changes allocation, so it means regenerating both baselines | as D31's, and taken with it |
| D33 | Exact arithmetic has no size limit: `Power[3, 1220703125]` and `Factorial[10^10]` are computed in full, however long that takes and however much memory it needs. WL stops at a limit with `Overflow[]` and `General::ovfl`, but the corpus documents that only for machine reals (`wolfram/Power/PossibleIssues/7`, `2^(2^100.0)`), not where the limit lies for exact integers, so none is set. The test generators stay inside the limit instead (§7.3). **Trigger fired 2026-10-11 (1c), answered: still no limit.** In the interactive loop a mistyped exponent costs the input, not the session: a second Ctrl-C is thrown at the computation and the loop carries on (§4.10). The cost is that GHC delivers it only between foreign calls, so one GMP multiplication runs to its end: `2^(3^19)` stopped about a second after the second Ctrl-C, and `2^(3^21)`'s last multiplications take longer than that | a corpus or oracle case that pins down WL's limit on exact integers; or a user's input whose single multiplication outlasts their patience |
| D34 | String patterns are absent (§4.10's deferred list), so `Protect["x*"]` and `Unprotect["x*"]` name the symbol `x*` rather than every symbol matching. Matching names would also need a `Kernel` operation listing the symbols the kernel has seen, which WL's `Names` is (six Wolfram corpus cases, found 2026-10-11 in 1c's triage) | `Names`, `StringMatchQ` or another string-pattern builtin arriving |
| D35 | `D`'s results are in the form its rule table builds, simplified, which is not always WL's: for `D[g[x]^3/4, {x, 2}]` WL keeps `1/4` outside a sum (`wolfram/D/Scope/FunctionsDefinedByDerivatives/3`). Equal in value, different in structure, and the corpus compares structure. WL's rule for where a constant factor stays cannot be read off one example (§4.9) | 2a's zero test, when corpus cases of `D` can be compared semantically; or such entries becoming `D`'s dominant divergence |
| D36 | The infix syntax is §4.10's Stage 1 subset: named characters (`\[Alpha]`), character escapes in names (`\.78`, `\:0078`), a string's box escapes (`\<`, `\>`, `\!`, `\&`), `Span`, `Dot`, associations and string patterns are parse errors (three Mathics3 cases, 2026-10-11) | a corpus's in-scope cases needing one, or a builtin whose usual spelling is one (`Dot` with matrices, `Span` with `Part`) |
| D37 | **Built 2026-11-17, in the fidelity track (§10):** regression cases 0066 and 0072; Mathics3 keeps the atom reading, so the oracle lists both. **Answered 2026-11-11: follow WL, in the fidelity track (§10).** To every compound pattern a rational subject is `Rational[n, d]` (§4.5.1). The atom reading had no source behind it; it was an assumption, and `undocumented` answers stand only until WL's is known (§7.8). `Complex` takes the same answer when D20 brings it. The row as it stood: A rational number is an atom to every compound pattern but one whose head is literally `Rational` (§4.5.1). WL 15.0.1 matches it as `Rational[n, d]` against any two-argument compound pattern: `MatchQ[22/7, _[_, _]]` is `True`, although `Length[22/7]` is 0 and `_[_]` does not match. Following WL would make a number's parts visible to every `f_[x_, y_]` rule, and `Complex` would need the same answer (D20). Found 2026-11-11 in the design review | none; D20 applies the same reading to `Complex` |
| D38 | Equal subjects under an `Orderless` head are one mapping, as Krebber's algorithm enumerates them (§4.5.4). WL 15.0.1 repeats them: `ReplaceList[h[a, a], h[x_, y_] -> {x, y}]` with `h` `Orderless` is `{{a, a}, {a, a}}`. Only `ReplaceList`'s length and `Cases`-style counts can see the difference; `Replace` and the rule tables take the first match either way. Found 2026-11-11 in the design review; until then the divergence was filed as undocumented | a corpus case whose expected value counts the repeats; or a user's rule with side effects in its condition observing how often it runs |
| D39 | **Answered 2026-11-11: follow WL, in the elementary-functions track (§10). Built 2026-11-18:** `Sin`, `Cos` and `Tan` of `x + kπ/12` agree with WL 15.0.1 for every `k`, and `Sin[x + 2π/3] - Cos[x + π/6]` evaluates to 0 with no `Simplify`, since the two are one spelling. A π multiple, alone or in a sum, is reduced to at most π/4 in magnitude, with the cofunction (§4.11). Nothing was built on the earlier rule, the new one is read off WL 15.0.1's answers, and it makes `Sin[x + 2π/3]` and `Cos[x + π/6]` one spelling, which the earlier rule did not. The row as it stood: A rational multiple of π inside a sum is reduced by periodicity only: `Sin[x + 2π/3]` stays, and `Sin[x + 7π/3]` is `Sin[x + π/3]` (§4.11). That is Cohen's Fig. 7.9 Mathematica column, from 2002. WL 15.0.1 moves the multiple to the first quadrant as it does for a constant argument: `Cos[π/6 + x]` and `Cos[π/6 - x]`. Equal in value, and `Simplify_trig` on the difference should give 0, so `isZero`'s layer 3′ should equate them; a unit test with the track confirms it. Found 2026-11-11 in the design review | a corpus case in the track's triage that the rule as read does not reproduce |
| D40 | **Answered 2026-11-11, for the control-flow track (§10):** `Print` queues its evaluated arguments through a `Kernel` operation, `EmitOutput`, on the queue the messages use, and the front ends format them (§4.7). The row as it stood: No output channel. `Print` belongs to no module, and the `Kernel` effect has no operation for output, so the pure interpreter has nowhere to put it. The likely shape follows messages: an operation that appends to a queue in `KernelState`, drained by the front end (§4.7) | a second kind of output (`Echo`, `Write`, streams) that the one queue does not fit |
| D41 | **Answered in part 2026-11-11, for the control-flow track (§10):** `Clear` and `ClearAll`, with WL 15.0.1's messages (§4.13). `Remove` and the string-pattern forms stay deferred. The row as it stood: `Clear`, `ClearAll` and `Remove` are absent; `Unset` and `ClearAttributes` are the only ways to take a definition back. `Remove` would also need the symbol table to forget a name, which §3.2's append-only table cannot | for `Remove`, a need to forget a name, which means revisiting §3.2's append-only table; for the string forms, D34 |
| D42 | **Answered 2026-11-11, for the control-flow track (§10):** `Message`, `MessageName` and user message text, `Quiet`, `Check`, `Off`/`On` and `General::stop`, each as WL 15.0.1 answered a probe (§4.7). Scoping is two `Kernel` operations, `Quietly` and `Checking`. Left out, and unevaluated: `Quiet`'s third argument, `Off[]`/`On[]` without a message name, message groups, `$MessageList`, `Messages` and message languages. The row as it stood: Messages can be emitted by builtins and read by the front end, and that is all: `Message`, `Quiet`, `Off`/`On`, `Check` and user-defined message text (`f::tag = "…"`) are absent | a corpus's in-scope cases needing one of the forms left out |
| D43 | **Built 2026-12-04, at 2b, and the trigger fired:** `Apart` as answered, over ℚ (§5.5, §6.5). The corpus has `Apart` with parameters in a denominator factor, `1/((a + x) (b + x) (c + x))` and `x^6/(a + b x)^2` (two Wolfram and two Expreduce cases, listed as D43), and they stay unevaluated: a coefficient field of rational functions is a second coefficient domain under the whole pipeline, factorization included, and no other 2b builtin needs it. Deferred again, to the trigger below. **Answered 2026-11-11, for 2b (§10):** polynomial part by division, the denominator factored over ℚ, then `cohen2003_*.pdf` §4.4's partial-fraction procedures over the coprime factors (§5.5). The row as it stood: `Apart` is scheduled with 2b (§10) and has no algorithm section. Partial fractions over ℚ follow from §5.5's factorization and §5.4's extended Euclid, and §6.2's Hermite reduction does part of the same work; which of them `Apart` is built on is not decided | `Apart` needing parameters in its coefficients, which needs a coefficient field of rational functions |
| D44 | **Answered 2026-11-11, for the control-flow track (§10):** the first builtins are chosen by measured corpus scope and listed in §2.2. Over the Wolfram corpus, with the track's control, logic and integer builtins counted first (882 cases in scope become 1,357), each list builtin was ranked by the cases it then adds: `Flatten` 27, `Array`, `ReplacePart` and `Range` 23 each, `Partition` 22, `MapAt` 17, `Extract` and `Thread` 15, `MapThread` 14, `Take`, `Position` and `MapIndexed` 12, `Drop`, `Riffle`, `Join` and `Select` 11, `Sort` 10, and the basics (`First`, `Last`, `Rest`, `Most`, `Append`, `Prepend`, `Reverse`) 4–9 each; together they reach 1,676. Next in line, and not in the first set: `Subsets`, `Inner`, `Outer`, `Delete`, `Insert`. The row as it stood: `Cassini.Builtins.List` has a charter and no list of builtins (§2.2). `Table` is specified with the iterators (§4.13); `Range`, `Join`, `Append`, `First`, `Rest`, `Take`, `Sort`, `Select` and the rest are not | the track's triage showing a list builtin outside the first set blocking more cases than one inside it |
| D45 | **`cassini-slow` joined 2026-12-04, at 2b:** a step after the random-seed run, under each `intern` setting, of about a minute. **Built 2026-11-17:** `.github/workflows/nightly.yml`, daily and on demand, and on a pull request that changes it (§2.8). Running the suite locally at its count found the `Calculus` row's finite-difference law failing about one run in a thousand on the difference's own truncation error, fixed in the test. **Scheduled 2026-11-11:** built in the fidelity track (§10): a scheduled workflow for the random-seed run, `cassini-corpus` and `cassini-oracle`, with Mathics3 at 10.0.1; `cassini-slow` joins at 2b. The row as it stood: The nightly CI job of §2.8 is not built: no scheduled workflow, no `cassini-slow` stanza, and the oracle and corpus suites run only on a developer machine. A runner would need Mathics3 for the oracle and `corpus/fetch.sh` for the fetched corpora | the scheduled run proving too slow or too flaky to leave on, which makes it a decision again |
| D46 | Renovate updates the CI's GitHub Actions only (digest-pinned, grouped, minor/patch/digest automerged); toolchain versions and Hackage bounds move by hand (§2.8) | a Hackage major or toolchain release going unnoticed long enough to matter, which would make a dashboard-only Hackage manager worth its noise |
| D47 | **Opened 2026-11-17, from the PR #27 review.** The depth `$RecursionLimit` bounds counts every evaluation `Evaluate`'s handler runs (§4.3), argument descent included, so a deep but finite expression with no runaway can reach the limit: `Length` of 1022 nested `g[…]` around `f[]` is `TerminatedEvaluation["RecursionLimit"]` at the default 1024. WL 15.0.1 does not count that descent: under `Block[{$RecursionLimit = 20}, …]`, `ToExpression` of 100 nested `k[1 + …]`, of 100 nested `h[…]` with `h[x_] := {x}` firing at every level, and of 200 nested `g[…]` around `1 + 1` all evaluate with no message. What WL does count is not established; nesting of evaluations off the standard chain (§4.3) is the hypothesis to probe first, since the D30 rule already tracks it. A raw atom cannot be the first to reach the limit here: a node evaluates its head (step 2) at the depth its arguments would be, so the head trips first, except under a raw head such as `1[2]`. Not changed with the fidelity track, because a new depth rule moves which evaluation D30 replaces and would re-open regression cases 0010, 0011, 0077 and 0079 | a deep but finite input, from a corpus or a user, hitting `$RecursionLimit` where WL does not; or probes that settle what WL counts |
| D48 | **Answered in part 2026-12-18, for `Expand`'s second argument**, which is built with `Collect` and `ExpandAll` (§4.12, §10); `wolfram/Expand/Scope/AdvancedUses/5`–`7` pass. The rest of the row stands. **Opened 2026-11-18, in the elementary-functions track's corpus triage.** WL features on the elementary pages that no track builds: an elementary function of an infinity (`ArcTan[Infinity] → π/2`, `ArcCoth[Infinity] → 0`, `Exp[-Infinity] → 0`), `ArcTan[x, y]`, `D` to a symbolic order (`D[Sin[x], {x, n}]`) or of a function of a list argument, `Expand`'s second argument, and `b^Log[b, x] → x`. The corpus lists each such case as D48. 2b's triage added `Derivative` of a function defined by SubValues (`egf[n, p]'`) | a corpus measurement (§7.9) putting one of them among the most-wanted missing behaviours, or §4.15's infinity pass landing, which makes the first cheap |
| D49 | **Opened 2026-11-18, in the elementary-functions track.** §4.15 step 2 splits a fraction's radical, `(2/3)^(1/2) → 2^(1/2)·3^(-1/2)`, and WL 15.0.1 does not: it keeps `Sqrt[2/3]` whole. D39 settled a like question for WL; this one is kept as designed for now, because the canonical form for prime radicands, and the inverse tables' one spelling per value, rest on the split, and nothing yet shows what WL's own rule for a fraction under a radical is | WL's rule read off its answers for a table of fractions under radicals (`Sqrt[2]/Sqrt[3]`, `Sqrt[3/8]`, `(2/3)^(3/2)`), as D39's was; or a corpus or oracle case that the split makes fail |
| D50 | **Answered 2026-11-25, with the control-flow track:** `overList` threads over `List`, `Equal`, `Unequal`, the four orderings, `Rule`, `And`, `Or` and `Not`, for all four builtins at once, so `Expand[(1 + x)^2 == a]` is `1 + 2 x + x^2 == a` (§4.12). The row as it stood: **Opened 2026-11-18, from the elementary-functions track's review.** WL 15.0.1 threads `Expand`, `TrigExpand`, `TrigReduce` and `Simplify` over equations, inequalities, rules and logic heads as well as lists, none of them `Listable`: `Expand[(1 + x)^2 == a]` is `1 + 2 x + x^2 == a`. Here they thread over a list only, through `Cassini.Builtins.Held.overList` (§4.12), so `Expand[(1 + x)^2 == a]` stays as it is. The three trigonometric ones reach an equation's sides anyway, because Cohen's procedures descend into every head (D51); `Expand` does not | `Equal` and the inequalities landing in the control-flow track (§4.14): widen `overList` to the heads WL threads over, for all four at once |
| D51 | **Answered in part 2026-11-30, in PR 34's review, for a sine's or cosine's argument:** expansion reads it as written, as WL 15.0.1 does, and does not expand inside it (§4.12). `TrigExpand[Sin[(x + 1)^7]]`, `TrigExpand[Sinh[Cosh[7 Pi]]]` and `TrigExpand[Sin[x + Sin[2 y]]]`'s inner `Sin[2 y]` stay as written in both; a number distributes over a sum and an integer multiple of anything else is a multiple angle, as in WL. Expanding inside multiplied out to millions of terms, and the zero test's layer 3′ made it reachable from `Equal`, where `Sinh[Cosh[13 Pi] + 3/2 Pi] == 0` exhausted memory. Definition 7.4's row and the `expandTrig` law now hold outside the arguments. The rest of the row stays open: expansion still descends into unknown heads and exponent bases, and contraction into everything, arguments included, which costs nothing like the same. The row as it stood: **Opened 2026-11-18, from the elementary-functions track's review.** Cohen's `Expand_trig` and `Contract_trig` descend into every complete subexpression (§7.1 Exercise 8, §4.12), and WL 15.0.1's `TrigExpand` and `TrigReduce` do not descend into a head they do not know or into an exponent's base: `TrigExpand[f[Sin[2 x]]]`, `TrigExpand[E^Sin[2 x]]` and `TrigExpand[Sqrt[Sin[2 x]]]` stay as they are there, and expand here. `Simplify` agrees, giving `f[1]` for `f[Sin[x]^2 + Cos[x]^2]` in both. Kept as designed, because Definitions 7.4 and 7.11 and their property laws are stated over every subexpression | a corpus or oracle case that the descent makes fail, or WL's rule for which heads it enters read off a table of probes |
| D52 | **Opened 2026-11-18, from the elementary-functions track's review.** `simplifyE`'s per-node `step` (§4.11) dispatches by head to the functions the builtins register for `Plus`, `Times`, `Power` and the elementary heads, and keeps its own list of the heads that propagate `Indeterminate` where the evaluator reads `NumericFunction`; the two agree only by being kept in step. The internal elementary rules also return their unchanged input as "no rule", which `simplifyElementary` turns back into `Nothing`. Deferred, because only those 23 heads reach `step` from evaluator output today. The intended change: one pure table of node rules, `Symbol → Vector Expr → Maybe (Either Undefined Expr)`, from which both the builtins' downvalues and `step` are drawn, the rules returning `Nothing` for no rule | the control-flow track's first new `NumericFunction` head, or §4.15's infinity pass, which `simplifyE` gains then |
| D53 | **Opened 2026-11-25, in the control-flow track's triage.** WL forms and messages on the track's pages that it does not build: `Partition`'s padding and alignment, `Riffle`'s and `Thread`'s sequence specifications, `MapIndexed`'s and `MapThread`'s levels, `Array`'s origins and heads, `Join` at a level, `All` in `Extract` and `MapAt` positions, `ReplacePart` on heads and by negative-index patterns, `Table` over indexed variables (`Table[x[1]^2, {x[1], 3}]`), `Max`/`Min` dropping a dominated argument, `Binomial` and `Factorial` of symbolic or infinite arguments beyond the product form, `Round[-x] → -Round[x]`, symbolic `Mod`, a condition inside a `Module` on a rule's right-hand side, the argument-count messages (`Sin::argx`, `Log::argt`), built-in message text (`General::argx`'s), and `D` of `If` and of a pure function. The corpus lists each such case as D53 (83 at the track's end) | a corpus measurement (§7.9) putting one of them among the most-wanted missing behaviours; or D44's trigger, the triage showing one blocking more cases than a builtin of the first set |
| D54 | **Opened 2026-11-29, in milestone 2a's triage.** `Equal` decides a polynomial, rational or trigonometric identity through `isZero`'s layers 3 and 3′ (§4.14, §5.6): `(x + 1)^2 == x^2 + 2 x + 1` is `True`, as §10's 2a criterion asks. WL 15.0.1 leaves it unevaluated until it is expanded (`wolfram/Equal/Scope/SymbolicEqualities/2`). Only `True` is ever decided where WL leaves an equation; `False` still waits for a free-symbol-free difference. **Cost, 2026-11-30, in PR 34's review:** deciding more must not hang where WL answers at once by leaving the equation alone. Layer 3 shows a non-identity non-zero by one exact evaluation mod a prime before it would expand, and layer 3′ is skipped past a budget on the expansion's size (§5.6). A large *true* identity still costs its expansion, uncapped | an equation solver (`Solve`, §6.4) or a user program that needs an identity left as an equation, as WL leaves it |
| D55 | **PR 42's review, 2026-12-13:** the reading of `x` as `(x^(1/2))^2`, a power's base through one variable `t = b^(1/Q)` reduced by `t^Q = b`, exists as `Cassini.Poly.Convert.commonPowerNumerator`, which `isZero` uses (§5.6's layer 3‴). `Together` and `FactorSquareFree` do not use it: it reads a numerator to test it, and they would need the reading of a whole rational function and its forms checked against WL's, each its own change. The trigger is unchanged. **Trigger fired 2026-12-04, at 2b, and deferred again.** `Factor` exists, and none of the forms listed below was built with it: each is a reading of the input (a product of differences, a power of `x^(1/2)`, a common exponential factor) that `Factor` does not make either. 2b's triage added one case of the same kind, `Factor` reading `x^s` and `x^(2 s/3)` as powers of `x^(s/3)`. The trigger is now the second. **Opened 2026-11-29, in milestone 2a's triage.** WL forms of 2a's builtins it does not build (§6.5): `Resultant` and `Discriminant` of factored input as a product of differences; `Coefficient` by a symbolic exponent (`x^s x` by `x^s` is `x`); `Together` and `FactorSquareFree` reading `x` as `(x^(1/2))^2` and `x^(-2/5)` as a denominator, and `Together` taking a common exponential factor out of a numerator; `Together`'s `Modulus` and `Trig` options; and `Exponent` of one term over a denominator in the form, which WL answers (`{1}` for `a x/(3 + x^3)`) though it leaves `(1 + x)/(3 + x)` unevaluated. Ten corpus cases are listed | milestone 2b's `Factor`, which the factored forms need; or a corpus case outside this list |
| D56 | **Opened 2026-12-04, in milestone 2b.** 2b's limits. Factorization in several variables by Kronecker substitution gives up past an image of degree 2^8 or 2^14 sub-multisets of its factors, and keeps the polynomial whole, so `Factor` is then a factorization but not a complete one (§5.5); homogeneous inputs and those linear in a variable are exempt. Univariate recombination is exponential (§5.5 step 4), with no van Hoeij. The `Modulus` option is built for `Factor` only: `Apart`, `PolynomialGCD`, `Cancel`, `Together`, `Expand`, `Coefficient`, `Exponent`, `Numerator`, `Denominator`, `Resultant`, `Discriminant`, `FactorSquareFree` and `Variables` stay unevaluated with it, and `TrigReduce` gives no `TrigReduce::modn`. `Apart` does not decompose in a variable that occurs as an algebraic function of `x` or as two exponentials of one base (`2^x` and `4^x`). `Factor` reads no inexact coefficients. 29 corpus cases are listed | a corpus case or user input that is a polynomial in several variables left whole, which makes evaluation and multivariate Hensel lifting (§5.5) the next step; or a measurement putting the `Modulus` option among the most-wanted missing behaviours |
| D57 | **Opened 2026-12-09, in milestone 3b.** 3b's limits (§6.5). `RootSum` resolves only rational roots. WL 15.0.1 writes a quadratic factor's roots as radicals (`RootSum[(# - 1)^2 (#^2 + 1) &, Log[x - #] # &]` is `2 Log[-1 + x] + I Log[-I + x] - I Log[I + x]`), sums a form that is a polynomial by symmetric functions (`RootSum[#^3 - 2 &, #^2 &]` is 0), and leaves the whole call when the form is a symbol with no definition (`RootSum[(# - 1)^2 (#^2 + 1) &, f]`), where here the rational root is taken out. So `Integrate`'s logarithmic part stays a `RootSum` where WL writes logarithms of radicals or `ArcTan`s: `Integrate[1/(x^2 + 1), x]` is `RootSum[1 + 4 #^2 &, # Log[2 # + x] &]`, not `ArcTan[x]`. Rioboo's algorithm (`bronstein2005_*.pdf` §2.8) is the way to real arctangents. A rational function with a parameter in a denominator, `1/(x + a)`, a definite integral, and a rational function past the dense limit stay unevaluated: the first needs §6.2's algorithm over ℚ(v₁, …, vₖ), the coefficient field D43 also waits on, which `Cassini.Poly.Fraction` now supplies but whose every operation reduces by a multivariate GCD (§5.3). `RootSum` also factors its polynomial over ℚ each time it is evaluated, and the kernel keeps no mark of an expression already evaluated, so an answer that keeps a `RootSum` pays a factorization on every evaluation that reaches it. The fix waits on this row: a quadratic's roots as radicals reshape `rootSumRoots`, and a shared `rationalRoots` beside `Cassini.Poly.Dispersion.integerRoots` would serve both; splitting the linear factors off in `writeIntegral` only moves the cost. **Fired 2026-12-10 at milestone 3c, and deferred again:** the tier-1 rules integrate a parameter in a power of a linear denominator, `1/(x + a)` being `Log[a + x]`, by substitution and the power rule, which is what the Rubi problems with a parameter in a denominator mostly are; a parameter in a quadratic one, `1/(x^2 + a)`, still stays. One rational problem of the independent suites, `(a x + b)/(1 + x^2)`, is answered with a `RootSum` and a parameter, and was undecided, §7.8's exact check being over ℚ, until PR 42's review gave `isZero` the trace of a `RootSum` (§5.6's layer 2″), over the field of the parameters: it is solved. The real form waits as before; no rule needed it | a corpus case, a user, or the tier-1 rules (3c) needing `Integrate`'s real form or a parameter; or the transcendental Risch track, whose integrands carry their tower's generators as parameters; or a profile with `RootSum`'s factorization in it |
| D58 | **Opened 2026-12-09, planning 3c.** The full Rubi suite (§7.8) runs in `cassini-corpus` every night, in full, like the other fetched corpora (§2.8, D45). It has 72,253 problems under a five-second limit each. A problem left unevaluated costs little, but the bound is about 100 hours, past GitHub's six-hour job limit, so the run's time is recorded with each count, and the run is bounded. It is its own job in `nightly.yml`, apart from the oracle and the other corpora, so a run cut short loses nothing of theirs, with a `timeout-minutes` of 330. Inside that, `cassini-corpus` gives the Rubi source a budget of five hours of wall clock, and runs the ratchet's solved IDs first, so the budget never leaves a regression unchecked while the solved problems alone fit in it; their twenty-second grace limit (§7.8) is spent from the same budget, and only by a solved problem that passes five seconds. A problem the budget does not reach is reported as *not run*, in its own count, and is not a failure; the counts are written for the rest. The job and the budget land with the source, in 3c. **Landed 2026-12-10 in 3c:** the full run took 275 s on eight threads, with 14 *slow* and none *not run* (§10, 3c), far inside the trigger | the nightly run of the suite taking more than an hour, or any run reaching the budget, which makes the choice one of sharding it by folder across runs, running it weekly, or running only the in-scope problems that are not yet solved; or the *slow* count (§7.8) growing from night to night, or a ratchet failure past the grace limit that a re-run does not reproduce, which makes the choice one of replacing the wall-clock limit with a count of evaluation steps |
| D59 | **Opened 2026-12-12, in PR 42's review.** The tier-1 rules (§6.2) reduce `x^m F^v`, `Log[v]^n`, `x^m Log[c x]^n`, and `x^m` times a sine or cosine by parts one step at a time, each step an evaluation of `Int` inside the last, so their depth grows with the exponent and passes `$RecursionLimit` at about 340. `Integrate` catches the limit from its own `Int` evaluation and stays unevaluated (regression case 0161), where WL answers. The alternative, rules that write the whole reduction as one finite sum (`∫xᵐeˣ = eˣ Σₖ (−1)ᵏ m!/(m−k)! x^(m−k)`), costs a rule per family and a form that must match WL's; nothing has asked for an exponent past a few dozen, so the catch is the fix for now | a corpus case, a user, or the Rubi ratchet needing a by-parts family past the recursion limit; or a profile showing the step-at-a-time reduction's cost at an exponent the limit allows |
| D60 | **Opened 2026-12-17, in PR 44.** `Degree`, `GoldenRatio`, `EulerGamma`, `Catalan`, `Glaisher` and `Khinchin` are defined with WL's attributes and no value, so they are symbols to every builtin, as `GroebnerBasis` needs (§6.5). WL also knows their values, and none of that is built. Their numerical values are D9's: comparisons such as `2 < Khinchin < 3` and `Round` of a power such as `Round[Glaisher^100]`. Their exact values are this row's: the elementary functions of a rational multiple of `Degree`, which WL reads as `π/180` (`Sin[60 Degree]` is `Sqrt[3]/2`, `wolfram/Sin/BasicExamples/2`), though `Degree` alone stays; and `GoldenRatio` as `(1 + Sqrt[5])/2`, so that `Equal` decides it and `Simplify[1 + 1/GoldenRatio - GoldenRatio]` is 0 (`wolfram/MatchQ/BasicExamples/3`). The first fits §4.11's rules for a rational multiple of `Pi`, the second an `isZero` layer (§5.6). The infinite sums and products on `Glaisher`'s and `Khinchin`'s pages are D21's. The corpus lists each such case as D60, D9 or D21 | a corpus measurement (§7.9) putting one of them among the most-wanted missing behaviours, a user, or D9's numerics landing, which settle the comparisons and `Round` |
| D61 | **Opened 2026-12-17, with §6.6.** A matrix is a `List` of `List`s, as WL writes one, with no array type in `Expr`: every structural builtin works on it unchanged, and the shape is checked by the builtin that needs one. `SparseArray`, packed arrays and the `Dimensions`-keyed storage they imply are not built, so a large or sparse matrix costs a boxed `Vector` of boxed `Expr`s per row (§3.3), and the elimination converts it to `Cassini.Matrix`'s dense form on every call | a corpus measurement (§7.9) putting `SparseArray` among the most-wanted missing behaviours; or §8.5 showing the conversion between `Expr` and `Cassini.Matrix`, not the elimination, as the cost of a linear-algebra builtin |
| D62 | **Opened 2026-12-17, with §6.6.** `Grad`, `Div`, `Curl` and `Laplacian` are built in Cartesian coordinates only. WL's third argument, a coordinate system such as `"Spherical"` or `"Cylindrical"`, with its scale factors and its chart's own variable names, leaves the call unevaluated | a corpus measurement (§7.9) or a user putting a curvilinear coordinate system among the most-wanted missing behaviours |

### 11.3 Provenance

The research is `notes/cas-haskell.md`, with its bibliography in `notes/cas-haskell-bibliography.md`
and the documents in `references/`; per §0.3 this document cites them by path and does not restate
facts about them. The corpus is gitignored, so a fresh clone has the indexes and none of the
documents: `references/downloaded-references-summary.md`'s Source column is how to re-fetch them,
and `references/CLAUDE.md` holds the corpus rules, including which copies have OCR defects that make
`grep` lie in both directions.

`book/` is not part of that research and not a source for this document. It is a separate text on
the algebraic case of integration (§6.2), with its own `CLAUDE.md`; its outline and plan are in
`references/bronstein-volume-2/`. Its built PDF, `book/build/volume2.pdf`, is gitignored like the
corpus, so a fresh clone has the LaTeX and no PDF until `./book/build.sh` is run, which needs
`lualatex`.
