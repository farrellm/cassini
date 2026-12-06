# Refactor plan

A survey of `cassini-core/src` (16,000 lines), `cassini-repl` and the test, bench and corpus
harnesses, made before any code changed. The tree is already disciplined: explicit exports,
house style enforced by lint, a module header citing each algorithm's source, and comments that
record *why*, often with a measurement. So the plan is a set of targeted changes. It is not a
rewrite. Ordered by impact:

## Problems found

1. **The arithmetic heads are matched by a guard, ~200 times.** `Call p [b, Num e] | p == sPower`,
   `Call p ts | p == sPlus`, `Call t fs | t == sTimes` recur across 23 modules (26 in
   `Builtins/Polynomial.hs` alone), and `apply sPower [b, e]` builds them. The guard hides the
   form being matched, splits one pattern into two halves, and needs a fresh name (`p`, `t`, `h`)
   each time. It also builds the argument list before the head is tested, which DESIGN.md §3.3
   warns about. `Cassini.Core.Expr` already has the right idiom, in `Infinity`: a synonym that tests
   the head first.
2. **`Cassini.Builtins.Polynomial` is 1,183 lines with three concerns.** These are WL's surface for
   GCD, resultant, coefficient and variables; the factored rational-term representation (`Factor`,
   `Rat`, reading, cancellation, the coprime basis, writing) that `Cancel`, `Together`, `Factor`
   and `Apart` share; and factorization and partial fractions.
3. **One preamble copied five times.** `together`, `factorSquareFree`, `factorExpr`,
   `factorModulo` and `apartIn` each read the input in its rational variables, put it over one
   denominator, turn a refused sum into `LargeExponent`, and cancel. Each copy spells the refusal
   case differently, and three handle refusals that cannot happen: `cancelFactors` can fail only
   with `LargeExponent`.
4. **Local helpers defined twice.** In `Builtins/Polynomial.hs`, `isSum` is defined twice, as a
   local in `polynomialGCD` and in `writeRat`. `factorsOf` is in Polynomial and again in
   `Simplify/Numeric`.
5. **Dead code and over-wide exports.** Unused anywhere: `Poly.GCD.contentIn`,
   `Poly.GCD.primitivePartIn` and `Syntax.Parser.parseExprs`. `Structure.numberOfParts` is an alias
   of `exprArity`. Exported but used only by their own module: `Poly.Factor.mignotteBound`,
   `Poly.Multi.leadingTerm`, `Simplify.Rational.expandProduct`/`expandPower` and
   `Syntax.Lexer.operatorTokens`.

## Changes, by impact

1. Add bidirectional pattern synonyms `Plus`, `Times` and `Power` to `Cassini.Core.Expr`. Each
   tests the head first, in the same form as `Infinity`. Rewrite the guard-and-`apply` sites outside
   the per-node hot paths to use them. Leave alone the evaluator, the matcher and
   `Simplify.Automatic`, whose `exprKind` dispatch is measured. Record the change in DESIGN.md §3.3.
2. Split `Cassini.Builtins.Polynomial`: keep the GCD, resultant, coefficient, exponent, variables,
   `Cancel` and `Together` there; move the factored-term representation to
   `Cassini.Builtins.Polynomial.RationalTerm`; move `FactorSquareFree`, `Factor` and `Apart` to
   `Cassini.Builtins.Factor`. Update DESIGN.md §2.2.
3. Replace the five preambles with one `readCancelled`.
4. Fold the duplicate local helpers into one each.
5. Delete the dead functions, and stop exporting `mignotteBound` and `operatorTokens`, which
   are implementation details.

## Left alone, on purpose

- `Eval`'s `evalStepN…` names and exports: they are DESIGN.md §4.4's numbered steps, and the trace
  goldens and DESIGN cite them.
- `headAttributes` in `Eval` and in `Pattern.Match`. They look duplicated but are not: the
  evaluator's also reads `Function`'s attribute argument (§4.13). The matcher's comment records a
  5% allocation cost for routing through another call.
- The hot-path `App (Sym c) as | c == …, … <- V.toList as` spelling in the evaluator and matcher,
  and `Simplify.Automatic`'s `exprKind`. These are deliberate, and the allocation gate holds them.
- Exports that look unused but are part of a documented or natural API, each named in DESIGN.md, in
  a doctest, or by its algorithm: Cohen's GPE procedures and his `Number_of_operands`
  (`numberOfParts`, an alias of `exprArity` that DESIGN.md §3.7 lists), the evaluation steps,
  `trialFactor`, `expandProduct`/`expandPower` (Cohen's `Expand_product`/`Expand_power`) and
  `Poly.Multi.leadingTerm`.
- Two `isNumber`s (`Syntax.Pretty`, `Simplify.Numeric`) and `Simplify.Numeric`'s local
  `factorsOf`: three-line predicates in modules at different layers. A shared home would be an
  import from one layer into another, which costs more than it saves.
- `operatorForm` in `Builtins.Structural` and `Builtins.Pattern`: the two put the operator's
  argument on opposite sides, as WL's `Apply[f][x]` and `MatchQ[p][x]` do. They look alike but
  are not the same function.
