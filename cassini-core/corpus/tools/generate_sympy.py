#!/usr/bin/env python3
"""Generate the SymPy corpus: chosen cases of SymPy's test suite, as WL.

DESIGN.md §7.8: SymPy's tests are Python asserts, so this script does not
read them; it holds the inputs chosen from them, each cited by the test
function it comes from, runs SymPy on each, and writes the input as a WL
call and SymPy's answer as FullForm, in the script format the corpus suite
reads (§7.4). Its output is vendored under corpus/vendor/sympy/cases/.

Milestone 2a's cases: GCD, Cancel, Together, resultants, discriminants and
squarefree decomposition, from sympy/polys/tests/test_polytools.py and
sympy/polys/tests/test_rationaltools.py. Milestone 2b's: factorization, over
the integers and modulo a prime, from test_polytools.py, and partial
fractions from sympy/polys/tests/test_partfrac.py. An argument given as a
string is an option, written into the call as it is. A case whose answer SymPy writes in
a normal form WL does not share (Together's numerator left factored,
FactorSquareFree's factor order and content) is marked semantic: the suite
compares it by Equal, which is isZero (§5.6), not structurally.

Run it from cassini-core/ in a Python environment with SymPy:

    python -I corpus/tools/generate_sympy.py corpus/vendor/sympy/cases
"""

import os
import sys

import sympy
from sympy import (Add, Integer, Mul, Pow, Rational, Symbol, apart, cancel,
                   discriminant, factor, gcd, resultant, sin, cos, exp, sqf,
                   together)

x, y, z, a, b, c = sympy.symbols("x y z a b c")

# (group, WL head, SymPy function, arguments, semantic?, the SymPy test)
CASES = [
    # test_polytools.py::test_gcd
    ("gcd", "PolynomialGCD", gcd, (x**3 - 1, x**2 - 1), False, "test_gcd"),
    ("gcd", "PolynomialGCD", gcd, (8, 6), False, "test_gcd"),
    ("gcd", "PolynomialGCD", gcd, (x**2 - 3*x - 4, x**3 - 4*x**2 + x - 4), False, "test_gcd"),
    ("gcd", "PolynomialGCD", gcd, (x**2 + 8*x + 7, x**3 + 7*x**2 + x + 7), False, "test_gcd"),
    ("gcd", "PolynomialGCD", gcd, (4*x**2 + x + 2, 4*x**2 + x + 2), False, "test_gcd"),
    # test_polytools.py::test_gcd_numbers_vs_polys
    ("gcd", "PolynomialGCD", gcd, (3, 9), False, "test_gcd_numbers_vs_polys"),
    ("gcd", "PolynomialGCD", gcd, (3*x, 9), False, "test_gcd_numbers_vs_polys"),
    ("gcd", "PolynomialGCD", gcd, (Rational(3, 2), Rational(9, 4)), False, "test_gcd_numbers_vs_polys"),
    # test_polytools.py::test_gcd_list, pairwise
    ("gcd", "PolynomialGCD", gcd, (x**2 - 1, x**2 + 2*x + 1), False, "test_gcd_list"),
    ("gcd", "PolynomialGCD", gcd, (x**2 + 2*x + 1, x**2 + x), False, "test_gcd_list"),
    # test_polytools.py::test_terms_gcd and test_content, as GCDs
    ("gcd", "PolynomialGCD", gcd, (x**3*y*z + x*y, x*y**2), False, "test_terms_gcd"),
    ("gcd", "PolynomialGCD", gcd, (2*x*y + 6*x + 4, 6*x*y + 2), False, "test_content"),
    # test_polytools.py::test_resultant
    ("resultant", "Resultant", resultant, (x**2 - 2*x + 1, x**2 - 1, x), False, "test_resultant"),
    ("resultant", "Resultant", resultant, (x - a, x - b, x), False, "test_resultant"),
    # test_polytools.py::test_discriminant
    ("discriminant", "Discriminant", discriminant, (x**3 + 3*x**2 + 9*x - 13, x), False, "test_discriminant"),
    ("discriminant", "Discriminant", discriminant, (a*x**2 + b*x + c, x), False, "test_discriminant"),
    # test_polytools.py::test_sqf
    ("sqf", "FactorSquareFree", sqf, (x**5 - x**3 - x**2 + 1,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, ((2*x**2 + 2)**7,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, ((x**5 - x**3 - x**2 + 1) / (x**2 + y**2),), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (x - 1,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (-x - 1,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (6*x - 10,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, ((6*x - 10) / (3*x - 6),), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (x**2 - 2*x + 1,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (3 + x - x*(1 + x) + x**2,), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (sympy.expand((y - 2)**2 * (y + 2) * (x + 1)),), True, "test_sqf"),
    ("sqf", "FactorSquareFree", sqf, (sympy.expand((y - 2)**2 * (y + 2) * (z + 1)),), True, "test_sqf"),
    # test_polytools.py::test_cancel
    ("cancel", "Cancel", cancel, (Integer(0),), False, "test_cancel"),
    ("cancel", "Cancel", cancel, (Integer(7),), False, "test_cancel"),
    ("cancel", "Cancel", cancel, (x,), False, "test_cancel"),
    ("cancel", "Cancel", cancel, ((4*x**2 - 4) / (2*x - 2),), True, "test_cancel"),
    ("cancel", "Cancel", cancel, ((x**2/4 - 1) / (x/2 - 1),), True, "test_cancel"),
    ("cancel", "Cancel", cancel, ((x**2 - y) / (x - y),), True, "test_cancel"),
    ("cancel", "Cancel", cancel, ((x**2 - y**2) / (x - y),), False, "test_cancel"),
    ("cancel", "Cancel", cancel, ((x**3 - 1) / (x**2 - 1),), True, "test_cancel"),
    ("cancel", "Cancel", cancel, ((x**3/2 - Rational(1, 2)) / (x**2 - 1),), True, "test_cancel"),
    ("cancel", "Cancel", cancel, ((exp(2*x) + 2*exp(x) + 1) / (exp(x) + 1),), True, "test_cancel"),
    # test_rationaltools.py::test_together
    ("together", "Together", together, (Integer(0),), False, "test_together"),
    ("together", "Together", together, (Integer(1),), False, "test_together"),
    ("together", "Together", together, (x*y*z,), False, "test_together"),
    ("together", "Together", together, (x + y,), False, "test_together"),
    ("together", "Together", together, (1/x,), False, "test_together"),
    ("together", "Together", together, (1/x + 1,), True, "test_together"),
    ("together", "Together", together, (1/x + 3,), True, "test_together"),
    ("together", "Together", together, (1/x + x,), True, "test_together"),
    ("together", "Together", together, (1/x + Rational(1, 2),), True, "test_together"),
    ("together", "Together", together, (Rational(1, 2) + x/2,), True, "test_together"),
    ("together", "Together", together, (1/x + 2/y,), True, "test_together"),
    ("together", "Together", together, (1/(1 + 1/x),), True, "test_together"),
    ("together", "Together", together, (x/(1 + 1/x),), True, "test_together"),
    ("together", "Together", together, (1/x + 1/y + 1/z,), True, "test_together"),
    ("together", "Together", together, (1/(1 + x + 1/y + 1/z),), True, "test_together"),
    ("together", "Together", together, (1/(x*y) + 1/(x*y)**2,), True, "test_together"),
    ("together", "Together", together, (1/(x*y) + 1/(x*y)**4,), True, "test_together"),
    ("together", "Together", together, (1/(x**7*y) + 1/(x*y)**4,), True, "test_together"),
    ("together", "Together", together, (5/(2 + 6/(3 + 7/(4 + 8/(5 + 9/x)))),), True, "test_together"),
    ("together", "Together", together, (1 + 1/(x + 1)**2,), True, "test_together"),
    ("together", "Together", together, (1 + 1/(x*(1 + x)),), True, "test_together"),
    ("together", "Together", together, (1/(x*(x + 1)) + 1/(x*(x + 2)),), True, "test_together"),
    ("together", "Together", together, (1 + 1/(2*x + 2)**2,), True, "test_together"),
    ("together", "Together", together, (sin(1/x + 1/y),), False, "test_together"),
    ("together", "Together", together, (1/exp(x) + 1/(x*exp(x)),), True, "test_together"),
    # test_polytools.py::test_factor
    ("factor", "Factor", factor, (x**5 - x**3 - x**2 + 1,), False, "test_factor"),
    ("factor", "Factor", factor, (Integer(6),), False, "test_factor"),
    ("factor", "Factor", factor, (3*x,), False, "test_factor"),
    ("factor", "Factor", factor, (3*x**2,), False, "test_factor"),
    ("factor", "Factor", factor, ((2*x**2 + 2)**7,), False, "test_factor"),
    ("factor", "Factor", factor, ((x**5 - x**3 - x**2 + 1)/(x**2 - y**2),), False, "test_factor"),
    ("factor", "Factor", factor, (x - 1,), False, "test_factor"),
    ("factor", "Factor", factor, (-x - 1,), False, "test_factor"),
    ("factor", "Factor", factor, (6*x - 10,), False, "test_factor"),
    ("factor", "Factor", lambda f, _: factor(f, modulus=65537, symmetric=False),
     (x**11 + x + 1, "Rule[Modulus, 65537]"), False, "test_factor"),
    # test_polytools.py::test_factor_large
    ("factor", "Factor", factor, ((x**2 + 4*x + 4)**10000000*(x**2 + 1)*(x**2 + 2*x + 1)**1234567,), False, "test_factor_large"),
    ("factor", "Factor", factor, ((x**2 - y**2)**200000*(x**7 + 1),), False, "test_factor_large"),
    # test_partfrac.py::test_apart
    ("apart", "Apart", apart, (Integer(1),), False, "test_apart"),
    ("apart", "Apart", apart, (Integer(1), x), False, "test_apart"),
    ("apart", "Apart", apart, ((x**2 + 1)/(x + 1),), False, "test_apart"),
    ("apart", "Apart", apart, (1/(x + 2)/(x + 1),), False, "test_apart"),
    ("apart", "Apart", apart, (1/(x + 1)/(x + 5),), False, "test_apart"),
    ("apart", "Apart", apart, (x/2, y), False, "test_apart"),
]

FUNCTIONS = {sin: "Sin", cos: "Cos"}


def fullform(e):
    """FullForm text of a SymPy expression, in WL's heads."""
    if isinstance(e, str):
        return e
    e = sympy.sympify(e)
    if isinstance(e, Integer):
        return str(int(e))
    if isinstance(e, Rational):
        return "Rational[%d, %d]" % (e.p, e.q)
    if isinstance(e, Symbol):
        return e.name
    if isinstance(e, Add):
        return "Plus[" + ", ".join(fullform(t) for t in e.args) + "]"
    if isinstance(e, Mul):
        return "Times[" + ", ".join(fullform(t) for t in e.args) + "]"
    if isinstance(e, Pow):
        if e.base == sympy.E:
            return "Power[E, " + fullform(e.exp) + "]"
        return "Power[" + fullform(e.base) + ", " + fullform(e.exp) + "]"
    if isinstance(e, sympy.exp):
        return "Power[E, " + fullform(e.args[0]) + "]"
    if e.func in FUNCTIONS:
        return FUNCTIONS[e.func] + "[" + ", ".join(fullform(t) for t in e.args) + "]"
    raise ValueError("no FullForm for %r" % (e,))


def symbols_of(text):
    """The System` symbols a FullForm text mentions, as the scope rule reads."""
    known = ["Plus", "Times", "Power", "Rational", "Sin", "Cos", "E",
             "PolynomialGCD", "Cancel", "Together", "Resultant", "Discriminant", "FactorSquareFree",
             "Factor", "Apart", "Rule", "Modulus"]
    return sorted(s for s in known if s + "[" in text or (s == "E" and "Power[E," in text))


def main(out):
    rows = ["id\tstatus\tsession\tinput\tinexact\tsymbols\tcompare"]
    counts = {}
    for group, head, fn, args, semantic, test in CASES:
        counts[group] = counts.get(group, 0) + 1
        n = counts[group]
        session = "%s/%d" % (group, n)
        os.makedirs(os.path.join(out, group), exist_ok=True)
        call = head + "[" + ", ".join(fullform(arg) for arg in args) + "]"
        answer = fullform(fn(*args))
        with open(os.path.join(out, session + ".in"), "w") as f:
            f.write("(* sympy/polys/tests: %s *)\n%s\n" % (test, call))
        with open(os.path.join(out, session + ".expected"), "w") as f:
            f.write("Out[1]: %s\n" % answer)
        rows.append("\t".join([
            "sympy/" + session, "ok", session, "1", "0",
            ",".join(symbols_of(call + answer)), "semantic" if semantic else "structural",
        ]))
    with open(os.path.join(out, "index.tsv"), "w") as f:
        f.write("\n".join(rows) + "\n")
    print("%d cases from SymPy %s" % (len(CASES), sympy.__version__), file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1])
