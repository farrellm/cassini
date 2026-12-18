#!/usr/bin/env python3
"""Evaluate a FullForm script's polynomial builtins in SymPy, in Cassini's
script format.

DESIGN.md §7.5: cassini-oracle compares Cassini with SymPy on simplification
and polynomial arithmetic, semantically, since the two systems' normal forms
differ. This is the SymPy side. It reads a script on stdin (one FullForm
input per line; blank lines and whole-line (* ... *) comments are not
inputs); each input is one call of a builtin SymPy has, with arguments made
of numbers, symbols, Plus, Times, Power and Rational. It writes, for input k,

    Out[k]: <FullForm>        or    Out[k]: ?sympy:<reason>

where the second is an input SymPy cannot take, which the oracle reports as
inconclusive. SymPy emits no messages. Run it from cassini-core/ with -I:

    $CASSINI_SYMPY_PYTHON -I oracle/sympy_eval.py < script.in

GroebnerBasis and PolynomialReduce (milestone 3d) are read as WL reads them:
the variables given, then the others in canonical order, which for the plain
symbols of the cases is by name; MonomialOrder -> Lexicographic,
DegreeLexicographic or DegreeReverseLexicographic; Modulus -> p; and for
GroebnerBasis a third argument of variables to eliminate. A basis is written
as WL writes it, whichever system computed it: over Q each element primitive
over Z with a positive leading coefficient, modulo p monic with residues in
[0, p), ascending by leading monomial.

With --singular PATH, GroebnerBasis is computed by that Singular executable
instead (DESIGN.md §7.5: Singular is the reference for Groebner bases), and
every other input by SymPy as before. The ring is the variables with Singular's
lp, Dp or dp ordering, std under option(redSB); SymPy only reads its answer.
"""

import re
import subprocess
import sys

import sympy

TOKEN = re.compile(r"\s*(?:(-?\d+)|([A-Za-z$][A-Za-z0-9$`]*)|(\[|\]|,))")


def tokens(text):
    pos = 0
    out = []
    text = text.strip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError("cannot read %r" % text[pos:])
        out.append(m.group(1) or m.group(2) or m.group(3))
        pos = m.end()
    return out


def parse(text):
    """FullForm to a tree: an int, a name, or (head, [arguments])."""
    ts = tokens(text)

    def expr(i):
        t = ts[i]
        if re.fullmatch(r"-?\d+", t):
            return int(t), i + 1
        i += 1
        if i < len(ts) and ts[i] == "[":
            i += 1
            args = []
            if ts[i] == "]":
                return (t, args), i + 1
            while True:
                a, i = expr(i)
                args.append(a)
                if ts[i] == ",":
                    i += 1
                elif ts[i] == "]":
                    return (t, args), i + 1
                else:
                    raise ValueError("expected , or ]")
        return t, i

    tree, i = expr(0)
    if i != len(ts):
        raise ValueError("trailing input")
    return tree


CONSTANTS = {"E": sympy.E, "Pi": sympy.pi}
FUNCTIONS = {"Sin": sympy.sin, "Cos": sympy.cos, "Exp": sympy.exp}


def to_sympy(t):
    if isinstance(t, int):
        return sympy.Integer(t)
    if isinstance(t, str):
        return CONSTANTS.get(t, sympy.Symbol(t))
    head, args = t
    xs = [to_sympy(a) for a in args]
    if head == "List":
        return sympy.Tuple(*xs)
    if head == "Equal":
        return sympy.Eq(*xs, evaluate=False)
    if head == "Plus":
        return sympy.Add(*xs)
    if head == "Times":
        return sympy.Mul(*xs)
    if head == "Power":
        return sympy.Pow(*xs)
    if head == "Rational":
        return sympy.Rational(*xs)
    if head in FUNCTIONS:
        return FUNCTIONS[head](*xs)
    raise ValueError("no SymPy for %s" % head)


ORDERS = {
    "Lexicographic": ("lex", "lp"),
    "DegreeLexicographic": ("grlex", "Dp"),
    "DegreeReverseLexicographic": ("grevlex", "dp"),
}

SINGULAR = None


def options(args):
    """The positional arguments, the order's name and the modulus."""
    positional = []
    order, modulus = "Lexicographic", 0
    for a in args:
        if isinstance(a, tuple) and a[0] in ("Rule", "RuleDelayed"):
            name, value = a[1]
            if name == "MonomialOrder" and value in ORDERS:
                order = value
            elif name == "Modulus" and isinstance(value, int):
                modulus = abs(value)
            else:
                raise ValueError("option %r" % (a,))
        else:
            positional.append(a)
    return positional, order, modulus


def elements(t):
    if isinstance(t, tuple) and t[0] == "List":
        return [to_sympy(a) for a in t[1]]
    return [to_sympy(t)]


def difference(e):
    return e.lhs - e.rhs if isinstance(e, sympy.Equality) else e


def layout(given, exprs):
    """The given variables, then the others by name."""
    others = set().union(*(e.free_symbols for e in exprs)) - set(given) if exprs else set()
    return list(given) + sorted(others, key=lambda v: v.name)


def residues(e, gens, modulus):
    """A polynomial modulo a prime, each coefficient its residue in [0, p)."""
    terms = sympy.Poly(e, *gens, modulus=modulus).terms()
    return sum((int(c) % modulus * sympy.Mul(*[v**k for v, k in zip(gens, m)]) for m, c in terms), sympy.Integer(0))


def written(gens, order, modulus, basis):
    """A basis as WL writes it."""
    key = sympy.polys.orderings.monomial_key(ORDERS[order][0])
    out = []
    for g in basis:
        p = sympy.Poly(g, *gens, modulus=modulus) if modulus else sympy.Poly(g, *gens, domain="QQ")
        if p.is_zero:
            continue
        if modulus:
            p = p.monic()
            e = residues(p.as_expr(), gens, modulus)
        else:
            _, q = p.clear_denoms()
            _, q = q.primitive()
            lead = q.coeffs(order=ORDERS[order][0])[0]
            if lead < 0:
                q = -q
            e = q.as_expr()
        out.append((key(p.monoms(order=ORDERS[order][0])[0]), e))
    return [e for _, e in sorted(out, key=lambda kv: kv[0])]


def groebner(args):
    positional, order, modulus = options(args)
    polys = [difference(e) for e in elements(positional[0])]
    given = elements(positional[1]) if len(positional) > 1 else []
    eliminated = elements(positional[2]) if len(positional) > 2 else []
    if eliminated and order != "Lexicographic":
        raise ValueError("elimination in a degree order")
    gens = layout(eliminated + given, polys)
    if not gens:
        raise ValueError("no variables")
    if SINGULAR:
        basis = singular_std(polys, gens, order, modulus)
    else:
        kw = {"modulus": modulus} if modulus else {}
        basis = list(sympy.groebner(polys, *gens, order=ORDERS[order][0], **kw).exprs) if polys else []
    basis = [g for g in basis if not (g.free_symbols & set(eliminated))]
    return sympy.Tuple(*written(gens, order, modulus, basis))


def singular_std(polys, gens, order, modulus):
    """The reduced basis by Singular's std."""
    names = ",".join(v.name for v in gens)
    ideal = ",".join(sympy.sstr(sympy.expand(p)).replace("**", "^") for p in polys) or "0"
    script = (
        "ring r = %d, (%s), %s;\noption(redSB);\nshort = 0;\n"
        "ideal g = std(ideal(%s));\n"
        "int k; for (k = 1; k <= size(g); k++) { print(string(g[k])); }\nquit;\n"
    ) % (modulus, names, ORDERS[order][1], ideal)
    run = subprocess.run([SINGULAR, "-q", "--no-rc"], input=script, capture_output=True, text=True, timeout=60)
    if run.returncode != 0:
        raise ValueError("Singular failed")
    symbols = {v.name: v for v in gens}
    return [sympy.sympify(l.replace("^", "**"), locals=symbols) for l in run.stdout.split() if l.strip() != "0"]


def polynomial_reduce(args):
    positional, order, modulus = options(args)
    p = to_sympy(positional[0])
    divisors = elements(positional[1])
    given = elements(positional[2]) if len(positional) > 2 else layout([], [p] + divisors)
    kw = {"modulus": modulus} if modulus else {}
    qs, r = sympy.reduced(p, divisors, *given, order=ORDERS[order][0], **kw) if divisors else ([], p)
    if modulus:
        qs, r = [residues(q, given, modulus) for q in qs], residues(r, given, modulus)
    return sympy.Tuple(sympy.Tuple(*[sympy.expand(q) for q in qs]), sympy.expand(r))


def builtin(t):
    """The builtin call, run in SymPy."""
    head, args = t
    if head == "GroebnerBasis":
        return groebner(args)
    if head == "PolynomialReduce":
        return polynomial_reduce(args)
    xs = [to_sympy(a) for a in args]
    if head == "PolynomialGCD":
        g = xs[0]
        for x in xs[1:]:
            g = sympy.gcd(g, x)
        return g
    if head == "Cancel":
        return sympy.cancel(*xs)
    if head == "Together":
        return sympy.together(*xs)
    if head == "Expand":
        return sympy.expand(*xs)
    if head == "Resultant":
        return sympy.resultant(*xs)
    if head == "Discriminant":
        return sympy.discriminant(*xs)
    if head == "FactorSquareFree":
        return sympy.sqf(*xs)
    if head == "Coefficient":
        n = xs[2] if len(xs) > 2 else 1
        return sympy.expand(xs[0]).coeff(xs[1], n)
    if head == "Exponent":
        return sympy.degree(xs[0], xs[1])
    raise ValueError("no SymPy builtin for %s" % head)


def fullform(e):
    e = sympy.sympify(e)
    if isinstance(e, sympy.Integer):
        return str(int(e))
    if isinstance(e, sympy.Rational):
        return "Rational[%d, %d]" % (e.p, e.q)
    if isinstance(e, sympy.Symbol):
        return e.name
    if e == sympy.E:
        return "E"
    if e == sympy.pi:
        return "Pi"
    if isinstance(e, sympy.Add):
        return "Plus[" + ", ".join(fullform(t) for t in e.args) + "]"
    if isinstance(e, sympy.Mul):
        return "Times[" + ", ".join(fullform(t) for t in e.args) + "]"
    if isinstance(e, sympy.Tuple):
        return "List[" + ", ".join(fullform(t) for t in e.args) + "]"
    if isinstance(e, sympy.Pow):
        return "Power[" + fullform(e.base) + ", " + fullform(e.exp) + "]"
    if isinstance(e, sympy.exp):
        return "Power[E, " + fullform(e.args[0]) + "]"
    for name, f in FUNCTIONS.items():
        if e.func == f:
            return name + "[" + ", ".join(fullform(t) for t in e.args) + "]"
    if e == sympy.S.NegativeInfinity:
        return "DirectedInfinity[-1]"
    raise ValueError("no FullForm for %r" % (e,))


def main():
    global SINGULAR
    if len(sys.argv) == 3 and sys.argv[1] == "--singular":
        SINGULAR = sys.argv[2]
    lines = [l.strip() for l in sys.stdin.read().splitlines()]
    inputs = [l for l in lines if l and not (l.startswith("(*") and l.endswith("*)"))]
    out = []
    for k, text in enumerate(inputs, 1):
        try:
            out.append("Out[%d]: %s" % (k, fullform(builtin(parse(text)))))
        except Exception as ex:
            out.append("Out[%d]: ?sympy:%s" % (k, type(ex).__name__))
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
