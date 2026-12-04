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
"""

import re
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


def builtin(t):
    """The builtin call, run in SymPy."""
    head, args = t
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
