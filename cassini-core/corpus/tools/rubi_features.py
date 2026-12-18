#!/usr/bin/env python3
"""Tabulate the Rubi suite's problems by the features they need (DESIGN.md §7.8).

    rubi_features.py NAMES VERBOSE [PASSING]

Run from cassini-core/, with corpus/fetched/rubi/ present (corpus/fetch.sh
--rubi). NAMES is a file of the System symbols the registry defines, one per
line, dumped as corpus/tools/scope_report.py's header says. VERBOSE is the
output of the cassini-corpus binary run from cassini-core/ as

    cassini-corpus --source rubi --verbose > VERBOSE

whose UNSOLVED, UNDECIDED, FAILED and UNREADABLE lines give each problem's
outcome; a problem in scope with none is solved. PASSING, by default
corpus/passing/rubi.txt, is only checked against the solved count.

Problems are read as Test.Rubi reads them: the suite's files in the same
order, nested comments removed, one problem per line beginning with "{", and
the same IDs. Scope is Test.Rubi's rule: every name in the integrand that
looks like a System symbol is in NAMES, and the integrand holds no inexact
number. The first line printed should equal cassini-corpus's own counts.

Features are read from names, as scope_report.py reads them: AREAS is one
regular expression per area, first match wins. An out-of-scope problem is
classed by what its integrand names that NAMES lacks; an unsolved one by the
non-elementary functions in Rubi's own answer, and failing those by its
integrand's shape (a radical, a symbolic exponent), each a regular
expression over the text. Rubi's answer is one antiderivative, not the only
one, so the non-elementary rows are upper bounds.

corpus/rubi-feature-analysis.md is this script's output, written up.
"""

import os
import re
import sys
from collections import Counter, defaultdict

VENDOR = "corpus/vendor/rubi"
FETCHED = "corpus/fetched/rubi"
INDEPENDENT = "0 Independent test suites"

GAVE_UP = "Rubi gives no antiderivative (Unintegrable, CannotIntegrate)"
INVERSE_HYPERBOLIC = "Inverse hyperbolic functions"
COMPLEX = "Complex numbers (I, Re, Im, Arg, Conjugate)"
INEXACT_AREA = "Inexact numbers (D9)"

# One regular expression per area, searched in order; the first match wins.
AREAS = [
    (GAVE_UP, r"^(Unintegrable|CannotIntegrate)$"),
    (COMPLEX, r"^(I|Re|Im|Arg|Conjugate|Complex)$"),
    ("Elliptic integrals and functions", r"^(Elliptic|Jacobi[A-Z][A-Z]|InverseJacobi|Weierstrass)"),
    ("Hypergeometric functions (2F1, AppellF1, pFq, 1F1)", r"^(Hypergeometric|AppellF1)"),
    ("Polylogarithms (PolyLog)", r"^(PolyLog|NielsenPolyLog)$"),
    ("Error and Fresnel functions", r"^(Erf|Erfc|Erfi|FresnelS|FresnelC|InverseErf)$"),
    ("Trigonometric and hyperbolic integrals (Si, Ci, Shi, Chi)",
     r"^(SinIntegral|CosIntegral|SinhIntegral|CoshIntegral)$"),
    ("Exponential and logarithmic integrals (Ei, E_n, li)", r"^(ExpIntegralEi|ExpIntegralE|LogIntegral)$"),
    ("Gamma family (Gamma, LogGamma, PolyGamma, Beta)", r"^(Gamma|LogGamma|Beta|PolyGamma|Pochhammer)$"),
    ("Zeta and Lerch", r"^(Zeta|HurwitzZeta|LerchPhi)$"),
    ("Lambert W (ProductLog)", r"^ProductLog$"),
    ("Bessel, Airy, Struve and others", r"^(Bessel|Airy|Struve|Kelvin|Hankel|Lommel|Mathieu|Meijer)"),
    ("Piecewise and conditional", r"^(Piecewise|ConditionalExpression|Boole|UnitStep|HeavisideTheta)$"),
    (INVERSE_HYPERBOLIC, r"^Arc(Sinh|Cosh|Tanh|Coth|Sech|Csch)$"),
]
COMPILED = [(a, re.compile(p)) for a, p in AREAS]
# The areas whose functions no elementary answer can stand in for, in the
# order an unsolved problem is classed; the first the answer uses wins.
NON_ELEMENTARY = [a for a, _ in AREAS[2:13]] + [COMPLEX]

IDENT = re.compile(r"(?<![A-Za-z0-9$`])([A-Za-z$][A-Za-z0-9$]*)")
INEXACT = re.compile(r"(?<![A-Za-z0-9])\d+\.\d*|(?<![A-Za-z0-9.])\.\d+")
RADICAL = re.compile(r"Sqrt\[|\^\(?-?\d+/\d+")
SYMBOLIC_EXPONENT = re.compile(r"\^\(?-?[a-z]|\^\([^)]*[a-z]")


def suite_files():
    """(where a file is read from, its path upstream), in Test.Rubi's order."""
    out = [(os.path.join(VENDOR, f), os.path.join(INDEPENDENT, f))
           for f in sorted(os.listdir(VENDOR)) if f.endswith(".m")]

    def walk(rel):
        for entry in sorted(os.listdir(os.path.join(FETCHED, rel) if rel else FETCHED)):
            r = os.path.join(rel, entry) if rel else entry
            if os.path.isdir(os.path.join(FETCHED, r)):
                yield from walk(r)
            elif entry.endswith(".m"):
                yield r

    if os.path.isdir(FETCHED):
        out += [(os.path.join(FETCHED, r), r) for r in walk("") if not r.startswith(INDEPENDENT)]
    return out


def uncomment(text):
    """WL's comments nest; a newline inside one is kept, as Test.Rubi keeps it."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth > 0:
            depth, i = depth - 1, i + 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def split_top(line):
    """{integrand, x, steps, answer} into its elements, at top-level commas."""
    body = line[1:-1] if line.endswith("}") else line[1:]
    parts, depth, cur = [], 0, []
    for c in body:
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if c == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return parts


def looks_system(name):
    """Test.Rubi's test: Rubi's parameters are never capitalised words, or I."""
    return name == "I" or (len(name) > 1 and name[0].isupper())


def area(name):
    for a, p in COMPILED:
        if p.search(name):
            return a
    return None


def read_problems(known, outcome):
    problems = []
    for path, upstream in suite_files():
        with open(path, encoding="utf-8") as f:
            text = f.read()
        base = "rubi/" + os.path.splitext(upstream)[0].replace(" ", "_")
        folder = upstream.split("/")[0].replace(" ", "_")
        lines = [l for l in uncomment(text).split("\n") if l.startswith("{")]
        for k, line in enumerate(lines, 1):
            pid = f"{base}/{k}"
            parts = split_top(line.strip())
            integrand = parts[0]
            answer = ",".join(parts[3:])
            missing = {n for n in IDENT.findall(integrand) if looks_system(n) and n not in known}
            inexact = bool(INEXACT.search(integrand))
            in_scope = not missing and not inexact and outcome.get(pid) != "unreadable"
            status = ("out of scope" if not in_scope else outcome.get(pid, "solved"))
            integrand_areas = {area(n) or "other" for n in missing}
            if inexact:
                integrand_areas.add(INEXACT_AREA)
            problems.append(dict(
                id=pid, folder=folder, status=status, missing=missing,
                integrand_areas=integrand_areas,
                answer_areas={a for n in IDENT.findall(answer) if looks_system(n) for a in [area(n)] if a},
                radical=bool(RADICAL.search(integrand)),
                symbolic_exponent=bool(SYMBOLIC_EXPONENT.search(integrand)),
            ))
    return problems


def bucket(p):
    """The problem's one row of the partition: (group, feature)."""
    if p["status"] in ("solved", "undecided", "failed"):
        return ("", p["status"])
    if p["status"] == "out of scope":
        for a in [INVERSE_HYPERBOLIC] + NON_ELEMENTARY + [INEXACT_AREA, "other"]:
            if a in p["integrand_areas"]:
                return ("Out of scope: the integrand needs", a)
    if GAVE_UP in p["answer_areas"]:
        return ("Unsolved", GAVE_UP)
    for a in NON_ELEMENTARY:
        if a in p["answer_areas"]:
            return ("Unsolved: Rubi's answer needs", a)
    if p["radical"]:
        return ("Unsolved, elementary answer: the integrand has", "a radical")
    if p["symbolic_exponent"]:
        return ("Unsolved, elementary answer: the integrand has", "a symbolic exponent")
    return ("Unsolved, elementary answer: the integrand has", "neither")


GROUPS = ["", "Out of scope: the integrand needs", "Unsolved: Rubi's answer needs", "Unsolved",
          "Unsolved, elementary answer: the integrand has"]


def row(cells):
    return "| " + " | ".join(str(c) for c in cells) + " |"


def main():
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    names, verbose = sys.argv[1:3]
    passing = sys.argv[3] if len(sys.argv) == 4 else "corpus/passing/rubi.txt"
    with open(names) as f:
        known = {l.strip() for l in f if l.strip()}
    outcome = {}
    with open(verbose) as f:
        for line in f:
            m = re.match(r"^(UNSOLVED|UNDECIDED|FAILED|UNREADABLE) (\S+)", line)
            if m:
                outcome[m.group(2)] = m.group(1).lower()
    with open(passing) as f:
        ratchet = {l.strip() for l in f if l.startswith("rubi/")}

    problems = read_problems(known, outcome)
    by_folder = defaultdict(list)
    for p in problems:
        by_folder[p["folder"]].append(p)
    folders = sorted(by_folder)
    status = Counter(p["status"] for p in problems)
    solved = {p["id"] for p in problems if p["status"] == "solved"}
    print(f"{len(problems)} problems, {len(problems) - status['out of scope']} in scope: "
          + ", ".join(f"{k} {v}" for k, v in status.most_common()))
    if solved != ratchet:
        print(f"note: {len(solved - ratchet)} solved not in the ratchet, "
              f"{len(ratchet - solved)} in the ratchet not solved")

    print("\n## By folder\n")
    print(row(["Folder", "Problems", "In scope", "Solved", "Undecided", "Unsolved"]))
    print(row([":---"] + ["---:"] * 5))
    for f in folders:
        c = Counter(p["status"] for p in by_folder[f])
        print(row([f.replace("_", " "), len(by_folder[f]), len(by_folder[f]) - c["out of scope"],
                   c["solved"], c["undecided"], c["unsolved"]]))

    print("\n## The partition, by folder\n")
    counts = defaultdict(Counter)
    for p in problems:
        counts[bucket(p)][p["folder"]] += 1
    print(row(["Group", "Feature"] + [f.split("_")[0] for f in folders] + ["Total"]))
    print(row([":---", ":---"] + ["---:"] * (len(folders) + 1)))
    for b in sorted(counts, key=lambda b: (GROUPS.index(b[0]), -sum(counts[b].values()))):
        print(row([b[0], b[1]] + [counts[b][f] or "" for f in folders] + [sum(counts[b].values())]))
    print(row(["", "Total"] + [len(by_folder[f]) for f in folders] + [len(problems)]))

    print("\n## Every area, counted wherever it occurs\n")
    print(row(["Area", "Integrands naming it", "Answers naming it", "Unsolved answers naming it"]))
    print(row([":---", "---:", "---:", "---:"]))
    for a, _ in AREAS:
        print(row([a, sum(a in p["integrand_areas"] for p in problems),
                   sum(a in p["answer_areas"] for p in problems),
                   sum(a in p["answer_areas"] for p in problems if p["status"] == "unsolved")]))

    symbols = Counter(n for p in problems for n in p["missing"])
    print("\nSymbols the out-of-scope integrands name that the registry lacks: "
          + ", ".join(f"`{n}` {c}" for n, c in symbols.most_common()))


if __name__ == "__main__":
    main()
