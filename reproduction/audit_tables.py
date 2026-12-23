"""Transcription tests against the LaTeX source and the supplied transcripts.

Use python3 -B audit_tables.py. This is a consistency check, separate from
the mathematical verification in reproduce.py. Only the standard library
is required. No verification programs are imported or executed.
"""
import ast
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def rows(name, index=0):
    """Read a booktabs body, preserving the mathematical contents of cells."""
    s = read("sections/" + name + ".tex")
    body = s.split(r"\midrule")[index+1].split(r"\bottomrule")[0]
    return [[x.strip().strip("$") for x in line.split("&")]
            for line in body.strip().split(r"\\") if line.strip()]


def assignment(rel, target):
    source = ast.parse(read("checks/" + rel + ".py"))
    return next(ast.literal_eval(k.value) for k in ast.walk(source)
                if isinstance(k, ast.Assign) and getattr(k.targets[0], "id", "") == target)


def subdivisions():
    cells = re.findall(r"rows (\d+) to (\d+) count (\d+) cells ([01 ]+)",
                       read("results/bound.txt"))
    table = rows("compression")
    assert len(cells) == len(table) == 4
    orders = []
    for (label, path), (a, b, n, codes) in zip(table, reversed(cells)):
        assert label == (a if a == b else a + "$--$" + b)
        assert int(b) - int(a) + 1 == int(n)
        orders.extend(range(int(a), int(b)+1))
        assert path == r"\texttt{" + codes + "}"
        words = codes.split()
        assert sum(Q(1, 2**len(v)) for v in words) == 1
        assert all(not v.startswith(w) for i, v in enumerate(words)
                   for w in words[:i] + words[i+1:])
    assert orders == list(range(73))
    assert sum(int(n)*len(c.split()) for _, _, n, c in cells) == 384
    print("Appendix B. 73 rows, 384 prefix-free cells of full measure. All path lists match.")


def determinants():
    ratios = re.findall(r"k r t L (\S+) (\S+) (\S+) (\S+) Taylor PASS",
                        read("results/resolvent.txt"))
    data = assignment("resolvent", "DATA")
    table = rows("determinants")
    assert len(data) == len(ratios) == len(table) == 11
    for j, (row, record, (h, r, d)) in enumerate(zip(table, ratios, data), 1):
        assert list(map(Q, row)) == [j] + list(map(Q, record))
        assert list(map(Q, row[1:4])) == [h, Q(r, 100), Q(d, 10)]
        # Test the upward rounding against the exact expression of Appendix C.
        x = Q(1689, 5000)*Q(row[3])
        upper = sum(x**k/factorial(k) for k in range(160))
        upper += x**160/(factorial(160)*(1-x/161))
        rounded = Q(row[4])
        assert (rounded*10**5).denominator == 1
        assert rounded-Q(1, 10**5) < upper <= rounded
    print("Table 1. All 44 parameters, including 11 upward roundings, match.")
    octic = re.findall(r"^\s*(\d+)&(\d+)&([0-9.]+)&(\d+)&([0-9.]+)&(\d+)(?:\\\\)?$",
                       read("sections/determinants.tex"), re.M)
    tests = re.findall(r"\((\d+), (\d+), Q\((\d+), (\d+)\), (\d+), Q\((\d+), (\d+)\)\)",
                       read("checks/small_bounds.py"))
    assert len(tests) == len(octic) == 5
    for j, (row, params) in enumerate(zip(octic, tests), 1):
        weight, h, a, b, t, c, d = map(int, params)
        assert list(map(Q, row)) == [j, h, Q(a, b), t, Q(c, d), weight]
    print("Appendix C.2. All five weighted determinant rows agree with the rational program.")


def contacts():
    table = rows("small")
    assert len(table) == 9
    brackets = re.findall(r"(0\.\d+)&<\\gamma_(\d)<(0\.\d+)",
                          read("sections/comparison.tex"))
    assert len(brackets) == 2
    cases = [("three/base", "table", "cubic", "x y eps a s t u v theta", 27),
             ("four/base", "guess", "four/root", "u w h a s t v y c", 8)]
    for i, ((path, key, log, axes, power), (lo, n, hi)) in enumerate(zip(cases, brackets), 1):
        assert int(n) == 2 + i
        centers = [Q(t[i]) for t in table]
        assert centers == list(map(Q, assignment(path, key)))
        data = read("results/" + log + ".txt")

        def ball(name):
            pattern = "^" + name + r" \[(\S+) \+/- (\S+)\]$"
            v, e = map(Q, re.search(pattern, data, re.M).groups())
            assert e > 0
            return v-e, v+e

        for axis, center in zip(axes.split(), centers):
            left, right = ball(axis)
            radius = Q(1, 10**power)
            assert center-radius < left < right < center+radius
        left, right = ball("a")
        assert Q(lo) < left/(1+left) < right/(1+right) < Q(hi)
        left, right = ball("gamma")
        assert Q(lo) < left < right < Q(hi)
        print(f"Table 2 and Theorem 11.2, n = {n}. All centers agree. Printed balls inside bounds.")


def cubic():
    table = rows("exclusion3")
    log = re.findall(r"^PASS (\d+) (\d+) (\[[0-9, ]+\])", read("results/cubic.txt"), re.M)
    assert len(table) == len(log) == 4
    for row, (a, b, record) in zip(table, log):
        counts = ast.literal_eval(record)
        assert row[0] == "[" + a + "," + b + "]"
        assert list(map(int, row[1:])) == [counts[k] for k in [0, 1, 5, 2, 3, 4, 6]]
        assert 2*sum(counts[1:]) == counts[0]+1
    print("Table 3. All four regions agree, including the order of the terminal tests.")


def durations():
    table = rows("exclusion4")
    tests = {int(row[k]): row[k+1:k+3] for row in table for k in (0, 3)}
    assert len(table) == 7 and sorted(tests) == list(range(3, 17))
    # Literal constant pairs from both implementations (hundredths in the second).
    for fname, scale in [("cover", 1), ("second", 100)]:
        code = read("checks/four/" + fname + ".py")
        values = next(ast.literal_eval(v) for v in ast.walk(ast.parse(code))
                      if isinstance(v, ast.Dict) and len(v.keys) == 8
                      and {getattr(x, "value", None) for x in v.keys} == {6, 7, 8, 10, 11, 12, 13, 16})
        for tag, times in values.items():
            assert [Q(t) / scale for t in times] == list(map(Q, tests[tag]))
    # For variable times check the ordered numerical parameters only.
    code = read("checks/four/cover.py")
    for tag in [3, 4, 5, 9, 14, 15]:
        line = next(s for s in code.splitlines() if f"k=={tag}:" in s and "s,t=" in s)
        constants = re.findall(r"R\('([.0-9]+)'\)", line)
        printed = re.findall(r"\d+\.\d+", " ".join(tests[tag]))
        assert list(map(Q, constants)) == list(map(Q, printed))
    print("Table 4. Fourteen IDs, eight constant duration pairs and six decimal lists match.")


def quartic():
    table = rows("exclusion4", 1)
    first = re.findall(r"^PASS (\w+) (\d+) (\d+) nodes (\d+) leaves (\d+) tests (.*)",
                       read("results/four/cover.txt"), re.M)
    second = re.findall(r"^(\w+) (\d+) (\d+) (\d+) tree nodes (\d+) certified subboxes "
                        r"(\d+) additional splits", read("results/four/second.txt"), re.M)
    totals = defaultdict(lambda: [0]*4)
    assert len(first) == len(second) == 12
    for (kind, a, b, n, leaves, record), row in zip(first, second):
        assert (kind, a, b, n) == row[:4]
        counts = ast.literal_eval(record)
        n, leaves, extra, subboxes, extra2 = map(int, (n, leaves, counts.get(99, 0), *row[4:]))
        assert n == 2*leaves-1 and subboxes == leaves+extra2
        assert sum(y for x, y in counts.items() if x < 32) == leaves
        assert sum(counts.get(k, 0) for k in range(32, 36)) == leaves-1
        totals[kind] = [u+v for u, v in zip(totals[kind], [n, leaves, extra, extra2])]
    assert len(totals) == len(table) == 3
    for row, kind in zip(table, ("cone", "bounded", "fast")):
        assert totals[kind] == list(map(int, row[1:]))
    print("Table 5. Both covers of 12 trees. Nodes, leaves, extra splits I and II",
          list(map(sum, zip(*totals.values()))))


def comparisons():
    lower, upper = Q(1689, 5000), Q("0.6035213")
    assert 1/upper > Q("1.656942") and 1/lower < 3
    assert upper+Q("0.11")/25 == Q("0.6079213") < Q("0.60804") == Q(9, 5)*lower == Q(".90")*2*lower
    assert Q(4, 3) < Q(".90")*Q(3, 2)
    assert 3*Q(".62") < Q(".90")*Q(59, 25)
    assert 4*Q(".611") < Q(".90")*8*Q(".34")
    assert Q("0.5759755962412664") < Q(34, 59)
    print("Section 11. The tested roundings and strict comparison gaps hold over the rationals.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    subdivisions()
    determinants()
    contacts()
    cubic()
    durations()
    quartic()
    comparisons()
    print("PASS author transcription checks.")

