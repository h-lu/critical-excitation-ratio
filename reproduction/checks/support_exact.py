"""Appendix D with the standard library only.

All intervals have rational endpoints. The polynomials on the transported
arcs are treated symbolically, and the tabulated dual data are decimal
rationals. This check is separate from checks/four/tail.py.
"""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

GRID = 10**48


def round_out(lo, hi):
    """Round both endpoints outward to multiples of 1/GRID."""
    assert lo <= hi
    return Q((lo*GRID)//1, GRID), Q(-((-hi*GRID)//1), GRID)


@lru_cache(maxsize=None)
def point_exp(v):
    if v < 0:
        lo, hi = point_exp(-v)
        assert lo > 0
        return round_out(1/hi, 1/lo)
    d = 0
    while v > 1:
        v /= 2
        d += 1
    a = total = Q(1)
    for i in range(1, 49):
        a *= v/i
        total += a
    lo, hi = round_out(total, total+a*v/49/(1-v/50))
    for _ in range(d):
        lo, hi = round_out(lo**2, hi**2)
    return lo, hi


def root(x):
    assert x >= 0
    a = isqrt((x*GRID**2)//1)
    assert a**2 <= x*GRID**2 < (a+1)**2
    return Q(a, GRID), Q(a+1, GRID)


def interval(x):
    return x if isinstance(x, tuple) else (Q(x), Q(x))


def plus(*terms):
    return tuple(map(sum, zip(*(interval(t) for t in terms))))


def mul(a, b):
    vals = [x*y for x in interval(a) for y in interval(b)]
    return min(vals), max(vals)


def exp_range(bounds):
    low, high = round_out(*bounds)
    return point_exp(low)[0], point_exp(high)[1]


def poly_product(*args):
    out = [Q(1)]
    for p in args:
        v = [Q(0)]*(len(out)+len(p)-1)
        for i, x in enumerate(out):
            for k, y in enumerate(p):
                v[i+k] += x*y
        out = v
    return out


def derivative(f):
    return [i*f[i] for i in range(1, len(f))]


def value(f, x):
    return sum(c*x**i for i, c in enumerate(f))


def bernstein(x, strict, *args):
    n = max(map(len, args))-1
    coeffs = [sum(p[j] for p in args if len(p) > j)*x**j/comb(n, j)
              for j in range(n+1)]
    for i in range(n+1):
        v = sum(comb(i, j)*coeffs[j] for j in range(i+1))
        assert v > 0 if strict else v >= 0


def coordinate_bound(a):
    # The jth row of the inverse uses j! times the coefficient
    # of degree j in each Lagrange cardinal polynomial.
    nodes = [Q(i, 2) for i in range(5)]
    total = [Q(0)]*5
    for t in nodes:
        f = poly_product(*[[-u/(t-u), 1/(t-u)] for u in nodes if u != t])
        assert all(value(f, u) == int(u == t) for u in nodes)
        for j in range(5):
            total[j] += factorial(j)*abs(f[j])*point_exp(a*t)[1]
    return max(total)


def transport(w, x, h, a):
    if not x:
        return list(map(interval, w)), interval(0)
    _, A, B, C, _ = w
    P = [Q(0), C, B/2, A/6, Q(1, 24)]
    D = [B+A*h/3+h*h/12, A+h/3, Q(1, 2)]
    d, p = derivative(D), derivative(P)
    bernstein(x, True, D)
    bernstein(x, True, poly_product(D, D), poly_product([-2], P))
    bernstein(x, False, d)
    bernstein(x, False, poly_product([2], D, d, p),
              poly_product([-1], p, p), poly_product([-2], P, d, d))
    q = plus(value(D, x), mul(-1, root(value(D, x)**2-2*value(P, x))))
    W = [interval(1), interval(A+x), plus(B+A*x+x*x/2, mul(-1, q)),
         plus(value(p, x), mul(-value(d, x), q)), interval(0)]
    penalty = mul(-2/h**2, mul(q, plus(point_exp(a*h), 1-h)))
    return W, plus(x, penalty)


def check():
    path = Path(__file__).resolve().parent / "four" / "tail.json"
    a, rows, rules = json.loads(path.read_text(), parse_float=Q, parse_int=Q)
    assert a == Q(34, 25)
    assert len(rows) == 63 and len(rules) == 255
    assert rows[0] == [1, 0, 0, 0, 0]
    assert all(len(w) == 5 and w[0] == 1 and w[4] == 0 for w in rows)
    bound = coordinate_bound(a)
    assert bound < 1252
    sums = [[interval(0) for _ in range(5)] for _ in rows]

    def index(i):
        assert i.denominator == 1 and 0 <= i < len(rows)
        return int(i)

    def accumulate(i, k, item):
        sums[i][k] = plus(sums[i][k], item)

    for rule, c in rules:
        assert c > 0
        i = index(rule[0])
        w = rows[i]
        if len(rule) == 1:
            for k in range(5):
                accumulate(i, k, c*(w[k]+(w[k-1] if k else 0)))
        else:
            _, x, h, t, j, sign = rule
            assert x >= 0 and t >= 0 and h > 0 and abs(sign) == 1
            j = index(j)
            W, scale = transport(w, x, h, a)
            weight = mul(c*sign, exp_range(plus(scale, -a*t)))
            for k in range(5):
                v = plus(*(mul(W[l], t**(k-l)/factorial(k-l)) for l in range(k+1)))
                accumulate(j, k, mul(v, weight))
                accumulate(i, k, -c*w[k])

    target = sums[0][0][0]
    sums[0][0] = interval(0)
    error = sum(max(abs(t) for t in entry) for row in sums for entry in row)
    assert target > Q("0.00055714") and error < Q("2e-14")
    assert target-bound*error > Q("0.00055714")
    print("Inverse row bound < 1252")
    print("63 directions, 255 positive coefficients")
    print("Target > 0.00055714, l1 error < 2e-14, gap > 0.00055714")
    print("PASS rational support proof for all n >= 5")


if __name__ == "__main__":
    check()
