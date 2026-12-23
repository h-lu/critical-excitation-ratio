"""Exact rational certificate for the Hilbert space bound in the compression appendix.
Python 3.10+. The default uses only the standard library. The optional
--cross option checks via a second polynomial recurrence using python-flint.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm
import argparse
import hashlib
import json

K = 72
C0 = Q(6035213, 10**7)
C1 = Q(11, 100)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def trace_coefficients(n, cutoff=K):
    """Exponential series coefficients of tr(Z^2), at one integer dimension.

    T = n A, R = n projection.  D[k] = sum_i binom(k,i) (T')^i R T^(k-i).
    Store the flattened symmetric R D[k] R as integral vectors.
    """
    d = [[n * int(i == j) - 1 for i in range(n)] for j in range(n)]
    flat = [[]]
    for _ in range(cutoff - 1):
        # d T by row suffix sums.  Add its transpose to get T' d + d T.
        w = []
        for row in d:
            u, r = 0, [0] * n
            for col in reversed(range(n)):
                r[col] = row[col] + 2 * u
                u += row[col]
            w.append(r)
        d = [[a + b for a, b in zip(row, col)]
             for row, col in zip(w, zip(*w))]
        sums = [sum(row) for row in d]
        total = sum(sums)
        flat.append([n*n*a - n*(r + c) + total
                     for row, r in zip(d, sums) for a, c in zip(row, sums)])
    out = [Q(0), Q(0)]
    for k in range(2, cutoff + 1):
        u = 0
        for i in range(1, k//2 + 1):
            r = sum(a*b for a, b in zip(flat[i], flat[k-i]))
            u += (1 if i*2 == k else 2) * comb(k, i) * r
        out.append(Q(u, n**(k + 6)))
    return out


def interpolate():
    """Recover S[k](v) by Newton interpolation on v=1/n^2."""
    m = K//2 + 1
    data = [trace_coefficients(n) for n in range(1, m+1)]
    xs = [Q(1, n*n) for n in range(1, m+1)]
    out = []
    for k in range(K+1):
        col = [row[k] for row in data]
        coefs = []
        for j in range(m):
            coefs.append(col[0])
            col = [(b - a) / (xs[i+j+1] - xs[i])
                   for i, (a, b) in enumerate(zip(col, col[1:]))]
        require(not any(coefs[k//2+1:]), "degree")
        p = [coefs[-1]]
        for j in reversed(range(m-1)):
            p = [a - xs[j]*b for a, b in zip([Q(0)]+p, p+[Q(0)])]
            p[0] += coefs[j]
        out.append(p)
    return out


def check_tail():
    r = Q(7, 2)
    b = Q(1 + r/5) / (1 - r/5)
    ao = 4 / r
    a = Q(12, 5)
    k = K + 1
    require(2*b**20 * ao**k * (1 + 2*k)**2 < a**k, "tail base")
    require(ao * (1 + 2*(k+1))**2 < a * (1 + 2*k)**2, "tail ratio")


def differences(s):
    ans = []
    for k in range(2, K+1):
        row = [(4**k - 2*2**k) * comb(k, j) * C0**(k-j) * C1**j
               for j in range(k+1)]
        for j in range(k//2+1):
            row[j] -= s[k][j]
        ans.append(row)
    return ans


def prove_positive(p, leaves, word=""):
    """Unnormalised integer de Casteljau at one half."""
    if min(p) > 0:
        leaves.append(word)
        return
    require(len(word) < 30 and min(p[0], p[-1]) > 0, "positivity")
    left, right = [], []
    while p:
        left.append(p[0] << (len(p)-1))
        right.append(p[-1] << (len(p)-1))
        p = [a + b for a, b in zip(p, p[1:])]
    prove_positive(left, leaves, word+"0")
    prove_positive(right[::-1], leaves, word+"1")


def verify():
    check_tail()
    s = interpolate()
    polys = differences(s)
    partitions = []
    for j in range(K+1):
        coeffs = []
        for i, row in enumerate(polys):
            v = sum(row[k] * comb(K-k, j-k) / 25**k
                    for k in range(min(j+1, len(row))))
            coeffs.append(v * 6**i / (comb(K-2, i)*factorial(i+2)))
        denom = lcm(*(z.denominator for z in coeffs))
        nums = [z.numerator * (denom // z.denominator) for z in coeffs]
        leaves = []
        prove_positive(nums, leaves)
        partitions.append(leaves)
    digest = hashlib.sha256(json.dumps(
        [[str(c) for c in row] for row in s], separators=(",", ":")
    ).encode("ascii")).hexdigest()
    print("tail from", K+1, "PASS")
    print("S coefficients SHA256", digest)
    print("Bernstein rows", len(partitions), "leaves", sum(map(len, partitions)),
          "max depth", max(len(w) for row in partitions for w in row))
    for cell in sorted(set(map(tuple, partitions))):
        idx = [i for i, p in enumerate(partitions) if p == list(cell)]
        print("rows", idx[0], "to", idx[-1], "count", len(idx), "cells", *cell)
    print("positive for all s>0 and 0<=v<=1/25 PASS")
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cross", action="store_true")
    args = parser.parse_args()
    s = verify()
    if args.cross:
        from gram import coefficients
        second = coefficients(K)
        require(len(second) == len(s), "cross length")
        for i, (p, q) in enumerate(zip(s, second)):
            require(q.degree() < len(p), "cross degree")
            for j, r in enumerate(p):
                require(r.numerator == q[j] * r.denominator, (i, j))
        print("second Gram recurrence PASS")

