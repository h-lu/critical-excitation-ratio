"""Rational comparisons for the small dimensions, without the contact equations.

Appendix B, final paragraph and Appendix C, individual orders. The determinant
interpolation uses only the original matrices of order eight. All output values
are derived from the rational parameters and the matrix formulas in the text.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, lcm, prod

import bound

if not __debug__:
    raise RuntimeError("Run without -O.")


def small_compressions():
    # Use the same coefficient and subdivision procedures as in Appendix B.
    r, upper, a = Q(5, 2), 11**3, Q(611, 250)
    cutoff = 96
    k = cutoff + 1
    assert 2*upper**4*(4/r)**k*(1+2*k)**2 < a**k
    assert 4/r*(1+2*(k+1))**2 < a*(1+2*k)**2
    for n, c, cells in [(3, Q(31, 50), ["0", "1"]),
                        (4, Q(611, 1000), ["0", "10", "11"])]:
        assert 4*c >= a
        row = bound.trace_coefficients(n, cutoff)
        coeff = [((4*c)**j - 2*(2*c)**j - row[j])*6**(j-2)
                 / (comb(cutoff-2, j-2)*factorial(j)) for j in range(2, cutoff+1)]
        denom = lcm(*(v.denominator for v in coeff))
        paths = []
        bound.prove_positive([int(v*denom) for v in coeff], paths)
        assert paths == cells
        print("n =", n, "price <=", c, "cutoff", cutoff, "paths", *paths)


N = 8
D = Q(1, N)
PRICE = Q(17, 50)
V = Q(12, 5)
# weight, h, r, t, q' where L=q' exp(dt).
DATA = [(8, 1, Q(19, 10), 12, Q(13198, 1000)),
        (3, 1, Q(7, 2), 15, Q(25154, 1000)),
        (20, 2, Q(23, 20), 10, Q(8585, 1000)),
        (31, 4, Q(5, 8), 19, Q(59442, 1000)),
        (85, 4, Q(29, 40), 8, Q(5585, 1000))]


def determinant(a):
    """Fraction-free elimination with row interchanges."""
    b = [row[:] for row in a]
    previous, sign = 1, 1
    for j in range(N-1):
        m = next((i for i in range(j, N) if b[i][j]), None)
        if m is None:
            return 0
        if m != j:
            b[m], b[j] = b[j], b[m]
            sign = -sign
        pivot = b[j][j]
        for i in range(j+1, N):
            for k in range(j+1, N):
                t = b[i][k]*pivot-b[i][j]*b[j][k]
                b[i][k], rem = divmod(t, previous)
                assert rem == 0
        previous = pivot
    return sign*b[-1][-1]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def ratio(k, h, r, t, q):
    # All entries of k equal the corresponding coefficients of
    # sum_i P_i (D+z)^(8-i) - z^8, in ascending order.
    m = [[(1-r*D)*int(i == j)-r*int(i+1 == j)+r*int(i == N-1)*k[j]
          for j in range(N)] for i in range(N)]
    scale = lcm(*(x.denominator for row in m for x in row))
    b = [[int(x*scale) for x in row] for row in m]
    for _ in range({1: 0, 2: 1, 4: 2}[h]):
        b = multiply(b, b)
    e = [Q(t**i, factorial(i))/q for i in range(N)]
    unit = lcm(scale**h, *(x.denominator for x in e))
    matrix = [[b[i][j]*(unit//scale**h)+(int(e[j-i]*unit) if i <= j else 0)
               for j in range(N)] for i in range(N)]
    den = unit*((1-r*D)**h+1/q)
    assert den > 0 and den.denominator == 1
    return Q(determinant(matrix), int(den)**N)


def evaluate(index):
    p = (1,) + index
    k = [sum(p[i]*comb(N-i, j)*D**(N-i-j) for i in range(N+1-j))
         for j in range(N)]
    v = sum(p[i]*V**i for i in range(N+1))
    return sum(weight*v**(4-h)*ratio(k, h, r, t, q) for weight, h, r, t, q in DATA)


def cardinal(j):
    """Power coefficients of the polynomial binomial(x,j)."""
    c = [Q(1)]
    for i in range(j):
        c = [(a-i*b)/(i+1) for a, b in zip([Q(0)]+c, c+[Q(0)])]
    return c


def octic_coefficients():
    for weight, h, r, t, q in DATA:
        assert 0 < r < N and t > 0 and weight > 0
        x = (PRICE-D)*t
        assert 0 < x < 5
        assert sum(x**j/factorial(j) for j in range(30)) + x**30/factorial(30)/(1-x/31) < q

    # Multi-indices of total degree at most 4. Zero pads the tuple.
    nodes = [tuple(sequence.count(j) for j in range(1, N+1))
             for sequence in combinations_with_replacement(range(N+1), 4)]
    assert len(nodes) == len(set(nodes)) == 495
    values = {alpha: evaluate(alpha) for alpha in nodes}
    coeff = dict.fromkeys(nodes, Q(0))
    basis = [cardinal(i) for i in range(5)]
    for alpha in nodes:
        below = list(product(*(range(i+1) for i in alpha)))
        delta = sum((-1)**(sum(alpha)-sum(b))*values[b] *
                    prod(comb(i, j) for i, j in zip(alpha, b)) for b in below)
        for b in below:
            coeff[b] += delta*prod(basis[i][j] for i, j in zip(alpha, b))
    return coeff


def octic():
    coeff = octic_coefficients()
    assert max(coeff.values()) < -4
    print("n = 8, price >=", PRICE, "tests", len(DATA))
    print(len(coeff), "degree-four interpolation coefficients, each < -4")
    print("PASS rational comparisons at orders 3, 4 and 8")


if __name__ == "__main__":
    small_compressions()
    octic()
