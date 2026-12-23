"""Second computation, entirely symbolic in v, no matrix samples."""
from flint import fmpq_poly as Poly
from math import comb


def coefficients(order):
    v = Poly([0, 1])
    p = [Poly([1]), Poly([1])]
    for i in range(2, order + 1):
        p.append((2*p[i-1] + (i-1)*v*p[i-2]) / (i+1))
    gram = [p]
    for i in range(1, order):
        gram.append([2*p[i-1]*p[j] - gram[i-1][j+1]
                     for j in range(order+1-i)])
    inner = {(i, j): gram[i][j] - p[i]*p[j]
             for i in range(1, order) for j in range(1, order+1-i)}
    out = [Poly() for _ in range(order+1)]
    for k in range(4, order+1):
        for i in range(2, k//2+1):
            j = k-i
            a = Poly()
            for u in range(1, i):
                for w in range(1, j):
                    if (u, w) > (i-u, j-w):
                        continue
                    multiplicity = 1 if (u, w) == (i-u, j-w) else 2
                    a += (multiplicity * comb(i, u) * comb(j, w)
                          * inner[u, w] * inner[i-u, j-w])
            if i < j:
                a *= 2
            out[k] += comb(k, i)*a
            if k+1 <= order:
                out[k+1] -= 2*(comb(k+1, i)+comb(k+1, j))*a
            if k+2 <= order:
                out[k+2] += 4*comb(k+2, i+1)*a
    return out

