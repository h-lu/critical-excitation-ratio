"""Two exact determinant inequalities suffice at n=7. No input data."""
from fractions import Fraction as Q
from math import comb, factorial

d = Q(1, 7)
price = Q(1689, 5000)


def product(a, b):
    return [sum(a[j] * b[i-j] for j in range(i+1)) for i in range(7)]


def diagonal_forms(h, r, t, q):
    # L=q*exp(dt). Check the strict price comparison by an upper sum.
    x = (price-d)*t
    if not 0 < x < 3:
        raise ArithmeticError("Taylor domain")
    upper = sum(x**j / factorial(j) for j in range(30))
    upper += x**30 / factorial(30) / (1-x/31)
    if not upper < q:
        raise ArithmeticError("price")
    unit = [Q(1)] + [Q(0)]*6
    m = [1-r*d, -r] + [Q(0)]*5
    denom = m if h == 1 else product(m, m)
    denom = [a + Q(t**j, factorial(j))/q for j, a in enumerate(denom)]
    g = []
    for i in range(7):
        g.append((r*unit[i] - sum(denom[j]*g[i-j] for j in range(1, i+1)))
                 / denom[0])
    forms = []
    for l in range(2*h-1):
        coeff = g.copy()
        if l >= h:  # only l=2 in the h=2 case
            coeff[0] -= r
        u = []
        for i in range(8):
            # Coefficient of x^6 in (d+x)^(7-i) g_l(d+x).
            v = sum(coeff[j]*comb(7-i, 6-j)*d**(1+j-i)
                    for j in range(max(0, i-1), 7))
            u.append(v + int(i == 0 and l == h-1))
        forms.append(u)
        g = product(g, m)
    return forms


def determinant(a):
    """Gaussian elimination over exact fractions."""
    a = [row.copy() for row in a]
    value = Q(1)
    for j in range(7):
        pivot = next((i for i in range(j, 7) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        value *= a[j][j]
        for i in range(j+1, 7):
            if a[i][j]:
                scale = a[i][j] / a[j][j]
                for k in range(j, 7):
                    a[i][k] -= scale * a[j][k]
    return value


def full_ratio(p, h, r, t, q):
    """Direct original seven-dimensional determinant quotient, with p[0]=1."""
    k = [sum(p[i] * comb(7-i, j) * d**(7-i-j) for i in range(8-j))
         for j in range(7)]
    m = [[(1-r*d)*int(i == j) - r*int(i+1 == j)
          + r*int(i == 6)*k[j] for j in range(7)] for i in range(7)]
    if h == 2:
        m = [[sum(m[i][a]*m[a][j] for a in range(7))
              for j in range(7)] for i in range(7)]
    for i in range(7):
        for j in range(i, 7):
            m[i][j] += Q(t**(j-i), factorial(j-i)) / q
    return determinant(m) / ((1-r*d)**h + 1/q)**7


def direct_check(coeff):
    # Unisolvent quadratic interpolation nodes with p[0]=1.
    count = 0
    for a in range(8):
        for b in range(a, 8):
            p = [1] + [int(i == a) + int(i == b) for i in range(1, 8)]
            first = full_ratio(p, 1, Q(37, 10), 15, Q(931, 50))
            second = full_ratio(p, 2, Q(6, 5), 10, Q(281, 40))
            val = second + Q(37, 1000)*first*sum(z*Q(5, 2)**i for i, z in enumerate(p))
            form = sum((1 + int(i != j))*p[i]*p[j]*v for i, j, v in coeff)
            if val != form:
                raise ArithmeticError(("7x7 interpolation", a, b))
            count += 1
    print(count, "full-size determinant pairs agree PASS")



def main():
    linear, = diagonal_forms(1, Q(37, 10), 15, Q(931, 50))
    below, diag, above = diagonal_forms(2, Q(6, 5), 10, Q(281, 40))
    def entry(i, j):
        return (diag[i]*diag[j] - below[i]*above[j]
                + Q(37, 1000)*Q(5, 2)**i*linear[j])
    out = []
    for i in range(8):
        for j in range(i, 8):
            u = (entry(i, j) + entry(j, i))/2
            if u >= 0:
                raise ArithmeticError((i, j, u))
            out.append((i, j, u))
    i, j, value = max(out, key=lambda row: row[2])
    if (i,j)!=(0,0) or value >= -Q(56,1000):
        raise ArithmeticError("coefficient bound")
    print("36 symmetric coefficients negative PASS")
    print("largest at", i, j, "exact value", value)
    direct_check(out)
    print("n=7 PASS at c =", price)


if __name__ == "__main__":
    main()
