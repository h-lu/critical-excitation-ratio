"""Exact polynomial checks of change-of-basis and scalar formulas.

Uses no floating-point data, root approximation, interval or stored transcript.
The order-eight determinant check compares polynomial expansion to exact
interpolation on the total-degree lattice.
"""
from math import comb, factorial
from flint import fmpq, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

ring = fmpq_mpoly_ctx.get(["x", "y", "e", "s", "r", "f", "c", "l",
                            "a", "b", "u", "w", "h", "q", "j"])
x, y, e, s, r, f, c, l, a, b, u, w, h, q, j = ring.gens()



def matrix(n, fn):
    return [[fn(i, k) for k in range(n)] for i in range(n)]


def eye(n):
    return matrix(n, lambda i, k: int(i == k))


def shift(n):
    return matrix(n, lambda i, k: int(k == i+1))


def add(A, B):
    return matrix(len(A), lambda i, k: A[i][k]+B[i][k])


def times(t, A):
    return [[t*z for z in row] for row in A]


def mul(A, *rest):
    for B in rest:
        A = [[sum(u0*v0 for u0, v0 in zip(row, col)) for col in zip(*B)]
             for row in A]
    return A


def minor(A, i, k):
    return [row[:k]+row[k+1:] for row in A[:i]+A[i+1:]]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**k * t * det(minor(A, 0, k)) for k, t in enumerate(A[0]))


def adj(A):
    return matrix(len(A), lambda i, k: (-1)**(i+k)*det(minor(A, k, i)))


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def nil_exp(A):
    """Exact if the size-n matrix satisfies A^n=0."""
    n = len(A)
    power = out = eye(n)
    for i in range(1, n):
        power = mul(power, A)
        out = add(out, times(fmpq(1, factorial(i)), power))
    assert mul(power, A) == times(0, out)
    return out


def chain(k_scaled, multiplier, translation):
    n = len(k_scaled)
    D = add(times(multiplier, shift(n)), times(translation, eye(n)))
    D[-1] = [m-t for m, t in zip(D[-1], k_scaled)]
    return D


def transition(n):
    P = matrix(n, lambda i, k: comb(i, k) if k <= i else 0)
    assert det(P) == 1
    return mul(P, nil_exp(times(s, shift(n))), adj(P))


def cubic():
    T = [[1, 0, e**2], [0, 1, -e], [-x, -y, 1]]
    H = 1-e*y+e**2*x
    assert det(T) == H
    D = chain([x, e*x+y, e*y+1], e, e)
    G = [[e, e, 0], [-e*x, e*(1-y), 0], [0, 0, e-1]]
    assert mul(D, T) == mul(T, G)
    assert mul(adj(T), shift(3), T) == [
        [e**2*x*y, e**2*y**2-e*y+1, -e],
        [-x*(e**2*x+1), -e**2*x*y+e*x-y, 1],
        [-x*y, x-y**2, -e*x+y]]
    # The second block matrix represents adj L when
    # c^2 + (x-y^2/4)*l^2 = 1. Verify the product as well.
    L = [[r*(c+y*l/2), r*l, 0], [-r*x*l, r*(c-y*l/2), 0], [0, 0, f]]
    V = [[r*f*(c-y*l/2), -r*f*l, 0], [r*f*x*l, r*f*(c+y*l/2), 0], [0, 0, r**2]]
    K = r**2*f*(c**2+(x-y**2/4)*l**2)
    assert mul(L, V) == [[K, 0, 0], [0, K, 0], [0, 0, r**2*f]]
    d1, d2 = (y-e*x)*s, x*s**2/2
    t1, t2 = (y**2/2-2*x-e**2*x**2+e*x*y/2)*s, x*(y-2*e*x)*s**2/4
    A1 = r*((2*H-d1-d2)*c+(t1+t2)*l)+(H+d1+d2)*f
    A2 = r*f*((2*H+d1-d2)*c+(t1-t2)*l)+(H-d1+d2)*r**2
    assert trace(mul(adj(T), nil_exp(times(s, shift(3))), T, L)) == A1
    assert trace(mul(V, adj(T), nil_exp(times(-s, shift(3))), T)) == A2
    v = s*s/2
    assert transition(3) == [[v-s+1, s-2*v, v],
                              [v, 1-2*v-s, s+v], [v+s, -2*v-3*s, v+2*s+1]]
    print("PASS cubic modal basis, interruption matrix, two traces and Pascal conjugation")


def quartic():
    t = -1-u
    T = [[1, 1, 0, -h**3], [-1, t, w, h**2],
         [1, t**2-w**2, 2*t*w, -h], [-1, t**3-3*t*w**2, 3*t**2*w-w**3, 1]]
    X = t**2+w**2
    Y = X-2*t
    B = 1-2*t
    D = chain([X, X*h+Y, Y*h+B, B*h+1], h, h)
    G = [[0, 0, 0, 0], [0, -u*h, w*h, 0], [0, -w*h, -u*h, 0], [0, 0, 0, h-1]]
    assert mul(D, T) == mul(T, G)
    O = [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [-1, 4, -6, 3]]
    assert transition(4) == nil_exp(times(s, O))
    p, z = s*s/2, s**3/6
    assert transition(4) == [
        [1-s+p-z, s-2*p+3*z, p-3*z, z],
        [-z, 1-s+p+3*z, s-2*p-3*z, p+z],
        [-p-z, 4*p+3*z, 1-s-5*p-3*z, s+2*p+z],
        [-s-2*p-z, 4*s+7*p+3*z, -6*s-8*p-3*z, 1+3*s+3*p+z]]
    # Factor out the real root -1/x, clearing one power of x.
    H = chain([c, b+x*c, a+x*b, 1+x*a], x, 0)
    T = [[1, 0, 0, -x**3], [0, 1, 0, x**2], [0, 0, 1, -x], [-c, -b, -a, 1]]
    assert det(T) == 1-a*x+b*x**2-c*x**3
    F = [[0, x, 0, 0], [0, 0, x, 0], [-c*x, -b*x, -a*x, 0], [0, 0, 0, -1]]
    assert mul(H, T) == mul(T, F)
    assert det([[1, 1, 0], [0, -u, w], [0, u*u-w*w, -2*u*w]]) == w*(u*u+w*w)
    U, V, W, X = a+j, h+l+a*j, a*l+j*h, h*l
    assert W*(U*V-W)-U**2*X == a*j*((h-l)**2+(a+j)*(a*l+h*j))
    print("PASS quartic modal basis, Pascal polynomial, cubic graph and coefficient inequality")


def support():
    J = shift(5)
    K = mul(J, J)
    A = add(times(x, J), times(-q, K))
    A = add(A, times(-q*h/3, mul(K, J)))
    A = add(A, times(-q*h**2/12, mul(K, K)))
    P = c*x+b*x*x/2+a*x**3/6+x**4/24
    D = b+a*x+x*x/2+(a+x)*h/3+h*h/12
    P1 = c+b*x+a*x*x/2+x**3/6
    D1 = a+x+h/3
    assert mul([[1, a, b, c, 0]], nil_exp(A))[0] == [
        1, a+x, b+a*x+x*x/2-q, P1-q*D1, P-D*q+q*q/2]
    assert D1**2*(D**2-2*P)-(D*D1-P1)**2 == 2*D*D1*P1-P1**2-2*P*D1**2
    print("PASS five-coordinate transport and derivative inequality")


def order_eight():
    """Direct polynomial expansion of the reduced determinants in Appendix C.

    Compute rational g_l(A) on the whole Jordan block by a finite inverse
    series. This path uses neither Vandermonde interpolation nor determinants
    of order eight to generate the polynomial. Compare with every coefficient
    returned by small_bounds after the forward-difference calculation.
    """
    from small_bounds import DATA, octic_coefficients

    def rational(x):
        return fmpq(x.numerator, x.denominator)

    p = [1, *fmpq_mpoly_ctx.get(["p%d" % i for i in range(1, 9)]).gens()]
    d = fmpq(1,8)
    k = [sum(p[i]*comb(8-i, j)*d**(8-i-j) for i in range(9-j)) for j in range(8)]
    m0 = sum(p[i]*fmpq(12, 5)**i for i in range(9))
    total = 0
    for weight, rank, step, t, qprime in DATA:
        r0, q0 = rational(step), rational(qprime)
        I = eye(8)
        M = add(times(1-r0*d, I), times(-r0, shift(8)))
        mp = [I]
        for _ in range(2*rank):
            mp.append(mul(mp[-1], M))
        Z = matrix(8, lambda i, j: fmpq(t**(j-i), factorial(j-i))/q0 if j >= i else 0)
        H = add(mp[rank], Z)
        W = add(I, times(-1/H[0][0], H))
        inv = I
        for _ in range(7):
            inv = add(I, mul(inv, W))
        inv = times(1/H[0][0], inv)
        assert mul(H, inv) == I
        forms = []
        for l0 in range(2*rank-1):
            g = mul(mp[l0], inv)
            if l0 >= rank:
                g = add(g, times(-1, mp[l0-rank]))
            forms.append(r0*sum(k[i]*g[i][-1] for i in range(8)))
        U = matrix(rank, lambda i, j: int(i == j)+forms[rank-1+j-i])
        total += weight*m0**(4-rank)*det(U)
    direct = total.to_dict()
    newton = octic_coefficients()
    assert len(direct) == len(newton) == 495
    assert all(direct[b] == rational(val) and val < -4 for b, val in newton.items())
    print("PASS symbolic reduced determinants agree with all 495 degree-four coefficients")


if __name__ == "__main__":
    cubic()
    quartic()
    order_eight()
    support()
