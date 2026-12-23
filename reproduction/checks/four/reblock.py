"""Alternative upper-bound replay via convex hulls of the matrices themselves.

No table of exterior powers or scalar trigonometric-product expansion. This
test uses a different subdivision and certifies strict inequalities everywhere
outside two Hessian boxes. The common inputs are the root and the choice of
the last two metric rows. It uses the same Arb arithmetic library.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from itertools import permutations
from flint import arb as R, arb_mat as M, ctx
import base


def eye(n):
    return M([[int(i == j) for j in range(n)] for i in range(n)])


def first_cofactors(A):
    c = [(-1) ** k * M([[A[i, j] for j in range(4) if j != k]
                         for i in range(1, 4)]).det() for k in range(4)]
    assert abs(c[0]) > 0
    return M([c]).transpose() / c[0]


def length_squared(X):
    return sum(x*x for x in X.entries())


def build_frame(z):
    u, w, h, a, s, t, v, y, _ = z
    I = eye(4)
    J = M([[int(j==i+1) for j in range(4)] for i in range(4)])
    # Real and imaginary parts written out in powers of -1-u+iw.
    b = -1-u
    T = M([[1, 1, 0, -h**3], [-1, b, w, h**2],
           [1, b*b-w*w, 2*b*w, -h], [-1, b**3-3*b*w*w, 3*b*b*w-w**3, 1]])
    Ti = T.inv()
    N = Ti*J*T
    D = M([[0,0,0,0],[0,-u,w,0],[0,-w,-u,0],[0,0,0,1-1/h]])
    Rr = []
    Ll = []
    for d, f in [(s,t),(v,y)]:
        Z = I + (Ti*((J-I*a)*d).exp()*T)*((D*f).exp())
        r = first_cofactors(Z)
        r /= length_squared(r).sqrt()
        l = first_cofactors(Z.transpose()).transpose()
        l /= (l*r)[0,0]
        assert all(x.contains(0) for x in (Z*r).entries()+(l*Z).entries())
        Rr.append(r)
        Ll.append(l)
    f = (Ll[0]*Rr[1])[0,0]
    g = (Ll[1]*Rr[0])[0,0]
    assert R('.9514') < f*g < R('.9515')
    H = M([r.entries() for r in Rr])
    A = M(H.tolist()+[[1,0,0,0],[0,1,0,0]])
    V = A.solve(M([[0,0],[0,0],[R('.144'),R('-4.112')],[R('-.462'),R('-4.362')]]))
    C = M([Ll[0].entries(), ((Ll[1]-Ll[0]*g)*(f/g/(1-f*g)).sqrt()).entries()]
          + V.transpose().tolist())
    assert abs(C.det()) > 0
    return C,N,D


terms = [(a,b,c,d,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in permutations(range(4)) for a,b,c,d in [p]]


def det4(A):
    # A determinant of column variations can be singular. Avoid pivoting.
    return sum(sign*A[0,a]*A[1,b]*A[2,c]*A[3,d] for a,b,c,d,sign in terms)



def replace_columns(A, replacements):
    return M([[replacements.get(j,A)[i,j] for j in range(4)] for i in range(4)])


def mixed(A, B, C, E):
    return sum(det4(replace_columns(A, {i:E})) for i in range(4)) + sum(
        det4(replace_columns(A,{i:B,j:C}))
        for i in range(4) for j in range(4) if i!=j)


def certify(z, frame, a, s_grid, t_grid, critical):
    C,N,D = frame
    I = eye(4)
    Ci = C.inv()
    K = N-a*I
    u,w,h = z[:3]
    beta = 1/h-1
    counts = [0,0,0]
    def left(s):
        return C*(I+N*s+N*N*(s*s/2)+N*N*N*(s**3/6))*(-a*s).exp()
    def right(t):
        r = (-u*t).exp()
        y,x = (w*t).sin_cos()
        return M([[1,0,0,0],[0,r*x,r*y,0],[0,-r*y,r*x,0],
                  [0,0,0,(-beta*t).exp()]])*Ci
    # Beyond s=16, all four polynomial-exponential envelopes decrease.
    s0 = R(16)
    assert a*s0 > 3
    decay = sum(length_squared(C*(N**i)).sqrt()*s0**i/factorial(i) for i in range(4))
    assert decay*(-a*s0).exp()*length_squared(Ci).sqrt()<1
    # Prove strict local convexity on square neighbourhoods.
    neighborhoods = []
    for s,t in critical:
        r = R('0.0001')
        for trial in range(14):
            p = s+R(0,r.upper())
            q = t+R(0,r.upper())
            U,V = left(p),right(q)
            Y = U*V
            X = U*K*V
            Z = U*D*V
            def sym(H):
                return H + H.transpose()
            def gram2(first,second,both):
                return -sym(first.transpose()*second + Y.transpose()*both)
            A = I-Y.transpose()*Y
            B = -sym(Y.transpose()*X)
            F = -sym(Y.transpose()*Z)
            h11 = mixed(A,B,B,gram2(X,X,U*K*K*V))
            h12 = mixed(A,B,F,gram2(X,Z,U*K*D*V))
            h22 = mixed(A,F,F,gram2(Z,Z,U*D*D*V))
            if length_squared(Y)<2 and h11>0 and h11*h22>h12*h12:
                neighborhoods.append((s,t,r))
                print('Hessian square radius',r.str(5),'leading minor and determinant lower bounds',
                      h11.lower().str(5),(h11*h22-h12*h12).lower().str(5),flush=True)
                break
            r /= 2
        else:
            raise AssertionError('no local Hessian bound')

    # Taylor coefficients as matrices, different orders for the two factors.
    def scal(x):
        return R(x.numerator)/x.denominator
    def bernstein(f,G,l,r,k,on):
        x,y = scal(l),scal(r)
        b = f(x)
        p = [b]
        for j in range(1,k+1):
            b = f(x.union(y)) if j==k else p[0]
            term = (G**j)*((y-x)**j/factorial(j))
            p.append(term*b if on else b*term)
        return [sum((p[j]*(R(comb(i,j))/comb(k,j)) for j in range(i+1)),M(4,4))
                for i in range(k+1)]
    @lru_cache(maxsize=2000)
    def L(l,r):
        return bernstein(left,K,l,r,8,False)
    @lru_cache(maxsize=2000)
    def Rg(l,r):
        if r is not None:
            return bernstein(right,D,l,r,9,True)
        x = scal(l)
        m = R(0,(-u*x).exp().upper())
        f = R(0,(-beta*x).exp().upper())
        return [M([[1,0,0,0],[0,m,m,0],[0,m,m,0],[0,0,0,f]])*Ci]

    def strict(A,B):
        for U in A:
            for V in B:
                Y = U*V
                G = Y.transpose()*Y
                if not (sum(G[j,j] for j in range(4))<2 and ((I-G).det()>0 or det4(I-G)>0)):
                    return False
        return True
    def visit(l,r,v,d,depth=0):
        assert depth<95
        counts[0]+=1
        if d is not None:
            for s,t,e in neighborhoods:
                if (abs(scal(l).union(scal(r))-s)<e and
                        abs(scal(v).union(scal(d))-t)<e):
                    counts[2]+=1
                    return
        if strict(L(l,r),Rg(v,d)):
            counts[1]+=1
            return
        if d is None or (r-l)>(d-v)*(10 if v<Q(3,10) else 1):
            b = (l+r)/2
            visit(l,b,v,d,depth+1)
            visit(b,r,v,d,depth+1)
        else:
            b = (v+d)/2
            visit(l,r,v,b,depth+1)
            visit(l,r,b,d,depth+1)
    for v,d in zip(t_grid,t_grid[1:]):
        for l,r in zip(s_grid,s_grid[1:]):
            visit(l,r,v,d)
    assert counts[0]==2*(counts[1]+counts[2])-(len(t_grid)-1)*(len(s_grid)-1)
    print('PASS direct matrix hulls, total nodes, strict, local', counts,flush=True)


if __name__ == '__main__':
    z = base.root_ball()
    ctx.prec = 160
    frame = build_frame(z)
    grid_t = list(map(Q,['.06','.11','.2','.45','1.2','2.7','5.2','7.3','11','23','48','90']))+[None]
    grid_s = list(map(Q,['.8','1.35','1.7','2.1','3.3','6','10','16']))
    certify(z,frame,z[3],grid_s,grid_t,[(z[4],z[5]),(z[6],z[7])])
    certify(z,frame,R('1.5'),[Q('.65'),Q('.8')],grid_t,[])

