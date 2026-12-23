"""Upper price 17/10 via a compressed norm. Polynomial Bernstein check."""
from base import *
from math import comb,factorial
from flint import arb_poly as Poly

def cap(z):
    N,D=shifted(z)
    c=R(17)/10
    scale=[R(1)/2, R(1),R(1)]
    Q=[eye(4),N,N*N/2,N*N*N/6]
    M=[[Poly([A[i,j]*scale[i]/scale[j] for A in Q]) for j in range(3)] for i in range(3)]
    exp=Poly([(2*c)**k/factorial(k) for k in range(23)])
    A=[[(exp if i==j else 0)-sum(M[k][i]*M[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    for size in range(1,4):
        f=det([row[:size] for row in A[:size]])
        # E(0)=I, hence determinant divisible by s^size exactly.
        assert all(f[j].contains(0) for j in range(size))
        f=Poly(f.coeffs()[size:])
        n=f.degree()
        t=Poly([0,1])
        mins=[]
        for i in range(6):
            q=f(t*R(".5")+R(i)/2)
            cc=[sum(q[j]*comb(k,j)/comb(n,j) for j in range(k+1)) for k in range(n+1)]
            m=min(x.lower() for x in cc)
            assert m>0,(size,i,m)
            mins.append(m)
        q=f(t+3)
        assert all(x>0 for x in q.coeffs())
        printv('minor '+str(size)+' lower Bernstein coefficients',mins,7)
    beta=1/z[2]-1
    assert (1-z[0]/beta)**2+(z[1]/beta)**2<1
    print('PASS price cap')
if __name__=='__main__':
    cap(root_ball())
