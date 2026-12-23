"""Support-function obstruction in all dimensions n>=5.
All non-integer data in the JSON are parsed as exact decimal rationals.
"""
from pathlib import Path
from flint import arb as R, arb_mat as M, fmpq as Q, fmpq_poly as Poly, ctx
from math import factorial, comb
from fractions import Fraction
import json
import sys

ctx.prec=180

def rational(s):
    v=Fraction(s)
    return Q(v.numerator,v.denominator)

def psd(f,x,strict):
    # Check nonnegative polynomial on [0,x] by exact Bernstein coefficients.
    if f.is_zero():return not strict
    n=f.degree()
    c=[sum(f[j]*x**j*comb(k,j)/comb(n,j) for j in range(k+1)) for k in range(n+1)]
    return all(t>0 if strict else t>=0 for t in c)

def propagate(w,a,x,h,t):
    one,A,B,C,zero=w
    assert one==1 and zero==0 and x>=0 and t>=0 and h>0
    if x==0:
        u=[R(v) for v in w]
        cost=R(0)
    else:
        X=Poly([0,1])
        P=C*X+B*X**2/2+A*X**3/6+X**4/24
        D=B+A*X+X**2/2+(A+X)*(h/3)+h*h/12
        J=D.derivative(); K=P.derivative()
        assert psd(D,x,True) and psd(D**2-2*P,x,True)
        assert psd(J,x,False)
        assert psd(2*D*J*K-K**2-2*P*J**2,x,False),(w,x,h)
        q=R(D(x))-R(D(x)**2-2*P(x)).sqrt()
        u=[R(1),R(A+x),R(B+A*x+x*x/2)-q,R(K(x))-q*R(J(x)),R(0)]
        cost=R(x)-2*q/(R(h)**2)*((R(a*h)).exp()+1-R(h))
    weight=(cost-R(a*t)).exp()
    return [weight*sum(u[j]*R(t**(k-j)/factorial(k-j)) for j in range(k+1)) for k in range(5)]

def run(path):
    a,W,terms=json.loads(Path(path).read_text(),parse_float=rational,parse_int=lambda s:Q(int(s)))
    assert a==Q(34,25) and len(W)==63 and len(terms)==255
    assert W[0]==[1,0,0,0,0]
    assert all(w[0]==1 and w[4]==0 and all(v>=0 for v in w) for w in W)
    V=M([[(-R(a*i/2)).exp()*R((Q(i,2)**j)/factorial(j)) for j in range(5)] for i in range(5)])
    bound=max(sum(abs(t) for t in row).upper() for row in V.inv().tolist())
    assert bound<1252
    print('price',a,'coordinate bound',bound.str(9))
    Z=[[R(0) for _ in range(5)] for _ in W]
    def idx(v):
        assert v.q==1 and 0<=v<len(W)
        return int(v.p)
    def add(i,U,c):
        for k,y in enumerate(U):
            Z[i][k]+=R(c)*R(y)
    for rule,c in terms:
        assert c>0
        i=idx(rule[0])
        w=W[i]
        if len(rule)==1:
            add(i,[w[k]+(w[k-1] if k else Q(0)) for k in range(5)],c)
        else:
            ix,x,h,t,j,s=rule
            assert abs(s)==1
            add(idx(j),propagate(w,a,x,h,t),s*c)
            add(i,w,-c)
    g=Z[0][0]
    Z[0][0]=R(0)
    residual=sum(abs(y) for z in Z for y in z)
    print('directions',len(W),'positive terms',len(terms))
    print('target',g.str(12),'l1 remainder',residual.str(8),'positive gap',(g-bound*residual).str(9))
    assert g>bound*residual and g>R('.00055714') and residual<R('2e-14')
    print('PASS support contradiction for every n >= 5')
if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('tail.json'))
