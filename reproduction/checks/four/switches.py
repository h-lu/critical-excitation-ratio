"""The linear separation tests. All inputs to the tests are exact decimal
rationals or the enclosed root. SciPy is unnecessary in verification.
"""
from base import *
from math import comb
from pathlib import Path
from functools import lru_cache
import json

cert=json.loads(Path(__file__).with_name('support.json').read_text())
z=root_ball()
ctx.prec=126
u,w,h,a=z[:4]
N,D=shifted(z)
I=eye(4)
P=Mat(4,4); P[3,3]=1
L=I-P
J=Mat(4,4); J[1,2]=1; J[2,1]=-1
B=N+I-D
kappa=B[3,3]
U,V,W=L*B*P,P*B*L,L*B*L
C=D*N-N*D
b0=1/h-1
high=R('1.7')
assert a>R('1.358') and a<high and 58<kappa<59 and 54<b0<55
assert 0<u<R('.108') and 0<w<R('.856')
assert (1-u/b0)**2+(w/b0)**2 < 1

svals=list(map(R,'0 .24 .55 .9 1.3 1.8 2.5'.split()))
tvals=list(map(R,'0 .08 .6 1.8 3.2 4.5 5.8 7 40'.split()))
S=[off(N,s) for s in svals]
T=[on(z,t) for t in tvals]
num=len(S)*len(T)**2+len(T)*len(S)**2
assert num==1008
@lru_cache(None)
def word(i):
    assert 0<=i<num
    if i<len(S)*len(T)**2:
        j,r=divmod(i,len(S)*len(T))
        k,l=divmod(r,len(T))
        return T[j]*S[k]*T[l],svals[k]
    i-=len(S)*len(T)**2
    # For a fixed transmission there are 7 x 7 interruption pairs.
    j,r=divmod(i,len(S)**2)
    k,l=divmod(r,len(S))
    return S[k]*T[j]*S[l],svals[k]+svals[l]

def get(i,hi=high):
    assert 0<=i<2*num
    Q,s=word(i%num)
    return Q*((-hi*s).exp()*(1 if i<num else -1))

basis=Mat([get(i).entries() for i in cert['basis']])
assert abs(basis.det())>0
bound=max(sum(abs(x) for x in row).upper() for row in basis.inv().tolist())
assert bound<16

def row(i,lo,hi):
    if i<2*num: return get(i,hi),R(1)
    assert i<2*num+6
    return [(D*D,R(0)),(-N,-lo),(N,hi),(N*N,hi**2),(U,R('5.4')),(V,R('5.4'))][i-2*num]

def verify_switches():
    print('coordinate bound',bound)
    values=[]
    for j,coef in enumerate(cert['point']):
        target=[P,W,C*h-U+V,W*J,-W*J*J][j//2]*(-1)**j
        m=2*num+4
        A=Mat(4,4)
        b=R(0)
        for i,x in coef:
            x=R(x)
            if i<m:
                assert x>=0
                H,y=row(i,R('1.358'),high)
            else:
                H,y=[(I,R(1)),(D,R(0))][i-m]
            A+=H*x
            b+=y*x
        upper=b+16*sum(abs(t) for t in (A-target).entries())
        values.append(upper.upper())
    limits=list(map(R,'.00031 .0223 .079 .222 .29 .29 .24 .24 .23 .23'.split()))
    assert len(values)==len(limits) and all(x<lim for x,lim in zip(values,limits))
    printv('point upper bounds',values,10)
    # strict arithmetic used after the linear tests
    assert R('2.358')-59*R('.00031')-R('.079')>R('2.26')
    assert R('.14')*(R('2.26')-R('.14'))>59*R('.0223')*R('.222')
    assert R('2.7')+59*R('.0223')+R('.222')+R('.14')<R('5.4')
    assert R('.222')+R('.23')*(R('.108')*R('.06')+(R('.856')*R('.06'))**2/2)+R('.24')*R('.856')*R('.06')<R('.24')
    assert (55*R('.06')).exp()*R('.24')<7

def off_rows(i,F,lo,hi,q):
    m=2*num+6
    if i<2*num: return get(i,hi),q
    j,r=divmod(i-2*num,m)
    if j<=1:
        A,b=row(r,lo,hi)
        return (A*F if j==0 else F*A), b
    assert j==2 and 0<=r<9
    return [ (F*U,R('.15')), (-F*U,R('.15')), (V*F,R('.15')),(-V*F,R('.15')),
             (-F*(V+P*kappa),-lo-R('.75')), (-(U+P*kappa)*F,-lo-R('.75')),
             (F,R(1)),(D*F,R(0)),(F*D,R(0)) ][r]

def segment(group,lo,hi,left,right):
    # Cubic Bernstein coefficients of exp(s N) on the whole interval.
    d=right-left
    E=off(N,left)
    E1=E*N*d
    F=[E,E+E1/3,E+E1*(R(2)/3)+E1*N*(d/6),off(N,right)]
    qa,qb=(-lo*left).exp(),(-lo*right).exp()
    Z=[Mat(4,4) for _ in range(7)]
    b=[R(0) for _ in range(7)]
    assert len(group)==4
    for i,coeffs in enumerate(group):
        for ix,x in coeffs:
            x=R(x)
            if ix<2*num+2*(2*num+6)+6: assert x>=0
            for j in range(4):
                weight=x*comb(3,i)*comb(3,j)/comb(6,i+j)
                A,y=off_rows(ix,F[j],lo,hi,((3-j)*qa+j*qb)/3)
                Z[i+j]+=A*weight
                b[i+j]+=y*weight
    error=max((abs(y+1)+16*sum(abs(v) for v in X.entries())).upper() for y,X in zip(b,Z))
    assert error<R('.00001')
    printv('segment endpoints, max residual incl. coordinate factor',[left,right,error],10)

def verify_intervals():
    assert len(cert['arcs'])==2
    for groups,(lo,hi,s) in zip(cert['arcs'],[('1.358','1.5','.8'),('1.5','1.7','.65')]):
        lo,hi,s=map(R,[lo,hi,s])
        assert len(groups)==3
        for j,group in enumerate(groups):
            segment(group,lo,hi,s*j/3,s*(j+1)/3)

if __name__=='__main__':
    verify_switches()
    verify_intervals()
    print('PASS switching separation')
