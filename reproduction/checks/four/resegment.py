"""Alternative check of the free-time support tests with a polynomial norm bound.
The six degree-six identities are reconstructed in a monomial basis on [-1,1].
The seven values determine their coefficients. The final test is on coefficients,
not on point evaluations. All exponentials here are direct matrix exponentials.
"""
import json
from pathlib import Path
from math import comb
from itertools import product
from flint import arb as R, arb_mat as M, ctx
from base import root_ball

data=json.loads(Path(__file__).with_name('support.json').read_text())
z=root_ball()
ctx.prec=190
u,w,h,a=z[:4]
b=-1-u
T=M([[1,1,0,-h**3],[-1,b,w,h*h],
     [1,b*b-w*w,2*b*w,-h],[-1,b**3-3*b*w*w,3*b*b*w-w**3,1]])
Ti=T.inv()
I=M([[int(i==j) for j in range(4)] for i in range(4)])
J=M([[int(i+1==j) for j in range(4)] for i in range(4)])
N=Ti*J*T
# Reconstruct the original last row by the annihilation of these four modes.
D0=M([[0,0,0,0],[0,-u,w,0],[0,-w,-u,0],[0,0,0,1-1/h]])
K=J+I-T*D0*Ti
assert all(K[i,j].contains(0) for i in range(3) for j in range(4))
B=Ti*M([[0]*4]*3+[K.tolist()[3]])*T
D=N+I-B
P=M(4,4)
P[3,3]=1
L=I-P
U=L*B*P
V=P*B*L
W=L*B*L
k=B[3,3]
G=M(4,4)
G[1,2]=1
G[2,1]=-1
assert 58<k<59
assert R('1.358')<a<R('1.5')
off=list(map(R,'0 .24 .55 .9 1.3 1.8 2.5'.split()))
on=list(map(R,'0 .08 .6 1.8 3.2 4.5 5.8 7 40'.split()))
ss=[(Ti*(J*t).exp()*T,t) for t in off]
tt=[(T.inv()*((J+I-M([[0]*4]*3+[K.tolist()[3]]))*t).exp()*T,R(0)) for t in on]
words=[]
# Both index tuples start with the transmission index (Appendix J.1).
for (X,x),(Y,y),(Z,t) in product(tt,ss,tt):
    words.append((X*(Y*Z),x+y+t))
for (Y,y),(X,x),(Z,t) in product(tt,ss,ss):
    words.append((X*(Y*Z),x+y+t))
base=2*len(words)
assert base==2016


def word(i,hi):
    assert 0<=i<base
    value,duration=words[i%len(words)]
    return value*(-hi*duration).exp()*(1 if i<base//2 else -1)


def bounds(i,lo,hi):
    if i<base:
        return word(i,hi),R(1)
    assert base<=i<base+6
    return [(D**2,R(0)),(-N,-lo),(N,hi),(N**2,hi*hi),
            (U,R('5.4')),(V,R('5.4'))][i-base]


def points():
    lo,hi=R('1.358'),R('1.7')
    S=M([word(i,hi).entries() for i in data['basis']])
    assert S.nrows()==16 and abs(S.det())>0
    assert max(sum(abs(r) for r in row).upper() for row in S.inv().tolist())<16
    targets=[P,W,h*(D*N-N*D)-U+V,W*G,-W*(G**2)]
    limits=list(map(R,'.00031 .0223 .079 .222 .29 .29 .24 .24 .23 .23'.split()))
    assert len(data['point'])==10
    for j,terms in enumerate(data['point']):
        diff=-targets[j//2]*(-1)**j
        rhs=R(0)
        for i,z0 in terms:
            weight=R(z0)
            assert 0<=i<base+6
            if i<base+4:
                A,y=bounds(i,lo,hi)
                assert weight>=0
            else:
                A,y=(I,R(1)) if i==base+4 else (D,R(0))
            diff+=A*weight
            rhs+=y*weight
        assert rhs+16*sum(abs(t) for t in diff.entries())<limits[j]
    print('PASS further instantaneous support inequalities')


def polynomial(groups,lo,hi,left,right):
    order=6
    xs=[R(j)/order for j in range(order+1)]
    vand=M([[(2*x-1)**j if j else 1 for j in range(order+1)] for x in xs])
    vals=[]
    for x in xs:
        s=(1-x)*left+x*right
        E=Ti*(J*s).exp()*T
        secant=(1-x)*(-lo*left).exp()+x*(-lo*right).exp()
        H=M(4,4)
        b=R(1)
        assert len(groups)==4
        for d,terms in enumerate(groups):
            phi=R(comb(3,d))*(x**d if d else 1)*((1-x)**(3-d) if d<3 else 1)
            for index,coeff in terms:
                r=index-base
                size=base+6
                assert 0<=index<base+2*size+9
                if r<2*size+6:
                    assert R(coeff)>=0
                if r<0:
                    Y,t=word(index,hi),secant
                elif r<2*size:
                    A,t=bounds(r%size,lo,hi)
                    Y=A*E if r<size else E*A
                else:
                    Y,t=[(E*U,R('.15')),(-E*U,R('.15')),
                         (V*E,R('.15')),(-V*E,R('.15')),
                         (-(E*V+k*(E*P)),-lo-R('.75')),
                         (-(U*E+k*(P*E)),-lo-R('.75')),
                         (E,R(1)),(D*E,R(0)),(E*D,R(0))][r-2*size]
                H+=Y*(phi*R(coeff))
                b+=t*phi*R(coeff)
        vals.append(H.entries()+[b])
    power=vand.solve(M(vals))
    error=sum(16*sum(abs(v) for v in row[:16])+abs(row[16]) for row in power.tolist())
    print('power coefficients, absolute sum with factor 16',error.str(9))
    assert error<R('1e-5')


if __name__=='__main__':
    points()
    assert len(data['arcs'])==2
    for j,triple in enumerate([('1.358','1.5','.8'),('1.5','1.7','.65')]):
        l,h0,cap=map(R,triple)
        assert len(data['arcs'][j])==3
        for k0,g in enumerate(data['arcs'][j]):
            polynomial(g,l,h0,cap*k0/3,cap*(k0+1)/3)
    print('PASS second polynomial test on six entire intervals')

