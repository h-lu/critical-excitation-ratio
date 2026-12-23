"""Second verification of every gain region. Only the proposal tree is shared.
A Taylor polynomial with geometric norm tail is used EVEN at the matrix level.
No derivative of an exponential and no call to arb_mat.exp or arb_mat.det.
"""
from flint import arb,arb_mat,ctx
from pathlib import Path
import sys,json,base64,zlib
from math import comb,factorial
from itertools import combinations
from fractions import Fraction
ctx.prec=128
a=arb('1.35835482848527636078739694')+arb('0 +/- 1e-25')
# The exact root is enclosed again in audit.py.
u=arb('.10741564296193288')+arb('0 +/- 1e-16')
w=arb('.85509955768791916')+arb('0 +/- 1e-16')
h=arb('.01798511338659579')+arb('0 +/- 1e-16')
center=[2*u,u*u+w*w,h/(1-h)]
z=arb(0)
one=arb(1)
def ident(d):
    return arb_mat([[int(i==j) for j in range(d)] for i in range(d)])
def pascal(sign):
    return arb_mat([[comb(i,j)*sign**(i-j) if i>=j else 0
                     for j in range(4)] for i in range(4)])
J=arb_mat([[int(j==i+1) for j in range(4)] for i in range(4)])
N=pascal(1)*J*pascal(-1)
powers=[ident(4),N,(N*N)/2,(N*N*N)/6]
def absolute(m):
    if isinstance(m,arb_mat):
        return arb_mat(m.nrows(),m.ncols(),[abs(t) for t in m.entries()])
    return abs(m)

class Model:
    """Components 0-4 are constant and linear. Component 5 is absolute error."""
    __slots__=('v','d')
    def __init__(self,v):
        self.v=v
        self.d=absolute(v[1])+absolute(v[2])+absolute(v[3])+absolute(v[4])+v[5]
    def __neg__(self):
        v=self.v
        return Model([-t for t in v[:5]]+[v[5]])
    def __add__(self,b):
        v=self.v
        if isinstance(b,Model):
            return Model([r+s for r,s in zip(v,b.v)])
        return Model([v[0]+b]+v[1:])
    __radd__=__add__
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return (-self)+b
    def __mul__(self,b):
        m=self.v
        if not isinstance(b,Model):
            return Model([v*b for v in m[:5]]+[m[5]*absolute(b)])
        y=b.v
        return Model([m[0]*y[0]]+
                     [m[0]*y[j]+m[j]*y[0] for j in range(1,5)]+
                     [self.d*b.d+absolute(m[0])*y[5]+m[5]*absolute(y[0])])
    __rmul__=__mul__
    def lower(self):
        return self.v[0]-self.d
    def upper(self):
        return self.v[0]+self.d
    def neg(self):
        return self.upper()<0
    def left(self,A):
        return Model([A*v for v in self.v[:5]]+[absolute(A)*self.v[5]])
    def entry(self,i,j):
        return Model([m[i,j] for m in self.v])

def constant(x,err=z):
    return Model([arb(x),z,z,z,z,err])

def matrix(rows):
    return Model([arb_mat([[x.v[k] if isinstance(x,Model) else x if k==0 else 0
                            for x in row] for row in rows]) for k in range(6)])

def exponential(X,n):
    I=ident(n)
    mag=absolute(X.v[0])+X.d
    b=max(sum(row).upper() for row in mag.tolist())
    p=0
    while b>arb('.45'):
        p+=1
        b=b/2
    A=X*(one/(2**p))
    k=14
    # Horner sum, powers in their actual order. No scalar interval matrix exp.
    Y=A*(one/k)+I
    for j in range(k-1,0,-1):
        Y=(Y*A)*(one/j)+I
    tail=b**(k+1)/factorial(k+1)/(1-b/(k+2))
    e=arb_mat(n,n,[tail]*(n*n))
    Y=Model(Y.v[:5]+[Y.v[5]+e])
    for _ in range(p):Y=Y*Y
    return Y

def det_negative(Y,ret=False):
    # Split by column pairs, so the products use a different grouping.
    C=[[Y.entry(i,j) for i in range(4)] for j in range(4)]
    ans=constant(0)
    for i,j in combinations(range(4),2):
        k,l=[m for m in range(4) if m!=i and m!=j]
        first=C[0][i]*C[1][j]-C[0][j]*C[1][i]
        second=C[2][k]*C[3][l]-C[2][l]*C[3][k]
        term=first*second
        ans=ans+term if (i+j)%2 else ans-term
    return ans if ret else ans.neg()

def companion(coeff,rate=1):
    n=len(coeff)
    return matrix([[rate if i+1==j else 0 for j in range(n)] for i in range(n-1)]
                  +[[-x for x in reversed(coeff)]])

def on(co,t):
    return exponential(companion(co)*t,len(co))
def drift(s):
    if isinstance(s,Model):
        v=-s*a
        b=v.v[0].exp()
        weight=Model([b]+[b*t for t in v.v[1:5]]+
            [b*(v.v[5]+v.d**2*v.d.exp()/2)])
        E=s*powers[1]+s*s*powers[2]+s*s*s*powers[3]+powers[0]
        return E*weight
    return (powers[0]+powers[1]*s+powers[2]*(s*s)+powers[3]*(s**3))*(-a*s).exp()

def diagonal(E,f):
    def join(v,r):
        out=arb_mat(4,4)
        for i in range(3):
            for j in range(3):out[i,j]=v[i,j]
        out[3,3]=r
        return out
    return Model([join(p,q) for p,q in zip(E.v,f.v)])

def cone(L,k,m):
    t,U,V,W=L
    X=(1000-314*V-191*W)*(one/64)
    if k==1:
        return (1000-6420*t-372*U).neg() or X.neg() or (U*V-t*W).neg() or (
            V*V-4*t*X).neg() or (W*(U*V-t*W)-X*U*U).neg()
    lookup=[(140,250),(175,425),(125,180),(180,200),(95,230),
            (175,700),(120,320),(180,1000),(175,120)]
    assert 2<=k<=10
    b,d=lookup[k-2]
    E=exponential(companion([U,V,W,X],t)*(arb(d)/100),4)
    return det_negative(E.left(drift(arb(b)/100))+powers[0])

def bounded(L,k,m):
    U,V,W,X=L
    if k==1:
        return (6420+372*U-314*V-191*W-64*X).neg() or (
            V*V-4*X).neg() or (U*V-W).neg() or (W*(U*V-W)-X*U*U).neg()
    if k==2:
        return U.lower()>6 and ((V-2*U+4)*(U-2)*(U-2)+X).neg()
    u,v=m[:2]
    base=(arb('1.42')+(1+46*u/100).log())/(1+u)
    if k==3:s,t=arb('1.535')-58/(100+19*u),base
    elif k==4:s,t=arb('1.45'),min(arb('.31'),62*base/100)
    elif k==5:s,t=arb('1.68'),min(arb('.20'),base)
    elif k==9:s,t=arb('1.45'),min(arb('.85'),12*base/10)
    elif k==14:s,t=arb('.94')+min(arb(6),u)*6/100,arb('1.55')/(v+u**2*32/100).sqrt()
    elif k==15:s,t=arb('1.25'),min(arb('.44'),85*base/100)
    else:
        b,d={6:(182,605),7:(180,800),8:(172,270),10:(180,520),11:(180,660),
             12:(190,1000),13:(180,400),16:(145,54)}[k]
        s,t=arb(b)/100,arb(d)/100
    assert s>0 and t>0
    E=on(L,t)
    return det_negative(E.left(drift(s)*(-1 if k==8 else 1))+powers[0])

def fast(L,k,m):
    A,B,C,x=L
    if k==1:
        return (A*B-C).neg() or (
            6420*x+372+372*x*A-314*A-314*x*B-191*B-191*C*x-64*C).neg()
    if k==2:
        return C.upper()<arb('.0002') and all(
            abs(v.v[0]-c)+v.d<arb(h)
            for v,c,h in zip([A,B,x],center,['.002','.002','.0003']))
    T=matrix([[1,0,0,-x*x*x],[0,1,0,x*x],[0,0,1,-x],[-C,-B,-A,1]])
    def get(s,t,f,sign=1):
        assert (s.lower() if isinstance(s,Model) else s)>0
        E=diagonal(on(L[:3],t),f)
        # Use O*(T*E) in place of (O*T)*E.
        D=drift(s)
        F=T*E
        P=D*F if isinstance(D,Model) else F.left(D)
        return det_negative(T+P*sign,True)
    if k in [3,4,6]:
        d=arb('4.60904')-(m[3]/arb('.01831450178')).log()
        if k==4:d=min(arb('1.45'),d)
        assert d>0
        s=arb('1.38') if k==4 else arb('1.536')-26*m[3]/(10+60*m[3])
        short=get(s,x*d,constant((-d).exp()))
        if k!=6:return short.neg()
    if k in [5,6]:
        l=A-arb('.214831285924')
        v=B-arb('.742733373911')
        r=x-arb('.018314501778')
        s=arb('1.82531177')+(24*l+5*v-107*r)*arb('.01')
        t=arb('6.06201417')+(-65*l-303*v+103*r)*arb('.01')
        if s.lower()<1 or t.lower()<3 or t.upper()>10:
            s,t=arb('1.8'),arb(6)
    else:
        i,j={7:(180,790),8:(1815,5950),9:(190,1000),10:(180,280)}[k]
        s,t=arb(i)/(1000 if k==8 else 100),arb(j)/(1000 if k==8 else 100)
    inf=t.lower() if isinstance(t,Model) else t
    assert inf>0
    u=(-inf/x.upper()).exp()/2
    long=get(s,t,constant(u,u),-1 if k==10 else 1)
    return (short+long*arb('.43955238836')).neg() if k==6 else long.neg()

def replay(kind,start,end,tree):
    domains={
        'bounded':[(start,end),(0,60),(0,100),(0,300)],
        'fast':[(0,2),(0,8),(0,16),(Fraction(start,1024),Fraction(end,1024))],
        'cone':[(0,Fraction(5,32)),(0,Fraction(11,4)),(0,Fraction(13,4)),(0,Fraction(21,4))],
    }
    method={'bounded':bounded,'fast':fast,'cone':cone}[kind]
    data=zlib.decompress(base64.b64decode(tree))
    pending=[(domains[kind],None,None,0)]
    count=idx=extra=0
    while pending:
        D,k,m,depth=pending.pop()
        if k is None:
            k=data[idx]
            idx+=1
        if k>=32:
            j=k-32
            assert 0<=j<4
            k=None
        else:
            assert 0<k<32
            X=[]
            for i,(l,r) in enumerate(D):
                x=arb(str(l))
                y=arb(str(r))
                X.append(Model([(x+y)/2]+[(y-x)/2 if v==i else z for v in range(4)]+[z]))
            if m is None:
                m=[v.v[0] for v in X]
            if method(X,k,m):
                count+=1
                continue
            if depth>28:raise ArithmeticError((kind,start,D,k,m))
            den=[.35,.27,.25,.045] if kind=='fast' else [2.,1.,1.,.9]
            j=max(range(4),key=lambda i:float(X[i].d)/(den[i]+float(X[i].v[0])))
            extra+=1
            depth+=1
        l,r=D[j]
        mid=Fraction(l+r,2)
        assert l<mid<r
        for pair in [(mid,r),(l,mid)]:
            pending.append((D[:j]+[pair]+D[j+1:],k,m,depth))
    assert idx==len(data) and count==(idx+1)//2+extra
    print(kind,start,end,idx,'tree nodes',count,'certified subboxes',extra,'additional splits',flush=True)

def verify(files):
    trees=json.loads(Path(__file__).with_name('partition.json').read_text())
    for name,edges in [('cone',[0,1]),('fast',[0,8,16,24,40,80,160,256]),('bounded',[0,3,6,10,32])]:
        for l,r in zip(edges,edges[1:]):
            key=name+'-'+str(l)
            if not files or key in files:
                replay(name,l,r,trees[key])
    print('PASS second verification',files if files else 'ALL regions')
if __name__=='__main__':verify(sys.argv[1:])
