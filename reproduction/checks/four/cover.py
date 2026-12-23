"""Alternative real-ball verifier for all four-dimensional gain boxes.

The input trees contain ONLY the bisection directions and test identifiers.
No transient floating point value, matrix or sign assertion is imported.
"""
from base import *
from collections import Counter
from functools import lru_cache
from pathlib import Path
import zlib,base64,json
from math import comb
trees=json.loads(Path(__file__).with_name('partition.json').read_text())
root=root_ball()
price=root[3]
ctx.prec=100
ZERO=R(0)
ONE=R(1)
N=Mat([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[-1,4,-6,3]])
I4=eye(4)

def matrix_abs(x):
    return Mat(x.nrows(),x.ncols(),[abs(u) for u in x.entries()])

def exp_derivative(A,B):
    n=A.nrows()
    V=Mat(2*n,2*n)
    for i in range(n):
        for j in range(n):
            V[i,j]=A[i,j]
            V[n+i,n+j]=A[i,j]
            V[i,n+j]=B[i,j]
    X=V.exp()
    return Mat([[X[i,j+n] for j in range(n)] for i in range(n)])

class Linear:
    """Affine part plus a nonnegative absolute remainder matrix (or scalar)."""
    __slots__=('m','g','r','ab')
    def __init__(self,m,g,r):
        self.m=m
        self.g=g
        self.r=r
        self.ab=matrix_abs if isinstance(m,Mat) else abs
    def gradbound(self):
        a,b,c,d=self.g
        return self.ab(a)+self.ab(b)+self.ab(c)+self.ab(d)
    def radius(self):
        return self.gradbound()+self.r
    def neg(self):
        return self.m+self.radius()<0
    def lower(self):
        return self.m-self.radius()
    def __neg__(self):
        return Linear(-self.m,[-u for u in self.g],self.r)
    def __add__(self,x):
        if not isinstance(x,Linear):return Linear(self.m+x,self.g,self.r)
        return Linear(self.m+x.m,[a+b for a,b in zip(self.g,x.g)],self.r+x.r)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        if not isinstance(x,Linear):
            return Linear(self.m*x,[u*x for u in self.g],self.r*abs(x))
        return Linear(self.m*x.m,[self.m*b+a*x.m for a,b in zip(self.g,x.g)],
                      self.ab(self.m)*x.r+self.r*x.ab(x.m)+self.radius()*x.radius())
    __rmul__=__mul__
    def left(self,D):
        return Linear(D*self.m,[D*q for q in self.g],matrix_abs(D)*self.r)
    def exponential(self):
        v=self.m.exp()
        if isinstance(self.m,Mat):
            g=[exp_derivative(self.m,q) for q in self.g]
            Z=matrix_abs(self.m)
            H=self.gradbound()
            r=(Z+H+self.r).exp()-Z.exp()-exp_derivative(Z,H)
        else:
            g=[v*q for q in self.g]
            r=v*(self.radius().exp()-1-self.gradbound())
        return Linear(v,g,r)
    def extend(self,f):
        def ext(A,s):
            Q=Mat(4,4)
            for i in range(3):
                for j in range(3):Q[i,j]=A[i,j]
            Q[3,3]=s
            return Q
        return Linear(ext(self.m,f.m),[ext(a,b) for a,b in zip(self.g,f.g)],ext(self.r,f.r))
    def det4(self):
        m=self.m.entries()
        g=[q.entries() for q in self.g]
        h=self.r.entries()
        a,b,c,d,e,f,k,l,i,j,o,p,q,r,s,t=[
            Linear(x,[row[ix] for row in g],h[ix]) for ix,x in enumerate(m)]
        return ((a*f-b*e)*(o*t-p*s)-(a*k-c*e)*(j*t-p*r)
                +(a*l-d*e)*(j*s-o*r)+(b*k-c*f)*(i*t-p*q)
                -(b*l-d*f)*(i*s-o*q)+(c*l-d*k)*(i*r-j*q))

def const(m):
    return Linear(R(m),[ZERO]*4,ZERO)
def exp_companion(co,t):
    n=len(co)
    def L(tail,v):
        return Mat([[(v if i+1==j else ZERO) for j in range(n)] for i in range(n-1)]+[[-x for x in tail[::-1]]])
    F=Linear(L([x.m for x in co],ONE),[L([x.g[i] for x in co],ZERO) for i in range(4)],Mat(n,n))
    X=F*t
    return scaled_exp(X)

def scaled_exp(X):
    scale=ONE
    for row in (matrix_abs(X.m)+X.radius()).tolist():
        scale=max(scale,sum(row).upper())
    k=0
    while scale>R('.48'):
        scale/=2;k+=1
    # One additional normalization is allowed below if a coarser model
    # needs subdivision. The test durations are never rounded into a proof.
    E=(X*(ONE/(2**k))).exponential()
    for _ in range(k): E=E*E
    return E

def variable(Y):
    return [Linear((l+r)/2,[(r-l)/2 if i==j else ZERO for i in range(4)],ZERO)
            for j,(l,r) in enumerate(Y)]

def slow_test(x,k,ref):
    u,v,w,p=x
    if k==1:
        return ((6420+372*u-314*v-191*w-64*p).neg() or (u*v-w).neg()
                or (v*v-4*p).neg() or (w*(u*v-w)-u*u*p).neg())
    if k==2:
        return (6-u).neg() and ((v-2*(u-2))*(u-2)*(u-2)+p).neg()
    m=ref[0].m
    t0=(R('1.42')+(1+R('.46')*m).log())/(1+m)
    if k==3: s,t=R('1.535')-R('.58')/(1+R('.19')*m),t0
    elif k==4:s,t=R('1.45'),min(R('.31'),t0*R('.62'))
    elif k==5:s,t=R('1.68'),min(R('.20'),t0)
    elif k==9:s,t=R('1.45'),min(R('.85'),t0*R('1.2'))
    elif k==14:s,t=R('.94')+R('.06')*min(R(6),m),R('1.55')/(ref[1].m+m*m*R('.32')).sqrt()
    elif k==15:s,t=R('1.25'),min(R('.44'),t0*R('.85'))
    else:
        s,t=map(R,{6:('1.82','6.05'),7:('1.8','8'),8:('1.72','2.7'),
                   10:('1.8','5.2'),11:('1.8','6.6'),12:('1.9','10'),
                   13:('1.8','4'),16:('1.45','.54')}[k])
    assert s>0 and t>0
    E=exp_companion(x,t)
    O=off(N,s)*(-price*s).exp()
    return (E.left(-O if k==8 else O)+I4).det4().neg()

def frame(a,b,c,x):
    v=[-x*x*x,x*x,-x,-c,-b,-a]
    def gen(q,t):
        i,j,k,r,s,u=q
        return Mat([[t,0,0,i],[0,t,0,j],[0,0,t,k],[r,s,u,t]])
    return Linear(gen([w.m for w in v],ONE),
                  [gen([w.g[i] for w in v],ZERO) for i in range(4)],gen([w.r for w in v],ZERO))
def vary_off(s):
    v=Linear(N*s.m,[N*p for p in s.g],matrix_abs(N)*s.r)
    E=((-s)*price).exponential()
    return ((v*(ONE/2)+v*v*(ONE/6)+I4)*v+I4)*E

def fast_test(z,k,ref):
    a,b,c,x=z
    if k==1:
        return ((a*b-c).neg() or (6420*x+372*(1+x*a)-314*(a+x*b)-191*(b+c*x)-64*c).neg())
    if k==2:
        return (abs(a.m-2*root[0])+a.radius()<R('.002') and
                abs(b.m-root[0]**2-root[1]**2)+b.radius()<R('.002') and
                c.m+c.radius()<R('.0002') and
                abs(x.m-root[2]/(1-root[2]))+x.radius()<R('.0003'))
    T=frame(a,b,c,x)
    def evaluate(s,t,f,sign=1):
        assert s.lower()>0 if isinstance(s,Linear) else s>0
        E=exp_companion(z[:3],t).extend(f)
        if isinstance(s,Linear): ot=vary_off(s)*T
        else: ot=T.left(off(N,s)*((-price*s).exp()*sign))
        return (T+ot*E).det4()
    if k in [3,4,6]:
        d=R('4.60904')-(ref[3].m/R('.01831450178')).log()
        if k==4:d=min(R('1.45'),d)
        assert d>0
        s=R('1.38') if k==4 else R('1.536')-R('2.6')*ref[3].m/(1+6*ref[3].m)
        F=evaluate(s,x*d,const((-d).exp()))
        if k!=6:return F.neg()
    if k in [5,6]:
        da=a-R('.214831285924')
        db=b-R('.742733373911')
        dx=x-R('.018314501778')
        t=R('6.06201417')-da*R('.65')-db*R('3.03')+dx*R('1.03')
        s=R('1.82531177')+da*R('.24')+db*R('.05')-dx*R('1.07')
        if t.lower()<3 or s.lower()<1 or t.m+t.radius()>10:
            t,s=R(6),R('1.8')
    else:
        s,t=map(R,{7:('1.8','7.9'),8:('1.815','5.95'),9:('1.9','10'),10:('1.8','2.8')}[k])
    low=t.lower() if isinstance(t,Linear) else t
    assert low>0
    f=(-low/(x.m+x.radius())).exp()
    L=evaluate(s,t,Linear(f/2,[ZERO]*4,f/2),-1 if k==10 else 1)
    if k==6:return (F+L*R('.43955238836')).neg()
    return L.neg()

def cone_test(z,k,ref):
    q,u,v,w=z
    x=(1000-314*v-191*w)*(R(1)/64)
    if k==1:
        return ((1000-6420*q-372*u).neg() or x.neg() or (u*v-w*q).neg() or
                (v*v-4*q*x).neg() or (w*(u*v-w*q)-u*u*x).neg())
    assert 2<=k<=10
    s,t=map(R,[('1.4','2.5'),('1.75','4.25'),('1.25','1.8'),('1.8','2.0'),
               ('.95','2.3'),('1.75','7'),('1.2','3.2'),('1.8','10'),('1.75','1.2')][k-2])
    def make(q,u,v,w,x):
        return Mat([[0,q,0,0],[0,0,q,0],[0,0,0,q],[-x,-w,-v,-u]])
    D=Linear(make(q.m,u.m,v.m,w.m,x.m),
             [make(q.g[i],u.g[i],v.g[i],w.g[i],x.g[i]) for i in range(4)],Mat(4,4))
    E=scaled_exp(D*t)
    return (E.left(off(N,s)*(-price*s).exp())+I4).det4().neg()

def run(mode,lo,hi):
    fast=mode=='fast'
    data=zlib.decompress(base64.b64decode(trees[mode+'-'+str(lo)]))
    codes=iter(data)
    boxes=[(0,2),(0,8),(0,16),(R(lo)/1024,R(hi)/1024)] if fast else [(lo,hi),(0,60),(0,100),(0,300)]
    if mode=='cone': boxes=[(0,R(5)/32),(0,R(11)/4),(0,R(13)/4),(0,R(21)/4)]
    st=Counter()
    def refine(Y,k,ref,depth=0):
        method=cone_test if mode=='cone' else (fast_test if fast else slow_test)
        X=variable(Y)
        if method(X,k,ref):return
        if depth>=18:raise ValueError((mode,lo,sum(st.values()),k,Y))
        scales=[.33,.25,.26,.04] if fast else [2.,1.,1.,.9]
        i=max(range(4),key=lambda j:float(X[j].radius())/(scales[j]+float(X[j].m)))
        l,r=Y[i]
        m=((l+r)/2).mid()
        assert l<m<r
        st[99]+=1
        for pair in [(l,m),(m,r)]:
            refine(Y[:i]+[pair]+Y[i+1:],k,ref,depth+1)
    def verify(Y,depth):
        k=next(codes)
        st[k]+=1
        if k>=32:
            assert 32<=k<=35
            i=k-32
            l,r=Y[i]
            m=((l+r)/2).mid()
            assert l<m<r
            verify(Y[:i]+[(l,m)]+Y[i+1:],depth+1)
            verify(Y[:i]+[(m,r)]+Y[i+1:],depth+1)
        else:
            assert k>0
            refine(Y,k,variable(Y))
    verify([(R(a),R(b)) for a,b in boxes],0)
    assert next(codes,None) is None and len(data)==sum(st.values())-st[99]
    print('PASS',mode,lo,hi,'nodes',len(data),'leaves',(len(data)+1)//2,'tests',dict(sorted(st.items())),flush=True)

if __name__=='__main__':
    import sys
    for mode,edges in [('cone',[0,1]),('fast',[0,8,16,24,40,80,160,256]),('bounded',[0,3,6,10,32])]:
        for l,r in zip(edges,edges[1:]):
            if len(sys.argv)==1 or (mode+'-'+str(l) in sys.argv):
                run(mode,l,r)
