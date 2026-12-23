"""Real balls, second-order differentiation and the two-cycle system.
Run with Python >=3.10, python-flint. No floats are used in certificates."""
from flint import ctx, arb as R, arb_mat as Mat
ctx.prec=240

def hull(a,b):
    return R(a).union(R(b))

def box(x,r):
    return R(x)+R(0,r)

def mid(A):
    return Mat([[v.mid() for v in row] for row in A.tolist()])

def col(v):
    return Mat([[t] for t in v])

def eye(n):
    return Mat([[int(i==j) for j in range(n)] for i in range(n)])

def printv(name,vals,d=18):
    print(name,*(R(x).str(d) for x in vals))

class Jet:
    """value, gradient and Hessian, including mixed partials"""
    def __init__(self,v,g,H):
        self.v,self.g,self.H=v,g,H
    @staticmethod
    def variables(z):
        n=len(z)
        return [Jet(R(v),col([int(i==j) for j in range(n)]),Mat(n,n)) for i,v in enumerate(z)]
    def __neg__(self):
        return Jet(-self.v,-self.g,-self.H)
    def __add__(self,b):
        if isinstance(b,Jet):
            return Jet(self.v+b.v,self.g+b.g,self.H+b.H)
        return Jet(self.v+b,self.g,self.H)
    __radd__=__add__
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if isinstance(b,Jet):
            X=self.g*b.g.transpose()
            return Jet(self.v*b.v,self.g*b.v+b.g*self.v,
                       self.H*b.v+b.H*self.v+X+X.transpose())
        return Jet(self.v*b,self.g*b,self.H*b)
    __rmul__=__mul__
    def __truediv__(self,b):
        return self*(b.inv() if isinstance(b,Jet) else 1/R(b))
    def __rtruediv__(self,b):
        return self.inv()*b
    def __pow__(self,k):
        if k==2: return self*self
        if k==3: return self*self*self
        raise ValueError(k)
    def compose(self,v,f1,f2):
        return Jet(v,self.g*f1,self.H*f1+self.g*self.g.transpose()*f2)
    def inv(self):
        u=1/self.v
        return self.compose(u,-u*u,2*u**3)
    def exp(self):
        u=self.v.exp()
        return self.compose(u,u,u)
    def sin(self):
        s,c=self.v.sin_cos()
        return self.compose(s,c,-s)
    def cos(self):
        s,c=self.v.sin_cos()
        return self.compose(c,-s,-c)
    def sqrt(self):
        s=self.v.sqrt()
        return self.compose(s,1/(2*s),-1/(4*s**3))
    def log(self):
        return self.compose(self.v.log(),1/self.v,-1/self.v**2)

def detfun(sign,x,y,e,a,s,t,*,fast=None,cs=None):
    """det(I-sign*exp(-a*s)*V(s)*G(t)), slow pair complex, e>0."""
    h=1-e*y+e*e*x
    w=(x-y*y/4).sqrt() if cs is None else None
    f=((1-1/e)*t).exp() if fast is None else fast
    z=(-a*s).exp()
    r=((1-y/2)*t).exp()
    if cs is None:
        C=(w*t).cos()
        S=(w*t).sin()/w
    else:
        C,S=cs
    d1=(y-e*x)*s/h
    d2=x*s*s/(2*h)
    k1=(y*y/2-2*x-e*e*x*x+e*x*y/2)*s/h
    k2=x*(y-2*e*x)*s*s/(4*h)
    tr=r*((2-d1-d2)*C+(k1+k2)*S)+(1+d1+d2)*f
    tr2=r*f*((2+d1-d2)*C+(k1-k2)*S)+(1-d1+d2)*r*r
    return 1-sign*z*tr+z*z*tr2-sign*(z**3)*r*r*f

def system(z):
    """Two zero determinants and their seven stationarity equations."""
    x,y,e,a,s,t,u,v,theta=Jet.variables(z)
    F=detfun(-1,x,y,e,a,s,t)
    G=detfun(1,x,y,e,a,u,v)
    W=F+theta*G
    vals=[F.v,G.v]
    rows=[F.g.entries(),G.g.entries()]
    for i in [4,5,6,7,0,1,2]:
        vals.append(W.g[i,0])
        rows.append([W.H[i,j] for j in range(9)])
    return col(vals),Mat(rows)

def root_ball(verbose=False):
    """Krawczyk map with dyadic midpoint inverse, radius 1e-40."""
    assert ctx.prec>=200
    e=(-R('6.6180821')).exp()
    z=list(map(R,['1.36995405','2.10910191',e,'.81412184','2.21008991',
                  e*R('7.88006487'),'2.53046809','4.59361211','.71245377']))
    for i in range(6):
        vals,H=system(z)
        z=mid(col(z)-H.solve(vals)).entries()
    vals,H=system(z)
    C=mid(H.inv())
    X=[box(t,'1e-40') for t in z]
    J=system(X)[1]
    D=eye(9)-C*J
    err=max(sum(abs(t) for t in row).upper() for row in D.tolist())
    assert err<R('1e-18') and abs(C.det())>0
    Y=col(z)-C*vals+D*(col(X)-col(z))
    assert all(x.contains_interior(y) for x,y in zip(X,Y.entries()))
    table=['1.3699540467789203784818714362610', '2.1091019132479272038548626049296', '0.0013359908676662288576727591030000', '0.81412184433252259801165922360818', '2.2100899063987076835306263322440', '0.010527694614335426922552238719582', '2.5304680934863729731292534936268', '4.5936121123077081234855241406185', '0.71245376546683640228580672928269']
    big=[box(R(t),'1e-27') for t in table]
    assert all(v.contains_interior(u) for u,v in zip(X,big))
    assert all(abs(x-R(t))<R('1e-28') for x,t in zip(X,table))
    W=eye(9)-C*system(big)[1]
    assert all(sum(abs(t) for t in row)<1 for row in W.tolist())
    Z=col(z)-C*vals+W*(col(big)-col(z))
    assert all(v.contains_interior(u) for u,v in zip(Z.entries(),big))
    if verbose:
        print("Krawczyk strict inclusion, size 9, radius 1e-40, contraction norm",err)
        for name,t in zip(('x','y','eps','a','s','t','u','v','theta'),X):
            printv(name,[t],32)
        x,y,e,a=X[:4]
        printv("gamma",[a/(1+a)],32)
        printv("k",[x/e,y/e+x,1/e+y],32)
    return X

def N_off(x,y,e):
    h=1-e*y+e*e*x
    return Mat([[e*e*x*y,e*e*y*y-e*y+1,-e],
                [-x*(e*e*x+1),-e*e*x*y+e*x-y,1],
                [-x*y,x-y*y,-e*x+y]])/h

def G_on(x,y,e,t):
    w=(x-y*y/4).sqrt()
    S,C=(w*t).sin_cos()
    S/=w
    r=((1-y/2)*t).exp()
    f=((1-1/e)*t).exp()
    return Mat([[r*(C+y*S/2),r*S,0],[-r*x*S,r*(C-y*S/2),0],[0,0,f]])

def cycle(z,s,t):
    x,y,e,a=z[:4]
    N=N_off(x,y,e)
    Z=(eye(3)+N*s+N*N*(s*s/2))*(-a*s).exp()
    return Z*G_on(x,y,e,t)

if __name__=='__main__':
    z=root_ball(True)
    for s,t in [(z[4],z[5]),(z[6],z[7]),(R(1),R('.003'))]:
        for i in (1,-1):
            assert (eye(3)-cycle(z,s,t)*i).det().overlaps(detfun(i,*z[:4],s,t))
    print("PASS exact-root enclosure and consistency checks")
