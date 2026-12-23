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

# The two orders use the same rules for second derivatives.
from itertools import permutations, combinations

def det(A):
    n=len(A)
    if n==1: return A[0][0]
    if n==2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(n))

def model(d,u,w,h):
    # Columns: real root, real and imaginary parts of conjugate pair, fast root
    m=-1-d
    b=-1-u
    return [[1,1,0,-h**3],
            [m,b,w,h*h],
            [m*m,b*b-w*w,2*b*w,-h],
            [m**3,b**3-3*b*w*w,3*b*b*w-w**3,1]]

def pol(d,u,w,h): # constant to cubic
    x=(1+u)**2+w*w
    z=x*(1+d)
    y=x+2*(1+u)*(1+d)
    b=3+2*u+d
    return [z/h,z+y/h,y+b/h,b+1/h]

def det_pulse(d,u,w,h,a,s,t):
    # determinant via columns in the original basis. No inverse is needed
    Z=model(d,u,w,h)
    V=[list(row) for row in Z]
    for j in range(4):
        V[0][j]+=s*Z[1][j]+(s*s/2)*Z[2][j]+(s**3/6)*Z[3][j]
        V[1][j]+=s*Z[2][j]+(s*s/2)*Z[3][j]
        V[2][j]+=s*Z[3][j]
    f=(-a*s-d*t).exp()
    r=(-a*s-u*t).exp()
    c=(w*t).cos()*r
    b=(w*t).sin()*r
    g=(-a*s+(1-1/h)*t).exp()
    W=[[x[0]+f*v[0],x[1]+c*v[1]-b*v[2],x[2]+b*v[1]+c*v[2],x[3]+g*v[3]]
       for x,v in zip(Z,V)]
    return det(W)/det(Z)

def system(z):
    u,w,h,a,s,t,v,y,c=Jet.variables(z)
    F=det_pulse(0,u,w,h,a,s,t)
    G=det_pulse(0,u,w,h,a,v,y)
    W=F+c*G
    vals=[F.v,G.v]
    rows=[F.g.entries(),G.g.entries()]
    for i in [4,5,6,7,0,1,2]:
        vals.append(W.g[i,0])
        rows.append([W.H[i,j] for j in range(9)])
    return col(vals),Mat(rows)

guess=['.1074156428','.8550995579','.01798511333','1.3583548285','1.4919867476',
       '.08441225116','1.8253117748','6.0620141717','.43955239']

def root_ball(verbose=False):
    assert ctx.prec>=200
    z=list(map(R,guess))
    for i in range(6):
        vals,H=system(z)
        z=mid(col(z)-H.solve(vals)).entries()
    vals,H=system(z)
    C=mid(H.inv())
    assert abs(C.det())>0
    for rad in ['1e-8','1e-38']:
        X=[box(t,rad) for t in (map(R,guess) if rad=='1e-8' else z)]
        J=system(X)[1]
        D=eye(9)-C*J
        err=max(sum(abs(t) for t in row).upper() for row in D.tolist())
        assert err<R('0.014')
        Y=col(z)-C*vals+D*(col(X)-col(z))
        assert all(x.contains_interior(y) for x,y in zip(X,Y.entries()))
        center = list(map(R,guess)) if rad=='1e-8' else z
        assert all(abs(v-u)<R(rad) for v,u in zip(Y.entries(),center))
        if rad=='1e-8':
            big=X
        if verbose: print('root: radius',rad,'contraction <',err)
    assert all(v.contains_interior(u) for u,v in zip(X,big))
    assert all(abs(x-R(q))<R('5e-9') for x,q in zip(X,guess))
    gamma=X[3]/(1+X[3])
    assert R('.57597559624126629495512204954712') < gamma < R('.57597559624126629495512204954713')
    if verbose:
        for name,t in zip('u w h a s t v y c'.split(),X):
            printv(name,[t],34)
        u,w,h,a=X[:4]
        printv('gamma',[a/(1+a)],34)
        printv('k',pol(0,u,w,h),32)
    return X

def shifted(z):
    u,w,h=z[:3]
    T=Mat(model(R(0),u,w,h))
    J=Mat([[int(i+1==j) for j in range(4)] for i in range(4)])
    N=T.inv()*J*T
    D=Mat([[0,0,0,0],[0,-u,w,0],[0,-w,-u,0],[0,0,0,1-1/h]])
    return N,D

def off(N,s):
    return eye(4)+N*s+N*N*(s*s/2)+N*N*N*(s**3/6)

def on(z,t):
    u,w,h=z[:3]
    x,y=(w*t).sin_cos()
    m=(-u*t).exp()
    return Mat([[1,0,0,0],[0,m*y,m*x,0],[0,-m*x,m*y,0],[0,0,0,((1-1/h)*t).exp()]])

def cycle(z,s,t):
    N,D=shifted(z)
    return off(N,s)*on(z,t)*(-z[3]*s).exp()

if __name__=='__main__':
    z=root_ball(True)
    N,D=shifted(z)
    for s,t in [(z[4],z[5]),(z[6],z[7]),(R(1),R('.003'))]:
        assert (eye(4)+cycle(z,s,t)).det().overlaps(det_pulse(0,*z[:4],s,t))
    print('PASS')
