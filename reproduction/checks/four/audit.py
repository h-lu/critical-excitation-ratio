"""Alternative companion-coordinate audit. No modal trigonometric formulas.
First and mixed second variations come from block matrix exponentials.
The center proposed by base.py is certified again with this separate Jacobian.
"""
from flint import arb as R,arb_mat as M,arb_series as S,ctx
from itertools import combinations
from math import comb
import base
import second

def eye(n):
    return M([[int(i==j) for j in range(n)] for i in range(n)])
J=M([[int(i+1==j) for j in range(4)] for i in range(4)])
I=eye(4)
e=M([[0],[0],[0],[1]])
def tr(X):
    return sum(X[j,j] for j in range(X.nrows()))
def middle(X):
    return M(X.nrows(),X.ncols(),[r.mid() for r in X.entries()])
def norm(X):
    return max(sum(r.abs_upper() for r in row).upper() for row in X.tolist())
def sub(X,j,k):
    return M([[X[4*j+i,4*k+l] for l in range(4)] for i in range(4)])
def toeplitz(seq):
    n=len(seq)
    return M([[seq[j//4-i//4][i%4,j%4] if j//4>=i//4 else 0
               for j in range(n*4)] for i in range(n*4)])
def multiply(A,B):
    p=[S([0]) for j in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):p[i+j]+=a*b
    return p
def coeff(u,w,h):
    p=multiply([1,1],[(u+1)*(u+1)+w*w,2*(u+1),1])
    return multiply(p,[1/h,1])[:4]
def make(k):
    return [J+I-e*M([[v[0] for v in k]])]+[-e*M([[v[j] for v in k]]) for j in (1,2)]
def pulse(a,s,t,D):
    A=toeplitz([J*s[j]-I*(s*a)[j] for j in range(3)])
    B=toeplitz([sum((D[k]*t[j-k] for k in range(j+1)),M(4,4)) for j in range(3)])
    Z=A.exp()*B.exp()
    # Newton identities, applied to the three Taylor coefficients.
    pol=[S([1])]
    traces=[None]
    V=eye(12)
    for i in range(1,5):
        V=V*Z
        traces.append(S([tr(sub(V,0,j)) for j in range(3)]))
        pol.append(sum((-1)**(j-1)*pol[i-j]*traces[j] for j in range(1,i+1))/i)
    return sum(pol)
def uv(z):
    u,w,h,a,s,t,v,y,c=z
    D=make(coeff(u,w,h))
    F=pulse(a,s,t,D)
    G=pulse(a,v,y,D)
    return F,G,F+c*G

def deriv(z,func):
    n=len(z)
    def expr(ids):
        return func([S([r,int(i in ids)]) for i,r in enumerate(z)])
    single=[expr([i]) for i in range(n)]
    W=single[0]
    g=M([[v[j][1] for v in single] for j in range(len(W))])
    H=M(n,n)
    for i in range(n):H[i,i]=2*single[i][-1][2]
    for i,j in combinations(range(n),2):
        H[i,j]=H[j,i]=expr([i,j])[-1][2]-single[i][-1][2]-single[j][-1][2]
    return [v[0] for v in W],g,H

def system(z):
    v,g,H=deriv(z,uv)
    order=[4,5,6,7,0,1,2]
    return M([[v[0]],[v[1]]]+[[g[2,i]] for i in order]),M(g.tolist()[:2]+[H.tolist()[i] for i in order])

def check_root(z):
    c=[v.mid() for v in z]
    X=[v+R('0 +/- 1e-30') for v in c]
    assert all(b.contains_interior(y) for b,y in zip(X,z))
    assert all((R(v)+R('0 +/- 1e-8')).contains_interior(x) for v,x in zip(base.guess,X))
    def column(x):return M([[r] for r in x])
    vals,D=system(c)
    jac=system(X)[1]
    B=middle(D.inv())
    assert abs(B.det())>0
    Q=eye(9)-B*jac
    image=column(c)-B*vals+Q*(column(X)-column(c))
    assert norm(Q)<R('1e-10')
    assert all(b.contains_interior(y) for b,y in zip(X,image.entries()))
    assert norm(vals)<R('1e-50')
    v2,A2=base.system(c)
    assert norm(D-A2)<R('1e-50') and norm(vals-v2)<R('1e-50')
    print('second root enclosure radius 1e-30, derivative norm of iteration',norm(Q).str(8))
    print('companion residual',norm(vals).str(8),'Jacobian difference',norm(D-A2).str(8))

def projector(D):
    # A nonzero rank-one adjugate divided by its trace
    H=M([[(-1)**(i+j)*M([[D[k,l] for l in range(4) if l!=i]
                           for k in range(4) if k!=j]).det()
          for j in range(4)] for i in range(4)])
    return H/tr(H)
def motion(A,Q,s):
    return sub((toeplitz([A,Q])*s).exp(),0,1)
def balance(z):
    u,w,h,a,s,t,v,y,c=z
    A=J-I*a
    D=make(coeff(S([u]),S([w]),S([h])))[0]
    K=M([[(J+I-D)[3,i] for i in range(4)]])
    prices=[]
    data=[]
    for L,T in [(s,t),(v,y)]:
        O=(A*L).exp()
        E=(D*T).exp()
        Y=O*E
        P=projector(I+Y)
        assert norm((I+Y)*P)<R('1e-20')
        b=-motion(D,P*O,T)
        m=b-motion(A,E*P,L)
        data.append((m/(L+T),b/(L+T)))
        Z=I+Y
        dp=R(0)
        for j in range(4):
            Q=M(Z)
            for i in range(4):Q[i,j]=-L*Y[i,j]
            dp+=Q.det()
        prices.append(dp)
    p=c*prices[1]/(prices[0]+c*prices[1])
    gam=a/(1+a)
    ws=[(1-p)*(1-gam)*(s+t)/s,p*(1-gam)*(v+y)/v]
    w0=1-sum(ws)
    assert w0>0 and min(ws)>0
    P0=projector(D)
    U=P0*w0+data[0][0]*ws[0]+data[1][0]*ws[1]
    V=P0*w0+data[0][1]*ws[0]+data[1][1]*ws[1]
    residuals=[U*J-J*U,V*e,K*V,M([[tr(U)-1,tr(V)-gam,U.det()-R(1)/256]])]
    for Y in residuals:
        assert all(r.contains(0) for r in Y.entries()) and norm(Y)<R('1e-16')
    print('time weights 0,1,2',*[r.str(16) for r in [w0]+ws])
    print('commutator, B e, k B, trace and determinant residual upper bounds',
          *[norm(x).str(7) for x in residuals])

def compare_local(z):
    import local
    u,w,h,a,s0,t0,v0,y0,c=z
    A0=2*u
    B0=u*u+w*w
    x0=h/(1-h)
    def full(q):
        A,B,x,C=q
        l=A-A0;m=B-B0;n=x-x0
        s=s0-(16*l-5*m+150*n)/100
        t=x*(t0/x0-(x/x0).log())
        v=v0+(24*l+5*m-107*n)/100
        y=y0+(-65*l-303*m+103*n)/100
        # Shift back by one in the polynomial, then form the plain companion.
        poly=multiply([1+1/x,1],[1+A+B+C,3+2*A+B,3+A,1])[:4]
        D=make(poly)
        T=1-A*x+B*x*x-C*x*x*x
        summ=(pulse(S([a]),s,t,D)+c*pulse(S([a]),v,y,D))*T
        return summ,summ*B*(B-A*A/4).sqrt()
    for offsets in [[0,0,0],['.0019','-.0017','.00029'],['-.0018','.0015','-.00027']]:
        point=[y+R(d) for y,d in zip([A0.mid(),B0.mid(),x0.mid()],offsets)]
        vals,g,H=deriv(point+[R(0)],full)
        Y=local.shift(z,*base.Jet.variables(point))
        delta=M([[H[i,j]-Y.H[i,j] for i in range(3)] for j in range(3)])
        dC=local.transverse(z,*point,R(0))
        assert abs(g[0,3]-dC)<R('1e-19') and abs(vals[-1]-Y.v)<R('1e-19')
        assert norm(delta)<R('1e-18')
        print('local Hessian difference',norm(delta).str(8),'C-derivative difference',(g[0,3]-dC).abs_upper().str(8))

def check_roots_and_frames():
    ctx.prec=240
    z=base.root_ball()
    ctx.prec=512
    ctx.cap=3
    for x,y in zip([second.u,second.w,second.h,second.a],z):
        assert x.contains_interior(y)
    assert second.N.entries()==M([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[-1,4,-6,3]]).entries()
    check_root(z)
    balance(z)
    compare_local(z)
    print('PASS companion derivatives, contact residuals and local charts')
if __name__=='__main__':check_roots_and_frames()
