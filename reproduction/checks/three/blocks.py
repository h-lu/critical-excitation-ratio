"""Uniform certificate for the two continuous dwell times.
Verify the quadratic norm on V(s)G(t) using Frobenius polynomials.
There is no rounding to zero for the fast exponential."""
from base import *

def cross(u,v):
    return [u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3)]

def metric(z,verbose=False,details=False):
    Rv=[]
    Q=[]
    for s,t,sign in [(z[4],z[5],-1),(z[6],z[7],1)]:
        A=eye(3)-cycle(z,s,t)*sign
        # rows 0,2 and columns 0,2 are independent
        r=col(cross(*A.tolist()[::2]))
        assert abs(r[2,0])>0
        r=r/r[2,0]
        q=col(cross(*A.transpose().tolist()[::2])).transpose()
        assert abs((q*r)[0,0])>0
        q=q/(q*r)[0,0]
        Rv.append(r)
        Q.append(q)
    b=(Q[0]*Rv[1])[0,0]
    d=(Q[1]*Rv[0])[0,0]
    assert b*d>0 and b*d<1
    v=col(cross(Rv[0].entries(),Rv[1].entries())).transpose()
    assert abs(v[0,2])>0
    v=v/v[0,2]
    C=Mat([Q[0].entries(),((Q[1]-Q[0]*d)*(b/d/(1-b*d)).sqrt()).entries(),
           (v/R(10).sqrt()).entries()])
    assert abs(C.det())>0
    if verbose:
        printv("cross ratios b,d,bd",[b,d,b*d],12)
        for row in C.tolist():printv("C",row,12)
    return (C,Rv,Q) if details else C

def frob(M,N):
    return sum(a*b for a,b in zip(M.entries(),N.entries()))

def coefficients(z,C,exterior=False):
    """Return polynomial coefficients. The six time factors are
    r^2, r^2 cos(2wt), r^2 sin(2wt), r*f cos(wt), r*f sin(wt), f^2
    with r,f exchanged for r*f,r^2 for the adjugate."""
    x,y,e,a=z[:4]
    N=N_off(x,y,e)
    w=(x-y*y/4).sqrt()
    D=C.inv()
    E=Mat([[1,0,0],[0,1,0],[0,0,0]])
    H=Mat([[y/2,1,0],[-x,-y/2,0],[0,0,0]])/w
    B=eye(3)-E
    if exterior:
        A=[[C*G*V*D for G in (E,-H,B)] for V in (eye(3),-N,N*N/2)]
    else:
        A=[[C*V*G*D for G in (E,H,B)] for V in (eye(3),N,N*N/2)]
    coeff=[[R(0) for j in range(6)] for k in range(5)]
    for i,l in enumerate(A):
        for j,r in enumerate(A):
            cc=frob(l[0],r[0])
            ss=frob(l[1],r[1])
            arr=[(cc+ss)/2,(cc-ss)/2,frob(l[0],r[1]),
                 2*frob(l[0],r[2]),2*frob(l[1],r[2]),frob(l[2],r[2])]
            for m in range(6):coeff[i+j][m]+=arr[m]
    return Mat(coeff)

def build(z,C):
    x,y,e,a=z[:4]
    w=(x-y*y/4).sqrt()
    delta,beta=y/2-1,1/e-1
    coeff=[]
    for ext in (False,True):
        U=coefficients(z,C,ext)
        scale=4 if ext else 2
        ds=Mat([[(-scale*a if i==j else (j if j==i+1 else 0))
                 for j in range(5)] for i in range(5)])
        g,h=(delta+beta,2*delta) if ext else (delta,beta)
        dt=Mat([[-2*g,0,0,0,0,0],[0,-2*g,-2*w,0,0,0],[0,2*w,-2*g,0,0,0],
                [0,0,0,-g-h,-w,0],[0,0,0,w,-g-h,0],[0,0,0,0,0,-2*h]])
        coeff.append((U,ds*U,U*dt,ds*ds*U,ds*U*dt,U*dt*dt))
    def evaluate(s,t,order=0):
        n=[1,3,6][order]
        S,C=(w*t).sin_cos()
        S2,C2=(2*w*t).sin_cos()
        r=(-delta*t).exp()
        f=(-beta*t).exp()
        z=(-2*a*s).exp()
        pol=Mat([[1,s,s*s,s**3,s**4]])
        out=[]
        for k,(g,h) in enumerate(((r,f),(r*f,r*r))):
            vt=col([g*g,g*g*C2,g*g*S2,g*h*C,g*h*S,h*h])*(z if k==0 else z*z)
            out.append([(pol*M*vt)[0,0] for M in coeff[k][:n]])
        D=z**3*r**4*f**2
        A=-6*a
        B=-4*delta-2*beta
        q=[1,A,B,A*A,A*B,B*B]
        H=[out[1][k]-out[0][k]-q[k]*D for k in range(n)]
        H[0]+=1
        return out[0],H
    return evaluate,coeff[0][0]

def global_check(z,verbose=True):
    C=metric(z,verbose)
    ev,coeff=build(z,C)
    a=z[3]
    delta=z[1]/2-1
    # tail bounds on the squared Frobenius norm
    for s,t in ((R(12),R(0)),(R(0),R(100))):
        p=R(0)
        for k,row in enumerate(coeff.tolist()):
            r=max(s,R(k)/(2*a))
            p+=sum(map(abs,row))*r**k*(-2*a*r-2*delta*t).exp()
        if verbose:printv("tail F2 bound for s>="+str(int(float(s)))+" and t>="+str(int(float(t))),[p],8)
        assert p < (R('.006') if s>0 else R('.005'))
    stats=dict(raw=0,grad=0,hessian=0,tests=0)
    peaks=[(z[4],z[5]),(z[6],z[7])]
    def inside(s,t):
        stats['tests']+=1
        A,H=ev(s,t,1)
        if A[0]<2 and H[0]>0:
            stats['raw']+=1
            return True
        s0,t0=s.mid(),t.mid()
        ds,dt=abs(s-s0).upper(),abs(t-t0).upper()
        U,V=ev(s0,t0,0)
        ok= A[0]<2 or U[0]+ds*abs(A[1])+dt*abs(A[2])<2
        if ok and V[0]>ds*abs(H[1])+dt*abs(H[2]):
            stats['grad']+=1
            return True
        if ok and ds<R('.4') and dt<R('.5'):
            for u,v in peaks:
                if abs(s0-u)>R('.5') or abs(t0-v)>R('.55'):continue
                # convex rectangle including the stationary point
                h=ev(s.union(u),t.union(v),2)[1]
                if h[3]>0 and h[3]*h[5]>h[4]**2:
                    stats['hessian']+=1
                    return True
        return False
    def verify(l,r,d,u,depth=0):
        s,t=l.union(r),d.union(u)
        if inside(s,t):return
        if depth>70:raise RuntimeError(str((s,t,ev(s,t,2))))
        if (r-l)>(u-d)*(50 if u<R('.03') else 1):
            m=((l+r)/2).mid()
            assert l<m<r
            verify(l,m,d,u,depth+1);verify(m,r,d,u,depth+1)
        else:
            m=((d+u)/2).mid()
            assert d<m<u
            verify(l,r,d,m,depth+1);verify(l,r,m,u,depth+1)
    grid=list(map(R,['.008','.01','.012','.016','.025','.05','.1','.3','1','3','5','7','12','24','50','100']))
    for d,u in zip(grid,grid[1:]):
        verify(R('1.1'),R(12),d,u)
        if verbose:print("t upper",float(u),stats,flush=True)
    print("PASS all s>=1.1 and t>=.008",stats)
if __name__=='__main__':
    z=root_ball()
    ctx.prec=112
    global_check(z)
