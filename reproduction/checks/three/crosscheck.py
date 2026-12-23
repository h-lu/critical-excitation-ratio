"""Redundant local checks using matrix exponentials and column determinants.

The exhaustive partition is verified by verify.py. Here no formula for a
two-dimensional exponential or Frobenius polynomial is assumed. The local
derivatives use upper triangular block exponentials of size up to 9.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions.")
import itertools
from base import R, Mat, ctx, eye, col, root_ball, cycle, detfun, Jet, system
import blocks, large, small

def agree(A,B,eps='1e-21'):
    u=A.entries() if isinstance(A,Mat) else [R(A)]
    v=B.entries() if isinstance(B,Mat) else [R(B)]
    assert len(u)==len(v)
    for x,y in zip(u,v):
        assert x.overlaps(y) and abs(x-y)<R(eps),(x,y)

def assemble(lst):
    return Mat([sum([b.tolist()[i] for b in row],[]) for row in lst
                for i in range(row[0].nrows())])

def inset(exp,i=0,j=1):
    return Mat([r[j*3:j*3+3] for r in exp.tolist()[i*3:i*3+3]])

def frechet(M,D):
    return inset(assemble([[M,D],[Z,M]]).exp())

def ordered(M,D,E):
    return inset(assemble([[M,D,Z],[Z,M,E],[Z,Z,M]]).exp(),0,2)

def det_change(M,D,E=None):
    # One or two derivatives, with different column indices.
    out=R(0)
    for j in range(3):
        for k in (range(3) if E is not None else [None]):
            if j==k:continue
            P=Mat(M)
            for i in range(3):
                P[i,j]=D[i,j]
                if k is not None:P[i,k]=E[i,k]
            out+=P.det()
    return out

Z=Mat(3,3)
I=eye(3)
J=Mat([[0,1,0],[0,0,1],[0,0,0]])
e=col([0,0,1])
P=Mat([[1,0,0],[1,1,0],[1,2,1]])

def on(x,y,h):
    return J+I-e*Mat([[x/h,x+y/h,y+1/h]])

def root_audit(z):
    # First and second derivatives in (x,y,h,a,s,t).
    x,y,h,a=z[:4]
    D=on(x,y,h)
    O=J-I*a
    derivatives=[-e*Mat([r]) for r in ([1/h,1,0],[0,1/h,1],[-x/h**2,-y/h**2,-1/h**2])]
    N=[[-e*Mat([r]) for r in ([-1/h**2,0,0],[0,-1/h**2,0],[2*x/h**3,2*y/h**3,2/h**3])]]
    for sign,s,t in [(-1,z[4],z[5]),(1,z[6],z[7])]:
        X=O*s
        Y=D*t
        U=X.exp()
        V=Y.exp()
        M=I-U*V*sign
        A=[Z,Z,Z,-I*s,O,Z]
        B=[R(t)*r for r in derivatives]+[Z,Z,D]
        Ua=[U*r for r in A]
        Vb=[frechet(Y,r) for r in B]
        changes=[-(Ua[i]*V+U*Vb[i])*sign for i in range(6)]
        jet=detfun(sign,*Jet.variables([x,y,h,a,s,t]))
        agree(M.det(),jet.v)
        for i in range(6):
            agree(det_change(M,changes[i]),jet.g[i,0])
            for j in range(i,6):
                d2A=-I if (i,j)==(3,4) else Z
                d2B=N[0][i]*t if j==2 else (derivatives[i] if i<=2 and j==5 else Z)
                U2=U*(d2A+A[i]*A[j])
                V2=ordered(Y,B[i],B[j])+ordered(Y,B[j],B[i])+frechet(Y,d2B)
                M2=-(U2*V+Ua[i]*Vb[j]+Ua[j]*Vb[i]+U*V2)*sign
                val=det_change(M,M2)+det_change(M,changes[i],changes[j])
                agree(val,jet.H[i,j],'1e-18')
    assert all(t.contains(0) for t in system(z)[0].entries())
    print("PASS determinant, gradient and all 42 Hessian entries by block exponentials")

def gram_audit(z):
    x,y,h,a,s,t,u,v,k=z
    T=Mat([[1,0,h*h],[0,1,-h],[-x,-y,1]])
    O=J-I*a
    D=on(x,y,h)
    U,r,q=blocks.metric(z,details=True)
    C=U*T.inv()
    ev,_=blocks.build(z,U)
    for i,(s0,t0) in enumerate([(s,t),(u,v),(R(1),R('.003')),(R('3.42'),R('1.8')),(R(0),R(0))]):
        X=(O*s0).exp()
        Y=(D*t0).exp()
        agree(T.inv()*X*Y*T,cycle(z,s0,t0))
        A=[C*x0*C.inv() for x0 in (X*Y,O*X*Y,X*Y*D,O*O*X*Y,O*X*Y*D,X*Y*D*D)]
        F,H=ev(s0,t0,2)
        W=[m.transpose()*A[0]+A[0].transpose()*m for m in A]
        W[0]=W[0]/2
        for k0,(j,l) in enumerate([(1,1),(1,2),(2,2)],3):
            W[k0]+=A[j].transpose()*A[l]+A[l].transpose()*A[j]
        for j in range(6):
            agree(W[j].trace(),F[j])
            gram=I-W[0]
            v0=gram.det() if j==0 else det_change(gram,-W[j])
            if j>=3:
                l,g=[(1,1),(1,2),(2,2)][j-3]
                v0+=det_change(gram,-W[l],-W[g])
            agree(v0,H[j])
    for h0 in [R('0.032'),R('.00005'),R('.128')]:
        for q0,w0 in [(R('.2'),R('.01')),(R(2),R('.1')),(R(1),R(3))]:
            x0,y0=q0+w0+1,q0+2
            d=on(x0,y0,h0)
            g=P*d*P.inv()
            U0,V0,W0=[-g[2,j] for j in [2,1,0]]
            agree(g,small.matrices(U0,V0,W0)[0])
            for t0 in [R('.003'),R('2.96')]:
                s0=R('2.17')
                G=(O*s0).exp()*(d*t0).exp()
                for sg in [+1,-1]:
                    F=(I-G*sg).det()
                    agree(F,small.det_interval(U0,V0,W0,a,s0,t0,sg))
                    C0=large.cs(w0-q0*q0/4,t0)
                    if w0-q0*q0/4==0 or abs((w0-q0*q0/4)*t0*t0)<R('.6'):
                        # The explicit Taylor remainder is deliberately wide.
                        assert F.overlaps(detfun(sg,x0,y0,h0,a,s0,t0,cs=C0))
                    else:
                        agree(F,detfun(sg,x0,y0,h0,a,s0,t0,cs=C0))
    print("PASS Gram polynomial through order 2, shifted companion and three slow spectral cases")

def moments(z):
    x,y,h,a,s,t,u,v,k=z
    T=Mat([[1,0,h*h],[0,1,-h],[-x,-y,1]])
    O=J-I*a
    D=on(x,y,h)
    C,rr,qq=blocks.metric(z,details=True)
    gamma=a/(1+a)
    p=(v/(u+v)-gamma)/(v/(u+v)-t/(s+t))
    assert (1-gamma)*(a-t/s)>R('.44')
    assert p*(a*s-t)/(s+t)<R('.25')
    M=Mat(3,3)
    B=Mat(3,3)
    for i,(s0,t0,sig,weight) in enumerate([(s,t,-1,p),(u,v,1,1-p)]):
        # Integral of X p via the upper-right block of exp([[D,X0*p_end],[0,D]]t).
        r=T*rr[i]
        q=qq[i]*T.inv()
        A=(O*s0).exp()
        G=(D*t0).exp()
        agree(q*r,Mat([[1]]))
        agree(A*G*r,r*sig)
        agree(q*A*G,q*sig)
        on_m=frechet(D*t0,r*q*A*(t0*sig))
        off_m=frechet(O*s0,G*r*q*(s0*sig))
        Bi=on_m/(s0+t0)
        Mi=(on_m+off_m)/(s0+t0)
        M+=Mi*weight
        B+=Bi*weight
        print("cycle",i+1,"B_i e:",*[v0.str(10) for v0 in (Bi*e).entries()])
    agree(M.trace(),1)
    agree(B.trace(),gamma)
    agree(M.det(),R(1)/27)
    agree(J*M,M*J)
    agree(B*e,Mat(3,1))
    agree((J+I-D)*B,Z)
    print("M =",M.str(10))
    print("B =",B.str(10))
    print("PASS auxiliary contact residual checks")

if __name__=='__main__':
    z=root_ball()
    ctx.prec=320
    root_audit(z)
    gram_audit(z)
    moments(z)
