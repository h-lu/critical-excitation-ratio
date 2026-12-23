"""Local exclusion. Slow cubic z^3 + A z^2 + B z + C; x=reciprocal fast decay."""
from base import *
from itertools import product

def center(z):
    u,w,h=z[:3]
    return [2*u,u*u+w*w,h/(1-h)]

def times(z,A,B,x):
    d,e,g=[v-r for v,r in zip([A,B,x],center(z))]
    a,s,t,v,y,c=z[3:]
    return (s-(16*d-5*e+150*g)/100,
            short(z,A,B,x)[0],
            v+(24*d+5*e-107*g)/100,
            y+(-65*d-303*e+103*g)/100)

def short(z,A,B,x):
    A0,B0,h0=center(z)
    f=(-z[5]/h0).exp()
    k=z[5]/h0-(x/h0).log()
    t=x*k
    return t,(x/h0)*f
def shift(z,A,B,x):
    s,t,v,y=times(z,A,B,x)
    t,g=short(z,A,B,x)
    def one(s,t,g):
        u=A/2;w=(B-u*u).sqrt()
        # basis (1,0,0,0), (1,-u,u^2-w^2,..), ..., (-x^3,x^2,-x,1)
        T=[[1,1,0,-x**3],[0,-u,w,x*x],[0,2*u*u-B,-2*u*w,-x],[0,3*u*B-4*u**3,(4*u*u-B)*w,1]]
        a=s*s/2;b=a*s/3
        N=[[1-s+a-b,s-2*a+3*b,a-3*b,b],
           [-b,1-s+a+3*b,s-2*a-3*b,a+b],
           [-a-b,4*a+3*b,1-s-5*a-3*b,s+2*a+b],
           [-s-2*a-b,4*s+7*a+3*b,-6*s-8*a-3*b,1+3*s+3*a+b]]
        # Pascal conjugate of exp(sJ)
        Z=[[sum(N[i][k]*T[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        r=(-s*z[3]).exp();f=(-u*t).exp()*r;c=f*(w*t).cos();b=f*(w*t).sin()
        D=[[X[0]+r*Y[0],X[1]+c*Y[1]-b*Y[2],X[2]+b*Y[1]+c*Y[2],X[3]+g*r*Y[3]] for X,Y in zip(T,Z)]
        return det(D)
    return one(s,t,g)+z[8]*one(v,y,(-y/x).exp())
def tangent(z,box0):
    q=shift(z,*Jet.variables(box0))
    H=q.H
    det2=H[0,0]*H[1,1]-H[0,1]**2
    return H[0,0]<0 and det2>0 and H.det()<0,H

def transverse(z,A,B,x,C):
    N=Mat([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[-1,4,-6,3]])
    L=Mat([[0,1,0], [0,0,1],[-C,-B,-A]])
    G=Mat(6,6)
    for i,j in product(range(3),repeat=2):
        G[i,j]=L[i,j]
        G[i+3,j+3]=L[i,j]
    G[2,3]=-1
    T=Mat([[1,0,0,-x**3],[0,1,0,x*x],[0,0,1,-x],[-C,-B,-A,1]])
    dT=Mat(4,4)
    dT[3,0]=-1
    def deriv(s,t):
        E=(G*t).exp()
        M=Mat(4,4);dM=Mat(4,4)
        for i,j in product(range(3),repeat=2):
            M[i,j]=E[i,j]
            dM[i,j]=E[i,3+j]
        M[3,3]=(-t/x).exp()
        O=off(N,s)*(-z[3]*s).exp()
        F=T+O*T*M
        dF=dT+O*(dT*M+T*dM)
        g=R(0)
        for j in range(4):
            Y=Mat(F)
            for i in range(4):Y[i,j]=dF[i,j]
            g+=Y.det()
        return g
    s,t,v,y=times(z,A,B,x)
    return deriv(s,t)+z[8]*deriv(v,y)

def verify(z,limits,show=True):
    n=[0,0]
    X0=[(q-R(h),q+R(h)) for q,h in zip(center(z),limits[:3])]
    assert all(t>0 for t in times(z,*[l.union(r) for l,r in X0]))
    widths=[R(h) for h in limits[:3]]
    def part(Y,idx,depth=0):
        n[idx]+=1
        X=[l.union(r) for l,r in Y]
        if idx==0:
            if tangent(z,X)[0]:return
        else:
            if transverse(z,*X,R(0).union(R(limits[3])))<0:return
        if depth>=26: raise RuntimeError(str(Y))
        i=max(range(3),key=lambda j:float((Y[j][1]-Y[j][0])/widths[j]))
        l,r=Y[i]
        m=((l+r)/2).mid()
        assert l<m<r
        part(Y[:i]+[(l,m)]+Y[i+1:],idx,depth+1)
        part(Y[:i]+[(m,r)]+Y[i+1:],idx,depth+1)
    for idx in range(2):
        part(X0,idx)
        if show:print('local',idx,n,flush=True)
    print('PASS',limits,n,flush=True)
if __name__=='__main__':
    z=root_ball()
    ctx.prec=126
    print(tangent(z,center(z)))
    verify(z,['.002','.002','.0003','.0002'])
