"""Eliminate the unbounded trace region, including the exact projection face."""
from base import *

def center(z0):
    x,y,e,a,s,t,u,v,theta=z0
    return y-2,x-y+1,e,a,s,t/e+e.log(),u,v,theta

def pair(q,z,e,K):
    q0,z0,e0,a,s,b,u,v,theta=K
    x,y=q+z+1,q+2
    t=e*(b-e.log())
    f=e*(t-b).exp()
    v=v-(q-q0)*R('2.6')-(z-z0)*R('5.7')
    F=detfun(-1,x,y,e,a,s,t,fast=f)
    L=detfun(1,x,y,e,a,u,v)
    return F,L,F+L*theta

def negative(A):
    return A[0,0]<0 and A[0,0]*A[1,1]>A[0,1]**2 and A.det()<0

def hess(X,K,verbose=False):
    W=pair(*Jet.variables(X),K)[2]
    if verbose:
        for row in W.H.tolist():printv('W Hessian',row,5)
    return negative(W.H)


def cs(D,t):
    """cos(sqrt(D)*t), sin(sqrt(D)*t)/sqrt(D), also across D=0."""
    r=(D*t*t).abs_upper()
    if r<R('.6'):
        l=-D*t*t
        c=1+l/2*(1+l/12*(1+l/30*(1+l/56)))
        b=1+l/6*(1+l/20*(1+l/42*(1+l/72)))
        a=box(0,(r**5/3000000).upper())
        return c+a,t*(b+a)
    if D>0:
        w=D.sqrt()
        s,c=(w*t).sin_cos()
        return c,t*(w*t).sinc()
    if D<0:
        w=(-D).sqrt()
        h=w*t
        return h.cosh(),h.sinh()/w
    r=(abs(D).upper()*t*t).abs_upper().sqrt()
    return 1+box(0,(r.cosh()-1).upper()),t*(1+box(0,(r.sinh()/r-1).upper()))

def pointwise(q,z,e,K):
    q0,z0,e0,a,s,b,u,v,theta=K
    x,y=q+z+1,q+2
    D=z-q*q/4
    H=e.upper()
    m=H*(b-H.log())
    if q.mid()+z.mid()>R('2'):
        t=2*e
        f=(t-2).exp()
        if not e>0:f=R(0).union(f)
    else:
        t=(e*(b-e.log())) if e>0 else R(0).union(m)
        f=e*(t-b).exp()
    s=s-R('2.55')*(e.mid()-e0)
    assert s>0 and u>0 and H<1
    F=detfun(-1,x,y,e,a,s,t,fast=f,cs=cs(D,t))
    if F<0:return 1
    v=R('6.4') if z.mid()<R('.08') else (R('5.4') if z.mid()<R('.19') else R('4.75'))
    g=R(0).union(((1-1/H)*v).exp())
    L=detfun(1,x,y,e,a,u,v,fast=g,cs=cs(D,v))
    if L<0:return 2
    return 0

def taylor(X,K,top=False):
    q0,z0,e0,a,s,b,u,v,theta=K
    q,z,e=X
    if not(z-q*q/4>R('.02')):return 0
    if not(v-(q-q0)*R('2.6')-(z-z0)*R('5.7')>R('.5')):return 0
    if top: # cap including e=0. Keep the fast exponentials as independent intervals.
        Y=[q,z]
        h=e.upper()
        t=h*(b-h.log())
        f=R(0).union(h*(t-b).exp())
        g=R(0).union(((1-1/h)/2).exp())
        def calc(q,z):
            x,y=q+z+1,q+2
            w=v-(q-q0)*R('2.6')-(z-z0)*R('5.7')
            F=detfun(-1,x,y,e,a,s,t,fast=f)
            L=detfun(1,x,y,e,a,u,w,fast=g)
            return F,L,F+L*theta
    else:
        if not e>0:return 0
        Y=X
        def calc(q,z,e):return pair(q,z,e,K)
    m=[t.mid() for t in Y]
    r=[(s-u).abs_upper() for s,u in zip(Y,m)]
    D=calc(*Jet.variables(Y))
    B=calc(*Jet.variables(m))
    for j in (2,0,1):
        H=D[j].H
        b0=B[j]
        upper=b0.v
        for k,h in enumerate(r):
            upper+=abs(b0.g[k,0])*h
            if not H[k,k]<0:
                upper+=abs(H[k,k])*h*h/2
            for i in range(k):
                upper+=abs(H[i,k])*h*r[i]
        if upper<0:return 3+j
    if not top and abs(q-q0)<R('.001') and abs(z-z0)<R('.001') and abs(e-e0)<R('.0005'):
        if hess([s.union(u) for s,u in zip(Y,K[:3])],K):return 6
    return 0

def cover(z0,start=0,end=99,verbose=True):
    K=center(z0)
    stats=[0]*9
    def branch(Y,top=False,depth=0):
        X=[l.union(r) for l,r in Y]
        q,z,e=X
        stats[0]+=1
        if stats[0]%20000==0 and verbose:print("progress",stats,*[float(t.mid()) for t in X],flush=True)
        if R('2.30')*e+R('.19')*(1-e+q*e)-R('.065')*((1-e)*q+e*z)-R('.06')*(1-e)*z<0:
            stats[7]+=1
            return
        i=pointwise(q,z,e,K)
        if not i and q<R('.65') and z<R('.65') and q.rad()<R('.06') and z.rad()<R('.06'):
            i=taylor(X,K,top)
        if i:
            stats[i]+=1
            return
        if depth>70:
            raise RuntimeError(str(X))
        j=max(range(2 if top else 3),key=lambda j:float(Y[j][1]-Y[j][0])*([1,1,3+8/(1+float(e.mid())*250)][j]))
        l,r=Y[j]
        m=((l+r)/2).mid()
        assert l<m<r
        for sub in [(l,m),(m,r)]:branch(Y[:j]+[sub]+Y[j+1:],top,depth+1)
    edges=[R(0)]+[R(1)/2**i for i in range(21,3,-1)]+[R(1)/13,R(1)/7]
    for j,(l,r) in enumerate(zip(edges,edges[1:])):
        if start<=j<end:
            m=R(3) if j==19 else R(8)
            branch([(R(0),m),(R(0),m),(l,r)],j==0)
            if verbose:print('shell',j,float(r),stats,flush=True)
    print('PASS shells',start,min(end,len(edges)-1),stats)

if __name__=='__main__':
    import sys
    K=root_ball()
    ctx.prec=112
    cover(K,*[int(t) for t in sys.argv[1:]])
