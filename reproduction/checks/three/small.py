"""Cover the shifted real coefficient cone for bounded trace."""
from base import *

def off(s):
    r=s*s/2
    return Mat([[r-s+1,s-2*r,r],[r,1-2*r-s,s+r],[r+s,-2*r-3*s,r+2*s+1]])
def halfspace(a,s=R('2.2'),tau=R('.15')):
    O=off(s)*(-a*s).exp()
    def calc(u,v,w):
        D=matrices(u,v,w)[0]
        A=eye(3)-D*tau
        return A.det()*(2+(O*A.inv()).trace())
    B=[calc(0,0,0)]+[calc(*r)-calc(0,0,0) for r in eye(3).tolist()]
    assert B[0]<R('2.30') and 0<B[1]<R('.19') and B[2]<R('-.065') and B[3]<R('-.060')
    centers = ('2.292026841', '.188497933', '-.066001721', '-.061221980')
    assert all(abs(q-R(t)) < R('1e-8') for q,t in zip(B,centers))
    return B

def matrices(u,v,w):
    return (Mat([[0,1,0],[0,0,1],[-w,-v,-u]]),
            Mat([[-u,-1,0],[0,-u,-1],[w,v,0]]))
def det_interval(U,V,W,a,s,t,sgn):
    D,E=matrices(U,V,W)
    z=(-a*s).exp()
    return 1-sgn*z*(off(s)*(D*t).exp()).trace()+z*z*(off(-s)*(E*t).exp()).trace()-sgn*z**3*(-U*t).exp()

def trytest(U,V,W,a):
    h=U.mid()
    t=(R('1.1')+(1+h).log())/(1+h)
    s=R('2.21')-R('.57')/(1+R('.15')*h)
    if det_interval(U,V,W,a,s,t,-1)<0:return 1
    if V.mid()+W.mid()>8 and det_interval(U,V,W,a,R('1.95'),R('.23'),-1)<0:return 5
    if V.mid()+W.mid()<15 and det_interval(U,V,W,a,R('2.45'),R('4.9'),1)<0:return 2
    if det_interval(U,V,W,a,R('1.85'),t*R('.6'),-1)<0:return 3
    return 0

def cover(z,lo=0,hi=5):
    a=z[3]
    B=halfspace(a)
    printv('affine coefficients',B,10)
    stat=[0]*7
    def branch(Y,depth=0):
        U,V,W=[l.union(r) for l,r in Y]
        stat[0]+=1
        if lo>=9 and R('.52')*V+R('.36')*W<R('6.48')+R('.25')*U:
            stat[6]+=1
            return
        if W>U*V or B[0]+B[1]*U+B[2]*V+B[3]*W<0:
            stat[4]+=1
            return
        if stat[0]%20000==0:print("progress",stat,*(float(t.mid()) for t in (U,V,W)),flush=True)
        i=trytest(U,V,W,a)
        if i:
            stat[i]+=1
            return
        if depth>65:raise RuntimeError(str((U,V,W)))
        j=max(range(3),key=lambda j:float(Y[j][1]-Y[j][0])/(1+float([U,V,W][j].mid())))
        l,r=Y[j]
        m=((l+r)/2).mid()
        assert l<m<r
        for sub in [(l,m),(m,r)]:branch(Y[:j]+[sub]+Y[j+1:],depth+1)
    limits=[]
    for g in B[2:]:
        assert g<0
        limits.append((R(0),(-(B[0]+B[1]*hi)/g).upper()))
    branch([(R(lo),R(hi))]+limits)
    print("PASS",lo,hi,stat,flush=True)

if __name__=="__main__":
    import sys
    z=root_ball()
    ctx.prec=96
    cover(z,*[int(s) for s in sys.argv[1:]])
