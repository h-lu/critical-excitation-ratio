"""Exact contact and global norm bounds using Taylor and Bernstein enclosures."""
from base import *
from math import comb,factorial
from functools import lru_cache

def sub(A,rows,cols):
    return Mat([[A[i,j] for j in cols] for i in rows])

def wedge(A,k):
    indices=list(combinations(range(4),k))
    return Mat([[sub(A,x,y).det() for y in indices] for x in indices])

def right(A):
    q=range(1,4)
    assert abs(sub(A,q,q).det())>0
    return col([R(1)]+sub(A,q,q).solve(-sub(A,q,[0])).entries())

def metric(z,verbose=False):
    X=[]; Y=[]
    for s,t in [(z[4],z[5]),(z[6],z[7])]:
        A=eye(4)+cycle(z,s,t)
        x=right(A)
        x=x/(x.transpose()*x)[0,0].sqrt()
        y=right(A.transpose()).transpose()
        assert abs((y*x)[0,0])>0
        y=y/(y*x)[0,0]
        X.append(x); Y.append(y)
    f=(Y[0]*X[1])[0,0]
    g=(Y[1]*X[0])[0,0]
    assert 0<f*g<1
    A=Mat([x.entries() for x in X]).transpose()
    Z=Mat([[R('.144'),-R('.462')],[-R('4.112'),-R('4.362')]])
    assert abs(sub(A,[2,3],[0,1]).det())>0
    V=(-Z*sub(A,[0,1],[0,1]))*sub(A,[2,3],[0,1]).inv()
    C=Mat([Y[0].entries(), ((Y[1]-Y[0]*g)*(f/g/(1-f*g)).sqrt()).entries()]+
          [x+y for x,y in zip(Z.tolist(),V.tolist())])
    assert abs(C.det())>0
    if verbose:
        printv('cross products',[f,g,f*g],11)
        for row in C.tolist(): printv('C',row,11)
    return C

def rotation_terms(k):
    # wedge of diag(1, r*rotation, f)
    indices=list(combinations(range(4),k))
    n=len(indices)
    blocks={}
    for i,q in enumerate(indices):
        r=int(1 in q)+int(2 in q)
        f=int(3 in q)
        if r!=1:
            blocks.setdefault((r,f,0),Mat(n,n))[i,i]=1
        else:
            blocks.setdefault((1,f,1),Mat(n,n))[i,i]=1
            j=indices.index(tuple(3-v if v in (1,2) else v for v in q))
            blocks.setdefault((1,f,-1),Mat(n,n))[i,j]=1 if 1 in q else -1
    return blocks

def times(x,y):
    r,f,i=x
    v,p,j=y
    if i==0 or j==0:
        return [((r+v,f+p,i+j),R(1))]
    if i==j:
        return [((r+v,f+p,0),R(1)/2),((r+v,f+p,2),R(i)/2)]
    return [((r+v,f+p,-2),R(1)/2)]

def tables(z,C):
    N,_=shifted(z)
    co={}
    for k in range(1,5):
        degree=k*(4-k)
        idx=range(degree+1)
        svals=[R(i) for i in idx]
        inverse=Mat([[s**j if j else R(1) for j in idx] for s in svals]).inv()
        A=[wedge(C*off(N,x),k) for x in svals]
        P=[sum((a*inverse[i,j] for j,a in enumerate(A)),Mat(comb(4,k),comb(4,k))) for i in idx]
        B=wedge(C.inv(),k)
        vec={t:Mat([(p*M*B).entries() for p in P]) for t,M in rotation_terms(k).items()}
        for x,p in vec.items():
            for y,q in vec.items():
                a=p*q.transpose()
                for v,f in times(x,y):
                    for i in idx:
                        for j in idx:
                            key=(k,i+j),v
                            co[key]=co.get(key,R(0))+a[i,j]*f
    ss=sorted({key[0] for key in co})
    tt=sorted({key[1] for key in co})
    H=Mat([[(-1)**s[0]*co.get((s,t),0) for t in tt] for s in ss])
    F=Mat([[co.get((s,t),0) if s[0]==1 else 0 for t in tt] for s in ss])
    return ss,tt,F,H

def test(price,boxlist,C,z,tab,contacts,verbose=True,order=10):
    u,w,h=z[:3]
    beta=1/h-1
    ss,tt,F,H=tab
    m=len(ss); n=len(tt)
    ds=Mat(m,m)
    dt=Mat(n,n)
    for i,(k,j) in enumerate(ss):
        ds[i,i]=-2*k*price
        if j: ds[ss.index((k,j-1)),i]=j
    for i,(r,f,q) in enumerate(tt):
        dt[i,i]=-r*u-f*beta
        if q: dt[i,tt.index((r,f,-q))]=-q*w
    def sv(s):
        v=(-2*price*s).exp()
        return Mat([[(s**j if j else R(1))*v**k for k,j in ss]])
    def tv(t):
        if t is None:
            vals=[]
            for r,f,q in tt:
                ub=(-(u*r+beta*f)*80).exp()
                vals.append(R(1) if r==f==0 else R(0,ub.upper()))
            return col(vals)
        a=(-u*t).exp()
        b=(-beta*t).exp()
        e={0:R(1)}
        for j in (1,2):
            e[-j],e[j]=(w*t*j).sin_cos()
        return col([(a**r if r else R(1))*(b**f if f else R(1))*e[q] for r,f,q in tt])
    if price==z[3] or contacts:
        for s,t in [(R('1.2'),R('.079')),(R('1.9'),R('6.2'))]:
            M=C*cycle(z,s,t)*C.inv()
            assert (sv(s)*F*tv(t))[0,0].overlaps(sum(v*v for v in M.entries()))
            assert (1+(sv(s)*H*tv(t))[0,0].mid()-(eye(4)-M.transpose()*M).det()).abs_upper()<R('1e-22')
    # For s>=10 each term s^j exp(-2 k price s) decreases.
    tail=sum(sum(abs(v) for v in row)*x for x,row in zip(sv(R(10)).entries(),F.tolist()))
    assert tail<R('.00013')
    printv('s>=10 Frobenius square bound',[tail],8)
    coef=Mat([[R(comb(i,j))/comb(order,j) if j<=i else R(0) for j in range(order+1)] for i in range(order+1)])
    def build(l,r,v,D):
        # v(x) column, v'=Dv. Remainder is included in the order-th coefficient.
        delta=(r-l)
        q=v(l)
        X=[q.entries()]
        for j in range(1,order):
            q=(D*q)*(delta/j)
            X.append(q.entries())
        power=DsK if D is Ds else DtK
        X.append((power*v(l.union(r))*(delta**order)).entries())
        return coef*Mat(X)
    Ds=ds.transpose()
    Dt=dt
    DsK=Ds**order/factorial(order)
    DtK=Dt**order/factorial(order)
    @lru_cache(None)
    def SB(l,r):
        return build(R(l),R(r),lambda x:sv(x).transpose(),Ds)
    @lru_cache(None)
    def TB(l,r):
        if r is None: return tv(None)
        return build(R(l),R(r),tv,Dt).transpose()
    # Use integers as cache keys. The grid unit is 1e-9.
    def bounds(l,r,d,v):
        A=SB(Fraction(l),Fraction(r))
        B=TB(Fraction(d),None if v is None else Fraction(v))
        return A,B
    def Fraction(x):
        return str(x//10**9)+'.'+str(x%10**9).zfill(9)
    Hss=ds*ds*H
    Hst=ds*H*dt
    Htt=H*dt*dt
    def pos(M):return all(x>0 for x in M.entries())
    for s,t in contacts:
        printv('contact Hessian, ss st tt',[(sv(s)*q*tv(t))[0,0] for q in (Hss,Hst,Htt)],10)
    stats=[0,0,0]
    def prove(l,r,d,v):
        stats[0]+=1
        A,B=bounds(l,r,d,v)
        ok=all(x<2 for x in (A*F*B).entries())
        if ok and all(x>-1 for x in (A*H*B).entries()):
            stats[1]+=1
            return
        if ok and v is not None:
            for s,t in contacts:
                if abs(R(Fraction(l))-s)>R('.4') or abs(R(Fraction(d))-t)>R('.6'):continue
                ll=min(l,int(float(s)*1e9)-10); rr=max(r,int(float(s)*1e9)+10)
                dd=min(d,int(float(t)*1e9)-10); vv=max(v,int(float(t)*1e9)+10)
                assert R(Fraction(ll))<s<R(Fraction(rr)) and R(Fraction(dd))<t<R(Fraction(vv))
                AA,BB=bounds(ll,rr,dd,vv)
                p=min(x.lower() for x in (AA*Hss*BB).entries())
                q=min(x.lower() for x in (AA*Htt*BB).entries())
                g=max(abs(x).upper() for x in (AA*Hst*BB).entries())
                if p>0 and p*q>g*g:
                    stats[2]+=1
                    return
        if r-l<10 or (v is not None and v-d<10):
            raise RuntimeError((l,r,d,v,ok))
        if v is None or (r-l)>(v-d)*(10 if d<250000000 else 1):
            m=(l+r)//2
            prove(l,m,d,v);prove(m,r,d,v)
        else:
            m=(d+v)//2
            prove(l,r,d,m);prove(l,r,m,v)
    tg=[60000000,85000000,120000000,180000000,300000000,500000000,1000000000,3000000000,
        5000000000,7000000000,10000000000,20000000000,40000000000,80000000000,None]
    for d,v in zip(tg,tg[1:]):
        for l,r in boxlist:
            prove(l,r,d,v)
        if verbose:print('through',None if v is None else v/1e9,stats,flush=True)
    print('PASS nodes, direct leaves, contact leaves',stats)
    return stats

if __name__=='__main__':
    z=root_ball()
    ctx.prec=122
    C=metric(z,True)
    tab=tables(z,C)
    test(z[3],[(800000000,10000000000)],C,z,tab,[(z[4],z[5]),(z[6],z[7])])
    test(R('1.5'),[(650000000,800000000)],C,z,tab,[])
