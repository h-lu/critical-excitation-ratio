"""Verify the repeated-resolvent obstruction. Python 3.10+, integers and Fractions.
The full rank-one coefficient test is reduced to small real determinants.
No floating point operations or matrix library. Use --rebuild to skip the file.
"""
import argparse
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

from math import comb, factorial, ceil, floor
import hashlib

C = Q(1689, 5000)
N = 280
S = 10**44
P_MAX, Q_MAX = 5*S, 3*S//8
MAX_RANK = 10
DIRECT = 35
ENTRY_ERROR = S*S//10**12  # absolute error 10^-12 in matrix units of S^2
RANK_DATA = [(70, 80), (85, 75), (100, 60), (125, 60), (150, 60), (175, 60), (200, 60)]
# (k, 100r, 10t)
DATA = [(4,31,63), (3,65,80), (5,50,90), (3,70,90), (6,22,65),
        (8,22,65), (11,16,65), (12,26,80), (14,13,65), (14,23,83), (8,34,90)]


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def up(n, d):
    return -(-n // d)


@lru_cache(None)
def exp_bounds(t):
    t = Q(t)
    require(0 <= t <= 50, "exponential argument")
    a = b = Q(1)
    for j in range(1, 160):
        a *= t / j
        b += a
    return b, b + a*t/160/(1-t/161)


def rank_row(ir, ix):
    r, x = Q(ir, 100), Q(ix, 10)
    K = (1 + 1/(1-C*r))*exp_bounds(C*r*x)[1]
    T = [sum((i-j)*x**j/factorial(j) for j in range(i))
         for i in range(MAX_RANK+35)]
    weights = [r**j/(factorial(j)*exp_bounds(r)[1]) for j in range(35)]
    V = [sum(z*t for z,t in zip(weights,T[i:])) for i in range(MAX_RANK+1)]
    require(V[0] < K < V[3], "rank truncation")
    return [floor(S*r**i*(v-K)/(K-V[0])) for i,v in enumerate(V[1:],1)]


def constants():
    w = 1+1/(1-C)
    require(Q(1,4)+1/(2*w)<Q(7,10)**2, "boundary shift")
    require(2*w*(Q(152,10)**2+100)<exp_bounds(Q(742,100))[0], "growth")
    require((356**2-392**2//2)**2 < 4*80*Q(392**3,6), "quadratic")
    # F(7) bounds all coefficient tails, Q(5)<=F(7).
    bound = exp_bounds(35)[1]*8**8
    require(200*bound*Q(5,7)**N < Q(1,10**14), "Taylor tail")
    require(10*bound/S < Q(1,10**13), "coefficient errors")
    ranks = [rank_row(*args) for args in RANK_DATA]
    require(all(min(row[2:])>0 for row in ranks), "rank signs")
    require(any(row[0]>0 and row[1]>0 and row[0]*P_MAX>=S*S
                for row in ranks), "p cap")
    require(any(row[0]>0 and row[1]>0 and row[1]*Q_MAX>=S*S
                for row in ranks), "q cap")
    require(ranks[0][0]*5>S and ranks[0][1]*5>7*S, "weighted cap")
    require(ranks[2][0]>0 and 3*ranks[2][1]>8*S, "third rank inequality")
    return ranks


def row_series(k, ir, it, numerator, denominator):
    """Return round-downs by 1/S of Taylor coefficients on each diagonal.
    In the auxiliary variable u=z/100 use factorial coefficients.  For
    D(u)=numerator*(1-ir*u)^k+denominator*exp(10*it*u), inv[j] is
    D(0)^(j+1) times the jth derivative of 1/D(u) at zero.
    """
    step = numerator + denominator
    d = [(numerator*(-ir)**i*comb(k,i)*factorial(i)
          + denominator*(it*10)**i)*step**(i-1) for i in range(1,N)]
    inv = [1]
    for j in range(1,N):
        inv.append(-sum(comb(j,i)*d[i-1]*inv[j-i] for i in range(1,j+1)))
    divisors = [100*step*(100*step)**i*factorial(i) for i in range(N)]
    # For each next diagonal multiply by 1-r*z.
    for h in range(2*k-1):
        coef = [ir*numerator*a*S//b for a,b in zip(inv,divisors)]
        if h>=k:
            for i in range(h-k+1):
                coef[i] -= ir*comb(h-k,i)*(-ir)**i*S//100**(i+1)
        yield coef
        inv = [1]+[inv[i]-ir*step*i*inv[i-1] for i in range(1,N)]


def data_matrix(k, ir, it):
    r, t = Q(ir,100), Q(it,10)
    L = Q(ceil(10**5*exp_bounds(C*t)[1]), 10**5)
    gap = (1-r/5)**k-exp_bounds(t/5)[1]/L
    require(gap>0 and r*(1+r/5)**(2*k-2)*(1+1/gap)<200, "Cauchy disk")
    fact = factorial(N)
    weights = [fact//factorial(j) for j in range(N+1)]
    rows = []
    for h,c in enumerate(row_series(k, ir, it, L.numerator, L.denominator)):
        # [z^j] g(z) times [y^(j+1)](exp(y)*Q(y)).
        values=[]
        for i in range(N+1):
            a=max(0,i-1)
            b=max(0,1-i)
            v=sum(x*y for x,y in zip(c[a:],weights[b:]))
            values.append(v//(fact*5**i))
        if h==k-1:
            values[0]+=S
        rows.append(values)
    mat=[]
    for i in range(DIRECT+1):
        mat.append([[rows[k-1+j-h][i] for j in range(k)] for h in range(k)])
    tail=[max(abs(row[i]) for row in rows) for i in range(DIRECT+1,N+1)]
    print("k r t L",k,r,t,L,"Taylor PASS")
    return mat,tail


def initial_bounds(ranks, p0,p1,q0,q1):
    """Return outward rounded upper bounds for 5^i [y^i] Q(y), scaled by S."""
    cap=[None]*(MAX_RANK+1)
    for row in ranks:
        left=S*S-row[0]*(p0 if row[0]>=0 else p1)-row[1]*(q0 if row[1]>=0 else q1)
        if left<0:
            return None
        for i in range(3,MAX_RANK+1):
            z=up(left*5**i,row[i-1])
            cap[i]=z if cap[i] is None else min(cap[i],z)
    a=[S,5*p1,25*q1]
    d=min(S//8,2*q1)
    add=0
    for i in range(3,N+1):
        add=up(5*d*add*S+125*d*d*a[-3],S*S)
        w=up(5*p1*a[-1]+50*q1*a[-2]+add*S,i*S)
        a.append(min(w,cap[i]) if i<=MAX_RANK else w)
    return a


def multiply(a,b):
    cols=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def neg_and_adj(A):
    """Faddeev-LeVerrier. Return |det A| and a signed adjugate if det A<0."""
    k=len(A)
    B=[[int(i==j) for j in range(k)] for i in range(k)]
    for h in range(1,k+1):
        X=multiply(A,B)
        tr=sum(X[i][i] for i in range(k))
        require(tr%h==0,"Newton identity")
        if h==k:
            d=(-1)**(k+1)*(tr//h)
            if d>=0:
                return None
            require(all(X[i][j]==(tr//h if i==j else 0)
                        for i in range(k) for j in range(k)),"adjugate check")
            return -d,B
        for i in range(k):
            X[i][i]-=tr//h
        B=X


def negative(data,upper,p0,q0,side=None):
    mats,tail=data
    k=len(mats[0])
    low=[S,5*p0,25*q0]
    middle=upper[:DIRECT+1]
    width=middle.copy()
    for i,x in enumerate(low):
        middle[i]+=x
        width[i]-=x
    # A is twice the central matrix in units of S^2.
    A=[[sum(z*M[i][j] for z,M in zip(middle,mats)) for j in range(k)] for i in range(k)]
    result=neg_and_adj(A)
    if result is None:
        return None
    det,B=result
    err=2*(ENTRY_ERROR+sum(u*v for u,v in zip(upper[DIRECT+1:],tail)))
    for left in ([True,False] if side is None else [side=="L"]):
        rows=[k*err*sum(map(abs,row)) for row in B] if left else [
              err*sum(abs(z) for row in B for z in row)]*k
        for w,T in zip(width,mats):
            if not w:
                continue
            P=multiply(B,T) if left else multiply(T,B)
            for i,row in enumerate(P):
                rows[i]+=w*sum(map(abs,row))
            if max(rows)>=det:
                break
        if max(rows)<det:
            return ('L' if left else 'R', up(max(rows)*10**8,det))
    return None


def cover(ranks,tests,rebuild):
    # The file chooses boxes and proposed witnesses. Each inequality, including
    # both child boxes on every split, is still checked from scratch.
    proposed=None
    if not rebuild:
        lines=(Path(__file__).resolve().parents[1]/"certificates"/"tree.txt").read_text().splitlines()
        proposed=dict(z.split(":") for z in lines)
        require(len(proposed)==len(lines),"duplicate leaf")
    count=Counter()
    tree=[]
    max_ratio=0
    def split(p0,p1,q0,q1,word):
        nonlocal max_ratio
        hint=None if proposed is None else proposed.get(word)
        key=None
        if rebuild or hint is not None:
            if 50*(19*p1+196*q1)<329*S:
                key="growth"
            else:
                upper=initial_bounds(ranks,p0,p1,q0,q1)
                if upper is None:
                    key="rank"
                else:
                    indices=range(len(tests)) if rebuild else [int(hint[:-1])-1]
                    for j in indices:
                        require(0<=j<len(tests),"index")
                        found=negative(tests[j],upper,p0,q0,None if rebuild else hint[-1])
                        if found is not None:
                            side,bound=found
                            key=str(j+1)+side
                            max_ratio=max(max_ratio,bound)
                            break
            require(rebuild or key==hint,("invalid witness",word,hint))
        if key is not None:
            count[key]+=1
            tree.append(word+":"+key)
            return
        require(len(word)<22,("open box",p0,p1,q0,q1))
        if p1-p0>8*(q1-q0):
            mid=(p0+p1)//2
            split(p0,mid,q0,q1,word+'0')
            split(mid,p1,q0,q1,word+'1')
        else:
            mid=(q0+q1)//2
            split(p0,p1,q0,mid,word+'0')
            split(p0,p1,mid,q1,word+'1')
    split(0,P_MAX,0,Q_MAX,"")
    require(rebuild or tree==lines, "noncanonical certificate")
    print("terminal counts",sorted(count.items()))
    print("leaves",len(tree),"depth",max(z.index(':') for z in tree))
    print("maximum norm upper times 10^-8",max_ratio)
    print("tree SHA256",hashlib.sha256('\n'.join(tree).encode('ascii')).hexdigest())
    print("all dimensions n>=8 PASS at c =",C)
    return tree


def main(rebuild=False):
    ranks=constants()
    print("rank constraints and analytic errors PASS")
    print("first rank coefficients times 10^-6", *(x*10**6//S for x in ranks[0][:3]))
    tests=[data_matrix(*args) for args in DATA]
    return cover(ranks,tests,rebuild)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--tree", action="store_true")
    parser.add_argument("--rebuild",action="store_true")
    args=parser.parse_args()
    leaves=main(args.rebuild)
    if args.tree:
        print(*leaves, sep="\n")
