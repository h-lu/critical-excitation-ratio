"""Second verification of the repeated-resolvent certificate (python-flint).
Read only the bisection paths and the proposed test and side on each leaf.
Rebuild the analytic coefficients directly at z/5 by Arb power series.
"""
from fractions import Fraction
from math import factorial
from pathlib import Path
from flint import arb, arb_mat, arb_series, ctx

ctx.prec = 768
ctx.cap = 281
A = arb
c = A(1689)/5000
N = 280
tests = [
    (4,".31","6.3"), (3,".65","8"), (5,".5","9"), (3,".7","9"),
    (6,".22","6.5"), (8,".22","6.5"), (11,".16","6.5"), (12,".26","8"),
    (14,".13","6.5"), (14,".23","8.3"), (8,".34","9")
]
Ls = {"6.3": A("8.39923"), "8": A("14.91549"), "9": A("20.90943"),
      "6.5": A("8.98629"), "8.3": A("16.50627")}


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def rank(r, x):
    K=(1+1/(1-c*r))*(c*r*x).exp()
    vals=[]
    for i in range(11):
        V=sum(r**j/factorial(j)*sum((i+j-h)*x**h/factorial(h)
              for h in range(i+j)) for j in range(35))*(-r).exp()
        vals.append(r**i*(V-K))
    check(vals[0]<0 and min(vals[3:])>0,"rank signs")
    return [u/(-vals[0]) for u in vals[1:]]


def make_test(h, r, t):
    r=A(r)
    L=Ls[t]
    t=A(t)
    check(L>(c*t).exp(),"L")
    b=(1-r/5)**h-(A(t)/5).exp()/L
    check(b>0 and r*(1+r/5)**(2*h-2)*(1+1/b)<200,"Cauchy")
    z=arb_series([0,1])
    u=1-z*r/5
    vec=[]
    for l in range(2*h-1):
        g=r*u**l/(u**h+(z*t/5).exp()/L)
        if l>=h:
            g-=r*u**(l-h)
        # Reversed multiplication by exp(5z) computes the whole convolution.
        w=arb_series([g[i]/5 for i in reversed(range(N))]+[0])*(5*z).exp()
        check(w.prec>=N+1,"series length")
        vec.append([w[N-i]+int(l==h-1 and not i) for i in range(N+1)])
    return [arb_mat([[vec[h-1+j-i][l] for j in range(h)] for i in range(h)])
            for l in range(N+1)]


def bounds(word):
    a,b,s,t=0,Fraction(5),0,Fraction(3,8)
    for code in word:
        check(code in "01","leaf syntax")
        if b-a>8*(t-s):
            if code=="0":
                b=(a+b)/2
            else:
                a=(a+b)/2
        else:
            if code=="0":
                t=(s+t)/2
            else:
                s=(s+t)/2
    return [A(x.numerator)/x.denominator for x in (a,b,s,t)]


def caps(box,rankrows):
    p0,p,q0,q=box
    m=[]
    for row in rankrows:
        a,b=row[:2]
        check((a<0 or a>0) and (b<0 or b>0),"sign separation")
        m.append(1-a*(p0 if a>0 else p)-b*(q0 if b>0 else q))
    if any(v<0 for v in m):
        return None
    hi=[A(1),p,q]
    d=min(A(1)/8,2*q)
    # All coefficients here are in the original, unscaled power series Q.
    extra=A(0)
    for k in range(3,N+1):
        extra=d*extra+d*d*hi[k-3]
        a=(p*hi[k-1]+2*q*hi[k-2]+extra)/k
        if k<=10:
            a=min([a.upper()]+[(slack/row[k-1]).upper() for row,slack in zip(rankrows,m)])
        hi.append(a.upper())
    return hi


def norm_on_box(coef,box,hi,side):
    lo=[A(1),box[0],box[2]]+[A(0)]*(N-2)
    size=coef[0].nrows()
    W=arb_mat(size,size)
    for i,mat in enumerate(coef):
        W+=mat*((hi[i]+lo[i])*5**i/2)
    check(W.det()<0,"determinant")
    inverse=W.inv()
    # Recompute all transformed coefficients, including indices 36 through 280.
    rows=[A(0) for _ in range(size)]
    for i,mat in enumerate(coef):
        width=(hi[i]-lo[i])*5**i/2
        B=mat*inverse if side=="R" else inverse*mat
        for j in range(size):
            rows[j]+=width*sum(abs(B[j,k]) for k in range(size))
    correction=A("1e-14")*size*sum(abs(x) for x in inverse.entries())
    return max(x.upper() for x in rows)+correction


def main():
    factors=[("0.7","8"),("0.85","7.5"),("1","6"),("1.25","6"),("1.5","6"),("1.75","6"),("2","6")]
    ranks=[rank(A(u),A(v)) for u,v in factors]
    check(ranks[0][0]>A(1)/5 and ranks[0][1]>A(7)/5 and ranks[2][0]>0 and ranks[2][1]>A(8)/3,"initial rectangle")
    B0=8**8*A(35).exp()
    check(200*B0*(A(5)/7)**N<A("1e-14"),"tail")
    a=1+1/(1-c)
    check((A(1)/4+1/(2*a)).sqrt()<A("0.7") and
          2*a*(A("15.2")**2+100)<A("7.42").exp(),"growth")
    check((356**2-392**2//2)**2*6<320*392**3,"growth quadratic")
    mats=[make_test(*test) for test in tests]
    lines=(Path(__file__).resolve().parents[1]/"certificates"/"tree.txt").read_text().splitlines()
    leaves=[tuple(s.split(":")) for s in lines]
    paths=[p for p,_ in leaves]
    check(len(set(paths))==len(paths) and sum(Fraction(1,2**len(p)) for p in paths)==1,
          "Kraft sum")
    check(all(p==q or not p.startswith(q) for p in paths for q in paths),"prefix")
    print(len(leaves),"leaves, prefix and Kraft equality PASS")
    maximum=A(0)
    count=0
    for path,key in leaves:
        box=bounds(path)
        if key=="growth":
            check(19*box[1]+196*box[3]<A(329)/50,path)
        elif key=="rank":
            check(caps(box,ranks) is None,path)
        else:
            hi=caps(box,ranks)
            check(hi is not None and key[-1] in "LR" and 1<=int(key[:-1])<=len(mats),path)
            value=norm_on_box(mats[int(key[:-1])-1],box,hi,key[-1])
            check(value<1,path)
            maximum=max(value.upper(),maximum)
            count+=1
    print(count,"negative determinant enclosures PASS")
    print("Arb norm upper times 10^-8", (maximum*10**8).ceil().unique_fmpz())
    print("Direct-series recheck PASS")


if __name__=="__main__":
    main()
