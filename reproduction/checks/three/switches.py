"""Elementary constants for the exclusion of short arcs on extremals."""
from base import *

def cnorm(m):
    return sum(x*x for x in m).sqrt()

def check(z):
    x,y,e,a=z[:4]
    w=(x-y*y/4).sqrt()
    d=y/2-1
    b=1/e-1
    A=Mat([[x.sqrt(),y/(2*x.sqrt()),0],[0,w/x.sqrt(),0],[0,0,1/R('1.78')]])
    N=A*N_off(x,y,e)*A.inv()
    for row in N.tolist():printv("N",row,8)
    L=Mat([row[:2] for row in N.tolist()[:2]])
    H=Mat([[-d,w],[-w,-d]])
    assert a>R('.814') and a<R('.815')
    assert w>R('.507') and w<R('.509') and d>R('.054') and d<R('.055') and b>747 and b<748
    assert cnorm((L-H+eye(2)).entries())<R('.006')
    assert cnorm([N[j,2] for j in range(2)])<R('1.8')
    assert cnorm([N[2,j] for j in range(2)])<R('1.8')
    assert 0<N[2,2]<R('2.2')
    assert all(sum(abs(t) for t in row)<3 for row in ((N+N.transpose())/2).tolist())
    Q=eye(3)+N*R('.4')+N*N*R('.08')
    assert cnorm([Q[i,j] for i in range(2) for j in range(2)])<1
    assert R('.8')<cnorm([Q[j,2] for j in range(2)])<1
    assert R('.8')<cnorm([Q[2,j] for j in range(2)])<1
    assert abs(Q[2,2])<2
    t=R('4.6')
    S,C=(w*t).sin_cos()
    f=((d-b)*t).exp()
    lower=(-(d*t).exp()-C-d*S/w)/(-C+(b-d)*S/w+f)
    upper=(d*d+w*w)/((b-d)**2+w*w)
    printv("fast product interval endpoints",[lower,upper],10)
    assert -C+(b-d)*S/w+f>0
    assert lower>R('-.00065') and upper<R('.0000005')
    q=hull('-.00065','.0000005')
    assert abs((d+(b-d)*q)/w)<R('.86')
    assert (1+R('.00065'))**2+R('.86')**2<R('1.32')**2
    assert R('.02')+R.pi()/(2*w)<R('3.2')
    assert (-b*R('.02')).exp()<R('4e-7')
    assert (d*R('3.2')).exp()<R('1.2') and R('1.2').exp()<R('3.33')
    assert (-d*R.pi()/w).exp()>R('.71')
    assert ((b-d)*R('.008')).exp()<500
    NN=N*N/2
    for i in range(1100):
        s=hull(i,i+1)/1000
        M=(eye(3)+N*s+NN*(s*s))*(-a*s).exp()
        if i<210:
            assert cnorm([M[2,j].abs_upper() for j in range(2)])<R('.42') and abs(M[2,2])<2
        else:
            U=Mat([row[:2] for row in M.tolist()[:2]])
            V=eye(2)*R('.70')**2-U.transpose()*U
            assert V[0,0]>0 and V.det()>0
            assert cnorm([M[j,2].abs_upper() for j in range(2)])<2
    print("PASS rotation tests, switching constants and 1100 off-time strips")
if __name__=='__main__':
    z=root_ball()
    ctx.prec=112
    check(z)
