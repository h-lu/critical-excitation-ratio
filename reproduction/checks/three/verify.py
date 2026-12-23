"""Run all exhaustive checks. Run with -B, never -O."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions.")
import sys
import flint
from base import ctx, root_ball, R
import switches, blocks, small, large

def run(second=False):
    print("Python",sys.version.split()[0],"python-flint",flint.__version__)
    ctx.prec=320 if second else 240
    z=root_ball(True)
    x,y,e,a=z[:4]
    gamma=a/(1+a)
    assert abs(gamma-R('0.44876910934946921231350066463029'))<R('5e-33')
    assert z[8]>0 and x>y*y/4 and y>2 and 0<e<1
    assert all(w>0 for w in z[4:8])
    assert z[5]/e+e.log()>1
    ctx.prec=160 if second else 112
    switches.check(z)
    blocks.global_check(z)
    ctx.prec=136 if second else 96
    bands=[(0,3),(3,7),(7,9),(9,12),(12,18),(18,22)] if second else [(0,6),(6,9),(9,14),(14,22)]
    for lo,hi in bands:
        small.cover(z,lo,hi)
    ctx.prec=160 if second else 112
    large.hess(large.center(z)[:3],large.center(z),True)
    large.cover(z)
    print("PASS full certificate")
if __name__=='__main__':
    if sys.argv[1:] not in ([],['--second']):
        raise SystemExit('usage: verify.py [--second]')
    run(bool(sys.argv[1:]))
