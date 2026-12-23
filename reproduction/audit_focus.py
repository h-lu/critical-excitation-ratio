"""Additional author checks for Appendices F.2 and J.1--J.3.

Print an actual first-shell tally and 42 individual interval bounds. In J the
same constraint evaluator is used with cubic interpolation at four nodes.
This supplement neither replaces nor changes the tests in reproduce.py.
"""
from collections import Counter
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def shell():
    sys.path.insert(0, str(ROOT/"checks"/"three"))
    import large
    z = large.root_ball()
    large.ctx.prec = 112
    original = large.taylor
    used = Counter()

    def record(X, K, top):
        assert top
        result = original(X, K, top)
        if result:
            q, v, e = X
            q0, v0, _, _, s, b, u, w, _ = K
            h = e.upper()
            t0 = h*(b-h.log())
            assert s > 0 and u > 0 and 0 < h < 1 and t0 > 0
            assert w-(q-q0)*large.R("2.6")-(v-v0)*large.R("5.7") > large.R(".5")
            assert v-q*q/4 > large.R(".02")
            assert ((1-1/h)*t0).exp().overlaps(h*(t0-b).exp())
            used[result] += 1
        return result

    large.taylor = record
    large.cover(z, 0, 1)
    print("F.2 fixed first duration on shell 0, Taylor leaves (first, second, sum)",
          [used[i] for i in (3, 4, 5)])
    assert used == {3: 4, 4: 33, 5: 67}


def quartic():
    sys.path.insert(0, str(ROOT/"checks"/"four"))
    import switches as sw
    sw.ctx.prec = 240  # root isolation prior to the second enumeration
    import resegment as rs
    R, M = sw.R, sw.Mat
    for i in range(1008):
        x, u = sw.word(i)
        y, v = rs.words[i]
        assert u.overlaps(v) and all(a.overlaps(b) for a, b in zip(x.entries(), y.entries()))
    print("J.1 both enumerations agree within enclosures for all 1008 unsigned words.")
    sw.verify_switches()
    # With A of degree <=3, solve for its four Bernstein coefficients from
    # A(0), A(1/3), A(2/3), A(1). Do the same for the right-hand side.
    x = [R(i)/3 for i in range(4)]
    def weights(t):
        return [(1-t)**3, 3*t*(1-t)**2, 3*t*t*(1-t), t**3]
    B = M([weights(t) for t in x])
    assert abs(B.det()) > 0
    inverse = B.inv()
    n = 0
    for i, endpoints in enumerate([("1.358", "1.5", ".8"), ("1.5", "1.7", ".65")]):
        lo, hi, cap = map(R, endpoints)
        for j, group in enumerate(sw.cert["arcs"][i]):
            a, b = cap*j/3, cap*(j+1)/3
            left, right = (-lo*a).exp(), (-lo*b).exp()
            Z = M(7, 17)
            for r, terms in enumerate(group):
                values = []
                for t in x:
                    F = sw.off(sw.N, a+(b-a)*t)
                    A, q = M(4, 4), R(0)
                    for ix, value in terms:
                        w = R(value)
                        assert ix >= 6066 or w >= 0
                        Y, y = sw.off_rows(ix, F, lo, hi, left+(right-left)*t)
                        A += Y*w
                        q += y*w
                    values.append(A.entries()+[q])
                co = inverse*M(values)
                for l in range(4):
                    c = R(comb(3,r)*comb(3,l))/comb(6,r+l)
                    for m in range(17):
                        Z[r+l,m] += co[l,m]*c
            for k, row in enumerate(Z.tolist()):
                error = (abs(row[16]+1)+16*sum(abs(v) for v in row[:16])).upper()
                assert error < R("1e-5")
                print("J.3 band, third, coefficient, residual upper bound", i, j, k, error.str(12))
                n += 1
    assert n == 42


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    if len(sys.argv) == 1:
        for mode in ("shell", "quartic"):
            subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()), mode],
                           cwd=ROOT, check=True)
        print("PASS supplementary F and J checks.")
    elif sys.argv[1:] == ["shell"]:
        shell()
    elif sys.argv[1:] == ["quartic"]:
        quartic()
    else:
        raise SystemExit("usage: python3 -B audit_focus.py")
