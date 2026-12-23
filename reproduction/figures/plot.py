"""Regenerate the two analytic curves in the frequency comparison.
Only the illustration uses floating point. No proof reads these values.
"""
from math import log, log1p
from pathlib import Path


def inner(u):
    if not u:
        return 2.
    if u == 1:
        return 2 * log(2)
    return (1 + 1/u)*log1p(u) + (1 - 1/u)*log1p(-u)


def outer(x):
    t = 1/x
    if x == 1:
        return 2 * log(2)
    return (1+t)*log1p(t) + (1-t)*log1p(-t)


def curve(style, values):
    points = "\n".join(f"({x:.7f},{y:.7f})" for x,y in values)
    return "\\draw[" + style + ",line width=1pt] plot coordinates {\n" + points + "\n};\n"


if __name__ == "__main__":
    g = [(j/100)**2 for j in range(101)]
    data = curve("lagoon", ((1-t,inner(1-t)) for t in reversed(g)))
    data += curve("rust,densely dashed", ((1+2*t,outer(1+2*t)) for t in g))
    Path(__file__).with_name("curves.tex").write_text(data, encoding="ascii")
