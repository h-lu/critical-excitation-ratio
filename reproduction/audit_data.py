"""Validate the exact input structure and optionally export all finite witnesses.

No library dependencies. This is a format check. The proof inequalities and
the refinements of the trees are checked by reproduce.py.
"""
import argparse
from base64 import b64decode
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import zlib

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / "checks" / "four"
BASIS = [27, 0, 39, 129, 193, 225, 28, 32, 351, 99, 291, 102, 100, 289, 104, 230]
TREES = {"cone": [0], "bounded": [0, 3, 6, 10], "fast": [0, 8, 16, 24, 40, 80, 160]}


def read(name, **kwargs):
    data = (INPUT / name).read_bytes()
    print(name, sha256(data).hexdigest())
    return json.loads(data, **kwargs)


def save(directory, name, rows):
    if directory is not None:
        with (directory/name).open("w", encoding="ascii", newline="\n") as out:
            for row in rows:
                print(*row, sep="\t", file=out)


def directions(directory):
    a, rows, terms = read("tail.json", parse_float=Q, parse_int=Q)
    assert a == Q(34, 25) and len(rows) == 63 and len(terms) == 255
    assert rows[0] == [1, 0, 0, 0, 0]
    assert all(len(r) == 5 and r[0] == 1 and r[4] == 0 for r in rows)
    save(directory, "directions.tsv", ((j, *r) for j, r in enumerate(rows)))

    def index(i):
        assert i.denominator == 1 and 0 <= i < 63

    lengths = Counter()
    for rule, weight in terms:
        assert weight > 0
        lengths[len(rule)] += 1
        index(rule[0])
        if len(rule) != 1:
            _, x, h, t, j, sign = rule
            assert x >= 0 and h > 0 and t >= 0 and abs(sign) == 1
            index(j)
    assert lengths == {1: 59, 6: 196}
    save(directory, "rules.tsv", ((j, c, *r) for j, (r, c) in enumerate(terms)))
    print("D: 63 directions,", lengths[1], "local and", lengths[6], "transport rules.")


def partitions(directory):
    trees = read("partition.json")
    assert set(trees) == {f"{k}-{lo}" for k in TREES for lo in TREES[k]}
    nodes = leaves = 0
    for kind, starts in TREES.items():
        for lo in starts:
            name = f"{kind}-{lo}"
            decoder = zlib.decompressobj()
            data = decoder.decompress(b64decode(trees[name], validate=True))
            assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
            pending = [0]
            tests = Counter()
            for code in data:
                depth = pending.pop()
                if 32 <= code <= 35:
                    pending.extend([depth+1, depth+1])
                else:
                    assert 1 <= code <= (16 if kind == "bounded" else 10)
                    tests[code] += 1
            assert not pending and 2*sum(tests.values()) == len(data)+1
            if directory is not None:
                (directory/(name+".bin")).write_bytes(data)
                save(directory, name+".tsv",
                     ((i, "split", b-32) if b >= 32 else (i, "test", b)
                      for i, b in enumerate(data)))
            print(name, len(data), sum(tests.values()), "tests", dict(sorted(tests.items())))
            nodes += len(data)
            leaves += sum(tests.values())
    assert (nodes, leaves) == (541990, 271001)
    print("G: 12 complete preorder streams,", nodes, "nodes and", leaves, "original leaves.")


def multipliers(directory):
    d = read("support.json")
    assert set(d) == {"basis", "point", "arcs"} and d["basis"] == BASIS
    assert len(d["point"]) == 10 and len(d["arcs"]) == 2
    save(directory, "basis.tsv", enumerate(BASIS))
    words = set(BASIS)

    def check(rows, eq, end):
        for i, value in rows:
            assert type(i) is int and 0 <= i < end and type(value) is str
            c = Q(value)
            assert i >= eq or c >= 0
            if i < 2016:
                words.add(i % 1008)
            elif end == 6069 and i < 6060:
                inner = (i-2016) % 2022
                if inner < 2016:
                    words.add(inner % 1008)

    point, arcs = [], []
    for j, rows in enumerate(d["point"]):
        check(rows, 2020, 2022)
        point.extend((j, i, x) for i, x in rows)
    for b, band in enumerate(d["arcs"]):
        assert len(band) == 3
        for j, third in enumerate(band):
            assert len(third) == 4
            for r, rows in enumerate(third):
                check(rows, 6066, 6069)
                arcs.extend((b, j, r, i, x) for i, x in rows)
    assert len(point) == 129 and len(arcs) == 541
    assert len(words) == 67 and all(0 <= i < 567 for i in words)
    save(directory, "point.tsv", point)
    save(directory, "arcs.tsv", arcs)
    # Check the example and all basis indices as typeset in J.1.
    tex = (ROOT / "sections" / "switch4.tex").read_text(encoding="utf-8")
    assert "("+",".join(map(str, BASIS))+")." in tex
    example = d["point"][0]
    assert "$"+",".join(str(i) for i, _ in example)+"$" in tex
    scaled = [Q(c)*10**14 for _, c in example]
    assert all(x.denominator == 1 for x in scaled)
    assert r"10^{-14}("+r",\ ".join(map(str, scaled))+")." in tex
    print("J: typeset basis indices and example weights agree with the data.")
    print("J: basis", BASIS)
    print("10 point lists,", len(point), "entries. 24 arc lists,", len(arcs), "entries.")
    print("Distinct unsigned words used", len(words), "of which in 567..1007:",
          sum(i >= 567 for i in words))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export", type=Path, help="new directory for exact TSV and tree files")
    dest = p.parse_args().export
    if dest is not None:
        dest.mkdir()
    directions(dest)
    partitions(dest)
    multipliers(dest)
    print("PASS input decoding. Use reproduce.py for the mathematical checks.")
