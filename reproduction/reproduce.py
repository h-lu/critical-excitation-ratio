"""Run every proof computation in separate fresh Python processes, offline.

python3 -B reproduce.py --regenerate --save fresh
--rational restricts to the standard-library certificates for Theorem 1.2.
--regenerate also reconstructs the tree of Appendix C without reading it.
--compare is an optional byte-for-byte regression test on saved transcripts.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / "checks"


def run(script, *args):
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
    proc = subprocess.run([sys.executable, "-B", str(CHECKS / script), *args],
                          cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True)
    if b"PASS" not in proc.stdout:
        raise RuntimeError(f"Missing success marker from {script}")
    return proc.stdout


def verify(target, regenerate, rational):
    if rational:
        print("Python", sys.version.split()[0], "standard library only", flush=True)
        bound_record = ("bound", "bound.py", (), b"0<=v<=1/25 PASS")
    else:
        import flint
        print("Python", sys.version.split()[0], "python-flint", flint.__version__,
              "FLINT", getattr(flint, "__FLINT_VERSION__", "unknown"), flush=True)
        bound_record = ("bound", "bound.py", ("--cross",), b"second Gram recurrence PASS")
    tasks = [
        bound_record,
        ("small_bounds", "small_bounds.py", (), b"PASS rational comparisons"),
        ("support_exact", "support_exact.py", (), b"PASS rational support proof"),
        ("seven", "seven.py", (), b"n=7 PASS"),
        ("resolvent", "resolvent.py", (), b"all dimensions n>=8 PASS"),
    ]
    if not rational:
        tasks += [
            ("identities", "identities.py", (), b"PASS five-coordinate transport"),
            ("cross_resolvent", "cross_resolvent.py", (), b"Direct-series recheck PASS"),
            ("cubic", "three/verify.py", (), b"PASS full certificate"),
            ("cubic2", "three/verify.py", ("--second",), b"PASS full certificate"),
            ("cubic3", "three/crosscheck.py", (), b"PASS auxiliary contact residual checks"),
        ]
    for name, script, args, marker in tasks:
        print("Checking", name, flush=True)
        data = run(script, *args)
        if marker not in data:
            raise RuntimeError(f"Incomplete check for {name}")
        (target / (name + ".txt")).write_bytes(data)
        print(data.decode().strip().splitlines()[-1], flush=True)
        if name == "resolvent" and regenerate:
            data = run("resolvent.py", "--rebuild", "--tree")
            n = data.index(b"\n", data.index(b"all dimensions n>=8 PASS"))
            tree = data[n + 1:]
            if len(tree.splitlines()) != 898 or tree != (ROOT/"certificates"/"tree.txt").read_bytes():
                raise RuntimeError("Mismatch in reconstructed tree")
            print("898 regenerated leaves agree byte for byte.", flush=True)

    if rational:
        print("All rational certificates for Theorem 1.2 completed.", flush=True)
        return

    print("Checking the quartic case including both exhaustive covers.", flush=True)
    text = run("four/replay.py", "--save", str(target / "four")).decode()
    if "PASS full replay including the two entire gain covers." not in text:
        raise RuntimeError("Incomplete quartic verification")
    for line in text.splitlines():
        if line.startswith(("Proposal", "Checking", "PASS full replay")):
            print(line)
    print("All proof computations completed.", flush=True)


def compare(target, rational):
    paths = sorted(p for p in target.rglob("*.txt"))
    if len(paths) != (5 if rational else 21):
        raise RuntimeError("Unexpected number of transcripts")
    different = []
    for p in paths:
        reference = (ROOT/"results"/p.relative_to(target)).read_bytes()
        if rational and p.name == "bound.txt":
            reference = reference.removesuffix(b"second Gram recurrence PASS\n")
        if p.read_bytes() != reference:
            different.append(p.relative_to(target).as_posix())
    if different:
        raise RuntimeError("Proof tests completed but these transcripts differ: "
                           + ", ".join(different))
    print(f"All {len(paths)} transcripts match the reference bytes.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE. Assertions are required.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="new output directory for transcripts")
    parser.add_argument("--regenerate", action="store_true", help="reconstruct tree.txt as well")
    parser.add_argument("--compare", action="store_true", help="compare the transcripts as well")
    parser.add_argument("--rational", action="store_true", help="Theorem 1.2, standard library only")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        target = Path(tmp)
        if args.save:
            target = args.save.resolve()
            target.mkdir(parents=True, exist_ok=False)
        verify(target, args.regenerate, args.rational)
        if args.compare:
            compare(target, args.rational)


if __name__ == "__main__":
    main()
