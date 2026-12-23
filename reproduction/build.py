"""Build paper.tex offline. All temporary output stays under this directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FLAGS = ["-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
         "-file-line-error"]
ENV = os.environ.copy()
ENV.update(SOURCE_DATE_EPOCH="1797957982", FORCE_SOURCE_DATE="1", TZ="UTC")


def run(cwd, args):
    res = subprocess.run(args, cwd=cwd, env=ENV, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace")
    if res.returncode:
        raise RuntimeError(res.stdout[-4000:])


def make(dist):
    from make_data import prepare
    prepare()
    for name in ("TEXMFVAR", "TEXMFCONFIG", "TEXMFCACHE"):
        ENV[name] = str(dist/"var")
    (dist/"var").mkdir(exist_ok=True)
    # A local format also works with TeX installations without pregenerated formats.
    if not (dist/"pdflatex.fmt").exists():
        run(dist, ["pdftex", "-ini", *FLAGS, "-jobname=pdflatex",
                   "-progname=pdflatex", "*pdflatex.ini"])
    last = None
    for it in range(1, 7):
        run(ROOT, ["pdftex", "-fmt="+str(dist/"pdflatex.fmt"), "-progname=pdflatex",
                   *FLAGS, "-output-directory="+str(dist), "paper.tex"])
        current = [(dist/f"paper.{suffix}").read_bytes() for suffix in ("aux","toc","out")]
        if current == last:
            break
        last = current
    else:
        raise RuntimeError("References did not stabilize")
    log = (dist/"paper.log").read_text(errors="replace")
    warnings = [line for line in log.splitlines()
                if any(key in line for key in ("Warning:", "Overfull", "Underfull",
                                              "Missing character"))]
    print(f"Converged in {it} passes")
    if warnings:
        print("\n".join(warnings))
    if any(key in log for key in ("undefined references","undefined citations",
                                  "multiply defined", "Missing character", "Fatal error")):
        raise RuntimeError("Inspect paper.log")
    shutil.copyfile(dist/"paper.pdf", ROOT/"paper.pdf")
    print("Output written on paper.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--keep", action="store_true", help="keep logs and local format in work/tex")
    if parser.parse_args().keep:
        target = ROOT/"work"/"tex"
        target.mkdir(exist_ok=True, parents=True)
        make(target)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            make(Path(tmp))
