# The critical excitation ratio for arbitrarily fast stabilization

Haibo Lu, Shanghai Institute of Technology

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Original texts and citation locators](references/PRIMARY.md) · [Reproduction program](reproduce.py)

## Reading the result

Section 4.2 contains the variational formula in Theorem 4.6. The comparison in (4.12) explains the roles of compactness and realization. The two sides have to meet along the full sequence of integer dimensions. The question and the feedback quantifiers are in Theorem 1.1 and (1.1)–(1.3).

| Result | Argument | Computation required |
|---|---|---|
| Infinite-rate threshold for every fixed real controllable single-input pair and window, including the finite side at equality and the two signalwise rate problems | Proposition 2.2 and Section 2.3 | None |
| First-order law, scalar formula and effective convergence | Sections 3–8 | None. Section 8 proves termination and gives no running-time guarantee. |
| Simultaneous limits of asymptotically optimal closed-loop spectra in the normalization (2.2)–(2.3) | Theorems 9.3 and 10.1 | None. Uniqueness of the scaled law is equivalent to a condition on a given minimizer. |
| Certificates for strict bounds on a fixed price | Appendix A | None for the equivalence. No uniform bound on the required degree is claimed. |
| Explicit estimates on the limiting constant and strict comparisons between dimensions | Theorem 1.2, Section 11.1 and Appendices B–D | Exact rational computations |
| Exact implicit thresholds in dimensions three and four, with global exclusion and sufficiency | Theorem 11.2, Appendices E–K | Rational data and validated real balls. Appendix D separately excludes all higher orders below a common level. |

The feedback is a constant real row for the entire measurable signal class at each target rate. The limiting spectral problem concerns the price after normalization. The paper leaves open the optimal finite decay rates in general, exact formulas for each order from five onward and strict increase at every consecutive pair.

## Source attached to the paper

The PDF embeds `proof-data.zip`. You can start with the PDF alone. In a clean directory containing `paper.pdf` run `pdfdetach -saveall paper.pdf` or save the attachment with a PDF viewer. Verify its SHA256 against Section 11.4. Unzip the attachment in an empty directory and run `sha256sum -c DATA.sha256`. This inner archive includes the manuscript source and all proof programs, inputs and reference outputs. It excludes the PDF and its derived archive identifiers. Running `python3 -B build.py --keep` regenerates both the attachment and the PDF. See [INPUTS.md](INPUTS.md) for the object map.

The distribution ZIP also supplies the rendered PDF and the same attachment as an ordinary file. The commands below assume this outer distribution. If starting with the attachment, use `DATA.sha256` in place of `MANIFEST.sha256`.

## Offline verification

Extract the archive into a fresh directory. Run commands from the directory containing this file. Check the files before rebuilding anything.

```sh
sha256sum -c MANIFEST.sha256
python3 -B audit_data.py --export decoded
python3 -B audit_focus.py
python3 -B reproduce.py --rational --regenerate --compare --save rational-run
python3 -B reproduce.py --regenerate --compare --save full-run
python3 -B audit_tables.py
```

The optional `audit_data.py` decodes all certificate indices and streams with the standard library. The additional `audit_focus.py` checks the first shell in F.2, compares all 1008 word matrices and durations from the two constructions in J.1 by enclosure overlap, and evaluates all 42 bounds in J.3 by cubic interpolation. It uses python-flint.

The two invocations of `reproduce.py` can also be used separately. The complete one includes the rational checks. Each `--save` path must be new. Omit that option to use a temporary directory. Use Python 3.10 or later with assertions enabled, without `-O` or `PYTHONOPTIMIZE`. The rational run needs only the Python standard library. The complete run also requires `python-flint` with Arb support. The reference environment has Python 3.14.4, python-flint 0.9.0 and FLINT 3.6.0. Software and operating-system dependencies are external. All mathematical data and all verification programs are included. No network, external optimizer, prior research directories, GPU or LaTeX installation are needed for the proof calculations.

- `--regenerate` rebuilds the 898-leaf rational tree from the parameters and compares it to `certificates/tree.txt`. The ordinary run already checks every split and every witness of this tree.
- `--compare` adds a byte comparison against `results/` after the mathematical checks. There are 21 full transcripts. The rational run compares five, omitting the last optional polynomial cross-check line of `bound.txt`. Different library versions can affect printed balls and subdivision counts. Success on the mathematical inequalities is checked in the programs themselves, independently of transcript equality.
- `checks/four/partition.json` is a proposed subdivision and test order. Both complete verifiers traverse the 12 initial trees and prove coverage by testing the leaves or both children of refinements. The separate support tests in the full run use `support.json` and `tail.json` as described in Appendices J and D. The short mode of the quartic subprogram omits the gain covers. The main launcher always runs both covers in full mode.
- `audit_tables.py` is an optional standard-library transcription check between the TeX tables, program parameters and supplied transcripts. It checks, among other entries, the upward rounding of Table 1, the eighteen center coordinates and the printed root enclosures in Table 2, and the counts in Tables 3 and 5. For Table 4 it compares the test indices, constant pairs and ordered decimal parameters. It does not prove the interval formulas or serve as an input to `reproduce.py`.
- A second implementation of an identity or cover is an arithmetic cross-check by the author. The computational results are subject to the same external scrutiny as the analytic proofs.

## Where the arithmetic is used

All paths below are relative to `checks/`. Transcript names are relative to `results/`, with the extension `.txt`.

| Programs | Scope and output |
|---|---|
| `bound.py`, `gram.py` | 73 polynomial rows, 384 subintervals and a geometric tail. Optional Gram recurrence. Output `bound`. |
| `small_bounds.py` | Two fixed-order upper bounds by compression. Five determinants in order eight, 495 coefficients by lattice interpolation. Output `small_bounds`. |
| `seven.py` | Two determinant tests in order seven, including an original-matrix check. Output `seven`. |
| `resolvent.py`, `cross_resolvent.py` | Repeated resolvent obstruction at every order from eight onward. Integer arithmetic with proved remainder bounds, followed in full mode by a series computation with real balls. Outputs `resolvent`, `cross_resolvent`. |
| `support_exact.py`, `four/tail.py` | The same 63 supporting directions and 255 positive coefficients evaluated with rational intervals and then with real balls. Outputs `support_exact`, `four/tail`. |
| `identities.py` | Polynomial identities for three and four coordinates, the transport in five, and a direct expansion of all the reduced determinants in the order-eight comparison. Output `identities`. |
| `three/verify.py` and `three/crosscheck.py` | Two cubic runs, including re-partitioning of the bounded region, and supplementary matrix evaluations. Outputs `cubic`, `cubic2`, `cubic3`. |
| `four/replay.py` | Root, cap, segment, block, local, support and gain-space checks, with additional implementations. Eleven outputs under `four/`. |

For n ≥ 5, the strict separation for m ≥ 9n/5 uses the compression upper bound and the repeated-resolvent lower bound for m ≥ 9. Neither exact low-order contact calculation is needed for Theorem 1.2. Section 11.1 gives the separate small-order estimates. In particular the factor 0.90 at n = 4 uses (C.5).

## Rebuilding and inspecting the PDF

A working pdfTeX installation with the LaTeX base, Latin Modern, geometry, microtype, AMS packages, mathtools, array, booktabs, TikZ, xcolor and hyperref is required. All bibliography entries are in `sections/endmatter.tex`. The vector drawing is self-contained. Regenerating its two curves is optional and only uses floating point for illustration.

```sh
python3 -B figures/plot.py
python3 -B build.py --keep
python3 -B audit_pdf.py
```

The build uses pdfTeX with shell escape disabled, makes a local format, and iterates until the auxiliary files stabilize. Without `--keep` the build uses an ephemeral subdirectory. The optional PDF checks require `--keep` and use pypdf, pdfplumber, pdftotext and pdffonts. They check page geometry, footers, printed contents, numbered equations, target pages, hyperlinks and font embedding. The reference rendering uses pdfTeX 1.40.28, pypdf 6.18.0 and pdfplumber 0.11.10. Byte-identical PDF output is expected only with matching TeX inputs and font data.

