# The critical excitation ratio for arbitrarily fast stabilization

[Public 71-page paper](https://github.com/h-lu/critical-excitation-ratio/blob/3dc9d489ef63077f235d741f8d2107b6b2b037a6/The-critical-excitation-ratio-71p.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25555384)

A single independent specification and proof package covers all three complete named theorem statements:

- Theorem 1.1: `Excitation.theorem_1_1` — universal critical excitation threshold, the strict boundary, high-dimensional law and effective convergence.
- Theorem 4.6: `Pricing.theorem_4_6` — limiting variational price and its reciprocal relation to the asymptotic constant.
- Theorem 9.3: `Pricing.theorem_9_3` — attainment and characterization of optimal profiles, realization, shifted-cost convergence and coefficient constraints.

The Challenge imports pinned Mathlib and the Solution imports the actual proof modules. The Comparator configuration checks the three original theorem types and whitelists only the three standard Lean axioms. The unified native sandboxed Comparator accepted all three targets after 7,224 build jobs. Each original proof's substantive modules are retained, with identical shared modules deduplicated.

Reproduce with `lake exe cache get`, `lake build Challenge Solution` and `lake comparator --config comparator.json` in an environment supporting its sandbox. Check the exact source checksum manifest before building. Original Lean software uses Apache-2.0; the paper and third-party licenses are unchanged.


**Official Palomar registration:** [PALOMAR-2026-12-24-000153, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000153&version=1).
