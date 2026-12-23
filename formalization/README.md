# Lean formalization

The selected theorems of the [71-page paper](../The-critical-excitation-ratio-71p.pdf) have been formalized in Lean. They have independent statement files, proof files, pinned Mathlib dependencies, and native Comparator configurations.

| Paper theorem | Lean theorem | Scope |
|---|---|---|
| 1.1 (pp. 2–3) | [`Excitation.theorem_1_1`](theorem-1.1/Solution.lean) | Universal critical excitation threshold, strict boundary, independence of plant and window, high-dimensional asymptotic law and effective approximation |
| 4.6 (p. 15) | [`Pricing.theorem_4_6`](theorems-4.6-9.3/Solution.lean) | Full sequence limit, variational price formula, bounds, and the reciprocal relation with the asymptotic constant |
| 9.3 (p. 30) | [`Pricing.theorem_9_3`](theorems-4.6-9.3/Solution.lean) | Attainment and characterization of optimal profiles, strict realization in all sufficiently large dimensions, shifted-cost convergence, multiplicity counting and coefficient constraints |

Each directory is an independent Lake project; the second includes the 85 reused modules from the first project. The separation ensures the exact independently stated problems remain reproducible. All three named theorems have passed the native local Comparator and use only `propext`, `Classical.choice`, and `Quot.sound`. Registry verification is a separate step.

From either package directory, run `lake exe cache get`, then `lake build Challenge Solution` and `lake comparator --config comparator.json` using an environment that supports its sandbox. The independent Challenge contains statement placeholders permitted by the comparator; the Solution proofs contain none. The original paper and reproduction materials are unchanged.
