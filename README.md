# The critical excitation ratio for arbitrarily fast stabilization

**Haibo Lu · Shanghai Institute of Technology · December 2026**

[Read the paper (71-page PDF)](The-critical-excitation-ratio-71p.pdf) · [Download complete reproduction archive](critical-excitation-ratio-reproduction.zip) · [Reproduction instructions](reproduction/README.md)

**Zenodo:** [10.5281/zenodo.25555384](https://doi.org/10.5281/zenodo.25555384) (v1.0.0).

## Research question

Can a fixed linear feedback guarantee an arbitrarily prescribed exponential decay rate when its single input is intermittently available?

For every controllable real single-input pair $(A,b)$ of dimension $n$, consider

```math
\dot{x}=(A-\alpha(t)bK)x,\qquad 0\le\alpha(t)\le1,
\qquad \int_s^{s+T}\alpha(t)\,dt\ge\rho T\quad(s\ge0).
```

For each desired rate, a single constant feedback row must work uniformly over all measurable transmission signals satisfying the sliding-window constraint. The work determines the exact dimension-dependent threshold for arbitrarily fast stabilization.

## Main results

**Universal threshold (Theorem 1.1).** There is a number $\gamma_n$ depending only on $n$ such that arbitrarily fast stabilization is possible exactly when $\rho>\gamma_n$. At equality the achievable rates are bounded above. Neither the particular controllable plant nor the window length changes this threshold.

**Sharp high-dimensional law (Theorem 4.6).**

```math
\gamma_n=1-\frac{C_*}{n}+o(1/n),
\qquad 1.656942<C_*\le\frac{5000}{1689}.
```

The paper proves convergence along the full sequence of dimensions, with an effective convergence modulus and a scalar variational characterization of $C_*$. It also describes and realizes the simultaneous limits of asymptotically optimal closed-loop pole products and scaled empirical spectra (Theorems 9.3 and 10.1).

**Exact low-order thresholds (Theorem 11.2 and Section 11).**

| Dimension | Critical excitation ratio |
|---|---:|
| 1 | 0 |
| 2 | 0.2178117057… |
| 3 | 0.4487691093494692… |
| 4 | 0.575975596241266… |

The three- and four-dimensional thresholds are characterized by isolated finite systems of equations and verified with validated interval certificates. For every $n\ge1$, the admissible loss satisfies $1-\gamma_{2n}<0.90(1-\gamma_n)$.

## Relation to classical open problems

The results address Open Problems 1–4 of Chitour and Sigalotti, [*On the stabilization of persistently excited linear systems*](https://doi.org/10.1137/080737812), SIAM Journal on Control and Optimization 48 (2010), 4032–4055. See [the original open problems](https://arxiv.org/pdf/0810.2122#page=25) and page 3 of this paper: equivalence of infinite convergence and divergence rates, the high-dimensional threshold law, the positive lower-ratio obstruction in higher dimensions, and independence from the plant and window length.

## Method and reading guide

The proof converts the problem to two normalized rank-one-related generators and a scalar response equation. It then combines compactness of limiting pole products with a constructive realization valid in every sufficiently large dimension. Rational and validated-arithmetic certificates establish explicit bounds and exact low-order thresholds.

Start with Theorem 1.1 (pp. 2–3) for the original problem and Theorem 4.6 (p. 15) for the central limiting variational formula. Sections 9–10 develop the optimal spectral structure; Section 11 gives quantitative comparisons and low-order classifications.

## Lean formalization

**Official Palomar registration:** [PALOMAR-2026-12-24-000153, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000153&version=1). The registry records the complete three theorem statements and verified proofs, with only the three standard permitted axioms.

[![Lean verification](https://github.com/h-lu/critical-excitation-ratio/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/critical-excitation-ratio/actions/workflows/lean.yml)

The complete statements of **Theorems 1.1, 4.6 and 9.3** have Lean proofs, checked locally by the native Comparator. They cover the universal threshold and asymptotic law, the variational characterization, and the attainment and structure of optimal profiles. [Formalization and verification instructions](formalization/README.md).

## Reproducibility

The PDF embeds `proof-data.zip` with the source, certificate inputs and check programs. The outer archive also preserves the exact public PDF and mathematical data. See [reproduction/README.md](reproduction/README.md) for the dependencies and verification commands.

```sh
sha256sum -c SHA256SUMS
unzip critical-excitation-ratio-reproduction.zip -d reproduce
cd reproduce
sha256sum -c MANIFEST.sha256
python3 -B reproduce.py --rational --regenerate --compare
python3 -B reproduce.py --regenerate --compare
python3 -B build.py --keep
python3 -B audit_pdf.py
```

The public edition uses the standard AI-use declaration. The mathematical arguments, figures, and certificate inputs are unchanged from the reviewed manuscript.

**Keywords:** persistently excited systems, intermittent feedback, robust stabilization, critical excitation ratio, arbitrary decay rate, switched systems, high-dimensional asymptotics, joint spectral radius, rank-one feedback, control theory, computer-assisted proof.

**Citation:** Haibo Lu, *The critical excitation ratio for arbitrarily fast stabilization*, preprint, December 2026.

The paper is shared under CC BY 4.0.
