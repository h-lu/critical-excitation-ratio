# Primary texts and the scope of the citations

The numbering below follows the bibliography in the paper. The links open the texts used for the comparison, at the indicated PDF page where the viewer supports page fragments. Page numbers refer to the PDF sequence. Published versions can have different numbering. These are links and reading notes. The archive contains the new proofs and their mathematical inputs, without redistributed copies of third-party publications.

## The question and its quantifiers

**[6] Chitour and Sigalotti, 2010.** [Published paper](https://doi.org/10.1137/080737812) and [version 3](https://arxiv.org/abs/0810.2122v3).

| Original | Relevant assertion | Role in the present paper |
|---|---|---|
| [p. 4, Definition 2.1](https://arxiv.org/pdf/0810.2122#page=4) | The lower bound μ is an integral over each sliding interval, with measurable signals on the positive half-line. | The dimensionless parameter in (1.1) is μ/T. |
| [p. 15, (29), (33), (34)](https://arxiv.org/pdf/0810.2122#page=15) | Growth for each individual signal, then worst choice of signal, then optimization of the row. | Section 2.3 relates these rate definitions to the infinite-rate threshold of the uniform estimate (1.3). |
| [p. 16, Proposition 4.3](https://arxiv.org/pdf/0810.2122#page=16) | In dimension two the maximal convergence and divergence rates for the same plant are infinite together. | The equivalence on a fixed plant in every dimension answers Problem 1. |
| [p. 18, Proposition 4.4](https://arxiv.org/pdf/0810.2122#page=18) | At sufficiently high ratios every controllable real single-input pair admits unbounded rates in both directions. The rows can differ. | The critical lower endpoint for both rate problems is identified here. |
| [p. 19, Proposition 4.5](https://arxiv.org/pdf/0810.2122#page=19) | A positive interval of ratios has bounded optimal convergence rate for every two-dimensional pair and window. | The present paper identifies the exact endpoint and includes equality. |
| [p. 24, (48)](https://arxiv.org/pdf/0810.2122#page=24) and [p. 25, Section 5](https://arxiv.org/pdf/0810.2122#page=25) | Problem 1 concerns Proposition 4.3 in higher dimension. Problem 2 asks for the dimensional behavior of the infimum of the bounds in Proposition 4.4. Problems 3 and 4 concern higher orders and dependence on the plant and the window. | Theorem 1.1 and Section 2.3. Finite rates below the threshold are a separate question. |

In the notation of that source the ratio is μ/T. For the converse here it suffices to test repeated periods of the prescribed length T. In the direct estimate every complete interval of length T inside the time interval under consideration satisfies the integral inequality. This also explains why the time reversal in the divergence assertion is legitimate.

**[2] Chaillet, Chitour, Loría and Sigalotti, 2008.** [Full text, p. 11, Theorem 11](https://www.ljll.fr/sigalotti/doc/chaillet-chitour-loria-sigalotti_mcss.pdf#page=11), [DOI](https://doi.org/10.1007/s00498-008-0024-1). Stabilization of the double integrator at any positive ratio, without prescribing an arbitrary decay exponent. The distinction matters already in dimension two.

**[3] Chitour, Colonius and Sigalotti, 2014.** [Version 2, p. 20, Theorem 6.5, (39)](https://arxiv.org/pdf/1308.3758v2#page=20), [published text, journal p. 613](https://www.ljll.fr/sigalotti/doc/chitour_colonius_sigalotti-MCSS.pdf#page=25), [DOI](https://doi.org/10.1007/s00498-014-0131-0). [Journal pp. 592–593, Definitions 2.1–2.2](https://www.ljll.fr/sigalotti/doc/chitour_colonius_sigalotti-MCSS.pdf#page=4) use signals on the real line, dimension at least two and $0<\mu<T$. [Version 2, p. 3, Definition 2.1](https://arxiv.org/pdf/1308.3758v2#page=3) permits $\mu=T$. Section 1.3 translates the signal and gain conventions and treats full transmission and dimension one directly. In the common range, for a matrix admitting a controllable single input, the maximal convergence rate at A equals the maximal divergence rate at −A. The further conclusion involving restricted rates has a size hypothesis. [Corollary 6.6, journal p. 614](https://www.ljll.fr/sigalotti/doc/chitour_colonius_sigalotti-MCSS.pdf#page=26) compares the two rates for A itself when A is similar to −A + 2 tr(A) I/n. Section 2.3 of our paper obtains equivalence of infinitude for the same plant in general. It uses tests at one period length and makes no comparison of finite optimal rates for A.

**[9] Mazanti, Chitour and Sigalotti, 2013.** [Full text, pp. 5–7](https://www.ljll.fr/sigalotti/doc/mazanti-chitour-sigalotti_SICON.pdf#page=5), [Theorem 3.1](https://www.ljll.fr/sigalotti/doc/mazanti-chitour-sigalotti_SICON.pdf#page=7), [DOI](https://doi.org/10.1137/110848153). Definition 2.6 distinguishes the measurable and regular classes. Theorem 3.1 deals with a common Lipschitz bound in dimension two. The admissible measurables of the present paper include arbitrarily rapid variations.

## Growth of switched systems

**[5] Chitour, Mason and Sigalotti, 2017.** [Version 3, pp. 3–4, Sections II-B and III-A](https://arxiv.org/pdf/1509.03818v3#page=3), [p. 5, Theorem 7](https://arxiv.org/pdf/1509.03818v3#page=5), [DOI](https://doi.org/10.1109/TAC.2016.2593678). The PE subfamily has a final full-transmission interval of length T−μ. Under A0–A3, including irreducibility and a uniform extension condition, a trajectory in the weak-star closure attains the exponential growth up to constant factors. The comparison in Section 2 of our paper explains the additional uniformity required when the gains themselves vary.

**[4] Chitour, Gaye and Mason, 2015.** [Version 1, p. 8, Theorem 3, (7)–(8)](https://arxiv.org/pdf/1409.4524v1#page=8), [DOI](https://doi.org/10.1016/j.jde.2015.07.001). Supporting adjoints for extremal trajectories of irreducible switched families at zero growth. Appendix H constructs the finite-interval adjoint directly and proves the pairing inequalities used in the certificates.

**[1] Bochi and Morris.** [Version 1, p. 2](https://arxiv.org/pdf/2601.05863v1#page=2) and [p. 23, Theorem 3.9](https://arxiv.org/pdf/2601.05863v1#page=23). The implication from asymptotic stability for each periodic law to uniform exponential stability concerns real matrices of order at most three with convexified switching. Cited for comparison only.

**[10] Morris.** [Version 1, p. 3, Theorem 1](https://arxiv.org/pdf/2510.08074v1#page=3). Four matrices of order four give a counterexample to a general periodic implication. This result and [1] concern different hypotheses from the fixed-length test of Proposition 2.2. Neither preprint is a premise of the proof.

## Analysis and finite verification

**[8] Langer and Woracek.** [Version 3, Appendix A, Theorem A.7](https://arxiv.org/pdf/2307.12249v3#page=40), [DOI](https://doi.org/10.1017/prm.2023.128). Stieltjes transforms of fixed nonzero positive measures with integrable weight 1/(1+t) and regular variation. Lemma 5.2 proves the varying-measure statement needed here by compactification and polynomial approximation, including a vanishing leading coefficient.

**[11] Powers and Reznick.** [Author's text, Section 1](https://reznick.web.illinois.edu/11200.pdf#page=1), [DOI](https://doi.org/10.1016/S0022-4049%2800%2900155-9). Pólya's conclusion for a homogeneous polynomial strictly positive on the closed simplex. Appendix A gives the short coefficient argument and constructs the required strict combination before applying it.

**[7] Johansson.** [Author's text, pp. 1–2](https://arxiv.org/pdf/1611.02831#page=1), [DOI](https://doi.org/10.1109/TC.2017.2690633). See also FLINT on [real balls](https://flintlib.org/doc/arb/index.html) and [matrices over real balls](https://flintlib.org/doc/arb_mat/index.html). The arithmetic in Appendices E–K relies on outward enclosures, including for transcendental functions. A strict test must hold for the entire enclosure. The rational path for Theorem 1.2 is independent of this library.

