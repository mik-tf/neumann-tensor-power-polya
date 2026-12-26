---
title: "Free edges and many copies: an introduction to Neumann Pólya inequalities for powers of a domain"
description: "A plain-language introduction to the paper: a smooth vibrating shape with a free edge may or may not be known to obey Pólya's counting rule, but the product of enough copies of it always does."
author: "Michaël Perreault"
date: "2026-12-26"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Free edges and many copies"
---

**Abstract.** A flat membrane or acoustic cavity whose boundary is free to move has a list of pure vibration tones, starting at energy zero. In 1954 George Pólya conjectured a simple rule for such free-edge (Neumann) vibrations: the number of tones up to any energy is never smaller than a reference number read off from the area or volume of the shape. The rule is known for shapes that tile space, for round balls, and for a few special families, and remains open for most smooth shapes. This text explains a result about Cartesian powers. Multiply any bounded smooth shape of dimension at least two by itself enough times, and the product satisfies Pólya's free-edge rule strictly at every energy, even when nobody knows whether a single copy does. It accompanies a research paper that contains the complete proofs.

**Keywords.** Pólya's conjecture; Neumann eigenvalues; free-edge vibrations; Weyl's law; product domains.

*Version 1.0.1, 2026-12-26. DOI: [10.5281/zenodo.25666576](https://doi.org/10.5281/zenodo.25666576). This text is licensed under CC BY 4.0.*

# Free edges versus clamped edges {#sec.edges}

Take a flat membrane or an acoustic cavity. Its pure vibration tones depend on what happens at the boundary. If the edge is clamped still (Dirichlet boundary conditions), the membrane loses room along the edge, so tones are pushed upward and there are fewer of them below a given energy. If the edge is free to move (Neumann boundary conditions), the waves are reflected without being pinned down, so extra tones fit below every energy, starting with the flat constant mode at energy zero.

For a unit square with a free edge, the energies can be written down explicitly: they are the numbers $\pi^2(j^2+k^2)$ where $j$ and $k$ run through $0,1,2,\dots$ (starting at zero, unlike the clamped square which starts at $1$). Hermann Weyl proved in 1911 that for a bounded shape with a well-behaved (for example, Lipschitz) boundary in two dimensions, the count $N_N(\Omega;\Lambda)$ of free-edge tones up to energy $\Lambda$ grows like
$$W(\Omega;\Lambda)=\frac{\text{area}}{4\pi}\times\Lambda$$
as $\Lambda$ becomes large. For a clamped edge, Pólya guessed that the true count never exceeds Weyl's number. For a free edge, the guess goes the other way: *the true count is never smaller than Weyl's number, at any energy*.

# Why the free-edge guess is subtle {#sec.subtle}

Pólya proved his guess for regular shapes that tile Euclidean space, such as squares, triangles that tile, and cubes [Pol61], and Kellner later extended the proof to general tiling domains (see [FLPS23]). For the round planar disk it was proved in 2023 [FLPS23], and for higher-dimensional balls in 2026 [FLPS26b]. For an ordinary smooth shape without special symmetry, such as an ellipse or a three-dimensional egg-shaped ellipsoid, the single-copy question remains open.

The difficulty lies in the phrase "at any energy". Weyl's law is an asymptotic statement about very high energies. At any finite energy, the true count rises in discrete steps while Weyl's formula grows smoothly. Between two consecutive tones, the count sits flat while Weyl's number climbs. A single unusually wide gap between tones could let Weyl's curve overtake the step function.

Even though a single-copy count might fall below Weyl's curve (no real counterexample is known; only the toy list below exhibits a dip), averages of the count always stay above Weyl's average for every bounded shape with discrete free-edge spectrum. Pawel Kröger proved in 1992 [Kro92] that the first Riesz average of free-edge eigenvalues always beats the Weyl average for every bounded shape with discrete Neumann spectrum (strictly at every positive energy). More recently, Rupert Frank and Simon Larson [FL25] proved the exact second term of that average for every bounded Lipschitz shape: the free boundary adds a positive surplus proportional to the perimeter or surface area of the shape.

# Multiplying shapes and closing the gap {#sec.multiply}

When we form the Cartesian product $\Omega^n=\Omega\times\dots\times\Omega$ of $n$ copies of a shape, each energy of the product is a sum of $n$ energies, one from each copy. If a single copy of dimension at least two obeys Pólya's free-edge rule, then every product with another bounded shape having discrete free-edge spectrum obeys it too, by Ari Laptev's product-slicing method [Lap97] (proved there for clamped edges and written out for free edges in the accompanying paper). Our question starts from the opposite side: suppose we do not know the rule for $\Omega$ at all. Can taking enough copies force the rule to hold?

![Count divided by $\Lambda^n/n!$ displayed on $0.25\le\Lambda\le20$ (clipped at the top) for a synthetic free-edge spectrum with a low-energy gap and positive boundary drift. Tested across $0<\Lambda\le20$ at every jump left-limit and at $\Lambda=20$: one copy dips below $1$ to infimum $0.741$ at $\Lambda=1.35^-$; two and three copies remain strictly above $1$.](../figures/fig3_healing.png){width=80%}

<!-- audio-description
Figure 1 plots count divided by Lambda^n / n! against energy Lambda from 0.25 to 20 (with large small-energy values clipped at the top axis), with a dotted horizontal line at height 1.0. For n = 1 (solid orange curve), the curve dips below 1.0 just before Lambda = 1.35 to 0.741, then jumps above 2.2 and oscillates above 1.13 across the rest of the interval. For n = 2 (solid blue curve) and n = 3 (dashed green curve), the curves stay strictly above 1.0 across the entire tested interval (0, 20].
-->

Figure 1 illustrates this healing effect on a toy spectrum that has a zero mode and a positive boundary surplus, together with a single wide low-energy gap. One copy drops below the threshold $1$, with infimum $0.741$ just before energy $1.35$. When we add two or three copies together, the combinations smooth out the gap and lift the ratio strictly above $1$ across the tested interval $(0,20]$.

Turning this intuition into a theorem for real domains requires controlling all energies at once across three ranges:

1. **Low energies:** The boundary surpluses from the $n$ copies multiply together so strongly that even a crude comparison between the count and the first Riesz average overcomes the dimension factor $n$ and stays well above Weyl's number.
2. **An intermediate logarithmic window:** Just below the high-energy scale $\Lambda=An^3$, a crude one-point average loses a factor of $n$ that the surplus alone can barely cover. Here the paper compares the first Riesz average at two nearby energies $\Lambda$ and $(1-\alpha)\Lambda$, choosing the step $\alpha$ to match the local surplus. Because the upper and lower boundary rates match to within a few percent (from [FL25]), the Riesz average at the lower energy is less than $1\%$ of the Riesz average at the upper energy (even though the two energies themselves are nearly equal), restoring the missing factor of $n$ with enormous margin.
3. **High energies:** For $\Lambda\ge An^3$, one copy is peeled off and bounded by the classical Weyl remainder estimate of Seeley [See78; See80]. The remaining $n-1$ copies act as a high-order average whose boundary surpluses add up linearly in $n$, overpowering the fixed remainder constant of the single peeled copy. In two dimensions, an extra elementary step converts a half-order average into a first-order average without losing uniformity in $n$.

Together with the zero-energy constant mode (which makes the inequality strict at $\Lambda=0$), these three regimes cover every energy once the number of copies is sufficiently large.

# The main result {#sec.result}

The paper proves the following unconditional statement for smooth shapes.

> *Take any bounded nonempty open set with a smooth boundary in two or more dimensions. Then there exists a number $n_0$, depending on the shape, such that for every $n\ge n_0$, the Cartesian product of $n$ copies satisfies the strict Neumann Pólya inequality at every energy $\Lambda\ge0$.*

No condition on billiard trajectories, symmetry, or tiling is required. Smoothness is needed only to guarantee the sharp single-copy remainder bound in Weyl's law; any Lipschitz shape known to satisfy that same bound is covered by the main theorem as well. Moreover, once $\Omega^n$ satisfies the rule, multiplying it by any further bounded shape with discrete Neumann spectrum preserves the strict inequality with the same threshold $n_0$.

# Scope {#sec.scope}

The theorem proves that a finite threshold $n_0(\Omega)$ exists, without computing a numerical value for any specific shape. It says nothing new about a single copy ($n=1$), where Pólya's conjecture remains open for general smooth shapes. Bounded Lipschitz domains without the sharp single-copy Weyl remainder bound, effective values of $n_0$, and Robin boundary conditions lie outside the scope of this work.

# How the work is checked {#sec.check}

All proofs are written out in full in the accompanying research paper. The algebraic and analytic lifting engine of the paper, including the Gamma ratio bounds, Beta-integral lifting, multinomial iterations, the three energy-regime estimates, and the strict assembly of the main theorem and uniform mixed-product corollary across all 79 public theorems, is also checked in the proof language Lean 4 (`lean/`) with zero `sorry`, standard axioms only, and external kernel verification via `leanchecker`. The spectral-theoretic properties of Laplacian eigenvalues on domains (including the all-power Markov, AM-GM, and slicing interfaces as well as the single-factor PDE inputs) are assumed as hypotheses in the Lean structures and proved analytically in the paper, while finite discrete-spectrum lemmas witness the structural inequalities inside Lean. Python scripts in `code/` independently check the algebraic identities, Gamma-function inequalities, exact spectra of unit squares and cubes (with cube powers reaching dimension nine), regime margins up to $n=10^6$, boundary-hypothesis scans, and the scoped synthetic healing example. These scripts test finite ranges and support the exposition.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), Grok (xAI) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Unconditional Neumann Tensor-Power Pólya Inequalities for Smooth Domains*, Michaël Perreault. Research paper, version 1.0, 2026-12-26 (in the same archive as this text). It contains the full statements, proofs, Lean 4 formalization, verification scripts, and figures.

# References {#sec.refs .unnumbered}

- **[FL25]** R. L. Frank, S. Larson, *Riesz means asymptotics for Dirichlet and Neumann Laplacians on Lipschitz domains*, Invent. Math. **241** (2025), no. 3, 999-1079, doi:10.1007/s00222-025-01352-x, arXiv:2407.11808.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[Kro92]** P. Kröger, *Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean space*, J. Funct. Anal. **106** (1992), no. 2, 353-357, doi:10.1016/0022-1236(92)90052-K.
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531-545, doi:10.1006/jfan.1997.3155.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
- **[See78]** R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a domain of $\mathbb R^3$*, Adv. Math. **29** (1978), no. 2, 244-269, doi:10.1016/0001-8708(78)90013-0.
- **[See80]** R. Seeley, *An estimate near the boundary for the spectral function of the Laplace operator*, Amer. J. Math. **102** (1980), no. 5, 869-902, doi:10.2307/2374196.
