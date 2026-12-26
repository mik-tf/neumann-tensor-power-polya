---
title: "Unconditional Neumann Tensor-Power Pólya Inequalities for Smooth Domains"
description: "Every bounded smooth domain of dimension at least two has high Cartesian powers that satisfy the strict Neumann Pólya inequality at every energy, with no billiard, symmetry, or tiling hypotheses."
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
header_title: "Neumann tensor-power Pólya inequalities"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a bounded nonempty open set with Lipschitz boundary whose Neumann eigenvalue counting function falls below the Weyl term by at most $C\tau^{(d-1)/2}$ for all $\tau\ge0$. Combining this one-sided Weyl remainder hypothesis with the two-term Neumann Riesz-mean asymptotic of Frank and Larson (2025), we prove that there exists an integer $n_0(\Omega)$ such that, for every $n\ge n_0(\Omega)$, the Cartesian power $\Omega^n\subset\mathbb R^{nd}$ satisfies the strict Neumann Pólya inequality $N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)$ at every energy $\Lambda\ge0$. For every bounded nonempty open set $\Omega\subset\mathbb R^d$ ($d\ge2$) with $C^\infty$ boundary, the Weyl remainder hypothesis is a theorem of Seeley, Ivrii, and Pham The Lai, so the conclusion is unconditional for smooth domains with no billiard, symmetry, or tiling hypotheses; it covers in particular every triaxial ellipsoid in $\mathbb R^3$. By Laptev's product slicing and Kröger's inequality at order $nd/2\ge1$, the mixed product $\Omega^n\times U$ then satisfies the strict Neumann Pólya inequality for every bounded nonempty open set $U\subset\mathbb R^m$ ($m\ge1$) with discrete Neumann spectrum. Unlike the Dirichlet case, naive Markov comparison loses a factor of order $1/n$ across an intermediate logarithmic energy window; we close this window by an energy-adaptive two-point Markov inequality driven by two-sided $\varepsilon$-tight multinomial Riesz bounds, and we treat the high-energy planar remainder ($d=2$) by a self-contained elementary AM-GM comparison coupled with the first-order upper bound. The threshold $n_0(\Omega)$ is existential, expressed in terms of non-effective single-factor constants of $\Omega$, and is not computed numerically for any domain.

**Keywords.** Pólya's conjecture, Neumann Laplacian, Weyl law, Riesz means, Kröger inequality, product domains.

**MSC 2020.** 35P15 (primary); 35P20, 47A75 (secondary).

*Version 1.0.1, 2026-12-26. DOI: [10.5281/zenodo.25666576](https://doi.org/10.5281/zenodo.25666576). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The question {#sec.question}

Let $\Omega\subset\mathbb R^d$ be a bounded nonempty open set whose Neumann Laplacian $-\Delta_N$ has discrete spectrum $0=\mu_0\le\mu_1\le\mu_2\le\dots$, repeated with multiplicity. Write
$$N_N(\Omega;\Lambda)=\#\{j\ge0:\mu_j\le\Lambda\},\qquad W(\Omega;\Lambda)=\frac{|\Omega|\,\Lambda^{d/2}}{(4\pi)^{d/2}\,\Gamma(1+d/2)}$$
for the Neumann eigenvalue counting function and the leading Weyl term at energy $\Lambda\ge0$. For every bounded Lipschitz open set $\Omega\subset\mathbb R^d$, Weyl's law asserts that $N_N(\Omega;\Lambda)\sim W(\Omega;\Lambda)$ as $\Lambda\to\infty$ (discreteness of the Neumann spectrum alone does not guarantee this leading asymptotic on rough domains). Pólya conjectured the universal lower bound
$$N_N(\Omega;\Lambda)\ge W(\Omega;\Lambda)\qquad\text{for all }\Lambda\ge0 \tag{1}$$
and proved it for regular tiling domains [Pol61] (extended to general tiling domains by Kellner; see [FLPS23, Section 1]). Beyond tiling domains, (1) is known for the planar disk [FLPS23], for higher-dimensional Euclidean balls [FLPS26b], for non-tiling partition families [FS23], for thin Cartesian products [HW26], for domains covered by the enhanced Neumann Pólya framework [HJLW26], and for products $A\times U$ whenever $A$ already satisfies (1) in dimension at least two (by Laptev's product-slicing method [Lap97], stated there for Dirichlet boundary conditions and written out for Neumann products in Section \ref{sec.extra}). For general smooth domains, even for a planar ellipse or a triaxial ellipsoid in $\mathbb R^3$, (1) remains open. What holds unconditionally for every bounded open set with discrete Neumann spectrum is Kröger's averaged inequality [Kro92] for Riesz means of order $\gamma\ge1$.

This research paper establishes (1), in strict form, for all sufficiently high isotropic Cartesian powers $\Omega^n=\Omega\times\dots\times\Omega\subset\mathbb R^{nd}$ of a fixed domain $\Omega$, without assuming that $\Omega$ itself satisfies (1).

Although the result is the Neumann counterpart of the Dirichlet tensor-power theorem proved in [Per26], the proof structure differs sharply in two places. First, the positive sign of the Neumann boundary term helps at high energy: once one factor is peeled off using the single-factor Weyl remainder bound, the first two terms of the binomial expansion of $R_{d/2}^N(\Omega^{n-1};\Lambda)$ already yield $W(\Omega^n;\Lambda)$ plus a surplus growing linearly in $n$, eliminating the coherent-state cutoff construction required in the Dirichlet case. Second, the same positive sign creates a genuine obstacle at intermediate energies. In the Dirichlet problem, Markov's inequality $N\le R_1(T)/(T-\Lambda)$ with $T=(1+2/(nd))\Lambda$ loses only a dimension-independent factor $e$. In the Neumann problem, the elementary lower bound $N_N(\Omega^n;\Lambda)\ge R_1^N(\Omega^n;\Lambda)/\Lambda$ loses the factor $2/(nd+2)$ of order $1/n$, which leaves an uncovered logarithmic energy window $n^3/(C_L\ln n)^2\le\Lambda\le An^3$. In addition, the zero eigenvalue $\mu_0=0$ causes $R_{1/2}^N(U;\Lambda)/R_{1/2}^{\mathrm{cl}}(U;\Lambda)$ to diverge as $\Lambda\to0^+$, so no global upper bound of the Dirichlet type $R_{1/2}\le c\,R_{1/2}^{\mathrm{cl}}$ can hold for Neumann spectra.

Both obstacles are resolved here by elementary means. Across the logarithmic window we replace one-point Markov by an energy-adaptive two-point Markov bound $N_N(\Lambda)\ge(R_1^N(\Lambda)-R_1^N(\Lambda_1))/(\Lambda-\Lambda_1)$ with $\Lambda_1=(1-\alpha)\Lambda$ and $\alpha$ of order $S/(nd)$, using matching $\varepsilon$-tight upper and lower multinomial bounds on $R_1^N(\Omega^n;\cdot)$ derived from the two-term Riesz-mean asymptotic of Frank and Larson [FL25]. In dimension $d=2$ at high energy, we pair an elementary AM-GM comparison from $R_{1/2}^N$ to $R_1^N$ with our first-order Master Upper Bound, which stays $O(1)$ uniformly on $\Lambda\ge An^3$.

## Main results {#sec.results}

We isolate the single-factor spectral input as the following hypothesis.

> **$(H_N)$** $\Omega\subset\mathbb R^d$, $d\ge2$, is a bounded nonempty open set with Lipschitz boundary, and there exists a constant $C\ge0$ such that
> $$N_N(\Omega;\tau)\ge W(\Omega;\tau)-C\,\tau^{(d-1)/2}\qquad\text{for all }\tau\ge0.$$

Connectedness of $\Omega$ is not assumed in $(H_N)$: if $\Omega$ has $r\ge1$ connected components, then $0$ is a Neumann eigenvalue of multiplicity $r$, which only increases $N_N$ and every Riesz mean $R_\gamma^N$.

```{=latex}
\begin{theorem}[Neumann tensor powers]\label{thm:main}
```

Let $\Omega\subset\mathbb R^d$, $d\ge2$, satisfy $(H_N)$. Then there exists an integer $n_0=n_0(\Omega)\ge2$ such that for every $n\ge n_0$,
$$N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)\qquad\text{for all }\Lambda\ge0.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

In particular, $\Omega^n$ satisfies the sharp Neumann Pólya inequality (1) with strict inequality at every energy $\Lambda\ge0$. Because every bounded nonempty open set with $C^\infty$ boundary satisfies both $(H_N)$ and the two-term Neumann Riesz-mean asymptotic, we obtain an unconditional result for smooth domains.

```{=latex}
\begin{corollary}[Smooth domains, unconditional]\label{cor:smooth}
```

Let $d\ge2$ and let $\Omega\subset\mathbb R^d$ be any bounded nonempty open set with $C^\infty$ boundary. Then there exists an integer $n_0=n_0(\Omega)\ge2$ such that for every $n\ge n_0$,
$$N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)\qquad\text{for all }\Lambda\ge0,$$
with no billiard, symmetry, or tiling hypotheses. In particular, this holds for every triaxial ellipsoid $E(1,b,c)=\{x^2+y^2/b^2+z^2/c^2<1\}\subset\mathbb R^3$ with $b,c>0$.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.smooth
label: PROVED
-->

*Proof of Corollary \ref{cor:smooth}.* For a bounded nonempty open set $\Omega\subset\mathbb R^d$ ($d\ge2$) with $C^\infty$ boundary, the sharp one-term Weyl remainder estimate $N_N(\Omega;\tau)=W(\Omega;\tau)+O(\tau^{(d-1)/2})$ as $\tau\to\infty$ is a theorem of Seeley [See78; See80], Ivrii [Ivr80], and Pham The Lai [Pha81]; no assumption on closed billiard trajectories is required for this $O(\tau^{(d-1)/2})$ estimate (billiard conditions enter only for a two-term $o(\tau^{(d-1)/2})$ asymptotic). Choose $\tau_0>0$ and $C_1\ge0$ so that $N_N(\Omega;\tau)\ge W(\Omega;\tau)-C_1\tau^{(d-1)/2}$ for all $\tau\ge\tau_0$. Setting $C=\max\{C_1,L_{0,d}|\Omega|\tau_0^{1/2}\}$, we have for every $\tau\in[0,\tau_0]$ that
$$W(\Omega;\tau)-C\tau^{(d-1)/2}\le L_{0,d}|\Omega|\tau^{(d-1)/2}(\tau^{1/2}-\tau_0^{1/2})\le0<1\le N_N(\Omega;\tau).$$
Thus $\Omega$ satisfies $(H_N)$, and Theorem \ref{thm:main} applies. Every triaxial ellipsoid is bounded with $C^\infty$ boundary. $\square$

Smoothness enters Corollary \ref{cor:smooth} solely through $(H_N)$. Theorem \ref{thm:main} applies equally to any bounded Lipschitz open set known to satisfy $(H_N)$, including piecewise-smooth Lipschitz domains with sharp Weyl remainder or any Lipschitz domain that satisfies (1) for all sufficiently large energies. For general bounded Lipschitz domains we know of no proof of $(H_N)$, so Corollary \ref{cor:smooth} is stated unconditionally only for $C^\infty$ boundaries.

Once $\Omega^n$ satisfies Neumann Pólya in dimension $nd\ge2$, Laptev's product-slicing method [Lap97] (proved there for Dirichlet eigenvalues and written out for Neumann products in Section \ref{sec.extra}) attaches an arbitrary bounded open factor with discrete Neumann spectrum.

```{=latex}
\begin{corollary}[Mixed Cartesian products]\label{cor:factor}
```

Let $\Omega\subset\mathbb R^d$ ($d\ge2$) satisfy $(H_N)$, let $n\ge n_0(\Omega)$, and let $U\subset\mathbb R^m$ ($m\ge1$) be any bounded nonempty open set whose Neumann Laplacian has discrete spectrum (for example, any bounded Lipschitz open set). Then
$$N_N(\Omega^n\times U;\Lambda)>W(\Omega^n\times U;\Lambda)\qquad\text{for all }\Lambda\ge0.$$

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.factor
label: PROVED
-->

The proof of Corollary \ref{cor:factor} is given in Section \ref{sec.extra}. In Theorem \ref{thm:main}, Corollary \ref{cor:smooth}, and Corollary \ref{cor:factor}, the threshold $n_0(\Omega)$ is existential: Section \ref{sec.threshold} expresses sufficient conditions on $n_0(\Omega)$ in terms of single-factor constants $(c_N,M_\varepsilon,U_\varepsilon,C)$ that arise non-effectively from compactness, from the qualitative $o(\cdot)$ remainder in the two-term Riesz-mean asymptotic, and from $(H_N)$.

## Relation to earlier work {#sec.related}

Several recent works establish Neumann Pólya inequalities for new families of non-tiling domains. Filonov, Levitin, Polterovich, and Sher proved the planar Neumann disk case in [FLPS23], the Dirichlet annulus case in [FLPS26a], and higher-dimensional Neumann balls ($d\ge3$) in [FLPS26b]. Freitas and Salavessa [FS23] proved Pólya's conjecture for non-tiling domains admitting partitions into many isometric sub-domains, including thin cylinders and sectors of domains of revolution. He and Wang [HW26] proved both Dirichlet and Neumann Pólya inequalities for thin products $(a\Omega_1)\times\Omega_2$ with sufficiently small aspect ratio $a>0$, using Seeley's remainder estimate on one factor and two-term Riesz-mean asymptotics on the other.

Recently, He, Jiang, Lin, and Wang [HJLW26] introduced the Enhanced Neumann Pólya inequality and verified it for strip-tiling domains, Euclidean balls, thin product domains, and higher-dimensional tiling domains, developing a geometric removal method that yields further non-tiling Neumann Pólya domains. Their catalogue of domains relies on tiling, radial symmetry, thin aspect ratios, or a factor already obeying an enhanced Neumann Pólya bound, and does not cover isotropic Cartesian powers of an arbitrary smooth domain.

In the companion paper [Per26], the author proved the corresponding isotropic tensor-power theorem for the Dirichlet Laplacian. To our knowledge, Theorem \ref{thm:main} and Corollary \ref{cor:smooth} give the first proof of isotropic Neumann tensor-power Pólya inequalities for arbitrary bounded smooth domains.

## Notation {#sec.notation}

For $\gamma\ge0$ and integers $m\ge0$, set
$$L_{\gamma,m}=\frac{\Gamma(\gamma+1)}{(4\pi)^{m/2}\,\Gamma(\gamma+1+m/2)}. \tag{2}$$
In particular $L_{\gamma,0}=1$ for all $\gamma\ge0$, and the constants telescope:
$$L_{\gamma,a}\,L_{\gamma+a/2,\,b}=L_{\gamma,a+b}\qquad(\gamma\ge0,\ a,b\in\mathbb Z_{\ge0}). \tag{3}$$
For a bounded nonempty open set $U\subset\mathbb R^m$ with discrete Neumann spectrum $\mathrm{spec}_N U=\{\mu_j\}_{j\ge0}$, the Neumann Riesz means are
$$R_\gamma^N(U;\Lambda)=\sum_{j\ge0}(\Lambda-\mu_j)_+^\gamma\quad(\gamma>0),\qquad R_0^N(U;\Lambda)=N_N(U;\Lambda),$$
where $x_+=\max\{x,0\}$. The corresponding semiclassical Riesz means are
$$R_\gamma^{\mathrm{cl}}(U;\Lambda)=L_{\gamma,m}|U|\Lambda^{\gamma+m/2}=(2\pi)^{-m}|U|\int_{\mathbb R^m}(\Lambda-|\xi|^2)_+^\gamma\,d\xi\qquad(\gamma>0),$$
and $W(U;\Lambda)=R_0^{\mathrm{cl}}(U;\Lambda)=(2\pi)^{-m}|U|\int_{\mathbb R^m}\mathbf 1_{\{|\xi|^2\le\Lambda\}}\,d\xi$. Because the Neumann eigenfunctions of $A$ and $B$ form orthonormal bases of $L^2(A)$ and $L^2(B)$, their products form an orthonormal basis of $L^2(A\times B)$ by the Hilbert tensor basis theorem; testing the weak eigenfunction equation on almost every Sobolev slice in each variable and adding shows that the Neumann eigenvalues of $A\times B$ are the pairwise sums $\mu+\nu$ ($\mu\in\mathrm{spec}_N A$, $\nu\in\mathrm{spec}_N B$) with multiplicities multiplied, even for rough $B$ with discrete Neumann spectrum. Since the eigenvalues are nonnegative, only finitely many terms satisfy $\nu\le\Lambda$, yielding the exact product slicing identity
$$R_\gamma^N(A\times B;\Lambda)=\sum_{\nu\in\mathrm{spec}_N B,\ \nu\le\Lambda}R_\gamma^N(A;\Lambda-\nu)\qquad(\gamma\ge0,\ \Lambda\ge0). \tag{4}$$
By convention $\Omega^0$ denotes a point with spectrum $\{0\}$ and volume $1$, so $R_\gamma^N(\Omega^0;\Lambda)=\Lambda^\gamma$ for $\Lambda\ge0$ (with $0^0=1$). For a bounded Lipschitz open set $\Omega\subset\mathbb R^d$, we write $|\partial\Omega|=\mathcal H^{d-1}(\partial\Omega)$ for the $(d-1)$-dimensional Hausdorff surface measure of $\partial\Omega$, and set $\kappa=\frac14|\partial\Omega|>0$.

# Single-factor bounds and multinomial iteration {#sec.iteration}

## Strict Kröger inequality and single-factor bounds {#sec.single}

We begin with a short, self-contained proof of Kröger's inequality [Kro92] and its strictness at $\gamma=1$.

```{=latex}
\begin{lemma}[Strict Kröger inequality]\label{lem:kroger}
```

Let $U\subset\mathbb R^m$ ($m\ge1$) be any bounded nonempty open set whose Neumann Laplacian has discrete spectrum $0=\mu_0\le\mu_1\le\dots$.

1. For every $\gamma\ge1$ and $\tau\ge0$, $R_\gamma^N(U;\tau)\ge R_\gamma^{\mathrm{cl}}(U;\tau)$.
2. For $\gamma=1$ and every $u>0$,
$$R_1^N(U;u)-R_1^{\mathrm{cl}}(U;u)\ge\frac{u}{(2\pi)^m|U|}\int_{|\xi|^2>u}|\widehat{\mathbf 1_U}(\xi)|^2\,d\xi>0,$$
where $\widehat f(\xi)=\int_{\mathbb R^m}e^{-ix\cdot\xi}f(x)\,dx$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.kroger
label: PROVED
-->

*Proof of Lemma \ref{lem:kroger}.* Because the constant function $u_0=|U|^{-1/2}\mathbf 1_U$ lies in $\ker(-\Delta_N)$ with $\|u_0\|_{L^2(U)}=1$ (whether or not $U$ is connected), we may choose an $L^2(U)$-orthonormal basis $\{u_j\}_{j\ge0}$ of Neumann eigenfunctions with eigenvalues $0=\mu_0\le\mu_1\le\dots$ beginning with $u_0$. For each $\xi\in\mathbb R^m$, the plane wave $\psi_\xi(x)=e^{ix\cdot\xi}\mathbf 1_U(x)$ belongs to the form domain $H^1(U)$ of $-\Delta_N$ since $U$ is bounded, with $\|\psi_\xi\|_{L^2(U)}^2=|U|$ and $\|\nabla\psi_\xi\|_{L^2(U)}^2=|\xi|^2|U|$.

Extending each $u_j$ by zero outside $U$, Plancherel's theorem on $\mathbb R^m$ gives
$$(2\pi)^{-m}\int_{\mathbb R^m}|\langle\psi_\xi,u_j\rangle_{L^2(U)}|^2\,d\xi=(2\pi)^{-m}\int_{\mathbb R^m}|\widehat{u_j}(\xi)|^2\,d\xi=\|u_j\|_{L^2(U)}^2=1.$$
Set $g(\mu)=(\tau-\mu)_+^\gamma$, which is convex on $[0,\infty)$ for $\gamma\ge1$. By Tonelli's theorem,
$$R_\gamma^N(U;\tau)=\sum_{j\ge0}g(\mu_j)=(2\pi)^{-m}\int_{\mathbb R^m}\sum_{j\ge0}g(\mu_j)|\langle\psi_\xi,u_j\rangle|^2\,d\xi. \tag{5}$$
For fixed $\xi$, the numbers $p_j(\xi)=|\langle\psi_\xi,u_j\rangle|^2/|U|$ are nonnegative and sum to $\|\psi_\xi\|^2/|U|=1$, while $\psi_\xi\in H^1(U)$ implies $\sum_{j\ge0}\mu_j p_j(\xi)=\|\nabla\psi_\xi\|^2/|U|=|\xi|^2$. Jensen's inequality gives
$$\sum_{j\ge0}g(\mu_j)|\langle\psi_\xi,u_j\rangle|^2\ge |U|\,g(|\xi|^2)=|U|(\tau-|\xi|^2)_+^\gamma. \tag{6}$$
Integrating (6) over $\mathbb R^m$ and using (5) yields part 1.

For part 2, take $\gamma=1$ and $\tau=u>0$, and split the integral in (5) into $\{|\xi|^2\le u\}$ and $\{|\xi|^2>u\}$. On $\{|\xi|^2\le u\}$, the right-hand side of (6) integrates to $R_1^{\mathrm{cl}}(U;u)$. On $\{|\xi|^2>u\}$, keeping only the $j=0$ term ($\mu_0=0$, $u_0=|U|^{-1/2}\mathbf 1_U$) yields
$$\sum_{j\ge0}(u-\mu_j)_+|\langle\psi_\xi,u_j\rangle|^2\ge u|\langle\psi_\xi,u_0\rangle|^2=\frac{u}{|U|}|\widehat{\mathbf 1_U}(\xi)|^2.$$
Integrating over $\{|\xi|^2>u\}$ gives the displayed inequality. If the integral vanished, then $\widehat{\mathbf 1_U}\in L^1(\mathbb R^m)\cap L^2(\mathbb R^m)$ would be supported in the compact ball $\{|\xi|^2\le u\}$, so by Fourier inversion $\mathbf 1_U$ would coincide almost everywhere with a continuous function on $\mathbb R^m$. Any continuous function taking values in $\{0,1\}$ almost everywhere on $\mathbb R^m$ is constant, contradicting $0<|U|<\infty$. Hence the integral is strictly positive. $\square$

Next we combine Lemma \ref{lem:kroger}, the zero mode $\mu_0=0$, and the two-term Neumann Riesz-mean asymptotic of Frank and Larson [FL25, Theorem 1.1] (which already holds for smooth domains by Frank and Geisinger [FG12]) to obtain both a global power-law surplus and matching $\varepsilon$-tight two-sided bounds on a single factor.

```{=latex}
\begin{lemma}[Single-factor global and $\varepsilon$-tight bounds]\label{lem:single}
```

Let $\Omega\subset\mathbb R^d$ ($d\ge2$) be a bounded nonempty open set with Lipschitz boundary, and let $\kappa=\frac14|\partial\Omega|>0$.

1. *(Global power surplus.)* There exists a constant $c_N=c_N(\Omega)\in(0,\kappa]$ such that
$$R_1^N(\Omega;u)\ge R_1^{\mathrm{cl}}(\Omega;u)+c_N L_{1,d-1}\,u^{1+(d-1)/2}\qquad\text{for all }u\ge0. \tag{7}$$
2. *($\varepsilon$-tight two-sided bounds.)* For every $\varepsilon\in(0,\kappa)$, there exist constants $U_\varepsilon>0$ and $M_\varepsilon\ge1$, depending on $\Omega$ and $\varepsilon$, such that for all $u\ge0$,
$$\begin{aligned}
R_1^N(\Omega;u)&\ge R_1^{\mathrm{cl}}(\Omega;u)+(\kappa-\varepsilon)L_{1,d-1}(u-U_\varepsilon)_+^{1+(d-1)/2},\\
R_1^N(\Omega;u)&\le R_1^{\mathrm{cl}}(\Omega;u)+(\kappa+\varepsilon)L_{1,d-1}u^{1+(d-1)/2}+M_\varepsilon L_{1,0}\,u.
\end{aligned} \tag{8}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.single
label: PROVED
-->

*Proof of Lemma \ref{lem:single}.* By Theorem 1.1 of Frank and Larson [FL25] (applied at Riesz order $\gamma=1$ on the bounded Lipschitz open set $\Omega$),
$$R_1^N(\Omega;u)=R_1^{\mathrm{cl}}(\Omega;u)+\kappa L_{1,d-1}\,u^{1+(d-1)/2}+o\big(u^{1+(d-1)/2}\big)\qquad\text{as }u\to\infty. \tag{9}$$

For part 1, equality holds at $u=0$. For $u>0$, define
$$g(u)=\frac{R_1^N(\Omega;u)-R_1^{\mathrm{cl}}(\Omega;u)}{L_{1,d-1}\,u^{1+(d-1)/2}}.$$
Then $g$ is continuous on $(0,\infty)$ and strictly positive by Lemma \ref{lem:kroger}(2). As $u\to0^+$, the ground state $\mu_0=0$ gives $R_1^N(\Omega;u)\ge u$, while $R_1^{\mathrm{cl}}(\Omega;u)=O(u^{1+d/2})=o(u)$ and $u^{1+(d-1)/2}=o(u)$ because $d\ge2$ implies $(d-1)/2\ge1/2>0$; thus $g(u)\to+\infty$ as $u\to0^+$. As $u\to\infty$, (9) yields $g(u)\to\kappa>0$. Consequently $c_N:=\inf_{u>0}g(u)$ lies in $(0,\kappa]$ and satisfies (7).

For part 2, fix $\varepsilon\in(0,\kappa)$. By (9) there exists $U_\varepsilon>0$ such that
$$(\kappa-\varepsilon)L_{1,d-1}u^{1+(d-1)/2}\le R_1^N(\Omega;u)-R_1^{\mathrm{cl}}(\Omega;u)\le(\kappa+\varepsilon)L_{1,d-1}u^{1+(d-1)/2}\qquad\text{for all }u\ge U_\varepsilon.$$
For the lower bound in (8), if $u\in[0,U_\varepsilon]$ then $(u-U_\varepsilon)_+=0$ and $R_1^N(\Omega;u)\ge R_1^{\mathrm{cl}}(\Omega;u)$ by Lemma \ref{lem:kroger}(1); if $u>U_\varepsilon$, then $(u-U_\varepsilon)_+<u$ gives the bound immediately. For the upper bound in (8), define $M_\varepsilon=\max\{1,N_N(\Omega;U_\varepsilon)\}$ and recall $L_{1,0}=1$. For $u\ge U_\varepsilon$ the added term $M_\varepsilon u\ge0$ preserves the inequality, while for $u\in[0,U_\varepsilon]$ every eigenvalue satisfies $(u-\mu_j)_+\le u\,\mathbf 1_{\mu_j\le U_\varepsilon}$, whence $R_1^N(\Omega;u)\le N_N(\Omega;U_\varepsilon)u\le M_\varepsilon L_{1,0}u$, which is at most the right-hand side of (8). $\square$

```{=latex}
\begin{remark}[Non-effectiveness of single-factor constants]\label{rem:noneffective}
```

Because the remainder in (9) is qualitative ($o(\cdot)$), the constants $c_N$, $U_\varepsilon$, and $M_\varepsilon$ produced by Lemma \ref{lem:single} are existential and non-effective, as is the constant $C$ in $(H_N)$ when invoked via Corollary \ref{cor:smooth}. For convex domains, Theorem 1.2 of [FL25] replaces the qualitative remainder in (9) by a non-asymptotic bound in terms of dimension, surface area, and inradius (whose dimension-dependent constant still requires explicit control for numerical use); combined with an explicit bound in $(H_N)$ and an explicit lower bound on the Fourier tail in Lemma \ref{lem:kroger}(2), the argument below would become effective for convex domains, though we do not pursue explicit values here.

```{=latex}
\end{remark}
```

## Exact Aizenman-Lieb lifting {#sec.lifting}

Unlike the Dirichlet deficit in [Per26], where the $(1+\sqrt u)^{-1}$ weight required Jensen's inequality and lost a dimension-dependent factor $\beta_\gamma$, the pure power terms in Lemma \ref{lem:single} lift from $\gamma=1$ to every $\gamma\ge1$ with zero loss via exact Beta integrals.

```{=latex}
\begin{lemma}[Exact Aizenman-Lieb lifting]\label{lem:lift}
```

Under the hypotheses and notation of Lemma \ref{lem:single}, for every $\gamma\ge1$ and every $\tau\ge0$,
$$R_\gamma^N(\Omega;\tau)\ge L_{\gamma,d}|\Omega|\tau^{\gamma+d/2}+c_N L_{\gamma,d-1}\tau^{\gamma+(d-1)/2}, \tag{10}$$
$$R_\gamma^N(\Omega;\tau)\ge L_{\gamma,d}|\Omega|\tau^{\gamma+d/2}+(\kappa-\varepsilon)L_{\gamma,d-1}(\tau-U_\varepsilon)_+^{\gamma+(d-1)/2}, \tag{11}$$
$$R_\gamma^N(\Omega;\tau)\le L_{\gamma,d}|\Omega|\tau^{\gamma+d/2}+(\kappa+\varepsilon)L_{\gamma,d-1}\tau^{\gamma+(d-1)/2}+M_\varepsilon L_{\gamma,0}\tau^\gamma. \tag{12}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.lift
label: PROVED
-->

*Proof of Lemma \ref{lem:lift}.* At $\gamma=1$, inequalities (10)-(12) are precisely (7) and (8). Let $\gamma>1$ and $\tau\ge0$. By the Aizenman-Lieb identity [AL78],
$$(\tau-\lambda)_+^\gamma=\gamma(\gamma-1)\int_0^\tau(\tau-u)^{\gamma-2}(u-\lambda)_+\,du\qquad(\lambda\ge0),$$
where the kernel $(\tau-u)^{\gamma-2}$ is nonnegative and integrable on $(0,\tau)$ for all $\gamma>1$. Summing over $\lambda\in\mathrm{spec}_N\Omega$ yields
$$R_\gamma^N(\Omega;\tau)=\gamma(\gamma-1)\int_0^\tau(\tau-u)^{\gamma-2}R_1^N(\Omega;u)\,du.$$
For any integer $m\ge0$ and any shift $a\ge0$, substituting $u=a+(\tau-a)t$ on $[a,\tau]$ gives, for $\tau>a$,
$$\gamma(\gamma-1)\int_0^\tau(\tau-u)^{\gamma-2}(u-a)_+^{1+m/2}\,du=\gamma(\gamma-1)(\tau-a)^{\gamma+m/2}\int_0^1(1-t)^{\gamma-2}t^{1+m/2}\,dt$$
$$=\frac{\Gamma(\gamma+1)\Gamma(2+m/2)}{\Gamma(\gamma+1+m/2)}(\tau-a)^{\gamma+m/2}=\frac{L_{\gamma,m}}{L_{1,m}}(\tau-a)_+^{\gamma+m/2},$$
where we used $\Gamma(\gamma+1)=\gamma(\gamma-1)\Gamma(\gamma-1)$ and $\Gamma(2)=1$. The same identity holds trivially as $0=0$ when $\tau\le a$. Integrating (7) and (8) against $\gamma(\gamma-1)(\tau-u)^{\gamma-2}\,du$ on $(0,\tau)$ and applying this Beta identity with $m\in\{d,d-1,0\}$ and $a\in\{0,U_\varepsilon\}$ yields (10)-(12). $\square$

## Multinomial iteration on Cartesian powers {#sec.multinomial}

Iterating Lemma \ref{lem:lift} across $m$ copies of $\Omega$ via product slicing (4) and telescoping (3) yields exact binomial lower bounds and an exact trinomial upper bound.

```{=latex}
\begin{lemma}[Multinomial iteration on $\Omega^m$]\label{lem:multinomial}
```

Under the hypotheses and notation of Lemma \ref{lem:single}, for every integer $m\ge0$, every $\gamma\ge1$, and every $\Lambda\ge0$:
$$R_\gamma^N(\Omega^m;\Lambda)\ge\sum_{j=0}^m\binom{m}{j}|\Omega|^{m-j}c_N^j\,L_{\gamma,md-j}\,\Lambda^{\gamma+(md-j)/2}, \tag{13}$$
$$R_\gamma^N(\Omega^m;\Lambda)\ge\sum_{j=0}^m\binom{m}{j}|\Omega|^{m-j}(\kappa-\varepsilon)^j\,L_{\gamma,md-j}\,(\Lambda-jU_\varepsilon)_+^{\gamma+(md-j)/2}, \tag{14}$$
$$R_\gamma^N(\Omega^m;\Lambda)\le\sum_{\substack{a+b+c=m\\a,b,c\ge0}}\frac{m!}{a!\,b!\,c!}|\Omega|^a(\kappa+\varepsilon)^b M_\varepsilon^c\,L_{\gamma,ad+b(d-1)}\,\Lambda^{\gamma+(ad+b(d-1))/2}. \tag{15}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.multinomial
label: PROVED
-->

*Proof of Lemma \ref{lem:multinomial}.* We proceed by induction on $m\ge0$. At $m=0$, $R_\gamma^N(\Omega^0;\Lambda)=\Lambda^\gamma=L_{\gamma,0}\Lambda^\gamma$, matching the single term in each of (13)-(15) (since $0\cdot U_\varepsilon=0$ and $\Lambda\ge0$).

Assume (13)-(15) hold for a given $m\ge0$ and all orders $\gamma'\ge1$ and energies $\Lambda'\ge0$. We verify the inductive step $m\to m+1$ for the shifted lower bound (14) in full detail, showing the exact shift bookkeeping; the unshifted bounds (13) and (15) follow by the same algebra with $U_\varepsilon=0$.

By product slicing (4) on $\Omega^{m+1}=\Omega\times\Omega^m$ and (11) applied at each energy $\Lambda-\nu\ge0$,
$$R_\gamma^N(\Omega^{m+1};\Lambda)=\sum_{\nu\in\mathrm{spec}_N\Omega^m,\ \nu\le\Lambda}R_\gamma^N(\Omega;\Lambda-\nu)$$
$$\ge L_{\gamma,d}|\Omega|\sum_{\nu\le\Lambda}(\Lambda-\nu)^{\gamma+d/2}+(\kappa-\varepsilon)L_{\gamma,d-1}\sum_{\nu\le\Lambda}((\Lambda-\nu)-U_\varepsilon)_+^{\gamma+(d-1)/2}.$$
The first sum is $R_{\gamma+d/2}^N(\Omega^m;\Lambda)$. For the second sum, note that for every $\nu\ge0$, $((\Lambda-\nu)-U_\varepsilon)_+=((\Lambda-U_\varepsilon)_+-\nu)_+$ when $\Lambda\ge U_\varepsilon$, while for $\Lambda<U_\varepsilon$ both sides vanish (since $\gamma+(d-1)/2>0$, even $\nu=0$ contributes $0^{\gamma+(d-1)/2}=0$). Hence the second sum equals $R_{\gamma+(d-1)/2}^N(\Omega^m;(\Lambda-U_\varepsilon)_+)$.

Both orders $\gamma+d/2$ and $\gamma+(d-1)/2$ exceed $1$, so the inductive hypothesis (14) applies to both terms:

- On the first term, $L_{\gamma,d}L_{\gamma+d/2,\,md-j}=L_{\gamma,(m+1)d-j}$ by (3), yielding
$$\sum_{j=0}^m\binom{m}{j}|\Omega|^{m+1-j}(\kappa-\varepsilon)^j L_{\gamma,(m+1)d-j}(\Lambda-jU_\varepsilon)_+^{\gamma+((m+1)d-j)/2}.$$
- On the second term, $L_{\gamma,d-1}L_{\gamma+(d-1)/2,\,md-j}=L_{\gamma,(m+1)d-(j+1)}$ by (3), and for all $\Lambda\ge0$, $U_\varepsilon\ge0$, and $j\ge0$ the positive-part shifts compose identically:
$$\big((\Lambda-U_\varepsilon)_+-jU_\varepsilon\big)_+=\big(\Lambda-(j+1)U_\varepsilon\big)_+$$
(if $\Lambda\le U_\varepsilon$ both sides are $0$; if $\Lambda>U_\varepsilon$ both equal $(\Lambda-(j+1)U_\varepsilon)_+$). Setting $r=j+1$ (so $r$ runs from $1$ to $m+1$ and $m-j=(m+1)-r$), the second term becomes
$$\sum_{r=1}^{m+1}\binom{m}{r-1}|\Omega|^{m+1-r}(\kappa-\varepsilon)^r L_{\gamma,(m+1)d-r}(\Lambda-rU_\varepsilon)_+^{\gamma+((m+1)d-r)/2}.$$

Adding the two sums and using Pascal's identity $\binom{m}{r}+\binom{m}{r-1}=\binom{m+1}{r}$ gives (14) for $m+1$, with shift $rU_\varepsilon$ on the term carrying $r$ surface factors. Setting $U_\varepsilon=0$ and replacing $\kappa-\varepsilon$ by $c_N$ yields (13). For (15), applying (12) gives three terms of orders $\gamma+d/2$, $\gamma+(d-1)/2$, and $\gamma$, whose $L$-factors telescope via (3) (using $L_{\gamma,0}=1$ on the third term) and whose coefficients combine by the trinomial Pascal identity $\frac{m!}{(a-1)!b!c!}+\frac{m!}{a!(b-1)!c!}+\frac{m!}{a!b!(c-1)!}=\frac{(m+1)!}{a!b!c!}$ (omitting any term with a negative factorial argument). $\square$

## Gamma ratios and the Master Upper Bound {#sec.master}

To compare the $L_{\gamma,D-k}$ terms against $L_{\gamma,D}$ uniformly in dimension $D$ and collapse the trinomial (15) into a single $m$-th power, we use two elementary consequences of the logarithmic convexity of the Gamma function.

```{=latex}
\begin{lemma}[Gamma ratios and Master Upper Bound]\label{lem:gamma}
```

1. For every real $x>0$ and $0\le t<x-1$,
$$(x-t-1)^t\le\frac{\Gamma(x)}{\Gamma(x-t)}\le x^t. \tag{16}$$
Consequently, for every $\gamma\ge1$, integer $D\ge0$, and integer $0\le k\le D$,
$$\big(2\pi(D-k+2\gamma)\big)^{k/2}\le\frac{L_{\gamma,D-k}}{L_{\gamma,D}}\le\big(2\pi(D+2\gamma+2)\big)^{k/2}. \tag{17}$$
2. *(Master Upper Bound.)* Under the hypotheses of Lemma \ref{lem:single}, for every integer $m\ge0$, every $\gamma\ge1$, and every $\Lambda>0$,
$$R_\gamma^N(\Omega^m;\Lambda)\le R_\gamma^{\mathrm{cl}}(\Omega^m;\Lambda)\,\big(1+\eta_{\gamma,m}(\Lambda)+\zeta_{\gamma,m}(\Lambda)\big)^m, \tag{18}$$
where
$$\eta_{\gamma,m}(\Lambda)=\frac{(\kappa+\varepsilon)\sqrt{2\pi(md+2\gamma+2)}}{|\Omega|\sqrt\Lambda},\qquad\zeta_{\gamma,m}(\Lambda)=\frac{M_\varepsilon}{|\Omega|}\left(\frac{2\pi(md+2\gamma+2)}{\Lambda}\right)^{d/2}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.gamma
label: PROVED
-->

*Proof of Lemma \ref{lem:gamma}.* Let $\phi(s)=\ln\Gamma(s)$ on $(0,\infty)$. By Hölder's inequality on $\Gamma(s)=\int_0^\infty u^{s-1}e^{-u}\,du$, $\phi$ is convex and smooth, so $\phi'$ is nondecreasing. Since $\phi(s+1)-\phi(s)=\ln s$, convexity gives for every $s>0$ that $\phi'(s)\le\phi(s+1)-\phi(s)=\ln s$, and for every $s>1$ that $\phi'(s)\ge\phi(s)-\phi(s-1)=\ln(s-1)$. Putting $y=x-t>1$ and integrating $\phi'(s)$ over $[y,y+t]$ gives
$$t\ln(y-1)\le\int_y^{y+t}\phi'(s)\,ds=\ln\frac{\Gamma(x)}{\Gamma(x-t)}\le t\ln x,$$
which is (16). Substituting $x=\gamma+1+D/2$ and $t=k/2$ (so $x-t=\gamma+1+(D-k)/2\ge2>1$) into $L_{\gamma,D-k}/L_{\gamma,D}=(4\pi)^{k/2}\Gamma(x)/\Gamma(x-t)$ yields (17).

For part 2, put $D=md$ in (15). Each triple $(a,b,c)$ with $a+b+c=m$ satisfies $ad+b(d-1)=D-k$ with $k=b+cd\in\{0,\dots,D\}$ and $|\Omega|^a/|\Omega|^m=|\Omega|^{-b-c}$. Dividing (15) by $R_\gamma^{\mathrm{cl}}(\Omega^m;\Lambda)=L_{\gamma,D}|\Omega|^m\Lambda^{\gamma+D/2}$ and applying the upper bound in (17) gives
$$\frac{R_\gamma^N(\Omega^m;\Lambda)}{R_\gamma^{\mathrm{cl}}(\Omega^m;\Lambda)}\le\sum_{a+b+c=m}\frac{m!}{a!\,b!\,c!}\,1^a\big(\eta_{\gamma,m}(\Lambda)\big)^b\big(\zeta_{\gamma,m}(\Lambda)\big)^c=\big(1+\eta_{\gamma,m}(\Lambda)+\zeta_{\gamma,m}(\Lambda)\big)^m$$
by the multinomial theorem. $\square$

We also record two elementary lower bounds for truncated binomial sums.

```{=latex}
\begin{lemma}[Truncated binomial lower bounds]\label{lem:binomial}
```

1. For every integer $n\ge1$ and real $y\ge0$,
$$\sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{j}y^j\ge\frac12\big(1+\min(y,1)\big)^n. \tag{19}$$
2. For every integer $n\ge1$, integer $J\ge1$, and real $z\ge0$,
$$\sum_{j=0}^{\min(J,n)}\binom{n}{j}z^j\ge(1+z)^n\left(1-\frac{nz}{J}\right). \tag{20}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.binomial
label: PROVED
-->

*Proof of Lemma \ref{lem:binomial}.* For part 1, put $u=\min(y,1)\in[0,1]$. Then $y^j\ge u^j$, and for every $0\le j\le\lfloor n/2\rfloor$ we have $n-j\ge j$ and hence $u^j\ge u^{n-j}$ while $\binom{n}{j}=\binom{n}{n-j}$. Pairing $j$ with $n-j$ gives $2\sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{j}u^j\ge\sum_{j=0}^n\binom{n}{j}u^j=(1+u)^n$ (when $n$ is even, the central term $j=n/2$ is counted twice on the left and is nonnegative).

For part 2, if $J\ge n$ then the left side equals $(1+z)^n$, which is at least the right side since $nz/J\ge0$ (with equality at $z=0$). If $1\le J<n$, then
$$\sum_{j=J+1}^n\binom{n}{j}z^j\le\sum_{j=J+1}^n\frac{j}{J}\binom{n}{j}z^j\le\frac1J\sum_{j=1}^n j\binom{n}{j}z^j=\frac{nz}{J}(1+z)^{n-1}\le\frac{nz}{J}(1+z)^n.$$
Subtracting this tail from $\sum_{j=0}^n\binom{n}{j}z^j=(1+z)^n$ gives (20). $\square$

# Proof of the tensor-power theorem {#sec.proof}

Let $\Omega\subset\mathbb R^d$ ($d\ge2$) satisfy $(H_N)$. Fix $\varepsilon=\kappa/40$, so that
$$\kappa-\varepsilon=0.975\,\kappa,\qquad\kappa+\varepsilon=1.025\,\kappa.$$
Let $c_N$, $U_\varepsilon$, and $M_\varepsilon$ be the (non-effective) constants provided by Lemma \ref{lem:single} for this choice of $\varepsilon$, and define the $\Omega$-dependent constants
$$\kappa_*=\frac{\kappa\sqrt{2\pi d}}{|\Omega|}>0,\qquad c_*=\frac{c_N\sqrt{2\pi d}}{|\Omega|}>0,\qquad C_L=\frac{4\sqrt2}{c_*}, \tag{21}$$
$$S_0=\frac{40}{\kappa_*},\qquad A=S_0^{-2}=\frac{\kappa_*^2}{1600}.$$
At $\Lambda=0$, the zero eigenvalue $\mu_0=0$ gives $N_N(\Omega^n;0)\ge1>0=W(\Omega^n;0)$ for every $n\ge1$. For $\Lambda>0$ and $n\ge2$, introduce the scale variable $S$ (with units of inverse square root of energy) and the dimensionless combination $X$:
$$S=\frac{n^{3/2}}{\sqrt\Lambda},\qquad X=\kappa_* S.$$
We partition $(0,\infty)$ into three closed-endpoint regimes (Figure \ref{fig:regimes}, left):

- **Regime A1 (low energies):** $S\ge C_L\ln n$, i.e. $0<\Lambda\le n^3/(C_L\ln n)^2$.
- **Regime A2 (the logarithmic window):** $S_0\le S\le C_L\ln n$, i.e. $n^3/(C_L\ln n)^2\le\Lambda\le An^3$ (if $C_L\ln n<S_0$, this interval is empty and Regimes A1 and B already overlap and cover all $\Lambda>0$).
- **Regime B (high energies):** $0<S\le S_0$, i.e. $\Lambda\ge An^3$.

The transition between these regimes is continuous in the parameters $(n,\Lambda)$, as shown in Figure \ref{fig:regimes} (left), while the right panel displays the rapid exponential separation in the intermediate window.

![Left: schematic diagram of the three regimes of the proof in the $(n,\Lambda)$ plane with $A=1$ and $C_L=1$ on logarithmic axes (drawn on $n\le10^4$ for visual clarity, below the $n\ge16000$ range where $X\ge40$ and (A2-4) hold simultaneously). Right: in Regime A2, the certified lower bound $0.96X-\ln(4X)$ on $\ln(N_N/W)$ (solid blue, left axis) and the upper-to-lower Riesz ratio bound $\log_{10}(4e^{0.1-0.16X})$ (dashed orange, right axis) across $X=\kappa_*S\ge40$.\label{fig:regimes}](figures/fig1_regimes.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Left panel: a schematic log-log plot with number of factors n from 10 to 10^4 on the horizontal axis (below the n >= 16000 regime where X >= 40 and (A2-4) hold simultaneously) and energy Lambda from 1 to 10^14 on the vertical axis. A solid diagonal line Lambda = A n^3 and a dashed curve Lambda = n^3 / (C_L ln n)^2 split the plane into three shaded bands: light peach on top labelled Regime B one-factor slicing, light green in the narrow middle wedge labelled Regime A2 two-point Markov, and light blue at the bottom labelled Regime A1 global Markov. Right panel: a dual-axis plot with dimensionless parameter X = kappa_* S from 40 to 120 on the horizontal axis. The solid blue curve rises smoothly (slightly curved, 0.96 X - ln(4 X)) from just above 33.3 at X = 40 to about 109 at X = 120 on the left axis (certified ln(N_N/W) lower bound). The dashed orange curve falls linearly from about -2.13 at X = 40 to about -7.7 at X = 120 on the right axis (log10 upper/lower bound), staying strictly below the dotted orange horizontal threshold at -2 (10^-2).
-->

We analyze the three regimes in turn, starting from low energies.

## Regime A1: low energies {#sec.A1}

Assume $n\ge\max\{9,d+2\}$ and $S\ge C_L\ln n$. Since $(\Lambda-\mu)_+\le\Lambda\,\mathbf 1_{\mu\le\Lambda}$ for every $\mu\ge0$, Markov's inequality gives $N_N(\Omega^n;\Lambda)\ge R_1^N(\Omega^n;\Lambda)/\Lambda$. Because $L_{1,nd}/L_{0,nd}=1/(1+nd/2)=2/(nd+2)$, we have $R_1^{\mathrm{cl}}(\Omega^n;\Lambda)/(\Lambda W(\Omega^n;\Lambda))=2/(nd+2)$.

Applying the global binomial lower bound (13) at $\gamma=1$, $m=n$ and retaining only the terms $0\le j\le\lfloor n/2\rfloor$,
$$\frac{R_1^N(\Omega^n;\Lambda)}{R_1^{\mathrm{cl}}(\Omega^n;\Lambda)}\ge\sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{j}\left(\frac{c_N}{|\Omega|\sqrt\Lambda}\right)^j\frac{L_{1,nd-j}}{L_{1,nd}}.$$
For $0\le j\le\lfloor n/2\rfloor$ and $d\ge2$, Lemma \ref{lem:gamma}(1) gives
$$\frac{L_{1,nd-j}}{L_{1,nd}}\ge\big(2\pi(nd-j+2)\big)^{j/2}\ge\big(2\pi(nd-n/2)\big)^{j/2}\ge(\pi nd)^{j/2},$$
since $d-1/2\ge d/2$. Setting
$$y=\frac{c_N\sqrt{\pi nd}}{|\Omega|\sqrt\Lambda}=\frac{c_*}{\sqrt2}\frac{S}{n},$$
the Regime A1 condition $S\ge C_L\ln n=(4\sqrt2/c_*)\ln n$ implies $y\ge(4\ln n)/n$. By Lemma \ref{lem:binomial}(1),
$$\frac{N_N(\Omega^n;\Lambda)}{W(\Omega^n;\Lambda)}\ge\frac{2}{nd+2}\cdot\frac12\big(1+\min(y,1)\big)^n=\frac{1}{nd+2}\big(1+\min(y,1)\big)^n.$$
For every $u\in[0,1]$, concavity of $\ln(1+u)$ gives $\ln(1+u)\ge(\ln2)u\ge\frac12 u$, so
$$\big(1+\min(y,1)\big)^n\ge\exp\Big(\frac n2\min(y,1)\Big)\ge\exp\big(\min(2\ln n,\,n/2)\big)=\min\big(n^2,\,e^{n/2}\big).$$
For $n\ge\max\{9,d+2\}$, we have $e^{n/2}>n^2$ (since $e^{4.5}>90>81$ and $\frac{d}{dx}(x/2-2\ln x)>0$ for $x>4$) and $n^2\ge n(d+2)=nd+2n>nd+2$. Hence $N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)$ throughout Regime A1.

## Regime A2: the logarithmic window {#sec.A2}

Assume now that $n\ge200$ and $S_0\le S\le C_L\ln n$, so that $X=\kappa_*S\in[40,\kappa_*C_L\ln n]$. For any $0<\Lambda_1<\Lambda$, the piecewise-linear function $\mu\mapsto(\Lambda-\mu)_+-(\Lambda_1-\mu)_+$ vanishes for $\mu>\Lambda$ and is at most $\Lambda-\Lambda_1$ everywhere, yielding the two-point Markov lower bound
$$N_N(\Omega^n;\Lambda)\ge\frac{R_1^N(\Omega^n;\Lambda)-R_1^N(\Omega^n;\Lambda_1)}{\Lambda-\Lambda_1}. \tag{22}$$
We choose the energy-adaptive step
$$K=\frac12 X=\frac12\kappa_*S,\qquad\alpha=\frac{K}{nd},\qquad\Lambda_1=(1-\alpha)\Lambda.$$
Suppose $n$ satisfies the four asymptotic conditions (in terms of the non-effective constants of $\Omega$):
$$\frac{\kappa_*C_L\ln n}{2nd}\le\frac{1}{200}, \tag{A2-1}$$
$$\frac{4\pi d C_L^2(\ln n)^2}{n^2}\le1\qquad\text{and}\qquad\frac{4\pi d C_L^2 M_\varepsilon(\ln n)^2}{|\Omega|\,n}\le0.1, \tag{A2-2}$$
$$\Big(1+\frac{nd}{2}\Big)\frac{U_\varepsilon C_L^2(\ln n)^2}{100\,n^2}\le\frac12, \tag{A2-3}$$
$$\frac{200\,\kappa_*C_L\ln n}{n}\le\frac12. \tag{A2-4}$$
(Note that (A2-4) in fact implies $\alpha\le1/(800d)\le1/1600$, which is stronger than (A2-1); we display (A2-1) explicitly to keep the step-size bound transparent.) Under (A2-1), $0<\alpha\le1/200$, so $\Lambda_1\in[\frac{199}{200}\Lambda,\Lambda)$.

*Upper bound at $\Lambda_1$.* Apply the Master Upper Bound (18) at $\gamma=1$, $m=n$, and energy $\Lambda_1=(1-\alpha)\Lambda$:
$$R_1^N(\Omega^n;\Lambda_1)\le R_1^{\mathrm{cl}}(\Omega^n;\Lambda_1)\big(1+\eta_{1,n}(\Lambda_1)+\zeta_{1,n}(\Lambda_1)\big)^n.$$
For the classical factor, $1-\alpha\le e^{-\alpha}$ yields
$$\frac{R_1^{\mathrm{cl}}(\Omega^n;\Lambda_1)}{R_1^{\mathrm{cl}}(\Omega^n;\Lambda)}=(1-\alpha)^{1+nd/2}\le\exp\Big(-\alpha\cdot\frac{nd}{2}\Big)=e^{-K/2}=e^{-0.25X}.$$
For the $\eta$-term, spelling out the $(nd+4)/(1-\alpha)$ correction explicitly,
$$\eta_{1,n}(\Lambda_1)=\frac{1.025\,\kappa\sqrt{2\pi(nd+4)}}{|\Omega|\sqrt{(1-\alpha)\Lambda}}=1.025\,\kappa_*\frac{S}{n}\sqrt{\frac{1+4/(nd)}{1-\alpha}}.$$
Since $n\ge200$, $d\ge2$ (so $nd\ge400$), and $\alpha\le1/200$, we have $\sqrt{\frac{1+4/(nd)}{1-\alpha}}\le\sqrt{\frac{1.01}{0.995}}<1.0076$, whence $1.025\cdot1.0076<1.033<1.035$ and
$$n\,\eta_{1,n}(\Lambda_1)\le1.035\,X.$$
For the $\zeta$-term, the same bounds give
$$\frac{2\pi(nd+4)}{(1-\alpha)\Lambda}\le\frac{2\pi\cdot1.01}{0.995}\frac{nd}{\Lambda}<\frac{4\pi d S^2}{n^2}\le\frac{4\pi d C_L^2(\ln n)^2}{n^2}\le1$$
by the first part of (A2-2). Since $d/2\ge1$, raising a number in $[0,1]$ to the power $d/2$ does not increase it, and the second part of (A2-2) gives
$$n\,\zeta_{1,n}(\Lambda_1)=\frac{nM_\varepsilon}{|\Omega|}\left(\frac{2\pi(nd+4)}{(1-\alpha)\Lambda}\right)^{d/2}\le\frac{4\pi d C_L^2 M_\varepsilon(\ln n)^2}{|\Omega|\,n}\le0.1.$$
Using $(1+t)^n\le e^{nt}$, we obtain
$$R_1^N(\Omega^n;\Lambda_1)\le e^{-0.25X+1.035X+0.1}R_1^{\mathrm{cl}}(\Omega^n;\Lambda)\le e^{0.1}e^{0.80X}R_1^{\mathrm{cl}}(\Omega^n;\Lambda). \tag{23}$$

*Lower bound at $\Lambda$.* Set $J=\lfloor n/100\rfloor$. Since $n\ge200$, we have $J\ge\frac{n}{100}-1\ge\frac{n}{200}\ge1$. Truncating the shifted $\varepsilon$-tight lower bound (14) at $\gamma=1$, $m=n$ to $0\le j\le J$,
$$\frac{R_1^N(\Omega^n;\Lambda)}{R_1^{\mathrm{cl}}(\Omega^n;\Lambda)}\ge\sum_{j=0}^J\binom{n}{j}\left(\frac{0.975\,\kappa}{|\Omega|\sqrt\Lambda}\right)^j\frac{L_{1,nd-j}}{L_{1,nd}}\left(1-\frac{jU_\varepsilon}{\Lambda}\right)_+^{1+(nd-j)/2}.$$
We bound the shift loss and the Gamma ratio uniformly for $0\le j\le J$:

1. *Shift loss:* Because $j\le J\le n/100$ and $S\le C_L\ln n$,
$$\frac{jU_\varepsilon}{\Lambda}\le\frac{J U_\varepsilon}{\Lambda}\le\frac{U_\varepsilon S^2}{100\,n^2}\le\frac{U_\varepsilon C_L^2(\ln n)^2}{100\,n^2}.$$
By (A2-3), $(1+nd/2)(J U_\varepsilon/\Lambda)\le1/2$, so $jU_\varepsilon/\Lambda<1$ and Bernoulli's inequality $(1-t)^p\ge1-pt$ ($t\in[0,1]$, $p\ge1$) yields
$$\left(1-\frac{jU_\varepsilon}{\Lambda}\right)^{1+(nd-j)/2}\ge\left(1-\frac{J U_\varepsilon}{\Lambda}\right)^{1+nd/2}\ge1-\Big(1+\frac{nd}{2}\Big)\frac{J U_\varepsilon}{\Lambda}\ge\frac12.$$
2. *Gamma ratio:* By (17) with $D=nd$, $\gamma=1$, and $j\le n/100$, since $d\ge2$ implies $nd-j+2>nd(1-\frac{1}{200})=0.995\,nd$,
$$\frac{0.975\,\kappa\sqrt{2\pi(nd-j+2)}}{|\Omega|\sqrt\Lambda}\ge0.975\sqrt{0.995}\,\kappa_*\frac{S}{n}>0.9725\,\frac{X}{n}=:z.$$
Applying Lemma \ref{lem:binomial}(2) with this $z$ and using $J\ge n/200$ together with (A2-4),
$$\frac{nz}{J}\le\frac{200\cdot0.9725\,X}{n}<\frac{200\,\kappa_*C_L\ln n}{n}\le\frac12,$$
so $1-nz/J>\frac12$ strictly (even on the equality case of (A2-4)). Furthermore, $z=0.9725\,X/n<1/400$, so $\ln(1+z)\ge z-z^2/2=z(1-z/2)$ gives
$$n\ln(1+z)\ge0.9725\Big(1-\frac{1}{800}\Big)X>0.971\,X>0.96\,X.$$
Combining the shift factor $\frac12$, the tail factor $1-nz/J>\frac12$, and $(1+z)^n>e^{0.96X}$ yields
$$R_1^N(\Omega^n;\Lambda)>\frac14\,e^{0.96X}R_1^{\mathrm{cl}}(\Omega^n;\Lambda). \tag{24}$$

*Comparison.* Dividing (23) by (24), for every $X\ge40$ we have
$$\frac{R_1^N(\Omega^n;\Lambda_1)}{R_1^N(\Omega^n;\Lambda)}<4e^{0.1-0.16X}\le4e^{-6.3}<0.0074<0.01.$$
Hence $R_1^N(\Omega^n;\Lambda)-R_1^N(\Omega^n;\Lambda_1)>0.99\,R_1^N(\Omega^n;\Lambda)>\frac12 R_1^N(\Omega^n;\Lambda)>\frac18 e^{0.96X}R_1^{\mathrm{cl}}(\Omega^n;\Lambda)$. Since $\Lambda-\Lambda_1=\alpha\Lambda=\frac{X}{2nd}\Lambda$ and $R_1^{\mathrm{cl}}(\Omega^n;\Lambda)=\frac{2}{nd+2}\Lambda W(\Omega^n;\Lambda)$, we have
$$\frac{R_1^{\mathrm{cl}}(\Omega^n;\Lambda)}{\Lambda-\Lambda_1}=\frac{4nd}{nd+2}\frac{1}{X}W(\Omega^n;\Lambda)>\frac{2}{X}W(\Omega^n;\Lambda).$$
Substituting into (22) yields
$$N_N(\Omega^n;\Lambda)>\frac{e^{0.96X}}{4X}\,W(\Omega^n;\Lambda). \tag{25}$$
Because $X\mapsto 0.96X-\ln(4X)$ is strictly increasing on $[40,\infty)$, the prefactor in (25) is at least $e^{38.4}/160>2.9\times10^{14}>1$ throughout Regime A2 (with equality at $X=40$; Figure \ref{fig:regimes}, right). Hence $N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)$ in Regime A2.

## Regime B: high energies {#sec.B}

Assume now that $n\ge2$ and $\Lambda\ge An^3$, i.e. $0<S\le S_0=40/\kappa_*$. By product slicing (4) on $\Omega^n=\Omega\times\Omega^{n-1}$ at $\gamma=0$ and hypothesis $(H_N)$ on the peeled factor,
$$N_N(\Omega^n;\Lambda)=\sum_{\nu\in\mathrm{spec}_N\Omega^{n-1},\ \nu\le\Lambda}N_N(\Omega;\Lambda-\nu)\ge L_{0,d}|\Omega|R_{d/2}^N(\Omega^{n-1};\Lambda)-C\,R_{(d-1)/2}^N(\Omega^{n-1};\Lambda). \tag{26}$$
Define the boundary-scale comparison function
$$B_n(\Lambda)=L_{0,nd-1}|\Omega|^{n-1}\Lambda^{(nd-1)/2}>0.$$

*Main term.* Because $d\ge2$, we have $\gamma=d/2\ge1$, so the global binomial lower bound (13) applies to $R_{d/2}^N(\Omega^{n-1};\Lambda)$. Retaining only the $j=0$ and $j=1$ terms (all terms $j\ge2$ are nonnegative) and applying telescoping (3) twice ($L_{0,d}L_{d/2,(n-1)d}=L_{0,nd}$ and $L_{0,d}L_{d/2,(n-1)d-1}=L_{0,nd-1}$),
$$\begin{aligned}
L_{0,d}|\Omega|R_{d/2}^N(\Omega^{n-1};\Lambda)&\ge L_{0,nd}|\Omega|^n\Lambda^{nd/2}+(n-1)c_N L_{0,nd-1}|\Omega|^{n-1}\Lambda^{(nd-1)/2}\\
&=W(\Omega^n;\Lambda)+(n-1)c_N B_n(\Lambda).
\end{aligned} \tag{27}$$

*Remainder term for $d=2$: elementary half-order comparison.* When $d\ge3$, the remainder order $(d-1)/2$ is at least $1$, so the Master Upper Bound (18) applies directly. When $d=2$, the remainder order is $1/2<1$, and as noted in the introduction no global constant bound $R_{1/2}^N\le c\,R_{1/2}^{\mathrm{cl}}$ can hold near $\Lambda=0^+$. On $\Lambda\ge An^3$, however, we only need the following self-contained elementary AM-GM reduction to order $\gamma=1$.

```{=latex}
\begin{lemma}[Elementary half-order comparison]\label{lem:half}
```

Let $U\subset\mathbb R^D$ ($D\ge2$) be any bounded nonempty open set with discrete Neumann spectrum. Then for every $\Lambda>0$,
$$R_{1/2}^N(U;\Lambda)\le\frac{\sqrt D}{2\sqrt\Lambda}\,R_1^N\Big(U;\Big(1+\frac1D\Big)\Lambda\Big). \tag{28}$$
Moreover, the classical ratio $q(D)$ defined by $\frac{\sqrt D}{2\sqrt\Lambda}R_1^{\mathrm{cl}}(U;(1+1/D)\Lambda)=q(D)R_{1/2}^{\mathrm{cl}}(U;\Lambda)$ satisfies
$$q(D)=\sqrt{\frac D\pi}\,\frac{\Gamma(\frac D2+\frac32)}{\Gamma(\frac D2+2)}\Big(1+\frac1D\Big)^{1+D/2}<\frac32\qquad\text{for all }D\ge2. \tag{29}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.half
label: PROVED
-->

*Proof of Lemma \ref{lem:half}.* Set $s=1/D>0$. For every $x\ge0$, we claim
$$(1-x)_+^{1/2}\le\frac{(1+s-x)_+}{2\sqrt s}.$$
Indeed, if $x>1$ the left side is $0$ while the right side is nonnegative; if $0\le x\le1$, the arithmetic-geometric mean inequality gives $2\sqrt{s(1-x)}\le s+(1-x)=1+s-x$. Multiplying by $\sqrt\Lambda$, setting $x=\mu_j/\Lambda$ (including $\mu_0=0$), and summing over all eigenvalues $\mu_j\in\mathrm{spec}_N U$ yields (28).

For (29), substituting $L_{1,D}/L_{1/2,D}=\frac{\Gamma(2)}{\Gamma(3/2)}\frac{\Gamma(D/2+3/2)}{\Gamma(D/2+2)}=\frac{2}{\sqrt\pi}\frac{\Gamma(D/2+3/2)}{\Gamma(D/2+2)}$ gives the explicit formula for $q(D)$. By logarithmic convexity of $\Gamma$ at $x=\frac D2+1$, $\Gamma(x+\frac12)^2\le\Gamma(x)\Gamma(x+1)=\Gamma(x+1)^2/x$, so $\Gamma(\frac D2+\frac32)/\Gamma(\frac D2+2)\le\sqrt{2/(D+2)}$. Since $(1+1/D)^{D/2}<e^{1/2}$ and $\frac{D}{D+2}(1+1/D)^2=\frac{(D+1)^2}{D(D+2)}=1+\frac{1}{D(D+2)}\le\frac98$ for all $D\ge2$, we obtain
$$q(D)<\sqrt{\frac{2}{\pi}}\cdot\sqrt{\frac98}\cdot e^{1/2}=\frac{3e^{1/2}}{2\sqrt{\pi}}<1.40<\frac32.\qquad\square$$

*Uniform remainder bound for all $d\ge2$.* We bound $C\,R_{(d-1)/2}^N(\Omega^{n-1};\Lambda)$ uniformly for $n\ge2$ and $\Lambda\ge An^3$ in both cases.

- *Case $d\ge3$:* Put $\gamma_0=(d-1)/2\ge1$ and $m=n-1\ge1$. By telescoping (3), $L_{0,d-1}L_{\gamma_0,(n-1)d}=L_{0,nd-1}$, so $R_{\gamma_0}^{\mathrm{cl}}(\Omega^{n-1};\Lambda)=B_n(\Lambda)/L_{0,d-1}$. Since $(n-1)d+2\gamma_0+2=nd+1\le 2nd$ for all $n\ge2$, we have on $\Lambda\ge An^3$ (where $S\le S_0=40/\kappa_*$) that
$$(n-1)\eta_{\gamma_0,n-1}(\Lambda)\le n\,\frac{1.025\,\kappa\sqrt{2\pi(2nd)}}{|\Omega|\sqrt\Lambda}=1.025\sqrt2\,\kappa_*S\le 41\sqrt2,$$
and, since $d/2\ge3/2$,
$$(n-1)\zeta_{\gamma_0,n-1}(\Lambda)\le\frac{M_\varepsilon}{|\Omega|}n\left(\frac{4\pi nd}{An^3}\right)^{d/2}=\frac{M_\varepsilon}{|\Omega|}\left(\frac{4\pi d}{A}\right)^{d/2}n^{1-d}\le\frac{M_\varepsilon}{|\Omega|}\left(\frac{4\pi d}{A}\right)^{d/2}2^{1-d}=:Z_d(\Omega).$$
Applying the Master Upper Bound (18) and $(1+t)^{n-1}\le e^{(n-1)t}$ gives
$$C\,R_{(d-1)/2}^N(\Omega^{n-1};\Lambda)\le C_{\mathrm{rem}}\,B_n(\Lambda),\qquad C_{\mathrm{rem}}=\frac{C}{L_{0,d-1}}\exp\big(41\sqrt2+Z_d(\Omega)\big). \tag{30}$$
- *Case $d=2$:* Put $D=2(n-1)\ge2$ and $\widetilde\Lambda=(1+1/D)\Lambda>\Lambda\ge An^3$. Applying Lemma \ref{lem:half} to $U=\Omega^{n-1}$ followed by the Master Upper Bound (18) at $\gamma=1$, $m=n-1$, and energy $\widetilde\Lambda$ yields
$$R_{1/2}^N(\Omega^{n-1};\Lambda)\le q(D)\big(1+\eta_{1,n-1}(\widetilde\Lambda)+\zeta_{1,n-1}(\widetilde\Lambda)\big)^{n-1}R_{1/2}^{\mathrm{cl}}(\Omega^{n-1};\Lambda).$$
By telescoping (3), $R_{1/2}^{\mathrm{cl}}(\Omega^{n-1};\Lambda)=B_n(\Lambda)/L_{0,1}$. Here $(n-1)d+2(1)+2=2n+2\le 3n$ for all $n\ge2$. Since $\widetilde\Lambda>\Lambda\ge An^3$ and $\kappa_*=\kappa\sqrt{4\pi}/|\Omega|$,
$$(n-1)\eta_{1,n-1}(\widetilde\Lambda)\le n\,\frac{1.025\,\kappa\sqrt{6\pi n}}{|\Omega|\sqrt\Lambda}=1.025\sqrt{\frac32}\,\kappa_*S\le 41\sqrt{\frac32}<51,$$
$$(n-1)\zeta_{1,n-1}(\widetilde\Lambda)\le n\,\frac{M_\varepsilon}{|\Omega|}\frac{6\pi n}{\Lambda}\le\frac{6\pi M_\varepsilon}{|\Omega|An}\le\frac{3\pi M_\varepsilon}{|\Omega|A}=:Z_2(\Omega).$$
Using $q(D)<\frac32$ from (29) and $(1+t)^{n-1}\le e^{(n-1)t}$, we obtain
$$C\,R_{1/2}^N(\Omega^{n-1};\Lambda)\le C_{\mathrm{rem}}\,B_n(\Lambda),\qquad C_{\mathrm{rem}}=\frac{3C}{2L_{0,1}}\exp\big(51+Z_2(\Omega)\big). \tag{31}$$

In both cases $C_{\mathrm{rem}}$ depends only on $\Omega$ (and its non-effective constants), not on $n$ or $\Lambda$. Combining (26), (27), and (30)-(31) gives
$$N_N(\Omega^n;\Lambda)\ge W(\Omega^n;\Lambda)+\big((n-1)c_N-C_{\mathrm{rem}}\big)B_n(\Lambda)>W(\Omega^n;\Lambda)$$
whenever $n>1+C_{\mathrm{rem}}/c_N$. This settles Regime B.

## Threshold conditions in terms of non-effective constants {#sec.threshold}

Putting Regimes A1, A2, and B together, Theorem \ref{thm:main} holds for every integer $n\ge n_0(\Omega)$, where $n_0(\Omega)$ is any integer satisfying $n_0\ge\max\{200,d+2\}$, $n_0>1+C_{\mathrm{rem}}/c_N$, and such that every $n\ge n_0$ obeys the four inequalities (A2-1)-(A2-4). Because the left-hand sides of (A2-1)-(A2-4) are $O((\ln n)/n)$ or $O((\ln n)^2/n)$ as $n\to\infty$, all four inequalities hold for all sufficiently large $n$, so a finite integer $n_0(\Omega)$ exists. As noted in Remark \ref{rem:noneffective}, $n_0(\Omega)$ is an existential threshold expressed in terms of the non-effective constants $(c_N,M_\varepsilon,U_\varepsilon,C)$ of $\Omega$ and is not effective in general. This completes the proof of Theorem \ref{thm:main}. $\square$

# Formal verification and numerical checks {#sec.checks}

## What the Lean project contains {#sec.lean}

The directory `lean/` is a Lean 4 project on Mathlib `v4.36.0` (`leanprover/lean4:v4.36.0`). It compiles cleanly (`lake build`, 18,264 jobs, exit 0) with zero `sorry`, zero `admit`, zero `native_decide`, and without custom axioms: across all 79 public theorem declarations in `lean/NeumannTensorPowerPolya/AxiomAudit.lean` (79 audited out of 79 public theorems), `#print axioms` reports that each theorem uses exactly the three standard axioms `[propext, Classical.choice, Quot.sound]`, and an independent kernel replay with `leanchecker` exits 0. Alongside `lean/NeumannTensorPowerPolya.lean`, six submodules under `lean/NeumannTensorPowerPolya/` cover the proof:

- `WeylConstants.lean`: defines `L`, `weyl`, `rieszCl`, and `boundaryUnit`, and proves `L_mul` (3), the Regime B and mixed-product telescoping identities (`L_regimeB_main`, `L_regimeB_j1`, `L_regimeB_rem`, `L_mixed_product`), two-sided Gamma ratio bounds (Lemma \ref{lem:gamma}(1) and `sqrt_half_L_one_div_L_half_le`), and Beta-integral lifting (`beta_integral_lifting`).
- `RieszConvolution.lean`: verifies finite discrete-spectrum Markov bounds, half-order AM-GM, positive-order Riesz product slicing (`discrete_product_slice`), filtered count product slicing (`discrete_count_product_slice`, implementing (4) at $\gamma=0$), and strict zero-slice Laptev lifting (`discrete_laptev_slice_strict`); proves Aizenman-Lieb lifting (`lift_lower_two`, `lift_upper_three`, Lemma \ref{lem:lift}), binomial and trinomial iterations (`binomial_lower_iter`, `global_binomial_lower`, `eps_binomial_lower`, `trinomial_upper_iter`, Lemma \ref{lem:multinomial}), `master_upper_bound` (Lemma \ref{lem:gamma}(2)), and truncated binomial bounds (Lemma \ref{lem:binomial}).
- `RegimeA.lean` and `RegimeB.lean`: prove strict $W(\Omega^n;\Lambda)<N_N(\Omega^n;\Lambda)$ in `regime_A1`, `regime_A2`, and `regime_B` (using strict $C_{\mathrm{rem}}<(n-1)c_N$), together with `exists_n_regimeA2` ($n_{\mathrm{A2}}\ge200$), `regime_B_main_lower`, `regime_B_rem_ge3`, `regime_B_rem_dim2` (Lemma \ref{lem:half} reduction), and `regime_B_rem`. For technical convenience inside Lean, `RegimeA.lean` uses the slightly stronger factor $8\pi$ (rather than $4\pi$) in (A2-2), and `RegimeB.lean` uses the looser $d=2$ prefactor $\frac32\sqrt{2/\pi}e^{1/2}\approx1.9732$ and $8\pi M_\varepsilon/(|\Omega|A)$ (and omits the $2^{1-d}$ factor in $Z_d$ for $d\ge3$); these yield valid larger thresholds $n_0$ without changing the existential conclusions.
- `MainTheorem.lean` and `AxiomAudit.lean`: `neumann_tensor_power_polya` (Theorem \ref{thm:main}) proves $\exists n_0\ge2$ such that $W(\Omega^n;\Lambda)<N_N(\Omega^n;\Lambda)$ for all $n\ge n_0$ and all $\Lambda\ge0$; `mixed_product_neumann_polya` (Corollary \ref{cor:factor}) quantifies $m\ge1$, $V_U>0$, and `MixedProductData` after the existential $n_0\ge2$, proving both uniformity of $n_0$ across all extra factors $U$ and strict inequality $W(\Omega^n\times U;\Lambda)<N_N(\Omega^n\times U;\Lambda)$ for all $\Lambda\ge0$; and `AxiomAudit.lean` checks `#print axioms` on all 79 public theorem declarations.

In `neumann_tensor_power_polya` and `mixed_product_neumann_polya`, the abstract structures `NeumannTensorData` and `MixedProductData` package both the single-factor PDE inputs (Lemma \ref{lem:single} from [FL25] and Lemma \ref{lem:kroger}, Aizenman-Lieb representation, one-factor slicing with $(H_N)$, and Kröger's inequality on $U$) and the all-power Markov, half-order AM-GM, and product-slicing hypotheses (including the strict zero-slice implication in `MixedProductData`). The finite discrete-spectrum lemmas in `RieszConvolution.lean` witness these structural inequalities on finite spectra without constructing an infinite-spectrum instance of `NeumannTensorData`; the full analytic justification on domains is given in Sections \ref{sec.intro}-\ref{sec.iteration} and \ref{sec.extra}.

## Exact cube powers {#sec.cubes}

For the unit cube $[0,1]^d$ ($d=2,3$), the Neumann eigenvalues are $\pi^2(k_1^2+\dots+k_d^2)$ with $k_i\in\mathbb Z_{\ge0}$, volume $|\Omega|=1$, and boundary constant $\kappa=|\partial([0,1]^d)|/4=d/2$. On $[0,1]^{2m}$ with energy caps $(400,200,100)$ for $m=1,2,3$ and $[0,1]^{3m}$ with energy caps $(180,90,60)$ for $m=1,2,3$, `code/verify_riesz_and_regimes.py` computes an empirical single-factor $c_N$ on $[0.5,400]$ ($d=2$) and $[0.5,180]$ ($d=3$) and tests Lemma \ref{lem:kroger}, Lemma \ref{lem:multinomial} (both the global binomial lower bound (13) with this empirical $c_N$ and the shifted lower bound (14) with a nonzero shift $U_\varepsilon=25$), and the Master Upper Bound (18) across powers $m=1,2,3$ and four Riesz orders $\gamma\in\{1,\frac32,2,3\}$. All 288 power/order/energy tests pass without violation. Figure \ref{fig:square} illustrates the single-factor normalized boundary surplus on $[0,1]^2$ for $u\in[1,400]$ (left) and the multiplicative amplification of $R_1^N([0,1]^{2m};\Lambda)/R_1^{\mathrm{cl}}([0,1]^{2m};\Lambda)$ across $m=1,2,3$ (right).

![Left: single-factor normalized boundary surplus $(R_1^N-R_1^{\mathrm{cl}})/(L_{1,1}u^{3/2})$ for the unit square $Q_2=(0,1)^2$ on $1\le u\le400$, showing the $\mu_0=0$ divergence as $u\to0^+$ and convergence toward $\kappa=|\partial\Omega|/4=1$. Right: exact ratio $R_1^N(Q_2^m;\Lambda)/R_1^{\mathrm{cl}}(Q_2^m;\Lambda)$ for $m=1,2,3$ on a logarithmic vertical scale.\label{fig:square}](figures/fig2_square_riesz.png){width=88%}

<!-- audio-description
Figure 2 has two panels. Left panel: a line plot with energy u from 1 to 400 on the horizontal axis (x-axis limits 0 to 400) and normalized boundary surplus (R_1^N - R_1^cl) / (L_{1,1} u^{3/2}) from 0.65 to 4.5 on the vertical axis. A solid blue curve shoots upward near u = 1 (labelled mu_0 = 0 divergence proportional to u^{-1/2}) and then oscillates closely above a dashed orange horizontal line at height 1.0 (labelled asymptote kappa = |partial Omega|/4 = 1). Right panel: a semi-log plot with energy Lambda from 20 to 120 on the horizontal axis and R_1^N / R_1^cl from 0.85 to 60 on a logarithmic vertical axis. Three generally declining curves lie well above a dotted reference line at 1.0: m = 1 (solid orange, near 2.6 down to 1.55), m = 2 (solid blue, near 7.5 down to 2.7), and m = 3 (dashed green, near 26 down to 5.3).
-->

These exact calculations confirm both the single-factor asymptotic rate and the multiplicative amplification predicted by Lemma \ref{lem:multinomial}.

## A scoped synthetic healing illustration {#sec.healing}

To illustrate how a low-energy violation of Neumann Pólya can disappear under Cartesian products when a positive boundary surplus is present, consider the synthetic planar-type list $\mu_0=0$, $\mu_1=1.35$, and $\mu_k=\max\{1.35,(\sqrt{k+0.09}-0.3)^2\}$ for $k\ge2$, normalized to Weyl term $W_1(\Lambda)=\Lambda$. This is not the spectrum of a domain. On the tested range $\Lambda\in(0,500]$, its first Riesz mean satisfies Kröger's inequality strictly: checked across all 512 distinct positive knots through $500$ plus the endpoint $500$ (between knots $R_1(\Lambda)=a\Lambda-b$ with $a>0$ and $b\ge0$, whose ratio derivative has sign $2b-a\Lambda$, so $2(a\Lambda-b)/\Lambda^2$ has no interior minimum, making the knot-and-endpoint check exact on $(0,500]$), the minimum ratio is $\min R_1(\Lambda)/(\Lambda^2/2)\approx1.037771$ at $\Lambda=500$. For $n=1$, the spectral gap $(0,1.35)$ creates a violation of Neumann Pólya: at $\Lambda=1.35^-$, the infimum of $N_1(\Lambda)/\Lambda$ drops to $1/1.35=0.7407<1$. On the explicitly tested finite range $\Lambda\in(0,20]$ (checked at the left limit of every positive jump and at the endpoint $20$), the ratio stays strictly above $1$ for both $n=2$ (infimum $1.0974$ at $\Lambda=1.35^-$) and $n=3$ (infimum $2.0451$ at $\Lambda=19.4268^-$). Figure \ref{fig:healing} displays the three curves on $[0.25,20]$ (clipping large small-energy values above $2.65$). We make no claim beyond the tested finite range for this synthetic list.

![Count divided by $\Lambda^n/n!$ displayed on $0.25\le\Lambda\le20$ (clipped at the top) for the synthetic Neumann-type spectrum of Section \ref{sec.healing} and its powers $n=1,2,3$. Tested across $0<\Lambda\le20$ at all positive jump left-limits and $\Lambda=20$: one copy dips to infimum $0.741$ at $\Lambda=1.35^-$; two and three copies remain strictly above $1$.\label{fig:healing}](figures/fig3_healing.png){width=72%}

<!-- audio-description
Figure 3 plots count divided by Lambda^n / n! against energy Lambda from 0.25 to 20 (x-axis limits 0 to 20, with large small-energy values clipped at the top axis), with a dotted horizontal reference line at height 1.0. For n = 1 (solid orange curve), the curve falls below 1.0 just before Lambda = 1.35, reaching a sharp dip labelled n = 1 dip 0.741 at 1.35^-, then jumps above 2.2 and oscillates above 1.13 (dropping to 1.136 at 19.36^-). For n = 2 (solid blue curve), the curve drops to an infimum of 1.097 at 1.35^- and stays strictly above 1.0 everywhere on (0, 20], settling near 1.5. For n = 3 (dashed green curve), the curve stays well above 2.0 across the entire interval.
-->

The healing observed in Figure \ref{fig:healing} illustrates the finite-range mechanism behind Theorem \ref{thm:main} without making any claim beyond the tested interval.

## Summary of verification checks {#sec.table}

The Python scripts in `code/` test the algebraic identities, Gamma ratio inequalities, truncated binomial bounds, exact cube spectra, regime envelopes, and adversarial boundary hypotheses across finite grids. They are sanity checks on finite ranges, not proofs, and no proof in this paper relies on them. Table \ref{tab:checks} summarizes all numerical checks run by `code/verify_riesz_and_regimes.py`, `code/verify_examples_and_healing.py`, and `code/verify_boundary_scan.py`.

| Check | Range tested | Result |
|:------------------------|:-----------------------------------------|:--------------------------------------|
| Telescoping (3) | 1584 pairs $(a,b)$ and $\gamma$ | exact rational / $<10^{-45}$ |
| Lemma \ref{lem:gamma} ratios | $D\le10^4$, 6 orders, 312 cases | $\min/\text{lo}=1.0001$, $\max/\text{hi}=0.9999$ ($k>0$; $k=0$: $1$) |
| Lemma \ref{lem:binomial} sums | $n\le120$, 202 cases | 0 violations |
| Cube powers $[0,1]^{2m},[0,1]^{3m}$ | $m\le3$, caps $(400,200,100)/(180,90,60)$, emp. $c_N$, $U_\varepsilon=25$ | all 288 lower/upper bounds hold |
| Regime A1 grid | sampled $d\in\{2,\dots,20\}$, $n\le10^6$, 295 pairs | $\min N_N/W$ bound $1.0950$ |
| Regime A2 envelopes | sampled $d\in\{2,\dots,20\}$, $n\in\{10^5,10^6\}$, 56 cases | up/lo $\le0.00086<0.01$; $\min\ln(N_N/W)\approx35.859$ ($>35.85$) |
| Lemma \ref{lem:half} ($d=2$) | $D\le10^7$; $[0,1]^2,[0,1]^4$ AM-GM | $q(D)\in[1.1932,1.3155]<1.5$; AM-GM $\le0.9641$ |
| Synthetic healing | $R_1$ 512 distinct knots + $500$ on $(0,500]$; $n\le3$ inf. on $(0,20]$ | $\min R_1/R_1^{\mathrm{cl}}\approx1.037771$; inf. $0.7407,1.0974,2.0451$ |
| Boundary scan | $n\le10^6$, $d\in\{2,3,20\}$, $r\in\{1,2,7\}$, $q(D)$ $D<2\cdot10^6$ | 0 coverage gaps; all boundary checks pass |

: Summary of numerical and exact-arithmetic verification checks.\label{tab:checks}

Every check in Table \ref{tab:checks} runs in seconds without discrepancy and supports the exposition of the analytical proofs above.

# Scope and consequences {#sec.conclusion}

## Mixed Cartesian products {#sec.extra}

*Proof of Corollary \ref{cor:factor}.* Let $\Omega$ satisfy $(H_N)$, let $n\ge n_0(\Omega)$, and let $U\subset\mathbb R^m$ ($m\ge1$) be any bounded nonempty open set with discrete Neumann spectrum. By product slicing (4) at $\gamma=0$, Theorem \ref{thm:main}, and Lemma \ref{lem:kroger}(1) applied to $U$ at order $\gamma=nd/2\ge1$, for every $\Lambda\ge0$,
$$\begin{aligned}
N_N(\Omega^n\times U;\Lambda)&=\sum_{\nu\in\mathrm{spec}_N U,\ \nu\le\Lambda}N_N(\Omega^n;\Lambda-\nu)>\sum_{\nu\in\mathrm{spec}_N U,\ \nu\le\Lambda}L_{0,nd}|\Omega|^n(\Lambda-\nu)^{nd/2}\\
&=L_{0,nd}|\Omega|^n R_{nd/2}^N(U;\Lambda)\ge L_{0,nd}L_{nd/2,m}|\Omega|^n|U|\Lambda^{(nd+m)/2}=W(\Omega^n\times U;\Lambda),
\end{aligned}$$
where the strict inequality holds because $\nu=0\in\mathrm{spec}_N U$ satisfies $0\le\Lambda$ and Theorem \ref{thm:main} gives $N_N(\Omega^n;\Lambda)>W(\Omega^n;\Lambda)$, and the last equality uses telescoping (3). No boundary regularity of $U$ beyond discreteness of its Neumann spectrum is required, and $n_0(\Omega)$ does not depend on $U$. $\square$

## Scope {#sec.scope}

Theorem \ref{thm:main} addresses Neumann eigenvalues of Cartesian powers $\Omega^n$ ($d\ge2$) under the single-factor Weyl remainder hypothesis $(H_N)$ and establishes the existence of a threshold $n_0(\Omega)$ without computing a numerical value for any specific domain. Corollary \ref{cor:smooth} is unconditional for bounded nonempty open sets with $C^\infty$ boundary; bounded Lipschitz or piecewise-smooth domains for which $(H_N)$ is not established, effective bounds on $n_0(\Omega)$, Robin boundary conditions, and single-factor ($n=1$) Neumann Pólya inequalities lie outside the scope of this work.

# Code and data {#sec.code}

This archive holds the Lean 4 project (`lean/`), scripts (`code/`), archived outputs (`lean_build.txt` in `results/`), figures (`figures/`), and an intro (`intro/`). Scripts use Python 3 (NumPy, SciPy, mpmath, Matplotlib): `make check` runs checks, `make figures` plots figures, `make pdf` builds PDFs, and `make lean` builds Lean (`elan`). The code and data are archived at https://github.com/mik-tf/neumann-tensor-power-polya (DOI: 10.5281/zenodo.25666576).

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), Grok (xAI) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AL78]** M. Aizenman, E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*, Phys. Lett. A **66** (1978), no. 6, 427-429, doi:10.1016/0375-9601(78)90385-7.
- **[FG12]** R. L. Frank, L. Geisinger, *Semi-classical analysis of the Laplace operator with Robin boundary conditions*, Bull. Math. Sci. **2** (2012), no. 2, 281-319, doi:10.1007/s13373-012-0028-5.
- **[FL25]** R. L. Frank, S. Larson, *Riesz means asymptotics for Dirichlet and Neumann Laplacians on Lipschitz domains*, Invent. Math. **241** (2025), no. 3, 999-1079, doi:10.1007/s00222-025-01352-x, arXiv:2407.11808.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26a]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. **113** (2026), no. 2, e70425, doi:10.1112/jlms.70425.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FS23]** P. Freitas, I. Salavessa, *Families of non-tiling domains satisfying Pólya's conjecture*, J. Math. Phys. **64** (2023), no. 12, 121503, doi:10.1063/5.0161050, arXiv:2204.08902.
- **[HJLW26]** X. He, R. Jiang, F. Lin, Z. Wang, *New qualitative and quantitative estimates for Neumann eigenvalues toward Pólya's conjecture*, arXiv:2610.19455 (2026).
- **[HW26]** X. He, Z. Wang, *Pólya's conjecture for thin products*, Int. Math. Res. Not. IMRN **2026**, no. 16, rnag182, doi:10.1093/imrn/rnag182, arXiv:2402.12093.
- **[Ivr80]** V. Ya. Ivrii, *Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary*, Funct. Anal. Appl. **14** (1980), no. 2, 98-106, doi:10.1007/BF01086550.
- **[Kro92]** P. Kröger, *Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean space*, J. Funct. Anal. **106** (1992), no. 2, 353-357, doi:10.1016/0022-1236(92)90052-K.
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531-545, doi:10.1006/jfan.1997.3155.
- **[Per26]** M. Perreault, *Unconditional Dirichlet tensor-power Pólya inequalities and the asymptotic spectrum of spectral measures*, research paper, version 1.0 (2026), https://github.com/mik-tf/dirichlet-tensor-power-polya.
- **[Pha81]** Pham The Lai, *Meilleures estimations asymptotiques des restes de la fonction spectrale et des valeurs propres relatifs au laplacien*, Math. Scand. **48** (1981), 5-38, doi:10.7146/math.scand.a-11895.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
- **[See78]** R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a domain of $\mathbb R^3$*, Adv. Math. **29** (1978), no. 2, 244-269, doi:10.1016/0001-8708(78)90013-0.
- **[See80]** R. Seeley, *An estimate near the boundary for the spectral function of the Laplace operator*, Amer. J. Math. **102** (1980), no. 5, 869-902, doi:10.2307/2374196.
