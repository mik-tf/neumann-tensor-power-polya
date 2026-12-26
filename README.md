# Unconditional Neumann Tensor-Power Pólya Inequalities for Smooth Domains

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-26. (DOI: [10.5281/zenodo.25666576](https://doi.org/10.5281/zenodo.25666576))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25666576.svg)](https://doi.org/10.5281/zenodo.25666576)

Pólya conjectured that the number of Neumann eigenvalues of a bounded domain up to an energy is never smaller than the Weyl term. This research paper proves the strict inequality for all sufficiently high Cartesian powers of every bounded smooth domain of dimension at least two, with no billiard, symmetry, or tiling hypotheses.

## Main results

- **Neumann tensor powers (Theorem 1).** Let `Omega` in `R^d`, `d >= 2`, be a bounded nonempty Lipschitz open set satisfying the single-factor Weyl remainder lower bound `N_N(Omega; tau) >= W(Omega; tau) - C tau^((d-1)/2)` for all `tau >= 0`. Then there exists an integer `n_0(Omega) >= 2` such that `N_N(Omega^n; Lambda) > W(Omega^n; Lambda)` for every `n >= n_0(Omega)` and every `Lambda >= 0`.
- **Smooth domains, unconditional (Corollary 1).** Every bounded nonempty open set in `R^d` (`d >= 2`) with `C^infty` boundary satisfies the hypothesis by Seeley, Ivrii, and Pham The Lai, so the conclusion is unconditional for smooth domains, covering in particular every triaxial ellipsoid in `R^3`.
- **Mixed Cartesian products (Corollary 2).** For `n >= n_0(Omega)` (with the same threshold `n_0(Omega)` independent of `U`) and any bounded nonempty open set `U` in `R^m` (`m >= 1`) with discrete Neumann spectrum, `Omega^n x U` satisfies strict Neumann Pólya at every energy.

The threshold `n_0(Omega)` is existential (expressed in terms of non-effective single-factor constants of `Omega`) and is not computed numerically for any domain. Bounded Lipschitz domains without the Weyl remainder hypothesis, effective values of `n_0(Omega)`, and Robin boundary conditions lie outside the scope of this research paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `neumann-tensor-power-polya.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 |
| `code/` | numerical verification, boundary-scan, and figure scripts |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | archived check outputs, Lean build log, and file checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # numerical verification and boundary-scan scripts
make figures    # redraws all three figures
make pdf        # compiles the paper and intro PDFs
make lean       # needs elan; downloads the Mathlib cache
```

The Lean 4 project (`lean/`) builds cleanly (`lake build`, 18,264 jobs, exit 0) with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms (`[propext, Classical.choice, Quot.sound]`) across all 79 audited public theorem declarations in `lean/NeumannTensorPowerPolya/AxiomAudit.lean`. It verifies the Beta-lifting identities, Gamma ratio bounds, finite discrete-spectrum Markov, Riesz/count slicing, half-order AM-GM, and strict zero-slice lifting lemmas, the exact binomial and trinomial iterations, the Master Upper Bound, strict Regimes A1, A2, and B, and the strict assembly of `neumann_tensor_power_polya` (Theorem 1) and the uniform `mixed_product_neumann_polya` (Corollary 2) from the packaged hypotheses in `NeumannTensorData` and `MixedProductData`. The single-factor PDE inputs and infinite-spectrum realizations are proved analytically in the research paper. The numerical checks test identities, envelopes, and boundary hypotheses on finite ranges and are not part of any proof.

## Cite as

Michaël Perreault, *Unconditional Neumann Tensor-Power Pólya Inequalities for Smooth Domains*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).
