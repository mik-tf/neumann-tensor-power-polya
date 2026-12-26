# Provenance

This file records how the paper was made. The numerical checks and figures can be reproduced from `code/`, and the formal verification from `lean/`.

## Timeline

| Date | Step |
|:--|:--|
| December 2026 | Proof of the Neumann tensor-power theorem, closing the intermediate logarithmic window via energy-adaptive two-point Markov and repairing the planar $d=2$ high-energy remainder via AM-GM plus the Master Upper Bound. |
| December 2026 | Independent hostile audits of every lemma, threshold condition, and citation; application of all audit fixes. |
| 26 December 2026 | Independent full-manuscript and Lean 4 referee audit and adversarial boundary-hypothesis scan (`code/verify_boundary_scan.py`, `results/boundary_scan.txt`); strengthened Lean 4 theorems to strict inequalities with uniform `MixedProductData` quantification across all 79 audited public theorems, corrected the Lemma 7 intermediate constant and manuscript precision items, version 1.0. |

## Not done

- No human referee has examined the proof.
- The threshold `n_0(Omega)` is existential and is not computed numerically for any specific domain.
- The numerical checks in `code/` cover finite ranges only and do not constitute formal proofs.
- The Lean 4 project does not formalise the single-factor PDE and spectral theory (Plancherel/Kröger, Frank-Larson 2025, and Seeley-Ivrii-Pham The Lai), nor does it construct an infinite-spectrum instance of `NeumannTensorData`. Those analytic inputs, together with the all-power Markov, AM-GM, and product-slicing hypotheses (and the strict zero-slice implication in `MixedProductData`), are packaged as structure hypotheses; finite discrete-spectrum lemmas in `RieszConvolution.lean` witness the structural inequalities on finite spectra, and the full analytic justifications on domains are proved in the paper.

## Authorship

The author is Michaël Perreault. The use of AI is stated in the paper.
