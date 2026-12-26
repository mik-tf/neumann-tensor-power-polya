# Neumann Tensor-Power Polya - Lean 4 Formalization

This Lean 4 + Mathlib (`v4.36.0`) formalization verifies the algebraic and analytic lifting engine for unconditional Neumann tensor-power Polya inequalities on smooth domains (conditional on `(H_N)` for bounded Lipschitz domains).

## Module Structure

- `NeumannTensorPowerPolya/WeylConstants.lean` (28 public theorems):
  - Semiclassical Riesz-mean constants `L γ m = Γ(γ + 1) / ((4π)^(m / 2) Γ(γ + 1 + m / 2))`.
  - Exact Beta-lifting product rule `L_mul`: `L γ a * L (γ + a / 2) b = L γ (a + b)`.
  - Exact Gamma telescoping identities for Regime B (`L_regimeB_main`, `L_regimeB_j1`, `L_regimeB_rem`) and Corollary 2 (`L_mixed_product`).
  - Two-sided Gamma ratio bounds (`Gamma_div_Gamma_le`, `le_Gamma_div_Gamma`, `L_div_L_le`, `le_L_div_L`, `sqrt_half_L_one_div_L_half_le`) from Mathlib's `Real.convexOn_log_Gamma`.
  - Exact real Beta-integral lifting identity (`real_beta_integral_scaled`, `beta_integral_lifting`).
- `NeumannTensorPowerPolya/RieszConvolution.lean` (20 public theorems):
  - Concrete finite discrete-spectrum witness lemmas (`discreteRiesz_nonneg`, `discrete_markov_one`, `discrete_markov_two`, `discrete_riesz_half_le_riesz_one`, `discrete_product_slice` for `γ > 0`, `discrete_count_product_slice` for `γ = 0`, and `discrete_laptev_slice_strict` for strict zero-slice lifting).
  - Exact Aizenman-Lieb lifting of single-factor lower and upper bounds from `γ = 1` to all `γ ≥ 1` (`lift_lower_two`, `lift_upper_three`).
  - `NeumannTensorData` structure packaging the single-factor PDE inputs and all-power Markov, AM-GM, and slicing hypotheses (finite discrete lemmas witness these structural inequalities without constructing an infinite-spectrum instance).
  - Exact `m`-fold binomial lower-bound iteration with `j * U_ε` shift bookkeeping (`binomial_lower_iter`, `global_binomial_lower`, `eps_binomial_lower`).
  - Exact `m`-fold trinomial upper-bound iteration (`trinomial_upper_iter`) and collapsed Master Upper Bound (`master_upper_bound`).
  - Truncated binomial lower bounds (`half_binomial_lower`, `markov_binomial_lower`).
- `NeumannTensorPowerPolya/RegimeA.lean` (24 public theorems):
  - `regime_A1` (`S ≥ C_L log n`, `n ≥ max 9 (d + 2)`, strict `W(Ω^n; Λ) < N_N(Ω^n; Λ)` down to `Λ → 0+`).
  - `regime_A2` (`S_0 ≤ S ≤ C_L log n`, `X = κ_* S ≥ 40`, two-point Markov with adaptive step `α = X / (2 n d)`, proving strict `W(Ω^n; Λ) < N_N(Ω^n; Λ)`; uses the slightly stronger `8π` factor in `(A2-2)`).
  - `exists_n_regimeA2` proving existential threshold `n_A2 ≥ 200` via elementary `log n / n` and `(log n)^2 / n` bounds.
- `NeumannTensorPowerPolya/RegimeB.lean` (5 public theorems):
  - `regime_B_main_lower`: one-factor slicing `j = 0, 1` lower bound `W(Ω^n; Λ) + (n - 1) c_N B_n(Λ)`.
  - `regime_B_rem_ge3`: uniform `O(1) * B_n(Λ)` remainder bound for `d ≥ 3` via Master Upper Bound at order `(d - 1) / 2 ≥ 1` (omits the `2^(1-d)` factor in `Z_d`).
  - `regime_B_rem_dim2`: uniform `O(1) * B_n(Λ)` remainder bound for `d = 2` via the elementary AM-GM bound `R_{1/2}(Λ) ≤ (√D / (2 √Λ)) R_1((1 + 1/D) Λ)` (uses the looser prefactor `(3/2)√(2/π)exp(1/2) ≈ 1.9732` and `8π M_ε / (V A)`).
  - `regime_B`: unified strict Regime B theorem `W(Ω^n; Λ) < N_N(Ω^n; Λ)` for all `d ≥ 2`, `C_rem < (n - 1) c_N`, and `Λ ≥ A n^3`.
- `NeumannTensorPowerPolya/MainTheorem.lean` (2 public theorems):
  - `neumann_tensor_power_polya` (Theorem 1): existential `n₀ ≥ 2` in `(d, V, κ, c_N, M_ε, U_ε, C)` proving strict `W(Ω^n; Λ) < N_N(Ω^n; Λ)` for all `n ≥ n₀` and all `Λ ≥ 0` with zero gap across Regime A1, A2, and B endpoints.
  - `mixed_product_neumann_polya` (Corollary 2): quantifies `m ≥ 1`, `V_U > 0`, and `P : MixedProductData d m V V_U T.N` after the existential `n₀ ≥ 2`, proving uniformity of `n₀` across all extra factors `U` and strict `W(Ω^n × U; Λ) < N_N(Ω^n × U; Λ)` for all `Λ ≥ 0` via strict zero-slice Laptev slicing and Kröger's inequality at order `n d / 2 ≥ 1`.
- `NeumannTensorPowerPolya/AxiomAudit.lean`:
  - `#print axioms` audit on all 79 audited theorems out of 79 public theorem declarations verifying strictly `[propext, Classical.choice, Quot.sound]`.

## Building and Auditing

```bash
lake build
lake env lean NeumannTensorPowerPolya/AxiomAudit.lean
```
