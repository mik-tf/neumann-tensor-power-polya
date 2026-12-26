module

public import NeumannTensorPowerPolya.RegimeB

@[expose] public section

/-!
# Main Theorems: Neumann Tensor-Power Polya (Theorem 1) and Mixed Products (Corollary 2)

This module assembles the three regimes (Regime A1, Regime A2, and Regime B) into:
1. `neumann_tensor_power_polya` (Theorem 1): for any bounded Lipschitz open set
   `Ω ⊂ ℝ^d` (`d ≥ 2`) satisfying `(H_N)` and the single-factor Riesz bounds (`NeumannTensorData`),
   there exists a finite threshold `n₀ ≥ 2` (existential in `(d, V, κ, c_N, M_ε, U_ε, C)`) such that
   strict Neumann Polya `W(Ω^n; Λ) < N_N(Ω^n; Λ)` holds for all `n ≥ n₀` and all `Λ ≥ 0`.
2. `mixed_product_neumann_polya` (Corollary 2): with the SAME uniform threshold `n₀ ≥ 2`
   (independent of the extra factor `U`), for every `m ≥ 1`, `V_U > 0`, and extra factor data
   `P : MixedProductData d m V V_U T.N` satisfying Kroger's inequality at order `n d / 2 ≥ 1`
   and strict zero-slice Laptev product slicing, `Ω^n × U` satisfies strict Neumann Polya
   `W(Ω^n × U; Λ) < N_N(Ω^n × U; Λ)` for all `n ≥ n₀` and all `Λ ≥ 0`.
-/

namespace NeumannTensorPowerPolya

open Real

/-- **Theorem 1 (Neumann Tensor-Power Polya)**:
Combining Regime A1 (`S ≥ C_L log n`), Regime A2 (`S_0 ≤ S ≤ C_L log n`),
and Regime B (`0 < S ≤ S_0`), together with `Λ = 0` from the Neumann
zero mode, there exists `n₀ ≥ 2` (existential in `d, V, κ, c_N, M_ε, U_ε, C`) such that for all
`n ≥ n₀` and all `Λ ≥ 0`, strict Neumann Polya holds:
`W(Ω^n; Λ) < N_N(Ω^n; Λ)`. -/
theorem neumann_tensor_power_polya {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hcN : 0 < c_N)
    (hM : 0 ≤ M_ε) (hU : 0 ≤ U_ε) (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ Λ : ℝ, 0 ≤ Λ →
      weyl (d : ℝ) V n Λ < T.N n Λ := by
  obtain ⟨n_A2, hn_A2_200, hA2⟩ := exists_n_regimeA2 hd hV hκ hcN hM hU
  obtain ⟨n_B, hn_B⟩ := exists_nat_gt (1 + C_rem d V κ M_ε C / c_N)
  set n₀ : ℕ := max (max (max 9 (d + 2)) n_A2) (max 2 n_B)
  have hn₀_ge2 : 2 ≤ n₀ := le_trans (le_max_left 2 n_B) (le_max_right _ _)
  refine ⟨n₀, hn₀_ge2, fun n hn Λ hΛ => ?_⟩
  have hn9 : 9 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left 9 (d + 2)) (le_max_left _ _)) (le_max_left _ _)) hn
  have hnd : d + 2 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right 9 (d + 2)) (le_max_left _ _)) (le_max_left _ _)) hn
  have hnA2 : n_A2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn200 : 200 ≤ n := le_trans hn_A2_200 hnA2
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left 2 n_B) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hnB : n_B ≤ n := le_trans (le_trans (le_max_right 2 n_B) (le_max_right _ _)) hn
  rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
  · -- `Λ = 0`: `W(Ω^n; 0) = 0 < 1 ≤ N_N(Ω^n; 0)`
    unfold weyl
    have hexp_ne : (n : ℝ) * (d : ℝ) / 2 ≠ 0 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    rw [zero_rpow hexp_ne, mul_zero]
    linarith [T.N_zero_ge_one n]
  · -- `Λ > 0`: partition by `S = n^(3/2) / √Λ` with zero gap at all endpoints
    rcases le_total (S_param n Λ) (S_0 d V κ) with hB | hA
    · -- Regime B: `S ≤ S_0` (equivalently `Λ ≥ A n^3`)
      have hΛA : A_thresh d V κ * (n : ℝ) ^ 3 ≤ Λ :=
        (S_param_le_iff hd hV hκ hn1 hΛ_pos).mp hB
      have hrem_lt : C_rem d V κ M_ε C < ((n - 1 : ℕ) : ℝ) * c_N := by
        have h1 : 1 + C_rem d V κ M_ε C / c_N < (n : ℝ) :=
          lt_of_lt_of_le hn_B (by exact_mod_cast hnB)
        have h2 : C_rem d V κ M_ε C / c_N < ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
        exact (div_lt_iff₀ hcN).mp h2
      exact regime_B T hd hV hκ hcN hM hC hn2 hrem_lt hΛ_pos hΛA
    · -- Regime A: `S_0 ≤ S`
      rcases le_total (S_param n Λ) (C_L d V c_N * log (n : ℝ)) with hA2_S | hA1_S
      · -- Regime A2: `S_0 ≤ S ≤ C_L log n`
        obtain ⟨h1, h2a, h2b, h3, h4⟩ := hA2 n hnA2
        exact regime_A2 T hd hV hκ hcN hM hU hn200 hΛ_pos hA hA2_S h1 h2a h2b h3 h4
      · -- Regime A1: `C_L log n ≤ S`
        exact regime_A1 T hd hV hcN hn9 hnd hΛ_pos hA1_S

/-- Spectral data for Corollary 2: an extra bounded open factor `U ⊂ ℝ^m` (`m ≥ 1`, volume `V_U`)
combined with `Ω^n` via strict Laptev product slicing (reflecting the Neumann zero mode `ν = 0`
in `U`, witnessed concretely for finite spectra by `discrete_laptev_slice_strict`) and
Kroger's inequality at order `n d / 2 ≥ 1`. -/
structure MixedProductData (d m : ℕ) (V V_U : ℝ) (N_base : ℕ → ℝ → ℝ) where
  /-- Neumann eigenvalue counting function of `Ω^n × U`. -/
  N_prod : ℕ → ℝ → ℝ
  /-- Neumann Riesz mean `R_γ^N(U; Λ)` of the extra factor `U`. -/
  R_U : ℝ → ℝ → ℝ
  /-- Kroger's inequality on `U` at any order `γ ≥ 1`. -/
  kroger_U : ∀ γ Λ, 1 ≤ γ → 0 ≤ Λ →
    L γ (m : ℝ) * V_U * Λ ^ (γ + (m : ℝ) / 2) ≤ R_U γ Λ
  /-- Strict Laptev product slicing on `Ω^n × U`: whenever `Ω^n` satisfies strict Neumann Polya
  at all `τ ≥ 0`, the `ν = 0` slice of `U` makes the slicing comparison strict at every `Λ ≥ 0`. -/
  laptev_slice_strict : ∀ (n : ℕ) (Λ : ℝ), 1 ≤ n → 0 ≤ Λ →
    (∀ τ, 0 ≤ τ → weyl (d : ℝ) V n τ < N_base n τ) →
    L 0 ((n : ℝ) * d) * V ^ n * R_U ((n : ℝ) * d / 2) Λ < N_prod n Λ

/-- **Corollary 2 (Mixed Cartesian Products, uniform in `U`)**:
If `Ω ⊂ ℝ^d` (`d ≥ 2`) satisfies the hypotheses of Theorem 1, then there exists a single
threshold `n₀ ≥ 2` (depending only on `Ω`, quantified before all extra-factor data) such that
for EVERY `m ≥ 1`, `V_U > 0`, and extra factor `P : MixedProductData d m V V_U T.N`,
`Ω^n × U` satisfies strict Neumann Polya for all `n ≥ n₀` and all `Λ ≥ 0`. -/
theorem mixed_product_neumann_polya {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V)
    (hκ : 0 < κ) (hcN : 0 < c_N) (hM : 0 ≤ M_ε) (hU : 0 ≤ U_ε) (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (V_U : ℝ), 1 ≤ m → 0 < V_U →
        ∀ (P : MixedProductData d m V V_U T.N),
          ∀ n : ℕ, n₀ ≤ n → ∀ Λ : ℝ, 0 ≤ Λ →
            L 0 ((n : ℝ) * d + (m : ℝ)) * (V ^ n * V_U) *
              Λ ^ (((n : ℝ) * d + (m : ℝ)) / 2) < P.N_prod n Λ := by
  obtain ⟨n₀, hn₀2, hpolya⟩ := neumann_tensor_power_polya T hd hV hκ hcN hM hU hC
  refine ⟨n₀, hn₀2, fun m V_U _hm _hVU P n hn Λ hΛ => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnd2 : (1 : ℝ) ≤ (n : ℝ) * d / 2 := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hL0 : 0 ≤ L 0 ((n : ℝ) * d) := (L_pos le_rfl (by positivity)).le
  have hslice := P.laptev_slice_strict n Λ hn1 hΛ (hpolya n hn)
  have hkrog := P.kroger_U ((n : ℝ) * d / 2) Λ hnd2 hΛ
  have hmul := mul_le_mul_of_nonneg_left hkrog (mul_nonneg hL0 (pow_nonneg hV.le n))
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) hmul) hslice
  have hLm := L_mixed_product (d := (d : ℝ)) (m := (m : ℝ)) hd0 n
  have hexp : (n : ℝ) * d / 2 + (m : ℝ) / 2 = ((n : ℝ) * d + (m : ℝ)) / 2 := by ring
  rw [hexp, ← hLm]
  ring

end NeumannTensorPowerPolya
