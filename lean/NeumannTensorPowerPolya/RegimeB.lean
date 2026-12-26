module

public import NeumannTensorPowerPolya.RegimeA

@[expose] public section

/-!
# Regime B: High-Energy Asymptotic Regime (`Λ ≥ A n^3`, i.e. `0 < S ≤ S_0`)

This module formalizes Regime B:
1. One-factor slicing `N_N(Ω^n; Λ) ≥ L_{0, d} V R_{d/2}(Ω^{n-1}; Λ) - C R_{(d-1)/2}(Ω^{n-1}; Λ)`.
2. Keeping the `j = 0` and `j = 1` terms of the global binomial lower bound on `R_{d/2}(Ω^{n-1}; Λ)`
   gives `≥ W(Ω^n; Λ) + (n - 1) c_N B_n(Λ)` via the exact Gamma telescoping identities
   `L_regimeB_main` and `L_regimeB_j1`.
3. Uniform `O(1) * B_n(Λ)` remainder bound for all `n ≥ 2` and `Λ ≥ A n^3`:
   - For `d ≥ 3`: directly via `master_upper_bound` at order `(d - 1) / 2 ≥ 1` and `L_regimeB_rem`.
   - For `d = 2`: via the elementary AM-GM bound
     `R_{1/2}(Λ) ≤ (√D / (2 √Λ)) R_1((1 + 1/D) Λ)` (NO Dirichlet `√(2e/π)` claim!)
     composed with `master_upper_bound` at order `1` and `sqrt_half_L_one_div_L_half_le`.
4. Combining the linear surplus `(n - 1) c_N` against the uniform constant `C_rem` gives
   Neumann Polya `W(Ω^n; Λ) ≤ N_N(Ω^n; Λ)` for all `n ≥ max 2 (1 + ⌈C_rem / c_N⌉)`.
-/

namespace NeumannTensorPowerPolya

open Real Finset

/-- Uniform Regime B remainder constant for `d ≥ 3`. -/
noncomputable def C_rem_ge3 (d : ℕ) (V κ M_ε C : ℝ) : ℝ :=
  (C / L 0 ((d : ℝ) - 1)) *
    exp (41 * √2 + (M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2))

/-- Uniform Regime B remainder constant for `d = 2`. -/
noncomputable def C_rem_dim2 (V κ M_ε C : ℝ) : ℝ :=
  (C / L 0 1) * ((3 / 2 : ℝ) * √(2 / π) * exp (1 / 2)) *
    exp (41 * √2 + (M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2))

/-- Unified Regime B remainder constant for all `d ≥ 2`. -/
noncomputable def C_rem (d : ℕ) (V κ M_ε C : ℝ) : ℝ :=
  if d = 2 then C_rem_dim2 V κ M_ε C else C_rem_ge3 d V κ M_ε C

/-- Main `j = 0, 1` lower bound from one-factor slicing:
`W(Ω^n; Λ) + (n - 1) c_N B_n(Λ) ≤ L_{0, d} V R_{d/2}(Ω^{n-1}; Λ)` for `d ≥ 2`, `n ≥ 2`, `Λ > 0`. -/
theorem regime_B_main_lower {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hcN : 0 ≤ c_N)
    {n : ℕ} (hn : 2 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) :
    weyl (d : ℝ) V n Λ + ((n - 1 : ℕ) : ℝ) * c_N * boundaryUnit (d : ℝ) V n Λ ≤
      L 0 (d : ℝ) * V * T.Rm (n - 1) ((d : ℝ) / 2) Λ := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  have hL0d : 0 < L 0 (d : ℝ) := L_pos le_rfl hd0
  have hglob := global_binomial_lower T hd hV.le hcN (n - 1)
    (g := (d : ℝ) / 2) (by linarith) hΛ.le
  have hsub : range 2 ⊆ range (n - 1 + 1) := by
    intro j hj; rw [mem_range] at hj ⊢; omega
  have hkeep : ∑ j ∈ range 2,
      ((n - 1).choose j : ℝ) * V ^ ((n - 1) - j) * c_N ^ j *
        L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d - j) *
        Λ ^ ((d : ℝ) / 2 + (((n - 1 : ℕ) : ℝ) * d - j) / 2)
      ≤ T.Rm (n - 1) ((d : ℝ) / 2) Λ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_) hglob
    have hjm : j ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdim : 0 ≤ ((n - 1 : ℕ) : ℝ) * d - j := by
      have : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hjm
      nlinarith
    have := (L_pos (γ := (d : ℝ) / 2) (by linarith) hdim).le
    positivity
  have hsum2 : ∑ j ∈ range 2,
      ((n - 1).choose j : ℝ) * V ^ ((n - 1) - j) * c_N ^ j *
        L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d - j) *
        Λ ^ ((d : ℝ) / 2 + (((n - 1 : ℕ) : ℝ) * d - j) / 2)
      = V ^ (n - 1) * L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d) *
          Λ ^ ((n : ℝ) * d / 2) +
        ((n - 1 : ℕ) : ℝ) * V ^ (n - 2) * c_N *
          L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d - 1) *
          Λ ^ (((n : ℝ) * d - 1) / 2) := by
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, pow_zero, pow_one,
      Nat.cast_zero, Nat.cast_one, sub_zero, one_mul, mul_one]
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    have hexp0 : (d : ℝ) / 2 + ((n - 1 : ℕ) : ℝ) * d / 2 = (n : ℝ) * d / 2 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    have hexp1 : (d : ℝ) / 2 + (((n - 1 : ℕ) : ℝ) * d - 1) / 2 = ((n : ℝ) * d - 1) / 2 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [hsub2, hexp0, hexp1]
  have hmul := mul_le_mul_of_nonneg_left (hsum2 ▸ hkeep) (mul_nonneg hL0d.le hV.le)
  refine le_trans (le_of_eq ?_) hmul
  rw [mul_add]
  have hV1 : V * V ^ (n - 1) = V ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn1]
  have hV2 : V * V ^ (n - 2) = V ^ (n - 1) := by
    rw [mul_comm, ← pow_succ]
    congr 1; omega
  have hLmain := L_regimeB_main hd0 hn1
  have hLj1 := L_regimeB_j1 hd0 hn1
  unfold weyl boundaryUnit
  congr 1
  · calc L 0 ((n : ℝ) * d) * V ^ n * Λ ^ ((n : ℝ) * d / 2)
        = (L 0 (d : ℝ) * L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d)) *
            (V * V ^ (n - 1)) * Λ ^ ((n : ℝ) * d / 2) := by rw [hLmain, hV1]
      _ = _ := by ring
  · calc ((n - 1 : ℕ) : ℝ) * c_N *
          (L 0 ((n : ℝ) * d - 1) * V ^ (n - 1) * Λ ^ (((n : ℝ) * d - 1) / 2))
        = ((n - 1 : ℕ) : ℝ) * c_N *
            ((L 0 (d : ℝ) * L ((d : ℝ) / 2) (((n - 1 : ℕ) : ℝ) * d - 1)) *
              (V * V ^ (n - 2)) * Λ ^ (((n : ℝ) * d - 1) / 2)) := by rw [hLj1, hV2]
      _ = _ := by ring

/-- Regime B remainder bound for `d ≥ 3`:
`C * R_{(d-1)/2}(Ω^{n-1}; Λ) ≤ C_rem_ge3 * B_n(Λ)` for all `n ≥ 2` and `Λ ≥ A n^3`. -/
theorem regime_B_rem_ge3 {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd3 : 3 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hM : 0 ≤ M_ε) (hC : 0 ≤ C)
    {n : ℕ} (hn : 2 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) (hΛA : A_thresh d V κ * (n : ℝ) ^ 3 ≤ Λ) :
    C * T.Rm (n - 1) (((d : ℝ) - 1) / 2) Λ ≤
      C_rem_ge3 d V κ M_ε C * boundaryUnit (d : ℝ) V n Λ := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hS0 : 0 < S_0 d V κ := S_0_pos hd2 hV hκ
  have hg1 : (1 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith
  have hmub := master_upper_bound T hd2 hV hκ.le hM (n - 1) hg1 hΛ
  set Q_B : ℝ := 2 * π * (((n - 1 : ℕ) : ℝ) * d + 2 * (((d : ℝ) - 1) / 2) + 2) / Λ
  have hQ_pos : 0 < Q_B := by positivity
  -- Simplify `((n - 1) * d + (d - 1) + 2) = n * d + 1 ≤ 2 * n * d`
  have hnum : ((n - 1 : ℕ) : ℝ) * d + 2 * (((d : ℝ) - 1) / 2) + 2 = (n : ℝ) * d + 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; ring
  have hQ_le : Q_B ≤ 4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2 := by
    have hΛ_ge : (n : ℝ) ^ 3 / (S_0 d V κ) ^ 2 ≤ Λ := by
      unfold A_thresh at hΛA; linarith [show 1 / (S_0 d V κ) ^ 2 * (n : ℝ) ^ 3 =
        (n : ℝ) ^ 3 / (S_0 d V κ) ^ 2 by ring]
    have hnd1 : (n : ℝ) * d + 1 ≤ 2 * ((n : ℝ) * d) := by nlinarith
    have hnum_le : 2 * π * (((n - 1 : ℕ) : ℝ) * d + 2 * (((d : ℝ) - 1) / 2) + 2) ≤
        4 * π * (d : ℝ) * (n : ℝ) := by
      rw [hnum]; nlinarith [pi_pos]
    calc Q_B ≤ 4 * π * (d : ℝ) * (n : ℝ) / ((n : ℝ) ^ 3 / (S_0 d V κ) ^ 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hΛ_ge
      _ = 4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2 := by field_simp
  -- Bound `(n - 1) * α_B ≤ 41 * √2`
  have hα_le : ((n - 1 : ℕ) : ℝ) * ((((41 / 40 : ℝ) * κ) / V) * √Q_B) ≤ 41 * √2 := by
    have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have hsq : √Q_B ≤ √(4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2) := sqrt_le_sqrt hQ_le
    have hsq_eq : √(4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2) =
        √2 * √(2 * π * (d : ℝ)) * S_0 d V κ / (n : ℝ) := by
      have h1 : 4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2 =
          (2 * (2 * π * (d : ℝ))) * (S_0 d V κ / (n : ℝ)) ^ 2 := by ring
      rw [h1, sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq (by positivity)]
      ring
    have hks_S0 : (κ * √(2 * π * (d : ℝ)) / V) * S_0 d V κ = 40 := by
      unfold S_0 kappaStar
      have hks : 0 < κ * √(2 * π * (d : ℝ)) / V := kappaStar_pos hd2 hV hκ
      field_simp
    calc ((n - 1 : ℕ) : ℝ) * ((((41 / 40 : ℝ) * κ) / V) * √Q_B)
        ≤ (n : ℝ) * ((((41 / 40 : ℝ) * κ) / V) *
            (√2 * √(2 * π * (d : ℝ)) * S_0 d V κ / (n : ℝ))) := by
          rw [← hsq_eq]; gcongr
      _ = (41 / 40 : ℝ) * √2 * ((κ * √(2 * π * (d : ℝ)) / V) * S_0 d V κ) := by field_simp
      _ = 41 * √2 := by rw [hks_S0]; ring
  -- Bound `(n - 1) * β_B ≤ (M_ε / V) * (4 * π * d * S_0^2)^(d / 2)`
  have hβ_le : ((n - 1 : ℕ) : ℝ) * ((M_ε / V) * Q_B ^ ((d : ℝ) / 2)) ≤
      (M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2) := by
    have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have hQp : Q_B ^ ((d : ℝ) / 2) ≤
        (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2) / (n : ℝ) ^ d := by
      have h1 := rpow_le_rpow hQ_pos.le hQ_le (by positivity : 0 ≤ (d : ℝ) / 2)
      have hden : ((n : ℝ) ^ 2) ^ ((d : ℝ) / 2) = (n : ℝ) ^ d := by
        rw [← rpow_natCast (n : ℝ) 2, ← rpow_mul hn0.le]
        have : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
        rw [this, rpow_natCast]
      have h2 : (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2 / (n : ℝ) ^ 2) ^ ((d : ℝ) / 2) =
          (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2) / (n : ℝ) ^ d := by
        rw [div_rpow (by positivity) (by positivity), hden]
      exact h1.trans_eq h2
    have hn_le_nd : (n : ℝ) ≤ (n : ℝ) ^ d := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ hn1_r (by omega)
    have hdiv_le : (n : ℝ) / (n : ℝ) ^ d ≤ 1 := (div_le_one (pow_pos hn0 d)).mpr hn_le_nd
    calc ((n - 1 : ℕ) : ℝ) * ((M_ε / V) * Q_B ^ ((d : ℝ) / 2))
        ≤ (n : ℝ) * ((M_ε / V) *
            ((4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2) / (n : ℝ) ^ d)) := by gcongr
      _ = ((n : ℝ) / (n : ℝ) ^ d) *
            ((M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2)) := by ring
      _ ≤ 1 * ((M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2)) := by gcongr
      _ = _ := one_mul _
  -- Bound `(1 + α_B + β_B)^(n - 1) ≤ exp(...)`
  have hpow_le :
      (1 + (((41 / 40 : ℝ) * κ) / V) * √Q_B + (M_ε / V) * Q_B ^ ((d : ℝ) / 2)) ^ (n - 1) ≤
        exp (41 * √2 + (M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2)) := by
    have h1 : 1 + (((41 / 40 : ℝ) * κ) / V) * √Q_B + (M_ε / V) * Q_B ^ ((d : ℝ) / 2) ≤
        exp ((((41 / 40 : ℝ) * κ) / V) * √Q_B + (M_ε / V) * Q_B ^ ((d : ℝ) / 2)) := by
      linarith [add_one_le_exp ((((41 / 40 : ℝ) * κ) / V) * √Q_B + (M_ε / V) * Q_B ^ ((d : ℝ) / 2))]
    have hp := pow_le_pow_left₀ (by positivity) h1 (n - 1)
    rw [← exp_nat_mul] at hp
    refine hp.trans (exp_le_exp.mpr ?_)
    rw [mul_add]
    linarith
  -- Identify `rieszCl d V (n - 1) ((d - 1) / 2) Λ = (1 / L 0 (d - 1)) * boundaryUnit d V n Λ`
  have hrcl_eq : rieszCl (d : ℝ) V (n - 1) (((d : ℝ) - 1) / 2) Λ =
      (1 / L 0 ((d : ℝ) - 1)) * boundaryUnit (d : ℝ) V n Λ := by
    unfold rieszCl boundaryUnit
    have hLrem := L_regimeB_rem hd1 hn1
    have hL0d1 : L 0 ((d : ℝ) - 1) ≠ 0 := (L_pos le_rfl (by linarith)).ne'
    have hexp : ((d : ℝ) - 1) / 2 + ((n - 1 : ℕ) : ℝ) * d / 2 = ((n : ℝ) * d - 1) / 2 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [hexp, ← hLrem]
    field_simp
  unfold C_rem_ge3
  have hrcl_nn : 0 ≤ rieszCl (d : ℝ) V (n - 1) (((d : ℝ) - 1) / 2) Λ := by
    unfold rieszCl
    have := (L_pos (γ := ((d : ℝ) - 1) / 2) (m := ((n - 1 : ℕ) : ℝ) * d) (by linarith) (by positivity)).le
    positivity
  calc C * T.Rm (n - 1) (((d : ℝ) - 1) / 2) Λ
      ≤ C * (rieszCl (d : ℝ) V (n - 1) (((d : ℝ) - 1) / 2) Λ *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q_B + (M_ε / V) * Q_B ^ ((d : ℝ) / 2)) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hmub hC
    _ ≤ C * (rieszCl (d : ℝ) V (n - 1) (((d : ℝ) - 1) / 2) Λ *
          exp (41 * √2 + (M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2))) := by
        gcongr
    _ = C / L 0 ((d : ℝ) - 1) *
          exp (41 * √2 + (M_ε / V) * (4 * π * (d : ℝ) * (S_0 d V κ) ^ 2) ^ ((d : ℝ) / 2)) *
          boundaryUnit (d : ℝ) V n Λ := by
        rw [hrcl_eq]; ring

/-- Regime B remainder bound for `d = 2` using the elementary AM-GM comparison:
`R_{1/2}(Λ) ≤ (√D / (2 √Λ)) R_1((1 + 1/D) Λ) ≤ q(D) (1 + α₂ + β₂)^(n-1) R_{1/2}^{cl}(Λ)`,
yielding `C * R_{1/2}(Ω^{n-1}; Λ) ≤ C_rem_dim2 * B_n(Λ)` for all `n ≥ 2` and `Λ ≥ A n^3`. -/
theorem regime_B_rem_dim2 {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData 2 V κ c_N M_ε U_ε C)
    (hV : 0 < V) (hκ : 0 < κ) (hM : 0 ≤ M_ε) (hC : 0 ≤ C)
    {n : ℕ} (hn : 2 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) (hΛA : A_thresh 2 V κ * (n : ℝ) ^ 3 ≤ Λ) :
    C * T.Rm (n - 1) (1 / 2) Λ ≤
      C_rem_dim2 V κ M_ε C * boundaryUnit 2 V n Λ := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hS0 : 0 < S_0 2 V κ := S_0_pos le_rfl hV hκ
  set D : ℝ := ((n - 1 : ℕ) : ℝ) * 2
  have hD2 : 2 ≤ D := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    simp only [D]; linarith
  have hD0 : 0 < D := by linarith
  set Λ' : ℝ := (1 + 1 / D) * Λ
  have h1D_pos : 0 < 1 + 1 / D := by positivity
  have hΛ'_gt : Λ < Λ' := by
    simp only [Λ']
    have hpos : 0 < Λ / D := div_pos hΛ hD0
    linarith [show (1 + 1 / D) * Λ = Λ + Λ / D by ring]
  have hΛ'_pos : 0 < Λ' := lt_trans hΛ hΛ'_gt
  -- Step 1: Elementary AM-GM bound `R_{1/2}(Λ) ≤ (√D / (2 √Λ)) R_1(Λ')`
  have hhalf := T.riesz_half_le_one (n - 1) D Λ hD0 hΛ
  -- Step 2: Master Upper Bound on `R_1(Ω^{n-1}; Λ')`
  have hmub := master_upper_bound T le_rfl hV hκ.le hM (n - 1) (g := 1) le_rfl hΛ'_pos
  set Q₂ : ℝ := 2 * π * (((n - 1 : ℕ) : ℝ) * (2 : ℕ) + 2 * 1 + 2) / Λ'
  have hQ₂_pos : 0 < Q₂ := by positivity
  -- Bound `Q₂ ≤ 8 π S_0^2 / n^2`
  have hQ₂_le : Q₂ ≤ 8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2 := by
    have hΛ_ge : (n : ℝ) ^ 3 / (S_0 2 V κ) ^ 2 ≤ Λ := by
      unfold A_thresh at hΛA; linarith [show 1 / (S_0 2 V κ) ^ 2 * (n : ℝ) ^ 3 =
        (n : ℝ) ^ 3 / (S_0 2 V κ) ^ 2 by ring]
    have hnum_le : ((n - 1 : ℕ) : ℝ) * (2 : ℕ) + 2 * 1 + 2 ≤ 4 * (n : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; norm_num; linarith
    have hnum_pi : 2 * π * (((n - 1 : ℕ) : ℝ) * (2 : ℕ) + 2 * 1 + 2) ≤ 8 * π * (n : ℝ) := by
      nlinarith [pi_pos]
    calc Q₂ ≤ 8 * π * (n : ℝ) / ((n : ℝ) ^ 3 / (S_0 2 V κ) ^ 2) :=
            div_le_div₀ (by positivity) hnum_pi (by positivity) (hΛ_ge.trans hΛ'_gt.le)
      _ = 8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2 := by field_simp
  -- Bound `(n - 1) * α₂ ≤ 41 * √2`
  have hα₂_le : ((n - 1 : ℕ) : ℝ) * ((((41 / 40 : ℝ) * κ) / V) * √Q₂) ≤ 41 * √2 := by
    have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have hsq : √Q₂ ≤ √(8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2) := sqrt_le_sqrt hQ₂_le
    have hsq_eq : √(8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2) =
        √2 * √(2 * π * ((2 : ℕ) : ℝ)) * S_0 2 V κ / (n : ℝ) := by
      have h1 : 8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2 =
          (2 * (2 * π * ((2 : ℕ) : ℝ))) * (S_0 2 V κ / (n : ℝ)) ^ 2 := by norm_num; ring
      rw [h1, sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq (by positivity)]
      ring
    have hks_S0 : (κ * √(2 * π * ((2 : ℕ) : ℝ)) / V) * S_0 2 V κ = 40 := by
      unfold S_0 kappaStar
      have hks : 0 < κ * √(2 * π * ((2 : ℕ) : ℝ)) / V := kappaStar_pos le_rfl hV hκ
      field_simp
    calc ((n - 1 : ℕ) : ℝ) * ((((41 / 40 : ℝ) * κ) / V) * √Q₂)
        ≤ (n : ℝ) * ((((41 / 40 : ℝ) * κ) / V) *
            (√2 * √(2 * π * ((2 : ℕ) : ℝ)) * S_0 2 V κ / (n : ℝ))) := by
          rw [← hsq_eq]; gcongr
      _ = (41 / 40 : ℝ) * √2 * ((κ * √(2 * π * ((2 : ℕ) : ℝ)) / V) * S_0 2 V κ) := by field_simp
      _ = 41 * √2 := by rw [hks_S0]; ring
  -- Bound `(n - 1) * β₂ ≤ (M_ε / V) * (8 * π * S_0^2)`
  have hβ₂_le : ((n - 1 : ℕ) : ℝ) * ((M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ≤
      (M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2) := by
    have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have hexp1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hexp1, rpow_one]
    calc ((n - 1 : ℕ) : ℝ) * ((M_ε / V) * Q₂)
        ≤ (n : ℝ) * ((M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2 / (n : ℝ) ^ 2)) := by gcongr
      _ = (1 / (n : ℝ)) * ((M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2)) := by field_simp
      _ ≤ 1 * ((M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2)) := by
          gcongr; exact (div_le_one hn0).mpr hn1_r
      _ = _ := one_mul _
  -- Bound `(1 + α₂ + β₂)^(n - 1) ≤ exp(41 √2 + (M_ε / V) * 8 π S_0^2)`
  have hpow₂_le :
      (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ^ (n - 1) ≤
        exp (41 * √2 + (M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2)) := by
    have h1 : 1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2) ≤
        exp ((((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) := by
      linarith [add_one_le_exp
        ((((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2))]
    have hp := pow_le_pow_left₀ (by positivity) h1 (n - 1)
    rw [← exp_nat_mul] at hp
    refine hp.trans (exp_le_exp.mpr ?_)
    rw [mul_add]
    linarith
  -- Step 3: Bound `q(D) := (√D / 2) * (L_{1, D} / L_{1/2, D}) * (1 + 1/D)^(1 + D/2)`
  have h1D_pow : (1 + 1 / D) ^ (1 + D / 2) ≤ (3 / 2 : ℝ) * exp (1 / 2) := by
    rw [rpow_add h1D_pos, rpow_one]
    have hlin : 1 + 1 / D ≤ 3 / 2 := by
      have : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD2
      linarith
    have hexp : (1 + 1 / D) ^ (D / 2) ≤ exp (1 / 2) := by
      have h1 : 1 + 1 / D ≤ exp (1 / D) := by linarith [add_one_le_exp (1 / D)]
      have h2 := rpow_le_rpow h1D_pos.le h1 (by positivity : 0 ≤ D / 2)
      rw [← exp_mul] at h2
      have h3 : (1 / D) * (D / 2) = 1 / 2 := by field_simp
      rwa [h3] at h2
    exact mul_le_mul hlin hexp (by positivity) (by norm_num)
  have hq_le : (√D / 2) * (L 1 D / L (1 / 2) D) * (1 + 1 / D) ^ (1 + D / 2) ≤
      (3 / 2 : ℝ) * √(2 / π) * exp (1 / 2) := by
    have hL := sqrt_half_L_one_div_L_half_le hD0
    calc (√D / 2) * (L 1 D / L (1 / 2) D) * (1 + 1 / D) ^ (1 + D / 2)
        ≤ √(2 / π) * ((3 / 2 : ℝ) * exp (1 / 2)) :=
          mul_le_mul hL h1D_pow (by positivity) (by positivity)
      _ = (3 / 2 : ℝ) * √(2 / π) * exp (1 / 2) := by ring
  -- Step 4: Identify `(√D / (2 √Λ)) * rieszCl 2 V (n - 1) 1 Λ' = q(D) * (1 / L 0 1) * boundaryUnit 2 V n Λ`
  have hpref : (√D / (2 * √Λ)) * rieszCl ((2 : ℕ) : ℝ) V (n - 1) 1 Λ' =
      ((√D / 2) * (L 1 D / L (1 / 2) D) * (1 + 1 / D) ^ (1 + D / 2)) *
        ((1 / L 0 1) * boundaryUnit 2 V n Λ) := by
    unfold rieszCl boundaryUnit
    have hLrem := L_regimeB_rem (d := 2) (by norm_num) hn1
    have hLhalf_ne : L (1 / 2) D ≠ 0 := (L_pos (by norm_num) hD0.le).ne'
    have hL01_ne : L 0 1 ≠ 0 := (L_pos le_rfl zero_le_one).ne'
    have hDcast : ((n - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = D := by simp only [D]; norm_num
    have h2sub1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h2sub1] at hLrem
    have hLrem' : L 0 1 * L (1 / 2) D = L 0 ((n : ℝ) * 2 - 1) := by
      simpa only [D] using hLrem
    rw [hDcast]
    simp only [Λ']
    rw [mul_rpow h1D_pos.le hΛ.le]
    have hΛ_exp : Λ ^ (1 + D / 2) / √Λ = Λ ^ (((n : ℝ) * 2 - 1) / 2) := by
      rw [sqrt_eq_rpow, ← rpow_sub hΛ]
      congr 1
      simp only [D]
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [← hLrem', ← hΛ_exp]
    have hsΛ : √Λ ≠ 0 := (sqrt_pos.mpr hΛ).ne'
    field_simp
  -- Step 5: Assemble
  have hBnn : 0 ≤ boundaryUnit 2 V n Λ := (boundaryUnit_pos (by norm_num) hV hn1 hΛ).le
  have hL01_pos : 0 < L 0 1 := L_pos le_rfl zero_le_one
  have hR1_le : T.Rm (n - 1) (1 / 2) Λ ≤
      (√D / (2 * √Λ)) * (rieszCl ((2 : ℕ) : ℝ) V (n - 1) 1 Λ' *
        (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ^ (n - 1)) :=
    hhalf.trans (mul_le_mul_of_nonneg_left hmub (by positivity))
  unfold C_rem_dim2
  calc C * T.Rm (n - 1) (1 / 2) Λ
      ≤ C * ((√D / (2 * √Λ)) * (rieszCl ((2 : ℕ) : ℝ) V (n - 1) 1 Λ' *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ^ (n - 1))) :=
        mul_le_mul_of_nonneg_left hR1_le hC
    _ = C * (((√D / (2 * √Λ)) * rieszCl ((2 : ℕ) : ℝ) V (n - 1) 1 Λ') *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ^ (n - 1)) := by
        ring
    _ = C * (((√D / 2) * (L 1 D / L (1 / 2) D) * (1 + 1 / D) ^ (1 + D / 2)) *
          ((1 / L 0 1) * boundaryUnit 2 V n Λ) *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₂ + (M_ε / V) * Q₂ ^ (((2 : ℕ) : ℝ) / 2)) ^ (n - 1)) := by
        rw [hpref]
    _ ≤ C * (((3 / 2 : ℝ) * √(2 / π) * exp (1 / 2)) *
          ((1 / L 0 1) * boundaryUnit 2 V n Λ) *
          exp (41 * √2 + (M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2))) := by
        gcongr
    _ = C / L 0 1 * ((3 / 2 : ℝ) * √(2 / π) * exp (1 / 2)) *
          exp (41 * √2 + (M_ε / V) * (8 * π * (S_0 2 V κ) ^ 2)) * boundaryUnit 2 V n Λ := by
        ring

/-- Unified Regime B remainder bound for all `d ≥ 2`. -/
theorem regime_B_rem {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hM : 0 ≤ M_ε) (hC : 0 ≤ C)
    {n : ℕ} (hn : 2 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) (hΛA : A_thresh d V κ * (n : ℝ) ^ 3 ≤ Λ) :
    C * T.Rm (n - 1) (((d : ℝ) - 1) / 2) Λ ≤
      C_rem d V κ M_ε C * boundaryUnit (d : ℝ) V n Λ := by
  by_cases hd2 : d = 2
  · subst hd2
    unfold C_rem
    simp only [↓reduceIte]
    have hhalf : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    exact regime_B_rem_dim2 T hV hκ hM hC hn hΛ hΛA
  · have hd3 : 3 ≤ d := by omega
    unfold C_rem
    simp only [hd2, ↓reduceIte]
    exact regime_B_rem_ge3 T hd3 hV hκ hM hC hn hΛ hΛA

/-- **Regime B**: For every `d ≥ 2`, `n ≥ 2` with `C_rem < (n - 1) c_N`, and every
`Λ ≥ A n^3` (equivalently `0 < S ≤ S_0`), strict Neumann Polya holds: `W(Ω^n; Λ) < N_N(Ω^n; Λ)`. -/
theorem regime_B {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hcN : 0 < c_N) (hM : 0 ≤ M_ε) (hC : 0 ≤ C)
    {n : ℕ} (hn : 2 ≤ n) (hn_rem : C_rem d V κ M_ε C < ((n - 1 : ℕ) : ℝ) * c_N)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛA : A_thresh d V κ * (n : ℝ) ^ 3 ≤ Λ) :
    weyl (d : ℝ) V n Λ < T.N n Λ := by
  have hn1 : 1 ≤ n := by omega
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hslice := T.one_factor_slice_HN n Λ hn1 hΛ.le
  have hmain := regime_B_main_lower T hd hV hcN.le hn hΛ
  have hrem := regime_B_rem T hd hV hκ hM hC hn hΛ hΛA
  have hBpos : 0 < boundaryUnit (d : ℝ) V n Λ := boundaryUnit_pos hd1 hV hn1 hΛ
  have hsurplus : 0 < (((n - 1 : ℕ) : ℝ) * c_N - C_rem d V κ M_ε C) * boundaryUnit (d : ℝ) V n Λ :=
    mul_pos (by linarith) hBpos
  linarith

end NeumannTensorPowerPolya
