module

public import Mathlib

@[expose] public section

/-!
# Semiclassical Riesz-mean constants, Gamma ratio bounds, and Beta lifting

This module defines the semiclassical Riesz-mean constant
`L γ m = Γ(γ + 1) / ((4π)^(m / 2) * Γ(γ + 1 + m / 2))`
and establishes:
1. Positivity and the exact Beta-lifting product rule `L γ a * L (γ + a / 2) b = L γ (a + b)`.
2. Exact Gamma telescoping identities used in Regime B and Corollary 2.
3. Exact Gamma ratio bounds `(x - t - 1)^t ≤ Γ(x) / Γ(x - t) ≤ x^t` from log-convexity of `Γ`,
   yielding the two-sided ratio bounds on `L γ (D - k) / L γ D` and the `d = 2` ratio bound.
4. The exact real Beta-integral lifting identity for shifted powers `(u - a)_+^(1 + m / 2)`.
-/

namespace NeumannTensorPowerPolya

open Real

/-- Positive part `x_+ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

theorem posPart_mono {x y : ℝ} (h : x ≤ y) : posPart x ≤ posPart y :=
  max_le_max_right 0 h

/-- Shift composition: `((Λ - U)_+ - s)_+ = (Λ - (U + s))_+` for `U ≥ 0, s ≥ 0`. -/
theorem posPart_sub_posPart {Λ U s : ℝ} (hs : 0 ≤ s) :
    posPart (posPart (Λ - U) - s) = posPart (Λ - (U + s)) := by
  unfold posPart
  by_cases h : 0 ≤ Λ - U
  · rw [max_eq_left h]
    congr 1; ring
  · push Not at h
    rw [max_eq_right h.le]
    have h1 : (0 : ℝ) - s ≤ 0 := by linarith
    have h2 : Λ - (U + s) ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_right h2]

/-- The semiclassical Riesz-mean constant `L_{γ, m}`. -/
noncomputable def L (γ m : ℝ) : ℝ :=
  Gamma (γ + 1) / ((4 * π) ^ (m / 2) * Gamma (γ + 1 + m / 2))

/-- The semiclassical Weyl counting function `W(Ω^n; Λ) = L_{0, n d} V^n Λ^(n d / 2)`. -/
noncomputable def weyl (d V : ℝ) (n : ℕ) (Λ : ℝ) : ℝ :=
  L 0 ((n : ℝ) * d) * V ^ n * Λ ^ ((n : ℝ) * d / 2)

/-- The semiclassical Riesz mean `R_γ^{cl}(Ω^n; Λ) = L_{γ, n d} V^n Λ^(γ + n d / 2)`. -/
noncomputable def rieszCl (d V : ℝ) (n : ℕ) (γ Λ : ℝ) : ℝ :=
  L γ ((n : ℝ) * d) * V ^ n * Λ ^ (γ + (n : ℝ) * d / 2)

/-- The Regime B boundary unit `B_n(Λ) = L_{0, n d - 1} V^(n - 1) Λ^((n d - 1) / 2)`. -/
noncomputable def boundaryUnit (d V : ℝ) (n : ℕ) (Λ : ℝ) : ℝ :=
  L 0 ((n : ℝ) * d - 1) * V ^ (n - 1) * Λ ^ (((n : ℝ) * d - 1) / 2)

theorem L_pos {γ m : ℝ} (hγ : 0 ≤ γ) (hm : 0 ≤ m) : 0 < L γ m := by
  unfold L
  have h1 : 0 < Gamma (γ + 1) := Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Gamma (γ + 1 + m / 2) := Gamma_pos_of_pos (by linarith)
  positivity

theorem L_zero_right {γ : ℝ} (hγ : 0 ≤ γ) : L γ 0 = 1 := by
  unfold L
  have h1 : Gamma (γ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  simp [h1]

/-- Exact Beta-lifting product rule: `L_{γ, a} * L_{γ + a/2, b} = L_{γ, a + b}`. -/
theorem L_mul {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) :
    L γ a * L (γ + a / 2) b = L γ (a + b) := by
  unfold L
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h1 : Gamma (γ + 1 + a / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have e1 : γ + a / 2 + 1 = γ + 1 + a / 2 := by ring
  have e2 : γ + 1 + a / 2 + b / 2 = γ + 1 + (a + b) / 2 := by ring
  have e3 : (4 * π) ^ ((a + b) / 2) = (4 * π) ^ (a / 2) * (4 * π) ^ (b / 2) := by
    rw [← rpow_add h4]; congr 1; ring
  have hp : (4 * π) ^ (a / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  rw [e1, e2, e3]
  field_simp

theorem L_one_eq_L_zero_div {D : ℝ} (hD : 0 ≤ D) : L 1 D = L 0 D / (1 + D / 2) := by
  unfold L
  have h2 : Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  have h3 : Gamma ((1 : ℝ) + 1 + D / 2) = (1 + D / 2) * Gamma (1 + D / 2) := by
    rw [show (1 : ℝ) + 1 + D / 2 = (1 + D / 2) + 1 by ring, Gamma_add_one (by positivity)]
  rw [h2, h3, zero_add, Gamma_one]
  have hG : Gamma (1 + D / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h4 : ((4 : ℝ) * π) ^ (D / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  field_simp

theorem L_ratio_one_zero {D : ℝ} (hD : 0 ≤ D) : L 1 D / L 0 D = 2 / (D + 2) := by
  rw [L_one_eq_L_zero_div hD]
  have h0 : L 0 D ≠ 0 := (L_pos le_rfl hD).ne'
  field_simp
  ring

theorem rieszCl_one_eq {d V : ℝ} (hd : 0 ≤ d) {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) :
    rieszCl d V n 1 Λ = (2 / ((n : ℝ) * d + 2)) * Λ * weyl d V n Λ := by
  unfold rieszCl weyl
  have hD : 0 ≤ (n : ℝ) * d := by positivity
  rw [L_one_eq_L_zero_div hD, rpow_add hΛ, rpow_one]
  have hden : (1 : ℝ) + (n : ℝ) * d / 2 ≠ 0 := by positivity
  have hden2 : (n : ℝ) * d + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Regime B main telescoping identity: `L_{0, d} * L_{d/2, (n-1)d} = L_{0, n d}`. -/
theorem L_regimeB_main {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    L 0 d * L (d / 2) (((n - 1 : ℕ) : ℝ) * d) = L 0 ((n : ℝ) * d) := by
  have h := L_mul (γ := 0) (a := d) (b := ((n - 1 : ℕ) : ℝ) * d) le_rfl hd
  rw [zero_add] at h
  rw [h, Nat.cast_sub hn, Nat.cast_one]
  congr 1; ring

/-- Regime B `j = 1` boundary telescoping identity:
`L_{0, d} * L_{d/2, (n-1)d - 1} = L_{0, n d - 1}`. -/
theorem L_regimeB_j1 {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    L 0 d * L (d / 2) (((n - 1 : ℕ) : ℝ) * d - 1) = L 0 ((n : ℝ) * d - 1) := by
  have h := L_mul (γ := 0) (a := d) (b := ((n - 1 : ℕ) : ℝ) * d - 1) le_rfl hd
  rw [zero_add] at h
  rw [h, Nat.cast_sub hn, Nat.cast_one]
  congr 1; ring

/-- Regime B remainder telescoping identity:
`L_{0, d - 1} * L_{(d-1)/2, (n-1)d} = L_{0, n d - 1}`. -/
theorem L_regimeB_rem {d : ℝ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    L 0 (d - 1) * L ((d - 1) / 2) (((n - 1 : ℕ) : ℝ) * d) = L 0 ((n : ℝ) * d - 1) := by
  have h := L_mul (γ := 0) (a := d - 1) (b := ((n - 1 : ℕ) : ℝ) * d) le_rfl (by linarith)
  rw [zero_add] at h
  rw [h, Nat.cast_sub hn, Nat.cast_one]
  congr 1; ring

/-- Corollary 2 mixed-product telescoping identity:
`L_{0, n d} * L_{n d / 2, m} = L_{0, n d + m}`. -/
theorem L_mixed_product {d m : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    L 0 ((n : ℝ) * d) * L ((n : ℝ) * d / 2) m = L 0 ((n : ℝ) * d + m) := by
  have h := L_mul (γ := 0) (a := (n : ℝ) * d) (b := m) le_rfl (by positivity)
  simpa only [zero_add] using h

theorem weyl_nonneg {d V : ℝ} (hd : 0 ≤ d) (hV : 0 ≤ V) (n : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ weyl d V n Λ := by
  unfold weyl
  have hL : 0 < L 0 ((n : ℝ) * d) := L_pos le_rfl (by positivity)
  positivity

theorem weyl_pos {d V : ℝ} (hd : 0 ≤ d) (hV : 0 < V) (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < weyl d V n Λ := by
  unfold weyl
  have hL : 0 < L 0 ((n : ℝ) * d) := L_pos le_rfl (by positivity)
  positivity

theorem boundaryUnit_pos {d V : ℝ} (hd : 1 ≤ d) (hV : 0 < V) {n : ℕ} (hn : 1 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ) : 0 < boundaryUnit d V n Λ := by
  unfold boundaryUnit
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnd : 0 ≤ (n : ℝ) * d - 1 := by nlinarith
  have hL : 0 < L 0 ((n : ℝ) * d - 1) := L_pos le_rfl hnd
  positivity

/-! ### Log-convexity of Gamma and exact Gamma ratio bounds (Lemma 5) -/

/-- Upper Gamma ratio bound from log-convexity of `Γ`:
`Γ(x) / Γ(x - t) ≤ x^t` for `x - t > 0` and `t ≥ 0`. -/
theorem Gamma_div_Gamma_le {x t : ℝ} (hxt : 0 < x - t) (ht : 0 ≤ t) :
    Gamma x / Gamma (x - t) ≤ x ^ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [sub_zero, rpow_zero, div_self (Gamma_pos_of_pos (by linarith)).ne']
  · have hx : 0 < x := by linarith
    have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
    have hGxt : 0 < Gamma (x - t) := Gamma_pos_of_pos hxt
    have hconv := Real.convexOn_log_Gamma
    have hslope := hconv.secant_mono (a := x) (x := x - t) (y := x + 1)
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hxt) (Set.mem_Ioi.mpr (by linarith))
      (by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply] at hslope
    have hsub1 : x - t - x = -t := by ring
    have hsub2 : x + 1 - x = 1 := by ring
    rw [hsub1, hsub2, div_one] at hslope
    have hstep : log (Gamma (x + 1)) - log (Gamma x) = log x := by
      rw [Gamma_add_one hx.ne', log_mul hx.ne' hGx.ne']
      ring
    rw [hstep] at hslope
    have hlog : log (Gamma x) - log (Gamma (x - t)) ≤ t * log x := by
      have hmul : (log (Gamma (x - t)) - log (Gamma x)) / (-t)
          = (log (Gamma x) - log (Gamma (x - t))) / t := by
        field_simp
        ring
      rw [hmul, div_le_iff₀ ht_pos] at hslope
      linarith
    rw [← log_div hGx.ne' hGxt.ne', ← log_rpow hx] at hlog
    exact (log_le_log_iff (div_pos hGx hGxt) (rpow_pos_of_pos hx t)).mp hlog

/-- Lower Gamma ratio bound from log-convexity of `Γ`:
`(x - t - 1)^t ≤ Γ(x) / Γ(x - t)` for `x - t > 1` and `t ≥ 0`. -/
theorem le_Gamma_div_Gamma {x t : ℝ} (hxt : 1 < x - t) (ht : 0 ≤ t) :
    (x - t - 1) ^ t ≤ Gamma x / Gamma (x - t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [sub_zero, rpow_zero, div_self (Gamma_pos_of_pos (by linarith)).ne']
  · have hx : 0 < x := by linarith
    have hxt0 : 0 < x - t := by linarith
    have hxt1 : 0 < x - t - 1 := by linarith
    have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
    have hGxt : 0 < Gamma (x - t) := Gamma_pos_of_pos hxt0
    have hconv := Real.convexOn_log_Gamma
    have hslope := hconv.secant_mono (a := x - t) (x := x - t - 1) (y := x)
      (Set.mem_Ioi.mpr hxt0) (Set.mem_Ioi.mpr hxt1) (Set.mem_Ioi.mpr hx)
      (by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply] at hslope
    have hsub1 : x - t - 1 - (x - t) = -1 := by ring
    have hsub2 : x - (x - t) = t := by ring
    rw [hsub1, hsub2] at hslope
    have hstep : (log (Gamma (x - t - 1)) - log (Gamma (x - t))) / (-1) = log (x - t - 1) := by
      have hG : Gamma (x - t) = (x - t - 1) * Gamma (x - t - 1) := by
        have h := Gamma_add_one hxt1.ne'
        rwa [sub_add_cancel] at h
      rw [hG, log_mul hxt1.ne' (Gamma_pos_of_pos hxt1).ne']
      ring
    rw [hstep, le_div_iff₀ ht_pos] at hslope
    have hlog : log ((x - t - 1) ^ t) ≤ log (Gamma x / Gamma (x - t)) := by
      rw [log_rpow hxt1, log_div hGx.ne' hGxt.ne']
      linarith
    exact (log_le_log_iff (rpow_pos_of_pos hxt1 t) (div_pos hGx hGxt)).mp hlog

/-- Exact formula for the ratio `L_{γ, D - k} / L_{γ, D}`. -/
theorem L_div_L_eq {γ D k : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hkD : k ≤ D) :
    L γ (D - k) / L γ D =
      (4 * π) ^ (k / 2) * (Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2)) := by
  unfold L
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have hG1 : Gamma (γ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Gamma (γ + 1 + D / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Gamma (γ + 1 + (D - k) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hp1 : (4 * π) ^ ((D - k) / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  have hp2 : (4 * π) ^ (D / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  have hpow : (4 * π) ^ (D / 2) = (4 * π) ^ ((D - k) / 2) * (4 * π) ^ (k / 2) := by
    rw [← rpow_add h4]; congr 1; ring
  rw [hpow]
  field_simp

/-- Lemma 5 (upper ratio bound):
`L_{γ, D - k} / L_{γ, D} ≤ (2π (D + 2γ + 2))^(k / 2)` for `γ ≥ 0`, `0 ≤ k ≤ D`. -/
theorem L_div_L_le {γ D k : ℝ} (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hkD : k ≤ D) :
    L γ (D - k) / L γ D ≤ (2 * π * (D + 2 * γ + 2)) ^ (k / 2) := by
  rw [L_div_L_eq hγ (by linarith) hkD]
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have hxt : (γ + 1 + D / 2) - k / 2 = γ + 1 + (D - k) / 2 := by ring
  have hgam : Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2)
      ≤ (γ + 1 + D / 2) ^ (k / 2) := by
    rw [← hxt]
    exact Gamma_div_Gamma_le (by linarith) (by linarith)
  calc (4 * π) ^ (k / 2) * (Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2))
      ≤ (4 * π) ^ (k / 2) * (γ + 1 + D / 2) ^ (k / 2) := by gcongr
    _ = ((4 * π) * (γ + 1 + D / 2)) ^ (k / 2) := by
        rw [← mul_rpow (by positivity) (by linarith)]
    _ = (2 * π * (D + 2 * γ + 2)) ^ (k / 2) := by
        congr 1; ring

/-- Lemma 5 (lower ratio bound):
`(2π (D - k + 2γ))^(k / 2) ≤ L_{γ, D - k} / L_{γ, D}` for `γ > 0`, `0 ≤ k ≤ D`. -/
theorem le_L_div_L {γ D k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k) (hkD : k ≤ D) :
    (2 * π * (D - k + 2 * γ)) ^ (k / 2) ≤ L γ (D - k) / L γ D := by
  rw [L_div_L_eq hγ.le (by linarith) hkD]
  have hxt : (γ + 1 + D / 2) - k / 2 = γ + 1 + (D - k) / 2 := by ring
  have hgam : (γ + (D - k) / 2) ^ (k / 2)
      ≤ Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2) := by
    have h1 := le_Gamma_div_Gamma (x := γ + 1 + D / 2) (t := k / 2) (by linarith) (by linarith)
    rw [show γ + 1 + D / 2 - k / 2 - 1 = γ + (D - k) / 2 by ring, hxt] at h1
    exact h1
  calc (2 * π * (D - k + 2 * γ)) ^ (k / 2)
      = ((4 * π) * (γ + (D - k) / 2)) ^ (k / 2) := by congr 1; ring
    _ = (4 * π) ^ (k / 2) * (γ + (D - k) / 2) ^ (k / 2) := by
        rw [mul_rpow (by positivity) (by linarith)]
    _ ≤ (4 * π) ^ (k / 2) * (Gamma (γ + 1 + D / 2) / Gamma (γ + 1 + (D - k) / 2)) := by
        gcongr

/-- Ratio bound needed for the `d = 2` Regime B estimate:
`(√D / 2) * (L_{1, D} / L_{1/2, D}) ≤ √(2 / π)` for every `D > 0`. -/
theorem sqrt_half_L_one_div_L_half_le {D : ℝ} (hD : 0 < D) :
    (√D / 2) * (L 1 D / L (1 / 2) D) ≤ √(2 / π) := by
  have hG2 : Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  have hG32 : Gamma ((1 / 2 : ℝ) + 1) = √π / 2 := by
    rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have h4 : ((4 : ℝ) * π) ^ (D / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  have hGd1 : 0 < Gamma ((1 / 2 : ℝ) + 1 + D / 2) := Gamma_pos_of_pos (by linarith)
  have hGd2 : 0 < Gamma ((1 : ℝ) + 1 + D / 2) := Gamma_pos_of_pos (by linarith)
  have hratio : L 1 D / L (1 / 2) D =
      (2 / √π) * (Gamma ((1 / 2 : ℝ) + 1 + D / 2) / Gamma ((1 : ℝ) + 1 + D / 2)) := by
    unfold L
    rw [hG2, hG32]
    have hsp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  rw [hratio]
  have hgam : (D / 2) ^ (1 / 2 : ℝ) ≤
      Gamma ((1 : ℝ) + 1 + D / 2) / Gamma ((1 / 2 : ℝ) + 1 + D / 2) := by
    have h1 := le_Gamma_div_Gamma (x := (1 : ℝ) + 1 + D / 2) (t := 1 / 2) (by linarith) (by norm_num)
    have hsub1 : (1 : ℝ) + 1 + D / 2 - 1 / 2 = 1 / 2 + 1 + D / 2 := by ring
    have hsub2 : (1 / 2 : ℝ) + 1 + D / 2 - 1 = 1 / 2 + D / 2 := by ring
    rw [hsub1, hsub2] at h1
    calc (D / 2) ^ (1 / 2 : ℝ) ≤ (1 / 2 + D / 2) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ Gamma ((1 : ℝ) + 1 + D / 2) / Gamma ((1 / 2 : ℝ) + 1 + D / 2) := h1
  have hinv : Gamma ((1 / 2 : ℝ) + 1 + D / 2) / Gamma ((1 : ℝ) + 1 + D / 2)
      ≤ 1 / √(D / 2) := by
    rw [← sqrt_eq_rpow] at hgam
    have hpos : 0 < √(D / 2) := sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hGd2 hpos, one_mul]
    rw [le_div_iff₀ hGd1] at hgam
    linarith
  have hsp : 0 < √π := sqrt_pos.mpr pi_pos
  have hsD : 0 < √D := sqrt_pos.mpr hD
  have hs2 : 0 < √2 := sqrt_pos.mpr (by norm_num)
  calc (√D / 2) * ((2 / √π) * (Gamma ((1 / 2 : ℝ) + 1 + D / 2) / Gamma ((1 : ℝ) + 1 + D / 2)))
      ≤ (√D / 2) * ((2 / √π) * (1 / √(D / 2))) := by gcongr
    _ = √(2 / π) := by
        rw [sqrt_div hD.le, sqrt_div (by norm_num)]
        field_simp

/-! ### Exact real Beta integral and Aizenman-Lieb lifting identity (Lemma 3) -/

/-- Real scaled Beta integral derived from Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
theorem real_beta_integral_scaled {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1) =
      a ^ (s + t - 1) * (Gamma s * Gamma t / Gamma (s + t)) := by
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s : ℂ)) (t := (t : ℂ))
    (by simp [hs]) (by simp [ht])
  have hsc := Complex.betaIntegral_scaled (s := (s : ℂ)) (t := (t : ℂ)) ha
  have hGst : Complex.Gamma ((s : ℂ) + (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by linarith)).ne'
  have hbeta : Complex.betaIntegral (s : ℂ) (t : ℂ) =
      Complex.Gamma (s : ℂ) * Complex.Gamma (t : ℂ) / Complex.Gamma ((s : ℂ) + (t : ℂ)) := by
    rw [eq_div_iff hGst, mul_comm, hC]
  rw [hbeta] at hsc
  have hcast : ∀ x ∈ Set.Ioc (0 : ℝ) a,
      ((x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ) =
        (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((t : ℂ) - 1) := by
    intro x hx
    push_cast
    congr 1
    · rw [Complex.ofReal_cpow hx.1.le]; push_cast; rfl
    · rw [← Complex.ofReal_sub, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]; push_cast; rfl
  have hint_eq : ((∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((t : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [intervalIntegral.integral_of_le ha.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcast
  rw [hsc] at hint_eq
  have hrhs : ((a : ℂ) ^ ((s : ℂ) + (t : ℂ) - 1) *
      (Complex.Gamma (s : ℂ) * Complex.Gamma (t : ℂ) / Complex.Gamma ((s : ℂ) + (t : ℂ)))) =
      ((a ^ (s + t - 1) * (Gamma s * Gamma t / Gamma (s + t)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ha.le]
    push_cast; ring
  rw [hrhs] at hint_eq
  exact Complex.ofReal_injective hint_eq

/-- Integrability of the Beta lifting kernel `(τ - u)^(γ - 2) * (u - a)_+^(1 + m / 2)` on `a..τ`
for `a < τ`. -/
theorem beta_kernel_integrable_right {γ m a τ : ℝ} (hγ : 1 < γ) (hm : 0 ≤ m) (hτa : a < τ) :
    IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
      MeasureTheory.volume a τ := by
  have hpos : 0 < τ - a := by linarith
  have hbc := Complex.betaIntegral_convergent (u := ((2 + m / 2 : ℝ) : ℂ))
    (v := ((γ - 1 : ℝ) : ℂ)) (by simp; linarith) (by simp; linarith)
  have hre0 : IntervalIntegrable
      (fun t : ℝ => Complex.re ((t : ℂ) ^ (((2 + m / 2 : ℝ) : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ) - 1))) MeasureTheory.volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hbc.1, Complex.reCLM.integrable_comp hbc.2⟩
  have hre : IntervalIntegrable
      (fun t : ℝ => t ^ (1 + m / 2) * (1 - t) ^ (γ - 2)) MeasureTheory.volume 0 1 := by
    refine hre0.congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 : ((t : ℂ) ^ (((2 + m / 2 : ℝ) : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ) - 1)) =
        ((t ^ (1 + m / 2) * (1 - t) ^ (γ - 2) : ℝ) : ℂ) := by
      have e1 : (((2 + m / 2 : ℝ) : ℂ) - 1) = (((1 + m / 2 : ℝ) : ℂ)) := by push_cast; ring
      have e2 : (((γ - 1 : ℝ) : ℂ) - 1) = (((γ - 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [e1, e2, ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
      push_cast; rfl
    rw [h1, Complex.ofReal_re]
  have hscaled : IntervalIntegrable
      (fun x : ℝ => x ^ (1 + m / 2) * (τ - a - x) ^ (γ - 2))
      MeasureTheory.volume 0 (τ - a) := by
    have hcomp : IntervalIntegrable
        (fun x : ℝ => (x / (τ - a)) ^ (1 + m / 2) * (1 - x / (τ - a)) ^ (γ - 2))
        MeasureTheory.volume 0 (τ - a) := by
      have h := hre.comp_mul_right (c := (τ - a)⁻¹)
      simpa only [zero_div, one_div, inv_inv, div_eq_mul_inv, zero_mul, one_mul] using h
    have hcmul := hcomp.const_mul ((τ - a) ^ (1 + m / 2) * (τ - a) ^ (γ - 2))
    refine hcmul.congr ?_
    intro x hx
    rw [Set.uIoc_of_le hpos.le] at hx
    have hx0 : 0 ≤ x / (τ - a) := div_nonneg hx.1.le hpos.le
    have hx1 : 0 ≤ 1 - x / (τ - a) := sub_nonneg.mpr ((div_le_one hpos).mpr hx.2)
    calc (τ - a) ^ (1 + m / 2) * (τ - a) ^ (γ - 2) *
          ((x / (τ - a)) ^ (1 + m / 2) * (1 - x / (τ - a)) ^ (γ - 2))
        = ((τ - a) * (x / (τ - a))) ^ (1 + m / 2) *
          ((τ - a) * (1 - x / (τ - a))) ^ (γ - 2) := by
            rw [mul_rpow hpos.le hx0, mul_rpow hpos.le hx1]; ring
      _ = x ^ (1 + m / 2) * (τ - a - x) ^ (γ - 2) := by
            have e1 : (τ - a) * (x / (τ - a)) = x := mul_div_cancel₀ x hpos.ne'
            have e2 : (τ - a) * (1 - x / (τ - a)) = τ - a - x := by
              rw [mul_sub, mul_one, e1]
            rw [e1, e2]
  have hshift := hscaled.comp_sub_right a
  rw [zero_add, sub_add_cancel] at hshift
  refine hshift.congr ?_
  intro u hu
  rw [Set.uIoc_of_le hτa.le] at hu
  dsimp only
  rw [posPart_eq_self (by linarith [hu.1])]
  have e : τ - a - (u - a) = τ - u := by ring
  rw [e, mul_comm]

/-- Integrability of the Beta lifting kernel `(τ - u)^(γ - 2) * (u - a)_+^(1 + m / 2)` on `0..τ`. -/
theorem beta_kernel_integrable {γ m a τ : ℝ} (hγ : 1 < γ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
      MeasureTheory.volume 0 τ := by
  by_cases hτa : τ ≤ a
  · have hcongr : Set.EqOn
        (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
        (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 τ) := by
      intro u hu
      rw [Set.uIoc_of_le hτ] at hu
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      simp [h1, zero_rpow (by linarith : (1 : ℝ) + m / 2 ≠ 0)]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
  · push Not at hτa
    have h1 : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
        MeasureTheory.volume 0 a := by
      have hcongr : Set.EqOn
          (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
          (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 a) := by
        intro u hu
        rw [Set.uIoc_of_le ha] at hu
        have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
        simp [h1, zero_rpow (by linarith : (1 : ℝ) + m / 2 ≠ 0)]
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
    exact h1.trans (beta_kernel_integrable_right hγ hm hτa)

/-- Exact Aizenman-Lieb Beta lifting identity on `[0, τ]` for shifted power `(u - a)_+^(1 + m / 2)`:
`γ (γ - 1) ∫_0^τ (τ - u)^(γ - 2) (u - a)_+^(1 + m / 2) du = (L_{γ, m} / L_{1, m}) (τ - a)_+^(γ + m / 2)`. -/
theorem beta_integral_lifting {γ m a τ : ℝ} (hγ : 1 < γ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    γ * (γ - 1) * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2) =
      (L γ m / L 1 m) * posPart (τ - a) ^ (γ + m / 2) := by
  by_cases hτa : τ ≤ a
  · have hzero : posPart (τ - a) = 0 := posPart_eq_zero (by linarith)
    rw [hzero, zero_rpow (by linarith), mul_zero]
    have hint : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2) = 0 := by
      rw [intervalIntegral.integral_of_le hτ]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      rw [h1, zero_rpow (by linarith), mul_zero]
    rw [hint, mul_zero]
  · push Not at hτa
    have hpos : 0 < τ - a := by linarith
    have hint_zero : ∫ u in (0 : ℝ)..a, (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
      rw [h1, zero_rpow (by linarith), mul_zero]
    have h1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
        MeasureTheory.volume 0 a := by
      have hcongr : Set.EqOn
          (fun u : ℝ => (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2))
          (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 a) := by
        intro u hu
        rw [Set.uIoc_of_le ha] at hu
        have h1 : posPart (u - a) = 0 := posPart_eq_zero (by linarith [hu.2])
        simp [h1, zero_rpow (by linarith : (1 : ℝ) + m / 2 ≠ 0)]
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
    have h2_int := beta_kernel_integrable_right hγ hm hτa
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, hint_zero, zero_add]
    have hchange : ∫ u in a..τ, (τ - u) ^ (γ - 2) * posPart (u - a) ^ (1 + m / 2) =
        ∫ x in (0 : ℝ)..(τ - a), x ^ (2 + m / 2 - 1) * ((τ - a) - x) ^ ((γ - 1) - 1) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ => x ^ (2 + m / 2 - 1) * ((τ - a) - x) ^ ((γ - 1) - 1)) (a := a) (b := τ) a
      rw [sub_self] at h1
      rw [← h1, intervalIntegral.integral_of_le hτa.le, intervalIntegral.integral_of_le hτa.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [posPart_eq_self (by linarith [hu.1])]
      have e1 : (2 : ℝ) + m / 2 - 1 = 1 + m / 2 := by ring
      have e2 : (γ - 1) - 1 = γ - 2 := by ring
      have e3 : τ - a - (u - a) = τ - u := by ring
      rw [e1, e2, e3, mul_comm]
    rw [hchange, real_beta_integral_scaled (by linarith) (by linarith) hpos,
      posPart_eq_self hpos.le]
    have hexp : (2 + m / 2) + (γ - 1) - 1 = γ + m / 2 := by ring
    rw [hexp]
    have hcoeff : γ * (γ - 1) * (Gamma (2 + m / 2) * Gamma (γ - 1) / Gamma (2 + m / 2 + (γ - 1))) =
        L γ m / L 1 m := by
      unfold L
      have hG2 : Gamma ((1 : ℝ) + 1) = 1 := by
        rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
      have hGγ : Gamma (γ + 1) = γ * (γ - 1) * Gamma (γ - 1) := by
        have h1 : Gamma (γ + 1) = γ * Gamma γ := Gamma_add_one (by linarith)
        have h2 : Gamma γ = (γ - 1) * Gamma (γ - 1) := by
          have h := Gamma_add_one (by linarith : γ - 1 ≠ 0)
          rwa [sub_add_cancel] at h
        rw [h1, h2]; ring
      have hsum : (2 : ℝ) + m / 2 + (γ - 1) = γ + 1 + m / 2 := by ring
      have hsum2 : (1 : ℝ) + 1 + m / 2 = 2 + m / 2 := by ring
      rw [hG2, hGγ, hsum, hsum2]
      have h4 : ((4 : ℝ) * π) ^ (m / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      have hGd : Gamma (γ + 1 + m / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      have hG2m : Gamma (2 + m / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      field_simp
    calc γ * (γ - 1) * ((τ - a) ^ (γ + m / 2) *
            (Gamma (2 + m / 2) * Gamma (γ - 1) / Gamma (2 + m / 2 + (γ - 1))))
        = (γ * (γ - 1) * (Gamma (2 + m / 2) * Gamma (γ - 1) / Gamma (2 + m / 2 + (γ - 1)))) *
            (τ - a) ^ (γ + m / 2) := by ring
      _ = (L γ m / L 1 m) * (τ - a) ^ (γ + m / 2) := by rw [hcoeff]

end NeumannTensorPowerPolya
