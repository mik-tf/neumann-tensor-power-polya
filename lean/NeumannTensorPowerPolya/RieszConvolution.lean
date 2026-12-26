module

public import NeumannTensorPowerPolya.WeylConstants

@[expose] public section

/-!
# Riesz Mean Convolution, Lifting, and Multinomial Iterations

This module develops:
1. Concrete discrete-spectrum Riesz means and proofs of their fundamental inequalities:
   nonnegativity, one-point and two-point Neumann Markov bounds, the elementary AM-GM
   bound `R_{1/2}(Λ) ≤ (√D / (2 √Λ)) R_1((1 + 1/D) Λ)` (valid with `μ_0 = 0`, no Dirichlet
   assumption), Cartesian product slicing for positive-order Riesz means and filtered
   eigenvalue counts, and strict zero-slice Laptev lifting.
2. Exact Aizenman-Lieb lifting of two-term lower bounds (with shift `U ≥ 0`) and three-term
   upper bounds from `γ = 1` to all `γ ≥ 1`, proved via `beta_integral_lifting`.
3. The `NeumannTensorData` structure capturing a domain's tensor-power Neumann spectrum.
4. Exact `m`-fold binomial lower-bound iteration (with exact `j * U` shift bookkeeping),
   exact `m`-fold trinomial upper-bound iteration, and the collapsed Master Upper Bound.
5. Truncated binomial lower bounds (Lemma 6a pairing bound and Lemma 6b Markov bound).
-/

namespace NeumannTensorPowerPolya

open Real Finset

/-! ### Part 1: Concrete discrete-spectrum Riesz means and inequalities -/

/-- Discrete Riesz mean of order `γ` for a finite family of eigenvalues `μ` over `s`. -/
noncomputable def discreteRiesz {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (γ Λ : ℝ) : ℝ :=
  ∑ i ∈ s, posPart (Λ - μ i) ^ γ

/-- Discrete eigenvalue counting function `N(Λ) = #{i ∈ s : μ i ≤ Λ}`. -/
noncomputable def discreteCount {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    (Λ : ℝ) : ℝ :=
  ((s.filter fun i => μ i ≤ Λ).card : ℝ)

theorem discreteRiesz_nonneg {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (γ Λ : ℝ) :
    0 ≤ discreteRiesz s μ γ Λ :=
  sum_nonneg fun _ _ => rpow_nonneg (posPart_nonneg _) _

/-- One-point Neumann Markov inequality for any discrete nonnegative spectrum:
`R_1(Λ) / Λ ≤ N(Λ)` for `Λ > 0`. -/
theorem discrete_markov_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) {Λ : ℝ} (hΛ : 0 < Λ) :
    discreteRiesz s μ 1 Λ / Λ ≤ discreteCount s μ Λ := by
  rw [div_le_iff₀ hΛ]
  unfold discreteRiesz discreteCount
  have hterm : ∀ i ∈ s, posPart (Λ - μ i) ^ (1 : ℝ) ≤ if μ i ≤ Λ then Λ else 0 := by
    intro i hi
    rw [rpow_one]
    by_cases h : μ i ≤ Λ
    · simp only [h, ↓reduceIte, posPart_eq_self (by linarith : 0 ≤ Λ - μ i)]
      linarith [hμ i hi]
    · push Not at h
      simp only [not_le.mpr h, ↓reduceIte, posPart_eq_zero (by linarith : Λ - μ i ≤ 0)]
      exact le_rfl
  calc ∑ i ∈ s, posPart (Λ - μ i) ^ (1 : ℝ)
      ≤ ∑ i ∈ s, (if μ i ≤ Λ then Λ else 0) := sum_le_sum hterm
    _ = ∑ _i ∈ s.filter (fun i => μ i ≤ Λ), Λ := by rw [sum_filter]
    _ = ((s.filter fun i => μ i ≤ Λ).card : ℝ) * Λ := by rw [sum_const, nsmul_eq_mul]

/-- Two-point Neumann Markov inequality for any discrete spectrum:
`(R_1(Λ) - R_1(Λ₁)) / (Λ - Λ₁) ≤ N(Λ)` for `Λ₁ < Λ`. -/
theorem discrete_markov_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    {Λ₁ Λ : ℝ} (hlt : Λ₁ < Λ) :
    (discreteRiesz s μ 1 Λ - discreteRiesz s μ 1 Λ₁) / (Λ - Λ₁) ≤ discreteCount s μ Λ := by
  have hdiff : 0 < Λ - Λ₁ := by linarith
  rw [div_le_iff₀ hdiff]
  unfold discreteRiesz discreteCount
  rw [← sum_sub_distrib]
  have hterm : ∀ i ∈ s,
      posPart (Λ - μ i) ^ (1 : ℝ) - posPart (Λ₁ - μ i) ^ (1 : ℝ) ≤
        if μ i ≤ Λ then Λ - Λ₁ else 0 := by
    intro i _
    rw [rpow_one, rpow_one]
    by_cases h1 : μ i ≤ Λ
    · simp only [h1, ↓reduceIte, posPart_eq_self (by linarith : 0 ≤ Λ - μ i)]
      by_cases h2 : μ i ≤ Λ₁
      · rw [posPart_eq_self (by linarith)]; linarith
      · push Not at h2
        rw [posPart_eq_zero (by linarith)]; linarith
    · push Not at h1
      simp only [not_le.mpr h1, ↓reduceIte, posPart_eq_zero (by linarith : Λ - μ i ≤ 0),
        posPart_eq_zero (by linarith : Λ₁ - μ i ≤ 0)]
      linarith
  calc ∑ i ∈ s, (posPart (Λ - μ i) ^ (1 : ℝ) - posPart (Λ₁ - μ i) ^ (1 : ℝ))
      ≤ ∑ i ∈ s, (if μ i ≤ Λ then Λ - Λ₁ else 0) := sum_le_sum hterm
    _ = ∑ _i ∈ s.filter (fun i => μ i ≤ Λ), (Λ - Λ₁) := by rw [sum_filter]
    _ = ((s.filter fun i => μ i ≤ Λ).card : ℝ) * (Λ - Λ₁) := by rw [sum_const, nsmul_eq_mul]

/-- Pointwise AM-GM inequality behind the `d = 2` Regime B estimate (holds for ALL `μ ∈ ℝ`,
including the Neumann zero mode `μ = 0`, with NO Dirichlet hypothesis):
`(Λ - μ)_+^(1/2) ≤ (√D / (2 √Λ)) * ((1 + 1/D) Λ - μ)_+`. -/
theorem posPart_half_le_one {D Λ μ : ℝ} (hD : 0 < D) (hΛ : 0 < Λ) :
    posPart (Λ - μ) ^ (1 / 2 : ℝ) ≤ (√D / (2 * √Λ)) * posPart ((1 + 1 / D) * Λ - μ) := by
  by_cases h : μ ≤ Λ
  · have hx : 0 ≤ Λ - μ := by linarith
    have hx' : 0 ≤ (1 + 1 / D) * Λ - μ := by
      have : 0 < Λ / D := div_pos hΛ hD
      linarith [show (1 + 1 / D) * Λ - μ = (Λ - μ) + Λ / D by ring]
    rw [posPart_eq_self hx, posPart_eq_self hx', ← sqrt_eq_rpow]
    have hsD : 0 < √D := sqrt_pos.mpr hD
    have hsΛ : 0 < √Λ := sqrt_pos.mpr hΛ
    have hamgm : 0 ≤ (√(Λ - μ) - √(Λ / D)) ^ 2 := sq_nonneg _
    have hexp : (√(Λ - μ) - √(Λ / D)) ^ 2 =
        (Λ - μ) + Λ / D - 2 * √(Λ - μ) * (√Λ / √D) := by
      rw [sub_sq, sq_sqrt hx, sq_sqrt (div_nonneg hΛ.le hD.le), sqrt_div hΛ.le]
      ring
    have hsum : 2 * √(Λ - μ) * (√Λ / √D) ≤ (Λ - μ) + Λ / D := by linarith
    have heq : (1 + 1 / D) * Λ - μ = (Λ - μ) + Λ / D := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ √D / (2 * √Λ) by positivity)
    have hsimp : √D / (2 * √Λ) * (2 * √(Λ - μ) * (√Λ / √D)) = √(Λ - μ) := by
      field_simp
    linarith
  · push Not at h
    rw [posPart_eq_zero (by linarith), zero_rpow (by norm_num)]
    exact mul_nonneg (by positivity) (posPart_nonneg _)

/-- Discrete `R_{1/2}` to `R_1` AM-GM bound (for `d = 2`):
`R_{1/2}(Λ) ≤ (√D / (2 √Λ)) * R_1((1 + 1/D) Λ)` for any discrete spectrum, valid with `μ_0 = 0`. -/
theorem discrete_riesz_half_le_riesz_one {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 < Λ) :
    discreteRiesz s μ (1 / 2) Λ ≤ (√D / (2 * √Λ)) * discreteRiesz s μ 1 ((1 + 1 / D) * Λ) := by
  unfold discreteRiesz
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [rpow_one]
  exact posPart_half_le_one hD hΛ

/-- Cartesian product slicing identity for discrete Riesz means (nonnegative spectra).
For `γ > 0`, this implements (4) in the paper; at `γ = 0` (`0^0 = 1`), use
`discrete_count_product_slice` for the eigenvalue counting function. -/
theorem discrete_product_slice {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (hμ₁ : ∀ i ∈ s₁, 0 ≤ μ₁ i)
    (γ Λ : ℝ) :
    discreteRiesz (s₁ ×ˢ s₂) (fun p => μ₁ p.1 + μ₂ p.2) γ Λ =
      ∑ j ∈ s₂, discreteRiesz s₁ μ₁ γ (posPart (Λ - μ₂ j)) := by
  unfold discreteRiesz
  rw [sum_product_right]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  have hshift := posPart_sub_posPart (Λ := Λ) (U := μ₂ j) (s := μ₁ i) (hμ₁ i hi)
  have hadd : μ₂ j + μ₁ i = μ₁ i + μ₂ j := add_comm _ _
  rw [hadd] at hshift
  rw [hshift]

/-- Cartesian product slicing identity for the discrete eigenvalue counting function
(nonnegative spectra, implementing (4) at order `γ = 0`):
`N(A × B; Λ) = ∑_{j ∈ s₂, μ₂ j ≤ Λ} N(A; Λ - μ₂ j)`. -/
theorem discrete_count_product_slice {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ)
    (hμ₁ : ∀ i ∈ s₁, 0 ≤ μ₁ i) (Λ : ℝ) :
    discreteCount (s₁ ×ˢ s₂) (fun p => μ₁ p.1 + μ₂ p.2) Λ =
      ∑ j ∈ s₂.filter (fun j => μ₂ j ≤ Λ), discreteCount s₁ μ₁ (Λ - μ₂ j) := by
  unfold discreteCount
  rw [Finset.card_filter, Nat.cast_sum, sum_product_right, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : μ₂ j ≤ Λ
  · simp only [hj, ↓reduceIte, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    have hiff : μ₁ i + μ₂ j ≤ Λ ↔ μ₁ i ≤ Λ - μ₂ j := by constructor <;> intro h <;> linarith
    simp only [hiff]
  · simp only [hj, ↓reduceIte]
    refine sum_eq_zero fun i hi => ?_
    have hnot : ¬ (μ₁ i + μ₂ j ≤ Λ) := by linarith [hμ₁ i hi]
    simp only [hnot, ↓reduceIte, Nat.cast_zero]

/-- Concrete discrete witness for strict Laptev product slicing (Corollary 2):
if `s_U` has nonnegative eigenvalues containing a zero mode `μ_U j₀ = 0`, and `N_base`
satisfies strict Neumann Polya `W(Ω^n; τ) < N_base τ` for all `τ ≥ 0`, then summing
`N_base (Λ - μ_U j)` over `μ_U j ≤ Λ` strictly exceeds `L_{0, n d} V^n R_{n d / 2}(U; Λ)`
for every `Λ ≥ 0` (since the `j₀` slice `μ_U j₀ = 0 ≤ Λ` contributes a strict inequality). -/
theorem discrete_laptev_slice_strict {ι : Type*} [DecidableEq ι]
    (s_U : Finset ι) (μ_U : ι → ℝ)
    (hzero : ∃ j₀ ∈ s_U, μ_U j₀ = 0)
    {d n : ℕ} {V Λ : ℝ} (hnd : 0 < (n : ℝ) * d) (hΛ : 0 ≤ Λ)
    {N_base : ℝ → ℝ} (hstrict : ∀ τ, 0 ≤ τ → weyl (d : ℝ) V n τ < N_base τ) :
    L 0 ((n : ℝ) * d) * V ^ n * discreteRiesz s_U μ_U ((n : ℝ) * d / 2) Λ <
      ∑ j ∈ s_U.filter (fun j => μ_U j ≤ Λ), N_base (Λ - μ_U j) := by
  obtain ⟨j₀, hj₀_mem, hj₀_zero⟩ := hzero
  have hpos_exp : (n : ℝ) * d / 2 ≠ 0 := by linarith
  have hsplit : discreteRiesz s_U μ_U ((n : ℝ) * d / 2) Λ =
      ∑ j ∈ s_U.filter (fun j => μ_U j ≤ Λ), (Λ - μ_U j) ^ ((n : ℝ) * d / 2) := by
    unfold discreteRiesz
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : μ_U j ≤ Λ
    · simp only [hj, ↓reduceIte, posPart_eq_self (by linarith : 0 ≤ Λ - μ_U j)]
    · push Not at hj
      simp only [not_le.mpr hj, ↓reduceIte, posPart_eq_zero (by linarith : Λ - μ_U j ≤ 0),
        zero_rpow hpos_exp]
  rw [hsplit, mul_sum]
  refine sum_lt_sum ?_ ⟨j₀, mem_filter.mpr ⟨hj₀_mem, by linarith⟩, ?_⟩
  · intro j hj
    have hτ : 0 ≤ Λ - μ_U j := by linarith [(mem_filter.mp hj).2]
    exact (hstrict (Λ - μ_U j) hτ).le
  · have hτ : 0 ≤ Λ - μ_U j₀ := by linarith
    exact hstrict (Λ - μ_U j₀) hτ

/-! ### Part 2: Exact Aizenman-Lieb lifting from `γ = 1` to all `γ ≥ 1` -/

/-- Aizenman-Lieb integral representation for a single-factor Riesz mean `R γ τ`. -/
def AizenmanLiebLift (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ γ τ, 1 < γ → 0 ≤ τ →
    IntervalIntegrable (fun u : ℝ => (τ - u) ^ (γ - 2) * R 1 u) MeasureTheory.volume 0 τ ∧
    R γ τ = γ * (γ - 1) * ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * R 1 u

/-- Lift a two-term shifted lower bound on `R 1` to all `γ ≥ 1` via exact Beta integration. -/
theorem lift_lower_two {R : ℝ → ℝ → ℝ} (hAL : AizenmanLiebLift R)
    {d V c_b U : ℝ} (hd : 1 ≤ d) (hU : 0 ≤ U)
    (h1 : ∀ u, 0 ≤ u →
      L 1 d * V * u ^ (1 + d / 2) +
        c_b * L 1 (d - 1) * posPart (u - U) ^ (1 + (d - 1) / 2) ≤ R 1 u) :
    ∀ γ, 1 ≤ γ → ∀ τ, 0 ≤ τ →
      L γ d * V * τ ^ (γ + d / 2) +
        c_b * L γ (d - 1) * posPart (τ - U) ^ (γ + (d - 1) / 2) ≤ R γ τ := by
  intro γ hγ τ hτ
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · exact h1 τ hτ
  · obtain ⟨hR_int, hR_eq⟩ := hAL γ τ hγ_gt hτ
    have hf1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)))
        MeasureTheory.volume 0 τ := by
      have hb := (beta_kernel_integrable hγ_gt (by linarith : 0 ≤ d) le_rfl hτ).const_mul
        (L 1 d * V)
      refine hb.congr ?_
      intro u _; ring
    have hf2_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) *
          (c_b * L 1 (d - 1) * posPart (u - U) ^ (1 + (d - 1) / 2)))
        MeasureTheory.volume 0 τ := by
      have hb := (beta_kernel_integrable hγ_gt (by linarith : 0 ≤ d - 1) hU hτ).const_mul
        (c_b * L 1 (d - 1))
      refine hb.congr ?_
      intro u _; ring
    have hmono : ∫ u in (0 : ℝ)..τ,
        ((τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)) +
         (τ - u) ^ (γ - 2) * (c_b * L 1 (d - 1) * posPart (u - U) ^ (1 + (d - 1) / 2)))
        ≤ ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * R 1 u := by
      refine intervalIntegral.integral_mono_on hτ (hf1_int.add hf2_int) hR_int fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1
      have hτu : 0 ≤ τ - u := by linarith [hu.2]
      have hker : 0 ≤ (τ - u) ^ (γ - 2) := rpow_nonneg hτu _
      have hp0 : posPart (u - 0) = u := by rw [sub_zero, posPart_eq_self hu0]
      rw [hp0, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h1 u hu0) hker
    have hmul_pos : 0 < γ * (γ - 1) := mul_pos (by linarith) (by linarith)
    rw [hR_eq]
    have hlhs := mul_le_mul_of_nonneg_left hmono hmul_pos.le
    rw [intervalIntegral.integral_add hf1_int hf2_int, mul_add] at hlhs
    have hI1 : γ * (γ - 1) *
        ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2))
        = L γ d * V * τ ^ (γ + d / 2) := by
      have hre : (fun u : ℝ => (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)))
          = fun u : ℝ => (L 1 d * V) * ((τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2)) := by
        ext u; ring
      rw [hre, intervalIntegral.integral_const_mul]
      have hbl := beta_integral_lifting hγ_gt (by linarith : 0 ≤ d) le_rfl hτ
      have hL1 : L 1 d ≠ 0 := (L_pos zero_le_one (by linarith)).ne'
      have hp0 : posPart (τ - 0) = τ := by rw [sub_zero, posPart_eq_self hτ]
      rw [hp0] at hbl
      calc γ * (γ - 1) * ((L 1 d * V) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2))
          = (L 1 d * V) * (γ * (γ - 1) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2)) := by ring
        _ = (L 1 d * V) * ((L γ d / L 1 d) * τ ^ (γ + d / 2)) := by rw [hbl]
        _ = L γ d * V * τ ^ (γ + d / 2) := by field_simp
    have hI2 : γ * (γ - 1) *
        ∫ u in (0 : ℝ)..τ,
          (τ - u) ^ (γ - 2) * (c_b * L 1 (d - 1) * posPart (u - U) ^ (1 + (d - 1) / 2))
        = c_b * L γ (d - 1) * posPart (τ - U) ^ (γ + (d - 1) / 2) := by
      have hre : (fun u : ℝ =>
            (τ - u) ^ (γ - 2) * (c_b * L 1 (d - 1) * posPart (u - U) ^ (1 + (d - 1) / 2)))
          = fun u : ℝ => (c_b * L 1 (d - 1)) *
            ((τ - u) ^ (γ - 2) * posPart (u - U) ^ (1 + (d - 1) / 2)) := by
        ext u; ring
      rw [hre, intervalIntegral.integral_const_mul]
      have hbl := beta_integral_lifting hγ_gt (by linarith : 0 ≤ d - 1) hU hτ
      have hL1 : L 1 (d - 1) ≠ 0 := (L_pos zero_le_one (by linarith)).ne'
      calc γ * (γ - 1) * ((c_b * L 1 (d - 1)) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - U) ^ (1 + (d - 1) / 2))
          = (c_b * L 1 (d - 1)) * (γ * (γ - 1) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - U) ^ (1 + (d - 1) / 2)) := by ring
        _ = (c_b * L 1 (d - 1)) * ((L γ (d - 1) / L 1 (d - 1)) *
              posPart (τ - U) ^ (γ + (d - 1) / 2)) := by rw [hbl]
        _ = c_b * L γ (d - 1) * posPart (τ - U) ^ (γ + (d - 1) / 2) := by field_simp
    linarith

/-- Lift a three-term upper bound on `R 1` to all `γ ≥ 1` via exact Beta integration. -/
theorem lift_upper_three {R : ℝ → ℝ → ℝ} (hAL : AizenmanLiebLift R)
    {d V a₂ a₃ : ℝ} (hd : 1 ≤ d)
    (h1 : ∀ u, 0 ≤ u →
      R 1 u ≤ L 1 d * V * u ^ (1 + d / 2) +
        a₂ * L 1 (d - 1) * u ^ (1 + (d - 1) / 2) + a₃ * L 1 0 * u) :
    ∀ γ, 1 ≤ γ → ∀ τ, 0 ≤ τ →
      R γ τ ≤ L γ d * V * τ ^ (γ + d / 2) +
        a₂ * L γ (d - 1) * τ ^ (γ + (d - 1) / 2) + a₃ * L γ 0 * τ ^ γ := by
  intro γ hγ τ hτ
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · simpa only [rpow_one] using h1 τ hτ
  · obtain ⟨hR_int, hR_eq⟩ := hAL γ τ hγ_gt hτ
    have hf1_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)))
        MeasureTheory.volume 0 τ := by
      have hb := (beta_kernel_integrable hγ_gt (by linarith : 0 ≤ d) le_rfl hτ).const_mul
        (L 1 d * V)
      refine hb.congr ?_
      intro u _; ring
    have hf2_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) *
          (a₂ * L 1 (d - 1) * posPart (u - 0) ^ (1 + (d - 1) / 2)))
        MeasureTheory.volume 0 τ := by
      have hb := (beta_kernel_integrable hγ_gt (by linarith : 0 ≤ d - 1) le_rfl hτ).const_mul
        (a₂ * L 1 (d - 1))
      refine hb.congr ?_
      intro u _; ring
    have hf3_int : IntervalIntegrable
        (fun u : ℝ => (τ - u) ^ (γ - 2) * (a₃ * L 1 0 * posPart (u - 0) ^ (1 + (0 : ℝ) / 2)))
        MeasureTheory.volume 0 τ := by
      have hb := (beta_kernel_integrable hγ_gt (m := 0) le_rfl le_rfl hτ).const_mul (a₃ * L 1 0)
      refine hb.congr ?_
      intro u _; ring
    have hmono : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * R 1 u
        ≤ ∫ u in (0 : ℝ)..τ,
          ((τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)) +
           (τ - u) ^ (γ - 2) * (a₂ * L 1 (d - 1) * posPart (u - 0) ^ (1 + (d - 1) / 2)) +
           (τ - u) ^ (γ - 2) * (a₃ * L 1 0 * posPart (u - 0) ^ (1 + (0 : ℝ) / 2))) := by
      refine intervalIntegral.integral_mono_on hτ hR_int ((hf1_int.add hf2_int).add hf3_int)
        fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1
      have hτu : 0 ≤ τ - u := by linarith [hu.2]
      have hker : 0 ≤ (τ - u) ^ (γ - 2) := rpow_nonneg hτu _
      have hp0 : posPart (u - 0) = u := by rw [sub_zero, posPart_eq_self hu0]
      rw [hp0, show (1 : ℝ) + (0 : ℝ) / 2 = 1 by ring, rpow_one]
      have hrhs : (τ - u) ^ (γ - 2) * (L 1 d * V * u ^ (1 + d / 2)) +
          (τ - u) ^ (γ - 2) * (a₂ * L 1 (d - 1) * u ^ (1 + (d - 1) / 2)) +
          (τ - u) ^ (γ - 2) * (a₃ * L 1 0 * u) =
          (τ - u) ^ (γ - 2) * (L 1 d * V * u ^ (1 + d / 2) +
            a₂ * L 1 (d - 1) * u ^ (1 + (d - 1) / 2) + a₃ * L 1 0 * u) := by ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left (h1 u hu0) hker
    have hmul_pos : 0 < γ * (γ - 1) := mul_pos (by linarith) (by linarith)
    rw [hR_eq]
    have hrhs := mul_le_mul_of_nonneg_left hmono hmul_pos.le
    rw [intervalIntegral.integral_add (hf1_int.add hf2_int) hf3_int,
      intervalIntegral.integral_add hf1_int hf2_int, mul_add, mul_add] at hrhs
    have hI1 : γ * (γ - 1) *
        ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2))
        = L γ d * V * τ ^ (γ + d / 2) := by
      have hre : (fun u : ℝ => (τ - u) ^ (γ - 2) * (L 1 d * V * posPart (u - 0) ^ (1 + d / 2)))
          = fun u : ℝ => (L 1 d * V) * ((τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2)) := by
        ext u; ring
      rw [hre, intervalIntegral.integral_const_mul]
      have hbl := beta_integral_lifting hγ_gt (by linarith : 0 ≤ d) le_rfl hτ
      have hL1 : L 1 d ≠ 0 := (L_pos zero_le_one (by linarith)).ne'
      have hp0 : posPart (τ - 0) = τ := by rw [sub_zero, posPart_eq_self hτ]
      rw [hp0] at hbl
      calc γ * (γ - 1) * ((L 1 d * V) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2))
          = (L 1 d * V) * (γ * (γ - 1) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + d / 2)) := by ring
        _ = (L 1 d * V) * ((L γ d / L 1 d) * τ ^ (γ + d / 2)) := by rw [hbl]
        _ = L γ d * V * τ ^ (γ + d / 2) := by field_simp
    have hI2 : γ * (γ - 1) *
        ∫ u in (0 : ℝ)..τ,
          (τ - u) ^ (γ - 2) * (a₂ * L 1 (d - 1) * posPart (u - 0) ^ (1 + (d - 1) / 2))
        = a₂ * L γ (d - 1) * τ ^ (γ + (d - 1) / 2) := by
      have hre : (fun u : ℝ =>
            (τ - u) ^ (γ - 2) * (a₂ * L 1 (d - 1) * posPart (u - 0) ^ (1 + (d - 1) / 2)))
          = fun u : ℝ => (a₂ * L 1 (d - 1)) *
            ((τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (d - 1) / 2)) := by
        ext u; ring
      rw [hre, intervalIntegral.integral_const_mul]
      have hbl := beta_integral_lifting hγ_gt (by linarith : 0 ≤ d - 1) le_rfl hτ
      have hL1 : L 1 (d - 1) ≠ 0 := (L_pos zero_le_one (by linarith)).ne'
      have hp0 : posPart (τ - 0) = τ := by rw [sub_zero, posPart_eq_self hτ]
      rw [hp0] at hbl
      calc γ * (γ - 1) * ((a₂ * L 1 (d - 1)) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (d - 1) / 2))
          = (a₂ * L 1 (d - 1)) * (γ * (γ - 1) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (d - 1) / 2)) := by ring
        _ = (a₂ * L 1 (d - 1)) * ((L γ (d - 1) / L 1 (d - 1)) * τ ^ (γ + (d - 1) / 2)) := by rw [hbl]
        _ = a₂ * L γ (d - 1) * τ ^ (γ + (d - 1) / 2) := by field_simp
    have hI3 : γ * (γ - 1) *
        ∫ u in (0 : ℝ)..τ,
          (τ - u) ^ (γ - 2) * (a₃ * L 1 0 * posPart (u - 0) ^ (1 + (0 : ℝ) / 2))
        = a₃ * L γ 0 * τ ^ γ := by
      have hre : (fun u : ℝ =>
            (τ - u) ^ (γ - 2) * (a₃ * L 1 0 * posPart (u - 0) ^ (1 + (0 : ℝ) / 2)))
          = fun u : ℝ => (a₃ * L 1 0) *
            ((τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (0 : ℝ) / 2)) := by
        ext u; ring
      rw [hre, intervalIntegral.integral_const_mul]
      have hbl := beta_integral_lifting hγ_gt (m := 0) le_rfl le_rfl hτ
      have hL1 : L 1 0 ≠ 0 := (L_pos zero_le_one le_rfl).ne'
      have hp0 : posPart (τ - 0) = τ := by rw [sub_zero, posPart_eq_self hτ]
      rw [hp0] at hbl
      calc γ * (γ - 1) * ((a₃ * L 1 0) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (0 : ℝ) / 2))
          = (a₃ * L 1 0) * (γ * (γ - 1) *
              ∫ u in (0 : ℝ)..τ, (τ - u) ^ (γ - 2) * posPart (u - 0) ^ (1 + (0 : ℝ) / 2)) := by ring
        _ = (a₃ * L 1 0) * ((L γ 0 / L 1 0) * τ ^ (γ + (0 : ℝ) / 2)) := by rw [hbl]
        _ = a₃ * L γ 0 * τ ^ γ := by rw [zero_div, add_zero]; field_simp
    linarith

/-! ### Part 3: The `NeumannTensorData` structure -/

/-- Spectral data of all Cartesian powers `Ω^n` of a bounded Lipschitz open set `Ω ⊂ ℝ^d`
satisfying `(H_N)` and the Frank-Larson (2025) / strict Kroger single-factor bounds at
`ε = κ / 40`. All higher-order lifts (`γ > 1`), `m`-fold multinomial iterations, and
Regimes A1, A2, and B are proved from these single-factor inputs. -/
structure NeumannTensorData (d : ℕ) (V κ c_N M_ε U_ε C : ℝ) where
  /-- Neumann Riesz mean `R_γ^N(Ω^n; Λ)`. -/
  Rm : ℕ → ℝ → ℝ → ℝ
  /-- Neumann eigenvalue counting function `N_N(Ω^n; Λ)`. -/
  N : ℕ → ℝ → ℝ
  /-- Zero-mode lower bound at `Λ = 0`: `N_N(Ω^n; 0) ≥ 1`. -/
  N_zero_ge_one : ∀ n : ℕ, 1 ≤ N n 0
  /-- Empty product has spectrum `{0}`, so `R_g(Ω^0; Λ) = Λ^g` for `g > 0, Λ ≥ 0`. -/
  unit : ∀ g Λ, 0 < g → 0 ≤ Λ → Rm 0 g Λ = Λ ^ g
  /-- Exact Aizenman-Lieb representation on the single factor `Ω`. -/
  aizenman_lieb : AizenmanLiebLift (Rm 1)
  /-- Two-term lower slicing with shift `U ≥ 0` on `Ω^{m+1} = Ω × Ω^m`. -/
  slice_lower_two : ∀ (m : ℕ) (g c₁ c₂ α₁ α₂ U Λ : ℝ),
    1 ≤ g → 0 ≤ c₁ → 0 ≤ c₂ → 1 ≤ α₁ → 1 ≤ α₂ → 0 ≤ U → 0 ≤ Λ →
    (∀ τ, 0 ≤ τ → c₁ * τ ^ α₁ + c₂ * posPart (τ - U) ^ α₂ ≤ Rm 1 g τ) →
    c₁ * Rm m α₁ Λ + c₂ * Rm m α₂ (posPart (Λ - U)) ≤ Rm (m + 1) g Λ
  /-- Three-term upper slicing on `Ω^{m+1} = Ω × Ω^m`. -/
  slice_upper_three : ∀ (m : ℕ) (g c₁ c₂ c₃ α₁ α₂ α₃ Λ : ℝ),
    1 ≤ g → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → 1 ≤ α₁ → 1 ≤ α₂ → 1 ≤ α₃ → 0 ≤ Λ →
    (∀ τ, 0 ≤ τ → Rm 1 g τ ≤ c₁ * τ ^ α₁ + c₂ * τ ^ α₂ + c₃ * τ ^ α₃) →
    Rm (m + 1) g Λ ≤ c₁ * Rm m α₁ Λ + c₂ * Rm m α₂ Λ + c₃ * Rm m α₃ Λ
  /-- One-point Neumann Markov bound: `R_1(Ω^n; Λ) / Λ ≤ N_N(Ω^n; Λ)`. -/
  markov_one : ∀ (n : ℕ) (Λ : ℝ), 0 < Λ → Rm n 1 Λ / Λ ≤ N n Λ
  /-- Two-point Neumann Markov bound: `(R_1(Λ) - R_1(Λ₁)) / (Λ - Λ₁) ≤ N_N(Ω^n; Λ)`. -/
  markov_two : ∀ (n : ℕ) (Λ₁ Λ : ℝ), 0 ≤ Λ₁ → Λ₁ < Λ →
    (Rm n 1 Λ - Rm n 1 Λ₁) / (Λ - Λ₁) ≤ N n Λ
  /-- Elementary AM-GM bound for `R_{1/2}` (valid with `μ_0 = 0`). -/
  riesz_half_le_one : ∀ (n : ℕ) (D Λ : ℝ), 0 < D → 0 < Λ →
    Rm n (1 / 2) Λ ≤ (√D / (2 * √Λ)) * Rm n 1 ((1 + 1 / D) * Λ)
  /-- One-factor slicing with `(H_N)`:
  `L_{0, d} V R_{d/2}(Ω^{n-1}; Λ) - C R_{(d-1)/2}(Ω^{n-1}; Λ) ≤ N_N(Ω^n; Λ)`. -/
  one_factor_slice_HN : ∀ (n : ℕ) (Λ : ℝ), 1 ≤ n → 0 ≤ Λ →
    L 0 (d : ℝ) * V * Rm (n - 1) ((d : ℝ) / 2) Λ -
      C * Rm (n - 1) (((d : ℝ) - 1) / 2) Λ ≤ N n Λ
  /-- Global power surplus on one factor (`c_N > 0`, from strict Kroger + `μ_0 = 0` + Frank-Larson). -/
  global_surplus : ∀ u, 0 ≤ u →
    L 1 (d : ℝ) * V * u ^ (1 + (d : ℝ) / 2) +
      c_N * L 1 ((d : ℝ) - 1) * u ^ (1 + ((d : ℝ) - 1) / 2) ≤ Rm 1 1 u
  /-- Shifted `ε`-tight lower bound at `ε = κ / 40` (so `κ - ε = (39 / 40) κ`). -/
  eps_lower : ∀ u, 0 ≤ u →
    L 1 (d : ℝ) * V * u ^ (1 + (d : ℝ) / 2) +
      ((39 / 40 : ℝ) * κ) * L 1 ((d : ℝ) - 1) * posPart (u - U_ε) ^ (1 + ((d : ℝ) - 1) / 2) ≤
      Rm 1 1 u
  /-- `ε`-tight upper bound at `ε = κ / 40` (so `κ + ε = (41 / 40) κ`). -/
  eps_upper : ∀ u, 0 ≤ u →
    Rm 1 1 u ≤ L 1 (d : ℝ) * V * u ^ (1 + (d : ℝ) / 2) +
      ((41 / 40 : ℝ) * κ) * L 1 ((d : ℝ) - 1) * u ^ (1 + ((d : ℝ) - 1) / 2) +
      M_ε * L 1 0 * u

/-! ### Part 4: Exact Binomial & Trinomial Iterations and Master Upper Bound -/

/-- Pascal summation shift helper:
`∑_{k=0}^m C(m, k) f(k) + ∑_{k=0}^m C(m, k) f(k + 1) = ∑_{k=0}^{m+1} C(m + 1, k) f(k)`. -/
theorem sum_choose_add_shift (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (m + 1), (m.choose k : ℝ) * f k) +
    (∑ k ∈ range (m + 1), (m.choose k : ℝ) * f (k + 1)) =
    ∑ k ∈ range (m + 2), ((m + 1).choose k : ℝ) * f k := by
  rw [sum_range_succ' (fun k => ((m + 1).choose k : ℝ) * f k) (m + 1)]
  rw [sum_range_succ' (fun k => (m.choose k : ℝ) * f k) m]
  rw [sum_range_succ (fun k => (m.choose k : ℝ) * f (k + 1)) m]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  have hmid : (∑ k ∈ range m, (m.choose (k + 1) : ℝ) * f (k + 1)) +
      (∑ k ∈ range m, (m.choose k : ℝ) * f (k + 1)) =
      ∑ k ∈ range m, ((m + 1).choose (k + 1) : ℝ) * f (k + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [sum_range_succ (fun k => ((m + 1).choose (k + 1) : ℝ) * f (k + 1)) m]
  simp only [Nat.choose_self, Nat.cast_one, one_mul]
  linarith

/-- Exact `m`-fold binomial lower-bound iteration with exact `j * U` shift bookkeeping (Lemma 4). -/
theorem binomial_lower_iter {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 ≤ V) {c_b U : ℝ} (hcb : 0 ≤ c_b) (hU : 0 ≤ U)
    (h1 : ∀ u, 0 ≤ u →
      L 1 (d : ℝ) * V * u ^ (1 + (d : ℝ) / 2) +
        c_b * L 1 ((d : ℝ) - 1) * posPart (u - U) ^ (1 + ((d : ℝ) - 1) / 2) ≤ T.Rm 1 1 u)
    (m : ℕ) : ∀ g Λ, 1 ≤ g → 0 ≤ Λ →
    ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * V ^ (m - j) * c_b ^ j * L g ((m : ℝ) * d - j) *
        posPart (Λ - (j : ℝ) * U) ^ (g + ((m : ℝ) * d - j) / 2)
    ≤ T.Rm m g Λ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hlift := lift_lower_two T.aizenman_lieb hd1 hU h1
  induction m with
  | zero =>
    intro g Λ hg hΛ
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_div, add_zero,
      one_mul, mul_one, L_zero_right (by linarith : 0 ≤ g), posPart_eq_self hΛ]
    rw [T.unit g Λ (by linarith) hΛ]
  | succ m ih =>
    intro g Λ hg hΛ
    have hL1 : 0 ≤ L g (d : ℝ) * V := mul_nonneg (L_pos (by linarith) hd0).le hV
    have hL2 : 0 ≤ c_b * L g ((d : ℝ) - 1) := mul_nonneg hcb (L_pos (by linarith) (by linarith)).le
    have hslice := T.slice_lower_two m g (L g (d : ℝ) * V) (c_b * L g ((d : ℝ) - 1))
      (g + (d : ℝ) / 2) (g + ((d : ℝ) - 1) / 2) U Λ hg hL1 hL2
      (by linarith) (by linarith) hU hΛ (hlift g hg)
    have hih1 := ih (g + (d : ℝ) / 2) Λ (by linarith) hΛ
    have hih2 := ih (g + ((d : ℝ) - 1) / 2) (posPart (Λ - U)) (by linarith) (posPart_nonneg _)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hih1 hL1)
      (mul_le_mul_of_nonneg_left hih2 hL2)
    refine le_trans ?_ (hcomb.trans hslice)
    rw [mul_sum, mul_sum]
    set F : ℕ → ℝ := fun j =>
      V ^ (m + 1 - j) * c_b ^ j * L g (((m + 1 : ℕ) : ℝ) * d - j) *
        posPart (Λ - (j : ℝ) * U) ^ (g + (((m + 1 : ℕ) : ℝ) * d - j) / 2)
    have hS1 : ∑ j ∈ range (m + 1),
        L g (d : ℝ) * V *
          ((m.choose j : ℝ) * V ^ (m - j) * c_b ^ j * L (g + (d : ℝ) / 2) ((m : ℝ) * d - j) *
            posPart (Λ - (j : ℝ) * U) ^ (g + (d : ℝ) / 2 + ((m : ℝ) * d - j) / 2))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * F j := by
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hLm := L_mul (γ := g) (a := (d : ℝ)) (b := (m : ℝ) * d - j) (by linarith) hd0
      have hdim : (d : ℝ) + ((m : ℝ) * d - j) = ((m + 1 : ℕ) : ℝ) * d - j := by push_cast; ring
      have hexp : g + (d : ℝ) / 2 + ((m : ℝ) * d - j) / 2 =
          g + (((m + 1 : ℕ) : ℝ) * d - j) / 2 := by push_cast; ring
      rw [hdim] at hLm
      simp only [F, hsub, pow_succ, hexp]
      calc L g (d : ℝ) * V *
            ((m.choose j : ℝ) * V ^ (m - j) * c_b ^ j * L (g + (d : ℝ) / 2) ((m : ℝ) * d - j) *
              posPart (Λ - (j : ℝ) * U) ^ (g + (((m + 1 : ℕ) : ℝ) * d - j) / 2))
          = (m.choose j : ℝ) * (V ^ (m - j) * V * c_b ^ j *
              (L g (d : ℝ) * L (g + (d : ℝ) / 2) ((m : ℝ) * d - j)) *
              posPart (Λ - (j : ℝ) * U) ^ (g + (((m + 1 : ℕ) : ℝ) * d - j) / 2)) := by ring
        _ = _ := by rw [hLm]
    have hS2 : ∑ j ∈ range (m + 1),
        c_b * L g ((d : ℝ) - 1) *
          ((m.choose j : ℝ) * V ^ (m - j) * c_b ^ j *
            L (g + ((d : ℝ) - 1) / 2) ((m : ℝ) * d - j) *
            posPart (posPart (Λ - U) - (j : ℝ) * U) ^
              (g + ((d : ℝ) - 1) / 2 + ((m : ℝ) * d - j) / 2))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * F (j + 1) := by
      refine sum_congr rfl fun j _ => ?_
      have hLm := L_mul (γ := g) (a := (d : ℝ) - 1) (b := (m : ℝ) * d - j)
        (by linarith) (by linarith)
      have hdim : ((d : ℝ) - 1) + ((m : ℝ) * d - j) =
          ((m + 1 : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hexp : g + ((d : ℝ) - 1) / 2 + ((m : ℝ) * d - j) / 2 =
          g + (((m + 1 : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2 := by push_cast; ring
      rw [hdim] at hLm
      have hshift : posPart (posPart (Λ - U) - (j : ℝ) * U) =
          posPart (Λ - ((j + 1 : ℕ) : ℝ) * U) := by
        rw [posPart_sub_posPart (by positivity)]
        congr 1; push_cast; ring
      simp only [F, Nat.add_sub_add_right, pow_succ, hexp, hshift]
      calc c_b * L g ((d : ℝ) - 1) *
            ((m.choose j : ℝ) * V ^ (m - j) * c_b ^ j *
              L (g + ((d : ℝ) - 1) / 2) ((m : ℝ) * d - j) *
              posPart (Λ - ((j + 1 : ℕ) : ℝ) * U) ^
                (g + (((m + 1 : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2))
          = (m.choose j : ℝ) * (V ^ (m - j) * (c_b ^ j * c_b) *
              (L g ((d : ℝ) - 1) * L (g + ((d : ℝ) - 1) / 2) ((m : ℝ) * d - j)) *
              posPart (Λ - ((j + 1 : ℕ) : ℝ) * U) ^
                (g + (((m + 1 : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2)) := by ring
        _ = _ := by rw [hLm]
    rw [hS1, hS2, sum_choose_add_shift m F]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    simp only [F]; ring

/-- Corollary: global `m`-fold binomial lower bound (`U = 0`, `c_b = c_N`). -/
theorem global_binomial_lower {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 ≤ V) (hcN : 0 ≤ c_N) (m : ℕ) {g Λ : ℝ} (hg : 1 ≤ g) (hΛ : 0 ≤ Λ) :
    ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * V ^ (m - j) * c_N ^ j * L g ((m : ℝ) * d - j) *
        Λ ^ (g + ((m : ℝ) * d - j) / 2)
    ≤ T.Rm m g Λ := by
  have h1 : ∀ u, 0 ≤ u →
      L 1 (d : ℝ) * V * u ^ (1 + (d : ℝ) / 2) +
        c_N * L 1 ((d : ℝ) - 1) * posPart (u - 0) ^ (1 + ((d : ℝ) - 1) / 2) ≤ T.Rm 1 1 u := by
    intro u hu
    rw [sub_zero, posPart_eq_self hu]
    exact T.global_surplus u hu
  have h := binomial_lower_iter T hd hV hcN le_rfl h1 m g Λ hg hΛ
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun j _ => ?_
  rw [mul_zero, sub_zero, posPart_eq_self hΛ]

/-- Corollary: shifted `ε`-tight `m`-fold binomial lower bound (`U = U_ε`, `c_b = (39 / 40) κ`). -/
theorem eps_binomial_lower {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 ≤ V) (hκ : 0 ≤ κ) (hU : 0 ≤ U_ε) (m : ℕ) {g Λ : ℝ}
    (hg : 1 ≤ g) (hΛ : 0 ≤ Λ) :
    ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * V ^ (m - j) * ((39 / 40 : ℝ) * κ) ^ j * L g ((m : ℝ) * d - j) *
        posPart (Λ - (j : ℝ) * U_ε) ^ (g + ((m : ℝ) * d - j) / 2)
    ≤ T.Rm m g Λ :=
  binomial_lower_iter T hd hV (by positivity) hU T.eps_lower m g Λ hg hΛ

/-- Exact `m`-fold trinomial upper-bound iteration (Lemma 4). -/
theorem trinomial_upper_iter {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 ≤ V) (hκ : 0 ≤ κ) (hM : 0 ≤ M_ε) (m : ℕ) :
    ∀ g Λ, 1 ≤ g → 0 ≤ Λ →
    T.Rm m g Λ ≤
      ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
        (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
          V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
          L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have ha2 : (0 : ℝ) ≤ (41 / 40 : ℝ) * κ := by positivity
  have hlift := lift_upper_three T.aizenman_lieb hd1 T.eps_upper
  induction m with
  | zero =>
    intro g Λ hg hΛ
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero, Nat.choose_self, Nat.cast_one,
      pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_div, add_zero, one_mul, mul_one,
      L_zero_right (by linarith : 0 ≤ g)]
    rw [T.unit g Λ (by linarith) hΛ]
  | succ m ih =>
    intro g Λ hg hΛ
    have hL1 : 0 ≤ L g (d : ℝ) * V := mul_nonneg (L_pos (by linarith) hd0).le hV
    have hL2 : 0 ≤ ((41 / 40 : ℝ) * κ) * L g ((d : ℝ) - 1) :=
      mul_nonneg ha2 (L_pos (by linarith) (by linarith)).le
    have hL3 : 0 ≤ M_ε * L g 0 := mul_nonneg hM (L_pos (by linarith) le_rfl).le
    have hslice := T.slice_upper_three m g
      (L g (d : ℝ) * V) (((41 / 40 : ℝ) * κ) * L g ((d : ℝ) - 1)) (M_ε * L g 0)
      (g + (d : ℝ) / 2) (g + ((d : ℝ) - 1) / 2) g Λ hg hL1 hL2 hL3
      (by linarith) (by linarith) hg hΛ (hlift g hg)
    have hih1 := ih (g + (d : ℝ) / 2) Λ (by linarith) hΛ
    have hih2 := ih (g + ((d : ℝ) - 1) / 2) Λ (by linarith) hΛ
    have hih3 := ih g Λ hg hΛ
    have hcomb := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hih1 hL1) (mul_le_mul_of_nonneg_left hih2 hL2))
      (mul_le_mul_of_nonneg_left hih3 hL3)
    refine (hslice.trans hcomb).trans (le_of_eq ?_)
    set G : ℕ → ℕ → ℝ := fun j r =>
      V ^ (m + 1 - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
        L g (((m + 1 - r : ℕ) : ℝ) * d - j) *
        Λ ^ (g + (((m + 1 - r : ℕ) : ℝ) * d - j) / 2)
    have hT1 : L g (d : ℝ) * V *
        (∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
          (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
            L (g + (d : ℝ) / 2) (((m - r : ℕ) : ℝ) * d - j) *
            Λ ^ (g + (d : ℝ) / 2 + (((m - r : ℕ) : ℝ) * d - j) / 2))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) *
            (∑ r ∈ range (m - j + 1), ((m - j).choose r : ℝ) * G j r) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hrange : m + 1 - j = m - j + 1 := by omega
      rw [hrange, mul_sum, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m - j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hsub1 : m + 1 - j - r = (m - j - r) + 1 := by omega
      have hsub2 : m + 1 - r = (m - r) + 1 := by omega
      have hLm := L_mul (γ := g) (a := (d : ℝ)) (b := ((m - r : ℕ) : ℝ) * d - j)
        (by linarith) hd0
      have hdim : (d : ℝ) + (((m - r : ℕ) : ℝ) * d - j) =
          (((m + 1 - r : ℕ) : ℝ) * d - j) := by rw [hsub2]; push_cast; ring
      have hexp : g + (d : ℝ) / 2 + (((m - r : ℕ) : ℝ) * d - j) / 2 =
          g + (((m + 1 - r : ℕ) : ℝ) * d - j) / 2 := by rw [hsub2]; push_cast; ring
      rw [hdim] at hLm
      simp only [G, hsub1, pow_succ, hexp]
      calc L g (d : ℝ) * V *
            ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
              V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
              L (g + (d : ℝ) / 2) (((m - r : ℕ) : ℝ) * d - j) *
              Λ ^ (g + (((m + 1 - r : ℕ) : ℝ) * d - j) / 2))
          = (m.choose j : ℝ) * (((m - j).choose r : ℝ) *
              (V ^ (m - j - r) * V * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
                (L g (d : ℝ) * L (g + (d : ℝ) / 2) (((m - r : ℕ) : ℝ) * d - j)) *
                Λ ^ (g + (((m + 1 - r : ℕ) : ℝ) * d - j) / 2))) := by ring
        _ = _ := by rw [hLm]
    have hT3 : M_ε * L g 0 *
        (∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
          (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
            L g (((m - r : ℕ) : ℝ) * d - j) *
            Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) *
            (∑ r ∈ range (m - j + 1), ((m - j).choose r : ℝ) * G j (r + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hrange : m + 1 - j = m - j + 1 := by omega
      rw [hrange, mul_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have hsub1 : m + 1 - j - (r + 1) = m - j - r := by omega
      have hsub2 : m + 1 - (r + 1) = m - r := by omega
      simp only [G, hsub1, hsub2, pow_succ, L_zero_right (by linarith : 0 ≤ g)]
      ring
    have hT2 : ((41 / 40 : ℝ) * κ) * L g ((d : ℝ) - 1) *
        (∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
          (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
            L (g + ((d : ℝ) - 1) / 2) (((m - r : ℕ) : ℝ) * d - j) *
            Λ ^ (g + ((d : ℝ) - 1) / 2 + (((m - r : ℕ) : ℝ) * d - j) / 2))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) *
            (∑ r ∈ range (m + 1 - (j + 1) + 1),
              ((m + 1 - (j + 1)).choose r : ℝ) * G (j + 1) r) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hrange : m + 1 - (j + 1) + 1 = m + 1 - j := by omega
      have hsub0 : m + 1 - (j + 1) = m - j := by omega
      rw [hrange, hsub0, mul_sum, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m - j := by have := mem_range.mp hr; omega
      have hsub1 : m + 1 - (j + 1) - r = m - j - r := by omega
      have hsub2 : m + 1 - r = (m - r) + 1 := by omega
      have hLm := L_mul (γ := g) (a := (d : ℝ) - 1) (b := ((m - r : ℕ) : ℝ) * d - j)
        (by linarith) (by linarith)
      have hdim : ((d : ℝ) - 1) + (((m - r : ℕ) : ℝ) * d - j) =
          (((m + 1 - r : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) := by rw [hsub2]; push_cast; ring
      have hexp : g + ((d : ℝ) - 1) / 2 + (((m - r : ℕ) : ℝ) * d - j) / 2 =
          g + (((m + 1 - r : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2 := by rw [hsub2]; push_cast; ring
      rw [hdim] at hLm
      simp only [G, hsub1, pow_succ, hexp]
      calc ((41 / 40 : ℝ) * κ) * L g ((d : ℝ) - 1) *
            ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
              V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
              L (g + ((d : ℝ) - 1) / 2) (((m - r : ℕ) : ℝ) * d - j) *
              Λ ^ (g + (((m + 1 - r : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2))
          = (m.choose j : ℝ) * (((m - j).choose r : ℝ) *
              (V ^ (m - j - r) * (((41 / 40 : ℝ) * κ) ^ j * ((41 / 40 : ℝ) * κ)) * M_ε ^ r *
                (L g ((d : ℝ) - 1) * L (g + ((d : ℝ) - 1) / 2) (((m - r : ℕ) : ℝ) * d - j)) *
                Λ ^ (g + (((m + 1 - r : ℕ) : ℝ) * d - ((j + 1 : ℕ) : ℝ)) / 2))) := by ring
        _ = _ := by rw [hLm]
    set H : ℕ → ℝ := fun j =>
      ∑ r ∈ range (m + 1 - j + 1), ((m + 1 - j).choose r : ℝ) * G j r
    have h13 : (∑ j ∈ range (m + 1), (m.choose j : ℝ) *
          (∑ r ∈ range (m - j + 1), ((m - j).choose r : ℝ) * G j r)) +
        (∑ j ∈ range (m + 1), (m.choose j : ℝ) *
          (∑ r ∈ range (m - j + 1), ((m - j).choose r : ℝ) * G j (r + 1)))
        = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * H j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [← mul_add, sum_choose_add_shift (m - j) (G j)]
      simp only [H, hsub]
    rw [add_right_comm, hT1, hT3, h13, hT2, sum_choose_add_shift m H]
    refine sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hrange : m + 1 + 1 - j = m + 1 - j + 1 := by omega
    simp only [H, hrange, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [G]; ring

/-- Trinomial expansion theorem:
`∑_{j=0}^m ∑_{r=0}^{m-j} C(m, j) C(m - j, r) x^(m - j - r) y^j z^r = (x + y + z)^m`. -/
theorem trinomial_sum_eq (m : ℕ) (x y z : ℝ) :
    ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
      (m.choose j : ℝ) * ((m - j).choose r : ℝ) * x ^ (m - j - r) * y ^ j * z ^ r
    = (x + y + z) ^ m := by
  have h1 : (x + y + z) ^ m = ((y : ℝ) + (x + z)) ^ m := by congr 1; ring
  rw [h1, add_pow]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hrange : m + 1 - j = m - j + 1 := by omega
  rw [hrange, add_comm x z, add_pow]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  ring

/-- Master Upper Bound (Lemma 5): collapsing the trinomial upper bound via `L_div_L_le`. -/
theorem master_upper_bound {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 ≤ κ) (hM : 0 ≤ M_ε)
    (m : ℕ) {g Λ : ℝ} (hg : 1 ≤ g) (hΛ : 0 < Λ) :
    let Q := 2 * π * ((m : ℝ) * d + 2 * g + 2) / Λ
    T.Rm m g Λ ≤
      rieszCl (d : ℝ) V m g Λ *
        (1 + (((41 / 40 : ℝ) * κ) / V) * √Q + (M_ε / V) * Q ^ ((d : ℝ) / 2)) ^ m := by
  intro Q
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hD : 0 ≤ (m : ℝ) * d := by positivity
  have hQpos : 0 < Q := by
    show 0 < 2 * π * ((m : ℝ) * d + 2 * g + 2) / Λ
    positivity
  have hLgD : 0 < L g ((m : ℝ) * d) := L_pos (by linarith) hD
  have htri := trinomial_upper_iter T hd hV.le hκ hM m g Λ hg hΛ.le
  refine htri.trans ?_
  have hterm : ∀ j ∈ range (m + 1), ∀ r ∈ range (m + 1 - j),
      (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
        V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
        L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2)
      ≤ L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
          ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * (((41 / 40 : ℝ) * κ) * √Q) ^ j * (M_ε * Q ^ ((d : ℝ) / 2)) ^ r) := by
    intro j hj r hr
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hrj : r ≤ m - j := by have := mem_range.mp hr; omega
    have hrm : r ≤ m := by omega
    set k : ℝ := (j : ℝ) + (r : ℝ) * d
    have hk0 : 0 ≤ k := by positivity
    have hkD : k ≤ (m : ℝ) * d := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hjr : (j : ℝ) + (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j + r ≤ m)
      have hj_le : (j : ℝ) ≤ (j : ℝ) * d := by nlinarith
      nlinarith
    have hdim : ((m - r : ℕ) : ℝ) * d - j = (m : ℝ) * d - k := by
      rw [Nat.cast_sub hrm]; simp only [k]; ring
    have hLrat : L g ((m : ℝ) * d - k) ≤ L g ((m : ℝ) * d) * (2 * π * ((m : ℝ) * d + 2 * g + 2)) ^ (k / 2) := by
      have h1 := L_div_L_le (γ := g) (D := (m : ℝ) * d) (k := k) (by linarith) hk0 hkD
      rw [div_le_iff₀ hLgD] at h1
      linarith
    have hΛsplit : Λ ^ (g + ((m : ℝ) * d - k) / 2) = Λ ^ (g + (m : ℝ) * d / 2) / Λ ^ (k / 2) := by
      rw [← rpow_sub hΛ]; congr 1; ring
    have hQk : (2 * π * ((m : ℝ) * d + 2 * g + 2)) ^ (k / 2) / Λ ^ (k / 2) =
        (√Q) ^ j * (Q ^ ((d : ℝ) / 2)) ^ r := by
      rw [← div_rpow (by positivity) hΛ.le]
      change Q ^ (k / 2) = (√Q) ^ j * (Q ^ ((d : ℝ) / 2)) ^ r
      have hexp : k / 2 = (j : ℝ) * (1 / 2) + (r : ℝ) * ((d : ℝ) / 2) := by simp only [k]; ring
      rw [hexp, rpow_add hQpos, sqrt_eq_rpow, ← rpow_natCast, ← rpow_natCast,
        ← rpow_mul hQpos.le, ← rpow_mul hQpos.le, mul_comm ((1 / 2 : ℝ)) (j : ℝ),
        mul_comm ((d : ℝ) / 2) (r : ℝ)]
    have hprod : L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2) ≤
        L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) * ((√Q) ^ j * (Q ^ ((d : ℝ) / 2)) ^ r) := by
      rw [hdim, hΛsplit]
      calc L g ((m : ℝ) * d - k) * (Λ ^ (g + (m : ℝ) * d / 2) / Λ ^ (k / 2))
          ≤ (L g ((m : ℝ) * d) * (2 * π * ((m : ℝ) * d + 2 * g + 2)) ^ (k / 2)) *
              (Λ ^ (g + (m : ℝ) * d / 2) / Λ ^ (k / 2)) := by
              gcongr
        _ = L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
              ((2 * π * ((m : ℝ) * d + 2 * g + 2)) ^ (k / 2) / Λ ^ (k / 2)) := by ring
        _ = L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) * ((√Q) ^ j * (Q ^ ((d : ℝ) / 2)) ^ r) := by
              rw [hQk]
    have hcoeff : 0 ≤ (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
        V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r := by positivity
    calc (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
          V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
          L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2)
        = ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r) *
          (L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2)) := by ring
      _ ≤ ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
            V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r) *
          (L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
            ((√Q) ^ j * (Q ^ ((d : ℝ) / 2)) ^ r)) := mul_le_mul_of_nonneg_left hprod hcoeff
      _ = L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
            ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
              V ^ (m - j - r) * (((41 / 40 : ℝ) * κ) * √Q) ^ j * (M_ε * Q ^ ((d : ℝ) / 2)) ^ r) := by
            rw [mul_pow, mul_pow]; ring
  calc ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
        (m.choose j : ℝ) * ((m - j).choose r : ℝ) *
          V ^ (m - j - r) * ((41 / 40 : ℝ) * κ) ^ j * M_ε ^ r *
          L g (((m - r : ℕ) : ℝ) * d - j) * Λ ^ (g + (((m - r : ℕ) : ℝ) * d - j) / 2)
      ≤ ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
          L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
            ((m.choose j : ℝ) * ((m - j).choose r : ℝ) *
              V ^ (m - j - r) * (((41 / 40 : ℝ) * κ) * √Q) ^ j * (M_ε * Q ^ ((d : ℝ) / 2)) ^ r) :=
        sum_le_sum fun j hj => sum_le_sum fun r hr => hterm j hj r hr
    _ = L g ((m : ℝ) * d) * Λ ^ (g + (m : ℝ) * d / 2) *
          (V + ((41 / 40 : ℝ) * κ) * √Q + M_ε * Q ^ ((d : ℝ) / 2)) ^ m := by
        simp_rw [← mul_sum]
        rw [trinomial_sum_eq]
    _ = rieszCl (d : ℝ) V m g Λ *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q + (M_ε / V) * Q ^ ((d : ℝ) / 2)) ^ m := by
        unfold rieszCl
        have hfac : V + ((41 / 40 : ℝ) * κ) * √Q + M_ε * Q ^ ((d : ℝ) / 2) =
            V * (1 + (((41 / 40 : ℝ) * κ) / V) * √Q + (M_ε / V) * Q ^ ((d : ℝ) / 2)) := by
          field_simp
        rw [hfac, mul_pow]
        ring

/-! ### Part 5: Truncated Binomial Lower Bounds (Lemma 6) -/

/-- Lemma 6a (pairing inequality):
`(1 / 2) * (1 + min y 1)^n ≤ ∑_{j=0}^{⌊n/2⌋} C(n, j) y^j` for all `y ≥ 0`. -/
theorem half_binomial_lower (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 / 2 : ℝ) * (1 + min y 1) ^ n ≤
      ∑ j ∈ range (n / 2 + 1), (n.choose j : ℝ) * y ^ j := by
  set w : ℝ := min y 1
  have hw0 : 0 ≤ w := le_min hy zero_le_one
  have hw1 : w ≤ 1 := min_le_right y 1
  have hwy : w ≤ y := min_le_left y 1
  have hmono : ∑ j ∈ range (n / 2 + 1), (n.choose j : ℝ) * w ^ j ≤
      ∑ j ∈ range (n / 2 + 1), (n.choose j : ℝ) * y ^ j := by
    refine sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwy j) (by positivity)
  suffices hdouble : (1 + w) ^ n ≤ 2 * ∑ j ∈ range (n / 2 + 1), (n.choose j : ℝ) * w ^ j by
    linarith
  have hexp : (1 + w) ^ n = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w ^ j := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [hexp]
  have hsplit : range (n + 1) = range (n / 2 + 1) ∪ Ico (n / 2 + 1) (n + 1) := by
    ext k
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range (n / 2 + 1)) (Ico (n / 2 + 1) (n + 1)) := by
    rw [disjoint_left]
    intro k hk1 hk2
    rw [mem_range] at hk1
    rw [mem_Ico] at hk2
    omega
  rw [hsplit, sum_union hdisj]
  have htail : ∑ j ∈ Ico (n / 2 + 1) (n + 1), (n.choose j : ℝ) * w ^ j ≤
      ∑ k ∈ range (n / 2 + 1), (n.choose k : ℝ) * w ^ k := by
    have hinj : ∑ j ∈ Ico (n / 2 + 1) (n + 1), (n.choose j : ℝ) * w ^ j ≤
        ∑ j ∈ Ico (n / 2 + 1) (n + 1), (n.choose (n - j) : ℝ) * w ^ (n - j) := by
      refine sum_le_sum fun j hj => ?_
      rw [mem_Ico] at hj
      have hjn : j ≤ n := by omega
      have hle : n - j ≤ j := by omega
      rw [Nat.choose_symm hjn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw0 hw1 hle) (by positivity)
    refine hinj.trans ?_
    have hmap : ∑ j ∈ Ico (n / 2 + 1) (n + 1), (n.choose (n - j) : ℝ) * w ^ (n - j) =
        ∑ k ∈ (Ico (n / 2 + 1) (n + 1)).image (fun j => n - j), (n.choose k : ℝ) * w ^ k := by
      symm
      refine sum_image ?_
      intro a ha b hb hab
      simp only [mem_coe, mem_Ico] at ha hb
      dsimp only at hab
      omega
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    rw [mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  linarith

/-- First moment of the binomial distribution:
`∑_{j=0}^n j * C(n, j) * z^j = n * z * (1 + z)^(n - 1)` for `n ≥ 1`. -/
theorem sum_mul_choose_pow {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ∑ j ∈ range (n + 1), (j : ℝ) * (n.choose j : ℝ) * z ^ j =
      (n : ℝ) * z * (1 + z) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [add_comm (1 : ℝ) z, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hch : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
    have := Nat.add_one_mul_choose_eq m k
    linarith
  have hchr : ((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hch
  rw [pow_succ, one_pow, mul_one]
  calc ((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) * (z ^ k * z)
      = (((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ)) * (z ^ k * z) := by ring
    _ = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * (z ^ k * z) := by rw [hchr]
    _ = ((m + 1 : ℕ) : ℝ) * z * (z ^ k * (m.choose k : ℝ)) := by ring

/-- Lemma 6b (Markov inequality on `Binomial(n, z / (1 + z))`):
`(1 + z)^n * (1 - n * z / J) ≤ ∑_{j=0}^J C(n, j) z^j` for `J ≥ 1` and `z ≥ 0`. -/
theorem markov_binomial_lower (n : ℕ) {J : ℕ} (hJ : 1 ≤ J) {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) ^ n * (1 - (n : ℝ) * z / (J : ℝ)) ≤
      ∑ j ∈ range (J + 1), (n.choose j : ℝ) * z ^ j := by
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hexp : (1 + z) ^ n = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * z ^ j := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ => by simp [mul_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero, mul_one]
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    linarith [sum_nonneg (s := range J) (f := fun i => ((Nat.choose 0 (i + 1) : ℕ) : ℝ) * z ^ (i + 1))
      (fun _ _ => by positivity)]
  by_cases hJn : n ≤ J
  · have hsub : range (n + 1) ⊆ range (J + 1) := by
      intro k hk; rw [mem_range] at hk ⊢; omega
    have hsum : (1 + z) ^ n ≤ ∑ j ∈ range (J + 1), (n.choose j : ℝ) * z ^ j := by
      rw [hexp]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hneg : 0 ≤ (n : ℝ) * z / (J : ℝ) := by positivity
    have hle : (1 + z) ^ n * (1 - (n : ℝ) * z / (J : ℝ)) ≤ (1 + z) ^ n := by
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + z) n]
    exact hle.trans hsum
  · push Not at hJn
    have hsplit : range (n + 1) = range (J + 1) ∪ Ico (J + 1) (n + 1) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (J + 1)) (Ico (J + 1) (n + 1)) := by
      rw [disjoint_left]
      intro k hk1 hk2; rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega
    have hsub : Ico (J + 1) (n + 1) ⊆ range (n + 1) := by
      intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    have htail : ∑ j ∈ Ico (J + 1) (n + 1), (n.choose j : ℝ) * z ^ j ≤
        ((n : ℝ) * z / (J : ℝ)) * (1 + z) ^ n := by
      have h1 : ∑ j ∈ Ico (J + 1) (n + 1), (n.choose j : ℝ) * z ^ j ≤
          (1 / (J : ℝ)) * ∑ j ∈ Ico (J + 1) (n + 1), (j : ℝ) * (n.choose j : ℝ) * z ^ j := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        rw [mem_Ico] at hj
        have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : J ≤ j)
        have h1j : (1 : ℝ) ≤ (j : ℝ) / (J : ℝ) := (one_le_div hJ0).mpr hJj
        have hterm : 0 ≤ (n.choose j : ℝ) * z ^ j := by positivity
        calc (n.choose j : ℝ) * z ^ j
            = 1 * ((n.choose j : ℝ) * z ^ j) := (one_mul _).symm
          _ ≤ ((j : ℝ) / (J : ℝ)) * ((n.choose j : ℝ) * z ^ j) :=
              mul_le_mul_of_nonneg_right h1j hterm
          _ = 1 / (J : ℝ) * ((j : ℝ) * (n.choose j : ℝ) * z ^ j) := by ring
      have h2 : ∑ j ∈ Ico (J + 1) (n + 1), (j : ℝ) * (n.choose j : ℝ) * z ^ j ≤
          ∑ j ∈ range (n + 1), (j : ℝ) * (n.choose j : ℝ) * z ^ j :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have h3 : (1 + z) ^ (n - 1) ≤ (1 + z) ^ n := by
        have hpow : (1 + z) ^ n = (1 + z) ^ (n - 1) * (1 + z) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + z) (n - 1)]
      calc ∑ j ∈ Ico (J + 1) (n + 1), (n.choose j : ℝ) * z ^ j
          ≤ (1 / (J : ℝ)) * ∑ j ∈ range (n + 1), (j : ℝ) * (n.choose j : ℝ) * z ^ j :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (1 / (J : ℝ)) * ((n : ℝ) * z * (1 + z) ^ (n - 1)) := by
            rw [sum_mul_choose_pow hn z]
        _ ≤ (1 / (J : ℝ)) * ((n : ℝ) * z * (1 + z) ^ n) := by
            gcongr
        _ = ((n : ℝ) * z / (J : ℝ)) * (1 + z) ^ n := by ring
    rw [hsplit, sum_union hdisj] at hexp
    linarith

end NeumannTensorPowerPolya
