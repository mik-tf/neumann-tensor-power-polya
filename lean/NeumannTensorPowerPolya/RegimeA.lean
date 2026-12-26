module

public import NeumannTensorPowerPolya.RieszConvolution

@[expose] public section

/-!
# Regime A: Low and Critical-Window Energy Bounds (Regime A1 and Regime A2)

This module formalizes the full Regime A proof, incorporating the exact
`(n d + 4) / (1 - α)` Markov bookkeeping and tail threshold bound:
- **Regime A1** (`S ≥ C_L * log n`, valid down to `Λ → 0+` for `n ≥ max 9 (d + 2)`):
  one-point Markov plus the global binomial lower bound and pairing inequality (Lemma 6a).
- **Regime A2** (`S_0 ≤ S ≤ C_L * log n`, the critical window with `X = κ_* S ≥ 40`):
  two-point Markov with energy-adaptive step `Λ₁ = (1 - α) Λ`, `α = K / (n d)`, `K = X / 2`,
  lower exponent `≥ 0.96 X` from the shifted `ε`-tight binomial lower bound truncated at
  `J = ⌊n / 100⌋`, and upper exponent `≤ 0.80 X` (plus `0.1` from `M_ε`) from the Master
  Upper Bound, yielding strict Polya `N_N(Ω^n; Λ) > W(Ω^n; Λ)` across the entire window.
-/

namespace NeumannTensorPowerPolya

open Real Finset

/-! ### Dimensionless Regime A parameters -/

/-- Rescaled surface constant `κ_* = κ √(2π d) / V`. -/
noncomputable def kappaStar (d : ℕ) (V κ : ℝ) : ℝ :=
  κ * √(2 * π * (d : ℝ)) / V

/-- Rescaled global surplus constant `c_* = c_N √(2π d) / V`. -/
noncomputable def cStar (d : ℕ) (V c_N : ℝ) : ℝ :=
  c_N * √(2 * π * (d : ℝ)) / V

/-- Regime A1/A2 logarithmic threshold constant `C_L = 4 √2 / c_*`. -/
noncomputable def C_L (d : ℕ) (V c_N : ℝ) : ℝ :=
  4 * √2 / cStar d V c_N

/-- Regime A2/B critical-window endpoint `S_0 = 40 / κ_*`. -/
noncomputable def S_0 (d : ℕ) (V κ : ℝ) : ℝ :=
  40 / kappaStar d V κ

/-- Regime B energy threshold coefficient `A = 1 / S_0^2`. -/
noncomputable def A_thresh (d : ℕ) (V κ : ℝ) : ℝ :=
  1 / (S_0 d V κ) ^ 2

/-- Dimensionless energy parameter `S = n^(3/2) / √Λ`. -/
noncomputable def S_param (n : ℕ) (Λ : ℝ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) / √Λ

theorem kappaStar_pos {d : ℕ} {V κ : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) :
    0 < kappaStar d V κ := by
  unfold kappaStar
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

theorem cStar_pos {d : ℕ} {V c_N : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hcN : 0 < c_N) :
    0 < cStar d V c_N := by
  unfold cStar
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

theorem C_L_pos {d : ℕ} {V c_N : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hcN : 0 < c_N) :
    0 < C_L d V c_N := by
  unfold C_L
  have := cStar_pos hd hV hcN
  positivity

theorem S_0_pos {d : ℕ} {V κ : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) :
    0 < S_0 d V κ := by
  unfold S_0
  have := kappaStar_pos hd hV hκ
  positivity

theorem A_thresh_pos {d : ℕ} {V κ : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) :
    0 < A_thresh d V κ := by
  unfold A_thresh
  have := S_0_pos hd hV hκ
  positivity

theorem S_param_pos {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < S_param n Λ := by
  unfold S_param
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

theorem S_param_eq_mul_sqrt {n : ℕ} {Λ : ℝ} :
    S_param n Λ = (n : ℝ) * √((n : ℝ) / Λ) := by
  unfold S_param
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [sqrt_div hn0]
  simp_rw [sqrt_eq_rpow]
  rcases eq_or_lt_of_le hn0 with h0 | hpos
  · rw [← h0]; simp
  · have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hpos, rpow_one]
    rw [hpow]; ring

theorem S_param_sq {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) :
    (S_param n Λ) ^ 2 = (n : ℝ) ^ 3 / Λ := by
  rw [S_param_eq_mul_sqrt, mul_pow, sq_sqrt (by positivity)]
  ring

theorem S_param_le_iff {d n : ℕ} {V κ Λ : ℝ} (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    S_param n Λ ≤ S_0 d V κ ↔ A_thresh d V κ * (n : ℝ) ^ 3 ≤ Λ := by
  have hS0 : 0 < S_0 d V κ := S_0_pos hd hV hκ
  have hS : 0 < S_param n Λ := S_param_pos hn hΛ
  have hsq : S_param n Λ ≤ S_0 d V κ ↔ (S_param n Λ) ^ 2 ≤ (S_0 d V κ) ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq, S_param_sq hΛ, div_le_iff₀ hΛ]
  unfold A_thresh
  have hS0sq : 0 < (S_0 d V κ) ^ 2 := sq_pos_of_pos hS0
  constructor
  · intro h
    rw [one_div, inv_mul_le_iff₀ hS0sq]
    linarith
  · intro h
    rw [one_div, inv_mul_le_iff₀ hS0sq] at h
    linarith

/-! ### Elementary analytic inequalities for Regime A -/

/-- `exp (y / 2) ≤ 1 + y` for `0 ≤ y ≤ 1`. -/
theorem exp_half_le_one_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    exp (y / 2) ≤ 1 + y := by
  have hprod : 1 ≤ (1 - y / 2) * (1 + y) := by nlinarith
  have h1y : 0 < 1 + y := by linarith
  have hinv : 1 / (1 + y) ≤ 1 - y / 2 := (div_le_iff₀ h1y).mpr (by linarith)
  have hexp : 1 - y / 2 ≤ exp (-(y / 2)) := by
    linarith [add_one_le_exp (-(y / 2))]
  have hcomb : 1 / (1 + y) ≤ (exp (y / 2))⁻¹ := by
    rw [← exp_neg]; exact hinv.trans hexp
  have hepos : 0 < exp (y / 2) := exp_pos _
  rw [one_div, inv_le_inv₀ h1y hepos] at hcomb
  exact hcomb

/-- `exp (z - z^2) ≤ 1 + z` for every `z ≥ 0`. -/
theorem exp_sub_sq_le_one_add {z : ℝ} (hz : 0 ≤ z) :
    exp (z - z ^ 2) ≤ 1 + z := by
  have hprod : 1 ≤ (1 - z + z ^ 2) * (1 + z) := by
    have : (1 - z + z ^ 2) * (1 + z) = 1 + z ^ 3 := by ring
    rw [this]
    have : 0 ≤ z ^ 3 := pow_nonneg hz 3
    linarith
  have h1z : 0 < 1 + z := by linarith
  have hinv : 1 / (1 + z) ≤ 1 - z + z ^ 2 := (div_le_iff₀ h1z).mpr (by linarith)
  have hexp : 1 - z + z ^ 2 ≤ exp (-(z - z ^ 2)) := by
    linarith [add_one_le_exp (-(z - z ^ 2))]
  have hcomb : 1 / (1 + z) ≤ (exp (z - z ^ 2))⁻¹ := by
    rw [← exp_neg]; exact hinv.trans hexp
  have hepos : 0 < exp (z - z ^ 2) := exp_pos _
  rw [one_div, inv_le_inv₀ h1z hepos] at hcomb
  exact hcomb

/-- Real-exponent Bernoulli inequality: `1 - p x ≤ (1 - x)^p` for `x ≤ 1` and `1 ≤ p`. -/
theorem bernoulli_rpow_sub {x p : ℝ} (hx1 : x ≤ 1) (hp : 1 ≤ p) :
    1 - p * x ≤ (1 - x) ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
    linarith
  have hw : 1 / p + (1 - 1 / p) = 1 := by ring
  have ha : 0 ≤ (1 - x) ^ p := rpow_nonneg (by linarith) p
  have hgm := geom_mean_le_arith_mean2_weighted hw1 hw2 ha zero_le_one hw
  rw [one_rpow, mul_one, ← rpow_mul (by linarith : 0 ≤ 1 - x), mul_one_div_cancel hp0.ne',
    rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp0.le
  have hsimp : p * (1 / p * (1 - x) ^ p + (1 - 1 / p) * 1) = (1 - x) ^ p + (p - 1) := by
    field_simp
  linarith

/-- `n^2 ≤ 2^n` for all `n ≥ 4`. -/
theorem sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
  suffices hnat : n ^ 2 ≤ 2 ^ n by exact_mod_cast hnat
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

/-- `log x ≤ 4 x^(1/4)` for all `x > 0`. -/
theorem log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hr : 0 < x ^ (1 / 4 : ℝ) := rpow_pos_of_pos hx _
  have h1 : log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 := log_le_sub_one_of_pos hr
  rw [log_rpow hx] at h1
  linarith

/-- `(log x)^2 / x ≤ 16 / √x` for all `x ≥ 1`. -/
theorem log_sq_div_le {x : ℝ} (hx : 1 ≤ x) :
    (log x) ^ 2 / x ≤ 16 / √x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ log x := log_nonneg hx
  have hlog : log x ≤ 4 * x ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hx0
  have hsq : (log x) ^ 2 ≤ 16 * √x := by
    have h1 : (log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have h2 : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * √x := by
      rw [mul_pow, sqrt_eq_rpow, ← rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← rpow_mul hx0.le]
      norm_num
    linarith
  have hsx : 0 < √x := sqrt_pos.mpr hx0
  rw [div_le_div_iff₀ hx0 hsx]
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  nlinarith

/-- `log x / x ≤ 4 / √x` for all `x ≥ 1`. -/
theorem log_div_le {x : ℝ} (hx : 1 ≤ x) :
    log x / x ≤ 4 / √x := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < √x := sqrt_pos.mpr hx0
  have hlog : log x ≤ 4 * x ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hx0
  have hquarter : x ^ (1 / 4 : ℝ) ≤ √x := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [div_le_div_iff₀ hx0 hsx]
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  nlinarith

/-- Regime A2 exponential margin: for `X ≥ 40`, `exp(0.1) * exp(0.80 X) ≤ (1/8) * exp(0.96 X)`. -/
theorem regimeA2_upper_le_half_lower {X : ℝ} (hX : 40 ≤ X) :
    exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X) ≤ (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    rw [← exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  have h3 : (3 : ℝ) + 1 / 10 + (4 / 5 : ℝ) * X ≤ (24 / 25 : ℝ) * X := by linarith
  calc exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X)
      = (1 / 8 : ℝ) * (8 * exp (1 / 10 + (4 / 5 : ℝ) * X)) := by rw [exp_add]; ring
    _ ≤ (1 / 8 : ℝ) * (exp 3 * exp (1 / 10 + (4 / 5 : ℝ) * X)) := by gcongr
    _ = (1 / 8 : ℝ) * exp (3 + 1 / 10 + (4 / 5 : ℝ) * X) := by rw [← exp_add]; ring_nf
    _ ≤ (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) := by gcongr

/-- For `X ≥ 40`, `4 X < exp(0.96 X)`. -/
theorem four_mul_lt_exp_096 {X : ℝ} (hX : 40 ≤ X) :
    4 * X < exp ((24 / 25 : ℝ) * X) := by
  set t : ℝ := (12 / 25 : ℝ) * X
  have ht : 1 + t ≤ exp t := by linarith [add_one_le_exp t]
  have ht0 : 0 ≤ 1 + t := by simp only [t]; linarith
  have hsq : (1 + t) ^ 2 ≤ exp ((24 / 25 : ℝ) * X) := by
    have h1 := pow_le_pow_left₀ ht0 ht 2
    rw [← exp_nat_mul] at h1
    have h2 : (2 : ℕ) * t = (24 / 25 : ℝ) * X := by simp only [t]; push_cast; ring
    rwa [h2] at h1
  have hquad : 4 * X < (1 + t) ^ 2 := by
    simp only [t]; nlinarith
  exact lt_of_lt_of_le hquad hsq

/-! ### Regime A1 (`S ≥ C_L * log n`, valid down to `Λ → 0+`) -/

/-- **Regime A1**: For `n ≥ max 9 (d + 2)` and `S ≥ C_L * log n`, strict Neumann Polya holds:
`W(Ω^n; Λ) < N_N(Ω^n; Λ)`. -/
theorem regime_A1 {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hcN : 0 < c_N)
    {n : ℕ} (hn9 : 9 ≤ n) (hnd : d + 2 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ) (hS : C_L d V c_N * log (n : ℝ) ≤ S_param n Λ) :
    weyl (d : ℝ) V n Λ < T.N n Λ := by
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnd_r : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnd
  have hL1 : 0 < L 1 ((n : ℝ) * d) := L_pos zero_le_one (by positivity)
  have hRcl : 0 < rieszCl (d : ℝ) V n 1 Λ := by
    unfold rieszCl; positivity
  set y : ℝ := (c_N / V) * √(2 * π * ((n : ℝ) * d / 2) / Λ)
  have hy0 : 0 ≤ y := by positivity
  -- Lower bound `R_1(Ω^n; Λ)` by truncating the global binomial sum at `⌊n / 2⌋`
  have hglob := global_binomial_lower T hd hV.le hcN.le n le_rfl hΛ.le
  have hsub : range (n / 2 + 1) ⊆ range (n + 1) := by
    intro j hj; rw [mem_range] at hj ⊢; omega
  have htrunc : ∑ j ∈ range (n / 2 + 1),
      (n.choose j : ℝ) * V ^ (n - j) * c_N ^ j * L 1 ((n : ℝ) * d - j) *
        Λ ^ (1 + ((n : ℝ) * d - j) / 2) ≤ T.Rm n 1 Λ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_) hglob
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdim : 0 ≤ (n : ℝ) * d - j := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      nlinarith
    have := (L_pos zero_le_one hdim).le
    positivity
  have hterm : ∀ j ∈ range (n / 2 + 1),
      rieszCl (d : ℝ) V n 1 Λ * ((n.choose j : ℝ) * y ^ j) ≤
        (n.choose j : ℝ) * V ^ (n - j) * c_N ^ j * L 1 ((n : ℝ) * d - j) *
          Λ ^ (1 + ((n : ℝ) * d - j) / 2) := by
    intro j hj
    have hj_le : j ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjn : j ≤ n := by omega
    have hj_r : (j : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * j ≤ n := by omega
      have : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hjD : (j : ℝ) ≤ (n : ℝ) * d := by nlinarith
    have hLlo := le_L_div_L (γ := 1) (D := (n : ℝ) * d) (k := (j : ℝ))
      zero_lt_one (by positivity) hjD
    rw [le_div_iff₀ hL1] at hLlo
    have hdim_lo : (n : ℝ) * d / 2 ≤ (n : ℝ) * d - j + 2 * 1 := by nlinarith
    have hL_y : (2 * π * ((n : ℝ) * d / 2)) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d) ≤
        L 1 ((n : ℝ) * d - j) := by
      refine le_trans ?_ hLlo
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (by positivity) (by nlinarith [pi_pos]) (by positivity)) hL1.le
    have hΛsplit : Λ ^ (1 + ((n : ℝ) * d - j) / 2) =
        Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2) := by
      rw [← rpow_sub hΛ]; congr 1; ring
    have hyj : y ^ j = (c_N / V) ^ j * ((2 * π * ((n : ℝ) * d / 2)) ^ ((j : ℝ) / 2) / Λ ^ ((j : ℝ) / 2)) := by
      change ((c_N / V) * √(2 * π * ((n : ℝ) * d / 2) / Λ)) ^ j = _
      rw [mul_pow, sqrt_eq_rpow,
        ← rpow_natCast ((2 * π * ((n : ℝ) * d / 2) / Λ) ^ (1 / 2 : ℝ)) j,
        ← rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) / 2 by ring,
        div_rpow (by positivity) hΛ.le]
    have hVpow : V ^ n * (c_N / V) ^ j = V ^ (n - j) * c_N ^ j := by
      rw [div_pow]
      have hVn : V ^ n = V ^ (n - j) * V ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [hVn]
      have hVj : V ^ j ≠ 0 := (pow_pos hV j).ne'
      field_simp
    unfold rieszCl
    rw [hyj, hΛsplit]
    have hbase : 0 ≤ (n.choose j : ℝ) * (V ^ (n - j) * c_N ^ j) *
        (Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2)) := by positivity
    calc L 1 ((n : ℝ) * d) * V ^ n * Λ ^ (1 + (n : ℝ) * d / 2) *
          ((n.choose j : ℝ) * ((c_N / V) ^ j *
            ((2 * π * ((n : ℝ) * d / 2)) ^ ((j : ℝ) / 2) / Λ ^ ((j : ℝ) / 2))))
        = (n.choose j : ℝ) * (V ^ n * (c_N / V) ^ j) *
            (Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2)) *
            ((2 * π * ((n : ℝ) * d / 2)) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d)) := by ring
      _ = (n.choose j : ℝ) * (V ^ (n - j) * c_N ^ j) *
            (Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2)) *
            ((2 * π * ((n : ℝ) * d / 2)) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d)) := by rw [hVpow]
      _ ≤ (n.choose j : ℝ) * (V ^ (n - j) * c_N ^ j) *
            (Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2)) *
            L 1 ((n : ℝ) * d - j) := mul_le_mul_of_nonneg_left hL_y hbase
      _ = _ := by ring
  have hR1_lo : rieszCl (d : ℝ) V n 1 Λ * ((1 / 2 : ℝ) * (1 + min y 1) ^ n) ≤ T.Rm n 1 Λ := by
    calc rieszCl (d : ℝ) V n 1 Λ * ((1 / 2 : ℝ) * (1 + min y 1) ^ n)
        ≤ rieszCl (d : ℝ) V n 1 Λ * ∑ j ∈ range (n / 2 + 1), (n.choose j : ℝ) * y ^ j :=
          mul_le_mul_of_nonneg_left (half_binomial_lower n hy0) hRcl.le
      _ = ∑ j ∈ range (n / 2 + 1), rieszCl (d : ℝ) V n 1 Λ * ((n.choose j : ℝ) * y ^ j) := by
          rw [mul_sum]
      _ ≤ ∑ j ∈ range (n / 2 + 1),
            (n.choose j : ℝ) * V ^ (n - j) * c_N ^ j * L 1 ((n : ℝ) * d - j) *
              Λ ^ (1 + ((n : ℝ) * d - j) / 2) := sum_le_sum hterm
      _ ≤ T.Rm n 1 Λ := htrunc
  -- Show `(1 + min y 1)^n ≥ n^2`
  have hy_eq : y = (cStar d V c_N / √2) * (S_param n Λ / (n : ℝ)) := by
    change (c_N / V) * √(2 * π * ((n : ℝ) * d / 2) / Λ) = _
    unfold cStar
    rw [S_param_eq_mul_sqrt]
    have hsplit : 2 * π * ((n : ℝ) * d / 2) / Λ = ((2 * π * d) * ((n : ℝ) / Λ)) / 2 := by ring
    rw [hsplit, sqrt_div (by positivity), sqrt_mul (by positivity)]
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hy_ge : 4 * log (n : ℝ) / (n : ℝ) ≤ y := by
    rw [hy_eq]
    have hcs : 0 < cStar d V c_N := cStar_pos hd hV hcN
    have hs2 : 0 < √2 := sqrt_pos.mpr (by norm_num)
    have hCL : (cStar d V c_N / √2) * (C_L d V c_N * log (n : ℝ) / (n : ℝ)) =
        4 * log (n : ℝ) / (n : ℝ) := by
      unfold C_L; field_simp
    rw [← hCL]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS hn0.le) (by positivity)
  have hpow_ge : (n : ℝ) ^ 2 ≤ (1 + min y 1) ^ n := by
    by_cases hy1 : y ≤ 1
    · rw [min_eq_left hy1]
      have h1 : exp (y / 2) ≤ 1 + y := exp_half_le_one_add hy0 hy1
      have h2 : exp ((n : ℝ) * (y / 2)) ≤ (1 + y) ^ n := by
        have hp := pow_le_pow_left₀ (exp_pos _).le h1 n
        rwa [← exp_nat_mul] at hp
      have h3 : 2 * log (n : ℝ) ≤ (n : ℝ) * (y / 2) := by
        have := mul_le_mul_of_nonneg_left hy_ge hn0.le
        have hsimp : (n : ℝ) * (4 * log (n : ℝ) / (n : ℝ)) = 4 * log (n : ℝ) := by field_simp
        linarith
      calc (n : ℝ) ^ 2 = exp (2 * log (n : ℝ)) := by
            rw [show (2 : ℝ) * log (n : ℝ) = ((2 : ℕ) : ℝ) * log (n : ℝ) by norm_num,
              exp_nat_mul, exp_log hn0]
        _ ≤ exp ((n : ℝ) * (y / 2)) := exp_le_exp.mpr h3
        _ ≤ (1 + y) ^ n := h2
    · push Not at hy1
      rw [min_eq_right hy1.le]
      norm_num
      exact sq_le_two_pow hn4
  -- Combine with naive Markov and strict `n^2 > n d + 2`
  have hmarkov := T.markov_one n Λ hΛ
  have hRcl_eq := rieszCl_one_eq (d := (d : ℝ)) (V := V) (n := n) hd0.le hΛ
  have hnd2_pos : 0 < (n : ℝ) * d + 2 := by positivity
  have hsq_lt : (n : ℝ) * d + 2 < (n : ℝ) ^ 2 := by
    have hn9_r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    nlinarith
  have hw_pos : 0 < weyl (d : ℝ) V n Λ := weyl_pos hd0.le hV n hΛ
  calc weyl (d : ℝ) V n Λ
      = 1 * weyl (d : ℝ) V n Λ := (one_mul _).symm
    _ < ((n : ℝ) ^ 2 / ((n : ℝ) * d + 2)) * weyl (d : ℝ) V n Λ :=
        mul_lt_mul_of_pos_right ((one_lt_div hnd2_pos).mpr hsq_lt) hw_pos
    _ ≤ ((1 + min y 1) ^ n / ((n : ℝ) * d + 2)) * weyl (d : ℝ) V n Λ := by
        gcongr
    _ = rieszCl (d : ℝ) V n 1 Λ * ((1 / 2 : ℝ) * (1 + min y 1) ^ n) / Λ := by
        rw [hRcl_eq]; field_simp
    _ ≤ T.Rm n 1 Λ / Λ := div_le_div_of_nonneg_right hR1_lo hΛ.le
    _ ≤ T.N n Λ := hmarkov

/-! ### Regime A2 (`S_0 ≤ S ≤ C_L * log n`, critical window) -/

/-- Regime A2 upper bound at `Λ₁ = (1 - α) Λ`:
`R_1(Ω^n; Λ₁) ≤ exp(0.1) * exp(0.80 X) * R_1^{cl}(Ω^n; Λ)`. -/
theorem regime_A2_upper {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hcN : 0 < c_N) (hM : 0 ≤ M_ε)
    {n : ℕ} (hn200 : 200 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hS_hi : S_param n Λ ≤ C_L d V c_N * log (n : ℝ))
    (hA2_1 : kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * (d : ℝ)) ≤ 1 / 200)
    (hA2_2a : 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ 1)
    (hA2_2b : 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε * (log (n : ℝ)) ^ 2 / (V * (n : ℝ)) ≤ 1 / 10) :
    let X := kappaStar d V κ * S_param n Λ
    let α := (X / 2) / ((n : ℝ) * d)
    T.Rm n 1 ((1 - α) * Λ) ≤ exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ := by
  intro X α
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn200_r : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hks : 0 < kappaStar d V κ := kappaStar_pos hd hV hκ
  have hCL : 0 < C_L d V c_N := C_L_pos hd hV hcN
  have hnd400 : (400 : ℝ) ≤ (n : ℝ) * d := by nlinarith
  have hRcl : 0 < rieszCl (d : ℝ) V n 1 Λ := by
    unfold rieszCl; have := L_pos zero_le_one (by positivity : 0 ≤ (n : ℝ) * d); positivity
  have hS_pos : 0 < S_param n Λ := S_param_pos hn1 hΛ
  have hXpos : 0 < X := mul_pos hks hS_pos
  have hα_pos : 0 < α := by simp only [α]; positivity
  have hα_le : α ≤ 1 / 200 := by
    have h1 : α = kappaStar d V κ * S_param n Λ / (2 * (n : ℝ) * d) := by
      simp only [α, X]; ring
    rw [h1]
    calc kappaStar d V κ * S_param n Λ / (2 * (n : ℝ) * d)
        ≤ kappaStar d V κ * (C_L d V c_N * log (n : ℝ)) / (2 * (n : ℝ) * d) := by gcongr
      _ = kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * d) := by ring
      _ ≤ 1 / 200 := hA2_1
  have h1α_ge : (199 / 200 : ℝ) ≤ 1 - α := by linarith
  have h1α_pos : 0 < 1 - α := by linarith
  set Λ₁ : ℝ := (1 - α) * Λ
  have hΛ₁_pos : 0 < Λ₁ := mul_pos h1α_pos hΛ
  have hS_sq : (S_param n Λ) ^ 2 = (n : ℝ) ^ 3 / Λ := S_param_sq hΛ
  have hS_sq_le : (S_param n Λ) ^ 2 ≤ (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hS_pos.le hS_hi 2
    rwa [mul_pow] at h1
  have hmub := master_upper_bound T hd hV hκ.le hM n (g := 1) le_rfl hΛ₁_pos
  set Q₁ : ℝ := 2 * π * ((n : ℝ) * d + 2 * 1 + 2) / Λ₁
  have hQ₁_pos : 0 < Q₁ := by positivity
  have hcorr : ((n : ℝ) * d + 4) / (1 - α) ≤ (202 / 199 : ℝ) * ((n : ℝ) * d) := by
    rw [div_le_iff₀ h1α_pos]
    nlinarith
  have hQ₁_le_exact : Q₁ ≤ (202 / 199 : ℝ) * (2 * π * ((n : ℝ) * d) / Λ) := by
    have h1 : Q₁ = 2 * π * (((n : ℝ) * d + 4) / (1 - α)) / Λ := by
      simp only [Q₁, Λ₁]; field_simp; ring
    rw [h1]
    calc 2 * π * (((n : ℝ) * d + 4) / (1 - α)) / Λ
        ≤ 2 * π * ((202 / 199 : ℝ) * ((n : ℝ) * d)) / Λ := by gcongr
      _ = (202 / 199 : ℝ) * (2 * π * ((n : ℝ) * d) / Λ) := by ring
  have hsurf : (n : ℝ) * (((41 / 40 : ℝ) * κ) / V) * √Q₁ ≤ (10332 / 10000 : ℝ) * X := by
    have hsqrt_corr : √(202 / 199 : ℝ) ≤ 1008 / 1000 := by
      rw [sqrt_le_iff]; constructor <;> norm_num
    have hsqrt_Q : √Q₁ ≤ (1008 / 1000 : ℝ) * (√(2 * π * (d : ℝ)) * √((n : ℝ) / Λ)) := by
      have h1 : √Q₁ ≤ √((202 / 199 : ℝ) * (2 * π * ((n : ℝ) * d) / Λ)) := sqrt_le_sqrt hQ₁_le_exact
      have h2 : (202 / 199 : ℝ) * (2 * π * ((n : ℝ) * d) / Λ) =
          (202 / 199 : ℝ) * ((2 * π * (d : ℝ)) * ((n : ℝ) / Λ)) := by ring
      rw [h2, sqrt_mul (by norm_num), sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hsqrt_corr (by positivity))
    have hX_id : (n : ℝ) * (κ / V) * (√(2 * π * (d : ℝ)) * √((n : ℝ) / Λ)) = X := by
      simp only [X, kappaStar]
      rw [S_param_eq_mul_sqrt]
      ring
    calc (n : ℝ) * (((41 / 40 : ℝ) * κ) / V) * √Q₁
        ≤ (n : ℝ) * (((41 / 40 : ℝ) * κ) / V) *
            ((1008 / 1000 : ℝ) * (√(2 * π * (d : ℝ)) * √((n : ℝ) / Λ))) := by gcongr
      _ = (41 / 40 * (1008 / 1000) : ℝ) *
            ((n : ℝ) * (κ / V) * (√(2 * π * (d : ℝ)) * √((n : ℝ) / Λ))) := by ring
      _ = (10332 / 10000 : ℝ) * X := by rw [hX_id]; norm_num
  have hQ₁_le_8 : Q₁ ≤ 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 : 2 * π * ((n : ℝ) * d) / Λ = 2 * π * (d : ℝ) * (S_param n Λ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [hS_sq]; field_simp
    have h202 : (202 / 199 : ℝ) ≤ 4 := by norm_num
    calc Q₁ ≤ (202 / 199 : ℝ) * (2 * π * ((n : ℝ) * d) / Λ) := hQ₁_le_exact
      _ ≤ 4 * (2 * π * ((n : ℝ) * d) / Λ) := by gcongr
      _ = 8 * π * (d : ℝ) * (S_param n Λ) ^ 2 / (n : ℝ) ^ 2 := by rw [h1]; ring
      _ ≤ 8 * π * (d : ℝ) * ((C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2) / (n : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hQ₁_le_one : Q₁ ≤ 1 := hQ₁_le_8.trans hA2_2a
  have hQ₁_pow : Q₁ ^ ((d : ℝ) / 2) ≤ Q₁ := by
    have hd_half : (1 : ℝ) ≤ (d : ℝ) / 2 := by linarith
    calc Q₁ ^ ((d : ℝ) / 2) ≤ Q₁ ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge hQ₁_pos hQ₁_le_one hd_half
      _ = Q₁ := rpow_one Q₁
  have hM_term : (n : ℝ) * (M_ε / V) * Q₁ ^ ((d : ℝ) / 2) ≤ 1 / 10 := by
    calc (n : ℝ) * (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)
        ≤ (n : ℝ) * (M_ε / V) * Q₁ := by gcongr
      _ ≤ (n : ℝ) * (M_ε / V) *
            (8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by gcongr
      _ = 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε * (log (n : ℝ)) ^ 2 / (V * (n : ℝ)) := by
            field_simp
      _ ≤ 1 / 10 := hA2_2b
  have hdecay : (1 - α) ^ (1 + (n : ℝ) * d / 2) ≤ exp (-(1 / 4 : ℝ) * X) := by
    have h1 : 1 - α ≤ exp (-α) := by linarith [add_one_le_exp (-α)]
    have h2 := rpow_le_rpow h1α_pos.le h1 (by positivity : 0 ≤ 1 + (n : ℝ) * d / 2)
    rw [← exp_mul] at h2
    refine h2.trans (exp_le_exp.mpr ?_)
    have h3 : (-α) * (1 + (n : ℝ) * d / 2) = -α - (1 / 4 : ℝ) * X := by
      simp only [α]; field_simp; ring
    linarith
  have hpow_exp :
      (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)) ^ n
      ≤ exp ((10332 / 10000 : ℝ) * X + 1 / 10) := by
    have hbase : 1 + (((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2) ≤
        exp ((((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)) := by
      linarith [add_one_le_exp ((((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2))]
    have hp := pow_le_pow_left₀ (by positivity) hbase n
    rw [← exp_nat_mul] at hp
    refine hp.trans (exp_le_exp.mpr ?_)
    have hmul : (n : ℝ) * ((((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)) =
        (n : ℝ) * (((41 / 40 : ℝ) * κ) / V) * √Q₁ + (n : ℝ) * (M_ε / V) * Q₁ ^ ((d : ℝ) / 2) := by
      ring
    linarith
  have hRcl_scale : rieszCl (d : ℝ) V n 1 Λ₁ =
      (1 - α) ^ (1 + (n : ℝ) * d / 2) * rieszCl (d : ℝ) V n 1 Λ := by
    unfold rieszCl
    simp only [Λ₁]
    rw [mul_rpow h1α_pos.le hΛ.le]
    ring
  have hexp_comb : exp (-(1 / 4 : ℝ) * X) * exp ((10332 / 10000 : ℝ) * X + 1 / 10) ≤
      exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X) := by
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  calc T.Rm n 1 Λ₁
      ≤ rieszCl (d : ℝ) V n 1 Λ₁ *
          (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)) ^ n := hmub
    _ = rieszCl (d : ℝ) V n 1 Λ *
          ((1 - α) ^ (1 + (n : ℝ) * d / 2) *
            (1 + (((41 / 40 : ℝ) * κ) / V) * √Q₁ + (M_ε / V) * Q₁ ^ ((d : ℝ) / 2)) ^ n) := by
          rw [hRcl_scale]; ring
    _ ≤ rieszCl (d : ℝ) V n 1 Λ *
          (exp (-(1 / 4 : ℝ) * X) * exp ((10332 / 10000 : ℝ) * X + 1 / 10)) := by gcongr
    _ ≤ rieszCl (d : ℝ) V n 1 Λ * (exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X)) :=
          mul_le_mul_of_nonneg_left hexp_comb hRcl.le
    _ = exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ := by ring

/-- Per-term lower bound inside the Regime A2 truncated binomial sum (`j ≤ J ≤ n / 100`). -/
theorem regime_A2_lower_term {d n J j : ℕ} {V κ U_ε Λ : ℝ}
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hU : 0 ≤ U_ε) (hΛ : 0 < Λ)
    (hJn : J ≤ n) (hjJ : j ≤ J) (hJ_le : (J : ℝ) ≤ (n : ℝ) / 100)
    (hJU_le : (J : ℝ) * U_ε / Λ ≤ 1 / 2)
    (hshift_half : (1 / 2 : ℝ) ≤ (1 - (J : ℝ) * U_ε / Λ) ^ (1 + (n : ℝ) * d / 2)) :
    let z := ((39 / 40 : ℝ) * κ / V) * √(2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ)
    ((1 / 2 : ℝ) * rieszCl (d : ℝ) V n 1 Λ) * ((n.choose j : ℝ) * z ^ j) ≤
      (n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j * L 1 ((n : ℝ) * d - j) *
        posPart (Λ - (j : ℝ) * U_ε) ^ (1 + ((n : ℝ) * d - j) / 2) := by
  intro z
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hjn : j ≤ n := le_trans hjJ hJn
  have hjJ_r : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
  have hjD : (j : ℝ) ≤ (n : ℝ) * d := by
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    nlinarith
  have hL1 : 0 < L 1 ((n : ℝ) * d) := L_pos zero_le_one (by positivity)
  have hjU_le : (j : ℝ) * U_ε / Λ ≤ (J : ℝ) * U_ε / Λ := by gcongr
  have hpos_j : 0 < 1 - (j : ℝ) * U_ε / Λ := by linarith
  have hΛj_eq : posPart (Λ - (j : ℝ) * U_ε) = Λ * (1 - (j : ℝ) * U_ε / Λ) := by
    have h1 : Λ - (j : ℝ) * U_ε = Λ * (1 - (j : ℝ) * U_ε / Λ) := by field_simp
    rw [h1, posPart_eq_self (mul_pos hΛ hpos_j).le]
  have hshift_j : (1 / 2 : ℝ) * Λ ^ (1 + ((n : ℝ) * d - j) / 2) ≤
      posPart (Λ - (j : ℝ) * U_ε) ^ (1 + ((n : ℝ) * d - j) / 2) := by
    rw [hΛj_eq, mul_rpow hΛ.le hpos_j.le, mul_comm (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hΛ.le _)
    have hbase_le : 1 - (J : ℝ) * U_ε / Λ ≤ 1 - (j : ℝ) * U_ε / Λ := by linarith
    have hbase_le1 : 1 - (j : ℝ) * U_ε / Λ ≤ 1 := by
      have : 0 ≤ (j : ℝ) * U_ε / Λ := by positivity
      linarith
    have hexp_le : 1 + ((n : ℝ) * d - j) / 2 ≤ 1 + (n : ℝ) * d / 2 := by
      have : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith
    calc (1 / 2 : ℝ) ≤ (1 - (J : ℝ) * U_ε / Λ) ^ (1 + (n : ℝ) * d / 2) := hshift_half
      _ ≤ (1 - (j : ℝ) * U_ε / Λ) ^ (1 + (n : ℝ) * d / 2) :=
          rpow_le_rpow (by linarith) hbase_le (by positivity)
      _ ≤ (1 - (j : ℝ) * U_ε / Λ) ^ (1 + ((n : ℝ) * d - j) / 2) :=
          rpow_le_rpow_of_exponent_ge hpos_j hbase_le1 hexp_le
  have hLlo := le_L_div_L (γ := 1) (D := (n : ℝ) * d) (k := (j : ℝ))
    zero_lt_one (by positivity) hjD
  rw [le_div_iff₀ hL1] at hLlo
  have hj_n100 : (j : ℝ) ≤ (n : ℝ) / 100 := hjJ_r.trans hJ_le
  have hdim_199 : (199 / 200 : ℝ) * ((n : ℝ) * d) ≤ (n : ℝ) * d - j + 2 * 1 := by
    have h1 : (n : ℝ) / 100 ≤ (1 / 200 : ℝ) * ((n : ℝ) * d) := by
      calc (n : ℝ) / 100 = (1 / 200 : ℝ) * ((n : ℝ) * 2) := by ring
        _ ≤ (1 / 200 : ℝ) * ((n : ℝ) * d) := by gcongr
    linarith
  have hL_z : (2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d))) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d) ≤
      L 1 ((n : ℝ) * d - j) := by
    refine le_trans ?_ hLlo
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hdim_199 (by positivity))
        (by positivity)) hL1.le
  have hΛsplit : Λ ^ (1 + ((n : ℝ) * d - j) / 2) =
      Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2) := by
    rw [← rpow_sub hΛ]; congr 1; ring
  have hzj : z ^ j = ((39 / 40 : ℝ) * κ / V) ^ j *
      ((2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d))) ^ ((j : ℝ) / 2) / Λ ^ ((j : ℝ) / 2)) := by
    change (((39 / 40 : ℝ) * κ / V) * √(2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ)) ^ j = _
    rw [mul_pow, sqrt_eq_rpow,
      ← rpow_natCast ((2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ) ^ (1 / 2 : ℝ)) j,
      ← rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) / 2 by ring,
      div_rpow (by positivity) hΛ.le]
  have hVpow : V ^ n * ((39 / 40 : ℝ) * κ / V) ^ j = V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j := by
    rw [div_pow]
    have hVn : V ^ n = V ^ (n - j) * V ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [hVn]
    have hVj : V ^ j ≠ 0 := (pow_pos hV j).ne'
    field_simp
  unfold rieszCl
  rw [hzj]
  have hc1 : 0 ≤ (n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j := by positivity
  have hc2 : 0 ≤ (1 / 2 : ℝ) * Λ ^ (1 + ((n : ℝ) * d - j) / 2) := by positivity
  calc ((1 / 2 : ℝ) * (L 1 ((n : ℝ) * d) * V ^ n * Λ ^ (1 + (n : ℝ) * d / 2))) *
        ((n.choose j : ℝ) * (((39 / 40 : ℝ) * κ / V) ^ j *
          ((2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d))) ^ ((j : ℝ) / 2) / Λ ^ ((j : ℝ) / 2))))
      = ((n.choose j : ℝ) * (V ^ n * ((39 / 40 : ℝ) * κ / V) ^ j)) *
          ((2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d))) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d)) *
          ((1 / 2 : ℝ) * (Λ ^ (1 + (n : ℝ) * d / 2) / Λ ^ ((j : ℝ) / 2))) := by ring
    _ = ((n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j) *
          ((2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d))) ^ ((j : ℝ) / 2) * L 1 ((n : ℝ) * d)) *
          ((1 / 2 : ℝ) * Λ ^ (1 + ((n : ℝ) * d - j) / 2)) := by rw [hVpow, ← hΛsplit]; ring
    _ ≤ ((n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j) *
          L 1 ((n : ℝ) * d - j) *
          posPart (Λ - (j : ℝ) * U_ε) ^ (1 + ((n : ℝ) * d - j) / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hL_z hc1) hshift_j hc2 ?_
          have := (L_pos zero_le_one (by linarith : 0 ≤ (n : ℝ) * d - j)).le
          positivity
    _ = _ := by ring

/-- Regime A2 lower bound at `Λ` (using the explicit `1` bound in `hA2_4`):
`(1/4) * exp(0.96 X) * R_1^{cl}(Ω^n; Λ) ≤ R_1(Ω^n; Λ)`. -/
theorem regime_A2_lower {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hU : 0 ≤ U_ε)
    {n : ℕ} (hn200 : 200 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hS_hi : S_param n Λ ≤ C_L d V c_N * log (n : ℝ))
    (hA2_3 : (1 + (n : ℝ) * (d : ℝ) / 2) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
      (100 * (n : ℝ) ^ 2) ≤ 1 / 2)
    (hA2_4 : 200 * kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    let X := kappaStar d V κ * S_param n Λ
    (1 / 4 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ ≤ T.Rm n 1 Λ := by
  intro X
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hks : 0 < kappaStar d V κ := kappaStar_pos hd hV hκ
  have hL1 : 0 < L 1 ((n : ℝ) * d) := L_pos zero_le_one (by positivity)
  have hRcl : 0 < rieszCl (d : ℝ) V n 1 Λ := by unfold rieszCl; positivity
  have hS_pos : 0 < S_param n Λ := S_param_pos hn1 hΛ
  have hXpos : 0 < X := mul_pos hks hS_pos
  have hS_sq : (S_param n Λ) ^ 2 = (n : ℝ) ^ 3 / Λ := S_param_sq hΛ
  have hS_sq_le : (S_param n Λ) ^ 2 ≤ (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hS_pos.le hS_hi 2
    rwa [mul_pow] at h1
  set J : ℕ := n / 100
  have hJ1 : 1 ≤ J := by omega
  have hJn : J ≤ n := by omega
  have hJ_le : (J : ℝ) ≤ (n : ℝ) / 100 := by
    have : 100 * J ≤ n := by omega
    have : 100 * (J : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hJ_ge : (n : ℝ) / 200 ≤ (J : ℝ) := by
    have : n ≤ 200 * J := by omega
    have : (n : ℝ) ≤ 200 * (J : ℝ) := by exact_mod_cast this
    linarith
  have hshift_prod : (1 + (n : ℝ) * d / 2) * ((J : ℝ) * U_ε / Λ) ≤ 1 / 2 := by
    have h1 : (J : ℝ) * U_ε / Λ ≤ ((n : ℝ) / 100) * U_ε / Λ := by gcongr
    have h2 : ((n : ℝ) / 100) * U_ε / Λ = U_ε * (S_param n Λ) ^ 2 / (100 * (n : ℝ) ^ 2) := by
      rw [hS_sq]; field_simp
    calc (1 + (n : ℝ) * d / 2) * ((J : ℝ) * U_ε / Λ)
        ≤ (1 + (n : ℝ) * d / 2) * (U_ε * (S_param n Λ) ^ 2 / (100 * (n : ℝ) ^ 2)) := by
            rw [← h2]; gcongr
      _ ≤ (1 + (n : ℝ) * d / 2) *
            (U_ε * ((C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2) / (100 * (n : ℝ) ^ 2)) := by gcongr
      _ = (1 + (n : ℝ) * d / 2) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
            (100 * (n : ℝ) ^ 2) := by ring
      _ ≤ 1 / 2 := hA2_3
  have hnd0 : 0 ≤ (n : ℝ) * d := by positivity
  have hJU_le : (J : ℝ) * U_ε / Λ ≤ 1 / 2 := by
    have h1p : (1 : ℝ) ≤ 1 + (n : ℝ) * d / 2 := by linarith
    have h0 : 0 ≤ (J : ℝ) * U_ε / Λ := by positivity
    have hmul : 1 * ((J : ℝ) * U_ε / Λ) ≤ (1 + (n : ℝ) * d / 2) * ((J : ℝ) * U_ε / Λ) :=
      mul_le_mul_of_nonneg_right h1p h0
    linarith
  have hshift_half : (1 / 2 : ℝ) ≤ (1 - (J : ℝ) * U_ε / Λ) ^ (1 + (n : ℝ) * d / 2) := by
    have hb := bernoulli_rpow_sub (x := (J : ℝ) * U_ε / Λ) (p := 1 + (n : ℝ) * d / 2)
      (by linarith) (by linarith)
    linarith
  set z : ℝ := ((39 / 40 : ℝ) * κ / V) * √(2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ)
  have hz0 : 0 ≤ z := by positivity
  have hz_eq : z = (39 / 40 : ℝ) * √(199 / 200 : ℝ) * (X / (n : ℝ)) := by
    change ((39 / 40 : ℝ) * κ / V) * √(2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ) = _
    simp only [X, kappaStar]
    rw [S_param_eq_mul_sqrt]
    have h1 : 2 * π * ((199 / 200 : ℝ) * ((n : ℝ) * d)) / Λ =
        (199 / 200 : ℝ) * ((2 * π * (d : ℝ)) * ((n : ℝ) / Λ)) := by ring
    rw [h1, sqrt_mul (by norm_num), sqrt_mul (by positivity)]
    field_simp
  have hsqrt_199_lo : (9725 / 10000 : ℝ) ≤ (39 / 40 : ℝ) * √(199 / 200 : ℝ) := by
    have h1 : (9725 / 10000 : ℝ) * (40 / 39) ≤ √(199 / 200 : ℝ) := by
      rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hsqrt_199_hi : (39 / 40 : ℝ) * √(199 / 200 : ℝ) ≤ 1 := by
    have h1 : √(199 / 200 : ℝ) ≤ 1 := by
      rw [sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hz_lo : (9725 / 10000 : ℝ) * (X / (n : ℝ)) ≤ z := by
    rw [hz_eq]; exact mul_le_mul_of_nonneg_right hsqrt_199_lo (by positivity)
  have hz_hi : z ≤ X / (n : ℝ) := by
    rw [hz_eq]
    calc (39 / 40 : ℝ) * √(199 / 200 : ℝ) * (X / (n : ℝ))
        ≤ 1 * (X / (n : ℝ)) := mul_le_mul_of_nonneg_right hsqrt_199_hi (by positivity)
      _ = X / (n : ℝ) := one_mul _
  have hX_div_n : 200 * X / (n : ℝ) ≤ 1 / 2 := by
    calc 200 * X / (n : ℝ)
        = 200 * kappaStar d V κ * S_param n Λ / (n : ℝ) := by simp only [X]; ring
      _ ≤ 200 * kappaStar d V κ * (C_L d V c_N * log (n : ℝ)) / (n : ℝ) := by gcongr
      _ = 200 * kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (n : ℝ) := by ring
      _ ≤ 1 / 2 := hA2_4
  have htail_le : (n : ℝ) * z / (J : ℝ) ≤ 1 / 2 := by
    have hnz : (n : ℝ) * z ≤ X := by
      have := mul_le_mul_of_nonneg_left hz_hi hn0.le
      rwa [mul_div_cancel₀ _ hn0.ne'] at this
    calc (n : ℝ) * z / (J : ℝ) ≤ X / ((n : ℝ) / 200) :=
            div_le_div₀ hXpos.le hnz (by positivity) hJ_ge
      _ = 200 * X / (n : ℝ) := by field_simp
      _ ≤ 1 / 2 := hX_div_n
  have hz_small : z ≤ 1 / 400 := by
    have h1 : X / (n : ℝ) ≤ 1 / 400 := by
      have h2 := hX_div_n
      rw [mul_div_assoc] at h2
      linarith
    exact hz_hi.trans h1
  have heps := eps_binomial_lower T hd hV.le hκ.le hU n (g := 1) le_rfl hΛ.le
  have hsub : range (J + 1) ⊆ range (n + 1) := by
    intro j hj; rw [mem_range] at hj ⊢; omega
  have htrunc : ∑ j ∈ range (J + 1),
      (n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j * L 1 ((n : ℝ) * d - j) *
        posPart (Λ - (j : ℝ) * U_ε) ^ (1 + ((n : ℝ) * d - j) / 2) ≤ T.Rm n 1 Λ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_) heps
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdim : 0 ≤ (n : ℝ) * d - j := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      nlinarith
    have := (L_pos zero_le_one hdim).le
    have := posPart_nonneg (Λ - (j : ℝ) * U_ε)
    positivity
  have hpow_z : exp ((24 / 25 : ℝ) * X) ≤ (1 + z) ^ n := by
    have h1 := exp_sub_sq_le_one_add hz0
    have h2 := pow_le_pow_left₀ (exp_pos _).le h1 n
    rw [← exp_nat_mul] at h2
    refine le_trans (exp_le_exp.mpr ?_) h2
    have hnz : (9725 / 10000 : ℝ) * X ≤ (n : ℝ) * z := by
      have := mul_le_mul_of_nonneg_left hz_lo hn0.le
      have hsimp : (n : ℝ) * ((9725 / 10000 : ℝ) * (X / (n : ℝ))) = (9725 / 10000 : ℝ) * X := by
        field_simp
      linarith
    have hfac : (n : ℝ) * (z - z ^ 2) = (n : ℝ) * z * (1 - z) := by ring
    rw [hfac]
    have h1z : (399 / 400 : ℝ) ≤ 1 - z := by linarith
    calc (24 / 25 : ℝ) * X
        ≤ ((9725 / 10000 : ℝ) * X) * (399 / 400 : ℝ) := by linarith
      _ ≤ ((n : ℝ) * z) * (1 - z) :=
          mul_le_mul hnz h1z (by norm_num) (by positivity)
  have hmb := markov_binomial_lower n hJ1 hz0
  have htail_half : (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * z / (J : ℝ) := by linarith
  calc (1 / 4 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ
      = ((1 / 2 : ℝ) * rieszCl (d : ℝ) V n 1 Λ) * (exp ((24 / 25 : ℝ) * X) * (1 / 2 : ℝ)) := by
          ring
    _ ≤ ((1 / 2 : ℝ) * rieszCl (d : ℝ) V n 1 Λ) *
          ((1 + z) ^ n * (1 - (n : ℝ) * z / (J : ℝ))) := by gcongr
    _ ≤ ((1 / 2 : ℝ) * rieszCl (d : ℝ) V n 1 Λ) *
          ∑ j ∈ range (J + 1), (n.choose j : ℝ) * z ^ j :=
        mul_le_mul_of_nonneg_left hmb (by positivity)
    _ = ∑ j ∈ range (J + 1),
          ((1 / 2 : ℝ) * rieszCl (d : ℝ) V n 1 Λ) * ((n.choose j : ℝ) * z ^ j) := by
        rw [mul_sum]
    _ ≤ ∑ j ∈ range (J + 1),
          (n.choose j : ℝ) * V ^ (n - j) * ((39 / 40 : ℝ) * κ) ^ j * L 1 ((n : ℝ) * d - j) *
            posPart (Λ - (j : ℝ) * U_ε) ^ (1 + ((n : ℝ) * d - j) / 2) :=
        sum_le_sum fun j hj =>
          regime_A2_lower_term hd hV hκ hU hΛ hJn (Nat.lt_succ_iff.mp (mem_range.mp hj))
            hJ_le hJU_le hshift_half
    _ ≤ T.Rm n 1 Λ := htrunc

/-- **Regime A2**: Across the critical window `S_0 ≤ S ≤ C_L * log n` (so `X = κ_* S ≥ 40`),
under the five explicit threshold conditions (including the tail bullet `hA2_4`),
two-point Markov with step `α = X / (2 n d)` yields strict
Neumann Polya: `W(Ω^n; Λ) < N_N(Ω^n; Λ)`. -/
theorem regime_A2 {d : ℕ} {V κ c_N M_ε U_ε C : ℝ}
    (T : NeumannTensorData d V κ c_N M_ε U_ε C)
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hcN : 0 < c_N) (hM : 0 ≤ M_ε) (hU : 0 ≤ U_ε)
    {n : ℕ} (hn200 : 200 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hS_lo : S_0 d V κ ≤ S_param n Λ)
    (hS_hi : S_param n Λ ≤ C_L d V c_N * log (n : ℝ))
    (hA2_1 : kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * (d : ℝ)) ≤ 1 / 200)
    (hA2_2a : 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ 1)
    (hA2_2b : 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε * (log (n : ℝ)) ^ 2 / (V * (n : ℝ)) ≤ 1 / 10)
    (hA2_3 : (1 + (n : ℝ) * (d : ℝ) / 2) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
      (100 * (n : ℝ) ^ 2) ≤ 1 / 2)
    (hA2_4 : 200 * kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (n : ℝ) ≤ 1 / 2) :
    weyl (d : ℝ) V n Λ < T.N n Λ := by
  have hn1 : 1 ≤ n := by omega
  have hn200_r : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hks : 0 < kappaStar d V κ := kappaStar_pos hd hV hκ
  have hnd400 : (400 : ℝ) ≤ (n : ℝ) * d := by nlinarith
  have hRcl : 0 < rieszCl (d : ℝ) V n 1 Λ := by
    unfold rieszCl; have := L_pos zero_le_one (by positivity : 0 ≤ (n : ℝ) * d); positivity
  have hWpos : 0 < weyl (d : ℝ) V n Λ := weyl_pos hd0.le hV n hΛ
  set X : ℝ := kappaStar d V κ * S_param n Λ
  set α : ℝ := (X / 2) / ((n : ℝ) * d)
  set Λ₁ : ℝ := (1 - α) * Λ
  have hX40 : 40 ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left hS_lo hks.le
    have h2 : kappaStar d V κ * S_0 d V κ = 40 := by unfold S_0; field_simp
    linarith
  have hXpos : 0 < X := by linarith
  have hα_pos : 0 < α := by simp only [α]; positivity
  have hα_le : α ≤ 1 / 200 := by
    have h1 : α = kappaStar d V κ * S_param n Λ / (2 * (n : ℝ) * d) := by
      simp only [α, X]; ring
    rw [h1]
    calc kappaStar d V κ * S_param n Λ / (2 * (n : ℝ) * d)
        ≤ kappaStar d V κ * (C_L d V c_N * log (n : ℝ)) / (2 * (n : ℝ) * d) := by gcongr
      _ = kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * d) := by ring
      _ ≤ 1 / 200 := hA2_1
  have hΛ₁_pos : 0 < Λ₁ := mul_pos (by linarith) hΛ
  have hΛ₁_lt : Λ₁ < Λ := by simp only [Λ₁]; nlinarith
  have hR1_hi := regime_A2_upper T hd hV hκ hcN hM hn200 hΛ hS_hi hA2_1 hA2_2a hA2_2b
  have hR1_lo := regime_A2_lower T hd hV hκ hU hn200 hΛ hS_hi hA2_3 hA2_4
  have hdiff : (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ ≤
      T.Rm n 1 Λ - T.Rm n 1 Λ₁ := by
    have hup := regimeA2_upper_le_half_lower hX40
    have hup_R : exp (1 / 10 : ℝ) * exp ((4 / 5 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ ≤
        (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ :=
      mul_le_mul_of_nonneg_right hup hRcl.le
    linarith
  have hmarkov := T.markov_two n Λ₁ Λ hΛ₁_pos.le hΛ₁_lt
  have hΛdiff : Λ - Λ₁ = α * Λ := by simp only [Λ₁]; ring
  have hΛdiff_pos : 0 < Λ - Λ₁ := by linarith
  have hRcl_eq := rieszCl_one_eq (d := (d : ℝ)) (V := V) (n := n) hd0.le hΛ
  have hnd_rat : (1 / 2 : ℝ) ≤ (n : ℝ) * d / ((n : ℝ) * d + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hcoeff : (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ / (Λ - Λ₁) =
      (exp ((24 / 25 : ℝ) * X) / (2 * X)) * ((n : ℝ) * d / ((n : ℝ) * d + 2)) *
        weyl (d : ℝ) V n Λ := by
    rw [hΛdiff, hRcl_eq]
    have hαeq : α = X / (2 * ((n : ℝ) * d)) := by simp only [α]; ring
    rw [hαeq]
    have hnd2_ne : (n : ℝ) * d + 2 ≠ 0 := by positivity
    field_simp
    norm_num
  have hgt1 : 1 < exp ((24 / 25 : ℝ) * X) / (4 * X) :=
    (one_lt_div (by positivity)).mpr (four_mul_lt_exp_096 hX40)
  calc weyl (d : ℝ) V n Λ
      = 1 * weyl (d : ℝ) V n Λ := (one_mul _).symm
    _ < (exp ((24 / 25 : ℝ) * X) / (4 * X)) * weyl (d : ℝ) V n Λ :=
        mul_lt_mul_of_pos_right hgt1 hWpos
    _ = (exp ((24 / 25 : ℝ) * X) / (2 * X)) * (1 / 2 : ℝ) * weyl (d : ℝ) V n Λ := by ring
    _ ≤ (exp ((24 / 25 : ℝ) * X) / (2 * X)) * ((n : ℝ) * d / ((n : ℝ) * d + 2)) *
          weyl (d : ℝ) V n Λ := by gcongr
    _ = (1 / 8 : ℝ) * exp ((24 / 25 : ℝ) * X) * rieszCl (d : ℝ) V n 1 Λ / (Λ - Λ₁) := hcoeff.symm
    _ ≤ (T.Rm n 1 Λ - T.Rm n 1 Λ₁) / (Λ - Λ₁) := div_le_div_of_nonneg_right hdiff hΛdiff_pos.le
    _ ≤ T.N n Λ := hmarkov

/-- Existential threshold `n_A2` ensuring all five Regime A2 conditions hold for every `n ≥ n_A2`. -/
theorem exists_n_regimeA2 {d : ℕ} {V κ c_N M_ε U_ε : ℝ}
    (hd : 2 ≤ d) (hV : 0 < V) (hκ : 0 < κ) (hcN : 0 < c_N) (hM : 0 ≤ M_ε) (hU : 0 ≤ U_ε) :
    ∃ n_A2 : ℕ, 200 ≤ n_A2 ∧ ∀ n : ℕ, n_A2 ≤ n →
      kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * (d : ℝ)) ≤ 1 / 200 ∧
      8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ 1 ∧
      8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε * (log (n : ℝ)) ^ 2 / (V * (n : ℝ)) ≤ 1 / 10 ∧
      (1 + (n : ℝ) * (d : ℝ) / 2) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
        (100 * (n : ℝ) ^ 2) ≤ 1 / 2 ∧
      200 * kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hks : 0 < kappaStar d V κ := kappaStar_pos hd hV hκ
  have hCL : 0 < C_L d V c_N := C_L_pos hd hV hcN
  -- Choose `B` large enough that `1 / √n ≤ 1 / B` implies all five bounds
  set B₁ : ℝ := 400 * kappaStar d V κ * C_L d V c_N / (d : ℝ)
  set B₂ : ℝ := 128 * π * (d : ℝ) * (C_L d V c_N) ^ 2
  set B₃ : ℝ := 1280 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε / V
  set B₄ : ℝ := 32 * (d : ℝ) * U_ε * (C_L d V c_N) ^ 2
  set B₅ : ℝ := 1600 * kappaStar d V κ * C_L d V c_N
  set B : ℝ := max (max B₁ B₂) (max B₃ (max B₄ B₅))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (B ^ 2)
  refine ⟨max 200 N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn200 : 200 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
  have hB_le : B ≤ √(n : ℝ) := by
    have h1 : B ^ 2 ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast hnN₀)
    have hB0 : 0 ≤ B := le_trans (by positivity : 0 ≤ B₁)
      (le_trans (le_max_left _ _) (le_max_left _ _))
    exact (le_sqrt hB0 hn0.le).mpr h1
  have hB1 : B₁ ≤ √(n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB_le
  have hB2 : B₂ ≤ √(n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB_le
  have hB3 : B₃ ≤ √(n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_le
  have hB4 : B₄ ≤ √(n : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hB_le
  have hB5 : B₅ ≤ √(n : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hB_le
  have hlog1 := log_div_le hn1_r
  have hlog2 := log_sq_div_le hn1_r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Condition 1
    calc kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (2 * (n : ℝ) * (d : ℝ))
        = (kappaStar d V κ * C_L d V c_N / (2 * (d : ℝ))) * (log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ (kappaStar d V κ * C_L d V c_N / (2 * (d : ℝ))) * (4 / √(n : ℝ)) := by gcongr
      _ = (B₁ / √(n : ℝ)) * (1 / 200) := by simp only [B₁]; field_simp; ring
      _ ≤ 1 * (1 / 200) := by gcongr; exact (div_le_one hsn).mpr hB1
      _ = 1 / 200 := one_mul _
  · -- Condition 2a
    calc 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
        = (8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 / (n : ℝ)) * ((log (n : ℝ)) ^ 2 / (n : ℝ)) := by
            ring
      _ ≤ (8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 / 1) * (16 / √(n : ℝ)) := by gcongr
      _ = B₂ / √(n : ℝ) := by simp only [B₂]; ring
      _ ≤ 1 := (div_le_one hsn).mpr hB2
  · -- Condition 2b
    calc 8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε * (log (n : ℝ)) ^ 2 / (V * (n : ℝ))
        = (8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε / V) * ((log (n : ℝ)) ^ 2 / (n : ℝ)) := by
            ring
      _ ≤ (8 * π * (d : ℝ) * (C_L d V c_N) ^ 2 * M_ε / V) * (16 / √(n : ℝ)) := by gcongr
      _ = (B₃ / √(n : ℝ)) * (1 / 10) := by simp only [B₃]; field_simp; ring
      _ ≤ 1 * (1 / 10) := by gcongr; exact (div_le_one hsn).mpr hB3
      _ = 1 / 10 := one_mul _
  · -- Condition 3
    have hnd1 : 1 + (n : ℝ) * (d : ℝ) / 2 ≤ (n : ℝ) * (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    calc (1 + (n : ℝ) * (d : ℝ) / 2) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
          (100 * (n : ℝ) ^ 2)
        ≤ ((n : ℝ) * (d : ℝ)) * U_ε * (C_L d V c_N) ^ 2 * (log (n : ℝ)) ^ 2 /
            (100 * (n : ℝ) ^ 2) := by gcongr
      _ = ((d : ℝ) * U_ε * (C_L d V c_N) ^ 2 / 100) * ((log (n : ℝ)) ^ 2 / (n : ℝ)) := by
            field_simp
      _ ≤ ((d : ℝ) * U_ε * (C_L d V c_N) ^ 2 / 100) * (16 / √(n : ℝ)) := by gcongr
      _ = (B₄ / √(n : ℝ)) * (1 / 200) := by simp only [B₄]; field_simp; ring
      _ ≤ 1 * (1 / 200) := by gcongr; exact (div_le_one hsn).mpr hB4
      _ ≤ 1 / 2 := by norm_num
  · -- Condition 4 (explicit tail bound)
    calc 200 * kappaStar d V κ * C_L d V c_N * log (n : ℝ) / (n : ℝ)
        = (200 * kappaStar d V κ * C_L d V c_N) * (log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ (200 * kappaStar d V κ * C_L d V c_N) * (4 / √(n : ℝ)) := by gcongr
      _ = (B₅ / √(n : ℝ)) * (1 / 2) := by simp only [B₅]; field_simp; ring
      _ ≤ 1 * (1 / 2) := by gcongr; exact (div_le_one hsn).mpr hB5
      _ = 1 / 2 := one_mul _

end NeumannTensorPowerPolya
