module

public import NeumannTensorPowerPolya.MainTheorem

/-!
# Axiom Audit for Neumann Tensor-Power Polya

Verifies that across all 79 public theorem declarations in all five proof modules,
each theorem uses exactly the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

-- WeylConstants.lean (28 public theorems)
#print axioms NeumannTensorPowerPolya.posPart_nonneg
#print axioms NeumannTensorPowerPolya.posPart_eq_self
#print axioms NeumannTensorPowerPolya.posPart_eq_zero
#print axioms NeumannTensorPowerPolya.posPart_mono
#print axioms NeumannTensorPowerPolya.posPart_sub_posPart
#print axioms NeumannTensorPowerPolya.L_pos
#print axioms NeumannTensorPowerPolya.L_zero_right
#print axioms NeumannTensorPowerPolya.L_mul
#print axioms NeumannTensorPowerPolya.L_one_eq_L_zero_div
#print axioms NeumannTensorPowerPolya.L_ratio_one_zero
#print axioms NeumannTensorPowerPolya.rieszCl_one_eq
#print axioms NeumannTensorPowerPolya.L_regimeB_main
#print axioms NeumannTensorPowerPolya.L_regimeB_j1
#print axioms NeumannTensorPowerPolya.L_regimeB_rem
#print axioms NeumannTensorPowerPolya.L_mixed_product
#print axioms NeumannTensorPowerPolya.weyl_nonneg
#print axioms NeumannTensorPowerPolya.weyl_pos
#print axioms NeumannTensorPowerPolya.boundaryUnit_pos
#print axioms NeumannTensorPowerPolya.Gamma_div_Gamma_le
#print axioms NeumannTensorPowerPolya.le_Gamma_div_Gamma
#print axioms NeumannTensorPowerPolya.L_div_L_eq
#print axioms NeumannTensorPowerPolya.L_div_L_le
#print axioms NeumannTensorPowerPolya.le_L_div_L
#print axioms NeumannTensorPowerPolya.sqrt_half_L_one_div_L_half_le
#print axioms NeumannTensorPowerPolya.real_beta_integral_scaled
#print axioms NeumannTensorPowerPolya.beta_kernel_integrable_right
#print axioms NeumannTensorPowerPolya.beta_kernel_integrable
#print axioms NeumannTensorPowerPolya.beta_integral_lifting

-- RieszConvolution.lean (20 public theorems)
#print axioms NeumannTensorPowerPolya.discreteRiesz_nonneg
#print axioms NeumannTensorPowerPolya.discrete_markov_one
#print axioms NeumannTensorPowerPolya.discrete_markov_two
#print axioms NeumannTensorPowerPolya.posPart_half_le_one
#print axioms NeumannTensorPowerPolya.discrete_riesz_half_le_riesz_one
#print axioms NeumannTensorPowerPolya.discrete_product_slice
#print axioms NeumannTensorPowerPolya.discrete_count_product_slice
#print axioms NeumannTensorPowerPolya.discrete_laptev_slice_strict
#print axioms NeumannTensorPowerPolya.lift_lower_two
#print axioms NeumannTensorPowerPolya.lift_upper_three
#print axioms NeumannTensorPowerPolya.sum_choose_add_shift
#print axioms NeumannTensorPowerPolya.binomial_lower_iter
#print axioms NeumannTensorPowerPolya.global_binomial_lower
#print axioms NeumannTensorPowerPolya.eps_binomial_lower
#print axioms NeumannTensorPowerPolya.trinomial_upper_iter
#print axioms NeumannTensorPowerPolya.trinomial_sum_eq
#print axioms NeumannTensorPowerPolya.master_upper_bound
#print axioms NeumannTensorPowerPolya.half_binomial_lower
#print axioms NeumannTensorPowerPolya.sum_mul_choose_pow
#print axioms NeumannTensorPowerPolya.markov_binomial_lower

-- RegimeA.lean (24 public theorems)
#print axioms NeumannTensorPowerPolya.kappaStar_pos
#print axioms NeumannTensorPowerPolya.cStar_pos
#print axioms NeumannTensorPowerPolya.C_L_pos
#print axioms NeumannTensorPowerPolya.S_0_pos
#print axioms NeumannTensorPowerPolya.A_thresh_pos
#print axioms NeumannTensorPowerPolya.S_param_pos
#print axioms NeumannTensorPowerPolya.S_param_eq_mul_sqrt
#print axioms NeumannTensorPowerPolya.S_param_sq
#print axioms NeumannTensorPowerPolya.S_param_le_iff
#print axioms NeumannTensorPowerPolya.exp_half_le_one_add
#print axioms NeumannTensorPowerPolya.exp_sub_sq_le_one_add
#print axioms NeumannTensorPowerPolya.bernoulli_rpow_sub
#print axioms NeumannTensorPowerPolya.sq_le_two_pow
#print axioms NeumannTensorPowerPolya.log_le_four_rpow_quarter
#print axioms NeumannTensorPowerPolya.log_sq_div_le
#print axioms NeumannTensorPowerPolya.log_div_le
#print axioms NeumannTensorPowerPolya.regimeA2_upper_le_half_lower
#print axioms NeumannTensorPowerPolya.four_mul_lt_exp_096
#print axioms NeumannTensorPowerPolya.regime_A1
#print axioms NeumannTensorPowerPolya.regime_A2_upper
#print axioms NeumannTensorPowerPolya.regime_A2_lower_term
#print axioms NeumannTensorPowerPolya.regime_A2_lower
#print axioms NeumannTensorPowerPolya.regime_A2
#print axioms NeumannTensorPowerPolya.exists_n_regimeA2

-- RegimeB.lean (5 public theorems)
#print axioms NeumannTensorPowerPolya.regime_B_main_lower
#print axioms NeumannTensorPowerPolya.regime_B_rem_ge3
#print axioms NeumannTensorPowerPolya.regime_B_rem_dim2
#print axioms NeumannTensorPowerPolya.regime_B_rem
#print axioms NeumannTensorPowerPolya.regime_B

-- MainTheorem.lean (2 public theorems)
#print axioms NeumannTensorPowerPolya.neumann_tensor_power_polya
#print axioms NeumannTensorPowerPolya.mixed_product_neumann_polya
