module

public import ChiGnpUnified
public import PalomarSolution

/-!
# Axiom and Signature Audit for `ChiGnpUnified` and `PalomarChiGnpUnified`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all 63 headline theorems across
the six core-engine modules of `ChiGnpUnified` together with all 36 Palomar-packaged twins
in `PalomarChiGnpUnified` (99 declarations total). Every single declaration must depend
strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero warnings.
-/

-- Module 1: Exact Binomial Cumulants & Krawtchouk--Walsh Square-Completion (`DoobCumulants`)
#check @ChiGnpUnified.doob_square_completion_general
#print axioms ChiGnpUnified.doob_square_completion_general
#check @ChiGnpUnified.doob_square_completion_exact
#print axioms ChiGnpUnified.doob_square_completion_exact
#check @ChiGnpUnified.doob_square_completion_canonical
#print axioms ChiGnpUnified.doob_square_completion_canonical
#check @ChiGnpUnified.binomPMF_sum_eq_one
#print axioms ChiGnpUnified.binomPMF_sum_eq_one
#check @ChiGnpUnified.binom_falling_moment
#print axioms ChiGnpUnified.binom_falling_moment
#check @ChiGnpUnified.binom_expect_Q_eq_zero
#print axioms ChiGnpUnified.binom_expect_Q_eq_zero
#check @ChiGnpUnified.binom_var_Q_exact
#print axioms ChiGnpUnified.binom_var_Q_exact
#check @ChiGnpUnified.binom_cov_Y_Q_eq_zero
#print axioms ChiGnpUnified.binom_cov_Y_Q_eq_zero
#check @ChiGnpUnified.binom_cov_Ysq_Q_exact
#print axioms ChiGnpUnified.binom_cov_Ysq_Q_exact
#check @ChiGnpUnified.binom_third_moment_Q_exact
#print axioms ChiGnpUnified.binom_third_moment_Q_exact

-- Module 2: Discrete Log-Concavity, Unimodal Fourier Analysis & L² Cluster Averages
#check @ChiGnpUnified.discrete_log_concavity_profile
#print axioms ChiGnpUnified.discrete_log_concavity_profile
#check @ChiGnpUnified.skewness_free_gaussian_tail
#print axioms ChiGnpUnified.skewness_free_gaussian_tail
#check @ChiGnpUnified.norm_one_sub_exp_I_mul
#print axioms ChiGnpUnified.norm_one_sub_exp_I_mul
#check @ChiGnpUnified.unimodal_summation_by_parts_charfn
#print axioms ChiGnpUnified.unimodal_summation_by_parts_charfn
#check @ChiGnpUnified.exp_quad_upper_on_interval
#print axioms ChiGnpUnified.exp_quad_upper_on_interval
#check @ChiGnpUnified.l2_budget_cluster_sum_bound
#print axioms ChiGnpUnified.l2_budget_cluster_sum_bound
#check @ChiGnpUnified.l2_budget_cluster_sum_le_one_add_four_q
#print axioms ChiGnpUnified.l2_budget_cluster_sum_le_one_add_four_q

-- Module 3: Sharp Phase-Transition Breakdown & Multi-Giant Cauchy–Schwarz Engines
#check @ChiGnpUnified.universal_second_moment_explosion_cauchy_schwarz
#print axioms ChiGnpUnified.universal_second_moment_explosion_cauchy_schwarz
#check @ChiGnpUnified.single_shared_class_cauchy_schwarz_explosion
#print axioms ChiGnpUnified.single_shared_class_cauchy_schwarz_explosion
#check @ChiGnpUnified.finCov_sq_le_var_mul_var
#print axioms ChiGnpUnified.finCov_sq_le_var_mul_var
#check @ChiGnpUnified.harris_fkg_covariance_variance_lower_bound
#print axioms ChiGnpUnified.harris_fkg_covariance_variance_lower_bound
#check @ChiGnpUnified.fkg_indicator_cov_lower_bound
#print axioms ChiGnpUnified.fkg_indicator_cov_lower_bound
#check @ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm_general
#print axioms ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm_general
#check @ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm_exact
#print axioms ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm_exact
#check @ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm
#print axioms ChiGnpUnified.subregion_IIB_cauchy_schwarz_amgm
#check @ChiGnpUnified.subregion_IIB_profile_cs_sum
#print axioms ChiGnpUnified.subregion_IIB_profile_cs_sum
#check @ChiGnpUnified.region_III_multigiant_cauchy_schwarz
#print axioms ChiGnpUnified.region_III_multigiant_cauchy_schwarz
#check @ChiGnpUnified.region_III_regime_G1_margin
#print axioms ChiGnpUnified.region_III_regime_G1_margin
#check @ChiGnpUnified.region_III_regime_G2_margin
#print axioms ChiGnpUnified.region_III_regime_G2_margin

-- Module 4: Zero-Stirling Equitable Step Bounds, Quiet Planting & Chebyshev LLN Sandwich
#check @ChiGnpUnified.equitableMonoPairs_drop_ge_s0
#print axioms ChiGnpUnified.equitableMonoPairs_drop_ge_s0
#check @ChiGnpUnified.zero_stirling_step_eq_ge_s0
#print axioms ChiGnpUnified.zero_stirling_step_eq_ge_s0
#check @ChiGnpUnified.equitableMonoPairs_drop_lt_s0
#print axioms ChiGnpUnified.equitableMonoPairs_drop_lt_s0
#check @ChiGnpUnified.zero_stirling_step_eq_lt_s0
#print axioms ChiGnpUnified.zero_stirling_step_eq_lt_s0
#check @ChiGnpUnified.quiet_planting_tv_le_half_sqrt_second_moment
#print axioms ChiGnpUnified.quiet_planting_tv_le_half_sqrt_second_moment
#check @ChiGnpUnified.pointwise_coloring_sandwich
#print axioms ChiGnpUnified.pointwise_coloring_sandwich
#check @ChiGnpUnified.chebyshev_ratio_lln
#print axioms ChiGnpUnified.chebyshev_ratio_lln
#check @ChiGnpUnified.sandwich_lln_transfer
#print axioms ChiGnpUnified.sandwich_lln_transfer

-- Module 5: Hypergeometric Tangent Envelopes & Zero-Leak `Equiv.Perm (Fin n)` Switching
#check @ChiGnpUnified.choose_sq_ge_choose_pred_mul_succ
#print axioms ChiGnpUnified.choose_sq_ge_choose_pred_mul_succ
#check @ChiGnpUnified.choose_sq_gt_choose_pred_mul_succ
#print axioms ChiGnpUnified.choose_sq_gt_choose_pred_mul_succ
#check @ChiGnpUnified.hypergeom_choose_log_concave
#print axioms ChiGnpUnified.hypergeom_choose_log_concave
#check @ChiGnpUnified.discrete_concave_tangent_envelope
#print axioms ChiGnpUnified.discrete_concave_tangent_envelope
#check @ChiGnpUnified.hypergeom_overlap_global_tangent_envelope
#print axioms ChiGnpUnified.hypergeom_overlap_global_tangent_envelope
#check @ChiGnpUnified.centered_bilinear_identity
#print axioms ChiGnpUnified.centered_bilinear_identity
#check @ChiGnpUnified.sum_perm_Q0_eq_zero
#print axioms ChiGnpUnified.sum_perm_Q0_eq_zero
#check @ChiGnpUnified.Q0_swap_diff_exact
#print axioms ChiGnpUnified.Q0_swap_diff_exact
#check @ChiGnpUnified.Q0_swap_lipschitz
#print axioms ChiGnpUnified.Q0_swap_lipschitz
#check @ChiGnpUnified.zero_leak_switching_double_count
#print axioms ChiGnpUnified.zero_leak_switching_double_count
#check @ChiGnpUnified.zero_leak_switching_card_ratio
#print axioms ChiGnpUnified.zero_leak_switching_card_ratio
#check @ChiGnpUnified.chebyshev_sum_antitone_monotone
#print axioms ChiGnpUnified.chebyshev_sum_antitone_monotone
#check @ChiGnpUnified.chebyshev_sum_antitone_exp
#print axioms ChiGnpUnified.chebyshev_sum_antitone_exp

-- Module 6: Krawtchouk--Walsh Zero-`C(b, 3)` Cumulants, Binomial Entropy & `N_{0.25}` Landscape
#check @ChiGnpUnified.binom_expect_Z3_Q_exact
#print axioms ChiGnpUnified.binom_expect_Z3_Q_exact
#check @ChiGnpUnified.binom_expect_Z4_Q_exact
#print axioms ChiGnpUnified.binom_expect_Z4_Q_exact
#check @ChiGnpUnified.binom_expect_Z_Q2_exact
#print axioms ChiGnpUnified.binom_expect_Z_Q2_exact
#check @ChiGnpUnified.choose_mul_pow_le_pow
#print axioms ChiGnpUnified.choose_mul_pow_le_pow
#check @ChiGnpUnified.factorial_lower_stirling_free
#print axioms ChiGnpUnified.factorial_lower_stirling_free
#check @ChiGnpUnified.multinomial_factorial_entropy_bound
#print axioms ChiGnpUnified.multinomial_factorial_entropy_bound
#check @ChiGnpUnified.discrete_factorial_g_inequality
#print axioms ChiGnpUnified.discrete_factorial_g_inequality
#check @ChiGnpUnified.alpha_G_secant_decoupling
#print axioms ChiGnpUnified.alpha_G_secant_decoupling
#check @ChiGnpUnified.discrete_factorial_alpha_G_bound
#print axioms ChiGnpUnified.discrete_factorial_alpha_G_bound
#check @ChiGnpUnified.optimal_matching_three_m_le_row_plus_col
#print axioms ChiGnpUnified.optimal_matching_three_m_le_row_plus_col
#check @ChiGnpUnified.subregion_IIA_coupled_bound
#print axioms ChiGnpUnified.subregion_IIA_coupled_bound
#check @ChiGnpUnified.bounded_sum_sq_le_extremal
#print axioms ChiGnpUnified.bounded_sum_sq_le_extremal
#check @ChiGnpUnified.subregion_IIB_N025_margin
#print axioms ChiGnpUnified.subregion_IIB_N025_margin

-- PalomarSolution Wrapper Verification (all 36 flagship declarations)
#check @PalomarChiGnpUnified.doob_square_completion_exact
#print axioms PalomarChiGnpUnified.doob_square_completion_exact
#check @PalomarChiGnpUnified.binom_expect_Q_eq_zero
#print axioms PalomarChiGnpUnified.binom_expect_Q_eq_zero
#check @PalomarChiGnpUnified.binom_var_Q_exact
#print axioms PalomarChiGnpUnified.binom_var_Q_exact
#check @PalomarChiGnpUnified.binom_cov_Y_Q_eq_zero
#print axioms PalomarChiGnpUnified.binom_cov_Y_Q_eq_zero
#check @PalomarChiGnpUnified.binom_cov_Ysq_Q_exact
#print axioms PalomarChiGnpUnified.binom_cov_Ysq_Q_exact
#check @PalomarChiGnpUnified.binom_third_moment_Q_exact
#print axioms PalomarChiGnpUnified.binom_third_moment_Q_exact
#check @PalomarChiGnpUnified.binom_expect_Z3_Q_exact
#print axioms PalomarChiGnpUnified.binom_expect_Z3_Q_exact
#check @PalomarChiGnpUnified.binom_expect_Z4_Q_exact
#print axioms PalomarChiGnpUnified.binom_expect_Z4_Q_exact
#check @PalomarChiGnpUnified.binom_expect_Z_Q2_exact
#print axioms PalomarChiGnpUnified.binom_expect_Z_Q2_exact
#check @PalomarChiGnpUnified.hypergeom_choose_log_concave
#print axioms PalomarChiGnpUnified.hypergeom_choose_log_concave
#check @PalomarChiGnpUnified.hypergeom_overlap_global_tangent_envelope
#print axioms PalomarChiGnpUnified.hypergeom_overlap_global_tangent_envelope
#check @PalomarChiGnpUnified.centered_bilinear_identity
#print axioms PalomarChiGnpUnified.centered_bilinear_identity
#check @PalomarChiGnpUnified.sum_perm_Q0_eq_zero
#print axioms PalomarChiGnpUnified.sum_perm_Q0_eq_zero
#check @PalomarChiGnpUnified.Q0_swap_diff_exact
#print axioms PalomarChiGnpUnified.Q0_swap_diff_exact
#check @PalomarChiGnpUnified.zero_leak_switching_double_count
#print axioms PalomarChiGnpUnified.zero_leak_switching_double_count
#check @PalomarChiGnpUnified.chebyshev_sum_antitone_monotone
#print axioms PalomarChiGnpUnified.chebyshev_sum_antitone_monotone
#check @PalomarChiGnpUnified.discrete_log_concavity_profile
#print axioms PalomarChiGnpUnified.discrete_log_concavity_profile
#check @PalomarChiGnpUnified.skewness_free_gaussian_tail
#print axioms PalomarChiGnpUnified.skewness_free_gaussian_tail
#check @PalomarChiGnpUnified.unimodal_summation_by_parts_charfn
#print axioms PalomarChiGnpUnified.unimodal_summation_by_parts_charfn
#check @PalomarChiGnpUnified.l2_budget_cluster_sum_bound
#print axioms PalomarChiGnpUnified.l2_budget_cluster_sum_bound
#check @PalomarChiGnpUnified.universal_second_moment_explosion_cauchy_schwarz
#print axioms PalomarChiGnpUnified.universal_second_moment_explosion_cauchy_schwarz
#check @PalomarChiGnpUnified.single_shared_class_cauchy_schwarz_explosion
#print axioms PalomarChiGnpUnified.single_shared_class_cauchy_schwarz_explosion
#check @PalomarChiGnpUnified.harris_fkg_covariance_variance_lower_bound
#print axioms PalomarChiGnpUnified.harris_fkg_covariance_variance_lower_bound
#check @PalomarChiGnpUnified.region_III_regime_G2_margin
#print axioms PalomarChiGnpUnified.region_III_regime_G2_margin
#check @PalomarChiGnpUnified.zero_stirling_step_eq_ge_s0
#print axioms PalomarChiGnpUnified.zero_stirling_step_eq_ge_s0
#check @PalomarChiGnpUnified.zero_stirling_step_eq_lt_s0
#print axioms PalomarChiGnpUnified.zero_stirling_step_eq_lt_s0
#check @PalomarChiGnpUnified.quiet_planting_tv_le_half_sqrt_second_moment
#print axioms PalomarChiGnpUnified.quiet_planting_tv_le_half_sqrt_second_moment
#check @PalomarChiGnpUnified.pointwise_coloring_sandwich
#print axioms PalomarChiGnpUnified.pointwise_coloring_sandwich
#check @PalomarChiGnpUnified.chebyshev_ratio_lln
#print axioms PalomarChiGnpUnified.chebyshev_ratio_lln
#check @PalomarChiGnpUnified.sandwich_lln_transfer
#print axioms PalomarChiGnpUnified.sandwich_lln_transfer
#check @PalomarChiGnpUnified.multinomial_factorial_entropy_bound
#print axioms PalomarChiGnpUnified.multinomial_factorial_entropy_bound
#check @PalomarChiGnpUnified.discrete_factorial_g_inequality
#print axioms PalomarChiGnpUnified.discrete_factorial_g_inequality
#check @PalomarChiGnpUnified.alpha_G_secant_decoupling
#print axioms PalomarChiGnpUnified.alpha_G_secant_decoupling
#check @PalomarChiGnpUnified.optimal_matching_three_m_le_row_plus_col
#print axioms PalomarChiGnpUnified.optimal_matching_three_m_le_row_plus_col
#check @PalomarChiGnpUnified.subregion_IIA_coupled_bound
#print axioms PalomarChiGnpUnified.subregion_IIA_coupled_bound
#check @PalomarChiGnpUnified.subregion_IIB_N025_margin
#print axioms PalomarChiGnpUnified.subregion_IIB_N025_margin
