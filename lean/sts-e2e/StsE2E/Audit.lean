module

import all StsE2E
import all StsE2E.AlternatingCycleAndGurvits
import all StsE2E.AsymptoticReduction
import all StsE2E.CoarseLevelRatio
import all StsE2E.ColoredSwitchCombinatorics
import all StsE2E.ColoredSwitchConcentration
import all StsE2E.ComplexZeroFreeCluster
import all StsE2E.ComplexZeroFreeMatching
import all StsE2E.CyclicPacking
import all StsE2E.Defs
import all StsE2E.DegreeBalance
import all StsE2E.DenseRatioAndTriangles
import all StsE2E.EntropyTwoEndAndTransfer
import all StsE2E.Enumeration
import all StsE2E.FiniteAssembly
import all StsE2E.GaussianTakagiAndCluster
import all StsE2E.InverseGammaSaddle
import all StsE2E.LevelLedger
import all StsE2E.LinearAlgebraAndReserveBijection
import all StsE2E.MatchingPolyAndTrace
import all StsE2E.MatrixFreedman
import all StsE2E.MatrixFreedmanPeeling
import all StsE2E.NativeCounts
import all StsE2E.OpenCliqueRepair
import all StsE2E.PackingMeans
import all StsE2E.PartitionCumulants
import all StsE2E.PermanentAndBregman
import all StsE2E.PinEndpoints
import all StsE2E.PinTail
import all StsE2E.RepairCount
import all StsE2E.ReserveChoice
import all StsE2E.ReserveDeficit
import all StsE2E.SharpPathRatio
import all StsE2E.SignedLinks
import all StsE2E.SinkhornAndMixing
import all StsE2E.SinkhornScaling
import all StsE2E.SparseCoarseRatio
import all StsE2E.SparseCoarseRatioAssembly
import all StsE2E.SparseCoarseRatioClose
import all StsE2E.SparseCoarseRatioMain
import all StsE2E.SparseFluctuations
import all StsE2E.SparseForward
import all StsE2E.SparseLevelRatio
import all StsE2E.SparseTail
import all StsE2E.StirlingLedger
import all StsE2E.WeightedDeletion
import all PalomarSolution
import Lean.Util.CollectAxioms

/-!
# Kernel Axiom Audit for `StsE2E`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Print selected dependencies for inspection, then enforce the standard allowlist
on every visible declaration from the library and the solution. Hypotheses
in theorem types, including SectionEstimates, remain hypotheses.
-/

-- Module 1: StsE2E.Defs (8)
#print axioms StsE2E.isSTS_block_card
#print axioms StsE2E.isPartialSTS_unique_block
#print axioms StsE2E.isSTS_existsUnique_block
#print axioms StsE2E.leaveGraph_eq_bot_of_isSTS
#print axioms StsE2E.linkMatching_degree_self
#print axioms StsE2E.linkMatching_unique_neighbor
#print axioms StsE2E.ReserveSplit.even_N
#print axioms StsE2E.ReserveSplit.block_count_identity

-- Module 2: StsE2E.PermanentAndBregman (16)
#print axioms StsE2E.perm_nonneg
#print axioms StsE2E.abs_perm_le_perm_abs
#print axioms StsE2E.norm_perm_le_perm_norm
#print axioms StsE2E.carlen_lieb_loss_unit_nonneg
#print axioms StsE2E.carlen_lieb_loss_permanent
#print axioms StsE2E.carlen_lieb_loss_permanent_complex
#print axioms StsE2E.gibbs_weighted_step_ineq
#print axioms StsE2E.shannonEntropy_le_log_card
#print axioms StsE2E.shannonEntropy_uniform
#print axioms StsE2E.shannonEntropy_prod_chain_rule
#print axioms StsE2E.master_weighted_entropy_chain_rule
#print axioms StsE2E.sum_perm_afterCount
#print axioms StsE2E.sum_perm_beforeCount
#print axioms StsE2E.bregman_permanent_log_ineq
#print axioms StsE2E.bregman_permanent_ineq
#print axioms StsE2E.kahn_lovasz_pm_log_ineq
#print axioms StsE2E.kahn_lovasz_pm_ineq
#print axioms StsE2E.birkhoff_von_neumann_scaled
#print axioms StsE2E.birkhoff_substochastic_decomp

-- Module 3: StsE2E.EntropyTwoEndAndTransfer (17)
#print axioms StsE2E.sum_fibreCard_eq_sum_sq
#print axioms StsE2E.log_sum_recoloring_ineq
#print axioms StsE2E.log_sum_exp_avg_le
#print axioms StsE2E.A_val_mono
#print axioms StsE2E.identity_extension_row_sum_eq
#print axioms StsE2E.reverse_sum_factorized_bound
#print axioms StsE2E.two_coloring_weighted_sum_bound_unconditional
#print axioms StsE2E.theorem_2_1_second_moment_bound
#print axioms StsE2E.sum_lambda_telescope
#print axioms StsE2E.theorem_2_2_two_end_exchangeability
#print axioms StsE2E.sum_isCycleClose_eq_cycleCount
#print axioms StsE2E.closingCol_eq_of_isCycleClose
#print axioms StsE2E.cycle_closure_log_bound
#print axioms StsE2E.lemma_2_3_cycle_closure_entropy
#print axioms StsE2E.partial_perm_conflict_deg_le_two
#print axioms StsE2E.partial_perm_three_disjoint_split
#print axioms StsE2E.partial_perm_weight_le_three_max
#print axioms StsE2E.codegree_offdiag_row_sum
#print axioms StsE2E.theorem_2_4_bipartite_trace_transfer
#print axioms StsE2E.trace_A4_eq_sum_codegree_sq
#print axioms StsE2E.theorem_2_4_trace_A4

-- Module 4: StsE2E.LinearAlgebraAndReserveBijection (28)
#print axioms StsE2E.linkMate_self
#print axioms StsE2E.linkMate_spec
#print axioms StsE2E.linkMate_comm
#print axioms StsE2E.linkMate_involutive
#print axioms StsE2E.linkMate_bijective
#print axioms StsE2E.linkMate_left_avoids
#print axioms StsE2E.linkMate_right_avoids
#print axioms StsE2E.linkComposition_bijective_on_avoiding
#print axioms StsE2E.linkComposition_fixed_point_free
#print axioms StsE2E.reserve_deficit_arc_injection
#print axioms StsE2E.cross_decomp_sum
#print axioms StsE2E.crossLaplacian_eig_00
#print axioms StsE2E.crossLaplacian_eig_10
#print axioms StsE2E.crossLaplacian_eig_01
#print axioms StsE2E.crossLaplacian_eig_11
#print axioms StsE2E.cross_decomp_orthogonal
#print axioms StsE2E.cross_decomp_pythagorean
#print axioms StsE2E.cross_decomp_energy_le
#print axioms StsE2E.cross_decomp_sup_bounds
#print axioms StsE2E.crossLaplacian_single_eigenspace_cond_one
#print axioms StsE2E.sinkhorn_endpoint_exact_identity
#print axioms StsE2E.sinkhorn_fixed_point_rearrangement
#print axioms StsE2E.sinkhorn_five_term_projection_identity
#print axioms StsE2E.sinkhorn_same_size_path_weight
#print axioms StsE2E.sinkhorn_augmenting_path_reversal
#print axioms StsE2E.dense_correction_hasDerivAt
#print axioms StsE2E.dense_correction_at_one
#print axioms StsE2E.linear_constant_exact_identity
#print axioms StsE2E.stirling_log_2piH_cancellation
#print axioms StsE2E.relaxed_factor_count_identity
#print axioms StsE2E.lp_optimum_6_7_lower_bound
#print axioms StsE2E.lp_strict_cycle_gap_6_7
#print axioms StsE2E.lp_cycle_margin_6_7_exact
#print axioms StsE2E.lp_optimum_6_7_witness
#print axioms StsE2E.concrete_43_50_budget_certified

-- ============================================================================
-- Milestone 2: Complete Section 3
-- ============================================================================

-- Module 5: StsE2E.GaussianTakagiAndCluster (7)
#print axioms StsE2E.neumann_inv_one_add
#print axioms StsE2E.takagi_factorization
#print axioms StsE2E.exists_takagi_factor
#print axioms StsE2E.lemma_3_1_part_i
#print axioms StsE2E.power_series_coeff_eq
#print axioms StsE2E.gaussExp_quad_complex
#print axioms StsE2E.lemma_3_1_gaussian_completion

-- Module 6: StsE2E.ComplexZeroFreeMatching (11)
#print axioms StsE2E.wick_pairing_subset
#print axioms StsE2E.wick_matchingPoly
#print axioms StsE2E.theorem_3_2_part_i
#print axioms StsE2E.ga_deriv_bound
#print axioms StsE2E.cMatOpNorm_blockPinch_le
#print axioms StsE2E.gaussExp_real_map_eq_of_cov
#print axioms StsE2E.complexGaussExp_prod_norm_le
#print axioms StsE2E.complexGaussExp_blockPinch_factor
#print axioms StsE2E.complexGaussExp_blockPinch_factor_subset
#print axioms StsE2E.complexGaussExp_sub_norm_le
#print axioms StsE2E.complexGaussExp_interp_ibp

-- Module 7: StsE2E.ComplexZeroFreeCluster (3)
#print axioms StsE2E.bbf_cluster_ratio_bound
#print axioms StsE2E.radial_log_spec
#print axioms StsE2E.theorem_3_2_part_ii

-- Module 8: StsE2E.InverseGammaSaddle (5)
#print axioms StsE2E.normPmPoly_eq_gamma_exp
#print axioms StsE2E.gamma_outer_tail_le
#print axioms StsE2E.central_saddle_laplace_bound
#print axioms StsE2E.theorem_3_2_part_iii
#print axioms StsE2E.theorem_3_2_cauchy_truncation

-- Module 9: StsE2E.PartitionCumulants (9)
#print axioms StsE2E.stirling_pm_base
#print axioms StsE2E.lambda_r_asymp
#print axioms StsE2E.taylor_exp_recursion
#print axioms StsE2E.taylor_log_eq_bell_log
#print axioms StsE2E.finpartition_mobius_inj
#print axioms StsE2E.matchingPolyCoeff_eq_mobius_hom
#print axioms StsE2E.matchingPolyCoeff_eq_bell_exp_tildeL
#print axioms StsE2E.logWB_coeff_eq_cumulant_sum
#print axioms StsE2E.abs_kappaCumulant_le

-- Module 10: StsE2E.MatchingPolyAndTrace (12)
#print axioms StsE2E.graphPmCount_eq_normPmPoly
#print axioms StsE2E.homWeight_leaf_bound
#print axioms StsE2E.homWeight_excess_bound
#print axioms StsE2E.homWeight_cycle_eq_trace
#print axioms StsE2E.norm_tildeL_bounds
#print axioms StsE2E.tildeL_one_eq
#print axioms StsE2E.tildeL_two_eq
#print axioms StsE2E.tildeL_three_approx
#print axioms StsE2E.trace_centeredAdjMat_sq_approx
#print axioms StsE2E.prop_3_4_trace_B3_B4_bounds
#print axioms StsE2E.prop_3_4_direct_trace_nonreg
#print axioms StsE2E.prop_3_4_direct_trace_reg

-- Module 11: StsE2E.AlternatingCycleAndGurvits (17)
#print axioms StsE2E.schur_test_matOpNorm
#print axioms StsE2E.schur_test_symm_matOpNorm
#print axioms StsE2E.matOpNorm_pow_two_mul_le_trace
#print axioms StsE2E.altCycleIn_card_bounds
#print axioms StsE2E.altCycleOut_card_bounds
#print axioms StsE2E.lemma_3_5_edge_marginal_finite
#print axioms StsE2E.lemma_3_5_edge_marginal
#print axioms StsE2E.stability_ad_le_bc
#print axioms StsE2E.capacity_step_lower_bound
#print axioms StsE2E.contractPair_preserves_stable
#print axioms StsE2E.gurvits_binary_perm_lower_bound
#print axioms StsE2E.lemma_3_7_gurvits_binary
#print axioms StsE2E.partialMatching_prod_trace_le
#print axioms StsE2E.centered_2m_trace_moment_le
#print axioms StsE2E.binomial_mode_ge
#print axioms StsE2E.centered_2m_spectral_tail_finite
#print axioms StsE2E.lemma_3_8_centered_2m_trace

-- Module 12: StsE2E.MatrixFreedman (5)
#print axioms StsE2E.cauchy_binet_det
#print axioms StsE2E.lie_trotter_symm_dyadic
#print axioms StsE2E.weak_log_majorization_sum_le
#print axioms StsE2E.golden_thompson_trace_le
#print axioms StsE2E.tropp_matrix_freedman_scalar_var

-- Module 13: StsE2E.MatrixFreedmanPeeling (1)
#print axioms StsE2E.theorem_3_6_fixed_expander_peel

-- ============================================================================
-- Milestone 3: Section 4 Props 4.1–4.2 & Appendix A.1–A.3
-- ============================================================================

-- Module 14: StsE2E.ColoredSwitchCombinatorics (17)
#print axioms StsE2E.colored_switch_color_deg
#print axioms StsE2E.colored_switch_ordinary_endpoint_iff
#print axioms StsE2E.swapComponent_leaveAdj_iff
#print axioms StsE2E.swapComponent_hatLink_left
#print axioms StsE2E.swapComponent_hatLink_right
#print axioms StsE2E.swapComponent_involutive
#print axioms StsE2E.swapComponent_leaveAdjMat
#print axioms StsE2E.swapComponent_degree_off_anchors
#print axioms StsE2E.swapComponent_degree_anchors
#print axioms StsE2E.degree_diff_eq_two_mul_path_imbalance
#print axioms StsE2E.coloredRegular_posPaths_eq_negPaths
#print axioms StsE2E.flipPathSubset_injective
#print axioms StsE2E.flipPathSubset_preserves_regular_iff
#print axioms StsE2E.lineLaplacian_inv_spec
#print axioms StsE2E.lemma_A3_line_laplacian_spectral
#print axioms StsE2E.lineLaplacian_quad_eq
#print axioms StsE2E.lemma_A3_move_identities

-- Module 15: StsE2E.ColoredSwitchConcentration (12)
#print axioms StsE2E.ordinarySwitchSystem_edge_mean
#print axioms StsE2E.regularSwitchSystem_edge_mean
#print axioms StsE2E.prop_A4_tilt_marginal_and_nonneg_mgf
#print axioms StsE2E.prop_A4_bernstein
#print axioms StsE2E.theorem_A5_cgj
#print axioms StsE2E.prop_A6_discrepancy_tail
#print axioms StsE2E.prop_A6_degree_and_spectrum
#print axioms StsE2E.conditional_anchor_tilt_tail
#print axioms StsE2E.prop_A7_local
#print axioms StsE2E.lemma_A9_fibre_inv_measurable
#print axioms StsE2E.lemma_A9_typical_subset_fibre_inv
#print axioms StsE2E.prop_4_1_typical_event_tail

-- Module 16: StsE2E.DenseRatioAndTriangles (8)
#print axioms StsE2E.traceA3_eq_six_mul_leaveTriangles
#print axioms StsE2E.sum_leaveTriangles_eq_succ_card
#print axioms StsE2E.exact_level_double_counting
#print axioms StsE2E.packingLevel_succ_nonempty_of_traceA3_pos
#print axioms StsE2E.unifExp_eq_pathFlipAvg
#print axioms StsE2E.prop_A10_tau_var
#print axioms StsE2E.prop_A11_two_anchor_tr
#print axioms StsE2E.prop_4_2_dense_ratio

-- Module 17: StsE2E.SinkhornScaling (7)
#print axioms StsE2E.symm_rank_one_spectral_gap
#print axioms StsE2E.general_resolvent_bounds
#print axioms StsE2E.sinkhorn_positive_unique
#print axioms StsE2E.general_sinkhorn_scaling
#print axioms StsE2E.ambientKernel_spec_bound
#print axioms StsE2E.prop_A13_ambient_sinkhorn
#print axioms StsE2E.lemma_A14_root_free

-- Module 18: StsE2E.SinkhornAndMixing (8)
#print axioms StsE2E.toggleFwdAugPath_valid
#print axioms StsE2E.toggleRevAugPath_valid
#print axioms StsE2E.augPathToggleEquiv_ambient_eq
#print axioms StsE2E.lemma_A15_path_weight_rev
#print axioms StsE2E.lemma_A16_entrywise_mixing
#print axioms StsE2E.two_subspace_block_expansion
#print axioms StsE2E.lemma_A16_row_sums
#print axioms StsE2E.lemma_A19_deterministic_bounds

-- Module 19: StsE2E.CoarseLevelRatio (6)
#print axioms StsE2E.exact_simple_walk_balance
#print axioms StsE2E.exact_nominal_ratio_eq
#print axioms StsE2E.prop_A18_equal_end_bound
#print axioms StsE2E.prop_A18_gap2_root_avg_deterministic
#print axioms StsE2E.simpleRevWeightSum_le_deterministic
#print axioms StsE2E.prop_A20_ratio_and_nonempty_of_simple_means

-- Milestone 4

-- OpenCliqueRepair
#print axioms StsE2E.majority_pairing_contains_internal_pair
#print axioms StsE2E.asymmetric_pairing_escapes_bad
#print axioms StsE2E.elemSwitch_spec
#print axioms StsE2E.lemma_7_1_open_repair
#print axioms StsE2E.repair_fibre_card_le

-- SparseCoarseRatio
#print axioms StsE2E.matTStar_sub_matT_pow_bound
#print axioms StsE2E.matTStar_block_expansion
#print axioms StsE2E.fwd_simple_sandwich

-- SparseCoarseRatioAssembly
#print axioms StsE2E.tx_px_pow_entry_le
#print axioms StsE2E.tx_px_pow_tx_entry_le
#print axioms StsE2E.rev_simple_sandwich
#print axioms StsE2E.prop_A18_fwd_rep_root_avg
#print axioms StsE2E.prop_A18_rev_rep_root_avg
#print axioms StsE2E.prop_A17_fwd_expansion
#print axioms StsE2E.prop_A17_rev_expansion

-- SparseCoarseRatioClose
#print axioms StsE2E.delta_Cx_exact_identities
#print axioms StsE2E.sinkhorn_sum_u_exact
#print axioms StsE2E.pow_taylor2_bound
#print axioms StsE2E.delta_eq_internal_mass
#print axioms StsE2E.sum_degA_U_eq_rootTriangles
#print axioms StsE2E.internal_mass_pointwise_err
#print axioms StsE2E.typical_shift_one_to_two
#print axioms StsE2E.avg_u_coarse_bound
#print axioms StsE2E.fbar_root_avg_coarse
#print axioms StsE2E.enlarged_regime_params_of_large_N

-- PackingMeans
#print axioms StsE2E.unifExp_nonneg_of_nonneg
#print axioms StsE2E.unifExp_le_of_le
#print axioms StsE2E.abs_unifExp_le
#print axioms StsE2E.unifExp_add
#print axioms StsE2E.unifExp_sub
#print axioms StsE2E.unifExp_const
#print axioms StsE2E.unifExp_mul_left
#print axioms StsE2E.unifExp_sum_comm
#print axioms StsE2E.unifExp_cauchy_schwarz
#print axioms StsE2E.unifExp_ite_le_mul_prob
#print axioms StsE2E.vecL1Norm_nonneg

-- SparseForward
#print axioms StsE2E.coarse_prefactor_mul_pow_err
#print axioms StsE2E.tstar_px_pow_entry_le
#print axioms StsE2E.matTStar_sub_matT_pow_mixed_bound
#print axioms StsE2E.prop_A17_fwd_expansion_sharp

-- SparseFluctuations
#print axioms StsE2E.coarse_delta_and_mu_fluct

-- CyclicPacking
#print axioms StsE2E.cyclicPacking_partial
#print axioms StsE2E.cyclicPacking_leave
#print axioms StsE2E.packingLevel_nonempty_of_leave

-- LevelLedger
#print axioms StsE2E.packingCount_zero
#print axioms StsE2E.packingDensity_eq
#print axioms StsE2E.packingCapacity_sub_pos
#print axioms StsE2E.packingBaseline_step
#print axioms StsE2E.packing_log_telescope

-- RepairCount
#print axioms StsE2E.repair_count_le
#print axioms StsE2E.log_repair_cost

-- NativeCounts
#print axioms StsE2E.stsCard_eq_packingCount
#print axioms StsE2E.stsCard_eventually_pos
#print axioms StsE2E.pinnedFamily_terminal
#print axioms StsE2E.pinMass_telescope

-- SparseLevelRatio
#print axioms StsE2E.packingLevel_nonempty_enlarged
#print axioms StsE2E.four_term_cancellation
#print axioms StsE2E.sparse_ratio_of_simple_means

-- SparseTail
#print axioms StsE2E.abs_log_level_le
#print axioms StsE2E.inv_sqrt_mesh
#print axioms StsE2E.sparse_tail_sum
#print axioms StsE2E.packing_log_split_bound

-- StirlingLedger
#print axioms StsE2E.log_stirling_remainder
#print axioms StsE2E.matching_pin_cancellation
#print axioms StsE2E.log_step_bounds
#print axioms StsE2E.gamma_difference_bound
#print axioms StsE2E.shiftedBaseline_error
#print axioms StsE2E.scaled_log_shift
#print axioms StsE2E.host_shift_bound
#print axioms StsE2E.reserve_ledger

-- Enumeration
#print axioms StsE2E.ledgerError_le
#print axioms StsE2E.enumeration_decomposition
#print axioms StsE2E.enumeration_bound

-- AsymptoticReduction
#print axioms StsE2E.enumeration_rate_of_estimates
#print axioms StsE2E.exact_linear_of_section_estimates
#print axioms StsE2E.explicit_43_50_of_section_estimates

-- DegreeBalance
#print axioms StsE2E.weighted_transfer
#print axioms StsE2E.flip_positive_path
#print axioms StsE2E.degreeFibre_balance
#print axioms StsE2E.leaveGraph_degree_odd_of_even
#print axioms StsE2E.balance_energy_decreases
#print axioms StsE2E.degreeFibre_maximal
#print axioms StsE2E.packingCount_le_regular
#print axioms StsE2E.reserve_regular_pos

-- ReserveChoice
#print axioms StsE2E.choose_reserve

-- PinTail
#print axioms StsE2E.pin_tail_card
#print axioms StsE2E.pin_tail_log

-- PinEndpoints
#print axioms StsE2E.pin_relabel
#print axioms StsE2E.pinPair_balance
#print axioms StsE2E.pinPair_le_next
#print axioms StsE2E.pin_next_card
#print axioms StsE2E.pin_log_cost

-- SignedLinks
#print axioms StsE2E.root_link_sum
#print axioms StsE2E.signed_link_identity
#print axioms StsE2E.leave_shift_sum
#print axioms StsE2E.adjacent_variance_shift
#print axioms StsE2E.refined_triangle_of_coarse

-- SharpPathRatio
#print axioms StsE2E.sparseScale_eq
#print axioms StsE2E.sparseScale_le
#print axioms StsE2E.sharp_ratio_at_level
#print axioms StsE2E.sparse_ratio_of_sharp_paths

-- FiniteAssembly
#print axioms StsE2E.reserve_host_eq
#print axioms StsE2E.reserve_mesh_end
#print axioms StsE2E.reserve_level_bound
#print axioms StsE2E.reserve_pin_bound
#print axioms StsE2E.completion_of_repair_family
#print axioms StsE2E.finite_enumeration_of_local_bounds

-- SparseCoarseRatioMain
#print axioms StsE2E.simpleForwardMean_bound
#print axioms StsE2E.simpleReverseMean_bound
#print axioms StsE2E.restore_typical_mean
#print axioms StsE2E.adjacent_typical_tails
#print axioms StsE2E.coarse_ratio_of_typical_means

-- WeightedDeletion
#print axioms StsE2E.weighted_block_insertion
#print axioms StsE2E.linkMatEntry_block
#print axioms StsE2E.exact_weighted_deletion
#print axioms StsE2E.ambient_insert_invariant
#print axioms StsE2E.insertedTest_eq_zero_off_triangle

-- ReserveDeficit
#print axioms StsE2E.link_union_card
#print axioms StsE2E.heavyPairs_card_le
#print axioms StsE2E.choose_fixed_subset
#print axioms StsE2E.heavyPairs_scaled
#print axioms StsE2E.heavyPairs_rare
#print axioms StsE2E.reserve_link_exception_count
#print axioms StsE2E.exists_reserve_small_links
#print axioms StsE2E.arc_union_card
#print axioms StsE2E.link_arcs_partial_perm
#print axioms StsE2E.badMask_count
#print axioms StsE2E.reserve_deficit_count
#print axioms StsE2E.many_good_reserves
#print axioms StsE2E.exists_popular_reserve
#print axioms StsE2E.masked_degree_bounds
#print axioms StsE2E.masked_degree_deficit
#print axioms StsE2E.total_masked_deficit

-- PalomarSolution
#print axioms StsE2E.Palomar.degreeFibre_balance
#print axioms StsE2E.Palomar.balance_energy_decreases
#print axioms StsE2E.Palomar.degreeFibre_maximal
#print axioms StsE2E.Palomar.packingCount_le_regular
#print axioms StsE2E.Palomar.reserve_regular_pos
#print axioms StsE2E.Palomar.choose_reserve
#print axioms StsE2E.Palomar.cyclicPacking_partial
#print axioms StsE2E.Palomar.cyclicPacking_leave
#print axioms StsE2E.Palomar.packingLevel_nonempty_of_leave
#print axioms StsE2E.Palomar.stsCard_eq_packingCount
#print axioms StsE2E.Palomar.stsCard_eventually_pos
#print axioms StsE2E.Palomar.pinnedFamily_terminal
#print axioms StsE2E.Palomar.pinMass_telescope
#print axioms StsE2E.Palomar.packingCount_zero
#print axioms StsE2E.Palomar.packingDensity_eq
#print axioms StsE2E.Palomar.packingBaseline_step
#print axioms StsE2E.Palomar.packing_log_telescope
#print axioms StsE2E.Palomar.packingLevel_nonempty_enlarged
#print axioms StsE2E.Palomar.four_term_cancellation
#print axioms StsE2E.Palomar.abs_log_level_le
#print axioms StsE2E.Palomar.inv_sqrt_mesh
#print axioms StsE2E.Palomar.sparse_tail_sum
#print axioms StsE2E.Palomar.packing_log_split_bound
#print axioms StsE2E.Palomar.repair_count_le
#print axioms StsE2E.Palomar.log_repair_cost
#print axioms StsE2E.Palomar.log_stirling_remainder
#print axioms StsE2E.Palomar.matching_pin_cancellation
#print axioms StsE2E.Palomar.gamma_difference_bound
#print axioms StsE2E.Palomar.shiftedBaseline_error
#print axioms StsE2E.Palomar.host_shift_bound
#print axioms StsE2E.Palomar.reserve_ledger
#print axioms StsE2E.Palomar.ledgerError_le
#print axioms StsE2E.Palomar.enumeration_decomposition
#print axioms StsE2E.Palomar.enumeration_bound
#print axioms StsE2E.Palomar.link_union_card
#print axioms StsE2E.Palomar.reserve_link_exception_count
#print axioms StsE2E.Palomar.exists_reserve_small_links
#print axioms StsE2E.Palomar.badMask_count
#print axioms StsE2E.Palomar.reserve_deficit_count
#print axioms StsE2E.Palomar.many_good_reserves
#print axioms StsE2E.Palomar.exists_popular_reserve
#print axioms StsE2E.Palomar.masked_degree_bounds
#print axioms StsE2E.Palomar.masked_degree_deficit
#print axioms StsE2E.Palomar.total_masked_deficit
#print axioms StsE2E.Palomar.weighted_block_insertion
#print axioms StsE2E.Palomar.linkMatEntry_block
#print axioms StsE2E.Palomar.exact_weighted_deletion
#print axioms StsE2E.Palomar.ambient_insert_invariant
#print axioms StsE2E.Palomar.insertedTest_eq_zero_off_triangle
#print axioms StsE2E.Palomar.simpleForwardMean_bound
#print axioms StsE2E.Palomar.simpleReverseMean_bound
#print axioms StsE2E.Palomar.restore_typical_mean
#print axioms StsE2E.Palomar.adjacent_typical_tails
#print axioms StsE2E.Palomar.coarse_ratio_of_typical_means
#print axioms StsE2E.Palomar.root_link_sum
#print axioms StsE2E.Palomar.signed_link_identity
#print axioms StsE2E.Palomar.leave_shift_sum
#print axioms StsE2E.Palomar.adjacent_variance_shift
#print axioms StsE2E.Palomar.refined_triangle_of_coarse
#print axioms StsE2E.Palomar.pin_tail_card
#print axioms StsE2E.Palomar.pin_tail_log
#print axioms StsE2E.Palomar.pin_next_card
#print axioms StsE2E.Palomar.pin_log_cost
#print axioms StsE2E.Palomar.sparseScale_eq
#print axioms StsE2E.Palomar.sparseScale_le
#print axioms StsE2E.Palomar.sharp_ratio_at_level
#print axioms StsE2E.Palomar.sparse_ratio_of_sharp_paths
#print axioms StsE2E.Palomar.reserve_host_eq
#print axioms StsE2E.Palomar.reserve_mesh_end
#print axioms StsE2E.Palomar.reserve_level_bound
#print axioms StsE2E.Palomar.reserve_pin_bound
#print axioms StsE2E.Palomar.completion_of_repair_family
#print axioms StsE2E.Palomar.finite_enumeration_of_local_bounds
#print axioms StsE2E.Palomar.exact_linear_of_section_estimates
#print axioms StsE2E.Palomar.explicit_43_50_of_section_estimates

open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Nat := 0
  let mut wrappers : Nat := 0
  for mod in env.header.moduleNames do
    unless (`StsE2E).isPrefixOf mod || mod == `PalomarSolution do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    logInfo m!"Scanning {mod} with {names.size} constants"
    for name in names do
      let some ci := env.find? name | throwError "Missing declaration {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed dependency {ax} in {name}"
      decls := decls + 1
      if mod == `PalomarSolution && !name.isInternal && (ci.isTheorem || ci.isAxiom) then
        wrappers := wrappers + 1

  unless wrappers == 75 do throwError "Unexpected Palomar inventory {wrappers}"
  logInfo m!"Allowlist passed for {decls} declarations including {wrappers} Palomar wrappers"
