module

import StsCounting
import PalomarSolution

/-!
# Axiom Audit for `StsCounting` (41 Core Theorems + 24 Palomar Twins = 65 Audited Declarations)

Verifies that every theorem in `StsCounting` and `PalomarStsCounting` depends exclusively
on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `native_decide`, and zero custom axioms.
-/

-- Pillar 1: SwitchLaplacian (12)
#print axioms StsCounting.switchMatrix_symm
#print axioms StsCounting.switchMatrix_isLeaveMatrix
#print axioms StsCounting.switchMatrix_involutive
#print axioms StsCounting.switchMatrix_diff_entry
#print axioms StsCounting.two_endpoint_laplacian_identity
#print axioms StsCounting.switchMatrix_preserves_total_edges
#print axioms StsCounting.switchMatrix_preserves_nonanchor_degree
#print axioms StsCounting.switchMatrix_anchor_degree_change
#print axioms StsCounting.laplacian_double_count_sum
#print axioms StsCounting.two_endpoint_square_bound
#print axioms StsCounting.laplacian_global_square_bound
#print axioms StsCounting.laplacian_centered_linear_stat

-- Pillar 2: AugmentingPathReversibility (7)
#print axioms StsCounting.prod_even_pairs_eq_all
#print axioms StsCounting.prod_odd_pairs_eq_interior
#print axioms StsCounting.augmenting_path_weight_reversibility
#print axioms StsCounting.augment_swap_preserves_sum
#print axioms StsCounting.augment_swap_preserves_disjoint
#print axioms StsCounting.augment_swap_involutive
#print axioms StsCounting.path_ratio_main_term_identity

-- Pillar 3: ResidueBalancing (8)
#print axioms StsCounting.isAdmissible_odd
#print axioms StsCounting.six_dvd_mul_pred_of_admissible
#print axioms StsCounting.complement_even_of_admissible
#print axioms StsCounting.two_dvd_cross_blocks
#print axioms StsCounting.six_dvd_packing_level_I
#print axioms StsCounting.admissible_block_conservation
#print axioms StsCounting.leave_degree_deviation_even
#print axioms StsCounting.balancing_excess_eq_deficit

-- Pillar 4: SubPackingAndMarginals (5)
#print axioms StsCounting.sub_packing_upper_inequality_sharp
#print axioms StsCounting.sub_packing_upper_inequality
#print axioms StsCounting.marginal_sign_equivalence_identity
#print axioms StsCounting.marginal_sign_iff
#print axioms StsCounting.partial_sts_saddle_value

-- Pillar 5: MatchingEntropyAndTilt (9)
#print axioms StsCounting.entropy_eight_term_cancellation_rat
#print axioms StsCounting.entropy_eight_term_cancellation_real
#print axioms StsCounting.entropy_taylor_grouping_identity
#print axioms StsCounting.sts_main_entropy_integral
#print axioms StsCounting.kahn_lovasz_baseline_integral
#print axioms StsCounting.complex_bilinear_tilt_identity
#print axioms StsCounting.real_eigenbasis_nullity_and_conj
#print axioms StsCounting.near_inv_sub_conj_bound
#print axioms StsCounting.far_norm_bound

-- Palomar Twins (24)
#print axioms PalomarStsCounting.switchMatrix_involutive
#print axioms PalomarStsCounting.two_endpoint_laplacian_identity
#print axioms PalomarStsCounting.switchMatrix_preserves_nonanchor_degree
#print axioms PalomarStsCounting.laplacian_double_count_sum
#print axioms PalomarStsCounting.laplacian_global_square_bound
#print axioms PalomarStsCounting.laplacian_centered_linear_stat
#print axioms PalomarStsCounting.augmenting_path_weight_reversibility
#print axioms PalomarStsCounting.augment_swap_preserves_sum
#print axioms PalomarStsCounting.augment_swap_preserves_disjoint
#print axioms PalomarStsCounting.path_ratio_main_term_identity
#print axioms PalomarStsCounting.complement_even_of_admissible
#print axioms PalomarStsCounting.six_dvd_packing_level_I
#print axioms PalomarStsCounting.admissible_block_conservation
#print axioms PalomarStsCounting.leave_degree_deviation_even
#print axioms PalomarStsCounting.balancing_excess_eq_deficit
#print axioms PalomarStsCounting.sub_packing_upper_inequality
#print axioms PalomarStsCounting.marginal_sign_equivalence_identity
#print axioms PalomarStsCounting.partial_sts_saddle_value
#print axioms PalomarStsCounting.entropy_eight_term_cancellation_rat
#print axioms PalomarStsCounting.entropy_taylor_grouping_identity
#print axioms PalomarStsCounting.sts_main_entropy_integral
#print axioms PalomarStsCounting.kahn_lovasz_baseline_integral
#print axioms PalomarStsCounting.complex_bilinear_tilt_identity
#print axioms PalomarStsCounting.real_eigenbasis_nullity_and_conj
