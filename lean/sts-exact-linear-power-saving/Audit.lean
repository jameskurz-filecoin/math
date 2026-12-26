module

import StsExactLinear
import PalomarSolution

/-!
# Axiom Audit for `StsExactLinear` (41 Core Theorems + 25 Palomar Twins = 66 Audited Declarations)

Prints the kernel axiom dependencies of every theorem in `StsExactLinear` and
`PalomarStsExactLinear`. The companion verification script `verify_all.sh` parses this output
to enforce the exact 66-declaration inventory and the standard-axiom allowlist
`[propext, Classical.choice, Quot.sound]`.
-/

-- Pillar 1: TwoColoringCLL (11)
#print axioms StsExactLinear.two_coloring_cell_encoding_injective
#print axioms StsExactLinear.identity_extension_row_sum_eq
#print axioms StsExactLinear.identity_extension_row_sum_eq_real
#print axioms StsExactLinear.cell_degree_le_total_degree
#print axioms StsExactLinear.bregmanMean_nonneg
#print axioms StsExactLinear.bregmanMean_step_le
#print axioms StsExactLinear.bregmanMean_mono
#print axioms StsExactLinear.reverse_sum_factorized_bound
#print axioms StsExactLinear.two_coloring_weighted_sum_bound_of_CLL
#print axioms StsExactLinear.sum_fibreCard_eq_sum_sq
#print axioms StsExactLinear.log_sum_recoloring_ineq

-- Pillar 2: BipartiteTraceTransfer (6)
#print axioms StsExactLinear.partial_perm_conflict_deg_le_two
#print axioms StsExactLinear.partial_perm_three_disjoint_split
#print axioms StsExactLinear.partial_perm_weight_le_three_max
#print axioms StsExactLinear.bipartite_trace_transfer_splitting
#print axioms StsExactLinear.codegree_offdiag_row_sum
#print axioms StsExactLinear.codegree_offdiag_substochastic

-- Pillar 3: LinearConstantAndCycles (9)
#print axioms StsExactLinear.dense_correction_hasDerivAt
#print axioms StsExactLinear.dense_correction_at_one
#print axioms StsExactLinear.linear_constant_exact_identity
#print axioms StsExactLinear.stirling_log_2piH_cancellation
#print axioms StsExactLinear.relaxed_factor_count_identity
#print axioms StsExactLinear.cycle_closure_entropy_step
#print axioms StsExactLinear.cycle_closure_log_step
#print axioms StsExactLinear.cycle_closure_log_sum_bound
#print axioms StsExactLinear.cycle_closure_log_bound

-- Pillar 4: ExponentBudgetLP (8)
#print axioms StsExactLinear.lp_optimum_6_7_lower_bound
#print axioms StsExactLinear.lp_strict_cycle_gap_6_7
#print axioms StsExactLinear.lp_cycle_margin_6_7_exact
#print axioms StsExactLinear.lp_optimum_6_7_witness
#print axioms StsExactLinear.concrete_43_50_budget_certified
#print axioms StsExactLinear.lp_optimum_10_11_lower_bound
#print axioms StsExactLinear.lp_strict_cycle_gap_10_11
#print axioms StsExactLinear.fallback_10_11_witness

-- Pillar 5: OpenCliqueRepair (7)
#print axioms StsExactLinear.majority_pairing_contains_internal_pair
#print axioms StsExactLinear.asymmetric_pairing_escapes_bad
#print axioms StsExactLinear.repair_phase1_cleaning_margin
#print axioms StsExactLinear.repair_phase2_pair_margin
#print axioms StsExactLinear.repair_explicit_operation_and_deficit_budget
#print axioms StsExactLinear.reserve_completion_divisibility
#print axioms StsExactLinear.repair_prefix_budget

-- Palomar Twins (25)
#print axioms PalomarStsExactLinear.two_coloring_cell_encoding_injective
#print axioms PalomarStsExactLinear.identity_extension_row_sum_eq
#print axioms PalomarStsExactLinear.bregmanMean_mono
#print axioms PalomarStsExactLinear.two_coloring_weighted_sum_bound_of_CLL
#print axioms PalomarStsExactLinear.log_sum_recoloring_ineq
#print axioms PalomarStsExactLinear.partial_perm_conflict_deg_le_two
#print axioms PalomarStsExactLinear.partial_perm_three_disjoint_split
#print axioms PalomarStsExactLinear.bipartite_trace_transfer_splitting
#print axioms PalomarStsExactLinear.codegree_offdiag_substochastic
#print axioms PalomarStsExactLinear.dense_correction_hasDerivAt
#print axioms PalomarStsExactLinear.linear_constant_exact_identity
#print axioms PalomarStsExactLinear.stirling_log_2piH_cancellation
#print axioms PalomarStsExactLinear.relaxed_factor_count_identity
#print axioms PalomarStsExactLinear.cycle_closure_entropy_step
#print axioms PalomarStsExactLinear.cycle_closure_log_sum_bound
#print axioms PalomarStsExactLinear.lp_optimum_6_7_lower_bound
#print axioms PalomarStsExactLinear.lp_optimum_6_7_witness
#print axioms PalomarStsExactLinear.concrete_43_50_budget_certified
#print axioms PalomarStsExactLinear.lp_optimum_10_11_lower_bound
#print axioms PalomarStsExactLinear.fallback_10_11_witness
#print axioms PalomarStsExactLinear.majority_pairing_contains_internal_pair
#print axioms PalomarStsExactLinear.asymmetric_pairing_escapes_bad
#print axioms PalomarStsExactLinear.repair_phase1_cleaning_margin
#print axioms PalomarStsExactLinear.repair_explicit_operation_and_deficit_budget
#print axioms PalomarStsExactLinear.reserve_completion_divisibility
