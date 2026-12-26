module

public import ChiGnpE2E
public import PalomarSolution

/-!
# Selective Axiom and Signature Audit for `ChiGnpE2E` & `PalomarSolution`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures (`#check`) and kernel axiom dependencies (`#print axioms`) for
608 selected core public theorems across `ChiGnpE2E` (out of 692 public core theorem/lemma
declarations across all 34 proof modules; 718 including the 26 Palomar wrappers, covering every foundation, Engine 2, Engine 1,
unified, equitable, one-point, breakdown, and harvest endpoint) plus all 26 Palomar wrapper theorems
in `PalomarSolution` (634 audited declarations in total). Every audited theorem must depend strictly on
`{propext, Classical.choice, Quot.sound}` (or a subset thereof), with zero `sorry`,
zero `admit`, zero `native_decide`, and zero custom axioms.
-/

-- Module 1: `ChiGnpE2E.GraphProb` (56 theorems)
#check @ChiGnpE2E.mem_edgePairs_iff
#print axioms ChiGnpE2E.mem_edgePairs_iff
#check @ChiGnpE2E.edgeFinset_subset_edgePairs
#print axioms ChiGnpE2E.edgeFinset_subset_edgePairs
#check @ChiGnpE2E.card_edgePairs
#print axioms ChiGnpE2E.card_edgePairs
#check @ChiGnpE2E.card_edgeFinset_le_choose_two
#print axioms ChiGnpE2E.card_edgeFinset_le_choose_two
#check @ChiGnpE2E.edgeFinset_graphOfFinset
#print axioms ChiGnpE2E.edgeFinset_graphOfFinset
#check @ChiGnpE2E.graphOfFinset_edgeFinset
#print axioms ChiGnpE2E.graphOfFinset_edgeFinset
#check @ChiGnpE2E.sum_simpleGraph_eq_sum_powerset
#print axioms ChiGnpE2E.sum_simpleGraph_eq_sum_powerset
#check @ChiGnpE2E.bernoulliWeight_nonneg
#print axioms ChiGnpE2E.bernoulliWeight_nonneg
#check @ChiGnpE2E.powersetExp_insert
#print axioms ChiGnpE2E.powersetExp_insert
#check @ChiGnpE2E.sum_bernoulliWeight
#print axioms ChiGnpE2E.sum_bernoulliWeight
#check @ChiGnpE2E.sum_bernoulliWeight_cylinder
#print axioms ChiGnpE2E.sum_bernoulliWeight_cylinder
#check @ChiGnpE2E.harris_fkg_powerset
#print axioms ChiGnpE2E.harris_fkg_powerset
#check @ChiGnpE2E.gnpWeight_eq_bernoulliWeight
#print axioms ChiGnpE2E.gnpWeight_eq_bernoulliWeight
#check @ChiGnpE2E.gnpExp_eq_powersetExp
#print axioms ChiGnpE2E.gnpExp_eq_powersetExp
#check @ChiGnpE2E.gnpWeight_nonneg
#print axioms ChiGnpE2E.gnpWeight_nonneg
#check @ChiGnpE2E.gnpProb_eq_exp_indicator
#print axioms ChiGnpE2E.gnpProb_eq_exp_indicator
#check @ChiGnpE2E.gnpProb_univ
#print axioms ChiGnpE2E.gnpProb_univ
#check @ChiGnpE2E.sum_gnpWeight
#print axioms ChiGnpE2E.sum_gnpWeight
#check @ChiGnpE2E.gnpProb_nonneg
#print axioms ChiGnpE2E.gnpProb_nonneg
#check @ChiGnpE2E.gnpProb_mono
#print axioms ChiGnpE2E.gnpProb_mono
#check @ChiGnpE2E.gnpProb_le_one
#print axioms ChiGnpE2E.gnpProb_le_one
#check @ChiGnpE2E.gnpProb_compl
#print axioms ChiGnpE2E.gnpProb_compl
#check @ChiGnpE2E.gnpProb_union_le
#print axioms ChiGnpE2E.gnpProb_union_le
#check @ChiGnpE2E.gnpExp_const
#print axioms ChiGnpE2E.gnpExp_const
#check @ChiGnpE2E.gnpExp_add
#print axioms ChiGnpE2E.gnpExp_add
#check @ChiGnpE2E.gnpExp_mul_const
#print axioms ChiGnpE2E.gnpExp_mul_const
#check @ChiGnpE2E.gnpExp_nonneg
#print axioms ChiGnpE2E.gnpExp_nonneg
#check @ChiGnpE2E.gnpExp_mono
#print axioms ChiGnpE2E.gnpExp_mono
#check @ChiGnpE2E.gnpCov_eq_exp_mul_sub
#print axioms ChiGnpE2E.gnpCov_eq_exp_mul_sub
#check @ChiGnpE2E.gnpCov_add_left
#print axioms ChiGnpE2E.gnpCov_add_left
#check @ChiGnpE2E.gnpCov_sum_right
#print axioms ChiGnpE2E.gnpCov_sum_right
#check @ChiGnpE2E.gnpVar_nonneg
#print axioms ChiGnpE2E.gnpVar_nonneg
#check @ChiGnpE2E.gnpCov_sq_le_var_mul_var
#print axioms ChiGnpE2E.gnpCov_sq_le_var_mul_var
#check @ChiGnpE2E.card_graphsWithEdges
#print axioms ChiGnpE2E.card_graphsWithEdges
#check @ChiGnpE2E.gnmProb_eq_exp_indicator
#print axioms ChiGnpE2E.gnmProb_eq_exp_indicator
#check @ChiGnpE2E.gnmProb_nonneg
#print axioms ChiGnpE2E.gnmProb_nonneg
#check @ChiGnpE2E.gnmProb_mono
#print axioms ChiGnpE2E.gnmProb_mono
#check @ChiGnpE2E.gnmProb_univ
#print axioms ChiGnpE2E.gnmProb_univ
#check @ChiGnpE2E.gnmProb_le_one
#print axioms ChiGnpE2E.gnmProb_le_one
#check @ChiGnpE2E.gnmProb_union_le
#print axioms ChiGnpE2E.gnmProb_union_le
#check @ChiGnpE2E.gnpProb_edgeCard_eq
#print axioms ChiGnpE2E.gnpProb_edgeCard_eq
#check @ChiGnpE2E.gnpExp_eq_sum_gnmExp
#print axioms ChiGnpE2E.gnpExp_eq_sum_gnmExp
#check @ChiGnpE2E.gnpProb_eq_sum_gnmProb
#print axioms ChiGnpE2E.gnpProb_eq_sum_gnmProb
#check @ChiGnpE2E.gnpExp_markov
#print axioms ChiGnpE2E.gnpExp_markov
#check @ChiGnpE2E.gnmExp_markov
#print axioms ChiGnpE2E.gnmExp_markov
#check @ChiGnpE2E.gnpExp_paley_zygmund
#print axioms ChiGnpE2E.gnpExp_paley_zygmund
#check @ChiGnpE2E.gnmExp_paley_zygmund
#print axioms ChiGnpE2E.gnmExp_paley_zygmund
#check @ChiGnpE2E.gnpProb_sub_edges
#print axioms ChiGnpE2E.gnpProb_sub_edges
#check @ChiGnpE2E.gnmProb_sub_edges
#print axioms ChiGnpE2E.gnmProb_sub_edges
#check @ChiGnpE2E.harris_fkg_exp_increasing
#print axioms ChiGnpE2E.harris_fkg_exp_increasing
#check @ChiGnpE2E.harris_fkg_exp_decreasing
#print axioms ChiGnpE2E.harris_fkg_exp_decreasing
#check @ChiGnpE2E.harris_fkg_cov_increasing
#print axioms ChiGnpE2E.harris_fkg_cov_increasing
#check @ChiGnpE2E.harris_fkg_cov_decreasing
#print axioms ChiGnpE2E.harris_fkg_cov_decreasing
#check @ChiGnpE2E.harris_fkg_increasing
#print axioms ChiGnpE2E.harris_fkg_increasing
#check @ChiGnpE2E.harris_fkg_decreasing
#print axioms ChiGnpE2E.harris_fkg_decreasing
#check @ChiGnpE2E.harris_fkg_decreasing_increasing
#print axioms ChiGnpE2E.harris_fkg_decreasing_increasing

-- Module 2: `ChiGnpE2E.ColoringBridge` (38 theorems)
#check @ChiGnpE2E.isIndepSet_iff_mathlib
#print axioms ChiGnpE2E.isIndepSet_iff_mathlib
#check @ChiGnpE2E.isIndepSet_antitone
#print axioms ChiGnpE2E.isIndepSet_antitone
#check @ChiGnpE2E.indepEdges_subset_edgePairs
#print axioms ChiGnpE2E.indepEdges_subset_edgePairs
#check @ChiGnpE2E.mem_indepEdges_iff
#print axioms ChiGnpE2E.mem_indepEdges_iff
#check @ChiGnpE2E.card_indepEdges
#print axioms ChiGnpE2E.card_indepEdges
#check @ChiGnpE2E.isIndepSet_iff_disjoint_edgeFinset
#print axioms ChiGnpE2E.isIndepSet_iff_disjoint_edgeFinset
#check @ChiGnpE2E.gnpProb_isIndepSet
#print axioms ChiGnpE2E.gnpProb_isIndepSet
#check @ChiGnpE2E.gnmProb_isIndepSet
#print axioms ChiGnpE2E.gnmProb_isIndepSet
#check @ChiGnpE2E.indepSetCount_eq_sum_indicator
#print axioms ChiGnpE2E.indepSetCount_eq_sum_indicator
#check @ChiGnpE2E.indepSetCount_antitone
#print axioms ChiGnpE2E.indepSetCount_antitone
#check @ChiGnpE2E.gnpExp_indepSetCount
#print axioms ChiGnpE2E.gnpExp_indepSetCount
#check @ChiGnpE2E.gnmExp_indepSetCount
#print axioms ChiGnpE2E.gnmExp_indepSetCount
#check @ChiGnpE2E.monoEdges_subset_edgePairs
#print axioms ChiGnpE2E.monoEdges_subset_edgePairs
#check @ChiGnpE2E.card_monoEdges
#print axioms ChiGnpE2E.card_monoEdges
#check @ChiGnpE2E.isProperMap_antitone
#print axioms ChiGnpE2E.isProperMap_antitone
#check @ChiGnpE2E.isProperMap_iff_disjoint_monoEdges
#print axioms ChiGnpE2E.isProperMap_iff_disjoint_monoEdges
#check @ChiGnpE2E.gnpProb_isProperMap
#print axioms ChiGnpE2E.gnpProb_isProperMap
#check @ChiGnpE2E.gnmProb_isProperMap
#print axioms ChiGnpE2E.gnmProb_isProperMap
#check @ChiGnpE2E.card_coloring_eq_sum_proper
#print axioms ChiGnpE2E.card_coloring_eq_sum_proper
#check @ChiGnpE2E.gnpExp_card_coloring
#print axioms ChiGnpE2E.gnpExp_card_coloring
#check @ChiGnpE2E.gnmExp_card_coloring
#print axioms ChiGnpE2E.gnmExp_card_coloring
#check @ChiGnpE2E.chromaticNumber_le_iff_colorable_bridge
#print axioms ChiGnpE2E.chromaticNumber_le_iff_colorable_bridge
#check @ChiGnpE2E.colorable_iff_card_coloring_pos
#print axioms ChiGnpE2E.colorable_iff_card_coloring_pos
#check @ChiGnpE2E.colorable_antitone
#print axioms ChiGnpE2E.colorable_antitone
#check @ChiGnpE2E.coloringCount_antitone
#print axioms ChiGnpE2E.coloringCount_antitone
#check @ChiGnpE2E.isIndepSet_colorClassFinset
#print axioms ChiGnpE2E.isIndepSet_colorClassFinset
#check @ChiGnpE2E.colorable_imp_card_le_mul_indep
#print axioms ChiGnpE2E.colorable_imp_card_le_mul_indep
#check @ChiGnpE2E.colorable_subset_partition_indep
#print axioms ChiGnpE2E.colorable_subset_partition_indep
#check @ChiGnpE2E.clique_le_of_colorable
#print axioms ChiGnpE2E.clique_le_of_colorable
#check @ChiGnpE2E.exists_surjective_properMap_of_bounded
#print axioms ChiGnpE2E.exists_surjective_properMap_of_bounded
#check @ChiGnpE2E.factorial_le_card_coloring_of_colorable
#print axioms ChiGnpE2E.factorial_le_card_coloring_of_colorable
#check @ChiGnpE2E.gnpProb_colorable_le_exp_card_coloring
#print axioms ChiGnpE2E.gnpProb_colorable_le_exp_card_coloring
#check @ChiGnpE2E.gnmProb_colorable_le_exp_card_coloring
#print axioms ChiGnpE2E.gnmProb_colorable_le_exp_card_coloring
#check @ChiGnpE2E.gnpProb_chromaticNumber_le_exp_unordered
#print axioms ChiGnpE2E.gnpProb_chromaticNumber_le_exp_unordered
#check @ChiGnpE2E.gnmProb_chromaticNumber_le_exp_unordered
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_le_exp_unordered
#check @ChiGnpE2E.harris_fkg_colorable_existsIndepSet
#print axioms ChiGnpE2E.harris_fkg_colorable_existsIndepSet
#check @ChiGnpE2E.harris_fkg_colorable_noIndepSet_le
#print axioms ChiGnpE2E.harris_fkg_colorable_noIndepSet_le
#check @ChiGnpE2E.harris_fkg_coloringCount_indepSetCount_cov_nonneg
#print axioms ChiGnpE2E.harris_fkg_coloringCount_indepSetCount_cov_nonneg

-- Module 3: `ChiGnpE2E.Theorem13Start` (26 theorems)
#check @ChiGnpE2E.coloringSubsetCount_eq_sum_indicator
#print axioms ChiGnpE2E.coloringSubsetCount_eq_sum_indicator
#check @ChiGnpE2E.coloringSubsetCount_antitone
#print axioms ChiGnpE2E.coloringSubsetCount_antitone
#check @ChiGnpE2E.gnpExp_coloringSubsetCount
#print axioms ChiGnpE2E.gnpExp_coloringSubsetCount
#check @ChiGnpE2E.gnmExp_coloringSubsetCount
#print axioms ChiGnpE2E.gnmExp_coloringSubsetCount
#check @ChiGnpE2E.card_le_of_isIndepSet_of_indepSetCount_zero
#print axioms ChiGnpE2E.card_le_of_isIndepSet_of_indepSetCount_zero
#check @ChiGnpE2E.factorial_le_truncatedColoringCount_of_no_large_indep
#print axioms ChiGnpE2E.factorial_le_truncatedColoringCount_of_no_large_indep
#check @ChiGnpE2E.gnpProb_chromaticNumber_le_bounded_classes
#print axioms ChiGnpE2E.gnpProb_chromaticNumber_le_bounded_classes
#check @ChiGnpE2E.gnmProb_chromaticNumber_le_bounded_classes
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_le_bounded_classes
#check @ChiGnpE2E.sigma_mk_sigmaCastFin
#print axioms ChiGnpE2E.sigma_mk_sigmaCastFin
#check @ChiGnpE2E.sigmaCastFin_eq_of_eq
#print axioms ChiGnpE2E.sigmaCastFin_eq_of_eq
#check @ChiGnpE2E.sigma_right_inv_aux
#print axioms ChiGnpE2E.sigma_right_inv_aux
#check @ChiGnpE2E.card_maps_with_profile_mul_prod_factorial
#print axioms ChiGnpE2E.card_maps_with_profile_mul_prod_factorial
#check @ChiGnpE2E.gnpExp_truncatedColoringCount_le_tilted_pow
#print axioms ChiGnpE2E.gnpExp_truncatedColoringCount_le_tilted_pow
#check @ChiGnpE2E.withClassCount_eq_zero_of_not_isIndepSet
#print axioms ChiGnpE2E.withClassCount_eq_zero_of_not_isIndepSet
#check @ChiGnpE2E.coloringSubsetCount_eq_with_add_without
#print axioms ChiGnpE2E.coloringSubsetCount_eq_with_add_without
#check @ChiGnpE2E.withoutClassCount_antitone
#print axioms ChiGnpE2E.withoutClassCount_antitone
#check @ChiGnpE2E.sum_withClassCount_sandwich
#print axioms ChiGnpE2E.sum_withClassCount_sandwich
#check @ChiGnpE2E.gnp_universal_coloring_second_moment_explosion
#print axioms ChiGnpE2E.gnp_universal_coloring_second_moment_explosion
#check @ChiGnpE2E.gnm_universal_coloring_second_moment_explosion
#print axioms ChiGnpE2E.gnm_universal_coloring_second_moment_explosion
#check @ChiGnpE2E.gnp_coloringSubset_cov_indepSet_lower_bound
#print axioms ChiGnpE2E.gnp_coloringSubset_cov_indepSet_lower_bound
#check @ChiGnpE2E.gnp_coloringSubset_var_lower_bound
#print axioms ChiGnpE2E.gnp_coloringSubset_var_lower_bound
#check @ChiGnpE2E.indepEdges_inter
#print axioms ChiGnpE2E.indepEdges_inter
#check @ChiGnpE2E.gnpProb_isIndepSet_and
#print axioms ChiGnpE2E.gnpProb_isIndepSet_and
#check @ChiGnpE2E.gnpCov_isIndepSet
#print axioms ChiGnpE2E.gnpCov_isIndepSet
#check @ChiGnpE2E.gnpCov_isIndepSet_eq_zero_of_inter_le_one
#print axioms ChiGnpE2E.gnpCov_isIndepSet_eq_zero_of_inter_le_one
#check @ChiGnpE2E.gnpVar_indepSetCount_eq_sum_overlap
#print axioms ChiGnpE2E.gnpVar_indepSetCount_eq_sum_overlap

-- Module 4: `ChiGnpE2E.Asymptotics` (48 theorems)
#check @ChiGnpE2E.choose_two_cast
#print axioms ChiGnpE2E.choose_two_cast
#check @ChiGnpE2E.log_one_sub_le
#print axioms ChiGnpE2E.log_one_sub_le
#check @ChiGnpE2E.log_one_add_le
#print axioms ChiGnpE2E.log_one_add_le
#check @ChiGnpE2E.log_one_sub_le_quad
#print axioms ChiGnpE2E.log_one_sub_le_quad
#check @ChiGnpE2E.le_log_one_sub_quad
#print axioms ChiGnpE2E.le_log_one_sub_quad
#check @ChiGnpE2E.le_log_one_add_quad
#print axioms ChiGnpE2E.le_log_one_add_quad
#check @ChiGnpE2E.abs_cos_sub_one_add_sq_div_two_le
#print axioms ChiGnpE2E.abs_cos_sub_one_add_sq_div_two_le
#check @ChiGnpE2E.abs_sin_sub_le
#print axioms ChiGnpE2E.abs_sin_sub_le
#check @ChiGnpE2E.norm_cexp_I_mul_sub_quad_le
#print axioms ChiGnpE2E.norm_cexp_I_mul_sub_quad_le
#check @ChiGnpE2E.norm_pow_sub_pow_le
#print axioms ChiGnpE2E.norm_pow_sub_pow_le
#check @ChiGnpE2E.log_stirlingSeq_sub_log_sqrt_pi_le
#print axioms ChiGnpE2E.log_stirlingSeq_sub_log_sqrt_pi_le
#check @ChiGnpE2E.log_factorial_le_robbins
#print axioms ChiGnpE2E.log_factorial_le_robbins
#check @ChiGnpE2E.factorial_le_robbins
#print axioms ChiGnpE2E.factorial_le_robbins
#check @ChiGnpE2E.choose_le_pow_div_factorial
#print axioms ChiGnpE2E.choose_le_pow_div_factorial
#check @ChiGnpE2E.pow_sub_le_descFactorial
#print axioms ChiGnpE2E.pow_sub_le_descFactorial
#check @ChiGnpE2E.pow_sub_div_factorial_le_choose
#print axioms ChiGnpE2E.pow_sub_div_factorial_le_choose
#check @ChiGnpE2E.factorial_le_pow_mul_factorial_sub
#print axioms ChiGnpE2E.factorial_le_pow_mul_factorial_sub
#check @ChiGnpE2E.choose_le_stirling
#print axioms ChiGnpE2E.choose_le_stirling
#check @ChiGnpE2E.log_choose_le_stirling
#print axioms ChiGnpE2E.log_choose_le_stirling
#check @ChiGnpE2E.le_log_choose_robbins
#print axioms ChiGnpE2E.le_log_choose_robbins
#check @ChiGnpE2E.choose_sub_div_choose_le_pow
#print axioms ChiGnpE2E.choose_sub_div_choose_le_pow
#check @ChiGnpE2E.powersetExp_card
#print axioms ChiGnpE2E.powersetExp_card
#check @ChiGnpE2E.powersetExp_card_var
#print axioms ChiGnpE2E.powersetExp_card_var
#check @ChiGnpE2E.powersetExp_exp_card
#print axioms ChiGnpE2E.powersetExp_exp_card
#check @ChiGnpE2E.gnpExp_edgeCard
#print axioms ChiGnpE2E.gnpExp_edgeCard
#check @ChiGnpE2E.gnpVar_edgeCard
#print axioms ChiGnpE2E.gnpVar_edgeCard
#check @ChiGnpE2E.gnpExp_exp_edgeCard
#print axioms ChiGnpE2E.gnpExp_exp_edgeCard
#check @ChiGnpE2E.gnpProb_chebyshev
#print axioms ChiGnpE2E.gnpProb_chebyshev
#check @ChiGnpE2E.gnpProb_edgeCard_dev_chebyshev
#print axioms ChiGnpE2E.gnpProb_edgeCard_dev_chebyshev
#check @ChiGnpE2E.gnpProb_edgeCard_upper_chernoff
#print axioms ChiGnpE2E.gnpProb_edgeCard_upper_chernoff
#check @ChiGnpE2E.gnpProb_edgeCard_lower_chernoff
#print axioms ChiGnpE2E.gnpProb_edgeCard_lower_chernoff
#check @ChiGnpE2E.tendsto_gnpProb_edgeCard_window
#print axioms ChiGnpE2E.tendsto_gnpProb_edgeCard_window
#check @ChiGnpE2E.card_powersetCard_inter_card_eq
#print axioms ChiGnpE2E.card_powersetCard_inter_card_eq
#check @ChiGnpE2E.gnpVar_indepSetCount_eq_exp_mul_sum_ell
#print axioms ChiGnpE2E.gnpVar_indepSetCount_eq_exp_mul_sum_ell
#check @ChiGnpE2E.tendsto_log_nat_atTop
#print axioms ChiGnpE2E.tendsto_log_nat_atTop
#check @ChiGnpE2E.tendsto_log_log_nat_atTop
#print axioms ChiGnpE2E.tendsto_log_log_nat_atTop
#check @ChiGnpE2E.tendsto_omegaSeq_atTop
#print axioms ChiGnpE2E.tendsto_omegaSeq_atTop
#check @ChiGnpE2E.omegaSeq_le_log_log
#print axioms ChiGnpE2E.omegaSeq_le_log_log
#check @ChiGnpE2E.tendsto_log_pow_div_rpow_zero
#print axioms ChiGnpE2E.tendsto_log_pow_div_rpow_zero
#check @ChiGnpE2E.tendsto_log_log_div_log_zero
#print axioms ChiGnpE2E.tendsto_log_log_div_log_zero
#check @ChiGnpE2E.alphaPlus_spec_eventually
#print axioms ChiGnpE2E.alphaPlus_spec_eventually
#check @ChiGnpE2E.tendsto_gnpExp_indepSetCount_alphaPlus_succ
#print axioms ChiGnpE2E.tendsto_gnpExp_indepSetCount_alphaPlus_succ
#check @ChiGnpE2E.alphaPlus_upper_eventually
#print axioms ChiGnpE2E.alphaPlus_upper_eventually
#check @ChiGnpE2E.alphaPlus_lower_eventually
#print axioms ChiGnpE2E.alphaPlus_lower_eventually
#check @ChiGnpE2E.alphaPlus_exp_le_n_eventually
#print axioms ChiGnpE2E.alphaPlus_exp_le_n_eventually
#check @ChiGnpE2E.alphaPlus_asymptotics_eventually
#print axioms ChiGnpE2E.alphaPlus_asymptotics_eventually
#check @ChiGnpE2E.choose_overlap_ratio_le
#print axioms ChiGnpE2E.choose_overlap_ratio_le
#check @ChiGnpE2E.tendsto_gnpVar_div_gnpExp_indepSetCount_alphaPlus
#print axioms ChiGnpE2E.tendsto_gnpVar_div_gnpExp_indepSetCount_alphaPlus

-- Module 5: `ChiGnpE2E.TiltedLocalCLT` (45 theorems)
#check @ChiGnpE2E.charFn_continuous
#print axioms ChiGnpE2E.charFn_continuous
#check @ChiGnpE2E.charFn_norm_le_one
#print axioms ChiGnpE2E.charFn_norm_le_one
#check @ChiGnpE2E.integral_cexp_I_mul_int
#print axioms ChiGnpE2E.integral_cexp_I_mul_int
#check @ChiGnpE2E.sumProb_eq_fourier_integral
#print axioms ChiGnpE2E.sumProb_eq_fourier_integral
#check @ChiGnpE2E.sumProb_eq_re_fourier_integral
#print axioms ChiGnpE2E.sumProb_eq_re_fourier_integral
#check @ChiGnpE2E.sumProb_le_fourier_norm_integral
#print axioms ChiGnpE2E.sumProb_le_fourier_norm_integral
#check @ChiGnpE2E.norm_one_sub_cexp_I
#print axioms ChiGnpE2E.norm_one_sub_cexp_I
#check @ChiGnpE2E.two_div_pi_mul_abs_le_abs_sin
#print axioms ChiGnpE2E.two_div_pi_mul_abs_le_abs_sin
#check @ChiGnpE2E.unimodal_charFn_norm_le
#print axioms ChiGnpE2E.unimodal_charFn_norm_le
#check @ChiGnpE2E.symmetrized_charFn_norm_le
#print axioms ChiGnpE2E.symmetrized_charFn_norm_le
#check @ChiGnpE2E.integral_exp_neg_mul
#print axioms ChiGnpE2E.integral_exp_neg_mul
#check @ChiGnpE2E.integral_exp_neg_mul_sq_le
#print axioms ChiGnpE2E.integral_exp_neg_mul_sq_le
#check @ChiGnpE2E.integral_exp_neg_mul_sq_tail_le
#print axioms ChiGnpE2E.integral_exp_neg_mul_sq_tail_le
#check @ChiGnpE2E.uniform_lclt_upper
#print axioms ChiGnpE2E.uniform_lclt_upper
#check @ChiGnpE2E.centered_charFn_taylor_le
#print axioms ChiGnpE2E.centered_charFn_taylor_le
#check @ChiGnpE2E.abs_one_sub_sub_exp_neg_le
#print axioms ChiGnpE2E.abs_one_sub_sub_exp_neg_le
#check @ChiGnpE2E.uniform_lclt_lower
#print axioms ChiGnpE2E.uniform_lclt_lower
#check @ChiGnpE2E.tiltedWeight_pos
#print axioms ChiGnpE2E.tiltedWeight_pos
#check @ChiGnpE2E.tiltedZ_pos
#print axioms ChiGnpE2E.tiltedZ_pos
#check @ChiGnpE2E.tiltedPMF_nonneg
#print axioms ChiGnpE2E.tiltedPMF_nonneg
#check @ChiGnpE2E.tiltedPMF_sum_eq_one
#print axioms ChiGnpE2E.tiltedPMF_sum_eq_one
#check @ChiGnpE2E.tiltedWeight_eq_one_sub_p
#print axioms ChiGnpE2E.tiltedWeight_eq_one_sub_p
#check @ChiGnpE2E.sum_boundedColorings_profile_eq_tilted
#print axioms ChiGnpE2E.sum_boundedColorings_profile_eq_tilted
#check @ChiGnpE2E.gnpExp_truncatedColoringCount_eq_tilted
#print axioms ChiGnpE2E.gnpExp_truncatedColoringCount_eq_tilted
#check @ChiGnpE2E.gnpExp_card_coloring_eq_tilted
#print axioms ChiGnpE2E.gnpExp_card_coloring_eq_tilted
#check @ChiGnpE2E.gnpExp_sum_withClassCount_eq_tilted
#print axioms ChiGnpE2E.gnpExp_sum_withClassCount_eq_tilted
#check @ChiGnpE2E.gnpExp_zeroClassCount_eq_tilted
#print axioms ChiGnpE2E.gnpExp_zeroClassCount_eq_tilted
#check @ChiGnpE2E.exists_tiltedMean_eq
#print axioms ChiGnpE2E.exists_tiltedMean_eq
#check @ChiGnpE2E.log_tiltedWeight
#print axioms ChiGnpE2E.log_tiltedWeight
#check @ChiGnpE2E.log_tiltedWeight_step
#print axioms ChiGnpE2E.log_tiltedWeight_step
#check @ChiGnpE2E.tiltedWeight_discrete_log_concave
#print axioms ChiGnpE2E.tiltedWeight_discrete_log_concave
#check @ChiGnpE2E.exists_tiltedMode
#print axioms ChiGnpE2E.exists_tiltedMode
#check @ChiGnpE2E.tiltedWeight_add_le
#print axioms ChiGnpE2E.tiltedWeight_add_le
#check @ChiGnpE2E.tiltedWeight_sub_le
#print axioms ChiGnpE2E.tiltedWeight_sub_le
#check @ChiGnpE2E.tiltedWeight_add_ge
#print axioms ChiGnpE2E.tiltedWeight_add_ge
#check @ChiGnpE2E.gaussian_tail_moment_sums_le
#print axioms ChiGnpE2E.gaussian_tail_moment_sums_le
#check @ChiGnpE2E.tiltedPMF_moments_and_peak
#print axioms ChiGnpE2E.tiltedPMF_moments_and_peak
#check @ChiGnpE2E.tiltedPMF_point_lower_core
#print axioms ChiGnpE2E.tiltedPMF_point_lower_core
#check @ChiGnpE2E.tiltedPMF_charFn_bounds
#print axioms ChiGnpE2E.tiltedPMF_charFn_bounds
#check @ChiGnpE2E.tiltedPMF_master_lclt_hypotheses
#print axioms ChiGnpE2E.tiltedPMF_master_lclt_hypotheses
#check @ChiGnpE2E.deleteAtomPMF_charFn_high_le
#print axioms ChiGnpE2E.deleteAtomPMF_charFn_high_le
#check @ChiGnpE2E.deleteAtomPMF_tilted_charFn_mid_le
#print axioms ChiGnpE2E.deleteAtomPMF_tilted_charFn_mid_le
#check @ChiGnpE2E.tiltedPMF_lclt_upper
#print axioms ChiGnpE2E.tiltedPMF_lclt_upper
#check @ChiGnpE2E.tiltedPMF_lclt_lower
#print axioms ChiGnpE2E.tiltedPMF_lclt_lower
#check @ChiGnpE2E.deleteAtomPMF_tilted_lclt_upper
#print axioms ChiGnpE2E.deleteAtomPMF_tilted_lclt_upper

-- Module 6: `ChiGnpE2E.Theorem13EndToEnd` (36 theorems)
#check @ChiGnpE2E.gnpExp_div_const
#print axioms ChiGnpE2E.gnpExp_div_const
#check @ChiGnpE2E.Z_all_gnp_eq_div_factorial
#print axioms ChiGnpE2E.Z_all_gnp_eq_div_factorial
#check @ChiGnpE2E.Z_trunc_gnp_eq_div_factorial
#print axioms ChiGnpE2E.Z_trunc_gnp_eq_div_factorial
#check @ChiGnpE2E.Z_trunc_gnp_le_Z_all_gnp
#print axioms ChiGnpE2E.Z_trunc_gnp_le_Z_all_gnp
#check @ChiGnpE2E.factorial_le_truncatedColoringCount_self
#print axioms ChiGnpE2E.factorial_le_truncatedColoringCount_self
#check @ChiGnpE2E.one_le_Z_trunc_gnp_self
#print axioms ChiGnpE2E.one_le_Z_trunc_gnp_self
#check @ChiGnpE2E.one_le_Z_all_gnp_self
#print axioms ChiGnpE2E.one_le_Z_all_gnp_self
#check @ChiGnpE2E.K_all_gnp_spec
#print axioms ChiGnpE2E.K_all_gnp_spec
#check @ChiGnpE2E.K_trunc_gnp_spec
#print axioms ChiGnpE2E.K_trunc_gnp_spec
#check @ChiGnpE2E.K_all_gnp_le_K_trunc_gnp
#print axioms ChiGnpE2E.K_all_gnp_le_K_trunc_gnp
#check @ChiGnpE2E.sum_card_colorClassFinset
#print axioms ChiGnpE2E.sum_card_colorClassFinset
#check @ChiGnpE2E.Z_all_gnp_le_jensen
#print axioms ChiGnpE2E.Z_all_gnp_le_jensen
#check @ChiGnpE2E.Z_trunc_gnp_ge_equitable
#print axioms ChiGnpE2E.Z_trunc_gnp_ge_equitable
#check @ChiGnpE2E.tilted_mode_lower_of_mean
#print axioms ChiGnpE2E.tilted_mode_lower_of_mean
#check @ChiGnpE2E.tilted_mode_left_tail_small_step
#print axioms ChiGnpE2E.tilted_mode_left_tail_small_step
#check @ChiGnpE2E.tilted_mode_left_tail_large_step
#print axioms ChiGnpE2E.tilted_mode_left_tail_large_step
#check @ChiGnpE2E.tilted_mode_interior_of_mean
#print axioms ChiGnpE2E.tilted_mode_interior_of_mean
#check @ChiGnpE2E.alphaPlus_log_balance_eventually
#print axioms ChiGnpE2E.alphaPlus_log_balance_eventually
#check @ChiGnpE2E.K_trunc_gnp_le_ceil_helper
#print axioms ChiGnpE2E.K_trunc_gnp_le_ceil_helper
#check @ChiGnpE2E.K_range_pointwise_bounds
#print axioms ChiGnpE2E.K_range_pointwise_bounds
#check @ChiGnpE2E.K_thresholds_asymptotics_eventually
#print axioms ChiGnpE2E.K_thresholds_asymptotics_eventually
#check @ChiGnpE2E.offset_k_asymptotics_eventually
#print axioms ChiGnpE2E.offset_k_asymptotics_eventually
#check @ChiGnpE2E.tilted_saddle_package
#print axioms ChiGnpE2E.tilted_saddle_package
#check @ChiGnpE2E.tiltedPMF_tail_sandwich
#print axioms ChiGnpE2E.tiltedPMF_tail_sandwich
#check @ChiGnpE2E.gnmProb_compl
#print axioms ChiGnpE2E.gnmProb_compl
#check @ChiGnpE2E.expectedClassCount_alphaPlus_bounds_eventually
#print axioms ChiGnpE2E.expectedClassCount_alphaPlus_bounds_eventually
#check @ChiGnpE2E.main_thm_1_3_part3_below
#print axioms ChiGnpE2E.main_thm_1_3_part3_below
#check @ChiGnpE2E.main_thm_1_3_part3_above
#print axioms ChiGnpE2E.main_thm_1_3_part3_above
#check @ChiGnpE2E.gnpVar_div_exp_sq_div_const
#print axioms ChiGnpE2E.gnpVar_div_exp_sq_div_const
#check @ChiGnpE2E.main_thm_1_3_part4_ratio_gnp
#print axioms ChiGnpE2E.main_thm_1_3_part4_ratio_gnp
#check @ChiGnpE2E.main_thm_1_3_part4_gt_four_gnp
#print axioms ChiGnpE2E.main_thm_1_3_part4_gt_four_gnp
#check @ChiGnpE2E.choose_sub_div_choose_le_exp_mul_pow
#print axioms ChiGnpE2E.choose_sub_div_choose_le_exp_mul_pow
#check @ChiGnpE2E.gnpExp_truncated_shift_tendsto_zero
#print axioms ChiGnpE2E.gnpExp_truncated_shift_tendsto_zero
#check @ChiGnpE2E.main_thm_1_3_part1_gnp
#print axioms ChiGnpE2E.main_thm_1_3_part1_gnp
#check @ChiGnpE2E.main_thm_1_3_part1_gnm
#print axioms ChiGnpE2E.main_thm_1_3_part1_gnm
#check @ChiGnpE2E.main_thm_1_3_part2_gnp
#print axioms ChiGnpE2E.main_thm_1_3_part2_gnp

-- Module 7: `ChiGnpE2E.Engine1EquitableSecondMoment` (64 theorems)
#check @ChiGnpE2E.equitable_class_counts
#print axioms ChiGnpE2E.equitable_class_counts
#check @ChiGnpE2E.card_monoEdges_of_equitable
#print axioms ChiGnpE2E.card_monoEdges_of_equitable
#check @ChiGnpE2E.equitable_sum_sq_dev_le
#print axioms ChiGnpE2E.equitable_sum_sq_dev_le
#check @ChiGnpE2E.equitableColorings_subset_tameColorings
#print axioms ChiGnpE2E.equitableColorings_subset_tameColorings
#check @ChiGnpE2E.card_equitableColorings_mul_factorial
#print axioms ChiGnpE2E.card_equitableColorings_mul_factorial
#check @ChiGnpE2E.sum_overlapMatrix_col
#print axioms ChiGnpE2E.sum_overlapMatrix_col
#check @ChiGnpE2E.sum_overlapMatrix_row
#print axioms ChiGnpE2E.sum_overlapMatrix_row
#check @ChiGnpE2E.sum_overlapMatrix_total
#print axioms ChiGnpE2E.sum_overlapMatrix_total
#check @ChiGnpE2E.overlapMatrix_row_col_of_equitable
#print axioms ChiGnpE2E.overlapMatrix_row_col_of_equitable
#check @ChiGnpE2E.card_monoEdges_inter_eq_overlapBadEdges
#print axioms ChiGnpE2E.card_monoEdges_inter_eq_overlapBadEdges
#check @ChiGnpE2E.card_monoEdges_union
#print axioms ChiGnpE2E.card_monoEdges_union
#check @ChiGnpE2E.overlapBadEdges_le_monoEdges
#print axioms ChiGnpE2E.overlapBadEdges_le_monoEdges
#check @ChiGnpE2E.gnpProb_isProperMap_and
#print axioms ChiGnpE2E.gnpProb_isProperMap_and
#check @ChiGnpE2E.gnmProb_isProperMap_and
#print axioms ChiGnpE2E.gnmProb_isProperMap_and
#check @ChiGnpE2E.gnpExp_coloringSubsetCount_sq
#print axioms ChiGnpE2E.gnpExp_coloringSubsetCount_sq
#check @ChiGnpE2E.gnmExp_coloringSubsetCount_sq
#print axioms ChiGnpE2E.gnmExp_coloringSubsetCount_sq
#check @ChiGnpE2E.gnpExp_equitableColoringCount
#print axioms ChiGnpE2E.gnpExp_equitableColoringCount
#check @ChiGnpE2E.gnmExp_equitableColoringCount
#print axioms ChiGnpE2E.gnmExp_equitableColoringCount
#check @ChiGnpE2E.gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio
#print axioms ChiGnpE2E.gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio
#check @ChiGnpE2E.gnm_coloringSubset_second_moment_ratio_eq
#print axioms ChiGnpE2E.gnm_coloringSubset_second_moment_ratio_eq
#check @ChiGnpE2E.gnm_equitable_second_moment_ratio_eq
#print axioms ChiGnpE2E.gnm_equitable_second_moment_ratio_eq
#check @ChiGnpE2E.gnpProb_chromaticNumber_le_of_second_moment
#print axioms ChiGnpE2E.gnpProb_chromaticNumber_le_of_second_moment
#check @ChiGnpE2E.gnmProb_chromaticNumber_le_of_second_moment
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_le_of_second_moment
#check @ChiGnpE2E.gnmProb_equitable_chromaticNumber_le_of_second_moment
#print axioms ChiGnpE2E.gnmProb_equitable_chromaticNumber_le_of_second_moment
#check @ChiGnpE2E.gnmExp_div_const
#print axioms ChiGnpE2E.gnmExp_div_const
#check @ChiGnpE2E.Z_all_gnm_eq_div_factorial
#print axioms ChiGnpE2E.Z_all_gnm_eq_div_factorial
#check @ChiGnpE2E.one_le_Z_all_gnm_self
#print axioms ChiGnpE2E.one_le_Z_all_gnm_self
#check @ChiGnpE2E.K_gnm_spec
#print axioms ChiGnpE2E.K_gnm_spec
#check @ChiGnpE2E.Z_all_gnm_antitone_m
#print axioms ChiGnpE2E.Z_all_gnm_antitone_m
#check @ChiGnpE2E.K_gnm_monotone_m
#print axioms ChiGnpE2E.K_gnm_monotone_m
#check @ChiGnpE2E.gnmProb_chromaticNumber_ge_K_gnm
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_ge_K_gnm
#check @ChiGnpE2E.gnpProb_chromaticNumber_ge_K_gnm_window
#print axioms ChiGnpE2E.gnpProb_chromaticNumber_ge_K_gnm_window
#check @ChiGnpE2E.Z_all_gnm_le_jensen
#print axioms ChiGnpE2E.Z_all_gnm_le_jensen
#check @ChiGnpE2E.main_first_moment_lower_gnm
#print axioms ChiGnpE2E.main_first_moment_lower_gnm
#check @ChiGnpE2E.main_first_moment_lower_gnp
#print axioms ChiGnpE2E.main_first_moment_lower_gnp
#check @ChiGnpE2E.choose_sq_ge_choose_pred_mul_succ
#print axioms ChiGnpE2E.choose_sq_ge_choose_pred_mul_succ
#check @ChiGnpE2E.choose_sq_gt_choose_pred_mul_succ
#print axioms ChiGnpE2E.choose_sq_gt_choose_pred_mul_succ
#check @ChiGnpE2E.hypergeom_choose_log_concave
#print axioms ChiGnpE2E.hypergeom_choose_log_concave
#check @ChiGnpE2E.discrete_concave_tangent_envelope
#print axioms ChiGnpE2E.discrete_concave_tangent_envelope
#check @ChiGnpE2E.hypergeom_overlap_global_tangent_envelope
#print axioms ChiGnpE2E.hypergeom_overlap_global_tangent_envelope
#check @ChiGnpE2E.gnm_pair_ratio_le_tangent_envelope
#print axioms ChiGnpE2E.gnm_pair_ratio_le_tangent_envelope
#check @ChiGnpE2E.hypergeom_poisson_mgf_cancellation_bound
#print axioms ChiGnpE2E.hypergeom_poisson_mgf_cancellation_bound
#check @ChiGnpE2E.doob_square_completion_general
#print axioms ChiGnpE2E.doob_square_completion_general
#check @ChiGnpE2E.doob_square_completion_exact
#print axioms ChiGnpE2E.doob_square_completion_exact
#check @ChiGnpE2E.doob_square_completion_canonical
#print axioms ChiGnpE2E.doob_square_completion_canonical
#check @ChiGnpE2E.binomPMF_sum_eq_one
#print axioms ChiGnpE2E.binomPMF_sum_eq_one
#check @ChiGnpE2E.binom_falling_moment
#print axioms ChiGnpE2E.binom_falling_moment
#check @ChiGnpE2E.binom_expect_Q_eq_zero
#print axioms ChiGnpE2E.binom_expect_Q_eq_zero
#check @ChiGnpE2E.binom_var_Q_exact
#print axioms ChiGnpE2E.binom_var_Q_exact
#check @ChiGnpE2E.binom_cov_Y_Q_eq_zero
#print axioms ChiGnpE2E.binom_cov_Y_Q_eq_zero
#check @ChiGnpE2E.binom_cov_Ysq_Q_exact
#print axioms ChiGnpE2E.binom_cov_Ysq_Q_exact
#check @ChiGnpE2E.binom_third_moment_Q_exact
#print axioms ChiGnpE2E.binom_third_moment_Q_exact
#check @ChiGnpE2E.binom_expect_Z3_Q_exact
#print axioms ChiGnpE2E.binom_expect_Z3_Q_exact
#check @ChiGnpE2E.binom_expect_Z4_Q_exact
#print axioms ChiGnpE2E.binom_expect_Z4_Q_exact
#check @ChiGnpE2E.binom_expect_Z_Q2_exact
#print axioms ChiGnpE2E.binom_expect_Z_Q2_exact
#check @ChiGnpE2E.cond_sum_tilt_identity
#print axioms ChiGnpE2E.cond_sum_tilt_identity
#check @ChiGnpE2E.psi2Cap_add_over_eq_choose
#print axioms ChiGnpE2E.psi2Cap_add_over_eq_choose
#check @ChiGnpE2E.overcap_linear_tilt_mgf_le
#print axioms ChiGnpE2E.overcap_linear_tilt_mgf_le
#check @ChiGnpE2E.profileWeight_pos
#print axioms ChiGnpE2E.profileWeight_pos
#check @ChiGnpE2E.discrete_log_concavity_profile
#print axioms ChiGnpE2E.discrete_log_concavity_profile
#check @ChiGnpE2E.skewness_free_gaussian_tail
#print axioms ChiGnpE2E.skewness_free_gaussian_tail
#check @ChiGnpE2E.exp_quad_upper_on_interval
#print axioms ChiGnpE2E.exp_quad_upper_on_interval
#check @ChiGnpE2E.l2_budget_cluster_sum_bound
#print axioms ChiGnpE2E.l2_budget_cluster_sum_bound
#check @ChiGnpE2E.tameColoring_l2_cluster_avg_le
#print axioms ChiGnpE2E.tameColoring_l2_cluster_avg_le

-- Module 8: `ChiGnpE2E.OverlapLandscape` (41 theorems)
#check @ChiGnpE2E.sum_overlapMatrix_perm_le_n
#print axioms ChiGnpE2E.sum_overlapMatrix_perm_le_n
#check @ChiGnpE2E.regionI_regionII_disjoint
#print axioms ChiGnpE2E.regionI_regionII_disjoint
#check @ChiGnpE2E.gnm_second_moment_three_region_decomp
#print axioms ChiGnpE2E.gnm_second_moment_three_region_decomp
#check @ChiGnpE2E.gnm_equitable_second_moment_three_region_decomp
#print axioms ChiGnpE2E.gnm_equitable_second_moment_three_region_decomp
#check @ChiGnpE2E.avg_mapsWithProfile_eq_avg_perm
#print axioms ChiGnpE2E.avg_mapsWithProfile_eq_avg_perm
#check @ChiGnpE2E.hoeffding_lemma_finset
#print axioms ChiGnpE2E.hoeffding_lemma_finset
#check @ChiGnpE2E.perm_mcdiarmid_mgf
#print axioms ChiGnpE2E.perm_mcdiarmid_mgf
#check @ChiGnpE2E.perm_mcdiarmid_concentration
#print axioms ChiGnpE2E.perm_mcdiarmid_concentration
#check @ChiGnpE2E.centered_bilinear_identity
#print axioms ChiGnpE2E.centered_bilinear_identity
#check @ChiGnpE2E.sum_perm_Q0_eq_zero
#print axioms ChiGnpE2E.sum_perm_Q0_eq_zero
#check @ChiGnpE2E.Q0_swap_diff_exact
#print axioms ChiGnpE2E.Q0_swap_diff_exact
#check @ChiGnpE2E.Q0_swap_lipschitz
#print axioms ChiGnpE2E.Q0_swap_lipschitz
#check @ChiGnpE2E.perm_Q0_mcdiarmid_tail
#print axioms ChiGnpE2E.perm_Q0_mcdiarmid_tail
#check @ChiGnpE2E.zero_leak_switching_double_count
#print axioms ChiGnpE2E.zero_leak_switching_double_count
#check @ChiGnpE2E.zero_leak_switching_card_ratio
#print axioms ChiGnpE2E.zero_leak_switching_card_ratio
#check @ChiGnpE2E.chebyshev_sum_antitone_monotone
#print axioms ChiGnpE2E.chebyshev_sum_antitone_monotone
#check @ChiGnpE2E.chebyshev_sum_antitone_exp
#print axioms ChiGnpE2E.chebyshev_sum_antitone_exp
#check @ChiGnpE2E.engine2_finite_exp_tilt_bound
#print axioms ChiGnpE2E.engine2_finite_exp_tilt_bound
#check @ChiGnpE2E.exists_optimal_perm_overlapMatrix
#print axioms ChiGnpE2E.exists_optimal_perm_overlapMatrix
#check @ChiGnpE2E.optimal_matching_three_m_le_row_plus_col
#print axioms ChiGnpE2E.optimal_matching_three_m_le_row_plus_col
#check @ChiGnpE2E.overlapMatrix_optimal_three_m_le
#print axioms ChiGnpE2E.overlapMatrix_optimal_three_m_le
#check @ChiGnpE2E.overlapMatrix_new_edges_eq
#print axioms ChiGnpE2E.overlapMatrix_new_edges_eq
#check @ChiGnpE2E.gnmProb_cond_isProperMap_le
#print axioms ChiGnpE2E.gnmProb_cond_isProperMap_le
#check @ChiGnpE2E.gnm_diagonal_cluster_contribution
#print axioms ChiGnpE2E.gnm_diagonal_cluster_contribution
#check @ChiGnpE2E.subregion_IIA_coupled_bound
#print axioms ChiGnpE2E.subregion_IIA_coupled_bound
#check @ChiGnpE2E.bounded_sum_sq_le_extremal
#print axioms ChiGnpE2E.bounded_sum_sq_le_extremal
#check @ChiGnpE2E.subregion_IIB_N025_margin
#print axioms ChiGnpE2E.subregion_IIB_N025_margin
#check @ChiGnpE2E.subregion_IIB_cauchy_schwarz_amgm_exact
#print axioms ChiGnpE2E.subregion_IIB_cauchy_schwarz_amgm_exact
#check @ChiGnpE2E.subregion_IIB_profile_cs_sum
#print axioms ChiGnpE2E.subregion_IIB_profile_cs_sum
#check @ChiGnpE2E.discrete_factorial_g_inequality
#print axioms ChiGnpE2E.discrete_factorial_g_inequality
#check @ChiGnpE2E.alpha_G_secant_decoupling
#print axioms ChiGnpE2E.alpha_G_secant_decoupling
#check @ChiGnpE2E.region_III_multigiant_cauchy_schwarz
#print axioms ChiGnpE2E.region_III_multigiant_cauchy_schwarz
#check @ChiGnpE2E.region_III_regime_G1_margin
#print axioms ChiGnpE2E.region_III_regime_G1_margin
#check @ChiGnpE2E.region_III_regime_G2_margin
#print axioms ChiGnpE2E.region_III_regime_G2_margin
#check @ChiGnpE2E.gnmProb_chromaticNumber_two_point_of_sm
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_two_point_of_sm
#check @ChiGnpE2E.gnmProb_chromaticNumber_two_point_of_three_regions
#print axioms ChiGnpE2E.gnmProb_chromaticNumber_two_point_of_three_regions
#check @ChiGnpE2E.main_two_point_gnm_of_three_region_bounds
#print axioms ChiGnpE2E.main_two_point_gnm_of_three_region_bounds
#check @ChiGnpE2E.main_two_point_gnp_of_window_sm
#print axioms ChiGnpE2E.main_two_point_gnp_of_window_sm
#check @ChiGnpE2E.main_two_point_gnp_of_window_three_region_bounds
#print axioms ChiGnpE2E.main_two_point_gnp_of_window_three_region_bounds
#check @ChiGnpE2E.gnmProb_chebyshev_ratio_lln
#print axioms ChiGnpE2E.gnmProb_chebyshev_ratio_lln
#check @ChiGnpE2E.gnm_quiet_planting_tv_le_half_sqrt_sm
#print axioms ChiGnpE2E.gnm_quiet_planting_tv_le_half_sqrt_sm

-- ChiGnpE2E.TameMassAndEngine2 (15 public theorems)
#check @ChiGnpE2E.light_forwardSwitchDeg_ge
#print axioms ChiGnpE2E.light_forwardSwitchDeg_ge
#check @ChiGnpE2E.light_backwardSwitchDeg_le
#print axioms ChiGnpE2E.light_backwardSwitchDeg_le
#check @ChiGnpE2E.light_backwardSwitchDeg_le_crude
#print axioms ChiGnpE2E.light_backwardSwitchDeg_le_crude
#check @ChiGnpE2E.light_large_N2_perm_prob_le
#print axioms ChiGnpE2E.light_large_N2_perm_prob_le
#check @ChiGnpE2E.engine2_perm_exp_tilt_bound
#print axioms ChiGnpE2E.engine2_perm_exp_tilt_bound
#check @ChiGnpE2E.engine2_profile_exp_tilt_bound
#print axioms ChiGnpE2E.engine2_profile_exp_tilt_bound
#check @ChiGnpE2E.tiltedWeight_sub_ge
#print axioms ChiGnpE2E.tiltedWeight_sub_ge
#check @ChiGnpE2E.tiltedZ_sharp_lower
#print axioms ChiGnpE2E.tiltedZ_sharp_lower
#check @ChiGnpE2E.tiltedPMF_exp_quad_mgf_le
#print axioms ChiGnpE2E.tiltedPMF_exp_quad_mgf_le
#check @ChiGnpE2E.gnm_tame_mass_ratio_bound
#print axioms ChiGnpE2E.gnm_tame_mass_ratio_bound
#check @ChiGnpE2E.gnm_step_tame_lower_bound
#print axioms ChiGnpE2E.gnm_step_tame_lower_bound
#check @ChiGnpE2E.tiltedPMF_tail_sum_le
#print axioms ChiGnpE2E.tiltedPMF_tail_sum_le
#check @ChiGnpE2E.tiltedPMF_tame_compl_prob_le
#print axioms ChiGnpE2E.tiltedPMF_tame_compl_prob_le
#check @ChiGnpE2E.gnm_secondMomentRegion_le_of_profile_avg
#print axioms ChiGnpE2E.gnm_secondMomentRegion_le_of_profile_avg
#check @ChiGnpE2E.engine2_regionI_profile_avg_le
#print axioms ChiGnpE2E.engine2_regionI_profile_avg_le

-- ChiGnpE2E.Engine2Asymptotics (13 public theorems)
#check @ChiGnpE2E.choose_sub_div_choose_ge_pow_eff
#print axioms ChiGnpE2E.choose_sub_div_choose_ge_pow_eff
#check @ChiGnpE2E.choose_sub_div_choose_window_ratio_ge
#print axioms ChiGnpE2E.choose_sub_div_choose_window_ratio_ge
#check @ChiGnpE2E.Z_all_gnm_ge_equitable
#print axioms ChiGnpE2E.Z_all_gnm_ge_equitable
#check @ChiGnpE2E.pow_div_factorial_le_three_quarters
#print axioms ChiGnpE2E.pow_div_factorial_le_three_quarters
#check @ChiGnpE2E.poisson_tail_le_geom
#print axioms ChiGnpE2E.poisson_tail_le_geom
#check @ChiGnpE2E.poisson_prefix_ge
#print axioms ChiGnpE2E.poisson_prefix_ge
#check @ChiGnpE2E.engine2_tame_mass_single
#print axioms ChiGnpE2E.engine2_tame_mass_single
#check @ChiGnpE2E.engine2_regionI_single
#print axioms ChiGnpE2E.engine2_regionI_single
#check @ChiGnpE2E.engine2_K_bounds_single
#print axioms ChiGnpE2E.engine2_K_bounds_single
#check @ChiGnpE2E.engine2_threshold_and_tame_asymptotics
#print axioms ChiGnpE2E.engine2_threshold_and_tame_asymptotics
#check @ChiGnpE2E.engine2_tame_mass_tendsto_one_gnm
#print axioms ChiGnpE2E.engine2_tame_mass_tendsto_one_gnm
#check @ChiGnpE2E.engine2_regionI_asymptotic
#print axioms ChiGnpE2E.engine2_regionI_asymptotic
#check @ChiGnpE2E.engine2_residual_light_table_single
#print axioms ChiGnpE2E.engine2_residual_light_table_single

-- ChiGnpE2E.RegionIIAsymptotics (22 public theorems/lemmas)
#check @ChiGnpE2E.gnm_regionII_le_of_oriented_sum
#print axioms ChiGnpE2E.gnm_regionII_le_of_oriented_sum
#check @ChiGnpE2E.factorial_le_e_mul_pow_div_e
#print axioms ChiGnpE2E.factorial_le_e_mul_pow_div_e
#check @ChiGnpE2E.sum_lightOut_eq_sum_lightIn
#print axioms ChiGnpE2E.sum_lightOut_eq_sum_lightIn
#check @ChiGnpE2E.row_decomp_med_light
#print axioms ChiGnpE2E.row_decomp_med_light
#check @ChiGnpE2E.col_decomp_med_light
#print axioms ChiGnpE2E.col_decomp_med_light
#check @ChiGnpE2E.sum_lightOut_le_movedVertices
#print axioms ChiGnpE2E.sum_lightOut_le_movedVertices
#check @ChiGnpE2E.card_coloring_of_Hde_le
#print axioms ChiGnpE2E.card_coloring_of_Hde_le
#check @ChiGnpE2E.regionII_col_energy_ge
#print axioms ChiGnpE2E.regionII_col_energy_ge
#check @ChiGnpE2E.prod_sum_eq_sum_piFinset
#print axioms ChiGnpE2E.prod_sum_eq_sum_piFinset
#check @ChiGnpE2E.neg_one_sub_mul_log_one_sub_le
#print axioms ChiGnpE2E.neg_one_sub_mul_log_one_sub_le
#check @ChiGnpE2E.pow_e_mul_div_le_exp
#print axioms ChiGnpE2E.pow_e_mul_div_le_exp
#check @ChiGnpE2E.hbin_small_le
#print axioms ChiGnpE2E.hbin_small_le
#check @ChiGnpE2E.regionII_H_off_sum_le
#print axioms ChiGnpE2E.regionII_H_off_sum_le
#check @ChiGnpE2E.subregion_IIA_heavy_col_margin
#print axioms ChiGnpE2E.subregion_IIA_heavy_col_margin
#check @ChiGnpE2E.subregion_IIB_i_col_margin
#print axioms ChiGnpE2E.subregion_IIB_i_col_margin
#check @ChiGnpE2E.subregion_IIB_ii_col_margin
#print axioms ChiGnpE2E.subregion_IIB_ii_col_margin
#check @ChiGnpE2E.pow_div_e_le_factorial
#print axioms ChiGnpE2E.pow_div_e_le_factorial
#check @ChiGnpE2E.subregion_IIB_amgm_045
#print axioms ChiGnpE2E.subregion_IIB_amgm_045
#check @ChiGnpE2E.regionII_fixedH_subregion_IIA_le
#print axioms ChiGnpE2E.regionII_fixedH_subregion_IIA_le
#check @ChiGnpE2E.regionII_fixedH_subregion_IIB_le
#print axioms ChiGnpE2E.regionII_fixedH_subregion_IIB_le
#check @ChiGnpE2E.regionII_oriented_sum_single
#print axioms ChiGnpE2E.regionII_oriented_sum_single
#check @ChiGnpE2E.regionII_asymptotic_engine2
#print axioms ChiGnpE2E.regionII_asymptotic_engine2

-- ChiGnpE2E.RegionIIIAndMainEngine2 (21 public theorems)
#check @ChiGnpE2E.gFun_zero
#print axioms ChiGnpE2E.gFun_zero
#check @ChiGnpE2E.gFun_one
#print axioms ChiGnpE2E.gFun_one
#check @ChiGnpE2E.gFun_convexOn
#print axioms ChiGnpE2E.gFun_convexOn
#check @ChiGnpE2E.gFun_nonneg
#print axioms ChiGnpE2E.gFun_nonneg
#check @ChiGnpE2E.gFun_mono
#print axioms ChiGnpE2E.gFun_mono
#check @ChiGnpE2E.log_falling_div_pow_ge_neg_g
#print axioms ChiGnpE2E.log_falling_div_pow_ge_neg_g
#check @ChiGnpE2E.log_falling_div_pow_le_neg_g_err
#print axioms ChiGnpE2E.log_falling_div_pow_le_neg_g_err
#check @ChiGnpE2E.perm_heavy_skeleton_decomp
#print axioms ChiGnpE2E.perm_heavy_skeleton_decomp
#check @ChiGnpE2E.regionIII_secant_decoupling
#print axioms ChiGnpE2E.regionIII_secant_decoupling
#check @ChiGnpE2E.regionIII_residual_half_bound
#print axioms ChiGnpE2E.regionIII_residual_half_bound
#check @ChiGnpE2E.regionIII_residual_large_bound
#print axioms ChiGnpE2E.regionIII_residual_large_bound
#check @ChiGnpE2E.regionIII_medium_sum_le
#print axioms ChiGnpE2E.regionIII_medium_sum_le
#check @ChiGnpE2E.regionIII_giant_bracket_le
#print axioms ChiGnpE2E.regionIII_giant_bracket_le
#check @ChiGnpE2E.regionIII_giant_weight_le
#print axioms ChiGnpE2E.regionIII_giant_weight_le
#check @ChiGnpE2E.regionIII_profile_avg_single
#print axioms ChiGnpE2E.regionIII_profile_avg_single
#check @ChiGnpE2E.regionIII_asymptotic_engine2
#print axioms ChiGnpE2E.regionIII_asymptotic_engine2
#check @ChiGnpE2E.engine2_second_moment_asymptotic
#print axioms ChiGnpE2E.engine2_second_moment_asymptotic
#check @ChiGnpE2E.main_thm_1_1_engine2_gnp
#print axioms ChiGnpE2E.main_thm_1_1_engine2_gnp
#check @ChiGnpE2E.main_thm_1_1_engine2_gnm
#print axioms ChiGnpE2E.main_thm_1_1_engine2_gnm
#check @ChiGnpE2E.main_lln_engine2_gnm
#print axioms ChiGnpE2E.main_lln_engine2_gnm
#check @ChiGnpE2E.main_quiet_planting_engine2_gnm
#print axioms ChiGnpE2E.main_quiet_planting_engine2_gnm

-- Milestone 6: Engine 1 Doob-DP, Sparse Regions I/II/III, & Unified Full Paper 13 Theorem 1.1
#check @ChiGnpE2E.hypergeom_poisson_mgf_cancellation_sharp
#print axioms ChiGnpE2E.hypergeom_poisson_mgf_cancellation_sharp
#check @ChiGnpE2E.engine1_doob_dp_bound
#print axioms ChiGnpE2E.engine1_doob_dp_bound
#check @ChiGnpE2E.engine1_threshold_and_tame_asymptotics
#print axioms ChiGnpE2E.engine1_threshold_and_tame_asymptotics
#check @ChiGnpE2E.engine1_dp_single
#print axioms ChiGnpE2E.engine1_dp_single
#check @ChiGnpE2E.engine1_regionI_asymptotic
#print axioms ChiGnpE2E.engine1_regionI_asymptotic
#check @ChiGnpE2E.regionII_oriented_sum_single_engine1
#print axioms ChiGnpE2E.regionII_oriented_sum_single_engine1
#check @ChiGnpE2E.regionII_asymptotic_engine1
#print axioms ChiGnpE2E.regionII_asymptotic_engine1
#check @ChiGnpE2E.perm_heavy_skeleton_decomp_r0
#print axioms ChiGnpE2E.perm_heavy_skeleton_decomp_r0
#check @ChiGnpE2E.regionIII_residual_half_bound_engine1
#print axioms ChiGnpE2E.regionIII_residual_half_bound_engine1
#check @ChiGnpE2E.regionIII_residual_large_bound_engine1
#print axioms ChiGnpE2E.regionIII_residual_large_bound_engine1
#check @ChiGnpE2E.regionIII_medium_sum_le_engine1
#print axioms ChiGnpE2E.regionIII_medium_sum_le_engine1
#check @ChiGnpE2E.regionIII_giant_bracket_le_engine1
#print axioms ChiGnpE2E.regionIII_giant_bracket_le_engine1
#check @ChiGnpE2E.regionIII_giant_weight_le_engine1
#print axioms ChiGnpE2E.regionIII_giant_weight_le_engine1
#check @ChiGnpE2E.regionIII_profile_avg_single_engine1
#print axioms ChiGnpE2E.regionIII_profile_avg_single_engine1
#check @ChiGnpE2E.regionIII_asymptotic_engine1
#print axioms ChiGnpE2E.regionIII_asymptotic_engine1
#check @ChiGnpE2E.engine1_second_moment_asymptotic
#print axioms ChiGnpE2E.engine1_second_moment_asymptotic
#check @ChiGnpE2E.unified_second_moment_asymptotic
#print axioms ChiGnpE2E.unified_second_moment_asymptotic
#check @ChiGnpE2E.main_thm_1_1_gnp
#print axioms ChiGnpE2E.main_thm_1_1_gnp
#check @ChiGnpE2E.main_thm_1_1_gnm
#print axioms ChiGnpE2E.main_thm_1_1_gnm
#check @ChiGnpE2E.main_lln_gnm
#print axioms ChiGnpE2E.main_lln_gnm
#check @ChiGnpE2E.main_quiet_planting_gnm
#print axioms ChiGnpE2E.main_quiet_planting_gnm
#check @ChiGnpE2E.main_thm_1_1a_common_center
#print axioms ChiGnpE2E.main_thm_1_1a_common_center

-- Module 25: `ChiGnpE2E.Theorem13Complete` (2 theorems)
#check @ChiGnpE2E.main_thm_1_3_part2_gnm
#print axioms ChiGnpE2E.main_thm_1_3_part2_gnm
#check @ChiGnpE2E.main_thm_1_3_part4_density_gnp
#print axioms ChiGnpE2E.main_thm_1_3_part4_density_gnp
-- Module 26: `ChiGnpE2E.GenericSecondMoment` (8 theorems)
#check @ChiGnpE2E.equitableColorings_eq_tameColorings
#print axioms ChiGnpE2E.equitableColorings_eq_tameColorings
#check @ChiGnpE2E.tameColorings_profile_inv
#print axioms ChiGnpE2E.tameColorings_profile_inv
#check @ChiGnpE2E.tameColorings_perm_inv
#print axioms ChiGnpE2E.tameColorings_perm_inv
#check @ChiGnpE2E.regionII_fixedH_subregion_IIA_sharp_le
#print axioms ChiGnpE2E.regionII_fixedH_subregion_IIA_sharp_le
#check @ChiGnpE2E.regionII_oriented_sum_sharp_core
#print axioms ChiGnpE2E.regionII_oriented_sum_sharp_core
#check @ChiGnpE2E.generic_engine1_regionI_single
#print axioms ChiGnpE2E.generic_engine1_regionI_single
#check @ChiGnpE2E.generic_subset_second_moment_unified_sharp
#print axioms ChiGnpE2E.generic_subset_second_moment_unified_sharp
#check @ChiGnpE2E.generic_subset_second_moment_unified_coarse
#print axioms ChiGnpE2E.generic_subset_second_moment_unified_coarse
-- Module 27: `ChiGnpE2E.Theorem14Equitable` (19 theorems)
#check @ChiGnpE2E.isEquitablyColorable_iff_pos
#print axioms ChiGnpE2E.isEquitablyColorable_iff_pos
#check @ChiGnpE2E.equitableChromaticNumber_le_of_pos
#print axioms ChiGnpE2E.equitableChromaticNumber_le_of_pos
#check @ChiGnpE2E.le_equitableChromaticNumber_of_forall_zero
#print axioms ChiGnpE2E.le_equitableChromaticNumber_of_forall_zero
#check @ChiGnpE2E.chromaticNumber_le_equitableChromaticNumber
#print axioms ChiGnpE2E.chromaticNumber_le_equitableChromaticNumber
#check @ChiGnpE2E.Z_eq_gnm_eq_div_factorial
#print axioms ChiGnpE2E.Z_eq_gnm_eq_div_factorial
#check @ChiGnpE2E.Z_eq_gnm_le_Z_all_gnm
#print axioms ChiGnpE2E.Z_eq_gnm_le_Z_all_gnm
#check @ChiGnpE2E.Z_eq_gnm_nonneg
#print axioms ChiGnpE2E.Z_eq_gnm_nonneg
#check @ChiGnpE2E.one_le_Z_eq_gnm_self
#print axioms ChiGnpE2E.one_le_Z_eq_gnm_self
#check @ChiGnpE2E.K_eq_gnm_spec
#print axioms ChiGnpE2E.K_eq_gnm_spec
#check @ChiGnpE2E.K_gnm_le_K_eq_gnm
#print axioms ChiGnpE2E.K_gnm_le_K_eq_gnm
#check @ChiGnpE2E.Z_eq_gnm_antitone_m
#print axioms ChiGnpE2E.Z_eq_gnm_antitone_m
#check @ChiGnpE2E.K_eq_gnm_monotone_m
#print axioms ChiGnpE2E.K_eq_gnm_monotone_m
#check @ChiGnpE2E.factorial_le_equitableColoringCount_of_pos
#print axioms ChiGnpE2E.factorial_le_equitableColoringCount_of_pos
#check @ChiGnpE2E.gnmProb_equitableChromaticNumber_ge_of_sum
#print axioms ChiGnpE2E.gnmProb_equitableChromaticNumber_ge_of_sum
#check @ChiGnpE2E.gnmProb_equitableChromaticNumber_le_of_second_moment
#print axioms ChiGnpE2E.gnmProb_equitableChromaticNumber_le_of_second_moment
#check @ChiGnpE2E.choose_sub_div_choose_le_zpow_tangent
#print axioms ChiGnpE2E.choose_sub_div_choose_le_zpow_tangent
#check @ChiGnpE2E.equitableMonoPairs_le_card_monoEdges
#print axioms ChiGnpE2E.equitableMonoPairs_le_card_monoEdges
#check @ChiGnpE2E.gnpExp_equitableColoringCount_eq_tilted
#print axioms ChiGnpE2E.gnpExp_equitableColoringCount_eq_tilted
#check @ChiGnpE2E.Z_all_div_Z_eq_gnm_bounds
#print axioms ChiGnpE2E.Z_all_div_Z_eq_gnm_bounds
-- Module 28: `ChiGnpE2E.Theorem14StepAndMultistep` (19 theorems)
#check @ChiGnpE2E.tiltedWeight_mode_le_exp
#print axioms ChiGnpE2E.tiltedWeight_mode_le_exp
#check @ChiGnpE2E.exp_div_le_tiltedWeight_mode
#print axioms ChiGnpE2E.exp_div_le_tiltedWeight_mode
#check @ChiGnpE2E.Z_all_gnm_le_tangent_gnp
#print axioms ChiGnpE2E.Z_all_gnm_le_tangent_gnp
#check @ChiGnpE2E.equitableMonoPairs_sq_identity
#print axioms ChiGnpE2E.equitableMonoPairs_sq_identity
#check @ChiGnpE2E.equitableMonoPairs_le_ns_half
#print axioms ChiGnpE2E.equitableMonoPairs_le_ns_half
#check @ChiGnpE2E.Z_all_gnm_anchor_lower_and_tilted
#print axioms ChiGnpE2E.Z_all_gnm_anchor_lower_and_tilted
#check @ChiGnpE2E.Z_all_gnm_multistep_upper
#print axioms ChiGnpE2E.Z_all_gnm_multistep_upper
#check @ChiGnpE2E.Z_all_gnm_multistep_lower
#print axioms ChiGnpE2E.Z_all_gnm_multistep_lower
#check @ChiGnpE2E.equitableMonoPairs_drop_ge_s0
#print axioms ChiGnpE2E.equitableMonoPairs_drop_ge_s0
#check @ChiGnpE2E.equitableMonoPairs_drop_lt_s0
#print axioms ChiGnpE2E.equitableMonoPairs_drop_lt_s0
#check @ChiGnpE2E.factorial_add_le_mul_pow
#print axioms ChiGnpE2E.factorial_add_le_mul_pow
#check @ChiGnpE2E.equitable_U_step_ge_s0
#print axioms ChiGnpE2E.equitable_U_step_ge_s0
#check @ChiGnpE2E.equitable_U_step_lt_s0
#print axioms ChiGnpE2E.equitable_U_step_lt_s0
#check @ChiGnpE2E.choose_sub_ge_mul_exp_q
#print axioms ChiGnpE2E.choose_sub_ge_mul_exp_q
#check @ChiGnpE2E.zero_stirling_step_eq_ge_sqrt
#print axioms ChiGnpE2E.zero_stirling_step_eq_ge_sqrt
#check @ChiGnpE2E.log_factorial_ge_linear
#print axioms ChiGnpE2E.log_factorial_ge_linear
#check @ChiGnpE2E.zero_stirling_step_eq_lt_sqrt
#print axioms ChiGnpE2E.zero_stirling_step_eq_lt_sqrt
#check @ChiGnpE2E.Z_eq_gnm_small_k_le
#print axioms ChiGnpE2E.Z_eq_gnm_small_k_le
#check @ChiGnpE2E.sum_Z_eq_gnm_lt_K_eq_le
#print axioms ChiGnpE2E.sum_Z_eq_gnm_lt_K_eq_le
-- Module 29: `ChiGnpE2E.Theorem14EquitableMain` (8 theorems)
#check @ChiGnpE2E.Z_eq_gnm_ge_equitable
#print axioms ChiGnpE2E.Z_eq_gnm_ge_equitable
#check @ChiGnpE2E.Z_all_gnm_le_crude_exp
#print axioms ChiGnpE2E.Z_all_gnm_le_crude_exp
#check @ChiGnpE2E.threshold_qs_sharp_location
#print axioms ChiGnpE2E.threshold_qs_sharp_location
#check @ChiGnpE2E.K_eq_gnm_gap_bounds
#print axioms ChiGnpE2E.K_eq_gnm_gap_bounds
#check @ChiGnpE2E.equitable_window_lower_and_second_moment
#print axioms ChiGnpE2E.equitable_window_lower_and_second_moment
#check @ChiGnpE2E.main_thm_1_4a_equitable_common_center
#print axioms ChiGnpE2E.main_thm_1_4a_equitable_common_center
#check @ChiGnpE2E.main_thm_1_4a_equitable_gnm
#print axioms ChiGnpE2E.main_thm_1_4a_equitable_gnm
#check @ChiGnpE2E.main_thm_1_4c_separation_gnp_gnm
#print axioms ChiGnpE2E.main_thm_1_4c_separation_gnp_gnm
-- Module 30: `ChiGnpE2E.Theorem11bAnd14bGnm` (15 theorems)
#check @ChiGnpE2E.choose_sub_succ_div_eq
#print axioms ChiGnpE2E.choose_sub_succ_div_eq
#check @ChiGnpE2E.choose_sub_succ_div_le_exp
#print axioms ChiGnpE2E.choose_sub_succ_div_le_exp
#check @ChiGnpE2E.equitableMonoPairs_div_choose_ge
#print axioms ChiGnpE2E.equitableMonoPairs_div_choose_ge
#check @ChiGnpE2E.Z_all_and_eq_gnm_add_m_le
#print axioms ChiGnpE2E.Z_all_and_eq_gnm_add_m_le
#check @ChiGnpE2E.gnmExp_coloringSubsetCount_add_m_ge
#print axioms ChiGnpE2E.gnmExp_coloringSubsetCount_add_m_ge
#check @ChiGnpE2E.tame_mass_half_of_qs_close
#print axioms ChiGnpE2E.tame_mass_half_of_qs_close
#check @ChiGnpE2E.gnm_one_point_chi_of_log_ge
#print axioms ChiGnpE2E.gnm_one_point_chi_of_log_ge
#check @ChiGnpE2E.sum_Z_eq_gnm_lt_K_eq_single
#print axioms ChiGnpE2E.sum_Z_eq_gnm_lt_K_eq_single
#check @ChiGnpE2E.gnm_one_point_eq_of_log_ge
#print axioms ChiGnpE2E.gnm_one_point_eq_of_log_ge
#check @ChiGnpE2E.mem_gnmInterval_bounds
#print axioms ChiGnpE2E.mem_gnmInterval_bounds
#check @ChiGnpE2E.bad_block_card_le_of_drop
#print axioms ChiGnpE2E.bad_block_card_le_of_drop
#check @ChiGnpE2E.bad_block_card_le_of_drop_eq
#print axioms ChiGnpE2E.bad_block_card_le_of_drop_eq
#check @ChiGnpE2E.interior_block_card_ge_chi
#print axioms ChiGnpE2E.interior_block_card_ge_chi
#check @ChiGnpE2E.main_thm_1_1b_gnm_ae_one_point
#print axioms ChiGnpE2E.main_thm_1_1b_gnm_ae_one_point
#check @ChiGnpE2E.main_thm_1_4b_equitable_gnm_ae_one_point
#print axioms ChiGnpE2E.main_thm_1_4b_equitable_gnm_ae_one_point
-- Module 31: `ChiGnpE2E.Theorem11cAnd14bGnp` (26 theorems)
#check @ChiGnpE2E.exp_neg_le_one_sub_add_four_sq
#print axioms ChiGnpE2E.exp_neg_le_one_sub_add_four_sq
#check @ChiGnpE2E.succ_mul_choose_eq_sub_mul_choose
#print axioms ChiGnpE2E.succ_mul_choose_eq_sub_mul_choose
#check @ChiGnpE2E.choose_succ_N_div_eq
#print axioms ChiGnpE2E.choose_succ_N_div_eq
#check @ChiGnpE2E.choose_add_N_div_le_exp
#print axioms ChiGnpE2E.choose_add_N_div_le_exp
#check @ChiGnpE2E.equitableMonoPairs_succ_n
#print axioms ChiGnpE2E.equitableMonoPairs_succ_n
#check @ChiGnpE2E.card_equitableColorings_succ_n
#print axioms ChiGnpE2E.card_equitableColorings_succ_n
#check @ChiGnpE2E.log_Z_window_shift_le
#print axioms ChiGnpE2E.log_Z_window_shift_le
#check @ChiGnpE2E.gnp_one_point_reduction
#print axioms ChiGnpE2E.gnp_one_point_reduction
#check @ChiGnpE2E.sum_choose_two_succ_n
#print axioms ChiGnpE2E.sum_choose_two_succ_n
#check @ChiGnpE2E.choose_sub_div_choose_le_pow_base
#print axioms ChiGnpE2E.choose_sub_div_choose_le_pow_base
#check @ChiGnpE2E.Z_all_gnm_succ_n_le
#print axioms ChiGnpE2E.Z_all_gnm_succ_n_le
#check @ChiGnpE2E.card_equitableColorings_div_choose_succ_n
#print axioms ChiGnpE2E.card_equitableColorings_div_choose_succ_n
#check @ChiGnpE2E.eq_hypergeom_succ_n_le
#print axioms ChiGnpE2E.eq_hypergeom_succ_n_le
#check @ChiGnpE2E.Z_eq_gnm_div_choose_succ_n_le
#print axioms ChiGnpE2E.Z_eq_gnm_div_choose_succ_n_le
#check @ChiGnpE2E.Z_eq_gnm_succ_n_le
#print axioms ChiGnpE2E.Z_eq_gnm_succ_n_le
#check @ChiGnpE2E.card_filter_mod_lt_period
#print axioms ChiGnpE2E.card_filter_mod_lt_period
#check @ChiGnpE2E.count_window_of_periodic_drift
#print axioms ChiGnpE2E.count_window_of_periodic_drift
#check @ChiGnpE2E.dyadic_bad_count_le
#print axioms ChiGnpE2E.dyadic_bad_count_le
#check @ChiGnpE2E.one_sub_mul_le_rpow_neg
#print axioms ChiGnpE2E.one_sub_mul_le_rpow_neg
#check @ChiGnpE2E.poly_seq_step_bounds
#print axioms ChiGnpE2E.poly_seq_step_bounds
#check @ChiGnpE2E.log_seq_step_bounds
#print axioms ChiGnpE2E.log_seq_step_bounds
#check @ChiGnpE2E.qs_close_on_Icc_of_endpoint_close
#print axioms ChiGnpE2E.qs_close_on_Icc_of_endpoint_close
#check @ChiGnpE2E.Z_eq_and_all_gnm_pos
#print axioms ChiGnpE2E.Z_eq_and_all_gnm_pos
#check @ChiGnpE2E.edge_increment_partial_cancel
#print axioms ChiGnpE2E.edge_increment_partial_cancel
#check @ChiGnpE2E.gnp_threshold_m0_bounds
#print axioms ChiGnpE2E.gnp_threshold_m0_bounds
#check @ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_poly
#print axioms ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_poly
-- Module 32: `ChiGnpE2E.Theorem11cAnd14bGnpExt` (5 theorems)
#check @ChiGnpE2E.nat_choose_le_two_pow
#print axioms ChiGnpE2E.nat_choose_le_two_pow
#check @ChiGnpE2E.log_density_eventually_in_range
#print axioms ChiGnpE2E.log_density_eventually_in_range
#check @ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_log
#print axioms ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_log
#check @ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_poly
#print axioms ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_poly
#check @ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log
#print axioms ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log
-- Module 33: `ChiGnpE2E.Theorem15Part1LLNAndCLT` (34 theorems)
#check @ChiGnpE2E.tameColorings_subset_surjectiveColorings
#print axioms ChiGnpE2E.tameColorings_subset_surjectiveColorings
#check @ChiGnpE2E.Z_tame_le_Z_surj_le_Z_all
#print axioms ChiGnpE2E.Z_tame_le_Z_surj_le_Z_all
#check @ChiGnpE2E.Z_tame_nonneg
#print axioms ChiGnpE2E.Z_tame_nonneg
#check @ChiGnpE2E.Z_surj_nonneg
#print axioms ChiGnpE2E.Z_surj_nonneg
#check @ChiGnpE2E.Z_all_nonneg
#print axioms ChiGnpE2E.Z_all_nonneg
#check @ChiGnpE2E.Z_eq_nonneg
#print axioms ChiGnpE2E.Z_eq_nonneg
#check @ChiGnpE2E.gnmExp_Z_all_eq
#print axioms ChiGnpE2E.gnmExp_Z_all_eq
#check @ChiGnpE2E.gnmExp_Z_eq_eq
#print axioms ChiGnpE2E.gnmExp_Z_eq_eq
#check @ChiGnpE2E.integrable_stdNormalPDF
#print axioms ChiGnpE2E.integrable_stdNormalPDF
#check @ChiGnpE2E.integral_stdNormalPDF_eq_one
#print axioms ChiGnpE2E.integral_stdNormalPDF_eq_one
#check @ChiGnpE2E.stdNormalPDF_nonneg
#print axioms ChiGnpE2E.stdNormalPDF_nonneg
#check @ChiGnpE2E.stdNormalPDF_le_one
#print axioms ChiGnpE2E.stdNormalPDF_le_one
#check @ChiGnpE2E.stdNormalPDF_lipschitz
#print axioms ChiGnpE2E.stdNormalPDF_lipschitz
#check @ChiGnpE2E.stdNormalCDF_symm
#print axioms ChiGnpE2E.stdNormalCDF_symm
#check @ChiGnpE2E.stdNormalCDF_sub_le_abs
#print axioms ChiGnpE2E.stdNormalCDF_sub_le_abs
#check @ChiGnpE2E.stdNormalCDF_tail_le
#print axioms ChiGnpE2E.stdNormalCDF_tail_le
#check @ChiGnpE2E.stdNormalCDF_sub_intervalIntegral_le
#print axioms ChiGnpE2E.stdNormalCDF_sub_intervalIntegral_le
#check @ChiGnpE2E.log_add_sub_log_le
#print axioms ChiGnpE2E.log_add_sub_log_le
#check @ChiGnpE2E.near_threshold_second_moment_single
#print axioms ChiGnpE2E.near_threshold_second_moment_single
#check @ChiGnpE2E.near_threshold_eq_second_moment_single
#print axioms ChiGnpE2E.near_threshold_eq_second_moment_single
#check @ChiGnpE2E.gnmProb_ratio_lln_of_sandwich
#print axioms ChiGnpE2E.gnmProb_ratio_lln_of_sandwich
#check @ChiGnpE2E.main_thm_1_5_1_lln_uniform_gnm
#print axioms ChiGnpE2E.main_thm_1_5_1_lln_uniform_gnm
#check @ChiGnpE2E.main_thm_1_5_1_cond_lln_gnp
#print axioms ChiGnpE2E.main_thm_1_5_1_cond_lln_gnp
#check @ChiGnpE2E.log_factorial_stirling_bounds
#print axioms ChiGnpE2E.log_factorial_stirling_bounds
#check @ChiGnpE2E.one_add_mul_log_sub_quad_abs_le
#print axioms ChiGnpE2E.one_add_mul_log_sub_quad_abs_le
#check @ChiGnpE2E.binomial_local_clt_bounds
#print axioms ChiGnpE2E.binomial_local_clt_bounds
#check @ChiGnpE2E.binomial_clt_gnp
#print axioms ChiGnpE2E.binomial_clt_gnp
#check @ChiGnpE2E.choose_sub_div_choose_succ_m
#print axioms ChiGnpE2E.choose_sub_div_choose_succ_m
#check @ChiGnpE2E.log_hypergeom_linearization
#print axioms ChiGnpE2E.log_hypergeom_linearization
#check @ChiGnpE2E.hypergeom_le_exp_neg_sq_mul_gnp
#print axioms ChiGnpE2E.hypergeom_le_exp_neg_sq_mul_gnp
#check @ChiGnpE2E.equitableMonoPairs_ge_ns_sub
#print axioms ChiGnpE2E.equitableMonoPairs_ge_ns_sub
#check @ChiGnpE2E.monoEdges_card_sub_equitable_le_half_L2
#print axioms ChiGnpE2E.monoEdges_card_sub_equitable_le_half_L2
#check @ChiGnpE2E.log_Z_all_unit_edge_linearization
#print axioms ChiGnpE2E.log_Z_all_unit_edge_linearization
#check @ChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp
#print axioms ChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp
-- Module 34: `ChiGnpE2E.Theorem15Part2QuietPlanting` (25 theorems)
#check @ChiGnpE2E.tvDist_nonneg
#print axioms ChiGnpE2E.tvDist_nonneg
#check @ChiGnpE2E.tvDist_triangle
#print axioms ChiGnpE2E.tvDist_triangle
#check @ChiGnpE2E.tvDist_ge_event_diff
#print axioms ChiGnpE2E.tvDist_ge_event_diff
#check @ChiGnpE2E.tvDist_le_one_of_prob
#print axioms ChiGnpE2E.tvDist_le_one_of_prob
#check @ChiGnpE2E.sum_gnmUnifWeight
#print axioms ChiGnpE2E.sum_gnmUnifWeight
#check @ChiGnpE2E.card_graphsWithEdges_isProperMap
#print axioms ChiGnpE2E.card_graphsWithEdges_isProperMap
#check @ChiGnpE2E.edgeCard_le_choose_two_sub_monoEdges
#print axioms ChiGnpE2E.edgeCard_le_choose_two_sub_monoEdges
#check @ChiGnpE2E.sum_plantedKernelGnm
#print axioms ChiGnpE2E.sum_plantedKernelGnm
#check @ChiGnpE2E.sum_plantedKernelGnp_edgeCard
#print axioms ChiGnpE2E.sum_plantedKernelGnp_edgeCard
#check @ChiGnpE2E.sum_plantedKernelGnp
#print axioms ChiGnpE2E.sum_plantedKernelGnp
#check @ChiGnpE2E.sum_choose_sub_monoEdges_eq
#print axioms ChiGnpE2E.sum_choose_sub_monoEdges_eq
#check @ChiGnpE2E.plantedGnmWeight_eq_radon_nikodym
#print axioms ChiGnpE2E.plantedGnmWeight_eq_radon_nikodym
#check @ChiGnpE2E.sum_plantedGnmWeight
#print axioms ChiGnpE2E.sum_plantedGnmWeight
#check @ChiGnpE2E.tvDist_plantedGnm_le_half_sqrt
#print axioms ChiGnpE2E.tvDist_plantedGnm_le_half_sqrt
#check @ChiGnpE2E.tvDist_plantedGnm_subset_le
#print axioms ChiGnpE2E.tvDist_plantedGnm_subset_le
#check @ChiGnpE2E.tvDistJoint_all_le
#print axioms ChiGnpE2E.tvDistJoint_all_le
#check @ChiGnpE2E.equitableMonoPairs_le_half_choose_two
#print axioms ChiGnpE2E.equitableMonoPairs_le_half_choose_two
#check @ChiGnpE2E.main_thm_1_5_2_quiet_planting_all_and_joint_gnm
#print axioms ChiGnpE2E.main_thm_1_5_2_quiet_planting_all_and_joint_gnm
#check @ChiGnpE2E.main_thm_1_5_2_quiet_planting_equitable_gnm
#print axioms ChiGnpE2E.main_thm_1_5_2_quiet_planting_equitable_gnm
#check @ChiGnpE2E.unif_monoEdges_var_sum_le
#print axioms ChiGnpE2E.unif_monoEdges_var_sum_le
#check @ChiGnpE2E.sum_plantedUnifGnmWeight
#print axioms ChiGnpE2E.sum_plantedUnifGnmWeight
#check @ChiGnpE2E.main_thm_1_5_2_unif_planting_failure_gnm
#print axioms ChiGnpE2E.main_thm_1_5_2_unif_planting_failure_gnm
#check @ChiGnpE2E.bin_chebyshev_ge
#print axioms ChiGnpE2E.bin_chebyshev_ge
#check @ChiGnpE2E.binomial_ratio_local_clt_close
#print axioms ChiGnpE2E.binomial_ratio_local_clt_close
#check @ChiGnpE2E.main_thm_1_5_2_gnp_naive_vs_matched_planting
#print axioms ChiGnpE2E.main_thm_1_5_2_gnp_naive_vs_matched_planting

-- PalomarSolution: All 26 Flagship Wrapper Endpoints (`PalomarChiGnpE2E.*`)
#check @PalomarChiGnpE2E.main_thm_1_1a_common_center
#print axioms PalomarChiGnpE2E.main_thm_1_1a_common_center
#check @PalomarChiGnpE2E.main_thm_1_4a_equitable_common_center
#print axioms PalomarChiGnpE2E.main_thm_1_4a_equitable_common_center
#check @PalomarChiGnpE2E.main_thm_1_5_1_lln_uniform_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_5_1_lln_uniform_gnm
#check @PalomarChiGnpE2E.main_thm_1_5_2_quiet_planting_all_and_joint_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_5_2_quiet_planting_all_and_joint_gnm
#check @PalomarChiGnpE2E.main_thm_1_5_2_quiet_planting_equitable_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_5_2_quiet_planting_equitable_gnm
#check @PalomarChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp
#check @PalomarChiGnpE2E.main_thm_1_5_1_cond_lln_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_5_1_cond_lln_gnp
#check @PalomarChiGnpE2E.main_thm_1_5_2_gnp_naive_vs_matched_planting
#print axioms PalomarChiGnpE2E.main_thm_1_5_2_gnp_naive_vs_matched_planting
#check @PalomarChiGnpE2E.main_thm_1_1_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_1_gnm
#check @PalomarChiGnpE2E.main_thm_1_4a_equitable_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_4a_equitable_gnm
#check @PalomarChiGnpE2E.main_thm_1_1b_gnm_ae_one_point
#print axioms PalomarChiGnpE2E.main_thm_1_1b_gnm_ae_one_point
#check @PalomarChiGnpE2E.main_thm_1_4b_equitable_gnm_ae_one_point
#print axioms PalomarChiGnpE2E.main_thm_1_4b_equitable_gnm_ae_one_point
#check @PalomarChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_poly
#print axioms PalomarChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_poly
#check @PalomarChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_poly
#print axioms PalomarChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_poly
#check @PalomarChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_log
#print axioms PalomarChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_log
#check @PalomarChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log
#print axioms PalomarChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log
#check @PalomarChiGnpE2E.main_thm_1_4c_separation_gnp_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_4c_separation_gnp_gnm
#check @PalomarChiGnpE2E.main_thm_1_5_2_unif_planting_failure_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_5_2_unif_planting_failure_gnm
#check @PalomarChiGnpE2E.main_thm_1_3_part1_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_3_part1_gnp
#check @PalomarChiGnpE2E.main_thm_1_3_part1_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_3_part1_gnm
#check @PalomarChiGnpE2E.main_thm_1_3_part2_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_3_part2_gnp
#check @PalomarChiGnpE2E.main_thm_1_3_part2_gnm
#print axioms PalomarChiGnpE2E.main_thm_1_3_part2_gnm
#check @PalomarChiGnpE2E.main_thm_1_3_part3_below
#print axioms PalomarChiGnpE2E.main_thm_1_3_part3_below
#check @PalomarChiGnpE2E.main_thm_1_3_part3_above
#print axioms PalomarChiGnpE2E.main_thm_1_3_part3_above
#check @PalomarChiGnpE2E.main_thm_1_3_part4_gt_four_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_3_part4_gt_four_gnp
#check @PalomarChiGnpE2E.main_thm_1_3_part4_density_gnp
#print axioms PalomarChiGnpE2E.main_thm_1_3_part4_density_gnp
