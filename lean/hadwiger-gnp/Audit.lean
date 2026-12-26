module

public import HadwigerGnp
public import PalomarSolution

/-!
# Axiom and Signature Audit for `HadwigerGnp` and `PalomarHadwigerGnp`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all 71 public theorems across the
five finite proof-engine modules of `HadwigerGnp` together with all 26 Palomar-packaged twins
in `PalomarHadwigerGnp` (97 audited declarations total). Every single declaration must depend
strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero warnings.
-/

-- Pillar 1: BlockNegativeAssociation (15 declarations)
#check @HadwigerGnp.bernoulliWeight_nonneg
#print axioms HadwigerGnp.bernoulliWeight_nonneg
#check @HadwigerGnp.bernoulliWeight_sum_eq_one
#print axioms HadwigerGnp.bernoulliWeight_sum_eq_one
#check @HadwigerGnp.bernoulliWeight_false_eq
#print axioms HadwigerGnp.bernoulliWeight_false_eq
#check @HadwigerGnp.bernoulliExp_mul_of_disjoint
#print axioms HadwigerGnp.bernoulliExp_mul_of_disjoint
#check @HadwigerGnp.sum_bernoulliWeight_blockNonEmpty
#print axioms HadwigerGnp.sum_bernoulliWeight_blockNonEmpty
#check @HadwigerGnp.one_sub_pow_pos
#print axioms HadwigerGnp.one_sub_pow_pos
#check @HadwigerGnp.one_sub_pow_le_one
#print axioms HadwigerGnp.one_sub_pow_le_one
#check @HadwigerGnp.condExpBlock_mul_le_of_zero
#print axioms HadwigerGnp.condExpBlock_mul_le_of_zero
#check @HadwigerGnp.condCovBlock_nonpos
#print axioms HadwigerGnp.condCovBlock_nonpos
#check @HadwigerGnp.condBlockWeight_isNA
#print axioms HadwigerGnp.condBlockWeight_isNA
#check @HadwigerGnp.prodMeasureWeight_isNA
#print axioms HadwigerGnp.prodMeasureWeight_isNA
#check @HadwigerGnp.na_prod_le
#print axioms HadwigerGnp.na_prod_le
#check @HadwigerGnp.naEmptyProb_eq_naFactor
#print axioms HadwigerGnp.naEmptyProb_eq_naFactor
#check @HadwigerGnp.one_sub_prod_one_sub_le_sum
#print axioms HadwigerGnp.one_sub_prod_one_sub_le_sum
#check @HadwigerGnp.na_log_ratio_upper_bound
#print axioms HadwigerGnp.na_log_ratio_upper_bound

-- Pillar 2: DecouplingAndPivotal (12 declarations)
#check @HadwigerGnp.disjointBlock_overlap_le
#print axioms HadwigerGnp.disjointBlock_overlap_le
#check @HadwigerGnp.disjointBlock_deficit_le
#print axioms HadwigerGnp.disjointBlock_deficit_le
#check @HadwigerGnp.weighted_cauchy_schwarz
#print axioms HadwigerGnp.weighted_cauchy_schwarz
#check @HadwigerGnp.bernoulli_exp_mgf_eq_prod
#print axioms HadwigerGnp.bernoulli_exp_mgf_eq_prod
#check @HadwigerGnp.bernoulli_exp_mgf_le_exp_sum
#print axioms HadwigerGnp.bernoulli_exp_mgf_le_exp_sum
#check @HadwigerGnp.cauchy_schwarz_exp_decoupling
#print axioms HadwigerGnp.cauchy_schwarz_exp_decoupling
#check @HadwigerGnp.connectivity_adjacency_decoupling_bound
#print axioms HadwigerGnp.connectivity_adjacency_decoupling_bound
#check @HadwigerGnp.pivotal_double_counting_nat
#print axioms HadwigerGnp.pivotal_double_counting_nat
#check @HadwigerGnp.pivotal_edge_double_counting
#print axioms HadwigerGnp.pivotal_edge_double_counting
#check @HadwigerGnp.edge_count_domination
#print axioms HadwigerGnp.edge_count_domination
#check @HadwigerGnp.universal_tilted_upper_bound
#print axioms HadwigerGnp.universal_tilted_upper_bound
#check @HadwigerGnp.first_moment_extension_principle
#print axioms HadwigerGnp.first_moment_extension_principle

-- Pillar 3: NonEquitableDeficit (14 declarations)
#check @HadwigerGnp.equitable_params_spec
#print axioms HadwigerGnp.equitable_params_spec
#check @HadwigerGnp.nonEquitable_deficit_identity
#print axioms HadwigerGnp.nonEquitable_deficit_identity
#check @HadwigerGnp.nonEquitable_deficit_identity_partition
#print axioms HadwigerGnp.nonEquitable_deficit_identity_partition
#check @HadwigerGnp.deficitMinus_ge_two_mul_small
#print axioms HadwigerGnp.deficitMinus_ge_two_mul_small
#check @HadwigerGnp.deficitPlus_ge_large
#print axioms HadwigerGnp.deficitPlus_ge_large
#check @HadwigerGnp.caseII_ks1_lower_bound
#print axioms HadwigerGnp.caseII_ks1_lower_bound
#check @HadwigerGnp.caseII_pigeonhole_third
#print axioms HadwigerGnp.caseII_pigeonhole_third
#check @HadwigerGnp.caseI_small_block_pigeonhole
#print axioms HadwigerGnp.caseI_small_block_pigeonhole
#check @HadwigerGnp.pairOverlap_le_sq
#print axioms HadwigerGnp.pairOverlap_le_sq
#check @HadwigerGnp.pairOverlap_interior_gap
#print axioms HadwigerGnp.pairOverlap_interior_gap
#check @HadwigerGnp.pairOverlap_gap_le
#print axioms HadwigerGnp.pairOverlap_gap_le
#check @HadwigerGnp.pairOverlap_gt_s0_rows
#print axioms HadwigerGnp.pairOverlap_gt_s0_rows
#check @HadwigerGnp.pairOverlap_no_mid_le_two_s0
#print axioms HadwigerGnp.pairOverlap_no_mid_le_two_s0
#check @HadwigerGnp.contingency_table_pairOverlap_gap
#print axioms HadwigerGnp.contingency_table_pairOverlap_gap

-- Pillar 4: V1PolynomialAndC2 (16 declarations)
#check @HadwigerGnp.v1Poly_eq_factored
#print axioms HadwigerGnp.v1Poly_eq_factored
#check @HadwigerGnp.v1Poly_nonpos
#print axioms HadwigerGnp.v1Poly_nonpos
#check @HadwigerGnp.v1Poly_neg_on_Ioo
#print axioms HadwigerGnp.v1Poly_neg_on_Ioo
#check @HadwigerGnp.stage2_S2_coeff_identity
#print axioms HadwigerGnp.stage2_S2_coeff_identity
#check @HadwigerGnp.stage2_variance_ratio_coeff_identity
#print axioms HadwigerGnp.stage2_variance_ratio_coeff_identity
#check @HadwigerGnp.stage2_matched_exponent_identity
#print axioms HadwigerGnp.stage2_matched_exponent_identity
#check @HadwigerGnp.stage2_matched_exponent_neg
#print axioms HadwigerGnp.stage2_matched_exponent_neg
#check @HadwigerGnp.falling_factorial_disjoint_quad_coeff
#print axioms HadwigerGnp.falling_factorial_disjoint_quad_coeff
#check @HadwigerGnp.orthogonal_cov_double_cancellation
#print axioms HadwigerGnp.orthogonal_cov_double_cancellation
#check @HadwigerGnp.decOutsidePivotal_avoidFamily_eq
#print axioms HadwigerGnp.decOutsidePivotal_avoidFamily_eq
#check @HadwigerGnp.outsidePivotal_unique_per_block
#print axioms HadwigerGnp.outsidePivotal_unique_per_block
#check @HadwigerGnp.outsidePivotal_card_le
#print axioms HadwigerGnp.outsidePivotal_card_le
#check @HadwigerGnp.outsidePivotal_union_card_le
#print axioms HadwigerGnp.outsidePivotal_union_card_le
#check @HadwigerGnp.decreasing_pivotal_double_counting_nat
#print axioms HadwigerGnp.decreasing_pivotal_double_counting_nat
#check @HadwigerGnp.decreasing_pivotal_vertex_identity
#print axioms HadwigerGnp.decreasing_pivotal_vertex_identity
#check @HadwigerGnp.stage2_pivotal_step_le_three_div_s1
#print axioms HadwigerGnp.stage2_pivotal_step_le_three_div_s1

-- Pillar 5: RegimeBAndGaussianScale (14 declarations)
#check @HadwigerGnp.regimeBG_exact_identity
#print axioms HadwigerGnp.regimeBG_exact_identity
#check @HadwigerGnp.regimeBGtot_exact_identity
#print axioms HadwigerGnp.regimeBGtot_exact_identity
#check @HadwigerGnp.regimeBGtot_nonpos
#print axioms HadwigerGnp.regimeBGtot_nonpos
#check @HadwigerGnp.regimeBGtot_strict_neg
#print axioms HadwigerGnp.regimeBGtot_strict_neg
#check @HadwigerGnp.regimeBGtot_grid_barrier
#print axioms HadwigerGnp.regimeBGtot_grid_barrier
#check @HadwigerGnp.regimeB_cross_match_absorption
#print axioms HadwigerGnp.regimeB_cross_match_absorption
#check @HadwigerGnp.sigmaEdgeWindow_eq_sigmaEdge
#print axioms HadwigerGnp.sigmaEdgeWindow_eq_sigmaEdge
#check @HadwigerGnp.sigmaEdgeWindow_endpoints
#print axioms HadwigerGnp.sigmaEdgeWindow_endpoints
#check @HadwigerGnp.sigmaEdge_pos_and_strictAnti
#print axioms HadwigerGnp.sigmaEdge_pos_and_strictAnti
#check @HadwigerGnp.dtSensitivity_regime_identities
#print axioms HadwigerGnp.dtSensitivity_regime_identities
#check @HadwigerGnp.stdNormalPDF_integral_eq_one
#print axioms HadwigerGnp.stdNormalPDF_integral_eq_one
#check @HadwigerGnp.stdNormalCDF_sub_eq_intervalIntegral
#print axioms HadwigerGnp.stdNormalCDF_sub_eq_intervalIntegral
#check @HadwigerGnp.stdNormalCDF_symm_interval_lt_one
#print axioms HadwigerGnp.stdNormalCDF_symm_interval_lt_one
#check @HadwigerGnp.stdNormalCDF_two_point_le_symm
#print axioms HadwigerGnp.stdNormalCDF_two_point_le_symm

-- Palomar Twins (26 declarations)
#check @PalomarHadwigerGnp.condExpBlock_mul_le_of_zero
#print axioms PalomarHadwigerGnp.condExpBlock_mul_le_of_zero
#check @PalomarHadwigerGnp.condCovBlock_nonpos
#print axioms PalomarHadwigerGnp.condCovBlock_nonpos
#check @PalomarHadwigerGnp.prodMeasureWeight_isNA
#print axioms PalomarHadwigerGnp.prodMeasureWeight_isNA
#check @PalomarHadwigerGnp.na_prod_le
#print axioms PalomarHadwigerGnp.na_prod_le
#check @PalomarHadwigerGnp.naEmptyProb_eq_naFactor
#print axioms PalomarHadwigerGnp.naEmptyProb_eq_naFactor
#check @PalomarHadwigerGnp.na_log_ratio_upper_bound
#print axioms PalomarHadwigerGnp.na_log_ratio_upper_bound
#check @PalomarHadwigerGnp.disjointBlock_overlap_le
#print axioms PalomarHadwigerGnp.disjointBlock_overlap_le
#check @PalomarHadwigerGnp.bernoulli_exp_mgf_eq_prod
#print axioms PalomarHadwigerGnp.bernoulli_exp_mgf_eq_prod
#check @PalomarHadwigerGnp.connectivity_adjacency_decoupling_bound
#print axioms PalomarHadwigerGnp.connectivity_adjacency_decoupling_bound
#check @PalomarHadwigerGnp.pivotal_edge_double_counting
#print axioms PalomarHadwigerGnp.pivotal_edge_double_counting
#check @PalomarHadwigerGnp.edge_count_domination
#print axioms PalomarHadwigerGnp.edge_count_domination
#check @PalomarHadwigerGnp.nonEquitable_deficit_identity
#print axioms PalomarHadwigerGnp.nonEquitable_deficit_identity
#check @PalomarHadwigerGnp.caseII_ks1_lower_bound
#print axioms PalomarHadwigerGnp.caseII_ks1_lower_bound
#check @PalomarHadwigerGnp.caseII_pigeonhole_third
#print axioms PalomarHadwigerGnp.caseII_pigeonhole_third
#check @PalomarHadwigerGnp.pairOverlap_gap_le
#print axioms PalomarHadwigerGnp.pairOverlap_gap_le
#check @PalomarHadwigerGnp.contingency_table_pairOverlap_gap
#print axioms PalomarHadwigerGnp.contingency_table_pairOverlap_gap
#check @PalomarHadwigerGnp.v1Poly_nonpos
#print axioms PalomarHadwigerGnp.v1Poly_nonpos
#check @PalomarHadwigerGnp.stage2_S2_coeff_identity
#print axioms PalomarHadwigerGnp.stage2_S2_coeff_identity
#check @PalomarHadwigerGnp.orthogonal_cov_double_cancellation
#print axioms PalomarHadwigerGnp.orthogonal_cov_double_cancellation
#check @PalomarHadwigerGnp.outsidePivotal_union_card_le
#print axioms PalomarHadwigerGnp.outsidePivotal_union_card_le
#check @PalomarHadwigerGnp.stage2_pivotal_step_le_three_div_s1
#print axioms PalomarHadwigerGnp.stage2_pivotal_step_le_three_div_s1
#check @PalomarHadwigerGnp.regimeBGtot_exact_identity
#print axioms PalomarHadwigerGnp.regimeBGtot_exact_identity
#check @PalomarHadwigerGnp.regimeBGtot_strict_neg
#print axioms PalomarHadwigerGnp.regimeBGtot_strict_neg
#check @PalomarHadwigerGnp.dtSensitivity_regime_identities
#print axioms PalomarHadwigerGnp.dtSensitivity_regime_identities
#check @PalomarHadwigerGnp.stdNormalCDF_symm_interval_lt_one
#print axioms PalomarHadwigerGnp.stdNormalCDF_symm_interval_lt_one
#check @PalomarHadwigerGnp.stdNormalCDF_two_point_le_symm
#print axioms PalomarHadwigerGnp.stdNormalCDF_two_point_le_symm
