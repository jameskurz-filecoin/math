module

public import DegSeqVizing
public import PalomarSolution

/-!
# Axiom and Signature Audit for `DegSeqVizing` and `PalomarDegSeq`

Verifies exact type signatures and axiom dependencies for all 38 headline theorems across
Layers 1–5 in both `DegSeqVizing` and `PalomarDegSeq`. Every single declaration must depend
strictly on `[propext, Classical.choice, Quot.sound]`.
-/

-- Layer 1: Exact SimpleGraph Structural Theorems (Propositions 1–3)
#check @DegSeqVizing.card_simpleGraphs_with_classDeg
#print axioms DegSeqVizing.card_simpleGraphs_with_classDeg
#check @DegSeqVizing.prob_classDeg_eq_prod_div
#print axioms DegSeqVizing.prob_classDeg_eq_prod_div
#check @DegSeqVizing.walshEdge_orthonormal
#print axioms DegSeqVizing.walshEdge_orthonormal
#check @DegSeqVizing.starElemSym_eq_krawtchouk
#print axioms DegSeqVizing.starElemSym_eq_krawtchouk
#check @DegSeqVizing.psiK2_sq_eq
#print axioms DegSeqVizing.psiK2_sq_eq
#check @DegSeqVizing.walsh_star_and_2K2_annihilation
#print axioms DegSeqVizing.walsh_star_and_2K2_annihilation
#check @DegSeqVizing.psiP4_sub_eq_of_degree_eq
#print axioms DegSeqVizing.psiP4_sub_eq_of_degree_eq
#check @DegSeqVizing.c6_vs_2c3_deg_and_P4
#print axioms DegSeqVizing.c6_vs_2c3_deg_and_P4
#check @DegSeqVizing.psiP4_not_degMeasurable
#print axioms DegSeqVizing.psiP4_not_degMeasurable
#check @DegSeqVizing.regular_injP4_add_injC3
#print axioms DegSeqVizing.regular_injP4_add_injC3
#check @DegSeqVizing.hom_tree_regular
#print axioms DegSeqVizing.hom_tree_regular

-- Layer 2: Heterogeneous Block Simplicity, Ten-Piece Identities (R4), Affine Lemma F (R3)
#check @DegSeqVizing.lemma1H_hetero_block_reduction
#print axioms DegSeqVizing.lemma1H_hetero_block_reduction
#check @DegSeqVizing.lemma10H_step1_identities
#print axioms DegSeqVizing.lemma10H_step1_identities
#check @DegSeqVizing.lemma10H_R4_leading_gamma1
#print axioms DegSeqVizing.lemma10H_R4_leading_gamma1
#check @DegSeqVizing.cb_covariance_moment_identities
#print axioms DegSeqVizing.cb_covariance_moment_identities
#check @DegSeqVizing.lemmaF_affine_profile
#print axioms DegSeqVizing.lemmaF_affine_profile

-- Layer 3: Unequal-Block Stratified-Sample Concavity (Crown Jewel Lemma 7-H)
#check @DegSeqVizing.lemma7H_hessian_bounds
#print axioms DegSeqVizing.lemma7H_hessian_bounds
#check @DegSeqVizing.lemma7H_exponent_bound
#print axioms DegSeqVizing.lemma7H_exponent_bound
#check @DegSeqVizing.lemma7H_full_unequal_block
#print axioms DegSeqVizing.lemma7H_full_unequal_block

-- Layer 4: Bivariate Conditional CLT Exact Core (Lemma C)
#check @DegSeqVizing.finite_fourier_inversion
#print axioms DegSeqVizing.finite_fourier_inversion
#check @DegSeqVizing.orthogonalized_moments_zero
#print axioms DegSeqVizing.orthogonalized_moments_zero
#check @DegSeqVizing.binomial_exact_moments
#print axioms DegSeqVizing.binomial_exact_moments
#check @DegSeqVizing.binomial_cf_norm_le_exp
#print axioms DegSeqVizing.binomial_cf_norm_le_exp
#check @DegSeqVizing.lemmaC_step4_cf_triangle_bound
#print axioms DegSeqVizing.lemmaC_step4_cf_triangle_bound
#check @DegSeqVizing.lemmaC_step5_cf_outer_bound
#print axioms DegSeqVizing.lemmaC_step5_cf_outer_bound

-- Layer 5: Unimodal Averaging (Lemma A'), Filter.atTop Reductions (Theorems 1–3), Enumeration Domains
#check @DegSeqVizing.unimodal_interval_gap_bound
#print axioms DegSeqVizing.unimodal_interval_gap_bound
#check @DegSeqVizing.second_moment_zero_prob_le
#print axioms DegSeqVizing.second_moment_zero_prob_le
#check @DegSeqVizing.theorem3_of_lemmaD
#print axioms DegSeqVizing.theorem3_of_lemmaD
#check @DegSeqVizing.theorem2b_anti_concentration
#print axioms DegSeqVizing.theorem2b_anti_concentration
#check @DegSeqVizing.vizing_of_theorem_E0
#print axioms DegSeqVizing.vizing_of_theorem_E0
#check @DegSeqVizing.theorem1_vizing_of_sprinkle_and_E0
#print axioms DegSeqVizing.theorem1_vizing_of_sprinkle_and_E0
#check @DegSeqVizing.mw91_big_piece_hyp
#print axioms DegSeqVizing.mw91_big_piece_hyp
#check @DegSeqVizing.mw91_small_piece_hyp
#print axioms DegSeqVizing.mw91_small_piece_hyp
#check @DegSeqVizing.gmw06_large_cut_hyp
#print axioms DegSeqVizing.gmw06_large_cut_hyp
#check @DegSeqVizing.gmw06_IO_cut_hyp
#print axioms DegSeqVizing.gmw06_IO_cut_hyp
#check @DegSeqVizing.gmw06_IO_higher_terms_zero
#print axioms DegSeqVizing.gmw06_IO_higher_terms_zero
#check @DegSeqVizing.gmw06_AB_cut_hyp
#print axioms DegSeqVizing.gmw06_AB_cut_hyp
#check @DegSeqVizing.lw23_aqe_hyp
#print axioms DegSeqVizing.lw23_aqe_hyp

-- Layer 6: PalomarSolution Wrapper Verification (all 38 declarations)
#print axioms PalomarDegSeq.card_simpleGraphs_with_classDeg
#print axioms PalomarDegSeq.prob_classDeg_eq_prod_div
#print axioms PalomarDegSeq.walshEdge_orthonormal
#print axioms PalomarDegSeq.starElemSym_eq_krawtchouk
#print axioms PalomarDegSeq.psiK2_sq_eq
#print axioms PalomarDegSeq.walsh_star_and_2K2_annihilation
#print axioms PalomarDegSeq.psiP4_sub_eq_of_degree_eq
#print axioms PalomarDegSeq.c6_vs_2c3_deg_and_P4
#print axioms PalomarDegSeq.psiP4_not_degMeasurable
#print axioms PalomarDegSeq.regular_injP4_add_injC3
#print axioms PalomarDegSeq.hom_tree_regular
#print axioms PalomarDegSeq.lemma1H_hetero_block_reduction
#print axioms PalomarDegSeq.lemma10H_step1_identities
#print axioms PalomarDegSeq.lemma10H_R4_leading_gamma1
#print axioms PalomarDegSeq.cb_covariance_moment_identities
#print axioms PalomarDegSeq.lemmaF_affine_profile
#print axioms PalomarDegSeq.lemma7H_hessian_bounds
#print axioms PalomarDegSeq.lemma7H_exponent_bound
#print axioms PalomarDegSeq.lemma7H_full_unequal_block
#print axioms PalomarDegSeq.finite_fourier_inversion
#print axioms PalomarDegSeq.orthogonalized_moments_zero
#print axioms PalomarDegSeq.binomial_exact_moments
#print axioms PalomarDegSeq.binomial_cf_norm_le_exp
#print axioms PalomarDegSeq.lemmaC_step4_cf_triangle_bound
#print axioms PalomarDegSeq.lemmaC_step5_cf_outer_bound
#print axioms PalomarDegSeq.unimodal_interval_gap_bound
#print axioms PalomarDegSeq.second_moment_zero_prob_le
#print axioms PalomarDegSeq.theorem3_of_lemmaD
#print axioms PalomarDegSeq.theorem2b_anti_concentration
#print axioms PalomarDegSeq.vizing_of_theorem_E0
#print axioms PalomarDegSeq.theorem1_vizing_of_sprinkle_and_E0
#print axioms PalomarDegSeq.mw91_big_piece_hyp
#print axioms PalomarDegSeq.mw91_small_piece_hyp
#print axioms PalomarDegSeq.gmw06_large_cut_hyp
#print axioms PalomarDegSeq.gmw06_IO_cut_hyp
#print axioms PalomarDegSeq.gmw06_IO_higher_terms_zero
#print axioms PalomarDegSeq.gmw06_AB_cut_hyp
#print axioms PalomarDegSeq.lw23_aqe_hyp
