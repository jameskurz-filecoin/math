module

public import DominationProducts
public import PalomarSolution

/-!
# Axiom and Signature Audit for `DominationProducts` and `PalomarDomProd`

Verifies the exact type signatures and axiom dependencies of every headline theorem
across both `DominationProducts` and `PalomarDomProd`.
Every declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

-- 1. Regularity-Free Cover Lemma & Covering Function Extremum
#check @DominationProducts.exists_matching_ge_two_thirds_weight
#print axioms DominationProducts.exists_matching_ge_two_thirds_weight
#check @DominationProducts.regularity_free_cover_lemma
#print axioms DominationProducts.regularity_free_cover_lemma
#check @DominationProducts.domNum_le_add_coveringG
#print axioms DominationProducts.domNum_le_add_coveringG
#check @DominationProducts.domNum_le_coveringG_of_fracDom
#print axioms DominationProducts.domNum_le_coveringG_of_fracDom
#check @DominationProducts.concave_greedy_matching_cover
#print axioms DominationProducts.concave_greedy_matching_cover
#check @DominationProducts.domNum_le_coveringG
#print axioms DominationProducts.domNum_le_coveringG
#check @DominationProducts.four_mul_coveringG_sub_le
#print axioms DominationProducts.four_mul_coveringG_sub_le

-- 2. Weighted CFR & Finite Deterministic Core (Lemma E')
#check @DominationProducts.cfr_two_cover
#print axioms DominationProducts.cfr_two_cover
#check @DominationProducts.vizing_of_cfr_rat
#print axioms DominationProducts.vizing_of_cfr_rat
#check @DominationProducts.sum_cfrPrice_singleton_le_overlap
#print axioms DominationProducts.sum_cfrPrice_singleton_le_overlap
#check @DominationProducts.sum_cfrSave_singleton_ge_of_mem_missed
#print axioms DominationProducts.sum_cfrSave_singleton_ge_of_mem_missed
#check @DominationProducts.vizing_of_lemma_E_prime
#print axioms DominationProducts.vizing_of_lemma_E_prime

-- 3. Three-Line Italian & {2}-Domination Product Packing Theorems
#check @DominationProducts.italian_product_packing_frac
#print axioms DominationProducts.italian_product_packing_frac
#check @DominationProducts.italianDomNum_boxProd_ge_packing
#print axioms DominationProducts.italianDomNum_boxProd_ge_packing
#check @DominationProducts.italianDomNum_boxProd_uniform
#print axioms DominationProducts.italianDomNum_boxProd_uniform
#check @DominationProducts.twoDomNum_boxProd_ge_packing
#print axioms DominationProducts.twoDomNum_boxProd_ge_packing

-- 4. End-to-End Slope-4 Bound, Universal 11/12 Gap Bound, and Bounded-Ratio / Regular d >= 27
#check @DominationProducts.vizing_four_bound_real
#print axioms DominationProducts.vizing_four_bound_real
#check @DominationProducts.vizing_four_bound
#print axioms DominationProducts.vizing_four_bound
#check @DominationProducts.theorem3_eleven_twelfths
#print axioms DominationProducts.theorem3_eleven_twelfths
#check @DominationProducts.theorem4_general
#print axioms DominationProducts.theorem4_general
#check @DominationProducts.harmonic_sq_le_regular_ge_27
#print axioms DominationProducts.harmonic_sq_le_regular_ge_27
#check @DominationProducts.theorem4_regular_ge_27
#print axioms DominationProducts.theorem4_regular_ge_27

-- 5. PalomarSolution Wrapper Verification
#print axioms PalomarDomProd.regularity_free_cover_lemma
#print axioms PalomarDomProd.domNum_le_coveringG_of_fracDom
#print axioms PalomarDomProd.italian_product_packing_frac
#print axioms PalomarDomProd.italianDomNum_boxProd_ge_packing
#print axioms PalomarDomProd.twoDomNum_boxProd_ge_packing
#print axioms PalomarDomProd.vizing_four_bound
#print axioms PalomarDomProd.theorem3_eleven_twelfths
#print axioms PalomarDomProd.theorem4_general
#print axioms PalomarDomProd.theorem4_regular_ge_27
#print axioms PalomarDomProd.vizing_of_lemma_E_prime
