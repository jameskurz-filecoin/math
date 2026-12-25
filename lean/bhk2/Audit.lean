module

public import BHK2
public import PalomarSolution

/-!
# Axiom & Signature Audit for the Flagship BHK `k = 2` Formalization

Checks the type signatures and exact axiom dependencies of every headline theorem
across both `BHK2` and `PalomarBHK2`. Every theorem must depend ONLY on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- Theorem 1: Column Server Potential Bound
#check @BHK2.twoDom_boxProd_ge_theta
#print axioms BHK2.twoDom_boxProd_ge_theta
#check @BHK2.twoDom_boxProd_ge_theta_univ
#print axioms BHK2.twoDom_boxProd_ge_theta_univ

-- Theorem 2: Set-Level Server Fair Reception
#check @BHK2.twoDom_boxProd_ge_sfr2
#print axioms BHK2.twoDom_boxProd_ge_sfr2

-- Theorem 3: Uniform Degree Bounds, Ore, Exact Cubic BHK k=2, Exact 1-Subdivision BHK k=2
#check @BHK2.ore_domNum_le
#print axioms BHK2.ore_domNum_le
#check @BHK2.twoDom_boxProd_ge_of_maxDeg_ge_two
#print axioms BHK2.twoDom_boxProd_ge_of_maxDeg_ge_two
#check @BHK2.twoDom_boxProd_ge_of_maxDeg_le_two
#print axioms BHK2.twoDom_boxProd_ge_of_maxDeg_le_two
#check @BHK2.twoDom_boxProd_ge_of_regular
#print axioms BHK2.twoDom_boxProd_ge_of_regular
#check @BHK2.bhk2_of_minDeg_ge_one_maxDeg_le_three
#print axioms BHK2.bhk2_of_minDeg_ge_one_maxDeg_le_three
#check @BHK2.bhk2_of_cubic
#print axioms BHK2.bhk2_of_cubic
#check @BHK2.bhk2_of_subdivision
#print axioms BHK2.bhk2_of_subdivision

-- Theorem 4: Target-Set Reduction Lemma for θ_T(H) ≥ γ_H(T)
#check @BHK2.theta_reduction_lemma
#print axioms BHK2.theta_reduction_lemma

-- Theorem 5: Sharp C₄ Constant & Exact Refutation of γ_{2}(G □ C₄) ≥ γ(G) γ_{2}(C₄)
#check @BHK2.twoDomNum_cycle4
#print axioms BHK2.twoDomNum_cycle4
#check @BHK2.twoDom_boxProd_cycle4_ge
#print axioms BHK2.twoDom_boxProd_cycle4_ge
#check @BHK2.twoDomNum_gadgetC4_boxProd_cycle4_le
#print axioms BHK2.twoDomNum_gadgetC4_boxProd_cycle4_le
#check @BHK2.domNum_gadgetC4_ge
#print axioms BHK2.domNum_gadgetC4_ge
#check @BHK2.conjectureS_refutation_family
#print axioms BHK2.conjectureS_refutation_family
#check @BHK2.conjectureS_refutation_cycle4
#print axioms BHK2.conjectureS_refutation_cycle4

-- Theorem 6: Universal Max-Domination Rounding
#check @BHK2.exists_maxDom_intervals
#print axioms BHK2.exists_maxDom_intervals
#check @BHK2.universal_maxDom_rounding
#print axioms BHK2.universal_maxDom_rounding
#check @BHK2.domNumTarget_le_of_maxDom
#print axioms BHK2.domNumTarget_le_of_maxDom

-- Theorem 7: Adaptive Reduction Lemma & Girth-≥-5 Reducibility
#check @BHK2.extreme_point_bound
#print axioms BHK2.extreme_point_bound
#check @BHK2.deg_le_two_not_mem_target_reducible
#print axioms BHK2.deg_le_two_not_mem_target_reducible
#check @BHK2.two_deg2_neighbors_reducible
#print axioms BHK2.two_deg2_neighbors_reducible
#check @BHK2.no_two_deg2_neighbors_of_no_short_cycles
#print axioms BHK2.no_two_deg2_neighbors_of_no_short_cycles
#check @BHK2.adaptive_theta_reduction_lemma
#print axioms BHK2.adaptive_theta_reduction_lemma

-- Theorem 8: Covering Function G & Asymptotic P ≥ 18 Regular-Graph Bound
#check @BHK2.coveringG_nat_eq_harmonic
#print axioms BHK2.coveringG_nat_eq_harmonic
#check @BHK2.coveringG_le_self
#print axioms BHK2.coveringG_le_self
#check @BHK2.coveringG_le_one_add_log
#print axioms BHK2.coveringG_le_one_add_log
#check @BHK2.sfr2_largeP_core
#print axioms BHK2.sfr2_largeP_core
#check @BHK2.sfr2_largeP_of_coveringG
#print axioms BHK2.sfr2_largeP_of_coveringG

-- Theorem 9: Concave Greedy–Fractional-Matching Cover & 2/3-Matching Bound
#check @BHK2.exists_matching_ge_two_thirds_weight
#print axioms BHK2.exists_matching_ge_two_thirds_weight
#check @BHK2.concave_greedy_matching_cover
#print axioms BHK2.concave_greedy_matching_cover
#check @BHK2.domNum_le_coveringG
#print axioms BHK2.domNum_le_coveringG

-- PalomarSolution Wrapper Verification
#print axioms PalomarBHK2.twoDom_boxProd_ge_theta
#print axioms PalomarBHK2.twoDom_boxProd_ge_sfr2
#print axioms PalomarBHK2.twoDom_boxProd_ge_of_maxDeg_ge_two
#print axioms PalomarBHK2.twoDom_boxProd_ge_of_maxDeg_le_two
#print axioms PalomarBHK2.twoDom_boxProd_ge_of_regular
#print axioms PalomarBHK2.bhk2_of_cubic
#print axioms PalomarBHK2.bhk2_of_subdivision
#print axioms PalomarBHK2.theta_reduction_lemma
#print axioms PalomarBHK2.twoDomNum_cycle4
#print axioms PalomarBHK2.twoDom_boxProd_cycle4_ge
#print axioms PalomarBHK2.conjectureS_refutation_cycle4
#print axioms PalomarBHK2.universal_maxDom_rounding
#print axioms PalomarBHK2.extreme_point_bound
#print axioms PalomarBHK2.no_two_deg2_neighbors_of_no_short_cycles
#print axioms PalomarBHK2.adaptive_theta_reduction_lemma
#print axioms PalomarBHK2.coveringG_nat_eq_harmonic
#print axioms PalomarBHK2.coveringG_le_one_add_log
#print axioms PalomarBHK2.sfr2_largeP_core
#print axioms PalomarBHK2.sfr2_largeP_of_coveringG
#print axioms PalomarBHK2.exists_matching_ge_two_thirds_weight
#print axioms PalomarBHK2.concave_greedy_matching_cover
#print axioms PalomarBHK2.domNum_le_coveringG
