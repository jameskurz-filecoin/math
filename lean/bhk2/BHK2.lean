module

public import BHK2.Defs
public import BHK2.SFR2
public import BHK2.Theta
public import BHK2.Corollaries
public import BHK2.ReductionLemma
public import BHK2.ConjectureSRefutation
public import BHK2.MaxDomRounding
public import BHK2.AdaptiveReduction
public import BHK2.RegularLargeP
public import BHK2.CoveringLemma

/-!
# Flagship BHK `k = 2` Formalization (`γ_{2}(G □ H) ≥ γ(G) γ(H)`)

Root library module re-exporting all ten core modules:
- `BHK2.Defs`: Mathlib-native definitions (`domNum`, `domNumTarget`, `twoDomNum`, `IsThetaFeasible`, `IsSFR2Feasible`) and Ore's domination bound
- `BHK2.SFR2`: Theorem 2 — Set-Level Server Fair Reception (`twoDom_boxProd_ge_sfr2`)
- `BHK2.Theta`: Theorem 1 — Server-Client LP Bound (`twoDom_boxProd_ge_theta`)
- `BHK2.Corollaries`: Theorem 3 — Uniform maximum-degree & regular bounds, unconditional exact BHK `k = 2` for all cubic graphs (`bhk2_of_cubic`) and all 1-subdivisions (`bhk2_of_subdivision`)
- `BHK2.ReductionLemma`: Theorem 4 — Reduction Lemma for `θ_T(H) ≥ γ_H(T)` (`theta_reduction_lemma`)
- `BHK2.ConjectureSRefutation`: Theorem 5 — Exact refutation of `γ_{2}(G □ C_4) ≥ γ(G) γ_{2}(C_4)` (`conjectureS_refutation_family`, `conjectureS_refutation_cycle4`) and sharp `8/3` lower bound (`twoDom_boxProd_cycle4_ge`)
- `BHK2.MaxDomRounding`: Theorem 6 — Universal Max-Domination Rounding (`universal_maxDom_rounding`, `domNumTarget_le_of_maxDom`)
- `BHK2.AdaptiveReduction`: Theorem 7 — Adaptive Reduction Lemma (`adaptive_theta_reduction_lemma`), exact extreme-point bound (`extreme_point_bound`), and girth-≥-5 no-two-degree-2-neighbors theorem (`no_two_deg2_neighbors_of_no_short_cycles`)
- `BHK2.RegularLargeP`: Theorem 8 — Covering function bounds (`coveringG_nat_eq_harmonic`, `coveringG_le_one_add_log`) and the exact asymptotic $P \ge 18$ regular-graph `SFR₂` theorem (`sfr2_largeP_core`, `sfr2_largeP_of_coveringG`)
- `BHK2.CoveringLemma`: Theorem 9 — Concave Greedy–Fractional-Matching Cover: elementary $2/3$ fractional-matching bound (`exists_matching_ge_two_thirds_weight`), full greedy-peeling + matching cover (`concave_greedy_matching_cover`), and global domination corollary (`domNum_le_coveringG`)
-/
