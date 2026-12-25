module

public import RandomRegular
public import PalomarSolution

/-!
# Axiom and Signature Audit for `RandomRegular` and `PalomarRandReg`

Verifies the exact type signatures and axiom dependencies of every headline theorem
across both `RandomRegular` and `PalomarRandReg`:
1. Dominating-set extension inequality (`Proposition 2.3(iii)`)
2. Block-reduction simplicity algebra (`Lemma 2.1(a)`)
3. Poisson-binomial Fourier modulus bound (`Lemma 3.1`)
4. Stratified-sample concavity at sharp `4 z*` (`Lemma 3.3`)
5. Marked-pair stratification concavity core (`Lemma 3.4`)
6. Bipartite exposure step & ten-piece simplicity cancellation (`Lemmas 6.2–6.3`)
7. `PalomarSolution` wrapper verification (`PalomarRandReg.*`)
-/

-- 1. Dominating-Set Extension Inequality (Proposition 2.3(iii))
#check @RandomRegular.domSets_extension_ineq
#print axioms RandomRegular.domSets_extension_ineq
#check @RandomRegular.domSets_card_mono
#print axioms RandomRegular.domSets_card_mono

-- 2. Block-Reduction Simplicity Algebra (Lemma 2.1(a))
#check @RandomRegular.block_simplicity_algebra
#print axioms RandomRegular.block_simplicity_algebra

-- 3. Poisson-Binomial Fourier Modulus Bound (Lemma 3.1)
#check @RandomRegular.poisson_binomial_cf_prod_le_exp
#print axioms RandomRegular.poisson_binomial_cf_prod_le_exp
#check @RandomRegular.poisson_binomial_cf_norm_sq_le_exp
#print axioms RandomRegular.poisson_binomial_cf_norm_sq_le_exp

-- 4. Stratified-Sample Concavity at Sharp 4 z* (Lemma 3.3)
#check @RandomRegular.stratified_kl_excess
#print axioms RandomRegular.stratified_kl_excess
#check @RandomRegular.log_one_sub_mul_exp_le
#print axioms RandomRegular.log_one_sub_mul_exp_le
#check @RandomRegular.stratified_block_hit_bound
#print axioms RandomRegular.stratified_block_hit_bound
#check @RandomRegular.stratified_concavity_four_z
#print axioms RandomRegular.stratified_concavity_four_z

-- 5. Marked-Pair Stratification Concavity Core (Lemma 3.4)
#check @RandomRegular.marked_pairs_cross_term_bound
#print axioms RandomRegular.marked_pairs_cross_term_bound
#check @RandomRegular.marked_pairs_four_strata_bound
#print axioms RandomRegular.marked_pairs_four_strata_bound
#check @RandomRegular.marked_pairs_kl_excess
#print axioms RandomRegular.marked_pairs_kl_excess
#check @RandomRegular.marked_pairs_concavity_core
#print axioms RandomRegular.marked_pairs_concavity_core

-- 6. Bipartite Exposure Step & Ten-Piece Simplicity Cancellation (Lemmas 6.2–6.3)
#check @RandomRegular.indicator_ge_two_lower_bound
#print axioms RandomRegular.indicator_ge_two_lower_bound
#check @RandomRegular.high_deg_count_ge_half_D3_sub_D5
#print axioms RandomRegular.high_deg_count_ge_half_D3_sub_D5
#check @RandomRegular.bipartite_exposure_step_bound
#print axioms RandomRegular.bipartite_exposure_step_bound
#check @RandomRegular.bipartite_exposure_avoidance_bound
#print axioms RandomRegular.bipartite_exposure_avoidance_bound
#check @RandomRegular.ten_piece_simplicity_cancellation
#print axioms RandomRegular.ten_piece_simplicity_cancellation
#check @RandomRegular.ten_piece_scalar_cancellation
#print axioms RandomRegular.ten_piece_scalar_cancellation

-- 7. PalomarSolution Wrapper Verification
#print axioms PalomarRandReg.domSets_extension_ineq
#print axioms PalomarRandReg.block_simplicity_algebra
#print axioms PalomarRandReg.poisson_binomial_cf_prod_le_exp
#print axioms PalomarRandReg.stratified_kl_excess
#print axioms PalomarRandReg.log_one_sub_mul_exp_le
#print axioms PalomarRandReg.stratified_block_hit_bound
#print axioms PalomarRandReg.stratified_concavity_four_z
#print axioms PalomarRandReg.marked_pairs_cross_term_bound
#print axioms PalomarRandReg.marked_pairs_four_strata_bound
#print axioms PalomarRandReg.marked_pairs_concavity_core
#print axioms PalomarRandReg.indicator_ge_two_lower_bound
#print axioms PalomarRandReg.bipartite_exposure_step_bound
#print axioms PalomarRandReg.bipartite_exposure_avoidance_bound
#print axioms PalomarRandReg.ten_piece_simplicity_cancellation
#print axioms PalomarRandReg.ten_piece_scalar_cancellation
