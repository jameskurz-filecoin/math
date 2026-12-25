module

public import RandomVizing
public import PalomarSolution

/-!
# Axiom and Signature Audit for `RandomVizing` and `PalomarRandViz`

Verifies the exact type signatures and axiom dependencies of every headline theorem
across both `RandomVizing` and `PalomarRandViz`:
1. Weighted CFR (real & rational) and exact singleton identities
2. Pin-free `Theorem E₀` (Theorem 4.2) with exact Bernoulli product measure
3. Finite Deterministic Weighted-CFR Core `Lemma E′` (Remark 4.4)
4. Finite analytic core for Lemma 2.1(a) and Lemma 2.3(a),(b) + 3-line Negative Association
5. `PalomarSolution` wrapper verification (`PalomarRandViz.*`)
-/

-- 1. Weighted CFR
#check @RandomVizing.cfr_two_cover
#print axioms RandomVizing.cfr_two_cover
#check @RandomVizing.vizing_of_cfr_real
#print axioms RandomVizing.vizing_of_cfr_real
#check @RandomVizing.vizing_of_cfr_rat
#print axioms RandomVizing.vizing_of_cfr_rat

-- 2. Pin-Free Theorem E₀ (Theorem 4.2)
#check @RandomVizing.sum_prodProb_eq_one
#print axioms RandomVizing.sum_prodProb_eq_one
#check @RandomVizing.sum_prodProb_disjoint_and_hit
#print axioms RandomVizing.sum_prodProb_disjoint_and_hit
#check @RandomVizing.vizing_of_theorem_E0
#print axioms RandomVizing.vizing_of_theorem_E0

-- 3. Finite Deterministic Weighted-CFR Core (Lemma E′)
#check @RandomVizing.vizing_of_lemma_E_prime
#print axioms RandomVizing.vizing_of_lemma_E_prime

-- 4. Finite Analytic Core for Lemmas 2.1 and 2.3 (3-Line Negative Association + Pair Inequalities)
#check @RandomVizing.negAssoc_bernoulli_nonzero
#print axioms RandomVizing.negAssoc_bernoulli_nonzero
#check @RandomVizing.cf_modulus_sq_le_exp
#print axioms RandomVizing.cf_modulus_sq_le_exp
#check @RandomVizing.lemma2_outside_bound
#print axioms RandomVizing.lemma2_outside_bound
#check @RandomVizing.lemma2_inside_identity
#print axioms RandomVizing.lemma2_inside_identity
#check @RandomVizing.lemma2_inside_factor
#print axioms RandomVizing.lemma2_inside_factor
#check @RandomVizing.lemma2b_outside_bound
#print axioms RandomVizing.lemma2b_outside_bound

-- 5. PalomarSolution Wrapper Verification
#print axioms PalomarRandViz.vizing_of_theorem_E0
#print axioms PalomarRandViz.vizing_of_lemma_E_prime
#print axioms PalomarRandViz.vizing_of_cfr_real
#print axioms PalomarRandViz.vizing_of_cfr_rat
#print axioms PalomarRandViz.negAssoc_bernoulli_nonzero
#print axioms PalomarRandViz.cf_modulus_sq_le_exp
#print axioms PalomarRandViz.lemma2_outside_bound
#print axioms PalomarRandViz.lemma2_inside_factor
#print axioms PalomarRandViz.lemma2b_outside_bound
