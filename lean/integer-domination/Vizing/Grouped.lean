module
public import Vizing.Rounding

/-! Rounding with one correction per group. The groups need not have
disjoint neighbourhoods. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

private lemma mixProd (s : Finset I) (a b : I → ℝ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ∏ i ∈ s, (p*a i + (1-p)*b i) ≤
      p * (∏ i ∈ s, a i) + (1-p) * (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    have h : 0 ≤ p*a i+(1-p)*b i :=
      add_nonneg (mul_nonneg hp (ha i)) (mul_nonneg (by linarith) ((ha i).trans (hab i)))
    refine (mul_le_mul_of_nonneg_left ih h).trans ?_
    have z : (∏ i ∈ s, a i) ≤ ∏ i ∈ s, b i :=
      prod_le_prod₀ (fun j _ => ha j) (fun j _ => hab j)
    have pos := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h1))
      (mul_nonneg (sub_nonneg.mpr (hab i)) (sub_nonneg.mpr z))
    linarith only [pos]

private def skipProb (r : V → ℝ) (s R S : Finset V) :=
  if Disjoint R S then exp (-(∑ v ∈ s ∩ S, r v)) else 0

omit [Fintype V] in
private lemma skipProbStep (r : V → ℝ) (s R S : Finset V) (v : V) (hv : v ∉ s) :
    skipProb r (insert v s) R S =
    exp (-r v) * skipProb r s R S + (1-exp (-r v))*skipProb r s (insert v R) S := by
  by_cases h : v ∈ S
  · have h' : v ∉ s ∩ S := by simp [hv]
    simp only [skipProb,disjoint_insert_left,h,not_true_eq_false,false_and,ite_false,
      insert_inter_of_mem h,sum_insert h',neg_add,exp_add]
    split <;> ring
  · simp only [skipProb,disjoint_insert_left,h,not_false_eq_true,true_and,insert_inter_of_notMem h]
    ring

omit [Fintype V] in
private lemma skipProbBounds (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (s R S : Finset V) (v : V) :
    0 ≤ 1-skipProb r s R S ∧ 1-skipProb r s R S ≤ 1-skipProb r s (insert v R) S := by
  have h : exp (-(∑ v ∈ s ∩ S, r v)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun i _ => hr i)))
  have p := exp_pos (-(∑ v ∈ s ∩ S, r v))
  simp only [skipProb,disjoint_insert_left]
  split_ifs <;> first | tauto | constructor <;> linarith

/-- The expectation bound for paying once if any member of a block is missed.
The separate linear part allows either sign, so it also pays selection costs. -/
theorem groupedAverage (r : V → ℝ) (hr : ∀ v, 0 ≤ r v)
    (S : I → Finset V) (c : I → ℝ) (T : Finset I) (P : Finset (Finset I)) (B : ℝ)
    (det : ∀ R : Finset V, B ≤
      (∑ i ∈ T, if Disjoint R (S i) then c i else 0) +
      ∑ D ∈ P, if ∃ i ∈ D, Disjoint R (S i) then (1:ℝ) else 0) :
    B ≤ (∑ i ∈ T, c i * exp (-(∑ v ∈ S i, r v))) +
      ∑ D ∈ P, (1 - ∏ i ∈ D, (1 - exp (-(∑ v ∈ S i, r v)))) := by
  classical
  let f (s R : Finset V) := (∑ i ∈ T, c i * skipProb r s R (S i)) +
    ∑ D ∈ P, (1 - ∏ i ∈ D, (1 - skipProb r s R (S i)))
  have step (s R : Finset V) : B ≤ f s R := by
    induction s using Finset.induction_on generalizing R with
    | empty =>
      apply (det R).trans_eq
      unfold f
      congr 1
      · apply sum_congr rfl
        intro i _
        simp [skipProb,mul_ite]
      · apply sum_congr rfl
        intro D _
        split
        · next h =>
          obtain ⟨i,hi,hd⟩ := h
          rw [prod_eq_zero hi (by simp [skipProb,hd]),sub_zero]
        · next h =>
          push Not at h
          rw [prod_eq_one (fun i hi => by simp [skipProb,h i hi]), sub_self]
    | @insert v s hv ih =>
      let p := exp (-r v)
      have hp : 0 ≤ p := (exp_pos _).le
      have h1 : p ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (hr v))
      calc
        B = p * B + (1-p) * B := by ring
        _ ≤ p * f s R + (1-p) * f s (insert v R) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
            (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr h1))
        _ ≤ f (insert v s) R := by
          unfold f
          rw [mul_add,mul_add,add_add_add_comm]
          simp only [mul_sum,← sum_add_distrib]
          apply add_le_add
          · apply sum_le_sum
            intro i _
            rw [skipProbStep r s R _ v hv]
            unfold p
            exact le_of_eq (by ring)
          · apply sum_le_sum
            intro D _
            have aux := mixProd D (fun i => 1-skipProb r s R (S i))
              (fun i => 1-skipProb r s (insert v R) (S i)) p hp h1
              (fun i => (skipProbBounds r hr s R (S i) v).1)
              (fun i => (skipProbBounds r hr s R (S i) v).2)
            have eq (i : I) : 1-skipProb r (insert v s) R (S i) =
                p*(1-skipProb r s R (S i)) + (1-p)*(1-skipProb r s (insert v R) (S i)) := by
              rw [skipProbStep r s R _ v hv]
              unfold p; ring
            simp only [eq]
            linarith only [aux]
  simpa [f,skipProb] using step univ ∅


omit [DecidableEq I] in
theorem groupPrice (D : Finset I) (w : I → ℝ) {b : ℝ} (hb : b < 1)
    (hw : ∀ i ∈ D, w i < 1) :
    1 - ∏ i ∈ D, (1-w i) ≤
      1 - (1-b)^D.card + (1-b)^D.card * ∑ i ∈ D, (w i-b)/(1-w i) := by
  let a := fun i => (1-w i)/(1-b)
  have ha (i) (hi : i ∈ D) : 0 < a i :=
    div_pos (sub_pos.mpr (hw i hi)) (sub_pos.mpr hb)
  have aux (i) (hi : i ∈ D) : -(log (a i)) ≤ (w i-b)/(1-w i) := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr (ha i hi))).trans_eq
    unfold a
    rw [inv_div]
    rw [div_sub_one (sub_pos.mpr (hw i hi)).ne']
    ring
  have sum := sum_le_sum aux
  rw [sum_neg_distrib,← Real.log_prod (fun i hi => (ha i hi).ne')] at sum
  have h := log_le_sub_one_of_pos (prod_pos ha)
  have e : ((1-b)^D.card) * ∏ i ∈ D, a i = ∏ i ∈ D, (1-w i) := by
    simp only [a,prod_div_distrib,prod_const]
    field_simp [sub_pos.mpr hb]
  have hp := pow_pos (sub_pos.mpr hb) D.card
  linarith only [e,mul_le_mul_of_nonneg_left sum hp.le,mul_le_mul_of_nonneg_left h hp.le]

lemma pairPrice {x y : ℝ} (x0 : 0.19 ≤ x) (x1 : x ≤ 0.5)
    (y0 : 0.19 ≤ y) (y1 : y ≤ 0.5) :
    1-(1-x)*(1-y) ≤ (0.71*x+0.055)+(0.71*y+0.055) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr y0),
    mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]

/-- Peel groups of k sharing a center. The rest meets each neighborhood
in fewer than k targets. The sum identity expresses disjointness. -/
theorem peelGroups (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (U : Finset V) :
    ∃ (T : Finset V) (P : Finset (Finset V)), T ⊆ U ∧
      (∀ v, (T ∩ closedNbhd G v).card < k) ∧
      (∀ D ∈ P, D ⊆ U ∧ D.card = k ∧ ∃ v, D ⊆ closedNbhd G v) ∧
      (∀ i ∈ U, i ∈ T ∨ ∃ D ∈ P, i ∈ D) ∧
      ∀ f : V → ℝ, ∑ i ∈ U, f i = ∑ i ∈ T, f i + ∑ D ∈ P, ∑ i ∈ D, f i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hs : ∀ v, (U ∩ closedNbhd G v).card < k
    · exact ⟨U,∅,Subset.rfl,hs,by simp,fun i hi => Or.inl hi,by simp⟩
    push Not at hs
    obtain ⟨v,hv⟩ := hs
    obtain ⟨D,hD,e⟩ := exists_subset_card_eq hv
    have du := hD.trans inter_subset_left
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card by omega)
    have lt : U \ D ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,du hi,fun h => (mem_sdiff.mp h).2 hi⟩
    obtain ⟨T,P,tu,ts,ds,cv,sm⟩ := ih _ lt
    have dn : D ∉ P := fun h => (mem_sdiff.mp ((ds D h).1 hi)).2 hi
    refine ⟨T,insert D P,tu.trans sdiff_subset,ts,?_,?_,?_⟩
    · intro E he
      rcases mem_insert.mp he with rfl|he
      · exact ⟨du,e,v,hD.trans inter_subset_right⟩
      exact ⟨(ds _ he).1.trans sdiff_subset,(ds _ he).2⟩
    · intro j hj
      by_cases h : j ∈ D
      · exact Or.inr ⟨D,mem_insert_self _ _,h⟩
      rcases cv j (mem_sdiff.mpr ⟨hj,h⟩) with h|⟨A,ha,hj⟩
      · exact Or.inl h
      exact Or.inr ⟨A,mem_insert_of_mem ha,hj⟩
    · intro f
      rw [sum_insert dn,← sum_sdiff du,sm]
      ring

end
end Vizing
