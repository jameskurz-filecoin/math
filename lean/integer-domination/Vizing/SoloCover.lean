module
public import Vizing.SoloSwap

/-! Combine the heavy cover and the light swap, then average over samples. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W} {w : V → ℕ}

def smHeavy (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset V) (Y : Finset W)
    (F : V × W → ℕ) := X.filter fun i => 0.152 ≤ smCard H Y (supp F i)

def smPrice (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset V) (Y : Finset W)
    (w : V → ℕ) (P : V → Finset W) (i : V) :=
  if i ∈ X then if w i = 0 then min (3.19635/3) (7*smCard H Y (P i)) else 3.19635/3 else 0

def smRest (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W) (F : V × W → ℕ)
    (w : V → ℕ) (i : V) := (rest F w i:ℝ)/gammaSet H Y

theorem TightThree.smDet (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (hw : IsTwoPackingOn G (smHeavy H X Y F) w)
    (opt : ∑ i, w i = rho2Set G (smHeavy H X Y F))
    {P : V → Finset W} (sub : ∀ i, P i ⊆ supp F i)
    (surv : ∀ i ∈ X, ∀ k ∈ missedTargets H Y (P i),
      ∃ j ∈ (closedNbhd G i).erase i, 0 < remF F w j k) (R : Finset V) :
    3.19635*gammaSet G X ≤ 3.19635*R.card + 3.19635/3*(∑ i, w i : ℕ) +
    (∑ u ∈ Rᶜ, smRest H Y F w u) +
    ∑ g, if Disjoint R (closedNbhd G g) then smPrice H X Y w P g else 0 := by
  let v := smPrice H X Y w P
  let U := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ g ∈ X ∧ v g < 3.19635/3
  let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ g ∈ X ∧ 3.19635/3 ≤ v g
  have hm : gammaSet G X ≤ R.card + gammaSet G D + gammaSet G U := by
    obtain ⟨T,hT,ht⟩ := exists_min_cover G D
    obtain ⟨L,hL,hl⟩ := exists_min_cover G U
    have hc : Covers G (R ∪ T ∪ L) X := by
      intro g hg
      by_cases hr : Disjoint R (closedNbhd G g)
      · by_cases hx : v g < 3.19635/3
        · obtain ⟨j,hj,he⟩ := mem_closedNbhdSet.mp (hL (mem_filter.mpr ⟨mem_univ _,hr,hg,hx⟩))
          exact mem_closedNbhdSet.mpr ⟨j,mem_union_right _ hj,he⟩
        obtain ⟨j,hj,he⟩ := mem_closedNbhdSet.mp (hT (mem_filter.mpr ⟨mem_univ _,hr,hg,le_of_not_gt hx⟩))
        exact mem_closedNbhdSet.mpr ⟨j,mem_union_left _ (mem_union_right _ hj),he⟩
      obtain ⟨j,hj,he⟩ := not_disjoint_iff.mp hr
      exact mem_closedNbhdSet.mpr ⟨j,mem_union_left _ (mem_union_left _ hj),mem_closedNbhd_comm.mp he⟩
    rw [← ht,← hl]
    exact (gammaSet_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hd : 3*gammaSet G D ≤ D.card + ∑ i, w i := by
    rw [opt]
    apply (three_mul_gammaSet_le G D).trans
    apply Nat.add_le_add_left
    apply rho2Set_mono
    intro i hi
    obtain ⟨_,_,ix,iv⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨ix,?_⟩
    by_cases e : w i = 0
    · have bound : smCard H Y (P i) ≤ smCard H Y (supp F i) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (sub i)) (by positivity)
      simp only [v,smPrice,ix,e,ite_true,le_min_iff] at iv
      linarith
    exact (mem_filter.mp (show i ∈ smHeavy H X Y F from by_contra fun a => e (hw.2 i a))).2
  have hu := smSwap (U := U) (R := R) h small
    (fun _ a => (mem_filter.mp a).2.2.1) (fun _ a => (mem_filter.mp a).2.1) surv
  have he : 7*(∑ i ∈ U, smCard H Y (P i)) + 3.19635/3*D.card ≤
      ∑ i, if Disjoint R (closedNbhd G i) then v i else 0 := by
    rw [mul_sum,mul_comm (3.19635/3:ℝ),← nsmul_eq_mul,← sum_const]
    unfold U D
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hr : Disjoint R (closedNbhd G i)
    · by_cases ix : i ∈ X
      · rcases lt_or_ge (v i) (3.19635/3) with lt|ge
        · simp only [hr,ix,lt,not_le.mpr lt,true_and,ite_false,ite_true,add_zero]
          simp only [v,smPrice,ix,ite_true] at lt ⊢
          split at lt <;> simp_all only [ite_true,min_lt_iff,lt_self_iff_false,false_or]
          exact le_min (by linarith) le_rfl
        simp [hr,ix,ge,not_lt.mpr ge]
      simp [ix,v,smPrice]
    simp [hr]
  rify at hm hd
  rw [← Nat.cast_sum] at hd
  unfold smRest
  unfold v at he
  linarith only [hm,hd,hu,he]

lemma smCancel (G : SimpleGraph V) [DecidableRel G.Adj] (f r : V → ℝ) :
    ∑ i, openRate G f i*r i = ∑ i, f i*openRate G r i := by
  have h := transposeSum G (fun i j => f j*r i)
  simp only [← sum_mul,← mul_sum] at h
  have e (g : V → ℝ) (i : V) : ∑ j ∈ closedNbhd G i, g j = openRate G g i+g i :=
    (sum_erase_add _ _ (self_mem_closedNbhd G i)).symm
  simp only [e,add_mul,mul_add,sum_add_distrib] at h
  exact add_right_cancel h

def SmLocal (w : ℕ) (t r u v A o B f g a b : ℝ) : Prop :=
  3.19635-(3.19635-u)*exp (-(0.441*r))+v*exp (-(0.441*(r+A)))+
    3.19635*((w:ℝ)/3+f*r+g*o) ≤ 3.19635*(t+a*A+b*B)

lemma TightThree.smEnd (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (hw : IsTwoPackingOn G (smHeavy H X Y F) w)
    (opt : ∑ i, w i = rho2Set G (smHeavy H X Y F))
    {P : V → Finset W} (sub : ∀ i, P i ⊆ supp F i)
    (surv : ∀ i ∈ X, ∀ k ∈ missedTargets H Y (P i),
      ∃ j ∈ (closedNbhd G i).erase i, 0 < remF F w j k)
    (r o f g : V → ℝ) (hr : ∀ i, 0 ≤ r i)
    (price : ∀ i, SmLocal (w i) (axisMass H Y F i) (r i) (smRest H Y F w i)
      (smPrice H X Y w P i) (openRate G r i) (o i) (openRate G o i)
      (openRate G f i) (openRate G g i) (f i) (g i)) : False := by
  let v := smRest H Y F w
  let p := smPrice H X Y w P
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun i => v i-3.19635) p
  let B : ℝ := 3.19635*gammaSet G X - 3.19635/3*(∑ i, w i : ℕ) - 3.19635*Fintype.card V
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    have hR : (∑ i, if i ∉ R then v i-3.19635 else 0) = ∑ i ∈ Rᶜ, (v i-3.19635) := by
      rw [← sum_filter, show univ.filter (fun i => i ∉ R) = Rᶜ by ext; simp]
    rw [hR,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hc : ((Rᶜ).card : ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    have hd := h.smDet small hw opt sub surv R
    unfold B v p
    linarith! only [hc,hd]
  have av := average 0.441 (by norm_num) r hr S c B det
  rw [Fintype.sum_sum_type] at av
  have e (i : V) : ∑ j ∈ closedNbhd G i, r j = r i + openRate G r i :=
    (add_sum_erase _ _ (self_mem_closedNbhd G i)).symm
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,e,neg_mul,B,v,p,sub_mul,sum_sub_distrib,mul_add,← mul_sum] at av
  unfold SmLocal at price
  have hs := sum_le_sum (s := univ) fun i _ => price i
  simp only [mul_add,sub_mul,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    ← mul_sum,← sum_div,← Nat.cast_sum,smCancel] at hs
  simp only [← neg_add] at av
  linarith! only [hs,av,h.sumMass]
end
end Vizing
