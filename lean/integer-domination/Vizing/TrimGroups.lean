module
public import Vizing.GroupCover

/-! Pair and ten-target correction rules. These statements expose just
the scalar price conditions needed by the graph argument. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 3000000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def openRate (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) :=
  ∑ j ∈ (closedNbhd G i).erase i, r j

lemma missedBy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) :
    missedBy G r i = exp (-(r i+openRate G r i)) := by
  rw [missedBy,← add_sum_erase _ _ (self_mem_closedNbhd G i)]
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma groupMono (D : Finset V) (w u : V → ℝ)
    (hu : ∀ i ∈ D, u i ≤ 1) (hw : ∀ i ∈ D, w i ≤ u i) :
    1 - ∏ i ∈ D, (1-w i) ≤ 1 - ∏ i ∈ D, (1-u i) :=
  sub_le_sub_left (prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hu i hi))
    (fun i hi => sub_le_sub_left (hw i hi) _)) _

def TenPrice (r o budget d b : ℝ) : Prop :=
  let w := exp (-(r+o-9*d))
  1-exp (-r)+w ≤ budget ∨
    (d ≤ r ∧ 1-exp (-(r-d))+exp (-(r-d+o-9*d)) ≤ budget ∧ w < 1 ∧
      1-exp (-r)+(1-(1-b)^10)/10+(1-b)^10*((w-b)/(1-w)) ≤ budget)

theorem tenCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (X L : Finset V) (hl : L ⊆ X) (r p budget : V → ℝ)
    {d b B : ℝ} (hd : 0 ≤ d) (hb : b < 1)
    (total : ∑ i, budget i < B)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 1-exp (-r i) ≤ budget i)
    (lp : ∀ i ∈ L, 0 ≤ p i ∧
      1-exp (-r i)+p i*exp (-(r i+openRate G r i-9*d)) ≤ budget i)
    (price : ∀ i ∈ X \ L, TenPrice (r i) (openRate G r i) (budget i) d b) :
    CoversAtCost G X p B := by
  let w (i : V) := exp (-(r i+openRate G r i-9*d))
  let E := (X \ L).filter fun i => budget i < 1-exp (-r i)+w i
  have info (i) (hi : i ∈ E) : d ≤ r i ∧
      1-exp (-(r i-d))+exp (-(r i-d+openRate G r i-9*d)) ≤ budget i ∧ w i < 1 ∧
      1-exp (-r i)+(1-(1-b)^10)/10+(1-b)^10*((w i-b)/(1-w i)) ≤ budget i :=
    Or.resolve_left (price i (mem_filter.mp hi).1) (not_le.mpr (mem_filter.mp hi).2)
  apply pricedCover G X L E p budget total hl (filter_subset _ _) (by decide : 0 < 10)
  intro T ht sp
  let u := fun i => r i - if i ∈ T then d else 0
  have ue (i) (h : i ∉ T) : u i = r i := by simp [u,h]
  have oo (i) : openRate G r i ≤ openRate G u i+9*d := by
    let N := (closedNbhd G i).erase i
    have cn : (N.filter (· ∈ T)).card ≤ 9 := by
      have sub : N.filter (· ∈ T) ⊆ T ∩ closedNbhd G i :=
        fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).2,(mem_erase.mp (mem_filter.mp hv).1).2⟩
      have := card_le_card sub
      specialize sp i
      omega
    have cc : ((N.filter (· ∈ T)).card:ℝ) ≤ 9 := by exact_mod_cast cn
    change (∑ j ∈ N, r j) ≤ (∑ j ∈ N, (r j - if j ∈ T then d else 0)) + 9*d
    rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right cc hd]
  have out (i) (hi : i ∉ T) : missedBy G u i ≤ w i := by
    rw [missedBy_eq,ue i hi]
    exact exp_le_exp.mpr (by linarith [oo i])
  refine ⟨u,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold u
    split
    · next hi => exact sub_nonneg.mpr (info i (ht hi)).1
    simpa using hr i
  · intro i
    apply le_trans _ (hs i)
    apply sub_le_sub_left
    apply exp_le_exp.mpr
    unfold u
    split <;> linarith
  · intro i hi
    have it : i ∉ T := fun a => (mem_sdiff.mp (mem_filter.mp (ht a)).1).2 hi
    rw [ue i it]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (out i it) (lp i hi).1)).trans (lp i hi).2
  · intro i hi
    obtain ⟨hx,he⟩ := mem_sdiff.mp hi
    have it : i ∉ T := fun a => he (ht a)
    have ok : 1-exp (-r i)+w i ≤ budget i := le_of_not_gt fun e => he (mem_filter.mpr ⟨hx,e⟩)
    rw [ue i it]
    exact (add_le_add le_rfl (out i it)).trans ok
  · intro i hi
    have eq : u i = r i - d := by simp [u,hi]
    rw [missedBy_eq,eq]
    apply le_trans _ (info _ (ht hi)).2.1
    exact add_le_add le_rfl (exp_le_exp.mpr (by linarith [oo i]))
  · intro D he hc _ dis
    have lt (i) (hi : i ∈ D) : w i < 1 := (info _ (he hi)).2.2.1
    apply (groupMono D _ w (fun i hi => (lt i hi).le)
      (fun i hi => out i (disjoint_left.mp dis hi))).trans
    apply (groupPrice D w hb lt).trans
    rw [hc,mul_sum,show 1-(1-b)^10 = ∑ _i ∈ D, (1-(1-b)^10)/10 by
      rw [sum_const,nsmul_eq_mul,hc]; norm_num; ring,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [ue i (disjoint_left.mp dis hi)]
    linarith only [(info _ (he hi)).2.2.2]

/-- Expensive rows form an independent set. For each such row choose
a rate reduction that its neighbours can afford if it goes unpaired. -/
theorem pairCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r budget : V → ℝ) {B : ℝ}
    (total : ∑ i, budget i < B)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 1-exp (-r i) ≤ budget i)
    (test : ∀ i ∈ X, budget i < 1-exp (-r i)+missedBy G r i →
      missedBy G r i ≤ 0.5 ∧ 1-exp (-r i)+0.19 ≤ budget i ∧
      1-exp (-r i)+0.71*missedBy G r i+0.055 ≤ budget i ∧
      ∃ d : ℝ, 0 ≤ d ∧
        1-exp (-max 0 (r i-d))+exp (-(max 0 (r i-d)+openRate G r i)) ≤ budget i ∧
        ∀ j ∈ (closedNbhd G i).erase i, j ∈ X →
          1-exp (-r j)+exp (-(r j+openRate G r j-d)) ≤ budget j) :
    CoversAtCost G X (fun _ => 1) B := by
  let E := X.filter fun i => budget i < 1-exp (-r i)+missedBy G r i
  have casesE (i) (hi : i ∈ E) := test i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have choice (i) : ∃ d : ℝ, 0 ≤ d ∧ (i ∈ E →
      1-exp (-max 0 (r i-d))+exp (-(max 0 (r i-d)+openRate G r i)) ≤ budget i ∧
        ∀ j ∈ (closedNbhd G i).erase i, j ∈ X →
          1-exp (-r j)+exp (-(r j+openRate G r j-d)) ≤ budget j) := by
    by_cases h : i ∈ E
    · obtain ⟨d,hd,h1,h2⟩ := (casesE i h).2.2.2
      exact ⟨d,hd,fun _ => ⟨h1,h2⟩⟩
    exact ⟨0,le_rfl,fun a => (h a).elim⟩
  choose d hd info using choice
  apply pricedCover G X ∅ E _ budget total (empty_subset _) (by simpa using
    (show E ⊆ X from filter_subset _ _)) (by decide : 0 < 2)
  intro T ht sp
  let u (i : V) := if i ∈ T then max 0 (r i-d i) else r i
  have ue (i) (h : i ∉ T) : u i = r i := by simp [u,h]
  have iso (i) (hi : i ∈ E) (j) (hj : j ∈ (closedNbhd G i).erase i) : j ∉ E := by
    intro h
    have a := (info i hi).2 j hj (mem_filter.mp h).1
    have b := (mem_filter.mp h).2
    rw [missedBy_eq] at b
    exact b.not_ge ((add_le_add le_rfl (exp_le_exp.mpr (by linarith [hd i]))).trans a)
  have eq (i) (hi : i ∈ E) : openRate G u i = openRate G r i :=
    sum_congr rfl (fun j hj => ue j (fun h => iso i hi j hj (ht h)))
  refine ⟨u,?_,?_,by simp,?_,?_,?_⟩
  · intro i
    unfold u
    split
    · exact le_max_left _ _
    exact hr i
  · intro i
    apply le_trans _ (hs i)
    apply sub_le_sub_left
    apply exp_le_exp.mpr
    apply neg_le_neg
    unfold u
    split
    · exact max_le (hr i) (by linarith [hd i])
    exact le_rfl
  · intro i hi
    obtain ⟨hx,he⟩ := mem_sdiff.mp hi
    have ix := (mem_sdiff.mp hx).1
    have it : i ∉ T := fun a => he (ht a)
    rw [ue i it]
    by_cases h : (T ∩ closedNbhd G i).Nonempty
    · obtain ⟨j,hj⟩ := h
      have jt := (mem_inter.mp hj).1
      have ji : j ≠ i := fun e => it (e ▸ jt)
      have adj := (mem_inter.mp hj).2
      have a := (info j (ht jt)).2 i (mem_erase.mpr ⟨ji.symm,mem_closedNbhd_comm.mp adj⟩) ix
      have m : (T ∩ closedNbhd G i).card = 1 := by
        have := card_pos.mpr (show (T ∩ closedNbhd G i).Nonempty from ⟨j,hj⟩)
        specialize sp i
        omega
      obtain ⟨k,ek⟩ := card_eq_one.mp m
      rw [ek,mem_singleton] at hj
      subst k
      have e : (∑ v ∈ (closedNbhd G i).erase j, u v) =
          ∑ v ∈ (closedNbhd G i).erase j, r v := by
        apply sum_congr rfl
        intro v hv
        apply ue
        intro hv'
        have hvj := mem_inter.mpr ⟨hv',(mem_erase.mp hv).2⟩
        rw [ek,mem_singleton] at hvj
        exact (mem_erase.mp hv).1 hvj
      have drop : r i+openRate G r i-d j ≤ ∑ v ∈ closedNbhd G i, u v := by
        rw [openRate,add_sum_erase _ r (self_mem_closedNbhd G i),
          ← add_sum_erase _ r adj,← add_sum_erase _ u adj,e]
        have b : r j-d j ≤ u j := by simp [u,jt]
        linarith
      exact le_trans (add_le_add le_rfl (exp_le_exp.mpr (neg_le_neg drop))) a
    have e : missedBy G u i = missedBy G r i := by
      unfold missedBy
      rw [show (∑ j ∈ closedNbhd G i, u j) = ∑ j ∈ closedNbhd G i, r j from
        sum_congr rfl fun j hj => ue j fun a => h ⟨j,mem_inter.mpr ⟨a,hj⟩⟩]
    rw [e]
    exact le_of_not_gt fun h => he (mem_filter.mpr ⟨ix,h⟩)
  · intro i hi
    rw [missedBy_eq,eq i (ht hi),show u i = max 0 (r i-d i) by simp [u,hi]]
    exact (info i (ht hi)).1
  · intro D de hc _ dis
    let w := fun i => max 0.19 (missedBy G r i)
    have bound (i) (hi : i ∈ D) : w i ≤ 0.5 :=
      max_le (by norm_num) (casesE i (de hi)).1
    have cost (i) (hi : i ∈ D) :
        0.71*w i+0.055 ≤ budget i-(1-exp (-u i)) := by
      rw [ue i (disjoint_left.mp dis hi)]
      obtain ⟨_,h1,h2,_⟩ := casesE i (de hi)
      unfold w
      rcases le_total 0.19 (missedBy G r i) with l|l
      · rw [max_eq_right l]; linarith
      rw [max_eq_left l]; linarith
    apply (groupMono D _ w (fun i hi => (bound i hi).trans (by norm_num)) ?_).trans
    · apply le_trans _ (sum_le_sum cost)
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
      have a := pairPrice (le_max_left _ _) (bound i (by simp)) (le_max_left _ _) (bound j (by simp))
      simpa only [prod_pair hij,sum_pair hij] using a
    intro i hi
    rw [missedBy_eq,ue i (disjoint_left.mp dis hi),eq i (de hi),← missedBy_eq]
    exact le_max_right _ _
end
end Vizing
