module
public import Vizing.NestedLayer

/-! Open profit and the deficit of neighbours on arbitrary target rectangles. -/
@[expose] public section
namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W} {w : W → ℕ}

def RectThree (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (F : V × W → ℕ) (X : Finset V) (Y : Finset W) : Prop :=
  ∀ g ∈ X, ∀ h ∈ Y, 3 ≤ (∑ v ∈ closedNbhd H h, F (g,v)) +
    ∑ u ∈ (closedNbhd G g).erase g, F (u,h)

lemma Star.rectThree (hf : Star G H 3 F) : RectThree G H F X Y := by
  intro g _ h _
  specialize hf g h
  rw [sum_product,← add_sum_erase _ _ (self_mem_closedNbhd G g)] at hf
  simp only [true_or,ite_true] at hf
  apply hf.trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro u hu
  simp [(mem_erase.mp hu).1,self_mem_closedNbhd]

def strictThird (w : W → ℕ) (i : W) := (w i - 1) / 20

lemma strictThird_count (hw : Cap H w) (h : W) :
    ∑ i ∈ closedNbhd H h, strictThird w i ≤ 2 := by
  by_cases hz : ∀ i ∈ closedNbhd H h, w i = 0
  · simp [sum_eq_zero (s := closedNbhd H h) (f := strictThird w)
      (fun i hi => by simp [strictThird,hz i hi])]
  push Not at hz
  obtain ⟨i,hi,hp⟩ := hz
  have lt : (∑ i ∈ closedNbhd H h, 20 * strictThird w i) <
      ∑ i ∈ closedNbhd H h, w i :=
    sum_lt_sum (fun j _ => by unfold strictThird; omega) ⟨i,hi,by unfold strictThird; omega⟩
  rw [← mul_sum] at lt
  have := hw h
  omega

lemma RectThree.arm (hf : RectThree G H F X Y) {c : ℕ}
    (hw : ∀ h, ∑ i ∈ closedNbhd H h, w i ≤ c) (hs : ∀ h ∉ Y, w h = 0)
    {g : V} (hg : g ∈ X) :
    3 * ∑ h, w h ≤ c * mass F g +
      ∑ u ∈ (closedNbhd G g).erase g, ∑ h, w h * F (u,h) := by
  rw [mul_comm,sum_mul]
  have aux : ∑ h, w h * (∑ y ∈ closedNbhd H h, F (g,y)) ≤ c * mass F g := by
    simp only [mass,mul_sum]
    rw [transposeSum H (fun v y => w v * F (g,y))]
    apply sum_le_sum
    intro y _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hw y)
  apply le_trans _ (Nat.add_le_add_right aux _)
  rw [sum_comm (s := (closedNbhd G g).erase g), ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  by_cases hy : h ∈ Y
  · rw [← mul_sum,← mul_add]
    exact Nat.mul_le_mul_left _ (hf g hg h hy)
  simp [hs h hy]

variable {P : V → ℕ}

theorem RectThree.profitFloor (hf : RectThree G H F X Y)
    (hp : ∀ u z, IsTwoPackingOn H Y z → ∑ h, z h * F (u,h) ≤ P u)
    (hw : IsTwoPackingOn H Y w) {g : V} (hg : g ∈ X) :
    3 * ∑ h, w h ≤ 2 * mass F g + ∑ u ∈ (closedNbhd G g).erase g, P u :=
  (hf.arm hw.1 hw.2 hg).trans (Nat.add_le_add_left (sum_le_sum (fun u _ => hp u w hw)) _)

/-- For a capacity-60 packing beta, B + 2Q ≥ 9y - 3t in normalized units. -/
theorem RectThree.roundedFloor (hf : RectThree G H F X Y)
    (hp : ∀ u z, IsTwoPackingOn H Y z → ∑ h, z h * F (u,h) ≤ P u)
    (hw : Cap H w) (hs : ∀ h ∉ Y, w h = 0) {g : V} (hg : g ∈ X) :
    3 * ∑ h, w h ≤ 60 * mass F g +
      20 * ∑ u ∈ (closedNbhd G g).erase g, (mass F u + P u) := by
  have ht : IsTwoPackingOn H Y (strictThird w) :=
    ⟨strictThird_count hw,fun h hh => by simp [strictThird,hs h hh]⟩
  apply (hf.arm hw hs hg).trans
  apply Nat.add_le_add_left
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  apply le_trans _ (Nat.mul_le_mul_left 20 (Nat.add_le_add_left (hp u _ ht) (mass F u)))
  rw [mass,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro h _
  have a : w h ≤ 20 * (1+strictThird w h) := by unfold strictThird; omega
  simpa only [mul_assoc,add_mul,one_mul] using Nat.mul_le_mul_right (F (u,h)) a

/- The mass not accounted for by profit at any single neighbour
is at most the aggregate open deficit. -/
omit [DecidableEq W] in
lemma profitThreshold (hP : ∀ i, P i ≤ 2 * mass F i)
    {i j : V} (hj : j ∈ (closedNbhd G i).erase i) :
    2 * mass F j + (∑ u ∈ (closedNbhd G i).erase i, P u) ≤
      P j + 2 * ∑ u ∈ (closedNbhd G i).erase i, mass F u := by
  rw [← add_sum_erase _ P hj, ← add_sum_erase _ (mass F) hj]
  have h := sum_le_sum (s := ((closedNbhd G i).erase i).erase j) (fun u _ => hP u)
  rw [← mul_sum] at h
  omega


lemma RectThree.basic (hf : RectThree G H F X Y) {g : V} (hg : g ∈ X) :
    3*gammaSet H Y ≤ 2*mass F g + ∑ u ∈ closedNbhd G g, mass F u := by
  let D := Y \ closedNbhdSet H (supp F g)
  have cv : Covers H (supp F g ∪ D) Y := by
    intro v hv
    by_cases hv' : v ∈ closedNbhdSet H (supp F g)
    · obtain ⟨i,hi,he⟩ := mem_closedNbhdSet.mp hv'
      exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ hi,he⟩
    exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _
      (mem_sdiff.mpr ⟨hv,hv'⟩),self_mem_closedNbhd H v⟩
  have m := (gammaSet_le_card cv).trans (card_union_le _ _)
  have a : (supp F g).card ≤ mass F g := by
    rw [supp,card_filter,mass]
    exact sum_le_sum (fun i _ => by split <;> omega)
  have b : 3 * D.card ≤ ∑ u ∈ (closedNbhd G g).erase g, mass F u := by
    rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
    unfold mass
    rw [sum_comm]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ D))
    apply sum_le_sum
    intro v hv
    have e : ∑ i ∈ closedNbhd H v, F (g,i) = 0 := by
      apply sum_eq_zero
      intro i hi
      by_contra hn
      exact (mem_sdiff.mp hv).2 (mem_closedNbhdSet.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩,mem_closedNbhd_comm.mp hi⟩)
    simpa only [e,zero_add] using hf g hg v (mem_sdiff.mp hv).1
  rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
  omega

/-- The weighted arm gives the bonus in the opposite direction.
P is twice the raw column profit. -/
theorem RectThree.profitBonus (hf : RectThree G H F X Y)
    {z : V → ℕ} (hz : IsTwoPackingOn G X z) {P' : W → ℕ}
    (hp : ∀ h, ∑ g, z g * F (g,h) ≤ P' h) :
    3 * gammaSet H Y * (∑ g, z g) ≤ 2 * (∑ h, P' h) + 2 * ∑ x, F x := by
  have a : ∑ g, z g * mass F g ≤ ∑ h, P' h := by
    simp only [mass,mul_sum]
    rw [sum_comm]
    exact sum_le_sum (fun h _ => hp h)
  have b : ∑ g, z g * (∑ u ∈ closedNbhd G g, mass F u) ≤ 2 * ∑ x, F x := by
    simp only [mul_sum]
    rw [transposeSum G (fun g u => z g * mass F u),← mul_sum,Fintype.sum_prod_type,mul_sum]
    apply sum_le_sum
    intro u _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hz.1 u)
  apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left 2 a) b)
  rw [mul_comm (3 * _),sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  by_cases h : g ∈ X
  · rw [mul_left_comm 2,← mul_add]
    exact Nat.mul_le_mul_left _ (hf.basic h)
  simp [hz.2 g h]
end
end Vizing
