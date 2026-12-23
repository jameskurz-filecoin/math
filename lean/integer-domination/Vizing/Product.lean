module

public import Vizing.TwoPacking
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-! Integer domination on Mathlib graphs. Good retains only demand four on the
closed product neighborhood, so larger demands need no separate truncation. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

def Demand (k : ℕ) (f : V → ℕ) :=
  ∀ v, (∑ u ∈ closedNbhd G v, f u) ≥ k

def gamma_k (k : ℕ) := sInf {m : ℕ | ∃ f : V → ℕ, Demand G k f ∧
  (∀ v, f v ≤ k) ∧ ∑ v, f v = m}

lemma attain (k : ℕ) : ∃ f : V → ℕ, Demand G k f ∧ (∀ v, f v ≤ k) ∧
    ∑ v, f v = gamma_k G k := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ f : V → ℕ, Demand G k f ∧
    (∀ v, f v ≤ k) ∧ ∑ v, f v = m})
  exact ⟨_, fun _ => k, fun v => single_le_sum (f := fun _ => k)
    (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G v), fun _ => le_rfl, rfl⟩

lemma twoMax (U : Finset V) : ∃ w, IsTwoPackingOn G U w ∧
    ∑ v, w v = rho2Set G U := by
  have h : ∃ w, IsTwoPackingOn G U w ∧ ∑ v ∈ U, w v = rho2Set G U :=
    Nat.sSup_mem (s := {m : ℕ | ∃ w, IsTwoPackingOn G U w ∧ ∑ v ∈ U, w v = m}) ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
      (rho2Set_bddAbove G U)
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw, (sum_subset (subset_univ U) (fun v _ h' => hw.2 v h')).symm.trans he⟩

lemma transposeSum {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    ∑ v, ∑ u ∈ closedNbhd G v, f v u = ∑ u, ∑ v ∈ closedNbhd G u, f v u := by
  simp only [closedNbhd, sum_filter]
  rw [sum_comm]
  simp only [G.adj_comm, eq_comm]

def Star (k : ℕ) (F : V × W → ℕ) :=
  ∀ g h, k ≤ ∑ x ∈ (closedNbhd G g ×ˢ closedNbhd H h),
    if x.1 = g ∨ x.2 = h then F x else 0

abbrev Good := Star G H 4

lemma toStar [DecidableRel (G □ H).Adj] {F : V × W → ℕ} {k : ℕ}
    (hF : Demand (G □ H) k F) : Star G H k F := by
  intro g h
  apply (hF (g,h)).trans
  rw [← sum_filter]
  apply sum_le_sum_of_subset
  intro x hx
  rcases x with ⟨u,v⟩
  simp only [mem_closedNbhd, Prod.mk.injEq, SimpleGraph.boxProd_adj] at hx
  simp only [mem_filter, mem_product, mem_closedNbhd]
  tauto

lemma toGood [DecidableRel (G □ H).Adj] {F : V × W → ℕ} {k : ℕ}
    (hk : 4 ≤ k) (hF : Demand (G □ H) k F) : Good G H F :=
  fun g h => hk.trans (toStar G H hF g h)

variable {G H}
lemma Star.flip {k : ℕ} {F : V × W → ℕ} (hf : Star G H k F) :
    Star H G k (fun x => F x.swap) := by
  intro h g
  specialize hf g h
  rw [sum_product, sum_comm] at hf
  rw [sum_product]
  simpa only [Prod.swap_prod_mk, or_comm] using hf

def supp (F : V × W → ℕ) (g : V) := univ.filter fun h => 0 < F (g,h)
def misses (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) :=
  univ \ closedNbhdSet H C

lemma Star.miss {k : ℕ} {F : V × W → ℕ} (hf : Star G H k F) {g : V} {h : W}
    (hh : h ∈ misses H (supp F g)) :
    k ≤ ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  specialize hf g h
  rw [sum_product, ← add_sum_erase _ _ (self_mem_closedNbhd G g)] at hf
  have hzero : ∀ v ∈ closedNbhd H h, F (g,v) = 0 := by
    intro v hv
    by_contra! he
    exact (mem_sdiff.mp hh).2 (mem_closedNbhdSet.mpr
      ⟨v, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero he⟩, mem_closedNbhd_comm.mp hv⟩)
  simp only [true_or, ite_true, sum_eq_zero hzero, zero_add] at hf
  apply hf.trans
  apply sum_le_sum
  intro u hu
  simp [(mem_erase.mp hu).1, self_mem_closedNbhd]

lemma Good.flip {F : V × W → ℕ} (hf : Good G H F) :
    Good H G (fun x => F x.swap) := Star.flip hf

lemma Good.miss {F : V × W → ℕ} (hf : Good G H F) {g : V} {h : W}
    (hh : h ∈ misses H (supp F g)) :
    4 ≤ ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := Star.miss hf hh

lemma Good.rectangle {F : V × W → ℕ} (hf : Good G H F) (g : V) (h : W) :
    4 ≤ ∑ u ∈ closedNbhd G g, ∑ v ∈ closedNbhd H h, F (u,v) := by
  specialize hf g h
  rw [sum_product] at hf
  exact hf.trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp)

lemma productBound {F : V × W → ℕ} (hf : Good G H F) :
    4 * rho2 G * rho2 H ≤ 4 * ∑ x, F x := by
  obtain ⟨w, hw, ew⟩ := twoMax G univ
  obtain ⟨z, hz, ez⟩ := twoMax H univ
  unfold rho2
  rw [← ew, ← ez, Fintype.sum_prod_type]
  have aux (u : V) : ∑ v, z v * (∑ y ∈ closedNbhd H v, F (u,y)) ≤
      2 * ∑ y, F (u,y) := by
    simp only [mul_sum]
    rw [transposeSum H (fun v y => z v * F (u,y))]
    apply sum_le_sum
    intro y _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hz.1 y)
  calc
    _ = ∑ g, w g * (∑ h, z h * 4) := by simp only [← sum_mul]; ring
    _ ≤ ∑ g, w g * ∑ u ∈ closedNbhd G g, (2 * ∑ y, F (u,y)) := by
      apply sum_le_sum
      intro g _
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ h, z h * (∑ u ∈ closedNbhd G g, ∑ y ∈ closedNbhd H h, F (u,y)) :=
          sum_le_sum fun h _ => Nat.mul_le_mul_left _ (hf.rectangle g h)
        _ ≤ _ := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_le_sum fun u _ => by simpa only [mul_sum] using aux u
    _ ≤ _ := by
      simp only [mul_sum]
      rw [transposeSum G (fun g u => ∑ y, w g * (2 * F (u,y)))]
      apply sum_le_sum
      intro u _
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      rw [← sum_mul]
      exact (Nat.mul_le_mul_right _ (hw.1 u)).trans (by omega)
end
end Vizing
