module
public import Vizing.Product

/-! Two-color defect for arbitrary target sets. A promoted single
discharges every constraint that contains it. -/
@[expose] public section
namespace Vizing
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (F : V → ℕ)

/-- The colors of promoted singles are immaterial. -/
def WitnessSplit (P : Finset V) (c : V → Bool) : Prop :=
  (∀ v ∈ P, F v = 1) ∧ ∀ x ∈ X,
    (∀ v ∈ closedNbhd G x, F v < 2 ∧ v ∉ P) →
      ∀ b : Bool, ∃ v ∈ closedNbhd G x, F v = 1 ∧ c v = b

def witnessDefect : ℕ :=
  sInf {n : ℕ | ∃ P c, WitnessSplit G X F P c ∧ P.card = n}

/-- Lemma A with the actual hyperedges, including on a target rectangle. -/
theorem two_of_witnessDefect
    (h : ∀ x ∈ X, 2 ≤ ∑ v ∈ closedNbhd G x, F v) :
    2 * gammaSet G X ≤ (∑ v, F v) + witnessDefect G X F := by
  have hn : {n : ℕ | ∃ P c, WitnessSplit G X F P c ∧ P.card = n}.Nonempty := by
    let S := univ.filter fun v => F v = 1
    refine ⟨S.card,S,fun _ => false,⟨fun v hv => (mem_filter.mp hv).2,?_⟩,rfl⟩
    intro x hx he
    have hz : ∑ v ∈ closedNbhd G x, F v = 0 := by
      apply sum_eq_zero
      intro v hv
      obtain ⟨hs,ha⟩ := he v hv
      have : F v ≠ 1 := fun eq => ha (mem_filter.mpr ⟨mem_univ _,eq⟩)
      omega
    have := h x hx
    omega
  obtain ⟨P,c,hc,e⟩ := Nat.sInf_mem hn
  let A (b : Bool) := univ.filter fun v => 2 ≤ F v ∨ v ∈ P ∨ (F v = 1 ∧ c v = b)
  have cover (b : Bool) : Covers G (A b) X := by
    intro x hx
    apply mem_closedNbhdSet.mpr
    by_cases he : ∀ v ∈ closedNbhd G x, F v < 2 ∧ v ∉ P
    · obtain ⟨v,hv,hw⟩ := hc.2 x hx he b
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr hw)⟩,mem_closedNbhd_comm.mp hv⟩
    obtain ⟨v,hv,hw⟩ := not_forall₂.mp he
    refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_closedNbhd_comm.mp hv⟩
    by_cases hm : v ∈ P
    · exact Or.inr (Or.inl hm)
    exact Or.inl (le_of_not_gt (fun hlt => hw ⟨hlt,hm⟩))
  rw [two_mul]
  apply (Nat.add_le_add (gammaSet_le_card (cover false)) (gammaSet_le_card (cover true))).trans
  change _ ≤ _ + sInf _
  rw [← e,show P.card = (univ.filter (· ∈ P)).card from by simp]
  unfold A
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hm : v ∈ P
  · simp [hm,hc.1 v hm]
  by_cases hu : 2 ≤ F v
  · simp [hu,hm]
  by_cases hs : F v = 1
  · cases c v <;> simp [hm,hs]
  simp [hm,hu,hs]
end
end Vizing
