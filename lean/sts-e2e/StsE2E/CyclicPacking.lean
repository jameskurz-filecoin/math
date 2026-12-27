module

public import StsE2E.LevelLedger
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Nonemptiness without a ratio induction

The distinct zero-sum triples in ℤ/Nℤ miss at most 2N ordered pairs.
This gives all the levels needed in Appendix A.4 by taking subsets.
-/

@[expose] public section
namespace StsE2E
open Finset

def cyclicPacking (N : ℕ) [NeZero N] : Finset (Finset (Fin N)) :=
  univ.filter fun B => B.card = 3 ∧ ∑ a ∈ B, a = 0

theorem cyclicPacking_partial (N : ℕ) [NeZero N] : IsPartialSTS N (cyclicPacking N) := by
  refine ⟨fun _ h => (mem_filter.mp h).2.1, ?_⟩
  intro x y hxy
  have uniq (B : Finset (Fin N)) (hb : B ∈ cyclicPacking N) (hx : x ∈ B) (hy : y ∈ B) :
      B = {x,y,-(x+y)} := by
    obtain ⟨h3, hz⟩ := (mem_filter.mp hb).2
    have sub : ({x,y} : Finset (Fin N)) ⊆ B := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hcard : (B \ {x,y}).card = 1 := by rw [card_sdiff_of_subset sub, h3, card_pair hxy]
    obtain ⟨z, he⟩ := card_eq_one.mp hcard
    have heq := sdiff_union_of_subset sub
    have hsum := sum_sdiff sub (f := id)
    rw [he, sum_singleton, sum_pair hxy] at hsum
    change z + (x + y) = ∑ a ∈ B, a at hsum
    rw [hz] at hsum
    rw [he, eq_neg_of_add_eq_zero_left hsum] at heq
    rw [← heq]
    ext a
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  apply card_le_one.mpr
  intro B hB C hC
  obtain ⟨hb,hx,hy⟩ := mem_filter.mp hB
  obtain ⟨hc,hx',hy'⟩ := mem_filter.mp hC
  exact (uniq B hb hx hy).trans (uniq C hc hx' hy').symm

theorem cyclicPacking_leave (N : ℕ) [NeZero N] :
    ∑ v : Fin N, (leaveGraph N (cyclicPacking N)).degree v ≤ 2 * N := by
  let bad (x : Fin N) := -(x+x)
  have cover (x y : Fin N) (h : (leaveGraph N (cyclicPacking N)).Adj x y) :
      y = bad x ∨ x = bad y := by
    by_contra! h'
    let z := -(x+y)
    have hz : x + y + z = 0 := add_neg_cancel _
    have hx : x ≠ z := by
      intro he
      rw [← he] at hz
      exact h'.1 (eq_neg_of_add_eq_zero_left (show y + (x + x) = 0 by
        rw [← hz]; abel))
    have hy : y ≠ z := by
      intro he
      rw [← he] at hz
      exact h'.2 (eq_neg_of_add_eq_zero_left (show x + (y + y) = 0 by
        rw [← add_assoc]; exact hz))
    apply h.2 {x,y,z} _ ⟨by simp, by simp⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem (by simp [h.1,hx]), card_pair hy], by
      rw [sum_insert (by simp [h.1,hx]), sum_pair hy, ← add_assoc]; exact hz⟩
  calc
    _ ≤ ∑ x : Fin N, ∑ y : Fin N, ((if y = bad x then 1 else 0) +
        (if x = bad y then 1 else 0) : ℕ) := by
      refine sum_le_sum fun x _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ _))
      intro y hy
      rcases cover x y ((SimpleGraph.mem_neighborFinset _ _ _).mp hy) with he|he
      · rw [ite_eq_left he]; omega
      · rw [ite_eq_left he]; omega
    _ = 2 * N := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun x y : Fin N => if x = bad y then (1 : ℕ) else 0)]
      simp [two_mul]

theorem packingLevel_nonempty_of_leave {N i : ℕ} (hN : 0 < N)
    (hi : 6 * i + 2 * N ≤ N * (N - 1)) : Nonempty (PackingLevel N i) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hp := cyclicPacking_partial N
  have he := leaveGraph_sum_degrees (N := N) (i := (cyclicPacking N).card)
    ⟨cyclicPacking N, hp, rfl⟩
  change (∑ v : Fin N, (leaveGraph N (cyclicPacking N)).degree v) + _ = _ at he
  have hl := cyclicPacking_leave N
  have hc : i ≤ (cyclicPacking N).card := by omega
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq hc
  refine ⟨⟨A, ⟨fun B hB => hp.1 B (hA hB), fun x y hxy =>
    le_trans (card_le_card (filter_subset_filter _ hA)) (hp.2 x y hxy)⟩, ha⟩⟩

end StsE2E
