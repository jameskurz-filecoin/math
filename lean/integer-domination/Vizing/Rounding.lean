module

public import Vizing.Cover
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Finite independent sampling by induction on the coordinates. -/

@[expose] public section

namespace Vizing
open Finset Real
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Independent selection with omission probabilities exp(-l*r).
Costs can have either sign. -/
lemma average (l : ℝ) (hl : 0 ≤ l) (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (S : I → Finset V) (c : I → ℝ)
    (B : ℝ) (h : ∀ R : Finset V, B ≤ ∑ i, if Disjoint R (S i) then c i else 0) :
    B ≤ ∑ i, c i * exp (-l * ∑ v ∈ S i, r v) := by
  let f (s R : Finset V) (i : I) :=
    if Disjoint R (S i) then c i * exp (-l * ∑ v ∈ s ∩ S i, r v) else 0
  have step (s : Finset V) (R : Finset V) : B ≤ ∑ i, f s R i := by
    induction s using Finset.induction_on generalizing R with
    | empty => simpa [f] using h R
    | @insert v s hv ih =>
      let z := exp (-l*r v)
      have hz : 0 ≤ z := (exp_pos _).le
      have hz' : 0 ≤ 1-z := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [hr v]))
      calc
        B = z * B + (1-z) * B := by ring
        _ ≤ z * ∑ i, f s R i + (1-z) * ∑ i, f s (insert v R) i :=
          add_le_add (mul_le_mul_of_nonneg_left (ih R) hz)
            (mul_le_mul_of_nonneg_left (ih _) hz')
        _ = _ := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hi : v ∈ S i
          · have hi' : v ∉ s ∩ S i := by simp [hv]
            simp only [f, disjoint_insert_left, hi, not_true_eq_false, false_and, ite_false,
              insert_inter_of_mem hi, sum_insert hi', mul_add, exp_add, z]
            split <;> ring
          · simp only [f, disjoint_insert_left, hi, not_false_eq_true, true_and,
              insert_inter_of_notMem hi]
            ring
  simpa [f] using step univ ∅
end
end Vizing
