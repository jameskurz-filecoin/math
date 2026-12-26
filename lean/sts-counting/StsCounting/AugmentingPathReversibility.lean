module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Pillar 2: Weighted Augmenting-Path Reversibility & Invariance of `G = A_{-x} + P`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the exact algebraic reversibility engine of Sections 4–5 of Paper 16:

1. **Exact weighted augmenting-path reversibility identity** (`augmenting_path_weight_reversibility`):
   For any path length parameter `j : ℕ`, any vertex sequence `v : Fin (2 * j + 2) → V`,
   any vertex multiplier function `f : V → ℝ`, and any nonzero scale `h ≠ 0`, defining edge
   weights `W u w = f u * f w / h`, the forward weight product over the `j + 1` added matching
   edges `(v_{2k}, v_{2k+1})` equals identically
   `(f (v 0) * f (v (2*j+1)) / h) * ∏_{k < j} W (v_{2k+1}) (v_{2k+2})`.
2. **Exact edge-disjoint invariance of `G = A_{-x} + P`** (`augment_swap_preserves_sum` and
   `augment_swap_preserves_disjoint`): replacing the matching edges along any edge subset `E`
   (symmetric, disjoint from `A_{-x} ∩ P`) by swapping `A_{-x}` and `P` on `E` preserves both
   edge-disjointness (`A' * P' = 0`) and the ambient graph `G = A' + P' = A + P` identically.
3. **Exact forward-to-reverse main-term ratio identity** (`path_ratio_main_term_identity`):
   `((h^2 / L) * α₀^j * β₀^(j-1)) / ((L / h) * α₀^(j+1) * β₀^j) = h^3 / (L^2 * α₀ * β₀)`.
-/

@[expose] public section

namespace StsCounting

open Finset

variable {V : Type*}

/-- Edge weight `W(u, w) = f(u) * f(w) / h` determined by vertex multipliers `f` and scale `h`. -/
noncomputable def pathEdgeWeight (f : V → ℝ) (h : ℝ) (u w : V) : ℝ :=
  f u * f w / h

/-- Product of `f` over all `2*j + 2` vertices along a path splits as the product over the `j + 1`
even-indexed pairs `(v_{2k}, v_{2k+1})`. -/
theorem prod_even_pairs_eq_all (f : V → ℝ) :
    ∀ (j : ℕ) (v : Fin (2 * j + 2) → V),
      (∏ k : Fin (j + 1), f (v ⟨2 * k.1, by omega⟩) * f (v ⟨2 * k.1 + 1, by omega⟩)) =
        ∏ r : Fin (2 * j + 2), f (v r) := by
  intro j
  induction j with
  | zero =>
    intro v
    rw [Fin.prod_univ_one, Fin.prod_univ_two]
    rfl
  | succ j ih =>
    intro v
    have hsplit_lhs :
        (∏ k : Fin (j + 2), f (v ⟨2 * k.1, by omega⟩) * f (v ⟨2 * k.1 + 1, by omega⟩)) =
        (∏ k : Fin (j + 1), f (v ⟨2 * k.1, by omega⟩) * f (v ⟨2 * k.1 + 1, by omega⟩)) *
          (f (v ⟨2 * j + 2, by omega⟩) * f (v ⟨2 * j + 3, by omega⟩)) := by
      rw [Fin.prod_univ_castSucc]
      congr 2
    have hsplit_rhs :
        (∏ r : Fin (2 * (j + 1) + 2), f (v r)) =
        (∏ r : Fin (2 * j + 2), f (v ⟨r.1, by omega⟩)) *
          (f (v ⟨2 * j + 2, by omega⟩) * f (v ⟨2 * j + 3, by omega⟩)) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [mul_assoc]
      rfl
    rw [hsplit_lhs, hsplit_rhs]
    have hsub := ih (fun r => v ⟨r.1, by omega⟩)
    rw [hsub]

/-- Product of `f` over the `2*j` interior vertices splits as the product over the `j`
odd-indexed pairs `(v_{2k+1}, v_{2k+2})`. -/
theorem prod_odd_pairs_eq_interior (f : V → ℝ) :
    ∀ (j : ℕ) (v : Fin (2 * j + 2) → V),
      f (v ⟨0, by omega⟩) * f (v ⟨2 * j + 1, by omega⟩) *
        (∏ k : Fin j, f (v ⟨2 * k.1 + 1, by omega⟩) * f (v ⟨2 * k.1 + 2, by omega⟩)) =
        ∏ r : Fin (2 * j + 2), f (v r) := by
  intro j
  induction j with
  | zero =>
    intro v
    rw [Fin.prod_univ_zero, mul_one, Fin.prod_univ_two]
    rfl
  | succ j ih =>
    intro v
    have hsplit_prod :
        (∏ k : Fin (j + 1), f (v ⟨2 * k.1 + 1, by omega⟩) * f (v ⟨2 * k.1 + 2, by omega⟩)) =
        (∏ k : Fin j, f (v ⟨2 * k.1 + 1, by omega⟩) * f (v ⟨2 * k.1 + 2, by omega⟩)) *
          (f (v ⟨2 * j + 1, by omega⟩) * f (v ⟨2 * j + 2, by omega⟩)) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    have hsplit_rhs :
        (∏ r : Fin (2 * (j + 1) + 2), f (v r)) =
        (∏ r : Fin (2 * j + 2), f (v ⟨r.1, by omega⟩)) *
          (f (v ⟨2 * j + 2, by omega⟩) * f (v ⟨2 * j + 3, by omega⟩)) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [mul_assoc]
      rfl
    rw [hsplit_prod, hsplit_rhs]
    have hsub := ih (fun r => v ⟨r.1, by omega⟩)
    rw [← hsub]
    have heq : (⟨2 * (j + 1) + 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq]
    ring

/-- **Exact weighted augmenting-path reversibility identity**:
the forward path weight (product over `j + 1` added matching edges) equals
`(f(v_0) f(v_{2j+1}) / h)` times the reverse path weight (product over `j` removed matching edges). -/
theorem augmenting_path_weight_reversibility (f : V → ℝ) (h : ℝ) (hh : h ≠ 0)
    (j : ℕ) (v : Fin (2 * j + 2) → V) :
    (∏ k : Fin (j + 1), pathEdgeWeight f h (v ⟨2 * k.1, by omega⟩) (v ⟨2 * k.1 + 1, by omega⟩)) =
      (f (v ⟨0, by omega⟩) * f (v ⟨2 * j + 1, by omega⟩) / h) *
        (∏ k : Fin j, pathEdgeWeight f h (v ⟨2 * k.1 + 1, by omega⟩) (v ⟨2 * k.1 + 2, by omega⟩)) := by
  unfold pathEdgeWeight
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_even_pairs_eq_all f j v]
  rw [← prod_odd_pairs_eq_interior f j v]
  have hp : h ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hh
  have hp' : h ^ j ≠ 0 := pow_ne_zero j hh
  field_simp [hh, hp, hp']
  ring

/-- Swapping two `{0,1}` edge-indicator matrices `A` and `P` along a subset of edges `onPath : V → V → Prop`. -/
def swapOnEdges [DecidableEq V] (A P : V → V → ℝ) (onPath : V → V → Prop) [DecidableRel onPath] :
    (V → V → ℝ) × (V → V → ℝ) :=
  (fun u w => if onPath u w then P u w else A u w,
   fun u w => if onPath u w then A u w else P u w)

/-- **Exact invariance of `G = A_{-x} + P`**: swapping the leave edges `A_{-x}` and the matching
edges `P` along any augmenting path leaves the ambient graph `G = A_{-x} + P` completely unchanged. -/
theorem augment_swap_preserves_sum [DecidableEq V] (A P : V → V → ℝ)
    (onPath : V → V → Prop) [DecidableRel onPath] (u w : V) :
    (swapOnEdges A P onPath).1 u w + (swapOnEdges A P onPath).2 u w = A u w + P u w := by
  unfold swapOnEdges
  dsimp only
  split_ifs <;> ring

/-- Swapping `A_{-x}` and `P` along any augmenting path preserves edge-disjointness (`A * P = 0`). -/
theorem augment_swap_preserves_disjoint [DecidableEq V] (A P : V → V → ℝ)
    (onPath : V → V → Prop) [DecidableRel onPath]
    (hDisj : ∀ u w, A u w * P u w = 0) (u w : V) :
    (swapOnEdges A P onPath).1 u w * (swapOnEdges A P onPath).2 u w = 0 := by
  unfold swapOnEdges
  dsimp only
  split_ifs
  · rw [mul_comm]; exact hDisj u w
  · exact hDisj u w

/-- Swapping along `onPath` is an exact involution on `(A, P)`. -/
theorem augment_swap_involutive [DecidableEq V] (A P : V → V → ℝ)
    (onPath : V → V → Prop) [DecidableRel onPath] :
    swapOnEdges (swapOnEdges A P onPath).1 (swapOnEdges A P onPath).2 onPath = (A, P) := by
  unfold swapOnEdges
  ext u w
  · dsimp only; split_ifs <;> rfl
  · dsimp only; split_ifs <;> rfl

/-- **Exact forward-to-reverse main-term ratio** from Section 5.4 of Paper 16:
dividing the forward main term `(h^2 / L) * α₀^j * β₀^(j-1)` by the reverse main term
`(L / h) * α₀^(j+1) * β₀^j` yields `h^3 / (L^2 * α₀ * β₀)` for every `j ≥ 1`. -/
theorem path_ratio_main_term_identity (h L α₀ β₀ : ℝ)
    (hh : h ≠ 0) (hL : L ≠ 0) (hα : α₀ ≠ 0) (hβ : β₀ ≠ 0) (j : ℕ) (hj : 1 ≤ j) :
    ((h ^ 2 / L) * α₀ ^ j * β₀ ^ (j - 1)) / ((L / h) * α₀ ^ (j + 1) * β₀ ^ j) =
      h ^ 3 / (L ^ 2 * α₀ * β₀) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : m + 1 - 1 = m := by omega
  rw [h1]
  have hαp : α₀ ^ (m + 1) ≠ 0 := pow_ne_zero _ hα
  have hβp : β₀ ^ m ≠ 0 := pow_ne_zero _ hβ
  field_simp [hh, hL, hα, hβ, hαp, hβp]
  ring

end StsCounting
