module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Pillar 1: Alternating-Path Switch Involution & Two-Endpoint Laplacian Identity

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the finite combinatorial and algebraic backbone of Section 2 (fixed-size leaves and
linear statistics) of Paper 16:

1. **Two-endpoint switch map** `switchMatrix`: given anchors `y ≠ z` and two distinct path
   endpoints `w ≠ w'` outside `{y, z}`, swapping the leave incidences `(y, w) ↔ (z, w)` and
   `(y, w') ↔ (z, w')` symmetrically is an exact **involution** (`switchMatrix_involutive`) on
   symmetric matrices, preserves symmetry, zero diagonal, `{0,1}`-valuedness, total leave edge
   count, and every vertex degree outside `{y, z}`, while transferring `0` or `±2` units between
   `d_y` and `d_z`.
2. **Exact two-endpoint Laplacian identity** (`two_endpoint_laplacian_identity`):
   for `F(A) = (1/2) ∑_{u, v} g(u, v) A(u, v)` with symmetric `g` and `A`,
   `F(A) - F(switchMatrix A y z w w') = (g y w - g z w)(A y w - A z w) + (g y w' - g z w')(A y w' - A z w')`.
   No sign cancellation occurs between opposite-sign endpoints because each endpoint carries
   its own signed product.
3. **Exact double-count Laplacian sum** (`laplacian_double_count_sum` and
   `laplacian_centered_linear_stat`): summing `F(A) - F(s(A))` over all anchor pairs and
   marked starting endpoints with any fixed-point-free endpoint pairing `mate` equals
   `2 * g^T 𝒟 A`, which equals `2 * (Y - c̄ * ∑ A)` whenever `𝒟 g = c - c̄ · 1`.
4. **Exact square bound** (`two_endpoint_square_bound` and `laplacian_global_square_bound`):
   for `{0,1}`-valued `A`, `(F(A) - F(s(A)))^2 ≤ 2 ((g y w - g z w)^2 (A y w + A z w) +
   (g y w' - g z w')^2 (A y w' + A z w'))`, and summing over all marked switches yields the
   global bound `≤ 4 ∑_{e ~ f} (g_e - g_f)^2 (A_e + A_f)`.
-/

@[expose] public section

namespace StsCounting

open Finset

variable {V : Type*}

/-- Symmetric linear statistic `F(g, A) = (1/2) ∑_{u, v} g u v * A u v` on unordered pairs. -/
noncomputable def pairLinearStat [Fintype V] (g A : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, g u v * A u v

/-- A symmetric matrix with zero diagonal and `{0, 1}` entries (adjacency matrix of a leave). -/
def IsLeaveMatrix (A : V → V → ℝ) : Prop :=
  (∀ u v, A u v = A v u) ∧ (∀ u, A u u = 0) ∧ (∀ u v, A u v = 0 ∨ A u v = 1)

/-- Symmetric two-endpoint switch on anchors `y, z` and path endpoints `w, w'`:
swaps `(y, w) ↔ (z, w)` and `(y, w') ↔ (z, w')` (and their transposes). -/
def switchMatrix [DecidableEq V] (A : V → V → ℝ) (y z w w' : V) (u v : V) : ℝ :=
  if (u = y ∧ v = w) ∨ (u = w ∧ v = y) then A z w
  else if (u = z ∧ v = w) ∨ (u = w ∧ v = z) then A y w
  else if (u = y ∧ v = w') ∨ (u = w' ∧ v = y) then A z w'
  else if (u = z ∧ v = w') ∨ (u = w' ∧ v = z) then A y w'
  else A u v

/-- Distinctness predicate for the two anchors `y, z` and two path endpoints `w, w'`. -/
def SwitchDistinct (y z w w' : V) : Prop :=
  y ≠ z ∧ w ≠ w' ∧ w ≠ y ∧ w ≠ z ∧ w' ≠ y ∧ w' ≠ z

private lemma pair_or_symm (u v a b : V) :
    ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ↔ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- The two-endpoint switch is symmetric whenever `A` is symmetric. -/
theorem switchMatrix_symm [DecidableEq V] (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (u v : V) :
    switchMatrix A y z w w' u v = switchMatrix A y z w w' v u := by
  unfold switchMatrix
  simp only [pair_or_symm u v y w, pair_or_symm u v z w,
    pair_or_symm u v y w', pair_or_symm u v z w', hA u v]

/-- The two-endpoint switch preserves the `IsLeaveMatrix` invariant. -/
theorem switchMatrix_isLeaveMatrix [DecidableEq V] (A : V → V → ℝ) (hA : IsLeaveMatrix A)
    (y z w w' : V) (hd : SwitchDistinct y z w w') :
    IsLeaveMatrix (switchMatrix A y z w w') := by
  obtain ⟨hSym, hDiag, hBin⟩ := hA
  obtain ⟨_, _, hwy, hwz, hw'y, hw'z⟩ := hd
  refine ⟨switchMatrix_symm A hSym y z w w', ?_, ?_⟩
  · intro u
    unfold switchMatrix
    have c1 : ¬((u = y ∧ u = w) ∨ (u = w ∧ u = y)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hwy (h2.symm.trans h1)
      · exact hwy (h1.symm.trans h2)
    have c2 : ¬((u = z ∧ u = w) ∨ (u = w ∧ u = z)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hwz (h2.symm.trans h1)
      · exact hwz (h1.symm.trans h2)
    have c3 : ¬((u = y ∧ u = w') ∨ (u = w' ∧ u = y)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hw'y (h2.symm.trans h1)
      · exact hw'y (h1.symm.trans h2)
    have c4 : ¬((u = z ∧ u = w') ∨ (u = w' ∧ u = z)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hw'z (h2.symm.trans h1)
      · exact hw'z (h1.symm.trans h2)
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, hDiag u]
  · intro u v
    unfold switchMatrix
    split_ifs <;> apply hBin

/-- The two-endpoint switch is an exact involution on symmetric matrices: applying it twice
recovers `A`. -/
theorem switchMatrix_involutive [DecidableEq V] (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') :
    switchMatrix (switchMatrix A y z w w') y z w w' = A := by
  obtain ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ := hd
  have h1_zw : ¬((z = y ∧ w = w) ∨ (z = w ∧ w = y)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyz h.symm; exact hwz h.symm
  have h2_zw : (z = z ∧ w = w) ∨ (z = w ∧ w = z) := Or.inl ⟨rfl, rfl⟩
  have h1_yw : (y = y ∧ w = w) ∨ (y = w ∧ w = y) := Or.inl ⟨rfl, rfl⟩
  have h1_zw' : ¬((z = y ∧ w' = w) ∨ (z = w ∧ w' = y)) := by
    rintro (⟨h, _⟩ | ⟨_, h⟩); exact hyz h.symm; exact hw'y h
  have h2_zw' : ¬((z = z ∧ w' = w) ∨ (z = w ∧ w' = z)) := by
    rintro (⟨_, h⟩ | ⟨_, h⟩); exact hww' h.symm; exact hw'z h
  have h3_zw' : ¬((z = y ∧ w' = w') ∨ (z = w' ∧ w' = y)) := by
    rintro (⟨h, _⟩ | ⟨_, h⟩); exact hyz h.symm; exact hw'y h
  have h4_zw' : (z = z ∧ w' = w') ∨ (z = w' ∧ w' = z) := Or.inl ⟨rfl, rfl⟩
  have h1_yw' : ¬((y = y ∧ w' = w) ∨ (y = w ∧ w' = y)) := by
    rintro (⟨_, h⟩ | ⟨_, h⟩); exact hww' h.symm; exact hw'y h
  have h2_yw' : ¬((y = z ∧ w' = w) ∨ (y = w ∧ w' = z)) := by
    rintro (⟨h, _⟩ | ⟨_, h⟩); exact hyz h; exact hw'z h
  have h3_yw' : (y = y ∧ w' = w') ∨ (y = w' ∧ w' = y) := Or.inl ⟨rfl, rfl⟩
  have eval_zw : switchMatrix A y z w w' z w = A y w := by
    unfold switchMatrix; rw [ite_eq_right h1_zw, ite_eq_left h2_zw]
  have eval_yw : switchMatrix A y z w w' y w = A z w := by
    unfold switchMatrix; rw [ite_eq_left h1_yw]
  have eval_zw' : switchMatrix A y z w w' z w' = A y w' := by
    unfold switchMatrix; rw [ite_eq_right h1_zw', ite_eq_right h2_zw', ite_eq_right h3_zw', ite_eq_left h4_zw']
  have eval_yw' : switchMatrix A y z w w' y w' = A z w' := by
    unfold switchMatrix; rw [ite_eq_right h1_yw', ite_eq_right h2_yw', ite_eq_left h3_yw']
  funext u v
  unfold switchMatrix
  by_cases h1 : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
  · rw [ite_eq_left h1]
    have hs : (if (z = y ∧ w = w) ∨ (z = w ∧ w = y) then A z w
        else if (z = z ∧ w = w) ∨ (z = w ∧ w = z) then A y w
        else if (z = y ∧ w = w') ∨ (z = w' ∧ w = y) then A z w'
        else if (z = z ∧ w = w') ∨ (z = w' ∧ w = z) then A y w'
        else A z w) = A y w := eval_zw
    rw [hs]
    rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · rw [hu, hv, hA y w]
  · by_cases h2 : (u = z ∧ v = w) ∨ (u = w ∧ v = z)
    · rw [ite_eq_right h1, ite_eq_left h2]
      have hs : (if (y = y ∧ w = w) ∨ (y = w ∧ w = y) then A z w
          else if (y = z ∧ w = w) ∨ (y = w ∧ w = z) then A y w
          else if (y = y ∧ w = w') ∨ (y = w' ∧ w = y) then A z w'
          else if (y = z ∧ w = w') ∨ (y = w' ∧ w = z) then A y w'
          else A y w) = A z w := eval_yw
      rw [hs]
      rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv, hA z w]
    · by_cases h3 : (u = y ∧ v = w') ∨ (u = w' ∧ v = y)
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        have hs : (if (z = y ∧ w' = w) ∨ (z = w ∧ w' = y) then A z w
            else if (z = z ∧ w' = w) ∨ (z = w ∧ w' = z) then A y w
            else if (z = y ∧ w' = w') ∨ (z = w' ∧ w' = y) then A z w'
            else if (z = z ∧ w' = w') ∨ (z = w' ∧ w' = z) then A y w'
            else A z w') = A y w' := eval_zw'
        rw [hs]
        rcases h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
        · rw [hu, hv, hA y w']
      · by_cases h4 : (u = z ∧ v = w') ∨ (u = w' ∧ v = z)
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          have hs : (if (y = y ∧ w' = w) ∨ (y = w ∧ w' = y) then A z w
              else if (y = z ∧ w' = w) ∨ (y = w ∧ w' = z) then A y w
              else if (y = y ∧ w' = w') ∨ (y = w' ∧ w' = y) then A z w'
              else if (y = z ∧ w' = w') ∨ (y = w' ∧ w' = z) then A y w'
              else A y w') = A z w' := eval_yw'
          rw [hs]
          rcases h4 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
          · rw [hu, hv, hA z w']
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
              ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Pointwise formula for the difference `A u v - switchMatrix A y z w w' u v`. -/
theorem switchMatrix_diff_entry [DecidableEq V] (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') (u v : V) :
    A u v - switchMatrix A y z w w' u v =
      (if (u = y ∧ v = w) ∨ (u = w ∧ v = y) then A y w - A z w else 0) +
      (if (u = z ∧ v = w) ∨ (u = w ∧ v = z) then A z w - A y w else 0) +
      (if (u = y ∧ v = w') ∨ (u = w' ∧ v = y) then A y w' - A z w' else 0) +
      (if (u = z ∧ v = w') ∨ (u = w' ∧ v = z) then A z w' - A y w' else 0) := by
  obtain ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ := hd
  unfold switchMatrix
  by_cases h1 : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
  · have h2 : ¬((u = z ∧ v = w) ∨ (u = w ∧ v = z)) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyz h; exact hwy h.symm
      · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hwz h; exact hyz h
    have h3 : ¬((u = y ∧ v = w') ∨ (u = w' ∧ v = y)) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact hww' h; exact hw'y h.symm
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact hwy h; exact hww' h
    have h4 : ¬((u = z ∧ v = w') ∨ (u = w' ∧ v = z)) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyz h; exact hw'y h.symm
      · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hwz h; exact hyz h
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        add_zero, add_zero, add_zero]
    rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · rw [hu, hv, hA w y]
  · by_cases h2 : (u = z ∧ v = w) ∨ (u = w ∧ v = z)
    · have h3 : ¬((u = y ∧ v = w') ∨ (u = w' ∧ v = y)) := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hyz h.symm; exact hwy h
        · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hwy h; exact hyz h.symm
      have h4 : ¬((u = z ∧ v = w') ∨ (u = w' ∧ v = z)) := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩); exact hww' h; exact hw'z h.symm
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact hwz h; exact hww' h
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          ite_eq_right h3, ite_eq_right h4, zero_add, add_zero, add_zero]
      rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv, hA w z]
    · by_cases h3 : (u = y ∧ v = w') ∨ (u = w' ∧ v = y)
      · have h4 : ¬((u = z ∧ v = w') ∨ (u = w' ∧ v = z)) := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩); exact hyz h; exact hw'y h.symm
          · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw'z h; exact hyz h
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4,
            zero_add, zero_add, add_zero]
        rcases h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
        · rw [hu, hv, hA w' y]
      · by_cases h4 : (u = z ∧ v = w') ∨ (u = w' ∧ v = z)
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
              ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
              zero_add, zero_add, zero_add]
          rcases h4 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
          · rw [hu, hv, hA w' z]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
              ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
              sub_self, add_zero, add_zero, add_zero]

private lemma sum_pair_indicator [Fintype V] [DecidableEq V] (f : V → V → ℝ)
    (hf : ∀ u v, f u v = f v u) (a b : V) (hab : a ≠ b) :
    ∑ u : V, ∑ v : V, (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then f u v else 0) =
      2 * f a b := by
  have hsplit : ∀ u v : V,
      (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then f u v else 0) =
      (if u = a ∧ v = b then f u v else 0) + (if u = b ∧ v = a then f u v else 0) := by
    intro u v
    by_cases h1 : u = a ∧ v = b
    · have h2 : ¬(u = b ∧ v = a) := fun h => hab (h1.1.symm.trans h.1)
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : u = b ∧ v = a
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ u : V, ∑ v : V, (if u = a ∧ v = b then f u v else 0) = f a b := by
    have : ∀ u : V, ∑ v : V, (if u = a ∧ v = b then f u v else 0) =
        if u = a then f a b else 0 := by
      intro u
      by_cases hu : u = a
      · subst hu; simp
      · simp [hu]
    simp_rw [this]
    simp
  have s2 : ∑ u : V, ∑ v : V, (if u = b ∧ v = a then f u v else 0) = f b a := by
    have : ∀ u : V, ∑ v : V, (if u = b ∧ v = a then f u v else 0) =
        if u = b then f b a else 0 := by
      intro u
      by_cases hu : u = b
      · subst hu; simp
      · simp [hu]
    simp_rw [this]
    simp
  rw [s1, s2, hf b a]
  ring

/-- **Exact two-endpoint Laplacian identity (`F - F ∘ s`)**:
each of the two endpoints `w` and `w'` contributes its own signed Laplacian product,
with zero cross-cancellation even when `A y w - A z w` and `A y w' - A z w'` have opposite signs. -/
theorem two_endpoint_laplacian_identity [Fintype V] [DecidableEq V] (g A : V → V → ℝ)
    (hg : ∀ u v, g u v = g v u) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') :
    pairLinearStat g A - pairLinearStat g (switchMatrix A y z w w') =
      (g y w - g z w) * (A y w - A z w) + (g y w' - g z w') * (A y w' - A z w') := by
  obtain ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ := hd
  unfold pairLinearStat
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hinner : ∀ u : V,
      (∑ v : V, g u v * A u v) - (∑ v : V, g u v * switchMatrix A y z w w' u v) =
      ∑ v : V, g u v * (A u v - switchMatrix A y z w w' u v) := by
    intro u
    rw [← Finset.sum_sub_distrib]
    congr 1; ext v; ring
  simp_rw [hinner]
  have hpt : ∀ u v : V,
      g u v * (A u v - switchMatrix A y z w w' u v) =
      (if (u = y ∧ v = w) ∨ (u = w ∧ v = y) then g u v * (A y w - A z w) else 0) +
      (if (u = z ∧ v = w) ∨ (u = w ∧ v = z) then g u v * (A z w - A y w) else 0) +
      (if (u = y ∧ v = w') ∨ (u = w' ∧ v = y) then g u v * (A y w' - A z w') else 0) +
      (if (u = z ∧ v = w') ∨ (u = w' ∧ v = z) then g u v * (A z w' - A y w') else 0) := by
    intro u v
    rw [switchMatrix_diff_entry A hA y z w w' ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ u v]
    simp only [mul_add, mul_ite, mul_zero]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 := sum_pair_indicator (fun u v => g u v * (A y w - A z w))
    (fun u v => by rw [hg u v]) y w hwy.symm
  have s2 := sum_pair_indicator (fun u v => g u v * (A z w - A y w))
    (fun u v => by rw [hg u v]) z w hwz.symm
  have s3 := sum_pair_indicator (fun u v => g u v * (A y w' - A z w'))
    (fun u v => by rw [hg u v]) y w' hw'y.symm
  have s4 := sum_pair_indicator (fun u v => g u v * (A z w' - A y w'))
    (fun u v => by rw [hg u v]) z w' hw'z.symm
  rw [s1, s2, s3, s4]
  ring

/-- The switch preserves the total leave edge count `∑_{u,v} A u v`. -/
theorem switchMatrix_preserves_total_edges [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') :
    pairLinearStat (fun _ _ => 1) (switchMatrix A y z w w') =
      pairLinearStat (fun _ _ => 1) A := by
  have h := two_endpoint_laplacian_identity (fun _ _ => 1) A (fun _ _ => rfl) hA y z w w' hd
  linarith

/-- Degree of vertex `u` in `A`. -/
def leaveDegree [Fintype V] (A : V → V → ℝ) (u : V) : ℝ := ∑ v : V, A u v

/-- A two-endpoint switch preserves the degree of every vertex outside `{y, z}` (including
both endpoints `w, w'` and all internal vertices). -/
theorem switchMatrix_preserves_nonanchor_degree [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') (u : V) (huy : u ≠ y) (huz : u ≠ z) :
    leaveDegree (switchMatrix A y z w w') u = leaveDegree A u := by
  obtain ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ := hd
  unfold leaveDegree
  have hsub : ∑ v : V, A u v - ∑ v : V, switchMatrix A y z w w' u v = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, A u v - switchMatrix A y z w w' u v =
        (if u = w ∧ v = y then A y w - A z w else 0) +
        (if u = w ∧ v = z then A z w - A y w else 0) +
        (if u = w' ∧ v = y then A y w' - A z w' else 0) +
        (if u = w' ∧ v = z then A z w' - A y w' else 0) := by
      intro v
      rw [switchMatrix_diff_entry A hA y z w w' ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ u v]
      simp [huy, huz]
    simp_rw [hpt, Finset.sum_add_distrib]
    by_cases huw : u = w
    · rw [huw]
      simp [hww']
    · by_cases huw' : u = w'
      · rw [huw']
        simp [hww'.symm]
      · simp [huw, huw']
  linarith

/-- Anchor degree change under a two-endpoint switch:
`d_y(A) - d_y(A') = (A y w - A z w) + (A y w' - A z w')` (which lies in `{-2, 0, 2}` for `{0,1}` matrices). -/
theorem switchMatrix_anchor_degree_change [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
    (y z w w' : V) (hd : SwitchDistinct y z w w') :
    leaveDegree A y - leaveDegree (switchMatrix A y z w w') y =
      (A y w - A z w) + (A y w' - A z w') := by
  obtain ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ := hd
  unfold leaveDegree
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ v : V, A y v - switchMatrix A y z w w' y v =
      (if v = w then A y w - A z w else 0) +
      (if v = w' then A y w' - A z w' else 0) := by
    intro v
    rw [switchMatrix_diff_entry A hA y z w w' ⟨hyz, hww', hwy, hwz, hw'y, hw'z⟩ y v]
    have h1 : y ≠ w := hwy.symm
    have h2 : y ≠ w' := hw'y.symm
    simp [hyz, h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

/-- Unnormalized line-graph Laplacian bilinear form `g^T 𝒟 A` over ordered triples `(y, z, w)`:
`lineGraphLaplacianForm g A = (1/2) ∑_y ∑_z ∑_w (g y w - g z w) (A y w - A z w)`
where the `1/2` accounts for unordered anchor pairs `{y, z}` and `w ≠ y, z`. -/
noncomputable def lineGraphLaplacianForm [Fintype V] [DecidableEq V] (g A : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : V, ∑ z : V, ∑ w : V,
    if y ≠ z ∧ w ≠ y ∧ w ≠ z then (g y w - g z w) * (A y w - A z w) else 0

/-- Given any involution `mate y z : V → V` pairing the active endpoints `{w ≠ y, z : A y w ≠ A z w}`
into distinct path endpoints `(w, mate y z w)` (and acting as identity elsewhere), summing the
two-endpoint switch differences `(1/2) ∑_{y ≠ z} ∑_{w ≠ y, z} D_{y,z,w} F` gives **exactly**
`2 * lineGraphLaplacianForm g A`. -/
theorem laplacian_double_count_sum [Fintype V] [DecidableEq V] (g A : V → V → ℝ)
    (mate : V → V → V → V)
    (hmate_invol : ∀ y z w, mate y z (mate y z w) = w)
    (hmate_ne_y : ∀ y z w, y ≠ z → w ≠ y → w ≠ z → mate y z w ≠ y)
    (hmate_ne_z : ∀ y z w, y ≠ z → w ≠ y → w ≠ z → mate y z w ≠ z) :
    (1 / 2 : ℝ) * ∑ y : V, ∑ z : V, ∑ w : V,
      (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
        (g y w - g z w) * (A y w - A z w) +
        (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))
       else 0) =
      2 * lineGraphLaplacianForm g A := by
  unfold lineGraphLaplacianForm
  have hinner : ∀ y z : V,
      ∑ w : V, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
        (g y w - g z w) * (A y w - A z w) +
        (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))
       else 0) =
      2 * ∑ w : V, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
        (g y w - g z w) * (A y w - A z w) else 0) := by
    intro y z
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ne_eq, not_false_eq_true, true_and]
      have hsplit : ∀ w : V,
          (if w ≠ y ∧ w ≠ z then
            (g y w - g z w) * (A y w - A z w) +
            (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))
           else 0) =
          (if w ≠ y ∧ w ≠ z then (g y w - g z w) * (A y w - A z w) else 0) +
          (if w ≠ y ∧ w ≠ z then
            (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))
           else 0) := by
        intro w; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hbij :
          ∑ w : V, (if w ≠ y ∧ w ≠ z then
            (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))
           else 0) =
          ∑ w : V, (if w ≠ y ∧ w ≠ z then (g y w - g z w) * (A y w - A z w) else 0) := by
        refine Fintype.sum_equiv (Equiv.ofBijective (mate y z)
          (Function.Involutive.bijective (hmate_invol y z))) _ _ ?_
        intro w
        simp only [Equiv.ofBijective_apply]
        have hiff : (w ≠ y ∧ w ≠ z) ↔ (mate y z w ≠ y ∧ mate y z w ≠ z) := by
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨hmate_ne_y y z w hyz h1 h2, hmate_ne_z y z w hyz h1 h2⟩
          · rintro ⟨h1, h2⟩
            have h1' := hmate_ne_y y z (mate y z w) hyz h1 h2
            have h2' := hmate_ne_z y z (mate y z w) hyz h1 h2
            rw [hmate_invol y z w] at h1' h2'
            exact ⟨h1', h2'⟩
        by_cases hw : w ≠ y ∧ w ≠ z
        · have hw' : mate y z w ≠ y ∧ mate y z w ≠ z := hiff.mp hw
          simp [hw, hw']
        · have hw' : ¬(mate y z w ≠ y ∧ mate y z w ≠ z) := fun h => hw (hiff.mpr h)
          simp [hw, hw']
      rw [hbij]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  ring

/-- Pointwise square bound for a single two-endpoint switch when `A` is `{0, 1}`-valued:
`((g y w - g z w)(A y w - A z w) + (g y w' - g z w')(A y w' - A z w'))^2 ≤
  2 * ((g y w - g z w)^2 * (A y w + A z w) + (g y w' - g z w')^2 * (A y w' + A z w'))`. -/
theorem two_endpoint_square_bound (g A : V → V → ℝ)
    (hBin : ∀ u v, A u v = 0 ∨ A u v = 1) (y z w w' : V) :
    ((g y w - g z w) * (A y w - A z w) + (g y w' - g z w') * (A y w' - A z w')) ^ 2 ≤
      2 * ((g y w - g z w) ^ 2 * (A y w + A z w) +
           (g y w' - g z w') ^ 2 * (A y w' + A z w')) := by
  have hsq : ∀ u v : V, (A u v - A z v) ^ 2 ≤ A u v + A z v := by
    intro u v
    rcases hBin u v with h1 | h1 <;> rcases hBin z v with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have h1 := hsq y w
  have h2 := hsq y w'
  have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
  have hstep := hab ((g y w - g z w) * (A y w - A z w)) ((g y w' - g z w') * (A y w' - A z w'))
  have hmul1 : ((g y w - g z w) * (A y w - A z w)) ^ 2 ≤ (g y w - g z w) ^ 2 * (A y w + A z w) := by
    calc ((g y w - g z w) * (A y w - A z w)) ^ 2
        = (g y w - g z w) ^ 2 * (A y w - A z w) ^ 2 := by ring
      _ ≤ (g y w - g z w) ^ 2 * (A y w + A z w) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hmul2 : ((g y w' - g z w') * (A y w' - A z w')) ^ 2 ≤
      (g y w' - g z w') ^ 2 * (A y w' + A z w') := by
    calc ((g y w' - g z w') * (A y w' - A z w')) ^ 2
        = (g y w' - g z w') ^ 2 * (A y w' - A z w') ^ 2 := by ring
      _ ≤ (g y w' - g z w') ^ 2 * (A y w' + A z w') :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith

/-- Global square bound summed over all unordered anchor pairs and marked endpoints:
`∑_s (D_s F)^2 ≤ 4 * ∑_{e ~ f} (g_e - g_f)^2 (A_e + A_f)` where the unordered adjacent-pair sum
is `(1/2) ∑_{y ≠ z} ∑_{w ≠ y, z} (g y w - g z w)^2 (A y w + A z w)`. -/
theorem laplacian_global_square_bound [Fintype V] [DecidableEq V] (g A : V → V → ℝ)
    (hBin : ∀ u v, A u v = 0 ∨ A u v = 1)
    (mate : V → V → V → V)
    (hmate_invol : ∀ y z w, mate y z (mate y z w) = w)
    (hmate_ne_y : ∀ y z w, y ≠ z → w ≠ y → w ≠ z → mate y z w ≠ y)
    (hmate_ne_z : ∀ y z w, y ≠ z → w ≠ y → w ≠ z → mate y z w ≠ z) :
    (1 / 2 : ℝ) * ∑ y : V, ∑ z : V, ∑ w : V,
      (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
        ((g y w - g z w) * (A y w - A z w) +
         (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))) ^ 2
       else 0) ≤
      4 * ((1 / 2 : ℝ) * ∑ y : V, ∑ z : V, ∑ w : V,
        if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          (g y w - g z w) ^ 2 * (A y w + A z w)
        else 0) := by
  have h1 :
      ∑ y : V, ∑ z : V, ∑ w : V,
        (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          ((g y w - g z w) * (A y w - A z w) +
           (g y (mate y z w) - g z (mate y z w)) * (A y (mate y z w) - A z (mate y z w))) ^ 2
         else 0) ≤
      ∑ y : V, ∑ z : V, ∑ w : V,
        (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          2 * ((g y w - g z w) ^ 2 * (A y w + A z w) +
               (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                 (A y (mate y z w) + A z (mate y z w)))
         else 0) := by
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact two_endpoint_square_bound g A hBin y z w (mate y z w)
    · exact le_rfl
  have h2 :
      ∑ y : V, ∑ z : V, ∑ w : V,
        (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          2 * ((g y w - g z w) ^ 2 * (A y w + A z w) +
               (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                 (A y (mate y z w) + A z (mate y z w)))
         else 0) =
      4 * ∑ y : V, ∑ z : V, ∑ w : V,
        (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          (g y w - g z w) ^ 2 * (A y w + A z w)
         else 0) := by
    have hinner : ∀ y z : V,
        ∑ w : V, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          2 * ((g y w - g z w) ^ 2 * (A y w + A z w) +
               (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                 (A y (mate y z w) + A z (mate y z w)))
         else 0) =
        4 * ∑ w : V, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then
          (g y w - g z w) ^ 2 * (A y w + A z w) else 0) := by
      intro y z
      by_cases hyz : y = z
      · subst hyz; simp
      · simp only [hyz, ne_eq, not_false_eq_true, true_and]
        have hsplit : ∀ w : V,
            (if w ≠ y ∧ w ≠ z then
              2 * ((g y w - g z w) ^ 2 * (A y w + A z w) +
                   (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                     (A y (mate y z w) + A z (mate y z w)))
             else 0) =
            2 * (if w ≠ y ∧ w ≠ z then (g y w - g z w) ^ 2 * (A y w + A z w) else 0) +
            2 * (if w ≠ y ∧ w ≠ z then
              (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                (A y (mate y z w) + A z (mate y z w))
             else 0) := by
          intro w; split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hbij :
            ∑ w : V, (if w ≠ y ∧ w ≠ z then
              (g y (mate y z w) - g z (mate y z w)) ^ 2 *
                (A y (mate y z w) + A z (mate y z w))
             else 0) =
            ∑ w : V, (if w ≠ y ∧ w ≠ z then (g y w - g z w) ^ 2 * (A y w + A z w) else 0) := by
          refine Fintype.sum_equiv (Equiv.ofBijective (mate y z)
            (Function.Involutive.bijective (hmate_invol y z))) _ _ ?_
          intro w
          simp only [Equiv.ofBijective_apply]
          have hiff : (w ≠ y ∧ w ≠ z) ↔ (mate y z w ≠ y ∧ mate y z w ≠ z) := by
            constructor
            · rintro ⟨ha, hb⟩
              exact ⟨hmate_ne_y y z w hyz ha hb, hmate_ne_z y z w hyz ha hb⟩
            · rintro ⟨ha, hb⟩
              have ha' := hmate_ne_y y z (mate y z w) hyz ha hb
              have hb' := hmate_ne_z y z (mate y z w) hyz ha hb
              rw [hmate_invol y z w] at ha' hb'
              exact ⟨ha', hb'⟩
          by_cases hw : w ≠ y ∧ w ≠ z
          · have hw' : mate y z w ≠ y ∧ mate y z w ≠ z := hiff.mp hw
            simp [hw, hw']
          · have hw' : ¬(mate y z w ≠ y ∧ mate y z w ≠ z) := fun h => hw (hiff.mpr h)
            simp [hw, hw']
        rw [hbij]; ring
    simp_rw [hinner, ← Finset.mul_sum]
  linarith

/-- If `g` solves the unnormalized line-graph Laplacian equation `𝒟 g = c - c̄ · 1` (expressed via
its symmetric bilinear form `lineGraphLaplacianForm g A = pairLinearStat (fun u v => c u v - cBar) A`),
then the doubled Laplacian sum equals `2 * (Y - c̄ * ∑_e A_e)`. -/
theorem laplacian_centered_linear_stat [Fintype V] [DecidableEq V] (g c A : V → V → ℝ) (cBar : ℝ)
    (hLap : lineGraphLaplacianForm g A = pairLinearStat (fun u v => c u v - cBar) A) :
    2 * lineGraphLaplacianForm g A =
      2 * (pairLinearStat c A - cBar * pairLinearStat (fun _ _ => 1) A) := by
  rw [hLap]
  unfold pairLinearStat
  have hsub :
      ∑ u : V, ∑ v : V, (c u v - cBar) * A u v =
        (∑ u : V, ∑ v : V, c u v * A u v) - cBar * (∑ u : V, ∑ v : V, 1 * A u v) := by
    have h1 : ∀ u v : V, (c u v - cBar) * A u v = c u v * A u v - cBar * (1 * A u v) := by
      intro u v; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub]
  ring

end StsCounting
