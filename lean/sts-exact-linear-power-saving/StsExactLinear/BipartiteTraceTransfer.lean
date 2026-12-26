module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 2: Bipartite Directed-Graph 3-Matching Decomposition & Trace-Transfer Splitting

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the finite graph-theoretic and convex-combination backbone of the sharp fourth-trace
transfer lemma (Theorem 2.4, equation (2.13)):

1. **Conflict degree bound** (`partial_perm_conflict_deg_le_two`): in any fixed-point-free partial
   permutation `E ⊆ V × V`, every arc `e = (x, y) ∈ E` shares an endpoint with at most `2` other
   arcs of `E` (at most one incoming to `x`, at most one outgoing from `y`).
2. **Exact 3-matching decomposition** (`partial_perm_three_disjoint_split`): every fixed-point-free
   partial permutation `E` decomposes into at most `3` pairwise vertex-disjoint arc lists (covering
   paths, even cycles, digons, and odd cycles uniformly without case-splitting).
3. **Partial-permutation weight bound** (`partial_perm_weight_le_three_max`): for arbitrary real
   weights `c`, `∑_{e ∈ E} c(e) ≤ 3 · max_M ∑_{e ∈ M} c(e)`.
4. **Trace-transfer splitting inequality** (`bipartite_trace_transfer_splitting`): whenever the
   off-diagonal normalized codegree matrix `(c_{xy} / H^2)_{x ≠ y}` is a convex combination of
   fixed-point-free partial permutation matrices,
   `∑_{x ≠ y} c_{xy}^2 ≤ 3 H^2 B`, where `B` bounds `∑_{e ∈ M} c(e)` over all disjoint lists `M`.
5. **Off-diagonal codegree substochasticity** (`codegree_offdiag_row_sum`,
   `codegree_offdiag_substochastic`): for any `H`-regular symmetric `{0, 1}` matrix,
   `∑_{y ≠ x} (A^2)_{xy} = H(H - 1) ≤ H^2`.
-/

@[expose] public section

namespace StsExactLinear

open Finset

/-- A finite set of directed arcs `E ⊆ V × V` is a fixed-point-free partial permutation if it has
    no loops (`x ≠ y`), out-degree at most `1`, and in-degree at most `1`. -/
def IsPartialPerm {V : Type*} (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁ = e₂)

/-- Two directed arcs conflict if their endpoint sets `{e₁.1, e₁.2}` and `{e₂.1, e₂.2}` intersect. -/
def ArcsConflict {V : Type*} (e₁ e₂ : V × V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2

instance {V : Type*} [DecidableEq V] : DecidableRel (@ArcsConflict V) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- A finite set of directed arcs `M` is pairwise vertex-disjoint if it has no loops and no two
    distinct arcs share any endpoint. -/
def IsVertexDisjoint {V : Type*} (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ ArcsConflict e₁ e₂)

/-- Every arc `e` in a fixed-point-free partial permutation conflicts with at most `2` other arcs. -/
theorem partial_perm_conflict_deg_le_two {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) (e : V × V) (he : e ∈ E) :
    (E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)).card ≤ 2 := by
  let S_in := E.filter (fun e' => e'.2 = e.1)
  let S_out := E.filter (fun e' => e'.1 = e.2)
  have hsub : E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e) ⊆ S_in ∪ S_out := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_union, S_in, S_out] at he' ⊢
    rcases he' with ⟨he'E, hne, hconf⟩
    rcases hconf with h1 | h2 | h3 | h4
    · exact (hne (hP.2.1 e' he'E e he h1)).elim
    · exact Or.inr ⟨he'E, h2⟩
    · exact Or.inl ⟨he'E, h3⟩
    · exact (hne (hP.2.2 e' he'E e he h4)).elim
  have hcard_in : S_in.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, S_in] at ha hb
    exact hP.2.2 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have hcard_out : S_out.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, S_out] at ha hb
    exact hP.2.1 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  calc
    (E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)).card
        ≤ (S_in ∪ S_out).card := Finset.card_le_card hsub
    _ ≤ S_in.card + S_out.card := Finset.card_union_le S_in S_out
    _ ≤ 1 + 1 := Nat.add_le_add hcard_in hcard_out
    _ = 2 := rfl

private theorem isPartialPerm_erase {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} (hP : IsPartialPerm E) (e : V × V) :
    IsPartialPerm (E.erase e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; exact hP.1 x (Finset.mem_of_mem_erase hx)
  · intro x hx y hy hxy
    exact hP.2.1 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  · intro x hx y hy hxy
    exact hP.2.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy

/-- Every fixed-point-free partial permutation decomposes into at most `3` pairwise vertex-disjoint
    arc lists via greedy `3`-coloring of the conflict graph (which has maximum degree `≤ 2`). -/
theorem partial_perm_three_disjoint_split {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) :
    ∃ χ : V × V → Fin 3, ∀ k : Fin 3, IsVertexDisjoint (E.filter (fun e => χ e = k)) := by
  suffices h : ∀ (n : ℕ) (E : Finset (V × V)), E.card = n → IsPartialPerm E →
      ∃ χ : V × V → Fin 3, ∀ k : Fin 3, IsVertexDisjoint (E.filter (fun e => χ e = k)) from
    h E.card E rfl hP
  intro n
  induction n with
  | zero =>
    intro E hcard _
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun _ => 0, fun k => ?_⟩
    subst hE
    simp [IsVertexDisjoint]
  | succ m ih =>
    intro E hcard hP
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have hcard_erase : (E.erase e).card = m := by
      rw [Finset.card_erase_of_mem he, hcard]
      omega
    obtain ⟨χ₀, hχ₀⟩ := ih (E.erase e) hcard_erase (isPartialPerm_erase hP e)
    let N_e := E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)
    have hN_card : N_e.card ≤ 2 := partial_perm_conflict_deg_le_two E hP e he
    let used : Finset (Fin 3) := N_e.image χ₀
    have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
      have h1 : used.card ≤ N_e.card := Finset.card_image_le
      have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    have hex_free : ∃ c : Fin 3, c ∉ used := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ used := fun c _ => hall c
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨c₀, hc₀⟩ := hex_free
    let χ : V × V → Fin 3 := fun x => if x = e then c₀ else χ₀ x
    refine ⟨χ, fun k => ⟨?_, ?_⟩⟩
    · intro x hx
      exact hP.1 x (Finset.mem_filter.mp hx).1
    · intro x hx y hy hxy hconf
      simp only [Finset.mem_filter] at hx hy
      by_cases hxe : x = e
      · subst hxe
        have hye : y ≠ x := hxy.symm
        have hyN : y ∈ N_e := Finset.mem_filter.mpr ⟨hy.1, hye, by
          rcases hconf with h1 | h2 | h3 | h4
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr (Or.inl h2.symm))
          · exact Or.inr (Or.inl h3.symm)
          · exact Or.inr (Or.inr (Or.inr h4.symm))⟩
        have hcx : χ x = c₀ := by simp [χ]
        have hcy : χ y = χ₀ y := by simp [χ, hye]
        have heq : χ₀ y = c₀ := by rw [← hcy, hy.2, ← hx.2, hcx]
        exact hc₀ (Finset.mem_image.mpr ⟨y, hyN, heq⟩)
      · by_cases hye : y = e
        · subst hye
          have hxN : x ∈ N_e := Finset.mem_filter.mpr ⟨hx.1, hxe, hconf⟩
          have hcx : χ x = χ₀ x := by simp [χ, hxe]
          have hcy : χ y = c₀ := by simp [χ]
          have heq : χ₀ x = c₀ := by rw [← hcx, hx.2, ← hy.2, hcy]
          exact hc₀ (Finset.mem_image.mpr ⟨x, hxN, heq⟩)
        · have hx' : x ∈ (E.erase e).filter (fun z => χ₀ z = k) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxe, hx.1⟩, ?_⟩
            simpa [χ, hxe] using hx.2
          have hy' : y ∈ (E.erase e).filter (fun z => χ₀ z = k) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hye, hy.1⟩, ?_⟩
            simpa [χ, hye] using hy.2
          exact (hχ₀ k).2 x hx' y hy' hxy hconf

/-- Summing any real weight function over a fixed-point-free partial permutation costs at
    most `3` times the supremum over pairwise vertex-disjoint arc lists. -/
theorem partial_perm_weight_le_three_max {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) (c : V × V → ℝ) (B : ℝ)
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M → ∑ e ∈ M, c e ≤ B) :
    ∑ e ∈ E, c e ≤ 3 * B := by
  obtain ⟨χ, hχ⟩ := partial_perm_three_disjoint_split E hP
  have hpart : ∑ e ∈ E, c e = ∑ k : Fin 3, ∑ e ∈ E.filter (fun e => χ e = k), c e := by
    rw [Finset.sum_fiberwise_of_maps_to (g := χ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc
    ∑ k : Fin 3, ∑ e ∈ E.filter (fun e => χ e = k), c e
        ≤ ∑ _k : Fin 3, B := Finset.sum_le_sum fun k _ => hB _ (hχ k)
    _ = 3 * B := by simp

/-- Bipartite trace-transfer splitting inequality (Theorem 2.4, equation (2.13)):
    if `(c(x, y) / H^2)_{x ≠ y}` is a convex combination of fixed-point-free partial permutations
    and every vertex-disjoint list `M` has `∑_{e ∈ M} c(e) ≤ B`, then
    `∑_{x ≠ y} c(x, y)^2 ≤ 3 H^2 B`. -/
theorem bipartite_trace_transfer_splitting {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (c : V × V → ℝ) (H B : ℝ) (hH : 0 < H)
    (w : ι → ℝ) (E : ι → Finset (V × V))
    (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_sum : ∑ t : ι, w t = 1)
    (hE_perm : ∀ t, IsPartialPerm (E t))
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M → ∑ e ∈ M, c e ≤ B)
    (hDecomp : ∀ x y : V, x ≠ y →
      c (x, y) / H ^ 2 = ∑ t : ι, w t * (if (x, y) ∈ E t then (1 : ℝ) else 0)) :
    (∑ x : V, ∑ y : V, if x ≠ y then c (x, y) ^ 2 else 0) ≤ 3 * H ^ 2 * B := by
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  have hrewrite :
      (∑ x : V, ∑ y : V, if x ≠ y then c (x, y) ^ 2 else 0) =
        H ^ 2 * ∑ t : ι, w t * (∑ e ∈ E t, c e) := by
    have hstep1 : ∀ x y : V,
        (if x ≠ y then c (x, y) ^ 2 else 0) =
          H ^ 2 * ∑ t : ι, w t * (if (x, y) ∈ E t then c (x, y) else 0) := by
      intro x y
      by_cases hxy : x ≠ y
      · rw [ite_eq_left_iff.mpr (fun h => (h hxy).elim)]
        have hd := hDecomp x y hxy
        have hmul : c (x, y) = H ^ 2 * ∑ t : ι, w t * (if (x, y) ∈ E t then (1 : ℝ) else 0) := by
          rw [← hd]; field_simp [ne_of_gt hH2]
        calc
          c (x, y) ^ 2 = c (x, y) * c (x, y) := sq _
          _ = (H ^ 2 * ∑ t : ι, w t * (if (x, y) ∈ E t then (1 : ℝ) else 0)) * c (x, y) :=
            congrArg (· * c (x, y)) hmul
          _ = H ^ 2 * ∑ t : ι, w t * (if (x, y) ∈ E t then c (x, y) else 0) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            split_ifs <;> ring
      · push Not at hxy
        subst hxy
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hzero : ∀ t : ι, (x, x) ∉ E t := fun t hmem => (hE_perm t).1 (x, x) hmem rfl
        have hterm0 : ∀ t : ι, w t * (if (x, x) ∈ E t then c (x, x) else 0) = 0 := fun t => by
          split_ifs with hmem
          · exact (hzero t hmem).elim
          · ring
        simp_rw [hterm0, Finset.sum_const_zero, mul_zero]
    simp_rw [hstep1, ← Finset.mul_sum]
    congr 1
    have hswap1 : ∀ x : V,
        (∑ y : V, ∑ t : ι, w t * if (x, y) ∈ E t then c (x, y) else 0) =
          ∑ t : ι, ∑ y : V, w t * if (x, y) ∈ E t then c (x, y) else 0 := fun x => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    have hpair : (∑ x : V, ∑ y : V, w t * if (x, y) ∈ E t then c (x, y) else 0) =
        ∑ e : V × V, w t * if e ∈ E t then c e else 0 :=
      (Fintype.sum_prod_type (fun e : V × V => w t * if e ∈ E t then c e else 0)).symm
    rw [hpair, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp
  rw [hrewrite]
  have hinner : ∑ t : ι, w t * (∑ e ∈ E t, c e) ≤ 3 * B := by
    calc
      ∑ t : ι, w t * (∑ e ∈ E t, c e)
          ≤ ∑ t : ι, w t * (3 * B) := by
            apply Finset.sum_le_sum
            intro t _
            exact mul_le_mul_of_nonneg_left
              (partial_perm_weight_le_three_max (E t) (hE_perm t) c B hB) (hw_nonneg t)
      _ = (∑ t : ι, w t) * (3 * B) := (Finset.sum_mul _ _ _).symm
      _ = 3 * B := by rw [hw_sum, one_mul]
  have := mul_le_mul_of_nonneg_left hinner (le_of_lt hH2)
  linarith

/-- For any symmetric `{0, 1}`-adjacency matrix `A` with constant row sum `H`,
    the codegrees `c(x, y) = ∑_w A_{xw} A_{yw}` satisfy `∑_{y ≠ x} c(x, y) = H (H - 1)`. -/
theorem codegree_offdiag_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H : ℝ)
    (hSym : ∀ u v, A u v = A v u)
    (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H)
    (x : V) :
    (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) = H * (H - 1) := by
  have htot : ∑ y : V, ∑ w : V, A x w * A y w = H ^ 2 := by
    rw [Finset.sum_comm]
    calc
      ∑ w : V, ∑ y : V, A x w * A y w
          = ∑ w : V, A x w * ∑ y : V, A w y := by
            apply Finset.sum_congr rfl
            intro w _
            rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro y _
            exact hSym y w
      _ = ∑ w : V, A x w * H := by simp_rw [hReg]
      _ = (∑ w : V, A x w) * H := (Finset.sum_mul _ _ _).symm
      _ = H ^ 2 := by rw [hReg x, sq]
  have hdiag : ∑ w : V, A x w * A x w = H := by
    simp_rw [hBin]
    exact hReg x
  have hsplit : (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) +
      (∑ w : V, A x w * A x w) = ∑ y : V, ∑ w : V, A x w * A y w := by
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext y
    simp
  linarith

/-- Dividing off-diagonal codegrees of an `H`-regular graph by `H^2` produces row sums `≤ 1`
    (doubly substochastic matrix for Birkhoff completion). -/
theorem codegree_offdiag_substochastic {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H : ℝ) (hH : 0 < H)
    (hSym : ∀ u v, A u v = A v u)
    (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H)
    (x : V) :
    (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) / H ^ 2 else 0) ≤ 1 := by
  have hrow := codegree_offdiag_row_sum A H hSym hBin hReg x
  have hdiv : (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) / H ^ 2 else 0) =
      (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) / H ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  rw [hdiv, hrow]
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  rw [div_le_one hH2]
  nlinarith

end StsExactLinear
