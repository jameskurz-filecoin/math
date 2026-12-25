module

public import BHK2.ReductionLemma
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Adaptive Reduction Lemma & Girth-≥-5 Structural Reducibility

Formalizes the three hand-proved planar-graph reduction results:
1. `extreme_point_bound`: exact extreme-point inequality
   $w y + a l \le \max(\tfrac{2}{3} w + 2 a,\; w + a)$ over
   $0 \le y \le 1$, $l \le 2$, $3 y + l \le 4$.
2. `deg_le_two_not_mem_target_reducible`, `two_deg2_neighbors_reducible`, and
   `no_two_deg2_neighbors_of_no_short_cycles`: in a graph with no 3-cycles
   and no 4-cycles (girth $\ge 5$), no vertex of any degree in a minimal counterexample to
   $\theta_T(H) \ge \gamma_H(T)$ has two degree-2 neighbors.
3. `adaptive_theta_reduction_lemma`: the full Adaptive Reduction Lemma
   over finite distributions $(\lambda, z, s)$ via geometric Hahn-Banach separation.
-/

@[expose] public section

namespace BHK2

open Finset

variable {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]

/-! ### 1. Exact Extreme-Point Lemma -/

/-- Exact extreme-point bound for `w * y + a * l` over `0 ≤ y ≤ 1`, `l ≤ 2`, `3 * y + l ≤ 4`
when `w ≤ 3 * a` (Mode A). -/
lemma extreme_point_bound_modeA {w a y l : ℝ}
    (hw : 0 ≤ w) (hma : w ≤ 3 * a)
    (hl2 : l ≤ 2) (h3 : 3 * y + l ≤ 4) :
    w * y + a * l ≤ (2 / 3 : ℝ) * w + 2 * a := by
  nlinarith

/-- Exact extreme-point bound for `w * y + a * l` over `0 ≤ y ≤ 1`, `l ≤ 2`, `3 * y + l ≤ 4`
when `3 * a ≤ w` (Mode C). -/
lemma extreme_point_bound_modeC {w a y l : ℝ}
    (ha : 0 ≤ a) (hmc : 3 * a ≤ w)
    (hy1 : y ≤ 1) (h3 : 3 * y + l ≤ 4) :
    w * y + a * l ≤ w + a := by
  nlinarith

/-- **Extreme-Point Lemma:**
For any `w, a ≥ 0` and any `(y, l)` satisfying `0 ≤ y ≤ 1`, `l ≤ 2`, and `3 * y + l ≤ 4`,
$$w y + a l \le \max\!\left(\tfrac{2}{3} w + 2 a,\; w + a\right).$$ -/
theorem extreme_point_bound {w a y l : ℝ}
    (hw : 0 ≤ w) (ha : 0 ≤ a)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hl2 : l ≤ 2) (h3 : 3 * y + l ≤ 4) :
    w * y + a * l ≤ max ((2 / 3 : ℝ) * w + 2 * a) (w + a) := by
  by_cases h : w ≤ 3 * a
  · exact le_trans (extreme_point_bound_modeA hw h hl2 h3) (le_max_left _ _)
  · push Not at h
    exact le_trans (extreme_point_bound_modeC ha (le_of_lt h) hy1 h3) (le_max_right _ _)

/-! ### 2. No Vertex Has Two Degree-2 Neighbors in Girth ≥ 5 -/

/-- A graph `H` has girth at least `5` (no 3-cycles and no 4-cycles). -/
def HasNo34Cycle (H : SimpleGraph W) : Prop :=
  (∀ a b c : W, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ∧
  (∀ a b c d : W, a ≠ c → b ≠ d → ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a))

/-- Any non-target vertex `v ∉ T` of degree at most `2` is directly reducible via `R = {v}`
with `B = ∅` and `z = 0`. -/
theorem deg_le_two_not_mem_target_reducible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (v : W) (hvT : v ∉ T) (hdeg : (openNbhd H v).card ≤ 2)
    (hK : ∀ S : Finset (OutsideVert ({v} : Finset W)),
      ∃ yS : OutsideVert ({v} : Finset W) → ℝ,
        IsThetaFeasible (inducedMinus H ({v} : Finset W)) S yS ∧
        (domNumTarget (inducedMinus H ({v} : Finset W)) S : ℝ) ≤
          ∑ u : OutsideVert ({v} : Finset W), yS u) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ u : W, y u := by
  refine theta_reduction_lemma H T ({v} : Finset W) hK
    (fun (_ : Unit) => (1 : ℝ)) (fun _ => by norm_num) (by simp)
    (fun _ => ∅) ?_ (fun _ => 0) (fun _ => le_rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · intro _ u hu
    rw [mem_inter, mem_singleton] at hu
    exact False.elim (hvT (hu.2 ▸ hu.1))
  · intro p _
    simp [probChosen]
  · intro u hu
    rw [mem_singleton] at hu
    subst hu
    have hcard : ((openNbhd H u \ {u}).card : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hdeg
    have hsum : ∑ p ∈ openNbhd H u \ {u},
        probUnseen H (fun (_ : Unit) => (1 : ℝ)) (fun _ => ∅) {u} p ≤
        ((openNbhd H u \ {u}).card : ℝ) := by
      calc ∑ p ∈ openNbhd H u \ {u},
            probUnseen H (fun (_ : Unit) => (1 : ℝ)) (fun _ => ∅) {u} p
          ≤ ∑ _p ∈ openNbhd H u \ {u}, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro p _
              simp [probUnseen]
        _ = ((openNbhd H u \ {u}).card : ℝ) := by simp
    simp only [Finset.sum_const_zero, add_zero, zero_add]
    linarith
  · intro u hu
    rw [mem_singleton] at hu
    subst hu
    have hcard : ((openNbhd H u \ {u}).card : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hdeg
    have hsum : ∑ p ∈ openNbhd H u \ {u},
        probUnseen H (fun (_ : Unit) => (1 : ℝ)) (fun _ => ∅) {u} p ≤
        ((openNbhd H u \ {u}).card : ℝ) := by
      calc ∑ p ∈ openNbhd H u \ {u},
            probUnseen H (fun (_ : Unit) => (1 : ℝ)) (fun _ => ∅) {u} p
          ≤ ∑ _p ∈ openNbhd H u \ {u}, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro p _
              simp [probUnseen]
        _ = ((openNbhd H u \ {u}).card : ℝ) := by simp
    simp only [Finset.sum_const_zero, zero_add]
    linarith
  · simp

/-- **Two Degree-2 Neighbors Reduction:**
If `v₁ ≠ v₂` are distinct degree-2 target vertices sharing a neighbor `x` and having distinct
other neighbors `y₁ ≠ y₂`, with `x, y₁, y₂ ∉ {v₁, v₂}`, then `R = {v₁, v₂}` is reducible with
`B = {x}` (prob `2/3`), `B = {y₁, y₂}` (prob `1/3`), and `z = 2/3` on `{v₁, v₂}`. -/
theorem two_deg2_neighbors_reducible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (x v₁ v₂ y₁ y₂ : W)
    (hv12 : v₁ ≠ v₂) (hv1T : v₁ ∈ T) (hv2T : v₂ ∈ T)
    (hN1 : openNbhd H v₁ = ({x, y₁} : Finset W))
    (hN2 : openNbhd H v₂ = ({x, y₂} : Finset W))
    (hy12 : y₁ ≠ y₂) (hxy1 : x ≠ y₁) (hxy2 : x ≠ y₂)
    (hxR : x ∉ ({v₁, v₂} : Finset W))
    (hy1R : y₁ ∉ ({v₁, v₂} : Finset W))
    (hy2R : y₂ ∉ ({v₁, v₂} : Finset W))
    (hK : ∀ S : Finset (OutsideVert ({v₁, v₂} : Finset W)),
      ∃ yS : OutsideVert ({v₁, v₂} : Finset W) → ℝ,
        IsThetaFeasible (inducedMinus H ({v₁, v₂} : Finset W)) S yS ∧
        (domNumTarget (inducedMinus H ({v₁, v₂} : Finset W)) S : ℝ) ≤
          ∑ u : OutsideVert ({v₁, v₂} : Finset W), yS u) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ u : W, y u := by
  let R : Finset W := {v₁, v₂}
  let prob : Bool → ℝ := fun b => if b then (2 / 3 : ℝ) else (1 / 3 : ℝ)
  let B : Bool → Finset W := fun b => if b then {x} else {y₁, y₂}
  let z : W → ℝ := fun v => if v ∈ R then (2 / 3 : ℝ) else 0
  have hadj_xv1 : H.Adj x v₁ := (H.adj_comm _ _).mp (mem_openNbhd.mp (by rw [hN1]; simp))
  have hadj_xv2 : H.Adj x v₂ := (H.adj_comm _ _).mp (mem_openNbhd.mp (by rw [hN2]; simp))
  have hadj_y1v1 : H.Adj y₁ v₁ := (H.adj_comm _ _).mp (mem_openNbhd.mp (by rw [hN1]; simp))
  have hadj_y2v2 : H.Adj y₂ v₂ := (H.adj_comm _ _).mp (mem_openNbhd.mp (by rw [hN2]; simp))
  have hB0_disj : B true ∩ R = ∅ := by
    ext u
    simp only [B, ↓reduceIte, mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl
    exact hxR
  have hB1_disj : B false ∩ R = ∅ := by
    ext u
    simp only [B, Bool.false_eq_true, ↓reduceIte, mem_inter, mem_insert, mem_singleton,
      notMem_empty, iff_false, not_and]
    rintro (rfl | rfl)
    · exact hy1R
    · exact hy2R
  have hprob_nn : ∀ b : Bool, 0 ≤ prob b := by
    intro b; cases b <;> norm_num [prob]
  have hprob_sum : ∑ b : Bool, prob b = 1 := by
    norm_num [prob]
  have hB_cov : ∀ b : Bool, Covers H (B b) (T ∩ R) := by
    intro b u hu
    have huR : u ∈ R := (mem_inter.mp hu).2
    rw [mem_closedNbhdSet]
    simp only [R, mem_insert, mem_singleton] at huR
    cases b
    · rcases huR with rfl | rfl
      · exact ⟨y₁, by simp [B], mem_closedNbhd.mpr (Or.inr hadj_y1v1)⟩
      · exact ⟨y₂, by simp [B], mem_closedNbhd.mpr (Or.inr hadj_y2v2)⟩
    · rcases huR with rfl | rfl
      · exact ⟨x, by simp [B], mem_closedNbhd.mpr (Or.inr hadj_xv1)⟩
      · exact ⟨x, by simp [B], mem_closedNbhd.mpr (Or.inr hadj_xv2)⟩
  have hz_nn : ∀ v, 0 ≤ z v := by
    intro v; dsimp only [z]; split_ifs <;> norm_num
  have hz_supp : ∀ v, v ∉ T ∩ R → z v = 0 := by
    intro v hv
    dsimp only [z]
    split_ifs with hvR
    · exfalso
      apply hv
      refine mem_inter.mpr ⟨?_, hvR⟩
      simp only [R, mem_insert, mem_singleton] at hvR
      rcases hvR with rfl | rfl <;> assumption
    · rfl
  have h1 : ∀ p : W, p ∉ R →
      ∑ v ∈ openNbhd H p ∩ R, z v ≤ 2 * probChosen prob B p := by
    intro p _
    have hsum_R : ∑ v ∈ openNbhd H p ∩ R, z v =
        (if H.Adj p v₁ then (2 / 3 : ℝ) else 0) +
        (if H.Adj p v₂ then (2 / 3 : ℝ) else 0) := by
      have hsub : openNbhd H p ∩ R = R.filter (fun v => H.Adj p v) := by
        ext v; simp [mem_openNbhd, and_comm]
      rw [hsub]
      simp only [R, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1p : H.Adj p v₁ <;> by_cases h2p : H.Adj p v₂ <;>
        simp [h1p, h2p, hv12, z, R]
    rw [hsum_R]
    have hp1 : H.Adj p v₁ ↔ p = x ∨ p = y₁ := by
      rw [H.adj_comm, ← mem_openNbhd, hN1]
      simp
    have hp2 : H.Adj p v₂ ↔ p = x ∨ p = y₂ := by
      rw [H.adj_comm, ← mem_openNbhd, hN2]
      simp
    by_cases hpx : p = x
    · subst hpx
      simp [probChosen, prob, B, hxy1, hxy2, hp1, hp2]
      norm_num
    · by_cases hpy1 : p = y₁
      · subst hpy1
        simp [probChosen, prob, B, hpx, hy12, hp1, hp2]
        norm_num
      · by_cases hpy2 : p = y₂
        · subst hpy2
          simp [probChosen, prob, B, hpx, hpy1, hp1, hp2]
          norm_num
        · have hnp1 : ¬ H.Adj p v₁ := by rw [hp1]; tauto
          have hnp2 : ¬ H.Adj p v₂ := by rw [hp2]; tauto
          simp only [hnp1, hnp2, ↓reduceIte, add_zero]
          have hnn : 0 ≤ probChosen prob B p :=
            Finset.sum_nonneg (fun b _ => by split_ifs <;> [exact hprob_nn b; exact le_rfl])
          linarith
  have hUnseen_x : probUnseen H prob B R x = 1 / 3 := by
    rw [probUnseen, Fintype.sum_bool, hB0_disj, hB1_disj]
    simp [prob, B, hxy1, hxy2]
  have hUnseen_y1 : probUnseen H prob B R y₁ = 2 / 3 := by
    rw [probUnseen, Fintype.sum_bool, hB0_disj, hB1_disj]
    simp [prob, B, hxy1.symm]
  have hUnseen_y2 : probUnseen H prob B R y₂ = 2 / 3 := by
    rw [probUnseen, Fintype.sum_bool, hB0_disj, hB1_disj]
    simp [prob, B, hxy2.symm]
  have hN1_inter : openNbhd H v₁ ∩ R = ∅ := by
    ext u
    simp only [hN1, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    rintro (rfl | rfl)
    · exact hxR
    · exact hy1R
  have hN2_inter : openNbhd H v₂ ∩ R = ∅ := by
    ext u
    simp only [hN2, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    rintro (rfl | rfl)
    · exact hxR
    · exact hy2R
  have hN1_sdiff : openNbhd H v₁ \ R = {x, y₁} := by
    ext u
    simp only [hN1, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hxR⟩
      · exact ⟨Or.inr rfl, hy1R⟩
  have hN2_sdiff : openNbhd H v₂ \ R = {x, y₂} := by
    ext u
    simp only [hN2, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hxR⟩
      · exact ⟨Or.inr rfl, hy2R⟩
  have h2 : ∀ v ∈ R,
      z v + (∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p) ≤ 2 := by
    intro v hv
    simp only [R, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hN1_inter, hN1_sdiff, Finset.sum_empty, Finset.sum_pair hxy1,
        hUnseen_x, hUnseen_y1]
      simp only [z, R, mem_insert, true_or, ↓reduceIte]
      norm_num
    · rw [hN2_inter, hN2_sdiff, Finset.sum_empty, Finset.sum_pair hxy2,
        hUnseen_x, hUnseen_y2]
      simp only [z, R, mem_insert, mem_singleton, or_true, ↓reduceIte]
      norm_num
  have h3 : ∀ v ∈ R,
      z v + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p)) ≤ 1 := by
    intro v hv
    simp only [R, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hN1_inter, hN1_sdiff, Finset.sum_empty, Finset.sum_pair hxy1,
        hUnseen_x, hUnseen_y1]
      simp only [z, R, mem_insert, true_or, ↓reduceIte]
      norm_num
    · rw [hN2_inter, hN2_sdiff, Finset.sum_empty, Finset.sum_pair hxy2,
        hUnseen_x, hUnseen_y2]
      simp only [z, R, mem_insert, mem_singleton, or_true, ↓reduceIte]
      norm_num
  have h4 : ∑ b : Bool, prob b * ((B b).card : ℝ) ≤ ∑ v ∈ R, z v := by
    have hcard_B1 : (B false).card = 2 := by
      simp [B, Finset.card_pair hy12]
    have hcard_B0 : (B true).card = 1 := by
      simp [B]
    have hsum_z : ∑ v ∈ R, z v = 4 / 3 := by
      rw [Finset.sum_pair hv12]
      simp only [z, R, mem_insert, mem_singleton, true_or, or_true, ↓reduceIte]
      norm_num
    rw [hsum_z, Fintype.sum_bool, hcard_B0, hcard_B1]
    simp only [prob, ↓reduceIte, Bool.false_eq_true]
    norm_num
  exact theta_reduction_lemma H T R hK prob hprob_nn hprob_sum B hB_cov z hz_nn hz_supp
    h1 h2 h3 h4

/-- **Full Girth-≥-5 Corollary (Unconditional on Target `T`):**
If `H` has no 3-cycles and no 4-cycles, every proper induced subgraph `H - R` (`R ≠ ∅`)
satisfies `θ_S(H - R) ≥ γ_{H - R}(S)` for all `S`, and some vertex `x` has two distinct
degree-2 neighbors `v₁ ≠ v₂`, then `θ_T(H) ≥ γ_H(T)` holds for EVERY target set `T ⊆ V(H)`.
Equivalently, in a minimal counterexample of girth ≥ 5, no vertex of any degree has two
degree-2 neighbors. -/
theorem no_two_deg2_neighbors_of_no_short_cycles (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (hGirth : HasNo34Cycle H)
    (hProper : ∀ R : Finset W, R.Nonempty →
      ∀ S : Finset (OutsideVert R),
        ∃ yS : OutsideVert R → ℝ,
          IsThetaFeasible (inducedMinus H R) S yS ∧
          (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (x v₁ v₂ : W) (hv12 : v₁ ≠ v₂)
    (hx1 : H.Adj x v₁) (hx2 : H.Adj x v₂)
    (hd1 : (openNbhd H v₁).card = 2) (hd2 : (openNbhd H v₂).card = 2) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ u : W, y u := by
  by_cases hv1T : v₁ ∈ T
  · by_cases hv2T : v₂ ∈ T
    · -- Both v₁, v₂ ∈ T: extract their unique other neighbors y₁, y₂
      have hx_mem1 : x ∈ openNbhd H v₁ := mem_openNbhd.mpr ((H.adj_comm _ _).mp hx1)
      have hx_mem2 : x ∈ openNbhd H v₂ := mem_openNbhd.mpr ((H.adj_comm _ _).mp hx2)
      have hcard1 : (openNbhd H v₁ \ {x}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_mem1),
          Finset.card_singleton, hd1]
      have hcard2 : (openNbhd H v₂ \ {x}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_mem2),
          Finset.card_singleton, hd2]
      obtain ⟨y₁, hy1_eq⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨y₂, hy2_eq⟩ := Finset.card_eq_one.mp hcard2
      have hy1_mem : y₁ ∈ openNbhd H v₁ \ {x} := by rw [hy1_eq]; simp
      have hy2_mem : y₂ ∈ openNbhd H v₂ \ {x} := by rw [hy2_eq]; simp
      have hxy1 : x ≠ y₁ := fun h => (mem_sdiff.mp hy1_mem).2 (mem_singleton.mpr h.symm)
      have hxy2 : x ≠ y₂ := fun h => (mem_sdiff.mp hy2_mem).2 (mem_singleton.mpr h.symm)
      have hadj1 : H.Adj v₁ y₁ := mem_openNbhd.mp (mem_sdiff.mp hy1_mem).1
      have hadj2 : H.Adj v₂ y₂ := mem_openNbhd.mp (mem_sdiff.mp hy2_mem).1
      have hN1 : openNbhd H v₁ = {x, y₁} := by
        ext u
        constructor
        · intro hu
          by_cases hux : u = x
          · simp [hux]
          · have : u ∈ openNbhd H v₁ \ {x} := mem_sdiff.mpr ⟨hu, by simp [hux]⟩
            rw [hy1_eq, mem_singleton] at this
            simp [this]
        · intro hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hx_mem1
          · exact (mem_sdiff.mp hy1_mem).1
      have hN2 : openNbhd H v₂ = {x, y₂} := by
        ext u
        constructor
        · intro hu
          by_cases hux : u = x
          · simp [hux]
          · have : u ∈ openNbhd H v₂ \ {x} := mem_sdiff.mpr ⟨hu, by simp [hux]⟩
            rw [hy2_eq, mem_singleton] at this
            simp [this]
        · intro hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hx_mem2
          · exact (mem_sdiff.mp hy2_mem).1
      have hxR : x ∉ ({v₁, v₂} : Finset W) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => H.loopless.irrefl _ (h ▸ hx1), fun h => H.loopless.irrefl _ (h ▸ hx2)⟩
      have hv1v2_nadj : ¬ H.Adj v₁ v₂ := fun h =>
        hGirth.1 x v₁ v₂ ⟨hx1, h, (H.adj_comm _ _).mp hx2⟩
      have hy1R : y₁ ∉ ({v₁, v₂} : Finset W) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => H.loopless.irrefl _ (h ▸ hadj1), fun h => hv1v2_nadj (h ▸ hadj1)⟩
      have hy2R : y₂ ∉ ({v₁, v₂} : Finset W) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hv1v2_nadj ((H.adj_comm _ _).mp (h ▸ hadj2)),
          fun h => H.loopless.irrefl _ (h ▸ hadj2)⟩
      have hy12 : y₁ ≠ y₂ := by
        intro h
        subst h
        exact hGirth.2 x v₁ y₁ v₂ hxy1 hv12
          ⟨hx1, hadj1, (H.adj_comm _ _).mp hadj2, (H.adj_comm _ _).mp hx2⟩
      exact two_deg2_neighbors_reducible H T x v₁ v₂ y₁ y₂ hv12 hv1T hv2T hN1 hN2
        hy12 hxy1 hxy2 hxR hy1R hy2R (hProper {v₁, v₂} (by simp))
    · exact deg_le_two_not_mem_target_reducible H T v₂ hv2T (by omega)
        (hProper {v₂} (by simp))
  · exact deg_le_two_not_mem_target_reducible H T v₁ hv1T (by omega)
      (hProper {v₁} (by simp))

/-! ### 3. Adaptive Reduction Lemma -/

/-- Mode assigned to each outside neighbor `p ∈ Q` in `LP(μ)`:
`0` = Mode A (`(2/3, 2)`), `1` = Mode C (`(1, 1)`), `2` = Mode M (`(1, 2)`). -/
abbrev AdaptMode := Fin 3

/-- Mode A: stand-in `(2/3, 2)` with `s_p * (-1/3, 1)`. -/
def AdaptMode.A : AdaptMode := 0

/-- Mode C: stand-in `(1, 1)` with `s_p * (1/3, -1)`. -/
def AdaptMode.C : AdaptMode := 1

/-- Mode M: stand-in `(1, 2)` with zero shift (covers both A and C). -/
def AdaptMode.M : AdaptMode := 2

/-- A mode vector `μ : W → AdaptMode` covers a binary choice `μ₀ : W → Bool` on `Q`
if for every `p ∈ Q`, `μ p = M`, or (`μ₀ p = true` and `μ p = A`), or (`μ₀ p = false` and
`μ p = C`). -/
def AdaptMode.covers (μ : W → AdaptMode) (μ₀ : W → Bool) (Q : Finset W) : Prop :=
  ∀ p ∈ Q, μ p = AdaptMode.M ∨
    (μ₀ p = true ∧ μ p = AdaptMode.A) ∨
    (μ₀ p = false ∧ μ p = AdaptMode.C)

/-- Outside neighborhood $Q = N_H(R) \setminus R$ of a subset $R \subseteq V(H)$. -/
def outsideNbhds (H : SimpleGraph W) [DecidableRel H.Adj] (R : Finset W) : Finset W :=
  (R.biUnion (openNbhd H)) \ R

/-- Outside vertex `p` is *open* for `B` if `p ∉ B` and `B ∩ R` misses `N_H(p)`. -/
def isOpenFor (H : SimpleGraph W) [DecidableRel H.Adj] (R B : Finset W) (p : W) : Prop :=
  p ∉ B ∧ Disjoint (B ∩ R) (openNbhd H p)

instance (H : SimpleGraph W) [DecidableRel H.Adj] (R B : Finset W) (p : W) :
    Decidable (isOpenFor H R B p) :=
  inferInstanceAs (Decidable (p ∉ B ∧ Disjoint (B ∩ R) (openNbhd H p)))

/-- Stand-in value for `y_p` in `LP(μ)`. -/
noncomputable def standinY (H : SimpleGraph W) [DecidableRel H.Adj]
    (R B : Finset W) (p : W) (m : AdaptMode) : ℝ :=
  if isOpenFor H R B p then
    if m = AdaptMode.A then 2 / 3 else 1
  else 0

/-- Stand-in value for `l_p = y(N_K[p])` in `LP(μ)`. -/
noncomputable def standinL (H : SimpleGraph W) [DecidableRel H.Adj]
    (R B : Finset W) (p : W) (m : AdaptMode) : ℝ :=
  if p ∈ B then 0
  else if isOpenFor H R B p then
    if m = AdaptMode.C then 1 else 2
  else 2

/-- Effective `Y_p` in `LP(μ)` after adding the mode-dependent `s_p` shift. -/
noncomputable def effY (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (s : W → ℝ) (p : W) : ℝ :=
  (∑ i : ι, lam i * standinY H R (B i) p (μ p)) +
    if μ p = AdaptMode.A then -(1 / 3 : ℝ) * s p
    else if μ p = AdaptMode.C then (1 / 3 : ℝ) * s p
    else 0

/-- Effective `L_p` in `LP(μ)` after adding the mode-dependent `s_p` shift. -/
noncomputable def effL (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (s : W → ℝ) (p : W) : ℝ :=
  (∑ i : ι, lam i * standinL H R (B i) p (μ p)) +
    if μ p = AdaptMode.A then s p
    else if μ p = AdaptMode.C then -s p
    else 0

/-- Feasibility predicate for `LP(μ)`. -/
structure IsAdaptiveLPFeasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (z : W → ℝ) (s : W → ℝ) : Prop where
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_sum : ∑ i : ι, lam i = 1
  z_nonneg : ∀ v, 0 ≤ z v
  z_supp : ∀ v, v ∉ T ∩ R → z v = 0
  s_nonneg : ∀ p, 0 ≤ s p
  qB : ∀ p ∈ outsideNbhds H R,
    (∑ v ∈ openNbhd H p ∩ R, z v) + effL H R B μ lam s p ≤ 2
  qA : ∀ p ∈ outsideNbhds H R,
    (3 / 4 : ℝ) * effY H R B μ lam s p +
      (1 / 4 : ℝ) * (effL H R B μ lam s p + ∑ v ∈ openNbhd H p ∩ R, z v) ≤ 1
  rB : ∀ v ∈ R,
    z v + (∑ u ∈ openNbhd H v ∩ R, z u) +
      (∑ p ∈ openNbhd H v \ R, effY H R B μ lam s p) ≤ 2
  rA : ∀ v ∈ R,
    z v + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v ∩ R, z u) +
      (∑ p ∈ openNbhd H v \ R, effY H R B μ lam s p)) ≤ 1
  wt : ∑ i : ι, lam i * ((B i).card : ℝ) ≤ ∑ v ∈ R, z v

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (g : β → α → ℝ) (hg : ∀ b ∈ s, Continuous (g b)) :
    Continuous (fun a => ∑ b ∈ s, g b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
    have : (fun a => ∑ x ∈ insert b s, g x a) = fun a => g b a + ∑ x ∈ s, g x a := by
      ext a; exact Finset.sum_insert hb
    rw [this]
    exact (hg b (mem_insert_self _ _)).add (ih (fun x hx => hg x (mem_insert_of_mem hx)))

/-- Constraint index type for the true adaptive LP. -/
private inductive AdaptCon (W : Type*) (Q R : Finset W) where
  | qB (p : { p : W // p ∈ Q })
  | qA (p : { p : W // p ∈ Q })
  | rB (v : { v : W // v ∈ R })
  | rA (v : { v : W // v ∈ R })
  | wt
  deriving DecidableEq

private instance {Q R : Finset W} : Fintype (AdaptCon W Q R) :=
  Fintype.ofEquiv
    (({ p : W // p ∈ Q } ⊕ { p : W // p ∈ Q }) ⊕
      (({ v : W // v ∈ R } ⊕ { v : W // v ∈ R }) ⊕ Unit))
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl p) => AdaptCon.qB p
        | Sum.inl (Sum.inr p) => AdaptCon.qA p
        | Sum.inr (Sum.inl (Sum.inl v)) => AdaptCon.rB v
        | Sum.inr (Sum.inl (Sum.inr v)) => AdaptCon.rA v
        | Sum.inr (Sum.inr ()) => AdaptCon.wt
      invFun := fun c => match c with
        | AdaptCon.qB p => Sum.inl (Sum.inl p)
        | AdaptCon.qA p => Sum.inl (Sum.inr p)
        | AdaptCon.rB v => Sum.inr (Sum.inl (Sum.inl v))
        | AdaptCon.rA v => Sum.inr (Sum.inl (Sum.inr v))
        | AdaptCon.wt => Sum.inr (Sum.inr ())
      left_inv := by rintro ((p | p) | ((v | v) | ⟨⟩)) <;> rfl
      right_inv := by rintro (p | p | v | v | _) <;> rfl }

/-- **Adaptive Reduction Lemma:**
Suppose `K = H - R` satisfies `θ_S(K) ≥ γ_K(S)` for every `S ⊆ V(K)`, and `(B i)_{i ∈ ι}`
is a finite family of sets dominating `T ∩ R`. If for every binary mode choice
`μ₀ : W → Bool` on `Q = N_H(R) \ R`, there exists a covering mode assignment
`μ : W → AdaptMode` (`M` stands for either `A` or `C`) such that `LP(μ)` is feasible,
then `θ_T(H) ≥ γ_H(T)`. -/
theorem adaptive_theta_reduction_lemma (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W)
    (hK : ∀ S : Finset (OutsideVert R),
      ∃ yS : OutsideVert R → ℝ,
        IsThetaFeasible (inducedMinus H R) S yS ∧
        (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (B : ι → Finset W) (hB_cov : ∀ i : ι, Covers H (B i) (T ∩ R))
    (hCover : ∀ μ₀ : W → Bool, ∃ μ : W → AdaptMode,
      AdaptMode.covers μ μ₀ (outsideNbhds H R) ∧
      ∃ lam z s, IsAdaptiveLPFeasible H T R B μ lam z s) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ v : W, y v := by
  let K := inducedMinus H R
  let Q := outsideNbhds H R
  -- Residual target sets S_B(i) in K
  let SB : ι → Finset (OutsideVert R) := fun i =>
    Finset.univ.filter (fun u : OutsideVert R => u.1 ∈ T ∧ u.1 ∉ closedNbhdSet H (B i))
  have hgamma_sub : ∀ i : ι,
      domNumTarget H T ≤ domNumTarget K (SB i) + (B i).card := by
    intro i
    obtain ⟨DK, hDK_cov, hDK_card⟩ := exists_min_domTarget K (SB i)
    let D : Finset W := B i ∪ DK.image Subtype.val
    have hD_cov : Covers H D T := by
      intro v hvT
      rw [mem_closedNbhdSet]
      by_cases hvB : v ∈ closedNbhdSet H (B i)
      · obtain ⟨b, hb, hcov⟩ := mem_closedNbhdSet.mp hvB
        exact ⟨b, mem_union_left _ hb, hcov⟩
      · have hv_notR : v ∉ R := fun hvR => hvB (hB_cov i (mem_inter.mpr ⟨hvT, hvR⟩))
        have hvSB : (⟨v, hv_notR⟩ : OutsideVert R) ∈ SB i :=
          mem_filter.mpr ⟨mem_univ _, hvT, hvB⟩
        obtain ⟨d, hd, hcov⟩ := mem_closedNbhdSet.mp (hDK_cov hvSB)
        refine ⟨d.1, mem_union_right _ (mem_image_of_mem Subtype.val hd), ?_⟩
        rw [mem_closedNbhd] at hcov ⊢
        rcases hcov with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
    calc domNumTarget H T
        ≤ D.card := domNumTarget_le_card hD_cov
      _ ≤ (B i).card + (DK.image Subtype.val).card := card_union_le _ _
      _ ≤ (B i).card + DK.card := Nat.add_le_add_left card_image_le _
      _ = domNumTarget K (SB i) + (B i).card := by omega
  -- Choose the actual inductive vectors yB i ∈ Y(K, SB i)
  choose yB hyB_feas hyB_mass using fun i => hK (SB i)
  -- True values (yTrue i p, lTrue i p) for p ∉ R
  let yTrue : ι → W → ℝ := fun i p =>
    if hp : p ∈ R then 0 else yB i ⟨p, hp⟩
  let lTrue : ι → W → ℝ := fun i p =>
    if hp : p ∈ R then 0 else yB i ⟨p, hp⟩ + ∑ q ∈ openNbhd K ⟨p, hp⟩, yB i q
  -- Structural properties of (yTrue, lTrue) for p ∈ Q
  have hp_notR_of_Q : ∀ p ∈ Q, p ∉ R := fun p hp => (mem_sdiff.mp hp).2
  have hQ_of_adj : ∀ v ∈ R, ∀ p ∈ openNbhd H v \ R, p ∈ Q := by
    intro v hv p hp
    dsimp only [Q, outsideNbhds]
    rw [mem_sdiff] at hp ⊢
    exact ⟨mem_biUnion.mpr ⟨v, hv, hp.1⟩, hp.2⟩
  have htrue_bounds : ∀ i p, p ∉ R →
      0 ≤ yTrue i p ∧ yTrue i p ≤ 1 ∧ lTrue i p ≤ 2 ∧ 3 * yTrue i p + lTrue i p ≤ 4 := by
    intro i p hp
    simp only [yTrue, lTrue, hp, ↓reduceDIte]
    have hnn := (hyB_feas i).nonneg ⟨p, hp⟩
    have hsum_nn : 0 ≤ ∑ q ∈ openNbhd K ⟨p, hp⟩, yB i q :=
      Finset.sum_nonneg (fun q _ => (hyB_feas i).nonneg q)
    have hA := (hyB_feas i).condA ⟨p, hp⟩
    have hB := (hyB_feas i).condB ⟨p, hp⟩
    refine ⟨hnn, by linarith, hB, by linarith⟩
  have htrue_inB : ∀ i p, p ∉ R → p ∈ B i → yTrue i p = 0 ∧ lTrue i p = 0 := by
    intro i p hp hpB
    simp only [yTrue, lTrue, hp, ↓reduceDIte]
    have hy0 : yB i ⟨p, hp⟩ = 0 := by
      apply (hyB_feas i).supp ⟨p, hp⟩
      simp [SB, subset_closedNbhdSet H (B i) hpB]
    have hsum0 : ∑ q ∈ openNbhd K ⟨p, hp⟩, yB i q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      apply (hyB_feas i).supp q
      have hq_cov : q.1 ∈ closedNbhdSet H (B i) :=
        mem_closedNbhdSet.mpr ⟨p, hpB, mem_closedNbhd.mpr (Or.inr ((mem_openNbhd (G := K)).mp hq))⟩
      simp [SB, hq_cov]
    exact ⟨hy0, by rw [hy0, hsum0, add_zero]⟩
  have htrue_notOpen : ∀ i p, p ∉ R → ¬ isOpenFor H R (B i) p → yTrue i p = 0 := by
    intro i p hp hno
    simp only [yTrue, hp, ↓reduceDIte]
    have hp_cov : p ∈ closedNbhdSet H (B i) := by
      by_cases hpB : p ∈ B i
      · exact subset_closedNbhdSet H (B i) hpB
      · have hnd : ¬ Disjoint (B i ∩ R) (openNbhd H p) := fun hd => hno ⟨hpB, hd⟩
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨b, hbBR, hbN⟩
        exact mem_closedNbhdSet.mpr
          ⟨b, (mem_inter.mp hbBR).1,
           mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp hbN)))⟩
    apply (hyB_feas i).supp ⟨p, hp⟩
    simp [SB, hp_cov]
  -- Define the affine constraint operators A_lam(lam) + A_z(z) ≤ b on AdaptCon W Q R
  let J := AdaptCon W Q R
  let Alam : (ι → ℝ) → (J → ℝ) := fun lam c => match c with
    | AdaptCon.qB p => (∑ i : ι, lam i * lTrue i p.1) - 2
    | AdaptCon.qA p =>
        (3 / 4 : ℝ) * (∑ i : ι, lam i * yTrue i p.1) +
        (1 / 4 : ℝ) * (∑ i : ι, lam i * lTrue i p.1) - 1
    | AdaptCon.rB v =>
        (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam i * yTrue i p) - 2
    | AdaptCon.rA v =>
        (1 / 4 : ℝ) * (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam i * yTrue i p) - 1
    | AdaptCon.wt => ∑ i : ι, lam i * ((B i).card : ℝ)
  let Az : (W → ℝ) → (J → ℝ) := fun z c => match c with
    | AdaptCon.qB p => ∑ v ∈ openNbhd H p.1 ∩ R, z v
    | AdaptCon.qA p => (1 / 4 : ℝ) * ∑ v ∈ openNbhd H p.1 ∩ R, z v
    | AdaptCon.rB v => z v.1 + ∑ u ∈ openNbhd H v.1 ∩ R, z u
    | AdaptCon.rA v => z v.1 + (1 / 4 : ℝ) * ∑ u ∈ openNbhd H v.1 ∩ R, z u
    | AdaptCon.wt => -(∑ v ∈ R, z v)
  -- First, show that there EXISTS a feasible (lam, z) for the true system
  have hexists_true : ∃ (lam : ι → ℝ) (z : W → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i : ι, lam i = 1) ∧
      (∀ v, 0 ≤ z v) ∧ (∀ v, v ∉ T ∩ R → z v = 0) ∧
      (∀ c : J, Alam lam c + Az z c ≤ 0) := by
    by_contra hno
    push Not at hno
    -- Define compact convex set Kset = Alam '' Simplex, and closed convex cone Cset
    let Simplex : Set (ι → ℝ) := { lam | (∀ i, 0 ≤ lam i) ∧ ∑ i : ι, lam i = 1 }
    let Kset : Set (J → ℝ) := Alam '' Simplex
    let Cset : Set (J → ℝ) :=
      { x | ∃ z : W → ℝ, (∀ v, 0 ≤ z v) ∧ (∀ v, v ∉ T ∩ R → z v = 0) ∧
            ∀ c : J, Az z c + x c ≤ 0 }
    have hK_disj : Disjoint Cset Kset := by
      rw [Set.disjoint_left]
      intro x hxC hxK
      rcases hxC with ⟨z, hz0, hzS, hzx⟩
      rcases hxK with ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
      obtain ⟨c, hc⟩ := hno lam z hlam0 hlam1 hz0 hzS
      have := hzx c
      linarith
    have hSimplex_conv : Convex ℝ Simplex := by
      intro lam₁ h₁ lam₂ h₂ a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.2, h₂.2, mul_one]
      exact hab
    have hSimplex_compact : IsCompact Simplex := by
      have hsub : Simplex ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
        intro lam hlam i _
        refine ⟨hlam.1 i, ?_⟩
        calc lam i ≤ ∑ j : ι, lam j :=
              Finset.single_le_sum (fun j _ => hlam.1 j) (mem_univ i)
          _ = 1 := hlam.2
      have hclosed : IsClosed Simplex := by
        have h1 : IsClosed { lam : ι → ℝ | ∀ i, 0 ≤ lam i } := by
          have : { lam : ι → ℝ | ∀ i, 0 ≤ lam i } =
              ⋂ i : ι, { lam : ι → ℝ | (0 : ℝ) ≤ lam i } := by
            ext lam; simp
          rw [this]
          exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
        have h2 : IsClosed { lam : ι → ℝ | ∑ i : ι, lam i = 1 } :=
          isClosed_eq (continuous_finset_sum_real Finset.univ (fun i (lam : ι → ℝ) => lam i)
            (fun i _ => continuous_apply i)) continuous_const
        exact h1.inter h2
      exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub
    have hAlam_cont : Continuous Alam := by
      refine continuous_pi (fun c => ?_)
      cases c with
      | qB p =>
        exact (continuous_finset_sum_real Finset.univ (fun i (lam : ι → ℝ) => lam i * lTrue i p.1)
          (fun i _ => (continuous_apply i).mul continuous_const)).sub continuous_const
      | qA p =>
        exact ((continuous_const.mul (continuous_finset_sum_real Finset.univ
          (fun i (lam : ι → ℝ) => lam i * yTrue i p.1)
          (fun i _ => (continuous_apply i).mul continuous_const))).add
          (continuous_const.mul (continuous_finset_sum_real Finset.univ
            (fun i (lam : ι → ℝ) => lam i * lTrue i p.1)
            (fun i _ => (continuous_apply i).mul continuous_const)))).sub continuous_const
      | rB v =>
        exact (continuous_finset_sum_real (openNbhd H v.1 \ R)
          (fun p (lam : ι → ℝ) => ∑ i : ι, lam i * yTrue i p)
          (fun p _ => continuous_finset_sum_real Finset.univ
            (fun i (lam : ι → ℝ) => lam i * yTrue i p)
            (fun i _ => (continuous_apply i).mul continuous_const))).sub continuous_const
      | rA v =>
        exact (continuous_const.mul (continuous_finset_sum_real (openNbhd H v.1 \ R)
          (fun p (lam : ι → ℝ) => ∑ i : ι, lam i * yTrue i p)
          (fun p _ => continuous_finset_sum_real Finset.univ
            (fun i (lam : ι → ℝ) => lam i * yTrue i p)
            (fun i _ => (continuous_apply i).mul continuous_const)))).sub continuous_const
      | wt =>
        exact continuous_finset_sum_real Finset.univ
          (fun i (lam : ι → ℝ) => lam i * ((B i).card : ℝ))
          (fun i _ => (continuous_apply i).mul continuous_const)
    have hAlam_affine : ∀ lam₁ lam₂ (a b : ℝ), a + b = 1 →
        Alam (a • lam₁ + b • lam₂) = a • Alam lam₁ + b • Alam lam₂ := by
      intro lam₁ lam₂ a b hab
      ext c
      cases c with
      | qB p =>
        simp only [Alam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have : ∑ i : ι, (a * lam₁ i + b * lam₂ i) * lTrue i p.1 =
            a * (∑ i : ι, lam₁ i * lTrue i p.1) + b * (∑ i : ι, lam₂ i * lTrue i p.1) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [this]; nlinarith
      | qA p =>
        simp only [Alam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hy : ∑ i : ι, (a * lam₁ i + b * lam₂ i) * yTrue i p.1 =
            a * (∑ i : ι, lam₁ i * yTrue i p.1) + b * (∑ i : ι, lam₂ i * yTrue i p.1) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hl : ∑ i : ι, (a * lam₁ i + b * lam₂ i) * lTrue i p.1 =
            a * (∑ i : ι, lam₁ i * lTrue i p.1) + b * (∑ i : ι, lam₂ i * lTrue i p.1) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hy, hl]; nlinarith
      | rB v =>
        simp only [Alam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, (a * lam₁ i + b * lam₂ i) * yTrue i p =
            a * (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam₁ i * yTrue i p) +
            b * (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam₂ i * yTrue i p) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hs]; nlinarith
      | rA v =>
        simp only [Alam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, (a * lam₁ i + b * lam₂ i) * yTrue i p =
            a * (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam₁ i * yTrue i p) +
            b * (∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam₂ i * yTrue i p) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hs]; nlinarith
      | wt =>
        simp only [Alam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hK_conv : Convex ℝ Kset := by
      rintro _ ⟨lam₁, h₁, rfl⟩ _ ⟨lam₂, h₂, rfl⟩ a b ha hb hab
      exact ⟨a • lam₁ + b • lam₂, hSimplex_conv h₁ h₂ ha hb hab, hAlam_affine lam₁ lam₂ a b hab⟩
    have hK_compact : IsCompact Kset := hSimplex_compact.image hAlam_cont
    have hAz_lin_add : ∀ z₁ z₂, Az (z₁ + z₂) = Az z₁ + Az z₂ := by
      intro z₁ z₂; ext c
      cases c <;> simp only [Az, Pi.add_apply, Finset.sum_add_distrib] <;> ring
    have hAz_lin_smul : ∀ (t : ℝ) z, Az (t • z) = t • Az z := by
      intro t z; ext c
      cases c <;> simp only [Az, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] <;> ring
    have hAz_cont : Continuous Az := by
      refine continuous_pi (fun c => ?_)
      cases c with
      | qB p =>
        exact continuous_finset_sum_real (openNbhd H p.1 ∩ R) (fun v (z : W → ℝ) => z v)
          (fun v _ => continuous_apply v)
      | qA p =>
        exact continuous_const.mul (continuous_finset_sum_real (openNbhd H p.1 ∩ R)
          (fun v (z : W → ℝ) => z v) (fun v _ => continuous_apply v))
      | rB v =>
        exact (continuous_apply v.1).add (continuous_finset_sum_real (openNbhd H v.1 ∩ R)
          (fun u (z : W → ℝ) => z u) (fun u _ => continuous_apply u))
      | rA v =>
        exact (continuous_apply v.1).add (continuous_const.mul
          (continuous_finset_sum_real (openNbhd H v.1 ∩ R) (fun u (z : W → ℝ) => z u)
            (fun u _ => continuous_apply u)))
      | wt =>
        exact (continuous_finset_sum_real R (fun v (z : W → ℝ) => z v)
          (fun v _ => continuous_apply v)).neg
    have hC_conv : Convex ℝ Cset := by
      rintro x₁ ⟨z₁, hz₁0, hz₁S, hzx₁⟩ x₂ ⟨z₂, hz₂0, hz₂S, hzx₂⟩ a b ha hb _
      refine ⟨a • z₁ + b • z₂,
        fun v => add_nonneg (mul_nonneg ha (hz₁0 v)) (mul_nonneg hb (hz₂0 v)),
        fun v hv => by simp [hz₁S v hv, hz₂S v hv],
        fun c => ?_⟩
      rw [hAz_lin_add, hAz_lin_smul, hAz_lin_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hzx₁ c, hzx₂ c]
    have hC_closed : IsClosed Cset := by
      rw [← isSeqClosed_iff_isClosed]
      intro xn x hxn hx_lim
      choose zn hzn0 hznS hznx using hxn
      -- Bound zn uniformly using convergence of xn at AdaptCon.rA
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n v, zn n v ≤ M := by
        have hconv_coord : ∀ v : { v : W // v ∈ R },
            ∃ Mv : ℝ, ∀ n, -(xn n (AdaptCon.rA v)) ≤ Mv := by
          intro v
          have hlim_v : Filter.Tendsto (fun n => -(xn n (AdaptCon.rA v))) Filter.atTop
              (nhds (-(x (AdaptCon.rA v)))) :=
            ((continuous_apply (AdaptCon.rA v)).continuousAt.tendsto.comp hx_lim).neg
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_v) 1 one_pos
          let initMax := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n => -(xn n (AdaptCon.rA v)))
          refine ⟨max initMax (-(x (AdaptCon.rA v)) + 1), fun n => ?_⟩
          by_cases hn : n ≤ N
          · exact le_trans (Finset.le_sup' (fun k => -(xn k (AdaptCon.rA v)))
              (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
          · have hdist := hN n (by omega)
            rw [Real.dist_eq, abs_lt] at hdist
            exact le_trans (by linarith) (le_max_right _ _)
        choose Mv hMv using hconv_coord
        let M : ℝ := max 0 (∑ v : { v : W // v ∈ R }, max 0 (Mv v))
        refine ⟨M, le_max_left _ _, fun n v => ?_⟩
        by_cases hv : v ∈ T ∩ R
        · have hvR : v ∈ R := (mem_inter.mp hv).2
          have hsum_nn : 0 ≤ ∑ u ∈ openNbhd H v ∩ R, zn n u :=
            Finset.sum_nonneg (fun u _ => hzn0 n u)
          have hle1 : zn n v ≤ Az (zn n) (AdaptCon.rA ⟨v, hvR⟩) := by
            dsimp only [Az]; linarith
          have hle2 : Az (zn n) (AdaptCon.rA ⟨v, hvR⟩) ≤ -(xn n (AdaptCon.rA ⟨v, hvR⟩)) := by
            linarith [hznx n (AdaptCon.rA ⟨v, hvR⟩)]
          have hle3 : -(xn n (AdaptCon.rA ⟨v, hvR⟩)) ≤ max 0 (Mv ⟨v, hvR⟩) :=
            le_trans (hMv ⟨v, hvR⟩ n) (le_max_right _ _)
          have hle4 : max 0 (Mv ⟨v, hvR⟩) ≤ ∑ u : { u : W // u ∈ R }, max 0 (Mv u) :=
            Finset.single_le_sum (fun u _ => le_max_left _ _) (mem_univ _)
          exact le_trans (le_trans (le_trans hle1 hle2) hle3) (le_trans hle4 (le_max_right _ _))
        · rw [hznS n v hv]
          exact le_max_left _ _
      obtain ⟨M, hM0, hM⟩ := hbdd
      let Box : Set (W → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 M)
      have hBox_comp : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hzn_mem : ∀ n, zn n ∈ Box := fun n v _ => ⟨hzn0 n v, hM n v⟩
      obtain ⟨z, _, φ, hφ_mono, hz_lim⟩ := hBox_comp.tendsto_subseq hzn_mem
      refine ⟨z, ?_, ?_, ?_⟩
      · intro v
        exact ge_of_tendsto' ((continuous_apply v).continuousAt.tendsto.comp hz_lim)
          (fun n => hzn0 (φ n) v)
      · intro v hv
        have hconst : (fun n => zn (φ n) v) = fun _ => (0 : ℝ) := funext (fun n => hznS (φ n) v hv)
        have hlim : Filter.Tendsto (fun n => zn (φ n) v) Filter.atTop (nhds (z v)) :=
          (continuous_apply v).continuousAt.tendsto.comp hz_lim
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · intro c
        have hlim_sum : Filter.Tendsto (fun n => Az (zn (φ n)) c + xn (φ n) c)
            Filter.atTop (nhds (Az z c + x c)) :=
          (((continuous_apply c).comp hAz_cont).continuousAt.tendsto.comp hz_lim).add
            ((continuous_apply c).continuousAt.tendsto.comp (hx_lim.comp hφ_mono.tendsto_atTop))
        exact le_of_tendsto' hlim_sum (fun n => hznx (φ n) c)
    -- Apply geometric Hahn-Banach separation to Cset (closed convex) and Kset (compact convex)
    obtain ⟨f, u, v, hC_lt, huv, hK_gt⟩ :=
      geometric_hahn_banach_closed_compact hC_conv hC_closed hK_conv hK_compact hK_disj
    -- Extract nonnegative multipliers m c = f (Pi.single c 1)
    let m : J → ℝ := fun c => f (Pi.single c 1)
    have hf_eval : ∀ x : J → ℝ, f x = ∑ c : J, m c * x c := by
      intro x
      have hx_eq : x = ∑ c : J, x c • Pi.single c (1 : ℝ) := by
        ext c
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [map_smul, smul_eq_mul, mul_comm]
    -- 0 ∈ Cset gives 0 < u < v
    have h0_mem : (0 : J → ℝ) ∈ Cset := by
      refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun c => ?_⟩
      cases c <;> simp [Az]
    have hv_pos : 0 < v := by
      have h0 := hC_lt 0 h0_mem
      rw [map_zero] at h0
      linarith
    -- Every multiplier m c ≥ 0 (since -t • Pi.single c 1 ∈ Cset for all t ≥ 0)
    have hm_nn : ∀ c : J, 0 ≤ m c := by
      intro c
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|u| + 1) / (-m c)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      let x : J → ℝ := (-t) • Pi.single c (1 : ℝ)
      have hx_mem : x ∈ Cset := by
        refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun d => ?_⟩
        have hAz0 : Az 0 d = 0 := by cases d <;> simp [Az]
        rw [hAz0, zero_add]
        dsimp only [x]
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> nlinarith
      have hfx := hC_lt x hx_mem
      have hfx_val : f x = |u| + 1 := by
        dsimp only [x]
        rw [map_smul, smul_eq_mul]
        change (-t) * m c = |u| + 1
        dsimp only [t]
        have hne : m c ≠ 0 := by linarith
        field_simp [hne]
      have habs : u ≤ |u| := le_abs_self u
      linarith
    -- For every z ≥ 0 supported on T ∩ R, f (Az z) ≥ 0 (since -t • Az z ∈ Cset for all t ≥ 0)
    have hfAz_nn : ∀ z : W → ℝ, (∀ w, 0 ≤ z w) → (∀ w, w ∉ T ∩ R → z w = 0) →
        0 ≤ f (Az z) := by
      intro z hz0 hzS
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|u| + 1) / (-f (Az z))
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      let x : J → ℝ := (-t) • Az z
      have hx_mem : x ∈ Cset := by
        refine ⟨t • z, fun w => mul_nonneg (le_of_lt ht_pos) (hz0 w),
          fun w hw => by simp [hzS w hw], fun d => ?_⟩
        rw [hAz_lin_smul]
        dsimp only [x]
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have hfx := hC_lt x hx_mem
      have hfx_val : f x = |u| + 1 := by
        dsimp only [x]
        rw [map_smul, smul_eq_mul]
        dsimp only [t]
        have hne : f (Az z) ≠ 0 := by linarith
        field_simp [hne]
      have habs : u ≤ |u| := le_abs_self u
      linarith
    -- Extract the dual coefficients w_p and a_p for each p ∈ Q
    let wp : { p : W // p ∈ Q } → ℝ := fun p =>
      (3 / 4 : ℝ) * m (AdaptCon.qA p) +
        ∑ v : { v : W // v ∈ R },
          if p.1 ∈ openNbhd H v.1 \ R then
            m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)
          else 0
    let ap : { p : W // p ∈ Q } → ℝ := fun p =>
      m (AdaptCon.qB p) + (1 / 4 : ℝ) * m (AdaptCon.qA p)
    have hwp_nn : ∀ p, 0 ≤ wp p := fun p =>
      add_nonneg (mul_nonneg (by norm_num) (hm_nn _))
        (Finset.sum_nonneg (fun v _ => by
          split_ifs
          · exact add_nonneg (hm_nn _) (mul_nonneg (by norm_num) (hm_nn _))
          · exact le_rfl))
    have hap_nn : ∀ p, 0 ≤ ap p := fun p =>
      add_nonneg (hm_nn _) (mul_nonneg (by norm_num) (hm_nn _))
    -- Choose binary mode μ₀(p) = true (A) iff wp p ≤ 3 * ap p, else false (C)
    let μ₀ : W → Bool := fun p =>
      if hp : p ∈ Q then decide (wp ⟨p, hp⟩ ≤ 3 * ap ⟨p, hp⟩) else true
    obtain ⟨μ, hμ_cov, lam, z, s, hLP⟩ := hCover μ₀
    -- Sum of m_c * (LP(μ) constraint c) ≤ 0
    have hLP_dual_le :
        (∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qB p) * ((∑ v ∈ openNbhd H p.1 ∩ R, z v) + effL H R B μ lam s p.1 - 2)) +
        (∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qA p) * ((3 / 4 : ℝ) * effY H R B μ lam s p.1 +
            (1 / 4 : ℝ) * (effL H R B μ lam s p.1 + ∑ v ∈ openNbhd H p.1 ∩ R, z v) - 1)) +
        (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rB v) * (z v.1 + (∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p) - 2)) +
        (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rA v) * (z v.1 + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p)) - 1)) +
        m AdaptCon.wt * ((∑ i : ι, lam i * ((B i).card : ℝ)) - ∑ v ∈ R, z v) ≤ 0 := by
      have h1 : (∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qB p) * ((∑ v ∈ openNbhd H p.1 ∩ R, z v) + effL H R B μ lam s p.1 - 2)) ≤ 0 :=
        Finset.sum_nonpos (fun p _ =>
          mul_nonpos_of_nonneg_of_nonpos (hm_nn (AdaptCon.qB p)) (by linarith [hLP.qB p.1 p.2]))
      have h2 : (∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qA p) * ((3 / 4 : ℝ) * effY H R B μ lam s p.1 +
            (1 / 4 : ℝ) * (effL H R B μ lam s p.1 + ∑ v ∈ openNbhd H p.1 ∩ R, z v) - 1)) ≤ 0 :=
        Finset.sum_nonpos (fun p _ =>
          mul_nonpos_of_nonneg_of_nonpos (hm_nn (AdaptCon.qA p)) (by linarith [hLP.qA p.1 p.2]))
      have h3 : (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rB v) * (z v.1 + (∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p) - 2)) ≤ 0 :=
        Finset.sum_nonpos (fun v _ =>
          mul_nonpos_of_nonneg_of_nonpos (hm_nn (AdaptCon.rB v)) (by linarith [hLP.rB v.1 v.2]))
      have h4 : (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rA v) * (z v.1 + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p)) - 1)) ≤ 0 :=
        Finset.sum_nonpos (fun v _ =>
          mul_nonpos_of_nonneg_of_nonpos (hm_nn (AdaptCon.rA v)) (by linarith [hLP.rA v.1 v.2]))
      have h5 : m AdaptCon.wt * ((∑ i : ι, lam i * ((B i).card : ℝ)) - ∑ v ∈ R, z v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hm_nn AdaptCon.wt) (by linarith [hLP.wt])
      linarith
    -- Meanwhile, for this exact (lam, z), f (Alam lam) + f (Az z) > v > 0
    have htrue_gt : v < f (Alam lam) + f (Az z) := by
      have hlam_mem : Alam lam ∈ Kset := ⟨lam, ⟨hLP.lam_nonneg, hLP.lam_sum⟩, rfl⟩
      linarith [hK_gt (Alam lam) hlam_mem, hfAz_nn z hLP.z_nonneg hLP.z_supp]
    -- Helper: split sum over J into the 5 AdaptCon constructors
    have hsum_J : ∀ g : J → ℝ,
        ∑ c : J, g c =
          (∑ p : { p : W // p ∈ Q }, g (AdaptCon.qB p)) +
          (∑ p : { p : W // p ∈ Q }, g (AdaptCon.qA p)) +
          (∑ v : { v : W // v ∈ R }, g (AdaptCon.rB v)) +
          (∑ v : { v : W // v ∈ R }, g (AdaptCon.rA v)) +
          g AdaptCon.wt := by
      intro g
      let e : (({ p : W // p ∈ Q } ⊕ { p : W // p ∈ Q }) ⊕
          (({ v : W // v ∈ R } ⊕ { v : W // v ∈ R }) ⊕ Unit)) ≃ J :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl p) => AdaptCon.qB p
            | Sum.inl (Sum.inr p) => AdaptCon.qA p
            | Sum.inr (Sum.inl (Sum.inl v)) => AdaptCon.rB v
            | Sum.inr (Sum.inl (Sum.inr v)) => AdaptCon.rA v
            | Sum.inr (Sum.inr ()) => AdaptCon.wt
          invFun := fun c => match c with
            | AdaptCon.qB p => Sum.inl (Sum.inl p)
            | AdaptCon.qA p => Sum.inl (Sum.inr p)
            | AdaptCon.rB v => Sum.inr (Sum.inl (Sum.inl v))
            | AdaptCon.rA v => Sum.inr (Sum.inl (Sum.inr v))
            | AdaptCon.wt => Sum.inr (Sum.inr ())
          left_inv := by rintro ((p | p) | ((v | v) | ⟨⟩)) <;> rfl
          right_inv := by rintro (p | p | v | v | _) <;> rfl }
      rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk]
      ring
    -- Helper: swap double sum over v ∈ R and p ∈ openNbhd H v \ R
    have hswap : ∀ F : W → ℝ,
        ∑ v : { v : W // v ∈ R },
          (m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)) *
            ∑ p ∈ openNbhd H v.1 \ R, F p =
        ∑ p : { p : W // p ∈ Q },
          (∑ v : { v : W // v ∈ R },
            if p.1 ∈ openNbhd H v.1 \ R then
              m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)
            else 0) * F p.1 := by
      intro F
      have h1 : ∀ v : { v : W // v ∈ R },
          ∑ p ∈ openNbhd H v.1 \ R, F p =
            ∑ p : { p : W // p ∈ Q }, if p.1 ∈ openNbhd H v.1 \ R then F p.1 else 0 := by
        intro v
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp => ⟨p, hQ_of_adj v.1 v.2 p hp⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_univ, true_and]
          exact hp
        · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          exact ⟨p.1, hp, by rfl⟩
        · intro p _; rfl
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> ring
    -- Key pointwise dominance at every p ∈ Q:
    -- wp p * yBar_p + ap p * lBar_p ≤ wp p * effY_p + ap p * effL_p
    have hdom_p : ∀ p : { p : W // p ∈ Q },
        wp p * (∑ i : ι, lam i * yTrue i p.1) + ap p * (∑ i : ι, lam i * lTrue i p.1) ≤
        wp p * effY H R B μ lam s p.1 + ap p * effL H R B μ lam s p.1 := by
      intro p
      have hp_notR : p.1 ∉ R := hp_notR_of_Q p.1 p.2
      have hcov_p := hμ_cov p.1 p.2
      -- Compare the λ-sum part term-by-term and check the s_p shift has ≥ 0 contribution
      have hsum_le :
          ∑ i : ι, lam i * (wp p * yTrue i p.1 + ap p * lTrue i p.1) ≤
          ∑ i : ι, lam i * (wp p * standinY H R (B i) p.1 (μ p.1) +
            ap p * standinL H R (B i) p.1 (μ p.1)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hLP.lam_nonneg i)
        obtain ⟨hy0, hy1, hl2, h3⟩ := htrue_bounds i p.1 hp_notR
        by_cases hpB : p.1 ∈ B i
        · obtain ⟨hy_eq, hl_eq⟩ := htrue_inB i p.1 hp_notR hpB
          have hno : ¬ isOpenFor H R (B i) p.1 := fun h => h.1 hpB
          simp [standinY, standinL, hpB, hno, hy_eq, hl_eq]
        · by_cases hopen : isOpenFor H R (B i) p.1
          · simp only [standinY, standinL, hpB, ↓reduceIte, hopen]
            rcases hcov_p with hM | ⟨hA0, hA⟩ | ⟨hC0, hC⟩
            · rw [hM]
              simp only [AdaptMode.M, AdaptMode.A, AdaptMode.C, Fin.reduceEq, ↓reduceIte]
              nlinarith [hwp_nn p, hap_nn p]
            · rw [hA]
              simp only [AdaptMode.A, AdaptMode.C, Fin.reduceEq, ↓reduceIte]
              have hle : wp p ≤ 3 * ap p := by
                simp only [μ₀, p.2, ↓reduceDIte, decide_eq_true_eq] at hA0
                exact hA0
              linarith [extreme_point_bound_modeA (hwp_nn p) hle hl2 h3]
            · rw [hC]
              simp only [AdaptMode.A, AdaptMode.C, Fin.reduceEq, ↓reduceIte]
              have hle : 3 * ap p ≤ wp p := by
                simp only [μ₀, p.2, ↓reduceDIte, decide_eq_false_iff_not] at hC0
                linarith
              linarith [extreme_point_bound_modeC (hap_nn p) hle hy1 h3]
          · have hy_eq := htrue_notOpen i p.1 hp_notR hopen
            simp only [standinY, standinL, hpB, hopen, ↓reduceIte, hy_eq, mul_zero, zero_add]
            nlinarith [hap_nn p]
      have hs_nn : 0 ≤
          wp p * (if μ p.1 = AdaptMode.A then -(1 / 3 : ℝ) * s p.1
            else if μ p.1 = AdaptMode.C then (1 / 3 : ℝ) * s p.1 else 0) +
          ap p * (if μ p.1 = AdaptMode.A then s p.1
            else if μ p.1 = AdaptMode.C then -s p.1 else 0) := by
        rcases hcov_p with hM | ⟨hA0, hA⟩ | ⟨hC0, hC⟩
        · rw [hM]
          simp [AdaptMode.M, AdaptMode.A, AdaptMode.C]
        · rw [hA]
          simp only [AdaptMode.A, ↓reduceIte]
          have hle : wp p ≤ 3 * ap p := by
            simp only [μ₀, p.2, ↓reduceDIte, decide_eq_true_eq] at hA0
            exact hA0
          nlinarith [hLP.s_nonneg p.1]
        · rw [hC]
          simp only [AdaptMode.C, AdaptMode.A, Fin.reduceEq, ↓reduceIte]
          have hle : 3 * ap p ≤ wp p := by
            simp only [μ₀, p.2, ↓reduceDIte, decide_eq_false_iff_not] at hC0
            linarith
          nlinarith [hLP.s_nonneg p.1]
      have hlhs : wp p * (∑ i : ι, lam i * yTrue i p.1) + ap p * (∑ i : ι, lam i * lTrue i p.1) =
          ∑ i : ι, lam i * (wp p * yTrue i p.1 + ap p * lTrue i p.1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hrhs : wp p * effY H R B μ lam s p.1 + ap p * effL H R B μ lam s p.1 =
          (∑ i : ι, lam i * (wp p * standinY H R (B i) p.1 (μ p.1) +
            ap p * standinL H R (B i) p.1 (μ p.1))) +
          (wp p * (if μ p.1 = AdaptMode.A then -(1 / 3 : ℝ) * s p.1
            else if μ p.1 = AdaptMode.C then (1 / 3 : ℝ) * s p.1 else 0) +
          ap p * (if μ p.1 = AdaptMode.A then s p.1
            else if μ p.1 = AdaptMode.C then -s p.1 else 0)) := by
        have hcomb :
            wp p * (∑ i : ι, lam i * standinY H R (B i) p.1 (μ p.1)) +
            ap p * (∑ i : ι, lam i * standinL H R (B i) p.1 (μ p.1)) =
            ∑ i : ι, lam i * (wp p * standinY H R (B i) p.1 (μ p.1) +
              ap p * standinL H R (B i) p.1 (μ p.1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        dsimp only [effY, effL]
        rw [mul_add, mul_add]
        linarith [hcomb]
      linarith
    -- Compute difference: (LP(μ) dual sum) - (f (Alam lam) + f (Az z))
    -- equals ∑ p : Q, (wp p * effY_p + ap p * effL_p) - (wp p * yBar_p + ap p * lBar_p) ≥ 0
    have hdiff_eq :
        ((∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qB p) * ((∑ v ∈ openNbhd H p.1 ∩ R, z v) + effL H R B μ lam s p.1 - 2)) +
        (∑ p : { p : W // p ∈ Q },
          m (AdaptCon.qA p) * ((3 / 4 : ℝ) * effY H R B μ lam s p.1 +
            (1 / 4 : ℝ) * (effL H R B μ lam s p.1 + ∑ v ∈ openNbhd H p.1 ∩ R, z v) - 1)) +
        (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rB v) * (z v.1 + (∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p) - 2)) +
        (∑ v : { v : W // v ∈ R },
          m (AdaptCon.rA v) * (z v.1 + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v.1 ∩ R, z u) +
            (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p)) - 1)) +
        m AdaptCon.wt * ((∑ i : ι, lam i * ((B i).card : ℝ)) - ∑ v ∈ R, z v)) -
        (f (Alam lam) + f (Az z)) =
        ∑ p : { p : W // p ∈ Q },
          ((wp p * effY H R B μ lam s p.1 + ap p * effL H R B μ lam s p.1) -
           (wp p * (∑ i : ι, lam i * yTrue i p.1) + ap p * (∑ i : ι, lam i * lTrue i p.1))) := by
      have hsum_f : f (Alam lam) + f (Az z) = ∑ c : J, (m c * Alam lam c + m c * Az z c) := by
        rw [hf_eval (Alam lam), hf_eval (Az z), ← Finset.sum_add_distrib]
      rw [hsum_f, hsum_J (fun c => m c * Alam lam c + m c * Az z c)]
      have hswap_eff := hswap (fun p => effY H R B μ lam s p)
      have hswap_true := hswap (fun p => ∑ i : ι, lam i * yTrue i p)
      have hR_diff :
          ((∑ v : { v : W // v ∈ R },
              m (AdaptCon.rB v) * (z v.1 + (∑ u ∈ openNbhd H v.1 ∩ R, z u) +
                (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p) - 2)) +
           (∑ v : { v : W // v ∈ R },
              m (AdaptCon.rA v) * (z v.1 + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v.1 ∩ R, z u) +
                (∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p)) - 1))) -
          ((∑ v : { v : W // v ∈ R },
              (m (AdaptCon.rB v) * Alam lam (AdaptCon.rB v) +
                m (AdaptCon.rB v) * Az z (AdaptCon.rB v))) +
           (∑ v : { v : W // v ∈ R },
              (m (AdaptCon.rA v) * Alam lam (AdaptCon.rA v) +
                m (AdaptCon.rA v) * Az z (AdaptCon.rA v)))) =
          (∑ v : { v : W // v ∈ R },
            (m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)) *
              ∑ p ∈ openNbhd H v.1 \ R, effY H R B μ lam s p) -
          (∑ v : { v : W // v ∈ R },
            (m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)) *
              ∑ p ∈ openNbhd H v.1 \ R, ∑ i : ι, lam i * yTrue i p) := by
        simp only [Alam, Az]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro v _; ring
      have hQ_diff :
          ((∑ p : { p : W // p ∈ Q },
              m (AdaptCon.qB p) * ((∑ v ∈ openNbhd H p.1 ∩ R, z v) + effL H R B μ lam s p.1 - 2)) +
           (∑ p : { p : W // p ∈ Q },
              m (AdaptCon.qA p) * ((3 / 4 : ℝ) * effY H R B μ lam s p.1 +
                (1 / 4 : ℝ) * (effL H R B μ lam s p.1 + ∑ v ∈ openNbhd H p.1 ∩ R, z v) - 1))) -
          ((∑ p : { p : W // p ∈ Q },
              (m (AdaptCon.qB p) * Alam lam (AdaptCon.qB p) +
                m (AdaptCon.qB p) * Az z (AdaptCon.qB p))) +
           (∑ p : { p : W // p ∈ Q },
              (m (AdaptCon.qA p) * Alam lam (AdaptCon.qA p) +
                m (AdaptCon.qA p) * Az z (AdaptCon.qA p)))) =
          ∑ p : { p : W // p ∈ Q },
            ((3 / 4 : ℝ) * m (AdaptCon.qA p) * effY H R B μ lam s p.1 +
              ap p * effL H R B μ lam s p.1 -
             ((3 / 4 : ℝ) * m (AdaptCon.qA p) * (∑ i : ι, lam i * yTrue i p.1) +
              ap p * (∑ i : ι, lam i * lTrue i p.1))) := by
        simp only [Alam, Az, ap]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _; ring
      have hwt_eq :
          m AdaptCon.wt * ((∑ i : ι, lam i * ((B i).card : ℝ)) - ∑ v ∈ R, z v) =
          m AdaptCon.wt * Alam lam AdaptCon.wt + m AdaptCon.wt * Az z AdaptCon.wt := by
        simp only [Alam, Az]; ring
      have hcombine :
          (∑ p : { p : W // p ∈ Q },
            ((3 / 4 : ℝ) * m (AdaptCon.qA p) * effY H R B μ lam s p.1 +
              ap p * effL H R B μ lam s p.1 -
             ((3 / 4 : ℝ) * m (AdaptCon.qA p) * (∑ i : ι, lam i * yTrue i p.1) +
              ap p * (∑ i : ι, lam i * lTrue i p.1)))) +
          ((∑ p : { p : W // p ∈ Q },
            (∑ v : { v : W // v ∈ R },
              if p.1 ∈ openNbhd H v.1 \ R then
                m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)
              else 0) * effY H R B μ lam s p.1) -
           (∑ p : { p : W // p ∈ Q },
            (∑ v : { v : W // v ∈ R },
              if p.1 ∈ openNbhd H v.1 \ R then
                m (AdaptCon.rB v) + (1 / 4 : ℝ) * m (AdaptCon.rA v)
              else 0) * (∑ i : ι, lam i * yTrue i p.1))) =
          ∑ p : { p : W // p ∈ Q },
            ((wp p * effY H R B μ lam s p.1 + ap p * effL H R B μ lam s p.1) -
             (wp p * (∑ i : ι, lam i * yTrue i p.1) + ap p * (∑ i : ι, lam i * lTrue i p.1))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [wp]
        ring
      linarith
    have hdiff_nn : 0 ≤ ∑ p : { p : W // p ∈ Q },
        ((wp p * effY H R B μ lam s p.1 + ap p * effL H R B μ lam s p.1) -
         (wp p * (∑ i : ι, lam i * yTrue i p.1) + ap p * (∑ i : ι, lam i * lTrue i p.1))) :=
      Finset.sum_nonneg (fun p _ => by linarith [hdom_p p])
    linarith
  -- Extract feasible (lam, z) for the true system and assemble y ∈ Y(H, T)
  obtain ⟨lam, z, hlam_nn, hlam_sum, hz_nn, hz_supp, hcon⟩ := hexists_true
  let y : W → ℝ := fun v =>
    if hv : v ∈ R then z v else ∑ i : ι, lam i * yB i ⟨v, hv⟩
  have hy_in : ∀ v, v ∈ R → y v = z v := fun v hv => by simp [y, hv]
  have hy_out : ∀ q, (hq : q ∉ R) → y q = ∑ i : ι, lam i * yB i ⟨q, hq⟩ := fun q hq => by
    simp [y, hq]
  have hsum_nbhd_K : ∀ (p : OutsideVert R) (f : OutsideVert R → ℝ),
      ∑ u ∈ openNbhd K p, f u =
        ∑ q ∈ openNbhd H p.1 \ R, if hq : q ∈ R then 0 else f ⟨q, hq⟩ := by
    intro p f
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_sdiff, mem_openNbhd]
      exact ⟨(mem_openNbhd (G := K)).mp hu, u.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro q hq
      rw [mem_sdiff, mem_openNbhd] at hq
      exact ⟨⟨q, hq.2⟩, mem_openNbhd.mpr hq.1, rfl⟩
    · intro u _; simp [u.2]
  have hnbhd_split : ∀ u : W,
      ∑ v ∈ openNbhd H u, y v =
        (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
    intro u
    calc ∑ v ∈ openNbhd H u, y v
        = ∑ v ∈ (openNbhd H u \ R) ∪ (openNbhd H u ∩ R), y v := by rw [sdiff_union_inter]
      _ = (∑ p ∈ openNbhd H u \ R, y p) + (∑ v ∈ openNbhd H u ∩ R, y v) :=
            Finset.sum_union (disjoint_sdiff_inter (openNbhd H u) R)
      _ = (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
            rw [add_comm]; congr 1
            exact Finset.sum_congr rfl (fun v hv => hy_in v (mem_inter.mp hv).2)
  have hout_eq_K : ∀ (u : W) (hu : u ∉ R),
      ∑ p ∈ openNbhd H u \ R, y p = ∑ i : ι, lam i * ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q := by
    intro u hu
    calc ∑ p ∈ openNbhd H u \ R, y p
        = ∑ p ∈ openNbhd H u \ R, if hp : p ∈ R then 0 else ∑ i : ι, lam i * yB i ⟨p, hp⟩ := by
            apply Finset.sum_congr rfl
            intro p hp
            have hpR : p ∉ R := (mem_sdiff.mp hp).2
            simp [y, hpR]
      _ = ∑ q ∈ openNbhd K ⟨u, hu⟩, ∑ i : ι, lam i * yB i q :=
            (hsum_nbhd_K ⟨u, hu⟩ (fun q => ∑ i : ι, lam i * yB i q)).symm
      _ = ∑ i : ι, ∑ q ∈ openNbhd K ⟨u, hu⟩, lam i * yB i q := Finset.sum_comm
      _ = ∑ i : ι, lam i * ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q := by
            apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
  refine ⟨y, ?_, ?_⟩
  · refine { nonneg := ?_, supp := ?_, condA := ?_, condB := ?_ }
    · intro v
      by_cases hv : v ∈ R
      · rw [hy_in v hv]; exact hz_nn v
      · rw [hy_out v hv]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hlam_nn i) ((hyB_feas i).nonneg _))
    · intro v hvT
      by_cases hv : v ∈ R
      · rw [hy_in v hv]
        exact hz_supp v (fun h => hvT (mem_inter.mp h).1)
      · rw [hy_out v hv]
        apply Finset.sum_eq_zero
        intro i _
        have hnotSB : (⟨v, hv⟩ : OutsideVert R) ∉ SB i := by simp [SB, hvT]
        rw [(hyB_feas i).supp _ hnotSB, mul_zero]
    · intro u
      rw [hnbhd_split u]
      by_cases hu : u ∈ R
      · rw [hy_in u hu]
        have hsum_out : ∑ p ∈ openNbhd H u \ R, y p =
            ∑ p ∈ openNbhd H u \ R, ∑ i : ι, lam i * yTrue i p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hpR : p ∉ R := (mem_sdiff.mp hp).2
          simp [y, yTrue, hpR]
        rw [hsum_out]
        have hc := hcon (AdaptCon.rA ⟨u, hu⟩)
        dsimp only [Alam, Az] at hc
        linarith
      · by_cases huQ : u ∈ Q
        · have hy_eq : y u = ∑ i : ι, lam i * yTrue i u := by simp [y, yTrue, hu]
          have hl_eq : y u + ∑ p ∈ openNbhd H u \ R, y p = ∑ i : ι, lam i * lTrue i u := by
            rw [hy_out u hu, hout_eq_K u hu, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp only [lTrue, hu, ↓reduceDIte]
            ring
          have hc := hcon (AdaptCon.qA ⟨u, huQ⟩)
          dsimp only [Alam, Az] at hc
          linarith
        · -- u ∉ R and u ∉ Q => openNbhd H u ∩ R = ∅
          have hNR : openNbhd H u ∩ R = ∅ := by
            ext v
            simp only [mem_inter, mem_openNbhd, notMem_empty, iff_false, not_and]
            intro hadj hvR
            apply huQ
            dsimp only [Q, outsideNbhds]
            rw [mem_sdiff]
            exact ⟨mem_biUnion.mpr ⟨v, hvR, mem_openNbhd.mpr ((H.adj_comm _ _).mp hadj)⟩, hu⟩
          rw [hNR, Finset.sum_empty, zero_add, hy_out u hu, hout_eq_K u hu]
          calc (∑ i : ι, lam i * yB i ⟨u, hu⟩) +
                (1 / 4 : ℝ) * ∑ i : ι, lam i * ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q
              = ∑ i : ι, lam i * (yB i ⟨u, hu⟩ + (1 / 4 : ℝ) * ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro i _; ring
            _ ≤ ∑ i : ι, lam i * 1 := by
                  apply Finset.sum_le_sum
                  intro i _
                  exact mul_le_mul_of_nonneg_left ((hyB_feas i).condA ⟨u, hu⟩) (hlam_nn i)
            _ = 1 := by simp [hlam_sum]
    · intro u
      rw [hnbhd_split u]
      by_cases hu : u ∈ R
      · rw [hy_in u hu]
        have hsum_out : ∑ p ∈ openNbhd H u \ R, y p =
            ∑ p ∈ openNbhd H u \ R, ∑ i : ι, lam i * yTrue i p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hpR : p ∉ R := (mem_sdiff.mp hp).2
          simp [y, yTrue, hpR]
        rw [hsum_out]
        have hc := hcon (AdaptCon.rB ⟨u, hu⟩)
        dsimp only [Alam, Az] at hc
        linarith
      · by_cases huQ : u ∈ Q
        · have hl_eq : y u + ∑ p ∈ openNbhd H u \ R, y p = ∑ i : ι, lam i * lTrue i u := by
            rw [hy_out u hu, hout_eq_K u hu, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp only [lTrue, hu, ↓reduceDIte]
            ring
          have hc := hcon (AdaptCon.qB ⟨u, huQ⟩)
          dsimp only [Alam, Az] at hc
          linarith
        · have hNR : openNbhd H u ∩ R = ∅ := by
            ext v
            simp only [mem_inter, mem_openNbhd, notMem_empty, iff_false, not_and]
            intro hadj hvR
            apply huQ
            dsimp only [Q, outsideNbhds]
            rw [mem_sdiff]
            exact ⟨mem_biUnion.mpr ⟨v, hvR, mem_openNbhd.mpr ((H.adj_comm _ _).mp hadj)⟩, hu⟩
          rw [hNR, Finset.sum_empty, zero_add, hy_out u hu, hout_eq_K u hu]
          calc (∑ i : ι, lam i * yB i ⟨u, hu⟩) +
                ∑ i : ι, lam i * ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q
              = ∑ i : ι, lam i * (yB i ⟨u, hu⟩ + ∑ q ∈ openNbhd K ⟨u, hu⟩, yB i q) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro i _; ring
            _ ≤ ∑ i : ι, lam i * 2 := by
                  apply Finset.sum_le_sum
                  intro i _
                  exact mul_le_mul_of_nonneg_left ((hyB_feas i).condB ⟨u, hu⟩) (hlam_nn i)
            _ = 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
  · -- Total weight: ∑ v, y v ≥ domNumTarget H T
    have hsplit_all :
        ∑ v : W, y v = (∑ v ∈ R, z v) + ∑ u : OutsideVert R, ∑ i : ι, lam i * yB i u := by
      have h1_part : ∑ v : W, y v = (∑ v ∈ R, y v) + (∑ v ∈ Finset.univ \ R, y v) := by
        rw [← Finset.sum_union disjoint_sdiff]
        congr 1; ext v; simp
      rw [h1_part]
      congr 1
      · exact Finset.sum_congr rfl (fun v hv => hy_in v hv)
      · symm
        refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u _; exact mem_sdiff.mpr ⟨mem_univ _, u.2⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩
        · intro u _; exact (hy_out u.1 u.2).symm
    rw [hsplit_all, Finset.sum_comm]
    have hK_exp :
        ∑ i : ι, lam i * ((domNumTarget H T : ℝ) - ((B i).card : ℝ)) ≤
          ∑ i : ι, ∑ u : OutsideVert R, lam i * yB i u := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hlam_nn i)
      have hnat : (domNumTarget H T : ℝ) ≤ (domNumTarget K (SB i) : ℝ) + ((B i).card : ℝ) := by
        exact_mod_cast hgamma_sub i
      linarith [hyB_mass i]
    have hexp_eval :
        ∑ i : ι, lam i * ((domNumTarget H T : ℝ) - ((B i).card : ℝ)) =
          (domNumTarget H T : ℝ) - ∑ i : ι, lam i * ((B i).card : ℝ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
    have hwt := hcon AdaptCon.wt
    dsimp only [Alam, Az] at hwt
    linarith

end BHK2
