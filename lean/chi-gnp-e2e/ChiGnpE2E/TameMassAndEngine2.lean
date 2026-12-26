module

public import ChiGnpE2E.OverlapLandscape
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic

/-!
# Tame-Profile Mass Equivalence, Zero-Stirling Step Bound, and Engine 2 Asymptotic Closure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 5A of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Exact Engine 2 Light-Table Switching Degrees & Finite Exponential-Tilt Bound:**
   - Exact forward switching lower bound `light_forwardSwitchDeg_ge`,
   - Exact backward switching upper bound `light_backwardSwitchDeg_le` (bridged to `Q0`) and crude
     bound `light_backwardSwitchDeg_le_crude`,
   - Exact large-`N₂` permutation tail `light_large_N2_perm_prob_le`,
   - Complete finite Engine 2 exponential-tilt theorem `engine2_perm_exp_tilt_bound` on
     `Equiv.Perm (Fin n)` and `engine2_profile_exp_tilt_bound` on `mapsWithProfile b`.
2. **Sharp Gaussian-Integral `tiltedZ` Lower Bound, `L²`-Budget MGF, & Tame-Profile Mass:**
   - Sharp two-sided Gaussian-integral lower bound for `tiltedZ`,
   - Quadratic-exponential MGF bound for `tiltedPMF` yielding `e^{-0.12 k}` `L²`-budget tail,
   - Finite tame-profile mass equivalence in `G(n, M)` via log-concave hypergeometric tangent
     sandwich + `TiltedLocalCLT`.
3. **First-Moment Threshold Location, Zero-Stirling Step Lower Bound, & Engine 2 Asymptotics:**
   - Exact bijective double-counting step lower bound `gnm_step_tame_lower_bound`,
   - Asymptotic Engine 2 closure on `n^{-0.15} ≤ p(n) ≤ (2 - ε) / log n`:
     uniform Region I bound `gnmSecondMomentRegion ... (isRegionI 3) ≤ 1 + o(1)` and heterogeneous
     residual light-table bound for Region III.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Exact Engine 2 Light-Table Switching Degrees & Finite Exponential-Tilt Bound -/

/-- Under `∀ i j, overlapMatrix σ τ i j ≤ 2`, `overlapBadEdges σ τ` equals the exact number of
2-cells `{(i, j) | overlapMatrix σ τ i j = 2}`. -/
private lemma light_overlapBadEdges_eq_card_twoCells {n k : ℕ} (σ τ : Fin n → Fin k)
    (hle2 : ∀ i j : Fin k, overlapMatrix σ τ i j ≤ 2) :
    overlapBadEdges σ τ
      = ((Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p => overlapMatrix σ τ p.1 p.2 = 2)).card := by
  unfold overlapBadEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := hle2 i j
  interval_cases (overlapMatrix σ τ i j) <;> simp

/-- Under `∀ i j, overlapMatrix σ τ i j ≤ 2`, the number of vertices lying in 2-cells equals
`2 * overlapBadEdges σ τ`. -/
private lemma card_twoCell_vertices_eq {n k : ℕ} (σ τ : Fin n → Fin k)
    (hle2 : ∀ i j : Fin k, overlapMatrix σ τ i j ≤ 2) :
    (Finset.univ.filter (fun v : Fin n => overlapMatrix σ τ (σ v) (τ v) = 2)).card
      = 2 * overlapBadEdges σ τ := by
  rw [light_overlapBadEdges_eq_card_twoCells σ τ hle2]
  set twoCells := (Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p => overlapMatrix σ τ p.1 p.2 = 2)
  have hbi :
      Finset.univ.filter (fun v : Fin n => overlapMatrix σ τ (σ v) (τ v) = 2)
        = twoCells.biUnion (fun p => Finset.univ.filter (fun v : Fin n => σ v = p.1 ∧ τ v = p.2)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, twoCells]
    constructor
    · intro hv; exact ⟨(σ v, τ v), hv, rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl, rfl⟩; exact hij
  rw [hbi, Finset.card_biUnion]
  · have hconst : ∀ p ∈ twoCells,
        (Finset.univ.filter (fun v : Fin n => σ v = p.1 ∧ τ v = p.2)).card = 2 := fun p hp =>
      (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hne (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))

/-- Exact cell-count formula for `overlapMatrix` after a single transposition `π * Equiv.swap u v`
when `σ u ≠ σ v` and `τ (π u) ≠ τ (π v)`. -/
private lemma overlapMatrix_swap_apply {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) {u v : Fin n}
    (hi : σ u ≠ σ v) (hj : τ (π u) ≠ τ (π v)) (i j : Fin k) :
    let i₁ := σ u; let j₁ := τ (π u)
    let i₂ := σ v; let j₂ := τ (π v)
    let M := overlapMatrix σ (fun w => τ (π w))
    overlapMatrix σ (fun w => τ ((π * Equiv.swap u v) w)) i j
      = if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then M i j - 1
        else if (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then M i j + 1
        else M i j := by
  intro i₁ j₁ i₂ j₂ M
  have huv : u ≠ v := fun h => hi (congrArg σ h)
  set S := Finset.univ.filter (fun w : Fin n => σ w = i ∧ τ (π w) = j)
  set S' := Finset.univ.filter (fun w : Fin n => σ w = i ∧ τ ((π * Equiv.swap u v) w) = j)
  change S'.card = _
  have hu_swap : (π * Equiv.swap u v) u = π v := by simp [Equiv.Perm.mul_apply]
  have hv_swap : (π * Equiv.swap u v) v = π u := by simp [Equiv.Perm.mul_apply]
  have hother : ∀ w : Fin n, w ≠ u → w ≠ v → (π * Equiv.swap u v) w = π w := fun w h1 h2 => by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases h11 : i = i₁ ∧ j = j₁
  · rcases h11 with ⟨rfl, rfl⟩
    simp only [true_and, true_or, ↓reduceIte]
    have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    have hEq : S' = S.erase u := by
      ext w
      simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [i₁, j₁]
      by_cases hwu : w = u
      · subst hwu; simp [hu_swap, hj.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [hv_swap, hi.symm]
        · simp [hwu, hother w hwu hwv]
    rw [hEq, Finset.card_erase_of_mem hmem]; rfl
  · by_cases h22 : i = i₂ ∧ j = j₂
    · rcases h22 with ⟨rfl, rfl⟩
      simp only [true_and, or_true, ↓reduceIte]
      have hmem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
      have hEq : S' = S.erase v := by
        ext w
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [i₂, j₂]
        by_cases hwv : w = v
        · subst hwv; simp [hv_swap, hj]
        · by_cases hwu : w = u
          · subst hwu; simp [hu_swap, hi]
          · simp [hwv, hother w hwu hwv]
      rw [hEq, Finset.card_erase_of_mem hmem]; rfl
    · simp only [h11, h22, or_self, ↓reduceIte]
      by_cases h12 : i = i₁ ∧ j = j₂
      · rcases h12 with ⟨rfl, rfl⟩
        simp only [true_and, true_or, ↓reduceIte]
        have hnot : u ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          dsimp only [i₁, j₂]; intro _; exact hj
        have hEq : S' = insert u S := by
          ext w
          simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [i₁, j₂]
          by_cases hwu : w = u
          · subst hwu; simp [hu_swap]
          · by_cases hwv : w = v
            · subst hwv; simp [hv_swap, hi.symm, huv.symm]
            · simp [hwu, hother w hwu hwv]
        rw [hEq, Finset.card_insert_of_notMem hnot]; rfl
      · by_cases h21 : i = i₂ ∧ j = j₁
        · rcases h21 with ⟨rfl, rfl⟩
          simp only [true_and, or_true, ↓reduceIte]
          have hnot : v ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            dsimp only [i₂, j₁]; intro _; exact hj.symm
          have hEq : S' = insert v S := by
            ext w
            simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [i₂, j₁]
            by_cases hwv : w = v
            · subst hwv; simp [hv_swap]
            · by_cases hwu : w = u
              · subst hwu; simp [hu_swap, hi, huv]
              · simp [hwv, hother w hwu hwv]
          rw [hEq, Finset.card_insert_of_notMem hnot]; rfl
        · simp only [h12, h21, or_self, ↓reduceIte]
          have hEq : S' = S := by
            ext w
            simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwu : w = u
            · subst hwu
              simp only [hu_swap]
              constructor
              · rintro ⟨h1, h2⟩; exact False.elim (h12 ⟨h1.symm, h2.symm⟩)
              · rintro ⟨h1, h2⟩; exact False.elim (h11 ⟨h1.symm, h2.symm⟩)
            · by_cases hwv : w = v
              · subst hwv
                simp only [hv_swap]
                constructor
                · rintro ⟨h1, h2⟩; exact False.elim (h21 ⟨h1.symm, h2.symm⟩)
                · rintro ⟨h1, h2⟩; exact False.elim (h22 ⟨h1.symm, h2.symm⟩)
              · simp [hother w hwu hwv]
          rw [hEq]; rfl

/-- If `σ u = σ v` or `τ (π u) = τ (π v)`, then `π * Equiv.swap u v` preserves `overlapMatrix`
identically! -/
private lemma overlapMatrix_swap_same_row_or_col {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n)
    (h : σ u = σ v ∨ τ (π u) = τ (π v)) (i j : Fin k) :
    overlapMatrix σ (fun w => τ ((π * Equiv.swap u v) w)) i j
      = overlapMatrix σ (fun w => τ (π w)) i j := by
  unfold overlapMatrix
  rcases h with hσ | hτ
  · refine Finset.card_bij (fun w _ => Equiv.swap u v w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, ?_⟩
      · by_cases hwu : w = u
        · subst hwu; simp [← hσ, hw.1]
        · by_cases hwv : w = v
          · subst hwv; simp [hσ, hw.1]
          · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hw.1]
      · simpa [Equiv.Perm.mul_apply] using hw.2
    · intro w₁ _ w₂ _ heq; exact (Equiv.swap u v).injective heq
    · intro w hw
      refine ⟨Equiv.swap u v w, ?_, Equiv.swap_apply_self u v w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, ?_⟩
      · by_cases hwu : w = u
        · subst hwu; simp [← hσ, hw.1]
        · by_cases hwv : w = v
          · subst hwv; simp [hσ, hw.1]
          · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hw.1]
      · simpa [Equiv.Perm.mul_apply] using hw.2
  · congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    by_cases hwu : w = u
    · subst hwu; simp [Equiv.Perm.mul_apply, hτ]
    · by_cases hwv : w = v
      · subst hwv; simp [Equiv.Perm.mul_apply, hτ]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- **Exact Light-Table Forward Switching Degree Lower Bound (Paper 13 §4 Step 3):**
If every color class of `σ` and `τ` has size `≤ s_max` and `π` is a light permutation
(`∀ i j, M(π)_{ij} ≤ 2`) with `m = overlapBadEdges σ (τ ∘ π)`, then
`2 * m * (n - 2 * m - 2 * s_max^2) ≤ forwardSwitchDeg σ τ π` (in `ℝ`). -/
theorem light_forwardSwitchDeg_ge {n k s_max : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max)
    (hle2 : ∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2) :
    let m := overlapBadEdges σ (fun w => τ (π w))
    2 * (m : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2)
      ≤ (forwardSwitchDeg σ τ π : ℝ) := by
  intro m
  set M := overlapMatrix σ (fun w => τ (π w))
  set U := Finset.univ.filter (fun u : Fin n => M (σ u) (τ (π u)) = 2)
  have hU_card : U.card = 2 * m := card_twoCell_vertices_eq σ (fun w => τ (π w)) hle2
  -- For each `u ∈ U`, define the good partner set `G u`.
  let G : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter (fun v : Fin n =>
      M (σ v) (τ (π v)) = 1 ∧ M (σ u) (τ (π v)) = 0 ∧ M (σ v) (τ (π u)) = 0)
  -- Every pair `(u, v)` with `u ∈ U` and `v ∈ G u` gives a valid `LightSwitch`.
  have hvalid : ∀ u ∈ U, ∀ v ∈ G u, LightSwitch σ τ π (π * Equiv.swap u v) := by
    intro u hu v hv
    have hu2 : M (σ u) (τ (π u)) = 2 := (Finset.mem_filter.mp hu).2
    obtain ⟨hv1, huv0, hvu0⟩ := (Finset.mem_filter.mp hv).2
    have hi : σ u ≠ σ v := by
      intro h; rw [h] at huv0; omega
    have hj : τ (π u) ≠ τ (π v) := by
      intro h; rw [← h] at huv0; omega
    have hM' := overlapMatrix_swap_apply σ τ π hi hj
    have hle2' : ∀ i j : Fin k, overlapMatrix σ (fun w => τ ((π * Equiv.swap u v) w)) i j ≤ 2 := by
      intro i j
      rw [hM' i j]
      split_ifs with h1 h2
      · exact le_trans (Nat.sub_le _ _) (hle2 i j)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [M] at huv0; omega
        · dsimp only [M] at hvu0; omega
      · exact hle2 i j
    refine ⟨hle2, hle2', u, v, rfl, ?_⟩
    rw [light_overlapBadEdges_eq_card_twoCells σ (fun w => τ (π w)) hle2,
        light_overlapBadEdges_eq_card_twoCells σ (fun w => τ ((π * Equiv.swap u v) w)) hle2']
    set T := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => M p.1 p.2 = 2)
    set T' := (Finset.univ : Finset (Fin k × Fin k)).filter
      (fun p => overlapMatrix σ (fun w => τ ((π * Equiv.swap u v) w)) p.1 p.2 = 2)
    have hmem : (σ u, τ (π u)) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩
    have hEq : T' = T.erase (σ u, τ (π u)) := by
      ext ⟨i, j⟩
      simp only [T', T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hM' i j]
      by_cases h11 : i = σ u ∧ j = τ (π u)
      · rcases h11 with ⟨rfl, rfl⟩
        simp only [true_and, true_or, ↓reduceIte]
        have hu2' : overlapMatrix σ (fun w => τ (π w)) (σ u) (τ (π u)) = 2 := hu2
        rw [hu2']; simp
      · by_cases h22 : i = σ v ∧ j = τ (π v)
        · rcases h22 with ⟨rfl, rfl⟩
          simp only [true_and, or_true, ↓reduceIte]
          have hv1' : overlapMatrix σ (fun w => τ (π w)) (σ v) (τ (π v)) = 1 := hv1
          rw [hv1']
          have hne : (σ v, τ (π v)) ≠ (σ u, τ (π u)) := fun h => hi (Prod.mk.inj h).1.symm
          simp [hne, M, hv1']
        · simp only [h11, h22, or_self, ↓reduceIte]
          by_cases h12 : i = σ u ∧ j = τ (π v)
          · rcases h12 with ⟨rfl, rfl⟩
            simp only [true_and, true_or, ↓reduceIte]
            have huv0' : overlapMatrix σ (fun w => τ (π w)) (σ u) (τ (π v)) = 0 := huv0
            rw [huv0']
            have hne : (σ u, τ (π v)) ≠ (σ u, τ (π u)) := fun h => hj (Prod.mk.inj h).2.symm
            simp [hne, M, huv0']
          · by_cases h21 : i = σ v ∧ j = τ (π u)
            · rcases h21 with ⟨rfl, rfl⟩
              simp only [true_and, or_true, ↓reduceIte]
              have hvu0' : overlapMatrix σ (fun w => τ (π w)) (σ v) (τ (π u)) = 0 := hvu0
              rw [hvu0']
              have hne : (σ v, τ (π u)) ≠ (σ u, τ (π u)) := fun h => hi (Prod.mk.inj h).1.symm
              simp [hne, M, hvu0']
            · simp only [h12, h21, or_self, ↓reduceIte]
              have hne : (i, j) ≠ (σ u, τ (π u)) := fun h => h11 (Prod.mk.inj h)
              simp [hne, M]
    rw [hEq, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨(σ u, τ (π u)), hmem⟩
    omega
  -- The map `⟨u, v⟩ ↦ π * Equiv.swap u v` is injective on `U.sigma G`!
  have hinj : Set.InjOn (fun p : Σ _ : Fin n, Fin n => π * Equiv.swap p.1 p.2)
      ((U.sigma G : Finset (Σ _ : Fin n, Fin n)) : Set (Σ _ : Fin n, Fin n)) := by
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    have h1' := Finset.mem_sigma.mp h1
    have h2' := Finset.mem_sigma.mp h2
    have hsw : Equiv.swap u₁ v₁ = Equiv.swap u₂ v₂ := mul_left_cancel heq
    have hu1_2 : M (σ u₁) (τ (π u₁)) = 2 := (Finset.mem_filter.mp h1'.1).2
    have hv1_1 : M (σ v₁) (τ (π v₁)) = 1 := (Finset.mem_filter.mp h1'.2).2.1
    have hu2_2 : M (σ u₂) (τ (π u₂)) = 2 := (Finset.mem_filter.mp h2'.1).2
    have hv2_1 : M (σ v₂) (τ (π v₂)) = 1 := (Finset.mem_filter.mp h2'.2).2.1
    have hne1 : u₁ ≠ v₁ := fun h => by rw [h] at hu1_2; omega
    have hu1_img := congrFun (congrArg DFunLike.coe hsw) u₁
    rw [Equiv.swap_apply_left] at hu1_img
    have hv1_eq : v₁ = u₂ ∨ v₁ = v₂ := by
      by_cases h1a : u₁ = u₂
      · rw [h1a, Equiv.swap_apply_left] at hu1_img; right; exact hu1_img
      · by_cases h1b : u₁ = v₂
        · rw [h1b] at hu1_2; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b] at hu1_img
          exact False.elim (hne1 hu1_img.symm)
    have hv1_eq_v2 : v₁ = v₂ := by
      rcases hv1_eq with h | h
      · rw [h] at hv1_1; omega
      · exact h
    have hv1_img := congrFun (congrArg DFunLike.coe hsw) v₁
    rw [Equiv.swap_apply_right, hv1_eq_v2, Equiv.swap_apply_right] at hv1_img
    subst hv1_eq_v2; subst hv1_img; rfl
  have hmaps : Set.MapsTo (fun p : Σ _ : Fin n, Fin n => π * Equiv.swap p.1 p.2)
      ((U.sigma G : Finset (Σ _ : Fin n, Fin n)) : Set (Σ _ : Fin n, Fin n))
      ((Finset.univ.filter (fun π' => LightSwitch σ τ π π') : Finset (Equiv.Perm (Fin n))) : Set _) := by
    intro ⟨u, v⟩ hp
    have hp' := Finset.mem_sigma.mp hp
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid u hp'.1 v hp'.2⟩)
  have hdeg_ge : (U.sigma G).card ≤ forwardSwitchDeg σ τ π := by
    unfold forwardSwitchDeg
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  -- Lower bound `(G u).card ≥ n - 2 * m - 2 * s_max^2` for each `u ∈ U`.
  have hG_ge : ∀ u ∈ U, (n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2 ≤ ((G u).card : ℝ) := by
    intro u _
    set B1 := Finset.univ.filter (fun v : Fin n => M (σ v) (τ (π v)) = 2)
    set B2 := Finset.univ.filter (fun v : Fin n => 1 ≤ M (σ u) (τ (π v)))
    set B3 := Finset.univ.filter (fun v : Fin n => 1 ≤ M (σ v) (τ (π u)))
    have hcov : (Finset.univ : Finset (Fin n)) ⊆ G u ∪ (B1 ∪ B2 ∪ B3) := by
      intro v _
      by_cases h1 : M (σ v) (τ (π v)) = 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
      · have hv_pos : 1 ≤ M (σ v) (τ (π v)) := by
          unfold M overlapMatrix
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
        have hv1 : M (σ v) (τ (π v)) = 1 := by have := hle2 (σ v) (τ (π v)); omega
        by_cases h2 : 1 ≤ M (σ u) (τ (π v))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
        · by_cases h3 : 1 ≤ M (σ v) (τ (π u))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hv1, by omega, by omega⟩)
    have hB1 : B1.card = 2 * m := hU_card
    have hB2 : B2.card ≤ s_max ^ 2 := by
      set J := (Finset.univ : Finset (Fin k)).filter (fun j => 1 ≤ M (σ u) j)
      have hJ_le : J.card ≤ s_max := by
        calc
          J.card = ∑ _j ∈ J, 1 := by simp
          _ ≤ ∑ j ∈ J, M (σ u) j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
          _ ≤ ∑ j : Fin k, M (σ u) j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = (colorClassFinset σ (σ u)).card := sum_overlapMatrix_col σ (fun w => τ (π w)) (σ u)
          _ ≤ s_max := hσ (σ u)
      have hB2_sub : B2 ⊆ J.biUnion (fun j => Finset.univ.filter (fun v : Fin n => τ (π v) = j)) := by
        intro v hv
        rw [Finset.mem_biUnion]
        exact ⟨τ (π v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hcol_le : ∀ j : Fin k, (Finset.univ.filter (fun v : Fin n => τ (π v) = j)).card ≤ s_max := by
        intro j
        have heq : (Finset.univ.filter (fun v : Fin n => τ (π v) = j)).card = (colorClassFinset τ j).card := by
          refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
          · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
          · intro a _ b _ h; exact π.injective h
          · intro w hw; exact ⟨π.symm w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa using (Finset.mem_filter.mp hw).2, π.apply_symm_apply w⟩
        rw [heq]; exact hτ j
      calc
        B2.card ≤ (J.biUnion (fun j => Finset.univ.filter (fun v : Fin n => τ (π v) = j))).card :=
            Finset.card_le_card hB2_sub
        _ ≤ ∑ j ∈ J, (Finset.univ.filter (fun v : Fin n => τ (π v) = j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, s_max := Finset.sum_le_sum fun j _ => hcol_le j
        _ = J.card * s_max := by simp
        _ ≤ s_max * s_max := Nat.mul_le_mul_right s_max hJ_le
        _ = s_max ^ 2 := by ring
    have hB3 : B3.card ≤ s_max ^ 2 := by
      set I := (Finset.univ : Finset (Fin k)).filter (fun i => 1 ≤ M i (τ (π u)))
      have hI_le : I.card ≤ s_max := by
        have hcol_eq : (colorClassFinset (fun w => τ (π w)) (τ (π u))).card = (colorClassFinset τ (τ (π u))).card := by
          refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
          · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
          · intro a _ b _ h; exact π.injective h
          · intro w hw; exact ⟨π.symm w, by simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]; simpa using (Finset.mem_filter.mp hw).2, π.apply_symm_apply w⟩
        calc
          I.card = ∑ _i ∈ I, 1 := by simp
          _ ≤ ∑ i ∈ I, M i (τ (π u)) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin k, M i (τ (π u)) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = (colorClassFinset (fun w => τ (π w)) (τ (π u))).card :=
              sum_overlapMatrix_row σ (fun w => τ (π w)) (τ (π u))
          _ = (colorClassFinset τ (τ (π u))).card := hcol_eq
          _ ≤ s_max := hτ (τ (π u))
      have hB3_sub : B3 ⊆ I.biUnion (fun i => colorClassFinset σ i) := by
        intro v hv
        rw [Finset.mem_biUnion]
        exact ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc
        B3.card ≤ (I.biUnion (fun i => colorClassFinset σ i)).card := Finset.card_le_card hB3_sub
        _ ≤ ∑ i ∈ I, (colorClassFinset σ i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, s_max := Finset.sum_le_sum fun i _ => hσ i
        _ = I.card * s_max := by simp
        _ ≤ s_max * s_max := Nat.mul_le_mul_right s_max hI_le
        _ = s_max ^ 2 := by ring
    have hcard_n : n ≤ (G u).card + B1.card + B2.card + B3.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ (G u ∪ (B1 ∪ B2 ∪ B3)).card := Finset.card_le_card hcov
        _ ≤ (G u).card + (B1 ∪ B2 ∪ B3).card := Finset.card_union_le _ _
        _ ≤ (G u).card + ((B1 ∪ B2).card + B3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ (G u).card + ((B1.card + B2.card) + B3.card) :=
            Nat.add_le_add_left (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ = (G u).card + B1.card + B2.card + B3.card := by omega
    have hnat : n ≤ (G u).card + 2 * m + 2 * s_max ^ 2 := by omega
    have hR : (n : ℝ) ≤ ((G u).card : ℝ) + 2 * (m : ℝ) + 2 * (s_max : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hsig_ge : 2 * (m : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2)
      ≤ ((U.sigma G).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      2 * (m : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2)
          = (U.card : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2) := by
              rw [hU_card]; push_cast; ring
      _ = ∑ _u ∈ U, ((n : ℝ) - 2 * (m : ℝ) - 2 * (s_max : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U, ((G u).card : ℝ) := Finset.sum_le_sum hG_ge
  exact le_trans hsig_ge (by exact_mod_cast hdeg_ge)

/-- **Exact Light-Table Backward Switching Degree Upper Bound (Paper 13 §4 Step 3):**
For any `n ≥ 1`, colorings `σ, τ : Fin n → Fin k`, and permutation `π' : Equiv.Perm (Fin n)`:
`backwardSwitchDeg σ τ π' ≤ 4 * F(σ) * F(τ) / n + Q₀(σ, τ, π')`. -/
theorem light_backwardSwitchDeg_le {n k : ℕ} (hn : 0 < n) (σ τ : Fin n → Fin k)
    (π' : Equiv.Perm (Fin n)) :
    (backwardSwitchDeg σ τ π' : ℝ)
      ≤ 4 * ((monoEdges σ).card : ℝ) * ((monoEdges τ).card : ℝ) / (n : ℝ) + Q0 σ τ π' := by
  set T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t =>
      σ t.2.1 = σ t.1 ∧ t.2.1 ≠ t.1 ∧ τ (π' t.2.2) = τ (π' t.1) ∧ t.2.2 ≠ t.1)
  have hsurj : Set.SurjOn (fun t : Fin n × Fin n × Fin n => π' * Equiv.swap t.2.1 t.2.2)
      (T : Set (Fin n × Fin n × Fin n))
      ((Finset.univ.filter (fun π => LightSwitch σ τ π π') : Finset (Equiv.Perm (Fin n))) : Set _) := by
    intro π hπ
    have hsw : LightSwitch σ τ π π' := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    rcases hsw with ⟨hle2, hle2', u, v, hπ'_eq, hbad⟩
    have hπ_eq : π = π' * Equiv.swap u v := by
      rw [hπ'_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hi : σ u ≠ σ v := by
      intro heq
      have hM : ∀ i j, overlapMatrix σ (fun w => τ (π w)) i j
          = overlapMatrix σ (fun w => τ (π' w)) i j := by
        intro i j; rw [hπ_eq]; exact overlapMatrix_swap_same_row_or_col σ τ π' u v (Or.inl heq) i j
      have hc : overlapBadEdges σ (fun w => τ (π w)) = overlapBadEdges σ (fun w => τ (π' w)) := by
        unfold overlapBadEdges; simp_rw [hM]
      omega
    have hj : τ (π' u) ≠ τ (π' v) := by
      intro heq
      have hM : ∀ i j, overlapMatrix σ (fun w => τ (π w)) i j
          = overlapMatrix σ (fun w => τ (π' w)) i j := by
        intro i j; rw [hπ_eq]; exact overlapMatrix_swap_same_row_or_col σ τ π' u v (Or.inr heq) i j
      have hc : overlapBadEdges σ (fun w => τ (π w)) = overlapBadEdges σ (fun w => τ (π' w)) := by
        unfold overlapBadEdges; simp_rw [hM]
      omega
    -- Show that either `M'(σ u, τ (π' v)) ≥ 1` or `M'(σ v, τ (π' u)) ≥ 1`.
    set M' := overlapMatrix σ (fun w => τ (π' w))
    have hor : 1 ≤ M' (σ u) (τ (π' v)) ∨ 1 ≤ M' (σ v) (τ (π' u)) := by
      by_contra hboth
      push Not at hboth
      have h12 : M' (σ u) (τ (π' v)) = 0 := by omega
      have h21 : M' (σ v) (τ (π' u)) = 0 := by omega
      have hM := overlapMatrix_swap_apply σ τ π' hi hj
      -- Every cell in `M(π)` has `C(M_{ij}, 2) ≤ C(M'_{ij}, 2)`, contradicting `C(π) = C(π') + 1`.
      have hle_bad : overlapBadEdges σ (fun w => τ (π w)) ≤ overlapBadEdges σ (fun w => τ (π' w)) := by
        unfold overlapBadEdges
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [hπ_eq, hM i j]
        split_ifs with hA hB
        · exact Nat.choose_le_choose 2 (Nat.sub_le _ _)
        · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [M'] at h12; rw [h12]; decide
          · dsimp only [M'] at h21; rw [h21]; decide
        · exact le_rfl
      omega
    rcases hor with hpos | hpos
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
      dsimp only at hw2
      have huw : u ≠ w := fun h => by subst h; exact hj hw2
      have hvw : v ≠ w := fun h => by subst h; exact hi hw1.symm
      refine ⟨(w, u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw1.symm, huw, hw2.symm, hvw⟩), hπ_eq.symm⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
      dsimp only at hw2
      have hvw : v ≠ w := fun h => by subst h; exact hj hw2.symm
      have huw : u ≠ w := fun h => by subst h; exact hi hw1
      refine ⟨(w, v, u), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw1.symm, hvw, hw2.symm, huw⟩), ?_⟩
      change π' * Equiv.swap v u = π
      rw [Equiv.swap_comm, hπ_eq]
  have hcard_le : backwardSwitchDeg σ τ π' ≤ T.card := by
    unfold backwardSwitchDeg
    exact Finset.card_le_card_of_surjOn _ hsurj
  -- Compute `T.card` exactly as `∑ w, (|C_{σ w}(σ)| - 1) * (|C_{τ(π' w)}(τ)| - 1)`.
  have hT_card : (T.card : ℝ)
      = ∑ i : Fin k, ∑ j : Fin k,
          (overlapMatrix σ (fun w => τ (π' w)) i j : ℝ)
            * (((colorClassFinset σ i).card : ℝ) - 1)
            * (((colorClassFinset τ j).card : ℝ) - 1) := by
    have hfib : T.card = ∑ w : Fin n,
        ((colorClassFinset σ (σ w)).card - 1) * ((colorClassFinset τ (τ (π' w))).card - 1) := by
      have hpart : T = (Finset.univ : Finset (Fin n)).biUnion (fun w =>
          ({w} : Finset (Fin n)) ×ˢ
            ((colorClassFinset σ (σ w)).erase w ×ˢ
              ((Finset.univ.filter (fun v : Fin n => τ (π' v) = τ (π' w))).erase w))) := by
        ext ⟨w, u, v⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, colorClassFinset]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨w, rfl, ⟨h2, h1⟩, ⟨h4, h3⟩⟩
        · rintro ⟨w', rfl, ⟨h2, h1⟩, ⟨h4, h3⟩⟩; exact ⟨h1, h2, h3, h4⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hw1 : w ∈ colorClassFinset σ (σ w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hw2 : w ∈ Finset.univ.filter (fun v : Fin n => τ (π' v) = τ (π' w)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
            Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hw2]
        congr 2
        refine Finset.card_bij (fun v _ => π' v) ?_ ?_ ?_
        · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
        · intro a _ b _ h; exact π'.injective h
        · intro x hx; exact ⟨π'.symm x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa using (Finset.mem_filter.mp hx).2, π'.apply_symm_apply x⟩
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ⟨w, u, v⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    rw [hfib, Nat.cast_sum]
    have hterm : ∀ w : Fin n,
        ((((colorClassFinset σ (σ w)).card - 1) * ((colorClassFinset τ (τ (π' w))).card - 1) : ℕ) : ℝ)
          = (((colorClassFinset σ (σ w)).card : ℝ) - 1)
              * (((colorClassFinset τ (τ (π' w))).card : ℝ) - 1) := by
      intro w
      have h1 : 1 ≤ (colorClassFinset σ (σ w)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have h2 : 1 ≤ (colorClassFinset τ (τ (π' w))).card :=
        Finset.card_pos.mpr ⟨π' w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
    simp_rw [hterm]
    -- Re-group by `(i, j) = (σ w, τ (π' w))`.
    have hgroup : ∀ i j : Fin k,
        (overlapMatrix σ (fun w => τ (π' w)) i j : ℝ)
            * (((colorClassFinset σ i).card : ℝ) - 1)
            * (((colorClassFinset τ j).card : ℝ) - 1)
          = ∑ w ∈ Finset.univ.filter (fun w : Fin n => σ w = i ∧ τ (π' w) = j),
              (((colorClassFinset σ (σ w)).card : ℝ) - 1)
                * (((colorClassFinset τ (τ (π' w))).card : ℝ) - 1) := by
      intro i j
      unfold overlapMatrix
      rw [Finset.sum_congr rfl (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; rw [hw.1, hw.2])]
      simp [mul_assoc]
    simp_rw [hgroup]
    have hprod : ∑ i : Fin k, ∑ j : Fin k,
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => σ w = i ∧ τ (π' w) = j),
            (((colorClassFinset σ (σ w)).card : ℝ) - 1)
              * (((colorClassFinset τ (τ (π' w))).card : ℝ) - 1)
        = ∑ p : Fin k × Fin k,
            ∑ w ∈ Finset.univ.filter (fun w : Fin n => (σ w, τ (π' w)) = p),
              (((colorClassFinset σ (σ w)).card : ℝ) - 1)
                * (((colorClassFinset τ (τ (π' w))).card : ℝ) - 1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [Prod.ext_iff]
    rw [hprod, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  have hleR : (backwardSwitchDeg σ τ π' : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
  rw [hT_card, centered_bilinear_identity hn σ τ π'] at hleR
  exact hleR

/-- Crude uniform backward switching degree upper bound `backwardSwitchDeg σ τ π' ≤ n * s_max^2`
(used for the upper tail `C_max < m < q_cut` without a `Q0` cutoff). -/
theorem light_backwardSwitchDeg_le_crude {n k s_max : ℕ} (σ τ : Fin n → Fin k)
    (π' : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max) :
    (backwardSwitchDeg σ τ π' : ℝ) ≤ (n : ℝ) * (s_max : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : backwardSwitchDeg σ τ π' = 0 := by
      unfold backwardSwitchDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ hsw
      rcases hsw with ⟨_, _, u, _, _, _⟩
      exact Fin.elim0 u
    simp [h0]
  · have hle := light_backwardSwitchDeg_le hn σ τ π'
    rw [← centered_bilinear_identity hn σ τ π'] at hle
    refine le_trans hle ?_
    have hpt : ∀ i j : Fin k,
        (overlapMatrix σ (fun v => τ (π' v)) i j : ℝ)
            * (((colorClassFinset σ i).card : ℝ) - 1)
            * (((colorClassFinset τ j).card : ℝ) - 1)
          ≤ (overlapMatrix σ (fun v => τ (π' v)) i j : ℝ) * (s_max : ℝ) ^ 2 := by
      intro i j
      by_cases h0 : overlapMatrix σ (fun v => τ (π' v)) i j = 0
      · simp [h0]
      · have hpos : 1 ≤ overlapMatrix σ (fun v => τ (π' v)) i j := Nat.pos_of_ne_zero h0
        have hi1 : 1 ≤ (colorClassFinset σ i).card := by
          have := sum_overlapMatrix_col σ (fun v => τ (π' v)) i
          have hle_sum : overlapMatrix σ (fun v => τ (π' v)) i j ≤ ∑ r : Fin k, overlapMatrix σ (fun v => τ (π' v)) i r :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hj1 : 1 ≤ (colorClassFinset τ j).card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          exact Finset.card_pos.mpr ⟨π' w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩⟩
        have h1 : (0 : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) := by exact_mod_cast hi1
          linarith
        have h2 : (0 : ℝ) ≤ ((colorClassFinset τ j).card : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((colorClassFinset τ j).card : ℝ) := by exact_mod_cast hj1
          linarith
        have h3 : ((colorClassFinset σ i).card : ℝ) - 1 ≤ (s_max : ℝ) := by
          have : ((colorClassFinset σ i).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ i
          linarith
        have h4 : ((colorClassFinset τ j).card : ℝ) - 1 ≤ (s_max : ℝ) := by
          have : ((colorClassFinset τ j).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hτ j
          linarith
        have hmul : (((colorClassFinset σ i).card : ℝ) - 1) * (((colorClassFinset τ j).card : ℝ) - 1)
            ≤ (s_max : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul h3 h4 h2 (Nat.cast_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
    calc
      ∑ i : Fin k, ∑ j : Fin k,
          (overlapMatrix σ (fun v => τ (π' v)) i j : ℝ)
            * (((colorClassFinset σ i).card : ℝ) - 1)
            * (((colorClassFinset τ j).card : ℝ) - 1)
          ≤ ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ (fun v => τ (π' v)) i j : ℝ) * (s_max : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ (fun v => τ (π' v)) i j : ℝ)) * (s_max : ℝ) ^ 2 := by
            simp_rw [← Finset.sum_mul]
      _ = (n : ℝ) * (s_max : ℝ) ^ 2 := by
            congr 1; exact_mod_cast sum_overlapMatrix_total σ (fun v => τ (π' v))

/-- Exact factorial peeling identity:
`(n - 2 * q)! * ∏_{r < q} ((n - 2 * r) * (n - 2 * r - 1)) = n!` for `2 * q ≤ n`. -/
private lemma factorial_eq_sub_two_mul_prod (n : ℕ) :
    ∀ q : ℕ, 2 * q ≤ n →
      (n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * (n - 2 * r - 1)) = n.factorial := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hq
    rw [Finset.prod_range_succ]
    have hstep : (n - 2 * (q + 1)).factorial * ((n - 2 * q) * (n - 2 * q - 1))
        = (n - 2 * q).factorial := by
      have h1 : n - 2 * q = (n - 2 * q - 1) + 1 := by omega
      have h2 : n - 2 * q - 1 = (n - 2 * (q + 1)) + 1 := by omega
      conv_rhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      rw [← h2, ← h1]; ring
    calc
      (n - 2 * (q + 1)).factorial * ((∏ r ∈ Finset.range q, (n - 2 * r) * (n - 2 * r - 1))
          * ((n - 2 * q) * (n - 2 * q - 1)))
        = ((n - 2 * (q + 1)).factorial * ((n - 2 * q) * (n - 2 * q - 1)))
            * ∏ r ∈ Finset.range q, (n - 2 * r) * (n - 2 * r - 1) := by ring
      _ = (n - 2 * q).factorial * ∏ r ∈ Finset.range q, (n - 2 * r) * (n - 2 * r - 1) := by rw [hstep]
      _ = n.factorial := ih (by omega)

/-- Number of permutations `π : Equiv.Perm (Fin n)` agreeing with a given function `g` on `m`
distinct vertices `pts : Fin m ↪ Fin n` is at most `(n - m)!`. -/
private lemma card_perm_agreeing_le {n m : ℕ} (pts : Fin m ↪ Fin n) (g : Fin m → Fin n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (fun i => π (pts i)) = g)).card
      ≤ (n - m).factorial := by
  set F := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (fun i => π (pts i)) = g)
  by_cases hne : F.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hπ₀_eq : (fun i => π₀ (pts i)) = g := (Finset.mem_filter.mp hπ₀).2
    set domR : Finset (Fin n) := Finset.univ \ Finset.univ.image pts
    have hdom_card : domR.card = n - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ pts.injective, Finset.card_univ, Fintype.card_fin]
    have hfix : ∀ π ∈ F, ∀ i : Fin m, (π₀.symm * π) (pts i) = pts i := by
      intro π hπ i
      have h1 := congrFun (Finset.mem_filter.mp hπ).2 i
      have h2 := congrFun hπ₀_eq i
      simp [Equiv.Perm.mul_apply, h1, ← h2]
    have hpres : ∀ π ∈ F, ∀ x : Fin n, x ∈ domR → (π₀.symm * π) x ∈ domR := by
      intro π hπ x hx
      simp only [domR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hx ⊢
      intro i hpi
      have hxeq : x = pts i := (π₀.symm * π).injective (hpi.symm.trans (hfix π hπ i).symm)
      exact hx i hxeq.symm
    let toPerm : Equiv.Perm (Fin n) → Equiv.Perm {x : Fin n // x ∈ domR} := fun π =>
      if h : ∀ x : Fin n, x ∈ domR → (π₀.symm * π) x ∈ domR then
        Equiv.ofBijective (fun x : {x : Fin n // x ∈ domR} => ⟨(π₀.symm * π) x.1, h x.1 x.2⟩)
          (Finite.injective_iff_bijective.mp fun a b hab =>
            Subtype.ext ((π₀.symm * π).injective (congrArg Subtype.val hab)))
      else 1
    have hinj : Set.InjOn toPerm (F : Set (Equiv.Perm (Fin n))) := by
      intro π₁ h1 π₂ h2 heq
      have hp1 := hpres π₁ (Finset.mem_coe.mp h1)
      have hp2 := hpres π₂ (Finset.mem_coe.mp h2)
      have h1_eq : toPerm π₁ = Equiv.ofBijective
          (fun x : {x : Fin n // x ∈ domR} => ⟨(π₀.symm * π₁) x.1, hp1 x.1 x.2⟩)
          (Finite.injective_iff_bijective.mp fun a b hab =>
            Subtype.ext ((π₀.symm * π₁).injective (congrArg Subtype.val hab))) := by
        dsimp only [toPerm]; split_ifs; rfl
      have h2_eq : toPerm π₂ = Equiv.ofBijective
          (fun x : {x : Fin n // x ∈ domR} => ⟨(π₀.symm * π₂) x.1, hp2 x.1 x.2⟩)
          (Finite.injective_iff_bijective.mp fun a b hab =>
            Subtype.ext ((π₀.symm * π₂).injective (congrArg Subtype.val hab))) := by
        dsimp only [toPerm]; split_ifs; rfl
      rw [h1_eq, h2_eq] at heq
      apply Equiv.ext; intro x
      by_cases hx : x ∈ domR
      · have hval := congrArg (fun e : Equiv.Perm {y : Fin n // y ∈ domR} => (e ⟨x, hx⟩).1) heq
        simp only [Equiv.ofBijective_apply, Equiv.Perm.mul_apply] at hval
        exact π₀.symm.injective hval
      · simp only [domR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_not] at hx
        rcases hx with ⟨i, rfl⟩
        have h1i := hfix π₁ (Finset.mem_coe.mp h1) i
        have h2i := hfix π₂ (Finset.mem_coe.mp h2) i
        exact π₀.symm.injective (by simpa [Equiv.Perm.mul_apply] using h1i.trans h2i.symm)
    have hcard := Finset.card_le_card_of_injOn toPerm (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hdom_card] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Number of injective maps `g : Fin (2 * q) → Fin n` pairing `(2r, 2r + 1)` into same `τ`-class
is at most `∏_{r < q} ((n - 2r) * s_max)`. -/
private lemma card_inj_matching_pairs_le {n k s_max : ℕ} (τ : Fin n → Fin k)
    (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max) :
    ∀ (q : ℕ) (_hq : 2 * q ≤ n),
      ((Finset.univ : Finset (Fin (2 * q) → Fin n)).filter (fun g =>
          Function.Injective g ∧
          ∀ r : Fin q, τ (g ⟨2 * r.1, by omega⟩) = τ (g ⟨2 * r.1 + 1, by omega⟩))).card
        ≤ ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max) := by
  intro q
  induction q with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.prod_empty]
    calc
      ((Finset.univ : Finset (Fin (2 * 0) → Fin n)).filter _).card
          ≤ (Finset.univ : Finset (Fin (2 * 0) → Fin n)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ q ih =>
    intro hq
    set G1 := (Finset.univ : Finset (Fin (2 * (q + 1)) → Fin n)).filter (fun g =>
      Function.Injective g ∧
      ∀ r : Fin (q + 1), τ (g ⟨2 * r.1, by omega⟩) = τ (g ⟨2 * r.1 + 1, by omega⟩))
    set G0 := (Finset.univ : Finset (Fin (2 * q) → Fin n)).filter (fun g =>
      Function.Injective g ∧
      ∀ r : Fin q, τ (g ⟨2 * r.1, by omega⟩) = τ (g ⟨2 * r.1 + 1, by omega⟩))
    let restr : (Fin (2 * (q + 1)) → Fin n) → (Fin (2 * q) → Fin n) :=
      fun g i => g ⟨i.1, by omega⟩
    have hfib := Finset.card_eq_sum_card_fiberwise (s := G1) (t := G0) (f := restr) (by
      intro g hg
      obtain ⟨hginj, hgτ⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r => hgτ ⟨r.1, by omega⟩⟩
      intro a b hab
      have hval := congrArg Fin.val (hginj hab)
      exact Fin.ext (by simpa using hval))
    rw [hfib, Finset.prod_range_succ]
    have hstep : ∀ g₀ ∈ G0, (G1.filter (fun g => restr g = g₀)).card ≤ (n - 2 * q) * s_max := by
      intro g₀ hg₀
      have hginj := (Finset.mem_filter.mp hg₀).2.1
      set codR : Finset (Fin n) := Finset.univ \ Finset.univ.image g₀
      have hcod_card : codR.card = n - 2 * q := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      set pairs : Finset (Fin n × Fin n) :=
        codR.biUnion (fun y₁ => (colorClassFinset τ (τ y₁)).image (fun y₂ => (y₁, y₂)))
      have hpairs_le : pairs.card ≤ (n - 2 * q) * s_max := by
        calc
          pairs.card ≤ ∑ y₁ ∈ codR, ((colorClassFinset τ (τ y₁)).image (fun y₂ => (y₁, y₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ y₁ ∈ codR, s_max := Finset.sum_le_sum fun y₁ _ =>
              le_trans Finset.card_image_le (hτ (τ y₁))
          _ = codR.card * s_max := by simp
          _ = (n - 2 * q) * s_max := by rw [hcod_card]
      have hinj : Set.InjOn (fun g : Fin (2 * (q + 1)) → Fin n =>
          (g ⟨2 * q, by omega⟩, g ⟨2 * q + 1, by omega⟩))
          ((G1.filter (fun g => restr g = g₀) : Finset _) : Set _) := by
        intro g₁ h1 g₂ h2 heq
        have hr1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hr2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        funext i
        by_cases hi : i.1 < 2 * q
        · have h1i := congrFun hr1 ⟨i.1, hi⟩
          have h2i := congrFun hr2 ⟨i.1, hi⟩
          dsimp only [restr] at h1i h2i; exact h1i.trans h2i.symm
        · by_cases hi1 : i.1 = 2 * q
          · have : i = ⟨2 * q, by omega⟩ := Fin.ext hi1
            rw [this]; exact (Prod.mk.inj heq).1
          · have hi_lt : i.1 < 2 * (q + 1) := i.isLt
            have : i = ⟨2 * q + 1, by omega⟩ := Fin.ext (by change i.1 = 2 * q + 1; omega)
            rw [this]; exact (Prod.mk.inj heq).2
      have hmaps : Set.MapsTo (fun g : Fin (2 * (q + 1)) → Fin n =>
          (g ⟨2 * q, by omega⟩, g ⟨2 * q + 1, by omega⟩))
          ((G1.filter (fun g => restr g = g₀) : Finset _) : Set _) (pairs : Set _) := by
        intro g hg
        have hg1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).1
        have hrg := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
        obtain ⟨hginj_g, hgτ_g⟩ := (Finset.mem_filter.mp hg1).2
        have hy1 : g ⟨2 * q, by omega⟩ ∈ codR := by
          simp only [codR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
          intro i hgi
          have hi_lt : i.1 < 2 * q := i.isLt
          have hi_eq := congrFun hrg i; dsimp only [restr] at hi_eq
          have := congrArg Fin.val (hginj_g (hi_eq.trans hgi)); dsimp only at this; omega
        have hτeq : τ (g ⟨2 * q, by omega⟩) = τ (g ⟨2 * q + 1, by omega⟩) :=
          hgτ_g ⟨q, Nat.lt_succ_self q⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g ⟨2 * q, by omega⟩, hy1,
          Finset.mem_image.mpr ⟨g ⟨2 * q + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτeq.symm⟩, rfl⟩⟩)
      exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) hpairs_le
    calc
      ∑ g₀ ∈ G0, (G1.filter (fun g => restr g = g₀)).card
          ≤ ∑ _g₀ ∈ G0, ((n - 2 * q) * s_max) := Finset.sum_le_sum hstep
      _ = G0.card * ((n - 2 * q) * s_max) := by simp
      _ ≤ (∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) * ((n - 2 * q) * s_max) :=
          Nat.mul_le_mul_right _ (ih (by omega))

/-- Number of permutations `π : Equiv.Perm (Fin n)` mapping a given list of `q` pairwise-disjoint
pairs `(u r, v r)` into monochromatic pairs of `τ` (where every class of `τ` has size `≤ s_max`)
is at most `(n - 2 * q)! * ∏_{r < q} ((n - 2 * r) * s_max)`. -/
private lemma card_perm_matching_pairs_le {n k s_max : ℕ} (τ : Fin n → Fin k)
    (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max)
    (q : ℕ) (hq : 2 * q ≤ n) (pts : Fin (2 * q) ↪ Fin n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ r : Fin q,
          τ (π (pts ⟨2 * r.1, by omega⟩)) = τ (π (pts ⟨2 * r.1 + 1, by omega⟩)))).card
      ≤ (n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max) := by
  set S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => ∀ r : Fin q,
      τ (π (pts ⟨2 * r.1, by omega⟩)) = τ (π (pts ⟨2 * r.1 + 1, by omega⟩)))
  set G := (Finset.univ : Finset (Fin (2 * q) → Fin n)).filter (fun g =>
    Function.Injective g ∧
    ∀ r : Fin q, τ (g ⟨2 * r.1, by omega⟩) = τ (g ⟨2 * r.1 + 1, by omega⟩))
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := G) (f := fun π i => π (pts i)) (by
    intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective.comp pts.injective,
      (Finset.mem_filter.mp hπ).2⟩)
  rw [hfib]
  calc
    ∑ g ∈ G, (S.filter (fun π => (fun i => π (pts i)) = g)).card
        ≤ ∑ g ∈ G, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π => (fun i => π (pts i)) = g)).card :=
          Finset.sum_le_sum fun g _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ ∑ _g ∈ G, (n - 2 * q).factorial := Finset.sum_le_sum fun g _ => card_perm_agreeing_le pts g
    _ = G.card * (n - 2 * q).factorial := by simp
    _ ≤ (∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) * (n - 2 * q).factorial :=
        Nat.mul_le_mul_right _ (card_inj_matching_pairs_le τ hτ q hq)
    _ = (n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max) := mul_comm _ _

/-- **Exact Large-`N₂` Tail Bound on `Equiv.Perm (Fin n)` (Paper 13 §4 Step 5):**
If every class of `τ` has size `≤ s_max` and `2 * q < n`, then
`#{π ∈ S_n | (∀ i j, M(π)_{ij} ≤ 2) ∧ q ≤ overlapBadEdges σ (τ ∘ π)} / n!`
`≤ C(|monoEdges σ|, q) * (s_max / (n - 2 * q))^q`. -/
theorem light_large_N2_perm_prob_le {n k s_max q : ℕ} (hq : 2 * q < n)
    (σ τ : Fin n → Fin k) (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        (∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2) ∧
        q ≤ overlapBadEdges σ (fun w => τ (π w)))).card : ℝ) / (n.factorial : ℝ)
      ≤ (((monoEdges σ).card.choose q : ℕ) : ℝ)
          * ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) ^ q := by
  -- Every light `π` with `overlapBadEdges ≥ q` has `q` pairwise vertex-disjoint edges in
  -- `monoEdges σ ∩ monoEdges (τ ∘ π)`.
  let validMatchings : Finset (Finset (Sym2 (Fin n))) :=
    ((monoEdges σ).powersetCard q).filter (fun E =>
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂))
  have hcov :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
          (∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2) ∧
          q ≤ overlapBadEdges σ (fun w => τ (π w)))
        ⊆ validMatchings.biUnion (fun E =>
            (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π => ∀ e ∈ E, e ∈ monoEdges (fun w => τ (π w)))) := by
    intro π hπ
    obtain ⟨hle2, hbad⟩ := (Finset.mem_filter.mp hπ).2
    have hcard : q ≤ (monoEdges σ ∩ monoEdges (fun w => τ (π w))).card := by
      rwa [card_monoEdges_inter_eq_overlapBadEdges]
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hcard
    rw [Finset.mem_biUnion]
    refine ⟨E, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => (Finset.mem_inter.mp (hEsub he)).2⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun e he => (Finset.mem_inter.mp (hEsub he)).1, hEcard⟩, ?_⟩
    -- Distinct edges in `monoEdges σ ∩ monoEdges (τ ∘ π)` are vertex-disjoint because `max M ≤ 2`!
    intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    have h1 := Finset.mem_inter.mp (hEsub he₁)
    have h2 := Finset.mem_inter.mp (hEsub he₂)
    obtain ⟨u₁, h1eq, hu₁_ne⟩ : ∃ u₁, e₁ = s(v, u₁) ∧ u₁ ≠ v := by
      induction e₁ using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hv₁
        have hab : a ≠ b := by
          have hnd : ¬ Sym2.IsDiag s(a, b) := by
            have := h1.1; simp only [monoEdges, Finset.mem_biUnion, mem_indepEdges_iff] at this
            rcases this with ⟨_, _, hnd, _⟩; exact hnd
          intro heq; subst heq; exact hnd rfl
        rcases hv₁ with rfl | rfl
        · exact ⟨b, rfl, hab.symm⟩
        · exact ⟨a, Sym2.eq_swap, hab⟩
    obtain ⟨u₂, h2eq, hu₂_ne⟩ : ∃ u₂, e₂ = s(v, u₂) ∧ u₂ ≠ v := by
      induction e₂ using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hv₂
        have hab : a ≠ b := by
          have hnd : ¬ Sym2.IsDiag s(a, b) := by
            have := h2.1; simp only [monoEdges, Finset.mem_biUnion, mem_indepEdges_iff] at this
            rcases this with ⟨_, _, hnd, _⟩; exact hnd
          intro heq; subst heq; exact hnd rfl
        rcases hv₂ with rfl | rfl
        · exact ⟨b, rfl, hab.symm⟩
        · exact ⟨a, Sym2.eq_swap, hab⟩
    have hu12 : u₁ ≠ u₂ := fun h => hne (by rw [h1eq, h2eq, h])
    have hmem_cell : ∀ w ∈ ({v, u₁, u₂} : Finset (Fin n)),
        σ w = σ v ∧ τ (π w) = τ (π v) := by
      have hsame : ∀ (e : Sym2 (Fin n)) (u : Fin n), e = s(v, u) →
          e ∈ monoEdges σ → e ∈ monoEdges (fun w => τ (π w)) →
          σ u = σ v ∧ τ (π u) = τ (π v) := by
        intro e u he hm1 hm2
        subst he
        simp only [monoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_indepEdges_iff,
          colorClassFinset, Finset.mem_filter] at hm1 hm2
        rcases hm1 with ⟨i, _, hi⟩
        rcases hm2 with ⟨j, _, hj⟩
        exact ⟨(hi u (Sym2.mem_mk_right v u)).trans (hi v (Sym2.mem_mk_left v u)).symm,
               (hj u (Sym2.mem_mk_right v u)).trans (hj v (Sym2.mem_mk_left v u)).symm⟩
      have hs1 := hsame e₁ u₁ h1eq h1.1 h1.2
      have hs2 := hsame e₂ u₂ h2eq h2.1 h2.2
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact hs1
      · exact hs2
    have h3 : 3 ≤ overlapMatrix σ (fun w => τ (π w)) (σ v) (τ (π v)) := by
      unfold overlapMatrix
      have hsub3 : ({v, u₁, u₂} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun w : Fin n => σ w = σ v ∧ τ (π w) = τ (π v)) := by
        intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_cell w hw⟩
      have hcard3 : ({v, u₁, u₂} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu12]
        · simp [hu₁_ne.symm, hu₂_ne.symm]
      calc 3 = ({v, u₁, u₂} : Finset (Fin n)).card := hcard3.symm
        _ ≤ _ := Finset.card_le_card hsub3
    have := hle2 (σ v) (τ (π v)); omega
  -- For each `E ∈ validMatchings`, build an embedding `pts : Fin (2 * q) ↪ Fin n` of its endpoints
  -- and apply `card_perm_matching_pairs_le`.
  have hfiber_le : ∀ E ∈ validMatchings,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => ∀ e ∈ E, e ∈ monoEdges (fun w => τ (π w)))).card
        ≤ (n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max) := by
    intro E hE
    obtain ⟨hEpow, hdisj⟩ := (Finset.mem_filter.mp hE)
    obtain ⟨hEsub, hEcard⟩ := Finset.mem_powersetCard.mp hEpow
    let enumE : Fin q ≃ E := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hEcard, Fintype.card_fin]))
    have hend : ∀ r : Fin q, ∃ u v : Fin n, (enumE r).1 = s(u, v) ∧ u ≠ v := by
      intro r
      have hmem : (enumE r).1 ∈ monoEdges σ := hEsub (enumE r).2
      simp only [monoEdges, Finset.mem_biUnion, mem_indepEdges_iff] at hmem
      rcases hmem with ⟨_, _, hnd, _⟩
      induction h : (enumE r).1 using Sym2.ind with
      | _ a b =>
        rw [h] at hnd
        exact ⟨a, b, rfl, fun heq => by subst heq; exact hnd rfl⟩
    let u_fn : Fin q → Fin n := fun r => Classical.choose (hend r)
    let v_fn : Fin q → Fin n := fun r => Classical.choose (Classical.choose_spec (hend r))
    have huv_spec : ∀ r : Fin q, (enumE r).1 = s(u_fn r, v_fn r) ∧ u_fn r ≠ v_fn r := fun r =>
      Classical.choose_spec (Classical.choose_spec (hend r))
    let f : Fin (2 * q) → Fin n := fun i =>
      if i.1 % 2 = 0 then u_fn ⟨i.1 / 2, by omega⟩ else v_fn ⟨i.1 / 2, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hmem_f : ∀ i : Fin (2 * q), f i ∈ (enumE ⟨i.1 / 2, by omega⟩).1 := fun i => by
        dsimp only [f]
        rw [(huv_spec ⟨i.1 / 2, by omega⟩).1]
        split_ifs
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      have hr_eq : (⟨a.1 / 2, by omega⟩ : Fin q) = ⟨b.1 / 2, by omega⟩ := by
        by_contra hne
        have he_ne : (enumE ⟨a.1 / 2, by omega⟩).1 ≠ (enumE ⟨b.1 / 2, by omega⟩).1 := fun h =>
          hne (enumE.injective (Subtype.ext h))
        exact hdisj _ (enumE ⟨a.1 / 2, by omega⟩).2 _ (enumE ⟨b.1 / 2, by omega⟩).2 he_ne (f a)
          ⟨hmem_f a, by rw [hab]; exact hmem_f b⟩
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hr_eq
      by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
      · exact Fin.ext (by omega)
      · dsimp only [f] at hab
        simp only [ha, hb, ↓reduceIte, hr_eq] at hab
        exact False.elim ((huv_spec ⟨b.1 / 2, by omega⟩).2 hab)
      · dsimp only [f] at hab
        simp only [ha, hb, ↓reduceIte, hr_eq] at hab
        exact False.elim ((huv_spec ⟨b.1 / 2, by omega⟩).2 hab.symm)
      · exact Fin.ext (by omega)
    let pts : Fin (2 * q) ↪ Fin n := ⟨f, hf_inj⟩
    have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => ∀ e ∈ E, e ∈ monoEdges (fun w => τ (π w)))
        ⊆ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => ∀ r : Fin q,
            τ (π (pts ⟨2 * r.1, by omega⟩)) = τ (π (pts ⟨2 * r.1 + 1, by omega⟩))) := by
      intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      have hm := hπ' (enumE r).1 (enumE r).2
      rw [(huv_spec r).1] at hm
      simp only [monoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_indepEdges_iff,
        colorClassFinset, Finset.mem_filter] at hm
      rcases hm with ⟨j, _, hj⟩
      have h1 : pts ⟨2 * r.1, by omega⟩ = u_fn r := by
        change f ⟨2 * r.1, by omega⟩ = u_fn r
        dsimp only [f]
        have hm2 : (2 * r.1) % 2 = 0 := by omega
        have hd2 : (⟨(2 * r.1) / 2, by omega⟩ : Fin q) = r := Fin.ext (by
          change (2 * r.1) / 2 = r.1; omega)
        simp only [hm2, ↓reduceIte, hd2]
      have h2 : pts ⟨2 * r.1 + 1, by omega⟩ = v_fn r := by
        change f ⟨2 * r.1 + 1, by omega⟩ = v_fn r
        dsimp only [f]
        have hm2 : ¬ (2 * r.1 + 1) % 2 = 0 := by omega
        have hd2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin q) = r := Fin.ext (by
          change (2 * r.1 + 1) / 2 = r.1; omega)
        simp only [hm2, ↓reduceIte, hd2]
      rw [h1, h2]
      exact (hj (u_fn r) (Sym2.mem_mk_left _ _)).trans (hj (v_fn r) (Sym2.mem_mk_right _ _)).symm
    exact le_trans (Finset.card_le_card hsub) (card_perm_matching_pairs_le τ hτ q (by omega) pts)
  -- Sum over `validMatchings` and divide by `n! = (n - 2q)! * ∏ (n - 2r)(n - 2r - 1)`!
  have htot : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        (∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2) ∧
        q ≤ overlapBadEdges σ (fun w => τ (π w)))).card
      ≤ (monoEdges σ).card.choose q * ((n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) := by
    calc
      _ ≤ (validMatchings.biUnion _).card := Finset.card_le_card hcov
      _ ≤ ∑ E ∈ validMatchings, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π => ∀ e ∈ E, e ∈ monoEdges (fun w => τ (π w)))).card := Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ validMatchings, ((n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) :=
          Finset.sum_le_sum hfiber_le
      _ = validMatchings.card * ((n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) := by simp
      _ ≤ (monoEdges σ).card.choose q * ((n - 2 * q).factorial * ∏ r ∈ Finset.range q, ((n - 2 * r) * s_max)) := by
          refine Nat.mul_le_mul_right _ ?_
          calc validMatchings.card ≤ ((monoEdges σ).powersetCard q).card := Finset.card_filter_le _ _
            _ = (monoEdges σ).card.choose q := Finset.card_powersetCard q (monoEdges σ)
  have hfac_eq := factorial_eq_sub_two_mul_prod n q (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsub_pos : (0 : ℝ) < ((n - 2 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 * q by omega)
  have htotR : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        (∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2) ∧
        q ≤ overlapBadEdges σ (fun w => τ (π w)))).card : ℝ)
      ≤ (((monoEdges σ).card.choose q : ℕ) : ℝ)
          * (((n - 2 * q).factorial : ℝ) * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ))) := by
    exact_mod_cast htot
  rw [div_le_iff₀ hfac_pos]
  refine le_trans htotR ?_
  have hfacR : (n.factorial : ℝ) = ((n - 2 * q).factorial : ℝ)
      * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hfac_eq.symm
  rw [hfacR]
  have hprod_le :
      ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ))
        ≤ ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) ^ q
            * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ)) := by
    have hpow : ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) ^ q
        = ∏ _r ∈ Finset.range q, ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    have hpt_le : ∀ r ∈ Finset.range q,
        0 ≤ ((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ) ∧
        ((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ)
          ≤ ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ))
              * (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ)) := by
      intro r hr
      refine ⟨by positivity, ?_⟩
      have hr_lt : r < q := Finset.mem_range.mp hr
      have hge : ((n - 2 * q : ℕ) : ℝ) ≤ ((n - 2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show n - 2 * q ≤ n - 2 * r - 1 by omega)
      have h1 : (s_max : ℝ) ≤ ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) * ((n - 2 * r - 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsub_pos]
        exact mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n - 2 * r))
      linarith
    have hprod_ind : ∀ s : Finset ℕ, (∀ r ∈ s, r < q) →
        ∏ r ∈ s, (((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ))
          ≤ ∏ r ∈ s, (((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ))
              * (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert r s hr ih =>
        intro hs
        rw [Finset.prod_insert hr, Finset.prod_insert hr]
        have hrq : r ∈ Finset.range q := Finset.mem_range.mpr (hs r (Finset.mem_insert_self r s))
        exact mul_le_mul (hpt_le r hrq).2
          (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
          (Finset.prod_nonneg fun _ _ => by positivity)
          (by positivity)
    exact hprod_ind (Finset.range q) (fun r hr => Finset.mem_range.mp hr)
  have hch_nn : (0 : ℝ) ≤ (((monoEdges σ).card.choose q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsubf_nn : (0 : ℝ) ≤ ((n - 2 * q).factorial : ℝ) := Nat.cast_nonneg _
  calc
    (((monoEdges σ).card.choose q : ℕ) : ℝ)
        * (((n - 2 * q).factorial : ℝ) * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * (s_max : ℝ)))
      ≤ (((monoEdges σ).card.choose q : ℕ) : ℝ)
        * (((n - 2 * q).factorial : ℝ)
            * (((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) ^ q
                * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le hsubf_nn) hch_nn
    _ = (((monoEdges σ).card.choose q : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n - 2 * q : ℕ) : ℝ)) ^ q
        * (((n - 2 * q).factorial : ℝ)
            * ∏ r ∈ Finset.range q, (((n - 2 * r : ℕ) : ℝ) * ((n - 2 * r - 1 : ℕ) : ℝ))) := by ring

/-- **Complete Finite Engine 2 Exponential-Tilt Bound on `Equiv.Perm (Fin n)` (Paper 13 Theorem 4.1):**
Combines all four regimes (zero-leak `E0` body via Chebyshev association, McDiarmid `Q0` tail,
rough-switching mid tail `C_max < m < q_cut`, and matching extreme tail `q_cut ≤ m`) into a single
explicit, non-asymptotic inequality on `Equiv.Perm (Fin n)`! -/
theorem engine2_perm_exp_tilt_bound {n k s_max C_max q_cut : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s_max)
    (σ τ : Fin n → Fin k)
    (hσ : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ : ∀ j : Fin k, (colorClassFinset τ j).card ≤ s_max)
    {t Q_max : ℝ} (ht : 0 ≤ t) (hQpos : 0 < Q_max)
    (hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2)
    (hCq : C_max < q_cut) (hqn : 2 * q_cut < n)
    (hF_pos : 0 < (n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2) :
    let lam : ℝ := ((monoEdges σ).card : ℝ) * ((monoEdges τ).card : ℝ) / (n.choose 2 : ℝ)
    let f_den : ℝ := 2 * ((n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
    let α₂ : ℝ := (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
    let α_mid : ℝ := (n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
    (∑ π : Equiv.Perm (Fin n),
        if ∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2 then
          Real.exp (t * (overlapBadEdges σ (fun w => τ (π w)) : ℝ))
        else 0) / (n.factorial : ℝ)
      ≤ Real.exp (α₂ * (Real.exp t - 1))
            / (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ))
        + 2 * Real.exp (t * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
        + (∑ m ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp t) ^ m / (m.factorial : ℝ))
        + Real.exp (t * ((n : ℝ) / 2))
            * (((monoEdges σ).card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by
  intro lam f_den α₂ α_mid
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := Nat.cast_pos.mpr hs
  have hCqR : (C_max : ℝ) < (q_cut : ℝ) := by exact_mod_cast hCq
  have hf_den_pos : 0 < f_den := by dsimp only [f_den]; linarith
  have hα₂_pos : 0 < α₂ := by
    dsimp only [α₂]
    refine div_pos ?_ hf_den_pos
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hlam_eq : 4 * ((monoEdges σ).card : ℝ) * ((monoEdges τ).card : ℝ) / (n : ℝ)
      = 2 * lam * ((n : ℝ) - 1) := by
    dsimp only [lam]
    rw [choose_two_cast]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn_ne, hn1_ne]; ring
  have hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ (s_max : ℝ) ^ 2 := fun π u v => by
    have hx : ∀ i₁ i₂ : Fin k, |centeredX σ i₁ - centeredX σ i₂| ≤ (s_max : ℝ) := fun i₁ i₂ => by
      unfold centeredX
      have hrew : ((colorClassFinset σ i₁).card : ℝ) - 1 - 2 * ((monoEdges σ).card : ℝ) / (n : ℝ)
          - (((colorClassFinset σ i₂).card : ℝ) - 1 - 2 * ((monoEdges σ).card : ℝ) / (n : ℝ))
          = ((colorClassFinset σ i₁).card : ℝ) - ((colorClassFinset σ i₂).card : ℝ) := by ring
      rw [hrew, abs_le]
      have h1 : ((colorClassFinset σ i₁).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ i₁
      have h2 : ((colorClassFinset σ i₂).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ i₂
      have hn1 : (0 : ℝ) ≤ ((colorClassFinset σ i₁).card : ℝ) := Nat.cast_nonneg _
      have hn2 : (0 : ℝ) ≤ ((colorClassFinset σ i₂).card : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    have hy : ∀ j₁ j₂ : Fin k, |centeredY τ j₁ - centeredY τ j₂| ≤ (s_max : ℝ) := fun j₁ j₂ => by
      unfold centeredY
      have hrew : ((colorClassFinset τ j₁).card : ℝ) - 1 - 2 * ((monoEdges τ).card : ℝ) / (n : ℝ)
          - (((colorClassFinset τ j₂).card : ℝ) - 1 - 2 * ((monoEdges τ).card : ℝ) / (n : ℝ))
          = ((colorClassFinset τ j₁).card : ℝ) - ((colorClassFinset τ j₂).card : ℝ) := by ring
      rw [hrew, abs_le]
      have h1 : ((colorClassFinset τ j₁).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hτ j₁
      have h2 : ((colorClassFinset τ j₂).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hτ j₂
      have hn1 : (0 : ℝ) ≤ ((colorClassFinset τ j₁).card : ℝ) := Nat.cast_nonneg _
      have hn2 : (0 : ℝ) ≤ ((colorClassFinset τ j₂).card : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    rw [sq]; exact Q0_swap_lipschitz σ τ π u v hx hy
  -- Split light permutations into 4 disjoint pieces:
  -- (1) `m ≤ C_max ∧ π ∈ E0(m)`, (2) `m ≤ C_max ∧ |Q0 π| > Q_max - m * s_max^2`,
  -- (3) `C_max < m < q_cut`, (4) `q_cut ≤ m`.
  let isLight : Equiv.Perm (Fin n) → Prop := fun π =>
    ∀ i j : Fin k, overlapMatrix σ (fun w => τ (π w)) i j ≤ 2
  let N2 : Equiv.Perm (Fin n) → ℕ := fun π => overlapBadEdges σ (fun w => τ (π w))
  let S1 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    isLight π ∧ N2 π ≤ C_max ∧ |Q0 σ τ π| ≤ Q_max - (N2 π : ℝ) * (s_max : ℝ) ^ 2)
  let S2 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    isLight π ∧ N2 π ≤ C_max ∧ Q_max - (N2 π : ℝ) * (s_max : ℝ) ^ 2 < |Q0 σ τ π|)
  let S3 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    isLight π ∧ C_max < N2 π ∧ N2 π < q_cut)
  let S4 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    isLight π ∧ q_cut ≤ N2 π)
  have hsplit_sum :
      (∑ π : Equiv.Perm (Fin n), if isLight π then Real.exp (t * (N2 π : ℝ)) else 0)
        ≤ (∑ π ∈ S1, Real.exp (t * (N2 π : ℝ)))
          + (∑ π ∈ S2, Real.exp (t * (N2 π : ℝ)))
          + (∑ π ∈ S3, Real.exp (t * (N2 π : ℝ)))
          + (∑ π ∈ S4, Real.exp (t * (N2 π : ℝ))) := by
    rw [← Finset.sum_filter]
    have hcov : Finset.univ.filter isLight ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro π hπ
      have hl : isLight π := (Finset.mem_filter.mp hπ).2
      by_cases h1 : N2 π ≤ C_max
      · by_cases hQ : |Q0 σ τ π| ≤ Q_max - (N2 π : ℝ) * (s_max : ℝ) ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, h1, hQ⟩)))
        · push Not at hQ
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, h1, hQ⟩)))
      · by_cases h2 : N2 π < q_cut
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, by omega, h2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, by omega⟩)
    have hsum_un : ∀ (A B : Finset (Equiv.Perm (Fin n))),
        ∑ π ∈ A ∪ B, Real.exp (t * (N2 π : ℝ))
          ≤ (∑ π ∈ A, Real.exp (t * (N2 π : ℝ))) + ∑ π ∈ B, Real.exp (t * (N2 π : ℝ)) := fun A B => by
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun π => Real.exp (t * (N2 π : ℝ)))
      have hnn : 0 ≤ ∑ π ∈ A ∩ B, Real.exp (t * (N2 π : ℝ)) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    have hu1 := hsum_un (S1 ∪ S2 ∪ S3) S4
    have hu2 := hsum_un (S1 ∪ S2) S3
    have hu3 := hsum_un S1 S2
    have hsub_le : ∑ π ∈ Finset.univ.filter isLight, Real.exp (t * (N2 π : ℝ))
        ≤ ∑ π ∈ S1 ∪ S2 ∪ S3 ∪ S4, Real.exp (t * (N2 π : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => (Real.exp_pos _).le
    linarith
  -- Piece 1: `E0` body via `zero_leak_switching_card_ratio` + `engine2_finite_exp_tilt_bound`.
  have h1_bound :
      (∑ π ∈ S1, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        ≤ Real.exp (α₂ * (Real.exp t - 1))
            / (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ)) := by
    let P : ℕ → ℝ := fun m => ((E0 σ τ Q_max ((s_max : ℝ) ^ 2) m).card : ℝ) / (n.factorial : ℝ)
    have hS1_eq : (∑ π ∈ S1, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        = ∑ m ∈ Finset.range (C_max + 1), P m * Real.exp (t * (m : ℝ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S1) (t := Finset.range (C_max + 1))
        (g := N2) (f := fun π => Real.exp (t * (N2 π : ℝ)))
        (fun π hπ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hπ).2.2.1))
      rw [← hfib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ C_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfilt : S1.filter (fun π => N2 π = m) = E0 σ τ Q_max ((s_max : ℝ) ^ 2) m := by
        ext π; simp only [S1, E0, isLight, N2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _, h3⟩, rfl⟩; exact ⟨h1, rfl, h3⟩
        · rintro ⟨h1, rfl, h3⟩; exact ⟨⟨h1, hm_le, h3⟩, rfl⟩
      rw [hfilt]
      have hcongr : ∀ π ∈ E0 σ τ Q_max ((s_max : ℝ) ^ 2) m,
          Real.exp (t * (N2 π : ℝ)) = Real.exp (t * (m : ℝ)) := fun π hπ => by
        dsimp only [N2]; rw [(Finset.mem_filter.mp hπ).2.2.1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    rw [hS1_eq]
    have hratio : ∀ m : ℕ, 1 ≤ m → m ≤ C_max → (m : ℝ) * P m ≤ α₂ * P (m - 1) := by
      intro m hm1 hmC
      have hF : ∀ π ∈ E0 σ τ Q_max ((s_max : ℝ) ^ 2) m,
          (m : ℝ) * f_den ≤ (forwardSwitchDeg σ τ π : ℝ) := by
        intro π hπ
        obtain ⟨hl, hm_eq, _⟩ := (Finset.mem_filter.mp hπ).2
        have hfg := light_forwardSwitchDeg_ge σ τ π hσ hτ hl
        dsimp only at hfg
        rw [hm_eq] at hfg
        have hmR : (m : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hmC
        dsimp only [f_den]; nlinarith
      have hB : ∀ π' ∈ E0 σ τ Q_max ((s_max : ℝ) ^ 2) (m - 1),
          (backwardSwitchDeg σ τ π' : ℝ) ≤ 2 * lam * ((n : ℝ) - 1) + Q_max := by
        intro π' hπ'
        have hQ' : |Q0 σ τ π'| ≤ Q_max - ((m - 1 : ℕ) : ℝ) * (s_max : ℝ) ^ 2 :=
          (Finset.mem_filter.mp hπ').2.2.2
        have hbl := light_backwardSwitchDeg_le (by omega) σ τ π'
        rw [hlam_eq] at hbl
        have hQ_le : Q0 σ τ π' ≤ Q_max := by
          have := (abs_le.mp hQ').2
          have hnn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (s_max : ℝ) ^ 2 := by positivity
          linarith
        linarith
      have hcard := zero_leak_switching_card_ratio σ τ Q_max ((s_max : ℝ) ^ 2)
        ((m : ℝ) * f_den) (2 * lam * ((n : ℝ) - 1) + Q_max) hm1 hlip hF hB
      have hdiv := div_le_div_of_nonneg_right hcard (mul_pos hf_den_pos hfac_pos).le
      dsimp only [P, α₂]
      have h1 : (m : ℝ) * f_den * ((E0 σ τ Q_max ((s_max : ℝ) ^ 2) m).card : ℝ) / (f_den * (n.factorial : ℝ))
          = (m : ℝ) * (((E0 σ τ Q_max ((s_max : ℝ) ^ 2) m).card : ℝ) / (n.factorial : ℝ)) := by
        field_simp [ne_of_gt hf_den_pos, ne_of_gt hfac_pos]
      have h2 : (2 * lam * ((n : ℝ) - 1) + Q_max) * ((E0 σ τ Q_max ((s_max : ℝ) ^ 2) (m - 1)).card : ℝ)
            / (f_den * (n.factorial : ℝ))
          = (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
              * (((E0 σ τ Q_max ((s_max : ℝ) ^ 2) (m - 1)).card : ℝ) / (n.factorial : ℝ)) := by
        field_simp [ne_of_gt hf_den_pos, ne_of_gt hfac_pos]
      linarith
    have hcheb := engine2_finite_exp_tilt_bound C_max P hα₂_pos ht (fun m _ => by dsimp only [P]; positivity) hratio
    have hP_sum_le1 : ∑ m ∈ Finset.range (C_max + 1), P m ≤ 1 := by
      have hsum_card : ∑ m ∈ Finset.range (C_max + 1), (E0 σ τ Q_max ((s_max : ℝ) ^ 2) m).card ≤ n.factorial := by
        have hdisj : Set.PairwiseDisjoint (Finset.range (C_max + 1) : Set ℕ)
            (fun m => E0 σ τ Q_max ((s_max : ℝ) ^ 2) m) := by
          intro m₁ _ m₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro π h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
        rw [← Finset.card_biUnion hdisj]
        calc
          ((Finset.range (C_max + 1)).biUnion _).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      dsimp only [P]
      rw [← Finset.sum_div, div_le_one hfac_pos]
      exact_mod_cast hsum_card
    have hpois_pos : 0 < ∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ) :=
      Finset.sum_pos (fun m _ => by
        have : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m); positivity)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    rw [le_div_iff₀ hpois_pos]
    exact le_trans hcheb (by
      have := mul_le_mul_of_nonneg_right hP_sum_le1 (Real.exp_pos (α₂ * (Real.exp t - 1))).le
      linarith)
  -- Piece 2: McDiarmid tail on `S2`.
  have h2_bound :
      (∑ π ∈ S2, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        ≤ 2 * Real.exp (t * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4)) := by
    have hS2_sub : S2 ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Q_max / 2 ≤ |Q0 σ τ π|) := by
      intro π hπ
      obtain ⟨_, hmC, hQgt⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmR : (N2 π : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hmC
      have hmul : (N2 π : ℝ) * (s_max : ℝ) ^ 2 ≤ (C_max : ℝ) * (s_max : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hmR (sq_nonneg _)
      linarith
    have hsum_le : ∑ π ∈ S2, Real.exp (t * (N2 π : ℝ))
        ≤ (S2.card : ℝ) * Real.exp (t * (C_max : ℝ)) := by
      calc
        ∑ π ∈ S2, Real.exp (t * (N2 π : ℝ))
            ≤ ∑ _π ∈ S2, Real.exp (t * (C_max : ℝ)) := Finset.sum_le_sum fun π hπ =>
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.mem_filter.mp hπ).2.2.1) ht)
        _ = (S2.card : ℝ) * Real.exp (t * (C_max : ℝ)) := by simp
    have hmc := perm_Q0_mcdiarmid_tail (by omega) σ τ hs_pos (by linarith : 0 ≤ Q_max / 2)
      (fun i => by exact_mod_cast hσ i) (fun j => by exact_mod_cast hτ j)
    have hcard_le : (S2.card : ℝ) / (n.factorial : ℝ)
        ≤ 2 * Real.exp (-2 * (Q_max / 2) ^ 2 / ((n : ℝ) * ((s_max : ℝ) ^ 2) ^ 2)) :=
      le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS2_sub)) hfac_pos.le) hmc
    calc
      (∑ π ∈ S2, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
          ≤ ((S2.card : ℝ) / (n.factorial : ℝ)) * Real.exp (t * (C_max : ℝ)) := by
              rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum_le hfac_pos.le
      _ ≤ (2 * Real.exp (-2 * (Q_max / 2) ^ 2 / ((n : ℝ) * ((s_max : ℝ) ^ 2) ^ 2)))
            * Real.exp (t * (C_max : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = 2 * Real.exp (t * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Piece 3: Mid tail `C_max < m < q_cut` via rough switching (no `Q0` constraint!).
  have h3_bound :
      (∑ π ∈ S3, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        ≤ ∑ m ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp t) ^ m / (m.factorial : ℝ) := by
    let L : ℕ → Finset (Equiv.Perm (Fin n)) := fun m =>
      Finset.univ.filter (fun π => isLight π ∧ N2 π = m)
    have hS3_eq : (∑ π ∈ S3, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        = ∑ m ∈ Finset.Ico (C_max + 1) q_cut, ((L m).card : ℝ) / (n.factorial : ℝ) * Real.exp (t * (m : ℝ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S3) (t := Finset.Ico (C_max + 1) q_cut)
        (g := N2) (f := fun π => Real.exp (t * (N2 π : ℝ)))
        (fun π hπ => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hπ).2.2.1, (Finset.mem_filter.mp hπ).2.2.2⟩)
      rw [← hfib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Ico.mp hm
      have hfilt : S3.filter (fun π => N2 π = m) = L m := by
        ext π; simp only [S3, L, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _, _⟩, rfl⟩; exact ⟨h1, rfl⟩
        · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hm'.1, hm'.2⟩, rfl⟩
      rw [hfilt]
      have hcongr : ∀ π ∈ L m, Real.exp (t * (N2 π : ℝ)) = Real.exp (t * (m : ℝ)) := fun π hπ => by
        rw [(Finset.mem_filter.mp hπ).2.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    rw [hS3_eq]
    -- Show by induction on `m < q_cut` that `|(L m)| / n! ≤ α_mid^m / m!`.
    have hL_le : ∀ m : ℕ, m < q_cut → ((L m).card : ℝ) / (n.factorial : ℝ) ≤ α_mid ^ m / (m.factorial : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        rw [div_le_one hfac_pos]
        exact_mod_cast (calc (L 0).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
          _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
      | succ m ih =>
        intro hm_lt
        -- Direct double counting between `L (m + 1)` and `L m`!
        have hdc : ∑ π ∈ L (m + 1), forwardSwitchDeg σ τ π ≤ ∑ π' ∈ L m, backwardSwitchDeg σ τ π' := by
          have hlhs : ∑ π ∈ L (m + 1), forwardSwitchDeg σ τ π
              = ∑ π ∈ L (m + 1), ∑ π' ∈ L m, if LightSwitch σ τ π π' then 1 else 0 := by
            refine Finset.sum_congr rfl fun π hπ => ?_
            unfold forwardSwitchDeg; rw [Finset.card_filter]; symm
            refine Finset.sum_subset (Finset.subset_univ _) fun π' _ hnot => ?_
            split_ifs with hsw
            · exact False.elim (hnot (by
                rcases hsw with ⟨_, hl', _, _, _, hbad⟩
                have hm_eq := (Finset.mem_filter.mp hπ).2.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl', by dsimp only [N2] at hm_eq ⊢; omega⟩))
            · rfl
          have hrhs : ∑ π' ∈ L m, backwardSwitchDeg σ τ π'
              = ∑ π' ∈ L m, ∑ π : Equiv.Perm (Fin n), if LightSwitch σ τ π π' then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => by unfold backwardSwitchDeg; rw [Finset.card_filter]
          rw [hlhs, hrhs, Finset.sum_comm]
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hdcR : (∑ π ∈ L (m + 1), (forwardSwitchDeg σ τ π : ℝ))
            ≤ ∑ π' ∈ L m, (backwardSwitchDeg σ τ π' : ℝ) := by exact_mod_cast hdc
        have hF_lo : ((m + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
            * ((L (m + 1)).card : ℝ)
            ≤ ∑ π ∈ L (m + 1), (forwardSwitchDeg σ τ π : ℝ) := by
          rw [mul_comm _ ((L (m + 1)).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun π hπ => ?_
          obtain ⟨hl, heq⟩ := (Finset.mem_filter.mp hπ).2
          have hfg := light_forwardSwitchDeg_ge σ τ π hσ hτ hl
          dsimp only at hfg
          have heq' : overlapBadEdges σ (fun w => τ (π w)) = m + 1 := heq
          rw [heq'] at hfg
          have hmq : ((m + 1 : ℕ) : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hm_lt.le
          nlinarith
        have hB_hi : ∑ π' ∈ L m, (backwardSwitchDeg σ τ π' : ℝ)
            ≤ ((n : ℝ) * (s_max : ℝ) ^ 2) * ((L m).card : ℝ) := by
          rw [mul_comm _ ((L m).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun π' _ => light_backwardSwitchDeg_le_crude σ τ π' hσ hτ
        have hcomb := le_trans hF_lo (le_trans hdcR hB_hi)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hden_pos : 0 < 2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2) := by linarith
        have hstep : ((L (m + 1)).card : ℝ) / (n.factorial : ℝ)
            ≤ (α_mid / ((m + 1 : ℕ) : ℝ)) * (((L m).card : ℝ) / (n.factorial : ℝ)) := by
          have hdiv := div_le_div_of_nonneg_right hcomb
            (mul_pos (mul_pos hm1_pos hden_pos) hfac_pos).le
          dsimp only [α_mid]
          have h1 : ((m + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
                * ((L (m + 1)).card : ℝ)
                / (((m + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2)) * (n.factorial : ℝ))
              = ((L (m + 1)).card : ℝ) / (n.factorial : ℝ) := by
            field_simp [ne_of_gt hm1_pos, ne_of_gt hden_pos, ne_of_gt hfac_pos]
          have h2 : (n : ℝ) * (s_max : ℝ) ^ 2 * ((L m).card : ℝ)
                / (((m + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2)) * (n.factorial : ℝ))
              = ((n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2)) / ((m + 1 : ℕ) : ℝ))
                * (((L m).card : ℝ) / (n.factorial : ℝ)) := by
            field_simp [ne_of_gt hm1_pos, ne_of_gt hden_pos, ne_of_gt hfac_pos]
          linarith
        have hα_nn : 0 ≤ α_mid := by dsimp only [α_mid]; positivity
        refine le_trans hstep (le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) (le_of_eq ?_))
        have hfac_s : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        rw [hfac_s, pow_succ]
        have hmf_ne : (m.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos m))
        field_simp [ne_of_gt hm1_pos, hmf_ne]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < q_cut := (Finset.mem_Ico.mp hm).2
    have hmul := mul_le_mul_of_nonneg_right (hL_le m hm_lt) (Real.exp_pos (t * (m : ℝ))).le
    refine le_trans hmul (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    have : (m : ℝ) * t = t * (m : ℝ) := mul_comm _ _
    rw [this]; ring
  -- Piece 4: Extreme tail `q_cut ≤ m ≤ n / 2` via `light_large_N2_perm_prob_le`.
  have h4_bound :
      (∑ π ∈ S4, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
        ≤ Real.exp (t * ((n : ℝ) / 2))
            * (((monoEdges σ).card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by
    have hN2_half : ∀ π ∈ S4, (N2 π : ℝ) ≤ (n : ℝ) / 2 := by
      intro π hπ
      have hl : isLight π := (Finset.mem_filter.mp hπ).2.1
      have h2m : 2 * N2 π ≤ n := by
        rw [← card_twoCell_vertices_eq σ (fun w => τ (π w)) hl]
        calc
          (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      have h2mR : 2 * (N2 π : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
      linarith
    have hsum_le : ∑ π ∈ S4, Real.exp (t * (N2 π : ℝ))
        ≤ (S4.card : ℝ) * Real.exp (t * ((n : ℝ) / 2)) := by
      calc
        ∑ π ∈ S4, Real.exp (t * (N2 π : ℝ))
            ≤ ∑ _π ∈ S4, Real.exp (t * ((n : ℝ) / 2)) := Finset.sum_le_sum fun π hπ =>
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hN2_half π hπ) ht)
        _ = (S4.card : ℝ) * Real.exp (t * ((n : ℝ) / 2)) := by simp
    have hprob := light_large_N2_perm_prob_le hqn σ τ hτ
    calc
      (∑ π ∈ S4, Real.exp (t * (N2 π : ℝ))) / (n.factorial : ℝ)
          ≤ Real.exp (t * ((n : ℝ) / 2)) * ((S4.card : ℝ) / (n.factorial : ℝ)) := by
              rw [mul_div_assoc', mul_comm (Real.exp _)]
              exact div_le_div_of_nonneg_right hsum_le hfac_pos.le
      _ ≤ Real.exp (t * ((n : ℝ) / 2))
            * ((((monoEdges σ).card.choose q_cut : ℕ) : ℝ)
                * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) :=
          mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le
      _ = _ := by ring
  -- Combine all four pieces!
  have hdiv := div_le_div_of_nonneg_right hsplit_sum hfac_pos.le
  rw [add_div, add_div, add_div] at hdiv
  linarith

/-- **Direct Profile-Average Engine 2 Exponential-Tilt Bound (`mapsWithProfile b`):**
Transfers `engine2_perm_exp_tilt_bound` identically to uniform `τ ∈ mapsWithProfile b` via
`avg_mapsWithProfile_eq_avg_perm`! -/
theorem engine2_profile_exp_tilt_bound {n k s_max C_max q_cut : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s_max)
    (σ : Fin n → Fin k) (b : Fin k → ℕ) (τ₀ : Fin n → Fin k)
    (hτ₀ : τ₀ ∈ mapsWithProfile (n := n) b)
    (hσ : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hb : ∀ j : Fin k, b j ≤ s_max)
    {t Q_max : ℝ} (ht : 0 ≤ t) (hQpos : 0 < Q_max)
    (hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2)
    (hCq : C_max < q_cut) (hqn : 2 * q_cut < n)
    (hF_pos : 0 < (n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2) :
    let lam : ℝ := ((monoEdges σ).card : ℝ) * ((monoEdges τ₀).card : ℝ) / (n.choose 2 : ℝ)
    let f_den : ℝ := 2 * ((n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
    let α₂ : ℝ := (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
    let α_mid : ℝ := (n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionI 3 σ τ then Real.exp (t * (overlapBadEdges σ τ : ℝ)) else 0)
      / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ Real.exp (α₂ * (Real.exp t - 1))
            / (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ))
        + 2 * Real.exp (t * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
        + (∑ m ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp t) ^ m / (m.factorial : ℝ))
        + Real.exp (t * ((n : ℝ) / 2))
            * (((monoEdges σ).card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by
  have hτ : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max := fun j => by
    rw [(Finset.mem_filter.mp hτ₀).2 j]; exact hb j
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀
    (fun τ => if isRegionI 3 σ τ then Real.exp (t * (overlapBadEdges σ τ : ℝ)) else 0)]
  have hcongr : ∀ π : Equiv.Perm (Fin n),
      (if isRegionI 3 σ (fun v => τ₀ (π v)) then Real.exp (t * (overlapBadEdges σ (fun v => τ₀ (π v)) : ℝ)) else 0)
        = (if ∀ i j : Fin k, overlapMatrix σ (fun w => τ₀ (π w)) i j ≤ 2 then
            Real.exp (t * (overlapBadEdges σ (fun w => τ₀ (π w)) : ℝ)) else 0) := by
    intro π
    have hiff : isRegionI 3 σ (fun v => τ₀ (π v))
        ↔ ∀ i j : Fin k, overlapMatrix σ (fun w => τ₀ (π w)) i j ≤ 2 := by
      unfold isRegionI; constructor <;> (intro h i j; have := h i j; omega)
    simp [hiff]
  simp_rw [hcongr]
  exact engine2_perm_exp_tilt_bound hn hs σ τ₀ hσ hτ ht hQpos hQ_half hCq hqn hF_pos

/-! ### Part 2: Sharp Gaussian-Integral `tiltedZ` Lower Bound, `L²` MGF, & Tame-Profile Mass -/

/-- Exact elementary left-side Gaussian lower bound (`a₀ - u`) around mode `a₀` for `2 * u ≤ a₀`:
`q(a₀) * exp (-(q + 2 / a₀) * u * (u + 1) / 2) ≤ q(a₀ - u)`. -/
theorem tiltedWeight_sub_ge {ν q : ℝ} (hν : 0 < ν) {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (hmode : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀) {u : ℕ} (hu : 2 * u ≤ a₀) :
    tiltedWeight ν q a₀ * Real.exp (-(q + 2 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
      ≤ tiltedWeight ν q (a₀ - u) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by positivity
  have hbase : Real.log ν - Real.log ((a₀ + 1 : ℕ) : ℝ) - q * (a₀ : ℝ) ≤ 0 := by
    have h1 := log_tiltedWeight_step hν q a₀
    have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ + 1)) hmode
    linarith
  have hstep : ∀ j : ℕ, 2 * (j + 1) ≤ a₀ →
      -(q + 2 / (a₀ : ℝ)) * ((j : ℝ) + 1)
        ≤ Real.log (tiltedWeight ν q (a₀ - (j + 1))) - Real.log (tiltedWeight ν q (a₀ - j)) := by
    intro j hj
    have h1 := log_tiltedWeight_step hν q (a₀ - (j + 1))
    have hsub1 : a₀ - (j + 1) + 1 = a₀ - j := by omega
    rw [hsub1] at h1
    have hden_pos : (0 : ℝ) < ((a₀ - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < a₀ - j by omega)
    have hlog_ratio : Real.log ((a₀ + 1 : ℕ) : ℝ) - Real.log ((a₀ - j : ℕ) : ℝ)
        ≤ 2 * ((j : ℝ) + 1) / (a₀ : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hden_pos)]
      have hcast : ((a₀ - j : ℕ) : ℝ) = (a₀ : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hrew : ((a₀ + 1 : ℕ) : ℝ) / ((a₀ - j : ℕ) : ℝ)
          = 1 + ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) := by
        rw [hcast]; push_cast; field_simp [ne_of_gt (show (0 : ℝ) < (a₀ : ℝ) - (j : ℝ) by rw [← hcast]; exact hden_pos)]
        ring
      rw [hrew]
      have hle1 : Real.log (1 + ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ))
          ≤ ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) := by positivity
        exact log_one_add_le (by linarith)
      have hhalf : (a₀ : ℝ) ≤ 2 * ((a₀ - j : ℕ) : ℝ) := by exact_mod_cast (show a₀ ≤ 2 * (a₀ - j) by omega)
      have hle2 : ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) / (a₀ : ℝ) := by
        rw [div_le_div_iff₀ hden_pos ha₀_pos]
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
      exact le_trans hle1 hle2
    have hcast2 : ((a₀ - (j + 1) : ℕ) : ℝ) = (a₀ : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast2] at h1
    have hmul : (q + 2 / (a₀ : ℝ)) * ((j : ℝ) + 1) = q * ((j : ℝ) + 1) + 2 * ((j : ℝ) + 1) / (a₀ : ℝ) := by
      ring
    linarith
  have hlog :
      Real.log (tiltedWeight ν q a₀) + (-(q + 2 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
        ≤ Real.log (tiltedWeight ν q (a₀ - u)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hs := hstep u hu
      have ih' := ih (by omega)
      push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (tiltedWeight_pos hν q (a₀ - u)), Real.exp_add,
      Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
  exact hexp

/-- Decreasing-function integral-sum comparison on `ℕ`:
if `f : ℝ → ℝ` is antitone and continuous on `[0, ∞)`, then for every `R : ℕ`:
`∫ x in (0 : ℝ)..(R : ℝ), f x ≤ ∑ u ∈ Finset.range R, f (u : ℝ)` and
`∑ u ∈ Finset.Icc 1 R, f (u : ℝ) ≤ ∫ x in (0 : ℝ)..(R : ℝ), f x`. -/
private lemma integral_sum_antitone_bounds (f : ℝ → ℝ)
    (hcont : Continuous f) (hanti : AntitoneOn f (Set.Ici 0)) (R : ℕ) :
    (∫ x in (0 : ℝ)..(R : ℝ), f x) ≤ (∑ u ∈ Finset.range R, f (u : ℝ))
    ∧ (∑ u ∈ Finset.Icc 1 R, f (u : ℝ)) ≤ (∫ x in (0 : ℝ)..(R : ℝ), f x) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsplit : ∫ x in (0 : ℝ)..((R + 1 : ℕ) : ℝ), f x
        = (∫ x in (0 : ℝ)..(R : ℝ), f x) + ∫ x in (R : ℝ)..((R : ℝ) + 1), f x := by
      push_cast
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hstep_le : ∫ x in (R : ℝ)..((R : ℝ) + 1), f x ≤ f (R : ℝ) := by
      have h1 : ∫ x in (R : ℝ)..((R : ℝ) + 1), f x ≤ ∫ _x in (R : ℝ)..((R : ℝ) + 1), f (R : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun x hx =>
            hanti (Set.mem_Ici.mpr (Nat.cast_nonneg R))
              (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg R) hx.1)) hx.1
      simpa using h1
    have hstep_ge : f ((R : ℝ) + 1) ≤ ∫ x in (R : ℝ)..((R : ℝ) + 1), f x := by
      have h1 : ∫ _x in (R : ℝ)..((R : ℝ) + 1), f ((R : ℝ) + 1) ≤ ∫ x in (R : ℝ)..((R : ℝ) + 1), f x :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun x hx =>
            hanti (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg R) hx.1))
              (Set.mem_Ici.mpr (by positivity)) hx.2
      simpa using h1
    rw [hsplit, Finset.sum_range_succ]
    have hIcc : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Exact half-line Gaussian integral `∫_0^∞ exp (-a * x^2) = √(π / a) / 2` and truncated lower
bound `√(π / a) / 2 - exp (-a * R^2) / (2 * a * R) ≤ ∫_0^R exp (-a * x^2)` for `a > 0, R > 0`. -/
private lemma half_gaussian_integral_lower {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Real.sqrt (Real.pi / a) / 2 - Real.exp (-a * R ^ 2) / (2 * a * R)
      ≤ ∫ x in (0 : ℝ)..R, Real.exp (-a * x ^ 2) := by
  have hint_all : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hhalf : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / 2 :=
    integral_gaussian_Ioi a
  -- Split `(0, ∞) = (0, R] ∪ (R, ∞)`.
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2)
      = (∫ x in Set.Ioc (0 : ℝ) R, Real.exp (-a * x ^ 2))
        + ∫ x in Set.Ioi R, Real.exp (-a * x ^ 2) := by
    have hun : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hR.le
    rw [← hun]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn
  -- Bound the tail `∫_{R}^∞ exp(-a * x^2) dx ≤ exp(-a * R^2) / (2 * a * R)` via `x / R ≥ 1`.
  have htail : ∫ x in Set.Ioi R, Real.exp (-a * x ^ 2) ≤ Real.exp (-a * R ^ 2) / (2 * a * R) := by
    have hdom : ∀ x ∈ Set.Ioi R, Real.exp (-a * x ^ 2)
        ≤ (x / R) * Real.exp (-a * x ^ 2) := fun x hx => by
      have hxR : 1 ≤ x / R := (one_le_div hR).mpr (Set.mem_Ioi.mp hx).le
      nlinarith [Real.exp_pos (-a * x ^ 2)]
    have hint_dom : MeasureTheory.IntegrableOn (fun x : ℝ => (x / R) * Real.exp (-a * x ^ 2)) (Set.Ioi R) := by
      have h1 : MeasureTheory.IntegrableOn (fun x : ℝ => x * Real.exp (-a * x ^ 2)) (Set.Ioi R) :=
        (integrable_mul_exp_neg_mul_sq ha).integrableOn
      have hrew : (fun x : ℝ => (x / R) * Real.exp (-a * x ^ 2))
          = (fun x : ℝ => (1 / R) * (x * Real.exp (-a * x ^ 2))) := by ext x; ring
      rw [hrew]; exact h1.const_mul (1 / R)
    have hle1 : ∫ x in Set.Ioi R, Real.exp (-a * x ^ 2)
        ≤ ∫ x in Set.Ioi R, (x / R) * Real.exp (-a * x ^ 2) :=
      MeasureTheory.setIntegral_mono_on hint_all.integrableOn hint_dom measurableSet_Ioi hdom
    -- Evaluate `∫_R^∞ (x / R) exp(-a x^2) dx = exp(-a R^2) / (2 a R)` via FTC on `Ioi`.
    let F : ℝ → ℝ := fun x => -Real.exp (-a * x ^ 2) / (2 * a * R)
    have hF_deriv : ∀ x ∈ Set.Ici R, HasDerivAt F ((x / R) * Real.exp (-a * x ^ 2)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
      have h2 := (h1.exp.neg).div_const (2 * a * R)
      convert h2 using 1
      field_simp [ne_of_gt ha, ne_of_gt hR]
    have hF_lim : Tendsto F atTop (nhds 0) := by
      have harg : Tendsto (fun x : ℝ => a * x ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha
      have hexp : Tendsto (fun x : ℝ => Real.exp (-a * x ^ 2)) atTop (nhds 0) := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
        refine h.congr fun x => by simp
      have hdiv := (hexp.neg).div_const (2 * a * R)
      simpa [F] using hdiv
    have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_dom hF_lim
    have hval : 0 - F R = Real.exp (-a * R ^ 2) / (2 * a * R) := by dsimp only [F]; ring
    linarith
  rw [intervalIntegral.integral_of_le hR.le]
  linarith

/-- **Sharp Two-Sided Gaussian-Integral Lower Bound for `tiltedZ`:**
Whenever `0 < q ≤ 1 / 10000`, `100 / q ≤ a₀`, `a₀ + ⌊4 / √q⌋₊ ≤ M`, and `a₀` is a mode of
`tiltedWeight ν q` on `{0, ..., M}`:
`2.4 * (1 / √q) * tiltedWeight ν q a₀ ≤ tiltedZ M ν q`. -/
theorem tiltedZ_sharp_lower {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊4 * (1 / Real.sqrt q)⌋₊ ≤ M) :
    (24 / 10 : ℝ) * (1 / Real.sqrt q) * tiltedWeight ν q a₀ ≤ tiltedZ M ν q := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  set R := ⌊4 * σ₀⌋₊
  have hR_ge : 4 * σ₀ - 1 ≤ (R : ℝ) := by
    have := Nat.lt_floor_add_one (4 * σ₀); linarith
  have hR_le : (R : ℝ) ≤ 4 * σ₀ := Nat.floor_le (by positivity)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have h2R_le : 2 * R ≤ a₀ := by
    have hRreal : (2 * R : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast hRreal
  have ha₀_lt_M : a₀ < M := by
    have h1 : 1 ≤ R := by
      have : (1 : ℝ) ≤ (R : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := hdec a₀ le_rfl ha₀_lt_M
  -- Define Gaussian decay parameter `α := (q + 2 / a₀) / 2 ≤ 0.51 * q`.
  set α : ℝ := (q + 2 / (a₀ : ℝ)) / 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h2a₀ : 2 / (a₀ : ℝ) ≤ q / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h100 : 100 / q ≤ (a₀ : ℝ) := by
      have : 100 / q = 100 * σ₀ ^ 2 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      rw [this]; exact ha₀_lo
    have := mul_le_mul_of_nonneg_left h100 hq0.le
    rw [mul_div_cancel₀ _ (ne_of_gt hq0)] at this; linarith
  have hα_le : α ≤ (51 / 100 : ℝ) * q := by dsimp only [α]; linarith
  -- Sum over `[a₀ - R, a₀ + R] ⊆ range (M + 1)`:
  have hsub_range : Finset.Icc (a₀ - R) (a₀ + R) ⊆ Finset.range (M + 1) := by
    intro a ha; simp only [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
  have hpart : Finset.Icc (a₀ - R) (a₀ + R) = Finset.Ico (a₀ - R) a₀ ∪ Finset.Icc a₀ (a₀ + R) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico (a₀ - R) a₀) (Finset.Icc a₀ (a₀ + R)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hZ_ge_win :
      (∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ - u))
        + (∑ u ∈ Finset.range (R + 1), tiltedWeight ν q (a₀ + u))
        ≤ tiltedZ M ν q := by
    have hleft : ∑ a ∈ Finset.Ico (a₀ - R) a₀, tiltedWeight ν q a
        = ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ - u) := by
      refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_Icc]; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := Finset.mem_Ico.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Ico.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega
      · intro u hu
        have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
      · intro a ha
        have ha' := Finset.mem_Ico.mp ha
        have : a₀ - (a₀ - a) = a := by omega
        rw [this]
    have hright : ∑ a ∈ Finset.Icc a₀ (a₀ + R), tiltedWeight ν q a
        = ∑ u ∈ Finset.range (R + 1), tiltedWeight ν q (a₀ + u) := by
      refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega
      · intro u hu
        have hu' := Finset.mem_range.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · intro a ha
        have ha' := Finset.mem_Icc.mp ha
        have : a₀ + (a - a₀) = a := by omega
        rw [this]
    calc
      (∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ - u))
          + (∑ u ∈ Finset.range (R + 1), tiltedWeight ν q (a₀ + u))
        = ∑ a ∈ Finset.Icc (a₀ - R) (a₀ + R), tiltedWeight ν q a := by
            rw [hpart, Finset.sum_union hdisj, hleft, hright]
      _ ≤ tiltedZ M ν q := Finset.sum_le_sum_of_subset_of_nonneg hsub_range
            fun a _ _ => (tiltedWeight_pos hν q a).le
  -- Bound each side from below by `q(a₀) * (∫_0^R exp(-α x^2) dx - 1)`!
  have hqa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
  have hgauss_sum : (∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2
      ≤ ∑ u ∈ Finset.Icc 1 R, Real.exp (-α * ((u : ℝ) + 1) ^ 2) := by
    have hcmp := (integral_sum_antitone_bounds (fun x => Real.exp (-α * x ^ 2))
      (by fun_prop) (fun x hx y hy hxy => Real.exp_le_exp.mpr (by
        have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
        have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
        nlinarith)) (R + 1)).1
    have hint_mono : ∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)
        ≤ ∫ x in (0 : ℝ)..((R + 1 : ℕ) : ℝ), Real.exp (-α * x ^ 2) := by
      have hsplit : ∫ x in (0 : ℝ)..((R + 1 : ℕ) : ℝ), Real.exp (-α * x ^ 2)
          = (∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2))
            + ∫ x in (R : ℝ)..((R : ℝ) + 1), Real.exp (-α * x ^ 2) := by
        push_cast
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (-α * x ^ 2)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (-α * x ^ 2)).intervalIntegrable _ _)).symm
      have hnn : 0 ≤ ∫ x in (R : ℝ)..((R : ℝ) + 1), Real.exp (-α * x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      linarith
    have hR1_nat : 1 ≤ R := by
      have : (1 : ℝ) ≤ (R : ℝ) := by linarith
      exact_mod_cast this
    have hshift : ∑ u ∈ Finset.range (R + 1), Real.exp (-α * (u : ℝ) ^ 2)
        = 1 + Real.exp (-α * (1 : ℝ) ^ 2) + ∑ u ∈ Finset.Icc 1 (R - 1), Real.exp (-α * ((u : ℝ) + 1) ^ 2) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
      have hbij : ∑ k ∈ Finset.range R, Real.exp (-α * ((k + 1 : ℕ) : ℝ) ^ 2)
          = Real.exp (-α * (1 : ℝ) ^ 2) + ∑ u ∈ Finset.Icc 1 (R - 1), Real.exp (-α * ((u : ℝ) + 1) ^ 2) := by
        have hReq : R = (R - 1) + 1 := by omega
        conv_lhs => rw [hReq]
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.cast_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; dsimp only at h; omega
        · intro u hu
          have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
          exact ⟨u - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k _; push_cast; ring
      rw [hbij]; ring
    have hle_Icc : ∑ u ∈ Finset.Icc 1 (R - 1), Real.exp (-α * ((u : ℝ) + 1) ^ 2)
        ≤ ∑ u ∈ Finset.Icc 1 R, Real.exp (-α * ((u : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
        simp only [Finset.mem_Icc] at hu ⊢; omega) (fun _ _ _ => (Real.exp_pos _).le)
    have h1_exp : Real.exp (-α * (1 : ℝ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [hcmp, hint_mono, hshift, hle_Icc, h1_exp]
  have hgauss_sum2 : (∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2
      ≤ ∑ u ∈ Finset.Icc 1 R, Real.exp (-α * (u : ℝ) * ((u : ℝ) + 1)) := by
    refine le_trans hgauss_sum (Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_)
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    nlinarith
  have hleft_ge : tiltedWeight ν q a₀ * ((∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2)
      ≤ ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ - u) := by
    calc
      tiltedWeight ν q a₀ * ((∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2)
          ≤ tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc 1 R, Real.exp (-α * (u : ℝ) * ((u : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hgauss_sum2 hqa₀_pos.le
      _ = ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q a₀ * Real.exp (-α * (u : ℝ) * ((u : ℝ) + 1)) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ - u) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huR : u ≤ R := (Finset.mem_Icc.mp hu).2
            have hge := tiltedWeight_sub_ge hν ha₀_pos hmode_r (u := u) (by omega)
            refine le_trans ?_ hge
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hqa₀_pos.le
            dsimp only [α]; ring_nf; rfl
  have hright_ge : tiltedWeight ν q a₀ * ((∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 1)
      ≤ ∑ u ∈ Finset.range (R + 1), tiltedWeight ν q (a₀ + u) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hbij : ∑ u ∈ Finset.range R, tiltedWeight ν q (a₀ + (u + 1))
        = ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ + u) := by
      refine Finset.sum_nbij (fun u => u + 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_range] at hu; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro u hu
        have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨u - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsum_r : tiltedWeight ν q a₀ * ((∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2)
        ≤ ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ + u) := by
      calc
        tiltedWeight ν q a₀ * ((∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 2)
            ≤ tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc 1 R, Real.exp (-α * (u : ℝ) * ((u : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hgauss_sum2 hqa₀_pos.le
        _ = ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q a₀ * Real.exp (-α * (u : ℝ) * ((u : ℝ) + 1)) :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ u ∈ Finset.Icc 1 R, tiltedWeight ν q (a₀ + u) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have hge := tiltedWeight_add_ge hν ha₀_pos hmode_l u
              refine le_trans ?_ hge
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hqa₀_pos.le
              dsimp only [α]
              have hu_nn : (0 : ℝ) ≤ (u : ℝ) * ((u : ℝ) + 1) := by positivity
              have ha_pos : (0 : ℝ) ≤ 1 / (a₀ : ℝ) := by positivity
              have h12 : 1 / (a₀ : ℝ) ≤ 2 / (a₀ : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg a₀)
              have h1 : (q + 1 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) + 1))
                  ≤ (q + 2 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hu_nn
              linarith
    linarith
  -- Plug in `half_gaussian_integral_lower`:
  have hint_lo := half_gaussian_integral_lower hα_pos hR_pos
  have hsqrt_ge : (248 / 100 : ℝ) * σ₀ ≤ Real.sqrt (Real.pi / α) := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hdiv : (248 / 100 : ℝ) ^ 2 * σ₀ ^ 2 ≤ Real.pi / α := by
      rw [le_div_iff₀ hα_pos]
      have hqσ : q * σ₀ ^ 2 = 1 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      have hmul : α * σ₀ ^ 2 ≤ 51 / 100 := by
        have := mul_le_mul_of_nonneg_right hα_le (sq_nonneg σ₀)
        linarith
      nlinarith only [hpi, hmul, hα_pos, hσ₀_pos]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hmp : ((248 / 100 : ℝ) * σ₀) ^ 2 = (248 / 100 : ℝ) ^ 2 * σ₀ ^ 2 := mul_pow _ _ 2
    linarith
  have htail_le : Real.exp (-α * (R : ℝ) ^ 2) / (α * (R : ℝ)) ≤ (2 / 100 : ℝ) * σ₀ := by
    have hα_ge : q / 2 ≤ α := by dsimp only [α]; linarith [show (0 : ℝ) ≤ 2 / (a₀ : ℝ) by positivity]
    have hR_ge3 : 3 * σ₀ ≤ (R : ℝ) := by linarith
    have hαR2 : (4 : ℝ) ≤ α * (R : ℝ) ^ 2 := by
      have hqσ : q * σ₀ ^ 2 = 1 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      have h1 : (9 / 2 : ℝ) ≤ (q / 2) * (3 * σ₀) ^ 2 := by
        have : (q / 2) * (3 * σ₀) ^ 2 = (9 / 2 : ℝ) * (q * σ₀ ^ 2) := by ring
        linarith
      have h2 : (q / 2) * (3 * σ₀) ^ 2 ≤ α * (R : ℝ) ^ 2 :=
        mul_le_mul hα_ge (pow_le_pow_left₀ (by positivity) hR_ge3 2) (by positivity) hα_pos.le
      linarith
    have hexp_le : Real.exp (-α * (R : ℝ) ^ 2) ≤ 1 / 50 := by
      refine le_trans (Real.exp_le_exp.mpr (by linarith : -α * (R : ℝ) ^ 2 ≤ -4)) ?_
      rw [Real.exp_neg]
      have he4 : (50 : ℝ) ≤ Real.exp 4 := by
        have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h1]; have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (729 / 100 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith only [he]
        have h3 : (50 : ℝ) ≤ ((Real.exp 1) ^ 2) ^ 2 := by nlinarith only [h2]
        linarith [show ((Real.exp 1) ^ 2) ^ 2 = (Real.exp 1) ^ 4 by ring]
      rw [one_div]; exact inv_anti₀ (by norm_num) he4
    have hαR_ge : (3 / 2 : ℝ) / σ₀ ≤ α * (R : ℝ) := by
      have hqσ : q * σ₀ = 1 / σ₀ := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      have h1 : (q / 2) * (3 * σ₀) ≤ α * (R : ℝ) :=
        mul_le_mul hα_ge hR_ge3 (by positivity) hα_pos.le
      have h2 : (q / 2) * (3 * σ₀) = (3 / 2 : ℝ) / σ₀ := by
        calc (q / 2) * (3 * σ₀) = (3 / 2 : ℝ) * (q * σ₀) := by ring
          _ = (3 / 2 : ℝ) * (1 / σ₀) := by rw [hqσ]
          _ = (3 / 2 : ℝ) / σ₀ := by ring
      linarith
    rw [div_le_iff₀ (mul_pos hα_pos hR_pos)]
    have h1 : (2 / 100 : ℝ) * σ₀ * ((3 / 2 : ℝ) / σ₀) = 3 / 100 := by field_simp [ne_of_gt hσ₀_pos]
    have h2 : (2 / 100 : ℝ) * σ₀ * ((3 / 2 : ℝ) / σ₀) ≤ (2 / 100 : ℝ) * σ₀ * (α * (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hαR_ge (by positivity)
    linarith
  have h2int : (243 / 100 : ℝ) * σ₀ ≤ 2 * (∫ x in (0 : ℝ)..(R : ℝ), Real.exp (-α * x ^ 2)) - 3 := by
    have htail2 : Real.exp (-α * (R : ℝ) ^ 2) / (α * (R : ℝ))
        = 2 * (Real.exp (-α * (R : ℝ) ^ 2) / (2 * α * (R : ℝ))) := by
      field_simp [ne_of_gt hα_pos, ne_of_gt hR_pos]
    linarith
  have hZ_comb : tiltedWeight ν q a₀ * ((243 / 100 : ℝ) * σ₀) ≤ tiltedZ M ν q := by
    have h1 := mul_le_mul_of_nonneg_left h2int hqa₀_pos.le
    linarith [hZ_ge_win, hleft_ge, hright_ge]
  have h24 : (24 / 10 : ℝ) * σ₀ * tiltedWeight ν q a₀ ≤ tiltedWeight ν q a₀ * ((243 / 100 : ℝ) * σ₀) := by
    have : (24 / 10 : ℝ) * σ₀ ≤ (243 / 100 : ℝ) * σ₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_right this hqa₀_pos.le
    linarith
  exact le_trans h24 hZ_comb

/-- **Quadratic-Exponential MGF Bound for `tiltedPMF` (`L²` Budget Engine):**
Under the same interior-mode hypotheses as `tiltedZ_sharp_lower`,
`∑_{a=0}^M tiltedPMF M ν q a * exp ((q / 4) * (a - a₀)^2) ≤ 3 / 2`. -/
theorem tiltedPMF_exp_quad_mgf_le {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊4 * (1 / Real.sqrt q)⌋₊ ≤ M) :
    ∑ a ∈ Finset.range (M + 1), tiltedPMF M ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
      ≤ 3 / 2 := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hZ_lo := tiltedZ_sharp_lower hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hqa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
  have hR1 : 1 ≤ ⌊4 * σ₀⌋₊ := by
    have : (1 : ℝ) ≤ (⌊4 * σ₀⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * σ₀)]
    exact_mod_cast this
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := hdec a₀ le_rfl (by omega)
  have hmode_l : 1 ≤ a₀ → tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := fun h => by
    have := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel h] at this
  -- Bound `∑_{v=1}^N exp(-q/4 * v^2) ≤ ∫_0^∞ exp(-q/4 * x^2) dx = √π * σ₀`.
  have hsum_gauss_le : ∀ N : ℕ, ∑ v ∈ Finset.Icc 1 N, Real.exp (-(q / 4) * (v : ℝ) ^ 2)
      ≤ Real.sqrt Real.pi * σ₀ := fun N => by
    have h1 := (integral_sum_antitone_bounds (fun x => Real.exp (-(q / 4) * x ^ 2))
      (by fun_prop) (fun x hx y hy hxy => Real.exp_le_exp.mpr (by
        have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
        have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
        nlinarith)) N).2
    have hint_all : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(q / 4) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have hhalf : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q / 4) * x ^ 2) = Real.sqrt (Real.pi / (q / 4)) / 2 :=
      integral_gaussian_Ioi (q / 4)
    have hle_half : ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-(q / 4) * x ^ 2)
        ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q / 4) * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      exact MeasureTheory.setIntegral_mono_set hint_all.integrableOn
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun x hx => hx.1)
    have hsimp : Real.sqrt (Real.pi / (q / 4)) / 2 = Real.sqrt Real.pi * σ₀ := by
      have hrew : Real.pi / (q / 4) = 4 * Real.pi * σ₀ ^ 2 := by
        rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hσ₀_pos.le, show Real.sqrt 4 = 2 by norm_num]
      ring
    linarith
  -- Split `range (M + 1) = {a₀} ∪ Ico 0 a₀ ∪ Icc (a₀ + 1) M`.
  have hpart : Finset.range (M + 1) = insert a₀ (Finset.range a₀ ∪ Finset.Icc (a₀ + 1) M) := by
    ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hnot : a₀ ∉ Finset.range a₀ ∪ Finset.Icc (a₀ + 1) M := by
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range a₀) (Finset.Icc (a₀ + 1) M) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hrew_num :
      ∑ a ∈ Finset.range (M + 1), tiltedPMF M ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
        = (∑ a ∈ Finset.range (M + 1), tiltedWeight ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2))
            / tiltedZ M ν q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [tiltedPMF, hle, ↓reduceIte, div_mul_eq_mul_div]
  rw [hrew_num, div_le_iff₀ hZ_pos]
  conv_lhs => rw [hpart, Finset.sum_insert hnot, Finset.sum_union hdisj]
  -- Bound each tail sum by `q(a₀) * exp(q / 4) * (1 + √π * σ₀)`!
  have htail_bound : ∀ (N : ℕ),
      ∑ u ∈ Finset.Icc 1 N, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) * Real.exp ((q / 4) * (u : ℝ) ^ 2)
        ≤ Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀) := fun N => by
    have hterm : ∀ u ∈ Finset.Icc 1 N,
        Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) * Real.exp ((q / 4) * (u : ℝ) ^ 2)
          = Real.exp (q / 4) * Real.exp (-(q / 4) * ((u - 1 : ℕ) : ℝ) ^ 2) := fun u hu => by
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hu1, Nat.cast_one]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases N with _ | N'
    · simp; positivity
    · have hbij : ∑ u ∈ Finset.Icc 1 (N' + 1), Real.exp (-(q / 4) * ((u - 1 : ℕ) : ℝ) ^ 2)
          = 1 + ∑ v ∈ Finset.Icc 1 N', Real.exp (-(q / 4) * (v : ℝ) ^ 2) := by
        have hI : Finset.Icc 1 (N' + 1) = insert 1 (Finset.Icc 2 (N' + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        simp only [Nat.sub_self, Nat.cast_zero, sq, mul_zero, Real.exp_zero]
        congr 1
        refine Finset.sum_nbij (fun u => u - 1) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
        · intro a h1 b h2 heq
          have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
          dsimp only at heq; omega
        · intro v hv; have hv' := Finset.mem_Icc.mp (Finset.mem_coe.mp hv)
          exact ⟨v + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij]; linarith [hsum_gauss_le N']
  have hleft_le : ∑ a ∈ Finset.range a₀, tiltedWeight ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
      ≤ tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)) := by
    have hbij : ∑ a ∈ Finset.range a₀, tiltedWeight ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
        = ∑ u ∈ Finset.Icc 1 a₀, tiltedWeight ν q (a₀ - u) * Real.exp ((q / 4) * (u : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := Finset.mem_range.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_range.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega
      · intro u hu; have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        have hsub : a₀ - (a₀ - a) = a := by omega
        rw [hsub, Nat.cast_sub ha'.le]; congr 2; ring
    rw [hbij]
    calc
      ∑ u ∈ Finset.Icc 1 a₀, tiltedWeight ν q (a₀ - u) * Real.exp ((q / 4) * (u : ℝ) ^ 2)
          ≤ ∑ u ∈ Finset.Icc 1 a₀, (tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)))
              * Real.exp ((q / 4) * (u : ℝ) ^ 2) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
              (tiltedWeight_sub_le hν hq0.le a₀ hmode_l u (Finset.mem_Icc.mp hu).2) (Real.exp_pos _).le
      _ = tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc 1 a₀,
              Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) * Real.exp ((q / 4) * (u : ℝ) ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
      _ ≤ tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)) :=
            mul_le_mul_of_nonneg_left (htail_bound a₀) hqa₀_pos.le
  have hright_le : ∑ a ∈ Finset.Icc (a₀ + 1) M, tiltedWeight ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
      ≤ tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)) := by
    have hbij : ∑ a ∈ Finset.Icc (a₀ + 1) M, tiltedWeight ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)
        = ∑ u ∈ Finset.Icc 1 (M - a₀), tiltedWeight ν q (a₀ + u) * Real.exp ((q / 4) * (u : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega
      · intro u hu; have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · intro a ha
        have ha' := Finset.mem_Icc.mp ha
        have hadd : a₀ + (a - a₀) = a := by omega
        rw [hadd, Nat.cast_sub (by omega)]
    rw [hbij]
    calc
      ∑ u ∈ Finset.Icc 1 (M - a₀), tiltedWeight ν q (a₀ + u) * Real.exp ((q / 4) * (u : ℝ) ^ 2)
          ≤ ∑ u ∈ Finset.Icc 1 (M - a₀), (tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)))
              * Real.exp ((q / 4) * (u : ℝ) ^ 2) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
              (tiltedWeight_add_le hν hq0.le a₀ hmode_r u) (Real.exp_pos _).le
      _ = tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc 1 (M - a₀),
              Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) * Real.exp ((q / 4) * (u : ℝ) ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
      _ ≤ tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)) :=
            mul_le_mul_of_nonneg_left (htail_bound (M - a₀)) hqa₀_pos.le
  -- Combine numerical bounds: `1 + 2 * exp(1/40000) * (1 + √π * σ₀) ≤ 3.6 * σ₀ = (3/2) * 2.4 * σ₀`!
  have hexp_q4 : Real.exp (q / 4) ≤ 1001 / 1000 := by
    have h1 := exp_quad_upper_on_interval (u := q / 4) (by linarith)
    nlinarith
  have hsqrt_pi : Real.sqrt Real.pi ≤ 1775 / 1000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith [Real.pi_lt_d4]
  have hnum_le : 1 + 2 * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)) ≤ (36 / 10 : ℝ) * σ₀ := by
    have h1 : 1 + Real.sqrt Real.pi * σ₀ ≤ (1785 / 1000 : ℝ) * σ₀ := by nlinarith
    have h2 : Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)
        ≤ (1001 / 1000 : ℝ) * ((1785 / 1000 : ℝ) * σ₀) :=
      mul_le_mul hexp_q4 h1 (by positivity) (by positivity)
    nlinarith
  have hcenter : tiltedWeight ν q a₀ * Real.exp ((q / 4) * ((a₀ : ℝ) - (a₀ : ℝ)) ^ 2) = tiltedWeight ν q a₀ := by
    simp
  rw [hcenter]
  have htot : tiltedWeight ν q a₀ + tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀))
      + tiltedWeight ν q a₀ * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀))
      ≤ (3 / 2 : ℝ) * ((24 / 10 : ℝ) * σ₀ * tiltedWeight ν q a₀) := by
    have hfac : tiltedWeight ν q a₀ * (1 + 2 * (Real.exp (q / 4) * (1 + Real.sqrt Real.pi * σ₀)))
        ≤ tiltedWeight ν q a₀ * ((36 / 10 : ℝ) * σ₀) :=
      mul_le_mul_of_nonneg_left hnum_le hqa₀_pos.le
    linarith
  nlinarith

/-- **Exact Finite `G(n, M)` Tame-Profile Mass Bound (Paper 13 Lemma A(2)):**
Connects `G(n, M)` directly to `tiltedPMF n ν p̃` via discrete log-concavity of `F ↦ C(N - F, M)`
at anchor `x₀ = ⌊n * (n / k - 1) / 2⌋₊` and slope `p̃ = -log (1 - M / (N - x₀))`!
For any `n ≥ 2`, `1 ≤ k`, `M < N = C(n, 2)`, and any `ν > 0` with `p_eff := M / (N - x₀) < 1`:
letting `A := tameColorings n k t_cap (2 * k / q_eff)` and
`P_bad := ∑_{α ∉ tame, ∑ α = n} ∏_c tiltedPMF n ν q_eff (α c)`:
if `P_bad < sumProb n k (tiltedPMF n ν q_eff) n`, then
`(E_{G(n, M)}[Y_all] - E_{G(n, M)}[Y_tame]) / E_{G(n, M)}[Y_tame]`
`≤ exp (err_tame) * P_bad / (sumProb n k (tiltedPMF n ν q_eff) n - P_bad)`. -/
theorem gnm_tame_mass_ratio_bound {n M k : ℕ} {t_cap L2_cap ν : ℝ}
    (hk : 1 ≤ k) (hν : 0 < ν) (_hL2 : 0 ≤ L2_cap)
    (hx0_lt : Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) + M < n.choose 2)
    (hFmax_lt : Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) + Nat.ceil (L2_cap / 2) + 1 + M < n.choose 2) :
    let N := n.choose 2
    let x₀ := Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)
    let p_eff : ℝ := (M : ℝ) / ((N - x₀ : ℕ) : ℝ)
    let q_eff : ℝ := -Real.log (1 - p_eff)
    let F_hi := x₀ + Nat.ceil (L2_cap / 2) + 1
    let err : ℝ := (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2
        / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))
    let isTameProf : (Fin k → ℕ) → Prop := fun α =>
      (∀ c : Fin k, |(α c : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
      (∑ c : Fin k, ((α c : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap
    let P_tot := sumProb n k (tiltedPMF n ν q_eff) n
    let P_bad := ∑ α ∈ ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun α => ∑ c : Fin k, (α c : ℕ) = n ∧ ¬ isTameProf (fun c => (α c : ℕ)))),
        ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
    gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ Real.exp err * (P_bad / (P_tot - P_bad))
          * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ∨ P_tot ≤ P_bad := by
  intro N x₀ p_eff q_eff F_hi err isTameProf P_tot P_bad
  by_cases hP : P_tot ≤ P_bad
  · right; exact hP
  · left
    push Not at hP
    have hNx0_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x₀ by omega)
    have hNFm_pos : (0 : ℝ) < ((N - F_hi - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - F_hi - M by omega)
    have hp1 : p_eff < 1 := by
      dsimp only [p_eff]; rw [div_lt_one hNx0_pos]; exact_mod_cast (show M < N - x₀ by omega)
    have h1peff : 0 < 1 - p_eff := by linarith
    have hP0_pos : (0 : ℝ) < (((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    set P₀ : ℝ := (((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
    -- Helper: exact `F(σ) = n*(n/k - 1)/2 + (1/2) * ∑ (a_i - n/k)^2` so `x₀ ≤ F(σ)` ALWAYS!
    have hF_ident : ∀ σ : Fin n → Fin k,
        ((monoEdges σ).card : ℝ)
          = (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2
            + (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 := by
      intro σ
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
        exact_mod_cast sum_card_colorClassFinset σ
      rw [card_monoEdges, Nat.cast_sum]
      have h1 : ∑ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
          = (1 / 2 : ℝ) * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 - (n : ℝ) / 2 := by
        have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
            = (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) ^ 2 - (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) := by
          intro c; rw [choose_two_cast]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
      have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) ^ 2 / (k : ℝ) := by
        have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
            = ((colorClassFinset σ c).card : ℝ) ^ 2
              - 2 * ((n : ℝ) / (k : ℝ)) * ((colorClassFinset σ c).card : ℝ)
              + ((n : ℝ) / (k : ℝ)) ^ 2 := fun c => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hk_pos]; ring
      rw [h1, h2]; field_simp [ne_of_gt hk_pos]; ring
    have hF_ge_x0 : ∀ σ : Fin n → Fin k, x₀ ≤ (monoEdges σ).card := by
      intro σ
      have hid := hF_ident σ
      have hsq : 0 ≤ ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hge : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 ≤ ((monoEdges σ).card : ℝ) := by linarith
      dsimp only [x₀]
      by_cases hneg : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 ≤ 0
      · rw [Nat.floor_eq_zero.mpr (by linarith)]; exact Nat.zero_le _
      · exact Nat.floor_le_of_le hge
    -- Global upper bound: `P_{G(n, M)}(σ proper) ≤ P₀ * (1 - p_eff)^(F(σ) - x₀)`!
    have hupper_pt : ∀ σ : Fin n → Fin k,
        gnmProb n M (fun G => isProperMap G σ)
          ≤ P₀ * (1 - p_eff) ^ ((monoEdges σ).card - x₀) := by
      intro σ
      rw [gnmProb_isProperMap, ← card_monoEdges σ]
      have hge := hF_ge_x0 σ
      have hch_sub : (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ)
          ≤ (1 - p_eff) ^ ((monoEdges σ).card - x₀) := by
        have hidx : N - (monoEdges σ).card = (N - x₀) - ((monoEdges σ).card - x₀) := by omega
        rw [hidx]
        exact choose_sub_div_choose_le_pow (by omega) (by omega) _
      have hNx0_ch_pos : (0 : ℝ) < (((N - x₀).choose M : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hN_ch_pos : (0 : ℝ) < (N.choose M : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hmul := mul_le_mul_of_nonneg_left hch_sub hP0_pos.le
      dsimp only [P₀] at hmul ⊢
      have hcancel : (((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
            * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ))
          = (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (N.choose M : ℝ) := by
        field_simp [ne_of_gt hNx0_ch_pos, ne_of_gt hN_ch_pos]
      linarith
    -- Uniform lower bound on `tameColorings`: `P₀ * exp(-err) * (1 - p_eff)^(F(σ) - x₀) ≤ P(σ proper)`!
    have hlower_pt : ∀ σ ∈ tameColorings n k t_cap L2_cap,
        P₀ * Real.exp (-err) * (1 - p_eff) ^ ((monoEdges σ).card - x₀)
          ≤ gnmProb n M (fun G => isProperMap G σ) := by
      intro σ hσ
      have hge := hF_ge_x0 σ
      have hL2_σ := (Finset.mem_filter.mp hσ).2.2
      have hF_le : (monoEdges σ).card ≤ F_hi := by
        have hid := hF_ident σ
        have hceil : L2_cap / 2 ≤ (Nat.ceil (L2_cap / 2) : ℝ) := Nat.le_ceil _
        have hfl : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 < (x₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hR : ((monoEdges σ).card : ℝ) ≤ (F_hi : ℝ) := by
          dsimp only [F_hi]; push_cast; linarith
        exact_mod_cast hR
      rw [gnmProb_isProperMap, ← card_monoEdges σ]
      set d := (monoEdges σ).card - x₀
      -- Compare `C(N - x₀ - d, M) / C(N - x₀, M)` directly with `(1 - M / (N - F_hi))^d`!
      have hch_ge : (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ d
          ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ) := by
        have hidx : N - (monoEdges σ).card = (N - x₀) - d := by dsimp only [d]; omega
        rw [hidx]
        -- Induction on `d ≤ F_hi - x₀`!
        have hind : ∀ r : ℕ, r ≤ F_hi - x₀ →
            (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ r
              ≤ (((N - x₀ - r).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ) := by
          intro r
          induction r with
          | zero => intro _; simp [ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega : M ≤ N - x₀)))]
          | succ r ih =>
            intro hr
            have hA : M ≤ N - x₀ - (r + 1) := by omega
            have hstep_id : ((N - x₀ - r - M : ℕ) : ℝ) * (((N - x₀ - r).choose M : ℕ) : ℝ)
                = ((N - x₀ - r : ℕ) : ℝ) * (((N - x₀ - (r + 1)).choose M : ℕ) : ℝ) := by
              have h1 := Nat.choose_succ_right_eq (N - x₀ - (r + 1)) (N - x₀ - (r + 1) - M)
              -- Direct Pascal absorption: `(A + 1 - M) * C(A + 1, M) = (A + 1) * C(A, M)`.
              have habs : ∀ A : ℕ, M ≤ A → (A + 1 - M) * (A + 1).choose M = (A + 1) * A.choose M := fun A hAM => by
                have hs1 := (Nat.choose_symm (Nat.le_succ_of_le hAM)).symm
                have hs2 := (Nat.choose_symm hAM).symm
                have hsc : A + 1 - M = (A - M) + 1 := by omega
                rw [hs1, hs2, hsc]; linarith [Nat.add_one_mul_choose_eq A (A - M)]
              have h2 := habs (N - x₀ - (r + 1)) hA
              have heq : N - x₀ - (r + 1) + 1 = N - x₀ - r := by omega
              rw [heq] at h2; exact_mod_cast h2
            have hAr_pos : (0 : ℝ) < ((N - x₀ - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x₀ - r by omega)
            have hNF_pos : (0 : ℝ) < ((N - F_hi : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - F_hi by omega)
            have hfrac_ge : 1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ 1 - (M : ℝ) / ((N - x₀ - r : ℕ) : ℝ) := by
              have hleA : ((N - F_hi : ℕ) : ℝ) ≤ ((N - x₀ - r : ℕ) : ℝ) := by exact_mod_cast (show N - F_hi ≤ N - x₀ - r by omega)
              linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNF_pos hleA]
            have hstep_div : (1 - (M : ℝ) / ((N - x₀ - r : ℕ) : ℝ))
                  * ((((N - x₀ - r).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ))
                = (((N - x₀ - (r + 1)).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ) := by
              have hsubR : ((N - x₀ - r - M : ℕ) : ℝ) = ((N - x₀ - r : ℕ) : ℝ) - (M : ℝ) :=
                Nat.cast_sub (by omega)
              have hNx0_ch_ne : (((N - x₀).choose M : ℕ) : ℝ) ≠ 0 :=
                ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
              rw [mul_div_assoc', div_eq_div_iff hNx0_ch_ne hNx0_ch_ne]
              have h1 : (1 - (M : ℝ) / ((N - x₀ - r : ℕ) : ℝ)) * (((N - x₀ - r).choose M : ℕ) : ℝ)
                  = (((N - x₀ - (r + 1)).choose M : ℕ) : ℝ) := by
                rw [one_sub_div (ne_of_gt hAr_pos), ← hsubR, div_mul_eq_mul_div, hstep_id,
                    mul_div_cancel_left₀ _ (ne_of_gt hAr_pos)]
              rw [h1]
            have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ) := by
              rw [sub_nonneg, div_le_one hNF_pos]; exact_mod_cast (show M ≤ N - F_hi by omega)
            rw [pow_succ']
            calc
              (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) * (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ r
                  ≤ (1 - (M : ℝ) / ((N - x₀ - r : ℕ) : ℝ))
                      * ((((N - x₀ - r).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ)) :=
                    mul_le_mul hfrac_ge (ih (by omega)) (pow_nonneg hbase_nn r) (le_trans hbase_nn hfrac_ge)
              _ = _ := hstep_div
        exact hind d (by dsimp only [d]; omega)
      -- Now bound `(1 - p_eff)^d / (1 - M / (N - F_hi))^d ≤ exp(err)`!
      have hNF_pos : (0 : ℝ) < ((N - F_hi : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - F_hi by omega)
      have h1F_pos : 0 < 1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one hNF_pos]; exact_mod_cast (show M < N - F_hi by omega)
      have hrat_le : (1 - p_eff) / (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ))
          ≤ Real.exp ((M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))) := by
        have hgap : (1 - p_eff) / (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ))
            = 1 + (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ)) := by
          dsimp only [p_eff]
          have h1 : ((N - F_hi - M : ℕ) : ℝ) = ((N - F_hi : ℕ) : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
          have h2 : ((N - x₀ : ℕ) : ℝ) - ((N - F_hi : ℕ) : ℝ) = ((F_hi - x₀ : ℕ) : ℝ) := by
            have hnat : (N - F_hi) + (F_hi - x₀) = N - x₀ := by omega
            have hR : ((N - F_hi : ℕ) : ℝ) + ((F_hi - x₀ : ℕ) : ℝ) = ((N - x₀ : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          rw [h1]
          have hsub_ne : ((N - F_hi : ℕ) : ℝ) - (M : ℝ) ≠ 0 := by rw [← h1]; exact ne_of_gt hNFm_pos
          field_simp [ne_of_gt hNx0_pos, ne_of_gt hNF_pos, hsub_ne]
          nlinarith [h2]
        rw [hgap]
        linarith [Real.add_one_le_exp ((M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ)))]
      have hpow_le : (1 - p_eff) ^ d / (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ d ≤ Real.exp err := by
        rw [← div_pow]
        refine le_trans (pow_le_pow_left₀ (div_nonneg h1peff.le h1F_pos.le) hrat_le d) ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        have hd_le : (d : ℝ) ≤ ((F_hi - x₀ : ℕ) : ℝ) := by exact_mod_cast (show d ≤ F_hi - x₀ by dsimp only [d]; omega)
        dsimp only [err]
        have h1 : (d : ℝ) * ((M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ)))
            ≤ ((F_hi - x₀ : ℕ) : ℝ) * ((M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hd_le (by positivity)
        linarith [show ((F_hi - x₀ : ℕ) : ℝ) * ((M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ)))
            = (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2 / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ)) by ring]
      have hexp_ge : Real.exp (-err) * (1 - p_eff) ^ d ≤ (1 - (M : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ d := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos err)]
        exact (div_le_iff₀ (pow_pos h1F_pos d)).mp hpow_le |> fun h => by linarith
      have hNx0_ch_pos : (0 : ℝ) < (((N - x₀).choose M : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hN_ch_pos : (0 : ℝ) < (N.choose M : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hmul := mul_le_mul_of_nonneg_left (le_trans hexp_ge hch_ge) hP0_pos.le
      dsimp only [P₀] at hmul ⊢
      have hcancel : (((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
            * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ))
          = (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (N.choose M : ℝ) := by
        field_simp [ne_of_gt hNx0_ch_pos, ne_of_gt hN_ch_pos]
      linarith
    -- Now sum `hupper_pt` over `univ \ tameColorings` and `hlower_pt` over `tameColorings`!
    set A := tameColorings n k t_cap L2_cap
    set C_scale : ℝ := P₀ / (1 - p_eff) ^ x₀ * ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k)
    have hC_pos : 0 < C_scale := by
      dsimp only [C_scale]
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hZ : 0 < tiltedZ n ν q_eff := tiltedZ_pos n hν q_eff
      positivity
    have hpow_shift : ∀ σ : Fin n → Fin k,
        P₀ * (1 - p_eff) ^ ((monoEdges σ).card - x₀)
          = (P₀ / (1 - p_eff) ^ x₀) * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
      intro σ
      rw [← card_monoEdges σ]
      have hge := hF_ge_x0 σ
      have h1 : (1 - p_eff) ^ ((monoEdges σ).card - x₀) * (1 - p_eff) ^ x₀
          = (1 - p_eff) ^ (monoEdges σ).card := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [eq_div_iff (ne_of_gt (pow_pos h1peff x₀))]
      calc
        P₀ * (1 - p_eff) ^ ((monoEdges σ).card - x₀) * (1 - p_eff) ^ x₀
            = P₀ * ((1 - p_eff) ^ ((monoEdges σ).card - x₀) * (1 - p_eff) ^ x₀) := by ring
        _ = P₀ * (1 - p_eff) ^ (monoEdges σ).card := by rw [h1]
    have hbdd_univ : boundedColorings n k n = Finset.univ := by
      ext σ; simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro c; calc (colorClassFinset σ c).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    -- Upper bound on `Y_all - Y_tame`:
    have hdiff_eq :
        gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
        = ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin k)) \ A, gnmProb n M (fun G => isProperMap G σ) := by
      unfold tameColoringCount
      rw [gnmExp_card_coloring, gnmExp_coloringSubsetCount]
      have hrew_prob : ∀ σ : Fin n → Fin k,
          (((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ)
            / ((n.choose 2).choose M : ℝ) = gnmProb n M (fun G => isProperMap G σ) := fun σ =>
        (gnmProb_isProperMap σ).symm
      simp_rw [hrew_prob]
      have hu : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
      conv_lhs => rw [← hu, Finset.sum_union (Finset.disjoint_sdiff (s := A) (t := Finset.univ))]
      ring
    have hbad_le :
        gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
          ≤ C_scale * P_bad := by
      rw [hdiff_eq]
      have h1 : ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin k)) \ A, gnmProb n M (fun G => isProperMap G σ)
          ≤ (P₀ / (1 - p_eff) ^ x₀)
              * ∑ σ ∈ boundedColorings n k n,
                  (if ¬ isTameProf (fun c => (colorClassFinset σ c).card) then (1 : ℝ) else 0)
                    * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
        rw [hbdd_univ, Finset.mul_sum]
        have hfilt : (Finset.univ : Finset (Fin n → Fin k)) \ A
            = Finset.univ.filter (fun σ => ¬ isTameProf (fun c => (colorClassFinset σ c).card)) := by
          ext σ; simp [A, tameColorings, isTameProf]
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_le_sum fun σ _ => ?_
        split_ifs with hT
        · rw [zero_mul, mul_zero]
        · rw [one_mul, ← hpow_shift σ]; exact hupper_pt σ
      have htil := sum_boundedColorings_profile_eq_tilted (n := n) (k := k) (M := n) hp1 hν
        (fun α => if ¬ isTameProf α then (1 : ℝ) else 0)
      dsimp only at htil
      rw [htil] at h1
      refine le_trans h1 (le_of_eq ?_)
      dsimp only [C_scale, P_bad]
      rw [← mul_assoc]
      congr 1
      have hstep_f :
          ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
              (if ¬ isTameProf (fun c => (α c : ℕ)) then (1 : ℝ) else 0)
                * ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
            = ∑ α ∈ ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                  (fun α => ∑ c : Fin k, (α c : ℕ) = n)).filter
                  (fun α => ¬ isTameProf (fun c => (α c : ℕ))),
                ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
      change _ = _
      rw [show -Real.log (1 - p_eff) = q_eff from rfl, hstep_f]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    -- Lower bound on `Y_tame`:
    have htame_ge : C_scale * Real.exp (-err) * (P_tot - P_bad)
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
      unfold tameColoringCount
      rw [gnmExp_coloringSubsetCount]
      have hrew_prob : ∀ σ : Fin n → Fin k,
          (((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ)
            / ((n.choose 2).choose M : ℝ) = gnmProb n M (fun G => isProperMap G σ) := fun σ =>
        (gnmProb_isProperMap σ).symm
      simp_rw [hrew_prob]
      have h1 : (P₀ / (1 - p_eff) ^ x₀) * Real.exp (-err)
              * ∑ σ ∈ boundedColorings n k n,
                  (if isTameProf (fun c => (colorClassFinset σ c).card) then (1 : ℝ) else 0)
                    * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          ≤ ∑ σ ∈ A, gnmProb n M (fun G => isProperMap G σ) := by
        rw [hbdd_univ, Finset.mul_sum]
        have hfilt : A = Finset.univ.filter (fun σ => isTameProf (fun c => (colorClassFinset σ c).card)) := by
          ext σ; simp [A, tameColorings, isTameProf]
        conv_rhs => rw [hfilt, Finset.sum_filter]
        refine Finset.sum_le_sum fun σ _ => ?_
        split_ifs with hT
        · have hσA : σ ∈ A := by rw [hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
          have hlo := hlower_pt σ hσA
          have hrew : (P₀ / (1 - p_eff) ^ x₀) * Real.exp (-err) * (1 * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2))
              = P₀ * Real.exp (-err) * (1 - p_eff) ^ ((monoEdges σ).card - x₀) := by
            calc
              (P₀ / (1 - p_eff) ^ x₀) * Real.exp (-err) * (1 * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2))
                  = (P₀ / (1 - p_eff) ^ x₀ * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) * Real.exp (-err) := by ring
              _ = (P₀ * (1 - p_eff) ^ ((monoEdges σ).card - x₀)) * Real.exp (-err) := by rw [← hpow_shift σ]
              _ = P₀ * Real.exp (-err) * (1 - p_eff) ^ ((monoEdges σ).card - x₀) := by ring
          linarith
        · rw [zero_mul, mul_zero]
      have htil := sum_boundedColorings_profile_eq_tilted (n := n) (k := k) (M := n) hp1 hν
        (fun α => if isTameProf α then (1 : ℝ) else 0)
      dsimp only at htil
      rw [htil] at h1
      have hP_sub :
          ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
              (if isTameProf (fun c => (α c : ℕ)) then (1 : ℝ) else 0)
                * ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
            = P_tot - P_bad := by
        dsimp only [P_tot, sumProb, P_bad]
        have hfilt : (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
              (fun α => ∑ c : Fin k, (α c : ℕ) = n ∧ ¬ isTameProf (fun c => (α c : ℕ)))
            = ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                (fun α => ∑ c : Fin k, (α c : ℕ) = n)).filter
              (fun α => ¬ isTameProf (fun c => (α c : ℕ))) := by
          ext α; simp
        rw [hfilt]
        conv_rhs => arg 2; rw [Finset.sum_filter]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs <;> ring
      rw [hP_sub] at h1
      dsimp only [C_scale]
      linarith
    -- Combine `hbad_le` and `htame_ge`!
    have hPdiff_pos : 0 < P_tot - P_bad := by linarith
    have hPbad_nn : 0 ≤ P_bad := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q_eff _
    have hmul := mul_le_mul_of_nonneg_left htame_ge (show 0 ≤ Real.exp err * (P_bad / (P_tot - P_bad)) by positivity)
    have hcancel : Real.exp err * (P_bad / (P_tot - P_bad)) * (C_scale * Real.exp (-err) * (P_tot - P_bad))
        = C_scale * P_bad := by
      have hexp : Real.exp err * Real.exp (-err) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hne : P_tot - P_bad ≠ 0 := ne_of_gt hPdiff_pos
      calc
        Real.exp err * (P_bad / (P_tot - P_bad)) * (C_scale * Real.exp (-err) * (P_tot - P_bad))
            = (Real.exp err * Real.exp (-err)) * C_scale * (P_bad / (P_tot - P_bad) * (P_tot - P_bad)) := by ring
        _ = 1 * C_scale * P_bad := by rw [hexp, div_mul_cancel₀ _ hne]
        _ = C_scale * P_bad := by ring
    linarith

/-- **Zero-Stirling Bijective Double-Counting Unit-Step Lower Bound (`Z_all(k + 1) / Z_tame(k)`):**
For ANY coloring subset `A ⊆ (Fin n → Fin k)` in which every coloring has all class sizes `≥ s_min`,
and any `1 ≤ s₀ ≤ k` with `s₀ ≤ s_min` and `M ≤ C(n, 2)` (`1 ≤ C(n, 2)`):
`Z_all_gnm n M (k + 1) ≥ (1 / (k + 1)) * (s_min^s₀ / s₀!) * (1 - M / C(n, 2))^{-(s₀ * (s_min - 1) - C(s₀, 2))} * (E_{G(n, M)}[Y_A] / k!)`. -/
theorem gnm_step_tame_lower_bound {n M k s₀ s_min : ℕ}
    (hN : 1 ≤ n.choose 2) (hMN : M < n.choose 2)
    (hs0_le_k : s₀ ≤ k) (hs0_le_smin : s₀ ≤ s_min) (hsmin1 : 1 ≤ s_min)
    (A : Finset (Fin n → Fin k))
    (hA_min : ∀ σ ∈ A, ∀ c : Fin k, s_min ≤ (colorClassFinset σ c).card) :
    let ΔF : ℕ := s₀ * (s_min - 1) - s₀.choose 2
    (1 / ((k + 1 : ℕ) : ℝ)) * ((s_min : ℝ) ^ s₀ / (s₀.factorial : ℝ))
        * (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ))
      ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * Z_all_gnm n M (k + 1) := by
  intro ΔF
  -- Define bipartite relation `R σ τ`: `τ` moves exactly `s₀` vertices from `s₀` distinct classes
  -- of `σ` to the new color `Fin.last k`.
  let R : (Fin n → Fin k) → (Fin n → Fin (k + 1)) → Prop := fun σ τ =>
    (colorClassFinset τ (Fin.last k)).card = s₀ ∧
    (∀ v : Fin n, τ v ≠ Fin.last k → τ v = Fin.castSucc (σ v)) ∧
    Set.InjOn σ (colorClassFinset τ (Fin.last k) : Set (Fin n))
  -- Step 1: Out-degree of each `σ ∈ A` is `≥ k.choose s₀ * s_min ^ s₀`.
  have hout_ge : ∀ σ ∈ A, k.choose s₀ * s_min ^ s₀ ≤ (Finset.univ.filter (fun τ => R σ τ)).card := by
    intro σ hσ
    set I_sets := (Finset.univ : Finset (Fin k)).powersetCard s₀
    have hcard_I : I_sets.card = k.choose s₀ := by
      dsimp only [I_sets]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    -- For each `I ∈ I_sets`, the `I`-tuples of vertices `(v_i)_{i ∈ I}` with `v_i ∈ C_i(σ)` inject
    -- into `{τ | R σ τ}` via `τ v = Fin.last k` if `v ∈ range f`, else `Fin.castSucc (σ v)`.
    let fib : Finset (Fin k) → Finset (Fin n → Fin (k + 1)) := fun I =>
      Finset.univ.filter (fun τ => R σ τ ∧ (colorClassFinset τ (Fin.last k)).image σ = I)
    have hsub : I_sets.biUnion fib ⊆ Finset.univ.filter (fun τ => R σ τ) := by
      intro τ hτ
      rcases Finset.mem_biUnion.mp hτ with ⟨I, _, hI⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hI).2.1⟩
    have hdisj : Set.PairwiseDisjoint (I_sets : Set (Finset (Fin k))) fib := by
      intro I₁ _ I₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hfib_ge : ∀ I ∈ I_sets, s_min ^ s₀ ≤ (fib I).card := by
      intro I hI
      have hIcard : I.card = s₀ := (Finset.mem_powersetCard.mp hI).2
      let choices : Finset (∀ i : I, Fin n) := Fintype.piFinset (fun i : I => colorClassFinset σ i.1)
      have hch_ge : s_min ^ s₀ ≤ choices.card := by
        dsimp only [choices]
        rw [Fintype.card_piFinset]
        calc
          s_min ^ s₀ = ∏ _i : I, s_min := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hIcard]
          _ ≤ ∏ i : I, (colorClassFinset σ i.1).card :=
              Finset.prod_le_prod fun i _ => hA_min σ hσ i.1
      let mkτ : (∀ i : I, Fin n) → (Fin n → Fin (k + 1)) := fun f v =>
        if ∃ i : I, f i = v then Fin.last k else Fin.castSucc (σ v)
      have hmaps : Set.MapsTo mkτ (choices : Set _) (fib I : Set _) := by
        intro f hf
        have hf' : ∀ i : I, σ (f i) = i.1 := fun i =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf) i)).2
        have hfinj : Function.Injective f := fun i₁ i₂ heq => Subtype.ext (by
          rw [← hf' i₁, ← hf' i₂, heq])
        have hlast_eq : colorClassFinset (mkτ f) (Fin.last k) = Finset.univ.image f := by
          ext v; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, mkτ]
          split_ifs with hex
          · simp [hex]
          · simp only [Fin.castSucc_ne_last, false_iff, not_exists]; intro i hi; exact hex ⟨i, hi⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩)
        · rw [hlast_eq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hIcard]
        · intro v hv; dsimp only [mkτ] at hv ⊢
          split_ifs at hv ⊢
          · exact False.elim (hv rfl)
          · rfl
        · intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_coe, hlast_eq, Finset.mem_image] at hv₁ hv₂
          rcases hv₁ with ⟨i₁, _, rfl⟩
          rcases hv₂ with ⟨i₂, _, rfl⟩
          have : i₁ = i₂ := Subtype.ext (by rw [← hf' i₁, ← hf' i₂, heq])
          rw [this]
        · rw [hlast_eq]; ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rw [hf' i]; exact i.2
          · intro hc; exact ⟨f ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, hf' ⟨c, hc⟩⟩
      have hinj : Set.InjOn mkτ (choices : Set _) := by
        intro f₁ h1 f₂ h2 heq
        have hf1 : ∀ i : I, σ (f₁ i) = i.1 := fun i =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h1) i)).2
        have hf2 : ∀ i : I, σ (f₂ i) = i.1 := fun i =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h2) i)).2
        funext i
        have hval := congrFun heq (f₁ i)
        dsimp only [mkτ] at hval
        have h1ex : ∃ j : I, f₁ j = f₁ i := ⟨i, rfl⟩
        simp only [h1ex, ↓reduceIte] at hval
        have h2ex : ∃ j : I, f₂ j = f₁ i := by
          by_contra hno
          simp only [hno, ↓reduceIte] at hval
          exact Fin.castSucc_ne_last (σ (f₁ i)) hval.symm
        rcases h2ex with ⟨j, hj⟩
        have hij : j = i := Subtype.ext (by rw [← hf2 j, hj, hf1 i])
        rw [← hj, hij]
      exact le_trans hch_ge (Finset.card_le_card_of_injOn mkτ hmaps hinj)
    calc
      k.choose s₀ * s_min ^ s₀ = ∑ _I ∈ I_sets, s_min ^ s₀ := by rw [Finset.sum_const, smul_eq_mul, hcard_I]
      _ ≤ ∑ I ∈ I_sets, (fib I).card := Finset.sum_le_sum hfib_ge
      _ = (I_sets.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.filter (fun τ => R σ τ)).card := Finset.card_le_card hsub
  -- Step 2: In-degree of each `τ : Fin n → Fin (k + 1)` is `≤ k.choose s₀ * s₀!`.
  have hin_le : ∀ τ : Fin n → Fin (k + 1),
      (A.filter (fun σ => R σ τ)).card ≤ k.choose s₀ * s₀.factorial := by
    intro τ
    by_cases hcard : (colorClassFinset τ (Fin.last k)).card = s₀
    · set U := colorClassFinset τ (Fin.last k)
      let restr : (Fin n → Fin k) → (U → Fin k) := fun σ v => σ v.1
      set injs : Finset (U → Fin k) := Finset.univ.filter Function.Injective
      have hmaps : Set.MapsTo restr ((A.filter (fun σ => R σ τ) : Finset _) : Set _) (injs : Set _) := by
        intro σ hσ
        have hR := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => Subtype.ext ?_⟩)
        exact hR.2.2 a.2 b.2 hab
      have hinj : Set.InjOn restr ((A.filter (fun σ => R σ τ) : Finset _) : Set _) := by
        intro σ₁ h1 σ₂ h2 heq
        have hR1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hR2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        funext v
        by_cases hv : v ∈ U
        · exact congrFun heq ⟨v, hv⟩
        · have hne : τ v ≠ Fin.last k := by
            simp only [U, colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
          exact Fin.castSucc_injective k ((hR1.2.1 v hne).symm.trans (hR2.2.1 v hne))
      have hinjs_card : injs.card ≤ k.choose s₀ * s₀.factorial := by
        set imgSets := (Finset.univ : Finset (Fin k)).powersetCard s₀
        have hfib := Finset.card_eq_sum_card_fiberwise (s := injs) (t := imgSets)
          (f := fun f => Finset.univ.image f) (by
            intro f hf
            have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hcard]⟩)
        rw [hfib]
        have hfib_le : ∀ I ∈ imgSets, (injs.filter (fun f => Finset.univ.image f = I)).card ≤ s₀.factorial := by
          intro I hI
          have hIcard : I.card = s₀ := (Finset.mem_powersetCard.mp hI).2
          let eU : U ≃ Fin s₀ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard, Fintype.card_fin])
          let eI : I ≃ Fin s₀ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hIcard, Fintype.card_fin])
          let toPerm : (U → Fin k) → Equiv.Perm (Fin s₀) := fun f =>
            if h : Function.Injective f ∧ Finset.univ.image f = I then
              let g : Fin s₀ → Fin s₀ := fun i =>
                eI ⟨f (eU.symm i), by rw [← h.2]; exact Finset.mem_image.mpr ⟨eU.symm i, Finset.mem_univ _, rfl⟩⟩
              Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun a b hab => by
                have := congrArg Subtype.val (eI.injective hab)
                exact eU.symm.injective (h.1 this))
            else 1
          have hinj_p : Set.InjOn toPerm ((injs.filter (fun f => Finset.univ.image f = I) : Finset _) : Set _) := by
            intro f₁ h1 f₂ h2 heq
            have h1' : Function.Injective f₁ ∧ Finset.univ.image f₁ = I :=
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2,
               (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2⟩
            have h2' : Function.Injective f₂ ∧ Finset.univ.image f₂ = I :=
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2,
               (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2⟩
            have ht1 : toPerm f₁ = Equiv.ofBijective
                (fun i : Fin s₀ => eI ⟨f₁ (eU.symm i), by rw [← h1'.2]; exact Finset.mem_image.mpr ⟨eU.symm i, Finset.mem_univ _, rfl⟩⟩)
                (Finite.injective_iff_bijective.mp fun a b hab => eU.symm.injective (h1'.1 (congrArg Subtype.val (eI.injective hab)))) := by
              dsimp only [toPerm]; split_ifs; rfl
            have ht2 : toPerm f₂ = Equiv.ofBijective
                (fun i : Fin s₀ => eI ⟨f₂ (eU.symm i), by rw [← h2'.2]; exact Finset.mem_image.mpr ⟨eU.symm i, Finset.mem_univ _, rfl⟩⟩)
                (Finite.injective_iff_bijective.mp fun a b hab => eU.symm.injective (h2'.1 (congrArg Subtype.val (eI.injective hab)))) := by
              dsimp only [toPerm]; split_ifs; rfl
            rw [ht1, ht2] at heq
            funext u
            have hval := congrArg (fun e : Equiv.Perm (Fin s₀) => (eI.symm (e (eU u))).1) heq
            simp only [Equiv.ofBijective_apply, Equiv.symm_apply_apply] at hval
            exact hval
          have hc := Finset.card_le_card_of_injOn toPerm (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj_p
          rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hc
        calc
          ∑ I ∈ imgSets, (injs.filter (fun f => Finset.univ.image f = I)).card
              ≤ ∑ _I ∈ imgSets, s₀.factorial := Finset.sum_le_sum hfib_le
          _ = imgSets.card * s₀.factorial := by simp
          _ = k.choose s₀ * s₀.factorial := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact le_trans (Finset.card_le_card_of_injOn restr hmaps hinj) hinjs_card
    · have hempty : A.filter (fun σ => R σ τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro σ _ hR; exact hcard hR.1
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  -- Step 3: Exact monochromatic-pair drop `F(τ) + ΔF ≤ F(σ)` whenever `σ ∈ A` and `R σ τ`.
  have hF_drop : ∀ σ ∈ A, ∀ τ : Fin n → Fin (k + 1), R σ τ →
      (monoEdges τ).card + ΔF ≤ (monoEdges σ).card := by
    intro σ hσ τ hR
    rcases hR with ⟨hUcard, hrest, hUinj⟩
    set U := colorClassFinset τ (Fin.last k)
    set I := U.image σ
    have hIcard : I.card = s₀ := by
      dsimp only [I]; rw [Finset.card_image_of_injOn hUinj, hUcard]
    -- For `c : Fin k`, `colorClassFinset τ (Fin.castSucc c)` has size `a_c - 1` if `c ∈ I`, else `a_c`.
    have hclass_sz : ∀ c : Fin k,
        (colorClassFinset τ (Fin.castSucc c)).card
          = (colorClassFinset σ c).card - (if c ∈ I then 1 else 0) := by
      intro c
      by_cases hc : c ∈ I
      · simp only [hc, ↓reduceIte]
        rcases Finset.mem_image.mp hc with ⟨u, hu, hσu⟩
        have hmem_σ : u ∈ colorClassFinset σ c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσu⟩
        have hEq : colorClassFinset τ (Fin.castSucc c) = (colorClassFinset σ c).erase u := by
          ext v
          simp only [colorClassFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ U
          · have hτv : τ v = Fin.last k := (Finset.mem_filter.mp hv).2
            have hne : τ v ≠ Fin.castSucc c := by rw [hτv]; exact (Fin.castSucc_ne_last c).symm
            simp only [hne, false_iff, not_and]
            intro hvu hσv
            exact hvu (hUinj hv hu (hσv.trans hσu.symm))
          · have hne : τ v ≠ Fin.last k := by
              simp only [U, colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
            have hvu : v ≠ u := fun h => hv (h ▸ hu)
            rw [hrest v hne]
            simp [hvu, Fin.castSucc_inj]
        rw [hEq, Finset.card_erase_of_mem hmem_σ]
      · simp only [hc, ↓reduceIte, Nat.sub_zero]
        congr 1; ext v
        simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hv : v ∈ U
        · have hτv : τ v = Fin.last k := (Finset.mem_filter.mp hv).2
          have hne : τ v ≠ Fin.castSucc c := by rw [hτv]; exact (Fin.castSucc_ne_last c).symm
          have hσne : σ v ≠ c := fun h => hc (Finset.mem_image.mpr ⟨v, hv, h⟩)
          simp [hne, hσne]
        · have hne : τ v ≠ Fin.last k := by
            simp only [U, colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
          rw [hrest v hne]; simp [Fin.castSucc_inj]
    rw [card_monoEdges, card_monoEdges, Fin.sum_univ_castSucc, hUcard]
    have hsplit_σ : ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
        = (∑ c ∈ I, (colorClassFinset σ c).card.choose 2)
          + (∑ c ∈ Finset.univ \ I, (colorClassFinset σ c).card.choose 2) := by
      have hu : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
      conv_lhs => rw [← hu]
      exact Finset.sum_union (Finset.disjoint_sdiff (s := I) (t := Finset.univ))
    have hsplit_τ : ∑ c : Fin k, (colorClassFinset τ (Fin.castSucc c)).card.choose 2
        = (∑ c ∈ I, ((colorClassFinset σ c).card - 1).choose 2)
          + (∑ c ∈ Finset.univ \ I, (colorClassFinset σ c).card.choose 2) := by
      have hu : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
      conv_lhs => rw [← hu]
      rw [Finset.sum_union (Finset.disjoint_sdiff (s := I) (t := Finset.univ))]
      congr 1
      · refine Finset.sum_congr rfl fun c hc => by rw [hclass_sz c]; simp [hc]
      · refine Finset.sum_congr rfl fun c hc => by
          rw [hclass_sz c]; simp [(Finset.mem_sdiff.mp hc).2]
    rw [hsplit_σ, hsplit_τ]
    have hdiff_I : (∑ c ∈ I, ((colorClassFinset σ c).card - 1).choose 2) + s₀ * (s_min - 1)
        ≤ ∑ c ∈ I, (colorClassFinset σ c).card.choose 2 := by
      have hterm : ∀ c ∈ I, ((colorClassFinset σ c).card - 1).choose 2 + (s_min - 1)
          ≤ (colorClassFinset σ c).card.choose 2 := fun c _ => by
        have hge : s_min ≤ (colorClassFinset σ c).card := hA_min σ hσ c
        have hch : ((colorClassFinset σ c).card - 1).choose 2 + ((colorClassFinset σ c).card - 1)
            = (colorClassFinset σ c).card.choose 2 := by
          have ha : (colorClassFinset σ c).card = ((colorClassFinset σ c).card - 1) + 1 := by omega
          conv_rhs => rw [ha, Nat.choose_succ_succ, Nat.choose_one_right]
          exact add_comm _ _
        omega
      calc
        (∑ c ∈ I, ((colorClassFinset σ c).card - 1).choose 2) + s₀ * (s_min - 1)
            = ∑ c ∈ I, (((colorClassFinset σ c).card - 1).choose 2 + (s_min - 1)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hIcard]
        _ ≤ ∑ c ∈ I, (colorClassFinset σ c).card.choose 2 := Finset.sum_le_sum hterm
    have hch_le : s₀.choose 2 ≤ s₀ * (s_min - 1) := by
      rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left s₀ (by omega))
    dsimp only [ΔF]; omega
  -- Step 4: Weighted double count of `(σ, τ)` with `R σ τ`!
  have hprob_step : ∀ σ ∈ A, ∀ τ : Fin n → Fin (k + 1), R σ τ →
      gnmProb n M (fun G => isProperMap G σ)
        ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ) := by
    intro σ hσ τ hR
    have hdrop := hF_drop σ hσ τ hR
    rw [gnmProb_isProperMap, gnmProb_isProperMap, ← card_monoEdges σ, ← card_monoEdges τ]
    have hN_pos : (0 : ℝ) < ((n.choose 2).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN.le)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp
    · by_cases hMF : M ≤ n.choose 2 - (monoEdges τ).card
      · have hpos_A : 1 ≤ n.choose 2 - (monoEdges τ).card := by omega
        have hsub := choose_sub_div_choose_le_pow (N := n.choose 2 - (monoEdges τ).card) (m := M)
          hMF hpos_A ΔF
        have hidx : n.choose 2 - (monoEdges σ).card ≤ (n.choose 2 - (monoEdges τ).card) - ΔF := by omega
        have hmono_ch : ((n.choose 2 - (monoEdges σ).card).choose M : ℝ)
            ≤ (((n.choose 2 - (monoEdges τ).card - ΔF).choose M : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose M hidx
        have hch_pos : (0 : ℝ) < (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hMF)
        have hbase_le : 1 - (M : ℝ) / ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ)
            ≤ 1 - (M : ℝ) / (n.choose 2 : ℝ) := by
          have hleN : ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
            exact_mod_cast Nat.sub_le (n.choose 2) _
          have hposN : (0 : ℝ) < ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by
            exact_mod_cast hpos_A
          linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg M) hposN hleN]
        have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by
          have hposN : (0 : ℝ) < ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by exact_mod_cast hpos_A
          rw [sub_nonneg, div_le_one hposN]; exact_mod_cast hMF
        have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le ΔF
        have h1 : (((n.choose 2 - (monoEdges τ).card - ΔF).choose M : ℕ) : ℝ)
            ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ) := by
          linarith [(div_le_iff₀ hch_pos).mp (le_trans hsub hpow_le)]
        exact le_trans hmono_ch h1
      · have h0 : (n.choose 2 - (monoEdges σ).card).choose M = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero]
        have h1M : 0 ≤ 1 - (M : ℝ) / (n.choose 2 : ℝ) := by
          have hposN : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hN
          rw [sub_nonneg, div_le_one hposN]; exact_mod_cast hMN.le
        positivity
  -- Double sum inequality:
  have hdc :
      ((k.choose s₀ * s_min ^ s₀ : ℕ) : ℝ)
          * ∑ σ ∈ A, gnmProb n M (fun G => isProperMap G σ)
        ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF
            * ((k.choose s₀ * s₀.factorial : ℕ) : ℝ)
            * ∑ τ : Fin n → Fin (k + 1), gnmProb n M (fun G => isProperMap G τ) := by
    calc
      ((k.choose s₀ * s_min ^ s₀ : ℕ) : ℝ) * ∑ σ ∈ A, gnmProb n M (fun G => isProperMap G σ)
          = ∑ σ ∈ A, ((k.choose s₀ * s_min ^ s₀ : ℕ) : ℝ) * gnmProb n M (fun G => isProperMap G σ) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ σ ∈ A, ((Finset.univ.filter (fun τ => R σ τ)).card : ℝ) * gnmProb n M (fun G => isProperMap G σ) :=
            Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right (by exact_mod_cast hout_ge σ hσ) (gnmProb_nonneg n M _)
      _ = ∑ σ ∈ A, ∑ τ : Fin n → Fin (k + 1), if R σ τ then gnmProb n M (fun G => isProperMap G σ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ A, ∑ τ : Fin n → Fin (k + 1),
            if R σ τ then (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ) else 0 :=
            Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun τ _ => by
              split_ifs with hR
              · exact hprob_step σ hσ τ hR
              · exact le_rfl
      _ = ∑ τ : Fin n → Fin (k + 1), ∑ σ ∈ A,
            if R σ τ then (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ) else 0 :=
            Finset.sum_comm
      _ = ∑ τ : Fin n → Fin (k + 1),
            ((A.filter (fun σ => R σ τ)).card : ℝ)
              * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ)) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ : Fin n → Fin (k + 1),
            ((k.choose s₀ * s₀.factorial : ℕ) : ℝ)
              * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ)) := by
            refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hin_le τ) ?_
            have h1M : 0 ≤ 1 - (M : ℝ) / (n.choose 2 : ℝ) := by
              have hposN : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hN
              rw [sub_nonneg, div_le_one hposN]; exact_mod_cast hMN.le
            exact mul_nonneg (pow_nonneg h1M ΔF) (gnmProb_nonneg n M _)
      _ = (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * ((k.choose s₀ * s₀.factorial : ℕ) : ℝ)
            * ∑ τ : Fin n → Fin (k + 1), gnmProb n M (fun G => isProperMap G τ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  -- Rewrite sums as `gnmExp` and cancel `k.choose s₀`!
  have hsumA : ∑ σ ∈ A, gnmProb n M (fun G => isProperMap G σ)
      = gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
    rw [gnmExp_coloringSubsetCount]
    exact Finset.sum_congr rfl fun σ _ => gnmProb_isProperMap σ
  have hsumAll : ∑ τ : Fin n → Fin (k + 1), gnmProb n M (fun G => isProperMap G τ)
      = ((k + 1).factorial : ℝ) * Z_all_gnm n M (k + 1) := by
    rw [Z_all_gnm_eq_div_factorial, mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))),
        gnmExp_card_coloring]
    exact Finset.sum_congr rfl fun τ _ => gnmProb_isProperMap τ
  rw [hsumA, hsumAll] at hdc
  push_cast at hdc
  have hch_pos : (0 : ℝ) < (k.choose s₀ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs0_le_k)
  have hs0f_pos : (0 : ℝ) < (s₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s₀)
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfac_succ : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [hfac_succ] at hdc
  have hden_pos : (0 : ℝ) < (k.choose s₀ : ℝ) * (s₀.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    positivity
  have hdiv := div_le_div_of_nonneg_right hdc hden_pos.le
  have hlhs : (k.choose s₀ : ℝ) * (s_min : ℝ) ^ s₀ * gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
        / ((k.choose s₀ : ℝ) * (s₀.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
      = (1 / ((k + 1 : ℕ) : ℝ)) * ((s_min : ℝ) ^ s₀ / (s₀.factorial : ℝ))
          * (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ)) := by
    field_simp [ne_of_gt hch_pos, ne_of_gt hs0f_pos, ne_of_gt hk1_pos, ne_of_gt hkf_pos]
  have hrhs : (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * ((k.choose s₀ : ℝ) * (s₀.factorial : ℝ))
        * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * Z_all_gnm n M (k + 1))
        / ((k.choose s₀ : ℝ) * (s₀.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
      = (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * Z_all_gnm n M (k + 1) := by
    field_simp [ne_of_gt hch_pos, ne_of_gt hs0f_pos, ne_of_gt hk1_pos, ne_of_gt hkf_pos]
  linarith

/-! ### Part 3: Finite Tame-Complement Mass Bound & Region-I Profile-Average Bridge -/

/-- **Sharp Two-Sided Tail Probability for `tiltedPMF` (Exact `q/2` Gaussian Decay):**
Under the interior-mode hypotheses of `tiltedZ_sharp_lower`, for any `1 ≤ u₀`:
`∑_{a ≤ M, |a - a₀| ≥ u₀} tiltedPMF M ν q a ≤ 2 * exp(-(q / 2) * u₀ * (u₀ - 1))`. -/
theorem tiltedPMF_tail_sum_le {M a₀ u₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊4 * (1 / Real.sqrt q)⌋₊ ≤ M)
    (hu₀ : 1 ≤ u₀) :
    ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a),
        tiltedPMF M ν q a
      ≤ 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hZ_lo := tiltedZ_sharp_lower hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hqa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
  have hR1 : 1 ≤ ⌊4 * σ₀⌋₊ := by
    have : (1 : ℝ) ≤ (⌊4 * σ₀⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * σ₀)]
    exact_mod_cast this
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := hdec a₀ le_rfl (by omega)
  have hmode_l : 1 ≤ a₀ → tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := fun h => by
    have := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel h] at this
  have hsum_gauss_le : ∀ N : ℕ, ∑ v ∈ Finset.Icc 1 N, Real.exp (-(q / 4) * (v : ℝ) ^ 2)
      ≤ Real.sqrt Real.pi * σ₀ := fun N => by
    have h1 := (integral_sum_antitone_bounds (fun x => Real.exp (-(q / 4) * x ^ 2))
      (by fun_prop) (fun x hx y hy hxy => Real.exp_le_exp.mpr (by
        have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
        have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
        nlinarith)) N).2
    have hint_all : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(q / 4) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have hhalf : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q / 4) * x ^ 2) = Real.sqrt (Real.pi / (q / 4)) / 2 :=
      integral_gaussian_Ioi (q / 4)
    have hle_half : ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-(q / 4) * x ^ 2)
        ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q / 4) * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      exact MeasureTheory.setIntegral_mono_set hint_all.integrableOn
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun x hx => hx.1)
    have hsimp : Real.sqrt (Real.pi / (q / 4)) / 2 = Real.sqrt Real.pi * σ₀ := by
      have hrew : Real.pi / (q / 4) = 4 * Real.pi * σ₀ ^ 2 := by
        rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hσ₀_pos.le, show Real.sqrt 4 = 2 by norm_num]
      ring
    linarith
  have htail_one : ∀ N : ℕ,
      ∑ u ∈ Finset.Icc u₀ N, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
        ≤ Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀) := fun N => by
    by_cases hN : u₀ ≤ N
    · have hbij : ∑ u ∈ Finset.Icc u₀ N, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
          = ∑ v ∈ Finset.range (N - u₀ + 1),
              Real.exp (-q / 2 * ((u₀ + v : ℕ) : ℝ) * (((u₀ + v : ℕ) : ℝ) - 1)) := by
        refine Finset.sum_nbij (fun u => u - u₀) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
        · intro a h1 b h2 heq
          have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
          dsimp only at heq; omega
        · intro v hv; have hv' := Finset.mem_range.mp (Finset.mem_coe.mp hv)
          exact ⟨u₀ + v, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
        · intro u hu; have hu' := Finset.mem_Icc.mp hu
          have hEq : (u : ℝ) = ((u₀ + (u - u₀) : ℕ) : ℝ) := by exact_mod_cast (by omega : u = u₀ + (u - u₀))
          rw [hEq]
      rw [hbij]
      have hterm : ∀ v ∈ Finset.range (N - u₀ + 1),
          Real.exp (-q / 2 * ((u₀ + v : ℕ) : ℝ) * (((u₀ + v : ℕ) : ℝ) - 1))
            ≤ Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * Real.exp (-(q / 4) * (v : ℝ) ^ 2) := fun v _ => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have hu₀_ge1 : (1 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu₀
        have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
        have hdiff : ((u₀ : ℝ) + (v : ℝ)) * ((u₀ : ℝ) + (v : ℝ) - 1)
            = (u₀ : ℝ) * ((u₀ : ℝ) - 1) + (2 * (u₀ : ℝ) - 1) * (v : ℝ) + (v : ℝ) ^ 2 := by ring
        have h1 : (u₀ : ℝ) * ((u₀ : ℝ) - 1) + (v : ℝ) ^ 2 / 2
            ≤ ((u₀ : ℝ) + (v : ℝ)) * ((u₀ : ℝ) + (v : ℝ) - 1) := by
          nlinarith only [hdiff, hu₀_ge1, hv_nn, sq_nonneg (v : ℝ)]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q / 2 by positivity)
        linarith
      calc
        ∑ v ∈ Finset.range (N - u₀ + 1),
            Real.exp (-q / 2 * ((u₀ + v : ℕ) : ℝ) * (((u₀ + v : ℕ) : ℝ) - 1))
          ≤ ∑ v ∈ Finset.range (N - u₀ + 1),
              Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * Real.exp (-(q / 4) * (v : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
              * ∑ v ∈ Finset.range (N - u₀ + 1), Real.exp (-(q / 4) * (v : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hsp : Finset.range (N - u₀ + 1) = insert 0 (Finset.Icc 1 (N - u₀)) := by
              ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
            linarith [hsum_gauss_le (N - u₀)]
    · have hempty : Finset.Icc u₀ N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; positivity
  -- Split tail filter into left (`a + u₀ ≤ a₀`) and right (`a₀ + u₀ ≤ a`).
  have hsub : (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a)
      ⊆ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀)
        ∪ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases ha.2 with h1 | h2
    · left; exact ⟨ha.1, h1⟩
    · right; exact ⟨ha.1, h2⟩
  have hdisj : Disjoint ((Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀))
      ((Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hrew_num :
      ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a), tiltedPMF M ν q a
        ≤ (∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀), tiltedWeight ν q a
            + ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a), tiltedWeight ν q a)
          / tiltedZ M ν q := by
    rw [← Finset.sum_union hdisj, Finset.sum_div]
    calc
      ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a), tiltedPMF M ν q a
        ≤ ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀)
              ∪ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a), tiltedPMF M ν q a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => tiltedPMF_nonneg M hν q _
      _ = ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀)
              ∪ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a),
            tiltedWeight ν q a / tiltedZ M ν q := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hle : a ≤ M := by
            rcases Finset.mem_union.mp ha with h | h <;>
              exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
          simp [tiltedPMF, hle]
  have hleft_le : ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀), tiltedWeight ν q a
      ≤ tiltedWeight ν q a₀ * (Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀)) := by
    have hbij : ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀), tiltedWeight ν q a
        = ∑ u ∈ Finset.Icc u₀ a₀, tiltedWeight ν q (a₀ - u) := by
      refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp only at heq; omega
      · intro u hu; have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩),
          by dsimp only; omega⟩
      · intro a ha; have ha' := (Finset.mem_filter.mp ha).2; congr 1; omega
    rw [hbij]
    calc
      ∑ u ∈ Finset.Icc u₀ a₀, tiltedWeight ν q (a₀ - u)
          ≤ ∑ u ∈ Finset.Icc u₀ a₀, tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) :=
            Finset.sum_le_sum fun u hu => tiltedWeight_sub_le hν hq0.le a₀ hmode_l u (Finset.mem_Icc.mp hu).2
      _ = tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc u₀ a₀, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
      _ ≤ tiltedWeight ν q a₀ * (Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀)) :=
            mul_le_mul_of_nonneg_left (htail_one a₀) hqa₀_pos.le
  have hright_le : ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a), tiltedWeight ν q a
      ≤ tiltedWeight ν q a₀ * (Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀)) := by
    have hbij : ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a), tiltedWeight ν q a
        = ∑ u ∈ Finset.Icc u₀ (M - a₀), tiltedWeight ν q (a₀ + u) := by
      refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
      · intro a₁ h1 a₂ h2 heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp only at heq; omega
      · intro u hu; have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩),
          by dsimp only; omega⟩
      · intro a ha; have ha' := (Finset.mem_filter.mp ha).2; congr 1; omega
    rw [hbij]
    calc
      ∑ u ∈ Finset.Icc u₀ (M - a₀), tiltedWeight ν q (a₀ + u)
          ≤ ∑ u ∈ Finset.Icc u₀ (M - a₀), tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) :=
            Finset.sum_le_sum fun u _ => tiltedWeight_add_le hν hq0.le a₀ hmode_r u
      _ = tiltedWeight ν q a₀ * ∑ u ∈ Finset.Icc u₀ (M - a₀), Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
      _ ≤ tiltedWeight ν q a₀ * (Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀)) :=
            mul_le_mul_of_nonneg_left (htail_one (M - a₀)) hqa₀_pos.le
  refine le_trans hrew_num ?_
  rw [div_le_iff₀ hZ_pos]
  have hsqrt_pi : Real.sqrt Real.pi ≤ 178 / 100 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith [Real.pi_lt_d4]
  have hcoef : 2 * (1 + Real.sqrt Real.pi * σ₀) ≤ 2 * ((24 / 10 : ℝ) * σ₀) := by
    have h1 : 1 + Real.sqrt Real.pi * σ₀ ≤ (179 / 100 : ℝ) * σ₀ := by nlinarith only [hσ₀_ge100, hsqrt_pi]
    linarith
  calc
    ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a + u₀ ≤ a₀), tiltedWeight ν q a
        + ∑ a ∈ (Finset.range (M + 1)).filter (fun a => a₀ + u₀ ≤ a), tiltedWeight ν q a
      ≤ 2 * (tiltedWeight ν q a₀ * (Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * (1 + Real.sqrt Real.pi * σ₀))) := by
        linarith
    _ = (2 * (1 + Real.sqrt Real.pi * σ₀)) * (tiltedWeight ν q a₀ * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))) := by
        ring
    _ ≤ (2 * ((24 / 10 : ℝ) * σ₀)) * (tiltedWeight ν q a₀ * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * ((24 / 10 : ℝ) * σ₀ * tiltedWeight ν q a₀) := by ring
    _ ≤ 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) * tiltedZ M ν q :=
        mul_le_mul_of_nonneg_left hZ_lo (by positivity)

/-- **Master Finite Tame-Complement Ratio Bound under `tiltedPMF`:**
Combines `tiltedPMF_tail_sum_le`, `tiltedPMF_lclt_upper`, `tiltedPMF_lclt_lower`, and
`tiltedPMF_exp_quad_mgf_le` to give a closed-form upper bound on `P_bad / P_tot` for
tame profiles (`|α c - n/k| ≤ t_cap` and `∑ (α c - n/k)^2 ≤ L2_cap`). -/
theorem tiltedPMF_tame_compl_prob_le {n k a₀ u₀ : ℕ} {ν q t_cap L2_cap : ℝ}
    (hk : (10 : ℕ) ^ 94 + 1 ≤ k) (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ n)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < n → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊4 * (1 / Real.sqrt q)⌋₊ ≤ n)
    (hhigh : Real.sqrt k * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hmean : finMean n (tiltedPMF n ν q) = (n : ℝ) / (k : ℝ))
    (hu₀ : 1 ≤ u₀)
    (ht_cap : 240 * (1 / Real.sqrt q) + (u₀ : ℝ) ≤ t_cap)
    (hL2_cap : 2 * (k : ℝ) / q ≤ L2_cap) :
    let isTameProf : (Fin k → ℕ) → Prop := fun α =>
      (∀ c : Fin k, |(α c : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
      (∑ c : Fin k, ((α c : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap
    let P_tot : ℝ := sumProb n k (tiltedPMF n ν q) n
    let P_bad : ℝ :=
      ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ isTameProf (fun c => (α c : ℕ))),
        ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)
    0 < P_tot ∧
    P_bad / P_tot
      ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
        + 1000 * Real.sqrt k * (1 / Real.sqrt q) * (92 / 100 : ℝ) ^ k := by
  intro isTameProf P_tot P_bad
  set σ₀ := 1 / Real.sqrt q
  have hk94 : (10 : ℕ) ^ 94 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have ha₀_hi1 : a₀ + ⌊σ₀⌋₊ + 1 ≤ n := by
    have hσ₀_ge100 : 100 ≤ σ₀ := by
      dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
      have hsq : Real.sqrt q ≤ 1 / 100 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      linarith
    have hfl : ⌊σ₀⌋₊ + 1 ≤ ⌊4 * σ₀⌋₊ := by
      have h1 : (⌊σ₀⌋₊ : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
      have h2 : 4 * σ₀ < (⌊4 * σ₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (4 * σ₀)
      have h3 : (⌊σ₀⌋₊ : ℝ) + 1 ≤ (⌊4 * σ₀⌋₊ : ℝ) := by linarith
      exact_mod_cast h3
    omega
  -- Lower bound on `P_tot` via `tiltedPMF_lclt_lower` (exact mean match `n = k * finMean`):
  have hshift0 : |(n : ℝ) - (k : ℝ) * finMean n (tiltedPMF n ν q)| ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt k * σ₀ := by
    rw [hmean, mul_div_cancel₀ _ (ne_of_gt hk_pos), sub_self, abs_zero]; positivity
  have hPtot_lo : 1 / (1000 * Real.sqrt k * σ₀) ≤ P_tot :=
    tiltedPMF_lclt_lower hk94 hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi1 hhigh hshift0
  have hPtot_pos : 0 < P_tot := lt_of_lt_of_le (by positivity) hPtot_lo
  refine ⟨hPtot_pos, ?_⟩
  -- Split `P_bad ≤ P_linf + P_l2`.
  let S_linf : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧
      ∃ c : Fin k, t_cap < |((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)|)
  let S_l2 : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧
      L2_cap < ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2)
  have hPbad_split : P_bad ≤ (∑ α ∈ S_linf, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ))
      + (∑ α ∈ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)) := by
    have hsub : (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ isTameProf (fun c => (α c : ℕ)))
        ⊆ S_linf ∪ S_l2 := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTameProf, not_and_or,
        not_forall, not_le] at hα
      rw [Finset.mem_union]
      rcases hα.2 with h1 | h2
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.1, h1⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.1, h2⟩
    calc
      P_bad ≤ ∑ α ∈ S_linf ∪ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _
      _ ≤ (∑ α ∈ S_linf, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ))
            + (∑ α ∈ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)) := by
          have hu := Finset.sum_union_inter (s₁ := S_linf) (s₂ := S_l2)
            (f := fun α => ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ))
          have hnn : 0 ≤ ∑ α ∈ S_linf ∩ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ) :=
            Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _
          linarith
  -- Bound 1: `P_linf ≤ (k : ℝ) * (2 * 10^7 / (√k * σ₀)) * (2 * exp(-(q/2) * u₀ * (u₀ - 1)))`.
  have hmean_dist : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)| ≤ 240 * σ₀ := by
    rw [← hmean]; exact (tiltedPMF_master_lclt_hypotheses hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi1).2.2.2.2.1
  have hPlinf_le : ∑ α ∈ S_linf, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)
      ≤ (k : ℝ) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀))
          * (2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))) := by
    let T_bad : Finset ℕ := (Finset.range (n + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a)
    -- Uniform upper bound on `sumProb n (k - 1) (tiltedPMF n ν q) m` for all `m`:
    have hlclt_km1 : ∀ m : ℕ, sumProb n (k - 1) (tiltedPMF n ν q) m ≤ 2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by
      intro m
      have hu := tiltedPMF_lclt_upper (k := k - 1) (by omega) hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi1 m
      have hkm1_ge : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hskm1_ge : Real.sqrt k / (3 / 2 : ℝ) ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have h1 : Real.sqrt k ≤ (3 / 2 : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have ht1 : (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by
        have hsk1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k - 1 by omega))
        rw [div_le_div_iff₀ (mul_pos hsk1_pos hσ₀_pos) (mul_pos hsk_pos hσ₀_pos)]
        have := mul_le_mul_of_nonneg_right hskm1_ge hσ₀_pos.le
        have hrew : Real.sqrt k / (3 / 2 : ℝ) * σ₀ = (2 / 3 : ℝ) * (Real.sqrt k * σ₀) := by ring
        rw [hrew] at this
        nlinarith
      have ht2 : (3 / 4 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by
        have hpow : (3 / 4 : ℝ) ^ (k - 1) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ]
          ring
        rw [hpow, le_div_iff₀ (mul_pos hsk_pos hσ₀_pos)]
        have hmul : (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k * (Real.sqrt k * σ₀)
            = (4 / 3 : ℝ) * (Real.sqrt k * σ₀ * (3 / 4 : ℝ) ^ k) := by ring
        linarith
      have hsum : (3 / 2 : ℝ) * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀)
            + (1 / 2 : ℝ) * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀)
          = 2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by ring
      linarith
    -- Union bound over coordinate `c : Fin k` and value `a ∈ T_bad`:
    have hcoord_sum : ∑ α ∈ S_linf, ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
        ≤ ∑ c : Fin k, ∑ a ∈ T_bad,
            ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                (fun α => (∑ j : Fin k, (α j : ℕ)) = n ∧ (α c : ℕ) = a),
              ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) := by
      have h1 : ∑ α ∈ S_linf, ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
          ≤ ∑ α ∈ S_linf, ∑ c : Fin k,
              if (α c : ℕ) ∈ T_bad then ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) else 0 := by
        refine Finset.sum_le_sum fun α hα => ?_
        rcases (Finset.mem_filter.mp hα).2.2 with ⟨c₀, hc₀⟩
        have hmemT : (α c₀ : ℕ) ∈ T_bad := by
          dsimp only [T_bad]
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (α c₀).isLt, ?_⟩
          have htri : |(((α c₀ : ℕ) : ℝ) - (n : ℝ) / (k : ℝ))|
              ≤ |(((α c₀ : ℕ) : ℝ) - (a₀ : ℝ))| + |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)| := by
            have := abs_sub_le (((α c₀ : ℕ) : ℝ)) (a₀ : ℝ) ((n : ℝ) / (k : ℝ))
            rwa [abs_sub_comm (a₀ : ℝ) ((n : ℝ) / (k : ℝ))] at this
          have hge_u0 : (u₀ : ℝ) ≤ |(((α c₀ : ℕ) : ℝ) - (a₀ : ℝ))| := by linarith
          rcases le_or_gt (α c₀ : ℕ) a₀ with hle | hgt
          · left
            have habs : |(((α c₀ : ℕ) : ℝ) - (a₀ : ℝ))| = (a₀ : ℝ) - ((α c₀ : ℕ) : ℝ) := by
              have hleR : ((α c₀ : ℕ) : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hle
              rw [abs_of_nonpos (by linarith)]; ring
            have : ((α c₀ : ℕ) : ℝ) + (u₀ : ℝ) ≤ (a₀ : ℝ) := by linarith
            exact_mod_cast this
          · right
            have habs : |(((α c₀ : ℕ) : ℝ) - (a₀ : ℝ))| = ((α c₀ : ℕ) : ℝ) - (a₀ : ℝ) := by
              have hleR : (a₀ : ℝ) ≤ ((α c₀ : ℕ) : ℝ) := by exact_mod_cast hgt.le
              exact abs_of_nonneg (by linarith)
            have : (a₀ : ℝ) + (u₀ : ℝ) ≤ ((α c₀ : ℕ) : ℝ) := by linarith
            exact_mod_cast this
        have hsingle := Finset.single_le_sum
          (f := fun c : Fin k => if (α c : ℕ) ∈ T_bad then ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) else 0)
          (fun c _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _; exact le_rfl)
          (Finset.mem_univ c₀)
        simpa [hmemT] using hsingle
      refine le_trans h1 ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ => ?_
      have hswap_a :
          ∑ α ∈ S_linf, (if (α c : ℕ) ∈ T_bad then ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) else 0)
            ≤ ∑ a ∈ T_bad, ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                  (fun α => (∑ j : Fin k, (α j : ℕ)) = n ∧ (α c : ℕ) = a),
                ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) := by
        have hrew_r :
            ∑ a ∈ T_bad, ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                  (fun α => (∑ j : Fin k, (α j : ℕ)) = n ∧ (α c : ℕ) = a),
                ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
              = ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α => (∑ j : Fin k, (α j : ℕ)) = n),
                  if (α c : ℕ) ∈ T_bad then ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ) else 0 := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hsum : (∑ j : Fin k, (α j : ℕ)) = n
          · simp only [hsum, true_and, ↓reduceIte]
            by_cases hm : (α c : ℕ) ∈ T_bad
            · simp only [hm, ↓reduceIte]
              rw [Finset.sum_eq_single (α c : ℕ)]
              · simp
              · intro b _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd hm hnot
            · simp only [hm, ↓reduceIte]
              exact Finset.sum_eq_zero fun b hb => by
                rw [ite_eq_right_iff]; intro heq; exact (hm (heq.symm ▸ hb)).elim
          · simp [hsum]
        rw [hrew_r]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.1⟩) fun α _ _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _
            · exact le_rfl
      exact hswap_a
    -- Each `(c, a)` fiber equals `tiltedPMF n ν q a * sumProb n (k - 1) (tiltedPMF n ν q) (n - a)`!
    have hfib_eq : ∀ (c : Fin k), ∀ a ∈ T_bad,
        ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
            (fun α => (∑ j : Fin k, (α j : ℕ)) = n ∧ (α c : ℕ) = a),
          ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
        = tiltedPMF n ν q a * sumProb n (k - 1) (tiltedPMF n ν q) (n - a) := fun c a ha => by
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hcard_er : Fintype.card {j : Fin k // j ≠ c} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      let e : Fin (k - 1) ≃ {j : Fin k // j ≠ c} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_er])
      unfold sumProb
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun α => fun i : Fin (k - 1) => α (e i).1) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum_split : ∑ j : Fin k, (α j : ℕ) = (α c : ℕ) + ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
          congr 1
          exact Finset.sum_subtype (Finset.univ.erase c) (p := fun j => j ≠ c) (fun j => by simp) (fun j => (α j : ℕ))
        have hsum_e : ∑ i : Fin (k - 1), (α (e i).1 : ℕ) = ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hsum_e]; omega
      · intro α₁ h₁ α₂ h₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        funext j
        by_cases hj : j = c
        · subst hj; exact Fin.ext (h1.2.trans h2.2.symm)
        · simpa using congrFun heq (e.symm ⟨j, hj⟩)
      · intro β hβ
        have hβ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).2
        let α : Fin k → Fin (n + 1) := fun j =>
          if hj : j = c then ⟨a, Nat.lt_succ_of_le ha_le⟩ else β (e.symm ⟨j, hj⟩)
        refine ⟨α, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [α]⟩), ?_⟩
        · have hsum_split : ∑ j : Fin k, (α j : ℕ) = (α c : ℕ) + ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
            congr 1
            exact Finset.sum_subtype (Finset.univ.erase c) (p := fun j => j ≠ c) (fun j => by simp) (fun j => (α j : ℕ))
          have hsum_e : ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) = ∑ i : Fin (k - 1), (β i : ℕ) :=
            (Fintype.sum_equiv e _ _ fun i => by simp [α, (e i).2]).symm
          rw [hsum_split, hsum_e, hβ']; simp [α]; omega
        · funext i; simp [α, (e i).2]
      · intro α hα
        have hα' := (Finset.mem_filter.mp hα).2
        have hprod_split :
            ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
              = tiltedPMF n ν q (α c : ℕ) * ∏ j : {j : Fin k // j ≠ c}, tiltedPMF n ν q (α j.1 : ℕ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
          congr 1
          exact Finset.prod_subtype (Finset.univ.erase c) (p := fun j => j ≠ c)
            (fun j => by simp) (fun j => tiltedPMF n ν q (α j : ℕ))
        have hprod_e :
            ∏ i : Fin (k - 1), tiltedPMF n ν q (α (e i).1 : ℕ)
              = ∏ j : {j : Fin k // j ≠ c}, tiltedPMF n ν q (α j.1 : ℕ) :=
          Fintype.prod_equiv e _ _ (fun _ => rfl)
        rw [hprod_split, hα'.2, ← hprod_e]
    have htail := tiltedPMF_tail_sum_le hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi hu₀
    calc
      ∑ α ∈ S_linf, ∏ j : Fin k, tiltedPMF n ν q (α j : ℕ)
        ≤ ∑ c : Fin k, ∑ a ∈ T_bad,
            tiltedPMF n ν q a * sumProb n (k - 1) (tiltedPMF n ν q) (n - a) := by
          refine le_trans hcoord_sum (le_of_eq (Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun a ha => hfib_eq c a ha))
      _ ≤ ∑ _c : Fin k, ∑ a ∈ T_bad,
            tiltedPMF n ν q a * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀)) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hlclt_km1 (n - a)) (tiltedPMF_nonneg n hν q a)
      _ = (k : ℝ) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀)) * (∑ a ∈ T_bad, tiltedPMF n ν q a) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
          ring
      _ ≤ (k : ℝ) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀))
            * (2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
  -- Bound 2: `P_l2 ≤ (92 / 100) ^ k` via Markov on `exp((q/4) ∑ (α c - a₀)^2)` + `tiltedPMF_exp_quad_mgf_le`!
  have hPl2_le : ∑ α ∈ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ) ≤ (92 / 100 : ℝ) ^ k := by
    have hmgf := tiltedPMF_exp_quad_mgf_le hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
    have hmarkov :
        ∑ α ∈ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)
          ≤ Real.exp (-(k : ℝ) / 2)
              * ∑ α : Fin k → Fin (n + 1),
                  ∏ c : Fin k, (tiltedPMF n ν q (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2)) := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_l2) fun α _ _ =>
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun c _ =>
          mul_nonneg (tiltedPMF_nonneg n hν q _) (Real.exp_pos _).le))
      refine Finset.sum_le_sum fun α hα => ?_
      rcases (Finset.mem_filter.mp hα).2 with ⟨hsum_n, hl2_gt⟩
      -- Parallel-axis identity: on `∑ α c = n`, `∑ (α c - a₀)^2 ≥ ∑ (α c - n/k)^2 > 2k/q`.
      have hpar : ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          ≤ ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 := by
        have hsumR : ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (ne_of_gt hk_pos)]
          have : (∑ c : Fin k, ((α c : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_n
          linarith
        have hid : ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2
            = (∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2)
              + 2 * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) * (∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)))
              + (k : ℝ) * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 := by
          have hexp : ∀ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2
              = (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
                + 2 * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) * (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ))
                + ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 := fun c => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hid, hsumR, mul_zero, add_zero]
        nlinarith [sq_nonneg ((n : ℝ) / (k : ℝ) - (a₀ : ℝ))]
      have hquad_ge : (k : ℝ) / 2 ≤ ∑ c : Fin k, (q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum]
        have hgt : 2 * (k : ℝ) / q ≤ ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hgt (show 0 ≤ q / 4 by positivity)
        have hrew : (q / 4) * (2 * (k : ℝ) / q) = (k : ℝ) / 2 := by field_simp [ne_of_gt hq0]; ring
        linarith
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have hge1 : 1 ≤ Real.exp (-(k : ℝ) / 2) * Real.exp (∑ c : Fin k, (q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hprod_nn : 0 ≤ ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ) :=
        Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _
      have := mul_le_mul_of_nonneg_left hge1 hprod_nn
      linarith
    -- Factor `∑_{α : Fin k → Fin (n + 1)} ∏_c f(α c) = (∑_{a ≤ n} f a)^k`:
    have hfac : ∑ α : Fin k → Fin (n + 1),
          ∏ c : Fin k, (tiltedPMF n ν q (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))
        = (∑ a ∈ Finset.range (n + 1), tiltedPMF n ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) ^ k := by
      have hf1 : ∑ α : Fin k → Fin (n + 1),
            ∏ c : Fin k, (tiltedPMF n ν q (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))
          = ∏ _c : Fin k, ∑ a : Fin (n + 1),
              (tiltedPMF n ν q (a : ℕ) * Real.exp ((q / 4) * (((a : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2)) :=
        (Fintype.prod_sum (fun (_ : Fin k) (a : Fin (n + 1)) =>
          tiltedPMF n ν q (a : ℕ) * Real.exp ((q / 4) * (((a : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))).symm
      rw [hf1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun a => tiltedPMF n ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) (n + 1)
    rw [hfac] at hmarkov
    have hpow_le : (∑ a ∈ Finset.range (n + 1), tiltedPMF n ν q a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) ^ k
        ≤ (3 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (tiltedPMF_nonneg n hν q a) (Real.exp_pos _).le) hmgf k
    have hexp_pow : Real.exp (-(k : ℝ) / 2) = (Real.exp (-(1 / 2 : ℝ))) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hbase : Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ≤ 92 / 100 := by
      -- Since `exp(1/2) ≥ 1 + 1/2 + 1/8 = 13/8 = 1.625`, `exp(-1/2) ≤ 8/13`, and `(8/13)*(3/2) = 12/13 ≤ 92/100`?
      -- Wait: `12/13 = 0.92307... > 0.92`! Use 4 terms: `exp(1/2) ≥ 1 + 1/2 + 1/8 + 1/48 = 79/48`,
      -- `(48/79) * (3/2) = 72/79 = 0.91139 ≤ 92/100`!
      have he4 : (79 / 48 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 48 / 79 := by
        rw [Real.exp_neg]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 79 / 48) he4
        linarith [show (79 / 48 : ℝ)⁻¹ = 48 / 79 by norm_num]
      linarith
    calc
      ∑ α ∈ S_l2, ∏ c : Fin k, tiltedPMF n ν q (α c : ℕ)
          ≤ Real.exp (-(k : ℝ) / 2) * (3 / 2 : ℝ) ^ k :=
            le_trans hmarkov (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
      _ = (Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ)) ^ k := by rw [hexp_pow, mul_pow]
      _ ≤ (92 / 100 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  -- Divide `P_bad ≤ P_linf + P_l2` by `P_tot ≥ 1 / (1000 * √k * σ₀)`:
  have hdiv_le : P_bad / P_tot ≤ (1000 * Real.sqrt k * σ₀) * P_bad := by
    rw [div_le_iff₀ hPtot_pos]
    have hPbad_nn : 0 ≤ P_bad :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _
    have h1 := mul_le_mul_of_nonneg_right hPtot_lo hPbad_nn
    have h2 : 1 / (1000 * Real.sqrt k * σ₀) * P_bad ≤ P_tot * P_bad := h1
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1000 * Real.sqrt k * σ₀ by positivity)
    have hcancel : (1000 * Real.sqrt k * σ₀) * (1 / (1000 * Real.sqrt k * σ₀) * P_bad) = P_bad := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]
    linarith
  have hterm1 :
      (1000 * Real.sqrt k * σ₀)
          * ((k : ℝ) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀))
              * (2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))))
        = 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) := by
    field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; ring
  calc
    P_bad / P_tot ≤ (1000 * Real.sqrt k * σ₀) * P_bad := hdiv_le
    _ ≤ (1000 * Real.sqrt k * σ₀)
          * ((k : ℝ) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀))
                * (2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)))
              + (92 / 100 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
          + 1000 * Real.sqrt k * σ₀ * (92 / 100 : ℝ) ^ k := by
        rw [mul_add, hterm1]

/-- **Profile-Invariant Second-Moment Region Reduction (`gnmSecondMomentRegion ≤ B`):**
If `A ⊆ (Fin n → Fin k)` is closed under profile-preserving reassignments (in particular,
`tameColorings n k t_cap L2_cap`), and for every `σ, τ₀ ∈ A` the uniform average over
`τ ∈ mapsWithProfile (profile τ₀)` of `1_{R σ τ} * P(σ ∧ τ) / (P(σ) * P(τ))` is `≤ B`,
then `gnmSecondMomentRegion A R ≤ B`. -/
theorem gnm_secondMomentRegion_le_of_profile_avg {n m k : ℕ}
    (A : Finset (Fin n → Fin k)) (R : (Fin n → Fin k) → (Fin n → Fin k) → Prop)
    [DecidableRel R] {B : ℝ}
    (hm : m ≤ n.choose 2)
    (hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A))
    (hF : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hmA : ∀ σ ∈ A, m ≤ n.choose 2 - (monoEdges σ).card)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)))
    (havg : ∀ σ ∈ A, ∀ τ₀ ∈ A,
      let b : Fin k → ℕ := fun c => (colorClassFinset τ₀ c).card
      (∑ τ ∈ mapsWithProfile (n := n) b,
          if R σ τ then
            gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
              / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
          else 0) / ((mapsWithProfile (n := n) b).card : ℝ) ≤ B) :
    gnmSecondMomentRegion (n := n) (m := m) A R ≤ B := by
  have hprob_pos : ∀ σ ∈ A, 0 < gnmProb n m (fun G => isProperMap G σ) := by
    intro σ hσ
    rw [gnmProb_isProperMap, ← card_monoEdges σ]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (hmA σ hσ))) (Nat.cast_pos.mpr (Nat.choose_pos hm))
  have hrew_reg : gnmSecondMomentRegion (n := n) (m := m) A R
      = (∑ σ ∈ A, ∑ τ ∈ A, if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0)
          / (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 := by
    unfold gnmSecondMomentRegion
    dsimp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    split_ifs with hR
    · rw [← gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ τ (hF σ hσ τ hτ) (hmA σ hσ) (hmA τ hτ)]
      set Pσ := gnmProb n m (fun G => isProperMap G σ)
      set Pτ := gnmProb n m (fun G => isProperMap G τ)
      set Pστ := gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
      set E := gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      have hPσ : Pσ ≠ 0 := ne_of_gt (hprob_pos σ hσ)
      have hPτ : Pτ ≠ 0 := ne_of_gt (hprob_pos τ hτ)
      have hE : E ≠ 0 := ne_of_gt hEpos
      have hrew : (Pσ / E) * (Pτ / E) * (Pστ / (Pσ * Pτ)) = Pστ / E ^ 2 := by
        field_simp [hPσ, hPτ, hE]
      exact hrew
    · simp
  rw [hrew_reg, div_le_iff₀ (pow_pos hEpos 2)]
  -- Express `E[Y_A] = ∑ σ ∈ A, P(σ)`.
  have hE_eq : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      = ∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ) := by
    rw [gnmExp_coloringSubsetCount]
    exact Finset.sum_congr rfl fun σ _ => (gnmProb_isProperMap σ).symm
  -- Partition `A` by profile `prof τ := fun c => (colorClassFinset τ c).card`.
  let prof : (Fin n → Fin k) → (Fin k → ℕ) := fun τ c => (colorClassFinset τ c).card
  let P_set : Finset (Fin k → ℕ) := A.image prof
  have hfiber_eq : ∀ b ∈ P_set, A.filter (fun τ => prof τ = b) = mapsWithProfile b := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨τ₀, hτ₀, rfl⟩
    ext τ
    simp only [Finset.mem_filter, mapsWithProfile, Finset.mem_univ, true_and, prof]
    constructor
    · intro ⟨_, h⟩ c; exact congrFun h c
    · intro h; exact ⟨(hprof_inv τ₀ τ (fun c => (h c).symm)).mp hτ₀, funext h⟩
  have hprob_const : ∀ (b : Fin k → ℕ), ∀ τ₁ ∈ mapsWithProfile b, ∀ τ₂ ∈ mapsWithProfile b,
      gnmProb n m (fun G => isProperMap G τ₁) = gnmProb n m (fun G => isProperMap G τ₂) := by
    intro b τ₁ h1 τ₂ h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [gnmProb_isProperMap, gnmProb_isProperMap]
    congr 4; refine Finset.sum_congr rfl fun c _ => by rw [h1' c, h2' c]
  -- For each `σ ∈ A`, bound `∑ τ ∈ A, if R σ τ then P(σ ∧ τ) else 0 ≤ B * P(σ) * E[Y_A]`.
  have hinner : ∀ σ ∈ A,
      (∑ τ ∈ A, if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0)
        ≤ B * gnmProb n m (fun G => isProperMap G σ) * (∑ τ ∈ A, gnmProb n m (fun G => isProperMap G τ)) := by
    intro σ hσ
    have hpart1 : (∑ τ ∈ A, if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0)
        = ∑ b ∈ P_set, ∑ τ ∈ mapsWithProfile b,
            if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := P_set)
        (fun τ hτ => Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)]
      exact Finset.sum_congr rfl fun b hb => by rw [hfiber_eq b hb]
    have hpart2 : ∑ τ ∈ A, gnmProb n m (fun G => isProperMap G τ)
        = ∑ b ∈ P_set, ∑ τ ∈ mapsWithProfile b, gnmProb n m (fun G => isProperMap G τ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := P_set)
        (fun τ hτ => Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)]
      exact Finset.sum_congr rfl fun b hb => by rw [hfiber_eq b hb]
    rw [hpart1, hpart2, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨τ₀, hτ₀, rfl⟩
    have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) (prof τ₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
    have hcard_pos : (0 : ℝ) < ((mapsWithProfile (n := n) (prof τ₀)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨τ₀, hτ₀_mem⟩)
    have hPσ_pos : 0 < gnmProb n m (fun G => isProperMap G σ) := hprob_pos σ hσ
    have hPτ₀_pos : 0 < gnmProb n m (fun G => isProperMap G τ₀) := hprob_pos τ₀ hτ₀
    have hsum_τ : ∑ τ ∈ mapsWithProfile (n := n) (prof τ₀), gnmProb n m (fun G => isProperMap G τ)
        = ((mapsWithProfile (n := n) (prof τ₀)).card : ℝ) * gnmProb n m (fun G => isProperMap G τ₀) := by
      calc
        ∑ τ ∈ mapsWithProfile (n := n) (prof τ₀), gnmProb n m (fun G => isProperMap G τ)
            = ∑ _τ ∈ mapsWithProfile (n := n) (prof τ₀), gnmProb n m (fun G => isProperMap G τ₀) :=
              Finset.sum_congr rfl fun τ hτ => hprob_const (prof τ₀) τ hτ τ₀ hτ₀_mem
        _ = ((mapsWithProfile (n := n) (prof τ₀)).card : ℝ) * gnmProb n m (fun G => isProperMap G τ₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_τ]
    have hrew_lhs :
        (∑ τ ∈ mapsWithProfile (prof τ₀),
            if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0)
          = (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ₀))
              * ∑ τ ∈ mapsWithProfile (prof τ₀),
                  if R σ τ then
                    gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
                      / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
                  else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      split_ifs
      · rw [hprob_const (prof τ₀) τ hτ τ₀ hτ₀_mem]
        exact (mul_div_cancel₀ _ (ne_of_gt (mul_pos hPσ_pos hPτ₀_pos))).symm
      · ring
    rw [hrew_lhs]
    have havg_le := (div_le_iff₀ hcard_pos).mp (havg σ hσ τ₀ hτ₀)
    have hmul := mul_le_mul_of_nonneg_left havg_le (mul_pos hPσ_pos hPτ₀_pos).le
    linarith
  calc
    (∑ σ ∈ A, ∑ τ ∈ A, if R σ τ then gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) else 0)
        ≤ ∑ σ ∈ A, B * gnmProb n m (fun G => isProperMap G σ) * (∑ τ ∈ A, gnmProb n m (fun G => isProperMap G τ)) :=
          Finset.sum_le_sum hinner
    _ = B * (∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    _ = B * (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 := by rw [hE_eq]

/-- **Complete Finite Engine 2 Region-I Profile-Average Bound:**
Directly combines `gnm_pair_ratio_le_tangent_envelope`, `hypergeom_poisson_mgf_cancellation_bound`,
and `engine2_profile_exp_tilt_bound` for ANY fixed `σ, τ₀ : Fin n → Fin k` with class sizes `≤ s_max`! -/
theorem engine2_regionI_profile_avg_le {n m k s_max C_max q_cut c₀ : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s_max) (hmn : m < n.choose 2)
    (σ τ₀ : Fin n → Fin k)
    (hσ : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ₀ : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (hsumF : (monoEdges σ).card + (monoEdges τ₀).card + m ≤ n.choose 2)
    (hc1 : c₀ ≤ (monoEdges σ).card) (hc2 : c₀ ≤ (monoEdges τ₀).card)
    {Q_max : ℝ} (hQpos : 0 < Q_max)
    (hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2)
    (hCq : C_max < q_cut) (hqn : 2 * q_cut < n)
    (hF_pos : 0 < (n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    let M0 : ℕ := N - F₁ - F₂ + c₀ + 1
    let θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - m : ℕ) : ℝ))
    let f_den : ℝ := 2 * ((n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
    let α₂ : ℝ := (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
    let α_mid : ℝ := (n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
    let b : Fin k → ℕ := fun c => (colorClassFinset τ₀ c).card
    let E_cancel : ℝ :=
      lam * ((m : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - m : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)))
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionI 3 σ τ then
          gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1))
            / (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ))
        + Real.exp (E_cancel - lam * (Real.exp θ - 1))
            * (2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
                + (∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ))
                + Real.exp (θ * ((n : ℝ) / 2))
                    * ((F₁.choose q_cut : ℕ) : ℝ)
                    * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by
  intro N F₁ F₂ lam M0 θ f_den α₂ α_mid b E_cancel
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  have hcard_pos : (0 : ℝ) < ((mapsWithProfile (n := n) b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨τ₀, hτ₀_mem⟩)
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (show 0 < M0 by omega)
  have hM0m_pos : (0 : ℝ) < ((M0 - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - m by omega)
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    refine Real.log_nonneg ((one_le_div hM0m_pos).mpr ?_)
    exact_mod_cast Nat.sub_le M0 m
  have hR_pos : 0 < hypergeomOverlapRatio N m F₁ F₂ c₀ := by
    unfold hypergeomOverlapRatio
    have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  -- Bound the tangent prefactor `R(c₀) * exp(-c₀ * θ)` via `hypergeom_poisson_mgf_cancellation_bound`!
  have hcancel := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := m) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
    hsumF hc1 hc2 hmn
  dsimp only at hcancel
  have hpref_le : hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (-(c₀ : ℝ) * θ)
      ≤ Real.exp (E_cancel - lam * (Real.exp θ - 1)) := by
    have hlog : Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (-(c₀ : ℝ) * θ))
        ≤ E_cancel - lam * (Real.exp θ - 1) := by
      rw [Real.log_mul (ne_of_gt hR_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (mul_pos hR_pos (Real.exp_pos _))] at hexp
  -- Apply `gnm_pair_ratio_le_tangent_envelope` pointwise for each `τ ∈ mapsWithProfile b`:
  have hF_eq : ∀ τ ∈ mapsWithProfile (n := n) b, (monoEdges τ).card = F₂ := fun τ hτ => by
    dsimp only [F₂]
    rw [card_monoEdges τ, card_monoEdges τ₀]
    exact Finset.sum_congr rfl fun c _ => by rw [(Finset.mem_filter.mp hτ).2 c]
  have hstep1 :
      (∑ τ ∈ mapsWithProfile (n := n) b,
          if isRegionI 3 σ τ then
            gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
              / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
          else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
        ≤ (hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (-(c₀ : ℝ) * θ))
            * ((∑ τ ∈ mapsWithProfile (n := n) b,
                if isRegionI 3 σ τ then
                  Real.exp (θ * (overlapBadEdges σ τ : ℝ))
                else 0) / ((mapsWithProfile (n := n) b).card : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ hτ => ?_) hcard_pos.le
    by_cases hR : isRegionI 3 σ τ
    · simp only [hR, ↓reduceIte]
      have hFτ := hF_eq τ hτ
      have henv := gnm_pair_ratio_le_tangent_envelope (n := n) (m := m) σ τ (by omega) (by omega) c₀
      dsimp only at henv
      rw [hFτ] at henv
      refine le_trans henv (le_of_eq ?_)
      have hexp : Real.exp (((overlapBadEdges σ τ : ℝ) - (c₀ : ℝ)) * θ)
          = Real.exp (-(c₀ : ℝ) * θ) * Real.exp (θ * (overlapBadEdges σ τ : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    · simp only [hR, ↓reduceIte, mul_zero, le_rfl]
  -- Apply `engine2_profile_exp_tilt_bound`:
  have hprof := engine2_profile_exp_tilt_bound hn hs σ b τ₀ hτ₀_mem hσ hτ₀
    hθ_nn hQpos hQ_half hCq hqn hF_pos
  dsimp only at hprof
  have havg_nn : 0 ≤ (∑ τ ∈ mapsWithProfile (n := n) b,
      if isRegionI 3 σ τ then
        Real.exp (θ * (overlapBadEdges σ τ : ℝ))
      else 0) / ((mapsWithProfile (n := n) b).card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl) hcard_pos.le
  have hcomb := le_trans hstep1 (mul_le_mul hpref_le hprof havg_nn (Real.exp_pos _).le)
  refine le_trans hcomb (le_of_eq ?_)
  have hmerge : Real.exp (E_cancel - lam * (Real.exp θ - 1)) * Real.exp (α₂ * (Real.exp θ - 1))
      = Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add, mul_add, mul_add, ← mul_div_assoc, hmerge]
  ring

end ChiGnpE2E
