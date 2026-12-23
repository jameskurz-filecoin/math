module

public import Mathlib.Data.List.GetD
public import Vizing.Round9Boundary
public import Vizing.Round9Facts
public import Vizing.RowIdentities

@[expose] public section

/-! The strict 3503/5000 bound. The compact table is indexed from zero.
The default entry on an out-of-range lookup is the first proved row. -/
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem Point.contradiction {p : Point} (h : p.Facts) (hn : ∀ j, 0 ≤ p.vec j)
    (hy : 0 ≤ p.y) (hyx : p.y ≤ p.x) (hxy : p.x - p.y ≤ 509/5000) : False := by
  have hall : ∀ a ∈ table, p.valid a := by
    simp only [table,List.forall_mem_cons]
    exact ⟨Point.valid0 h, Point.valid1 h, Point.valid2 h, Point.valid3 h,
      Point.valid4 h, Point.valid5 h, Point.valid6 h, Point.valid7 h,
      Point.valid8 h, Point.valid9 h, Point.valid10 h, Point.valid11 h,
      Point.valid12 h, Point.valid13 h, Point.valid14 h, Point.valid15 h,
      Point.valid16 h, Point.valid17 h, Point.valid18 h, Point.valid19 h,
      Point.valid20 h, Point.valid21 h, Point.valid22 h, Point.valid23 h,
      Point.valid24 h, Point.valid25 h, Point.valid26 h, Point.valid27 h,
      Point.valid28 h, Point.valid29 h, Point.valid30 h, Point.valid31 h,
      Point.valid32 h, Point.valid33 h, Point.valid34 h, Point.valid35 h,
      Point.valid36 h, Point.valid37 h, Point.valid38 h, Point.valid39 h,
      Point.valid40 h, Point.valid41 h, Point.valid42 h, Point.valid43 h, by simp⟩
  apply exclude hy hyx h.left.hx hxy hn rfl
  intro k
  change p.valid (table.getD k row0)
  by_cases hk : k < table.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hall _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    exact Point.valid0 h

theorem no_counterexample_oriented
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hm : 0 < gamma G) (hn : 0 < gamma H)
    (hyx : (rho H : ℝ) / (gamma H : ℝ) ≤ (rho G : ℝ) / (gamma G : ℝ))
    (hle : (D.card : ℝ) ≤ (3503 / 5000 : ℝ) * (gamma G : ℝ) * (gamma H : ℝ)) : False := by
  classical
  -- Step 1: Pick maximum packings PG and PH
  obtain ⟨PG, _, hPG, hPG_card⟩ := exists_max_packing G Finset.univ
  obtain ⟨PH, _, hPH, hPH_card⟩ := exists_max_packing H Finset.univ
  change PG.card = rho G at hPG_card
  change PH.card = rho H at hPH_card
  set m : ℝ := (gamma G : ℝ)
  set n : ℝ := (gamma H : ℝ)
  set x : ℝ := (rho G : ℝ) / m
  set y : ℝ := (rho H : ℝ) / n
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hmn_pos : 0 < m * n := mul_pos hm_pos hn_pos
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos G hm)) hm_pos
  have hy_pos : 0 < y := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos H hn)) hn_pos
  have hx_le1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet G Finset.univ))
  have hy_le1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hc_le : (D.card : ℝ) / (m * n) ≤ 3503 / 5000 := by
    rw [div_le_iff₀ hmn_pos]; linarith
  -- Step 2: Deduce `x - y ≤ 509/5000` from `packing_potential_A2`
  have hxy : x - y ≤ 509 / 5000 := by
    have hpot := packing_potential_A2 hD hn hPG
    have hl_nn : 0 ≤ ∑ g ∈ PG, ellG (G := G) (H := H) D g :=
      Finset.sum_nonneg fun g _ => ellG_nonneg hD g
    have hk_nn : 0 ≤ ∑ g ∈ PG, kayG (G := G) (H := H) D g :=
      Finset.sum_nonneg fun g _ => kayG_nonneg hD g
    have hA_pos : 0 < 2 - y := by linarith
    have hphi_nn : 0 ≤ n * ∑ g ∈ Finset.univ \ closedNbhdSet G PG,
        phi (2 - y) 2 (((layerG D g).card : ℝ) / n) :=
      mul_nonneg hn_pos.le (Finset.sum_nonneg fun g _ =>
        phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
    have h0 : 0 ≤ 3 * (D.card : ℝ) - 2 * m * n + m * (rho H : ℝ) - n * (PG.card : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right h0 hmn_pos.le
    rw [zero_div, hPG_card] at hdiv
    have heq : (3 * (D.card : ℝ) - 2 * m * n + m * (rho H : ℝ) - n * (rho G : ℝ)) / (m * n) =
        3 * ((D.card : ℝ) / (m * n)) - 2 + y - x := by
      dsimp only [x, y]; field_simp [hm_pos.ne', hn_pos.ne']
    rw [heq] at hdiv; linarith
  -- Step 3: Deduce `x < 1/2` (and hence `x ≤ 1/2`, `y ≤ 1/2`) from `x ≤ 3503/5000` and `M_U ≥ 0`
  have hx_target : x ≤ 3503 / 5000 := by
    have h1 : PG.card * gamma H ≤ D.card := by
      have hbi : (D.filter (fun p => p.1 ∈ closedNbhdSet G PG)).card =
          ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card := card_filter_closedNbhdSet_of_packing D hPG
      have hge : PG.card * gamma H ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card := by
        calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
          _ ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card :=
              Finset.sum_le_sum fun p _ => gamma_le_slice_closedNbhd hD p
      have hleD : (D.filter (fun p => p.1 ∈ closedNbhdSet G PG)).card ≤ D.card :=
        Finset.card_le_card (filter_subset _ _)
      omega
    have h1r : (PG.card : ℝ) * n ≤ (D.card : ℝ) := by dsimp only [n]; exact_mod_cast h1
    rw [hPG_card] at h1r
    have hdiv := div_le_div_of_nonneg_right h1r hmn_pos.le
    have hx_eq : (rho G : ℝ) * n / (m * n) = x := by dsimp only [x]; field_simp [hm_pos.ne', hn_pos.ne']
    rw [hx_eq] at hdiv; linarith
  have hx_half : x ≤ 1 / 2 := by
    have h1x : 0 < 1 - x := by linarith
    set JU : ℝ := 3 - 2 * ((3503 / 5000 : ℝ) - x) / (1 - x)
    have hJU_pos : 0 < JU := by
      dsimp only [JU]; rw [sub_pos, div_lt_iff₀ h1x]; linarith
    have hJU_adm : ∀ C : Finset W, JU * n - 3 * (C.card : ℝ) ≤ ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
      intro C
      have htp := two_packing_dom_bound hD hPG
      have hPG_le : PG.card ≤ gamma G := packing_le_gammaSet (subset_univ _) hPG
      have htp_r : 2 * (PG.card : ℝ) * n + (m - (PG.card : ℝ)) * (rho2 H : ℝ) ≤ 2 * (D.card : ℝ) := by
        have hcast : (2 : ℝ) * (PG.card : ℝ) * n + ((gamma G - PG.card : ℕ) : ℝ) * (rho2 H : ℝ) ≤
            2 * (D.card : ℝ) := by dsimp only [n]; exact_mod_cast htp
        rw [Nat.cast_sub hPG_le] at hcast; exact hcast
      have hPGc : (PG.card : ℝ) = m * x := by rw [hPG_card]; dsimp only [x]; field_simp [hm_pos.ne']
      have hrho2_le : (rho2 H : ℝ) / n ≤ 2 * ((3503 / 5000 : ℝ) - x) / (1 - x) := by
        rw [div_le_div_iff₀ hn_pos h1x]
        have hdiv := div_le_div_of_nonneg_right htp_r hmn_pos.le
        rw [hPGc] at hdiv
        have h1 : (2 * (m * x) * n + (m - m * x) * (rho2 H : ℝ)) / (m * n) =
            2 * x + (1 - x) * ((rho2 H : ℝ) / n) := by field_simp [hm_pos.ne', hn_pos.ne']
        have h2 : 2 * (D.card : ℝ) / (m * n) = 2 * ((D.card : ℝ) / (m * n)) := by ring
        rw [h1, h2] at hdiv
        have h3 : (1 - x) * ((rho2 H : ℝ) / n) ≤ 2 * ((3503 / 5000 : ℝ) - x) := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hn_pos.le
        have h5 : (1 - x) * ((rho2 H : ℝ) / n) * n = (rho2 H : ℝ) * (1 - x) := by
          field_simp [hn_pos.ne']
        linarith
      have hadm := admissible_J2 hn C
      have hmul : JU * n ≤ (3 - (rho2 H : ℝ) / n) * n :=
        mul_le_mul_of_nonneg_right (by dsimp only [JU]; linarith) hn_pos.le
      dsimp only [n] at hmul; linarith
    have hpot := packing_potential_j3 hD hn hPG JU hJU_pos hJU_adm
    have hl_nn : 0 ≤ ∑ g ∈ PG, ellG (G := G) (H := H) D g := Finset.sum_nonneg fun g _ => ellG_nonneg hD g
    have hk_nn : 0 ≤ ∑ g ∈ PG, kayG (G := G) (H := H) D g := Finset.sum_nonneg fun g _ => kayG_nonneg hD g
    have hphi_nn : 0 ≤ n * ∑ g ∈ Finset.univ \ closedNbhdSet G PG,
        phi JU 3 (((layerG D g).card : ℝ) / n) :=
      mul_nonneg hn_pos.le (Finset.sum_nonneg fun g _ =>
        phi_nonneg hJU_pos (by norm_num) (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
    have h0 : 0 ≤ 4 * (D.card : ℝ) - JU * m * n - (4 * n - (rho H : ℝ) - JU * n) * (PG.card : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right h0 hmn_pos.le
    rw [zero_div, hPG_card] at hdiv
    have hMU : (4 * (D.card : ℝ) - JU * m * n - (4 * n - (rho H : ℝ) - JU * n) * (rho G : ℝ)) / (m * n) =
        4 * ((D.card : ℝ) / (m * n)) - JU - (4 - y - JU) * x := by
      dsimp only [x, y]; field_simp [hm_pos.ne', hn_pos.ne']
    rw [hMU] at hdiv
    have hMU_val : (3503 / 1250 : ℝ) - JU - (4 - y - JU) * x = 3009 / 2500 - 3 * x + x * y := by
      dsimp only [JU]; field_simp [h1x.ne']; ring
    have hquad : 0 ≤ 3009 / 2500 - 3 * x + x ^ 2 := by
      have hxy_mul : x * y ≤ x * x := mul_le_mul_of_nonneg_left hyx hx_pos.le
      nlinarith
    -- On [1/2, 1], 3009/2500 - 3x + x^2 = (x - 1/2)*(x - 5/2) - 29/625 < 0
    by_contra hgt; push Not at hgt
    have hneg : 3009 / 2500 - 3 * x + x ^ 2 = (x - 1 / 2) * (x - 5 / 2) - 29 / 625 := by ring
    nlinarith
  have hy_half : y ≤ 1 / 2 := le_trans hyx hx_half
  -- Step 4: Choose residual packings R (via extract) and R' (via swap)
  choose R hR_spec using fun h => extract hD hPG h
  let D' := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hD
  choose R' hR'_spec using fun p => extract hD' hPH p
  have hlayer_swap : ∀ p : V, layerH D' p = layerG D p := fun p => layerH_swap D p
  have hV'_swap : ∀ p : V,
      (D'.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H PH ∧ q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card =
      (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ Finset.univ \ closedNbhdSet H PH)).card := by
    intro p
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h3, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h3, h1, h2⟩, by simp⟩
  let d : VizingData G H (3503/5000) := {
    D := D, hD := hD, hm := hm, hn := hn, hle := hle,
    PG := PG, hPG := hPG, hPG_card := hPG_card,
    PH := PH, hPH := hPH, hPH_card := hPH_card,
    hx_half := hx_half, hy_half := hy_half,
    R := R,
    hR_sub := fun h _ => (hR_spec h).1,
    hR_pack := fun h _ => (hR_spec h).2.1,
    hR_2m := fun h _ => (hR_spec h).2.2.1,
    hR_eq11 := fun h _ => by convert (hR_spec h).2.2.2.1 using 2; simp [mem_sdiff, mem_univ],
    hR_leV := fun h _ => (hR_spec h).2.2.2.2.1,
    R' := R',
    hR'_sub := fun p _ => by have h := (hR'_spec p).1; rw [hlayer_swap p] at h; exact h,
    hR'_pack := fun p _ => (hR'_spec p).2.1,
    hR'_2n := fun p _ => by have h := (hR'_spec p).2.2.1; rw [hlayer_swap p] at h; exact h,
    hR'_eq11 := fun p _ => by
      have h := (hR'_spec p).2.2.2.1
      have h' : 2 * gamma H ≤ 2 * (layerH D' p).card +
          2 * (PH.filter (fun h0 => ∃ h' ∈ closedNbhd H h0, h' ∉ closedNbhdSet H (layerH D' p))).card +
          (D'.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H PH ∧ q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card +
          (R' p ∩ (Finset.univ \ closedNbhdSet H PH)).card := by
        convert h using 2; simp [mem_sdiff, mem_univ]
      rw [hlayer_swap p, hV'_swap p] at h'; exact h',
    hR'_leV := fun p _ => by have h := (hR'_spec p).2.2.2.2.1; rw [hV'_swap p] at h; exact h
  }
  have hc : d.clear := fun h _ => (hR_spec h).2.2.2.2.2
  have hc' : d.swap.clear := fun p _ => (hR'_spec p).2.2.2.2.2
  exact Point.contradiction (d.facts (d.boundary hc hc')) d.nn hy_pos.le hyx hxy

end Vizing.Round9

namespace Vizing

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The compact bound is strict when both domination numbers are positive. -/
theorem vizing_07006_strict (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hm : 0 < gamma G) (hn : 0 < gamma H) :
    3503 * gamma G * gamma H < 5000 * gamma (boxProd G H) := by
  classical
  obtain ⟨D, hD, hDcard⟩ := exists_min_cover (boxProd G H) Finset.univ
  have hDdom : IsDomSet (boxProd G H) D := hD
  by_contra hnot
  have hle_nat : 5000 * D.card ≤ 3503 * gamma G * gamma H := by
    rw [hDcard]; exact Nat.le_of_not_lt hnot
  have hle : (D.card : ℝ) ≤ (3503 / 5000 : ℝ) * (gamma G : ℝ) * (gamma H : ℝ) := by
    have h1 : (5000 : ℝ) * (D.card : ℝ) ≤ 3503 * (gamma G : ℝ) * (gamma H : ℝ) := by exact_mod_cast hle_nat
    linarith
  by_cases hyx : (rho H : ℝ) / (gamma H : ℝ) ≤ (rho G : ℝ) / (gamma G : ℝ)
  · exact Round9.no_counterexample_oriented hDdom hm hn hyx hle
  · push Not at hyx
    let D' := D.image Prod.swap
    have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hDdom
    have hle' : (D'.card : ℝ) ≤ (3503 / 5000 : ℝ) * (gamma H : ℝ) * (gamma G : ℝ) := by
      rw [Finset.card_image_of_injective D Prod.swap_injective]; linarith
    exact Round9.no_counterexample_oriented hD' hn hm hyx.le hle'

/-- **Main Theorem (Universal Weak Form for ALL Finite Simple Graphs, Including Empty Ones):**
For ALL finite simple graphs `G` and `H`:
`3503 * γ(G) * γ(H) ≤ 5000 * γ(G □ H)`. -/
theorem vizing_07006 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    3503 * gamma G * gamma H ≤ 5000 * gamma (boxProd G H) := by
  by_cases hm : gamma G = 0
  · rw [hm]; simp
  · by_cases hn : gamma H = 0
    · rw [hn]; simp
    · exact Nat.le_of_lt (vizing_07006_strict G H (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))

end Vizing
