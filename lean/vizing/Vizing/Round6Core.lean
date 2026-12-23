module

public import Vizing.Inequalities

@[expose] public section

/-!
# Round 6 Core Inequalities (Eqs. 10, 12, 17, 18, 19)

Formalizes the sharpened Round 6 graph-theoretic and real-algebraic inequalities on top of
`Vizing.Blocks` and `Vizing.Inequalities`:
1. `exists_single_residual_packing` (Eq. 10): for ANY `C' ⊆ V`, one packing `R ⊆ U = V \ N[C']`
   simultaneously bounding `|U| + |R|` and `|U ∩ W_G| + |R ∩ W_G|`.
2. `phi_tangent_all` & `inverse_swap_unified` (Eq. 19): unified inverse-swap bound for both
   `j = 2` and `j = 3`, all `r ≥ 1`, `B ≤ 1 - y`, `y ≤ 1/2`, including the occupied-block
   `-s * ℓ_p + h * k_p` term with `h = min 1 (s / 2)`.
3. `duplicate_witness_eq12` (Eq. 12): `r_g + q_g ≤ s_g`, `r_g + t_g - s_g ≤ y`, `r_g * t_g ≤ y * s_g`,
   and `∑_{h ∈ P_H} (|P_G| - |R_h|) + ∑_{g ∈ W_G} n * δ_g ≤ ∑_{h ∈ P_H} kayH D h`.
4. `moment_eq17` (Eq. 17) & `tangent_eq18` (Eq. 18): quadratic moment and coupled potential tangents.
-/

namespace Vizing

open Finset

section Round6Core

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Eq. (10) (Simultaneous Single Residual Packing for Arbitrary `C' ⊆ V`):**
For any packing `PG` in `G` and ANY subset `C' ⊆ V`, letting `U = V \ N[C']` and
`WG = V \ N[PG]`, there exists a single packing `R ⊆ U` simultaneously satisfying:
1. `2 * γ(G) ≤ 2 * |C'| + |U| + |R|`,
2. `2 * γ(G) ≤ 2 * |PG| + 2 * |C' \ PG| + |U ∩ WG| + |R ∩ WG|`. -/
lemma exists_single_residual_packing
    {PG : Finset V} (hPG : IsPacking G PG) (C' : Finset V) :
    let U := Finset.univ \ closedNbhdSet G C'
    let WG := Finset.univ \ closedNbhdSet G PG
    ∃ R : Finset V,
      R ⊆ U ∧
      IsPacking G R ∧
      2 * gamma G ≤ 2 * C'.card + U.card + R.card ∧
      2 * gamma G ≤ 2 * PG.card + 2 * (C' \ PG).card + (U ∩ WG).card + (R ∩ WG).card := by
  classical
  intro U WG
  let PG_hit := PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∈ U)
  let PG_ge2 := PG.filter (fun p => 2 ≤ (U ∩ closedNbhd G p).card)
  let U₁ := U \ closedNbhdSet G PG_ge2
  -- Removed vertices U \ U₁ have size ≥ 2 * |PG_ge2|.
  have hrem_ge : 2 * PG_ge2.card + U₁.card ≤ U.card := by
    have hpart : (U ∩ closedNbhdSet G PG_ge2).card + U₁.card = U.card := by
      have hdisj : Disjoint (U ∩ closedNbhdSet G PG_ge2) U₁ := by
        rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hunion : (U ∩ closedNbhdSet G PG_ge2) ∪ U₁ = U := by
        ext g; simp only [U₁, mem_union, mem_inter, mem_sdiff]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbi : (U ∩ closedNbhdSet G PG_ge2).card = ∑ p ∈ PG_ge2, (U ∩ closedNbhd G p).card := by
      have hdisj : Set.PairwiseDisjoint (PG_ge2 : Set V) (fun p => U ∩ closedNbhd G p) := by
        intro p₁ hp₁ p₂ hp₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro g h1 h2
        exact Finset.disjoint_left.mp
          (hPG p₁ (mem_filter.mp hp₁).1 p₂ (mem_filter.mp hp₂).1 hne)
          (mem_inter.mp h1).2 (mem_inter.mp h2).2
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext g
      simp only [mem_inter, mem_closedNbhdSet, mem_biUnion]
      constructor
      · rintro ⟨hgU, p, hp, hgp⟩; exact ⟨p, hp, hgU, hgp⟩
      · rintro ⟨p, hp, hgU, hgp⟩; exact ⟨hgU, p, hp, hgp⟩
    have hge2 : 2 * PG_ge2.card ≤ ∑ p ∈ PG_ge2, (U ∩ closedNbhd G p).card := by
      calc 2 * PG_ge2.card = ∑ _p ∈ PG_ge2, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ PG_ge2, (U ∩ closedNbhd G p).card := Finset.sum_le_sum fun p hp => (mem_filter.mp hp).2
    omega
  have hge2_sub_hit : PG_ge2 ⊆ PG_hit := by
    intro p hp
    have hpPG : p ∈ PG := (mem_filter.mp hp).1
    have hpos : 0 < (U ∩ closedNbhd G p).card := by have := (mem_filter.mp hp).2; omega
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    exact mem_filter.mpr ⟨hpPG, g, (mem_inter.mp hg).2, (mem_inter.mp hg).1⟩
  have hU1_notW_le : (U₁ \ WG).card + PG_ge2.card ≤ PG_hit.card := by
    have hsub_bi : U₁ \ WG ⊆ (PG_hit \ PG_ge2).biUnion (fun p => U ∩ closedNbhd G p) := by
      intro g hg
      have hgU1 : g ∈ U₁ := (mem_sdiff.mp hg).1
      have hgU : g ∈ U := (mem_sdiff.mp hgU1).1
      have hgNotGe2 : g ∉ closedNbhdSet G PG_ge2 := (mem_sdiff.mp hgU1).2
      have hgNotW : g ∉ WG := (mem_sdiff.mp hg).2
      have hgNPG : g ∈ closedNbhdSet G PG := by
        by_contra hnot
        exact hgNotW (mem_sdiff.mpr ⟨mem_univ g, hnot⟩)
      rcases mem_closedNbhdSet.mp hgNPG with ⟨p, hpPG, hgp⟩
      have hpHit : p ∈ PG_hit := mem_filter.mpr ⟨hpPG, g, hgp, hgU⟩
      have hpNotGe2 : p ∉ PG_ge2 := fun hp2 => hgNotGe2 (mem_closedNbhdSet.mpr ⟨p, hp2, hgp⟩)
      exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hpHit, hpNotGe2⟩, mem_inter.mpr ⟨hgU, hgp⟩⟩
    have hcard_le : (U₁ \ WG).card ≤ ∑ p ∈ PG_hit \ PG_ge2, (U ∩ closedNbhd G p).card :=
      (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    have heach_le1 : ∑ p ∈ PG_hit \ PG_ge2, (U ∩ closedNbhd G p).card ≤ (PG_hit \ PG_ge2).card := by
      calc ∑ p ∈ PG_hit \ PG_ge2, (U ∩ closedNbhd G p).card
          ≤ ∑ _p ∈ PG_hit \ PG_ge2, 1 := by
            apply Finset.sum_le_sum
            intro p hp
            have hpPG : p ∈ PG := (mem_filter.mp (mem_sdiff.mp hp).1).1
            have hpNot2 : p ∉ PG_ge2 := (mem_sdiff.mp hp).2
            have hlt : ¬ (2 ≤ (U ∩ closedNbhd G p).card) := fun h2 => hpNot2 (mem_filter.mpr ⟨hpPG, h2⟩)
            omega
        _ = (PG_hit \ PG_ge2).card := by simp
    have hdiff : (PG_hit \ PG_ge2).card + PG_ge2.card = PG_hit.card := by
      rw [Finset.card_sdiff_of_subset hge2_sub_hit]
      have := Finset.card_le_card hge2_sub_hit
      omega
    omega
  -- Crucial bound: PG_hit ⊆ PG \ C', so |C'| + |PG_hit| ≤ |PG| + |C' \ PG|!
  have hhit_sub : PG_hit ⊆ PG \ C' := by
    intro p hp
    have hpPG : p ∈ PG := (mem_filter.mp hp).1
    obtain ⟨g, hgp, hgU⟩ := (mem_filter.mp hp).2
    refine mem_sdiff.mpr ⟨hpPG, fun hpC => ?_⟩
    exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨p, hpC, hgp⟩)
  have hC_hit_le : C'.card + PG_hit.card ≤ PG.card + (C' \ PG).card := by
    have h1 : PG_hit.card ≤ (PG \ C').card := Finset.card_le_card hhit_sub
    have h2 : (PG \ C').card + (PG ∩ C').card = PG.card := Finset.card_sdiff_add_card_inter PG C'
    have h3 : (C' \ PG).card + (C' ∩ PG).card = C'.card := Finset.card_sdiff_add_card_inter C' PG
    rw [Finset.inter_comm] at h3
    omega
  -- Peel pairs from U₁ using pair_peel_packing!
  obtain ⟨R, M, jMix, jW, hRU1, hRpack, hcov, hMcard, htot, hmix, hW⟩ :=
    pair_peel_packing G WG U₁
  have hRU : R ⊆ U := hRU1.trans sdiff_subset
  have hdom : IsDomSet G (C' ∪ PG_ge2 ∪ M ∪ R) := by
    intro g _
    by_cases hgC : g ∈ closedNbhdSet G C'
    · rcases mem_closedNbhdSet.mp hgC with ⟨c, hc, hgc⟩
      exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ (mem_union_left _ (mem_union_left _ hc)), hgc⟩
    · have hgU : g ∈ U := mem_sdiff.mpr ⟨mem_univ g, hgC⟩
      by_cases hg2 : g ∈ closedNbhdSet G PG_ge2
      · rcases mem_closedNbhdSet.mp hg2 with ⟨p, hp, hgp⟩
        exact mem_closedNbhdSet.mpr ⟨p, mem_union_left _ (mem_union_left _ (mem_union_right _ hp)), hgp⟩
      · have hgU1 : g ∈ U₁ := mem_sdiff.mpr ⟨hgU, hg2⟩
        rcases mem_closedNbhdSet.mp (hcov hgU1) with ⟨x, hx, hgx⟩
        rcases mem_union.mp hx with hxM | hxR
        · exact mem_closedNbhdSet.mpr ⟨x, mem_union_left _ (mem_union_right _ hxM), hgx⟩
        · exact mem_closedNbhdSet.mpr ⟨x, mem_union_right _ hxR, hgx⟩
  have hgam_le : gamma G ≤ C'.card + PG_ge2.card + M.card + R.card := by
    calc gamma G ≤ (C' ∪ PG_ge2 ∪ M ∪ R).card := gammaSet_le_card hdom
      _ ≤ (C' ∪ PG_ge2 ∪ M).card + R.card := card_union_le _ _
      _ ≤ (C' ∪ PG_ge2).card + M.card + R.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ C'.card + PG_ge2.card + M.card + R.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have hR_split : (R \ WG).card + (R ∩ WG).card = R.card := by
    have hdisj : Disjoint (R \ WG) (R ∩ WG) := by
      rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hunion : (R \ WG) ∪ (R ∩ WG) = R := by
      ext g; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU1W_le : (U₁ ∩ WG).card ≤ (U ∩ WG).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right sdiff_subset)
  refine ⟨R, hRU, hRpack, ?_, ?_⟩ <;> omega

/-- **Unified Scalar Tangent for `φ_{J, j}` (Eq. 19 core):**
For any `j ≥ 2`, `J > 0`, `r ≥ 1`, `0 ≤ y ≤ 1`, letting `s = (r^2 - 1)/(j - 1)` and
`B = s * (1 - y) - J * ((r - 1)/(j - 1))^2`, if `B ≤ 1 - y`, `l ≥ 0`, `k ≥ 0`, and
`1 - y + k - l ≥ 0`, then `B - s * l + min 1 s * k ≤ phi J j (1 - y + k - l)`. -/
lemma phi_tangent_all {j : ℕ} {J r y l k : ℝ}
    (hj : 2 ≤ j) (hJ : 0 < J) (hr : 1 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - y)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (ht : 0 ≤ 1 - y + k - l) :
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    B - s * l + min 1 s * k ≤ phi J j (1 - y + k - l) := by
  intro s B
  have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) hjm1.le
  set t := 1 - y + k - l
  by_cases hlt : t < J / (j : ℝ)
  · have htan := phi_tangent_rational (r := r) hJ hj ht hlt
    have hdiff : s * t - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 = B - s * l + s * k := by
      dsimp only [B, s, t]; ring
    have hmin : min 1 s * k ≤ s * k := mul_le_mul_of_nonneg_right (min_le_right 1 s) hk
    linarith
  · push_neg at hlt
    have hphi : phi J j t = t := by
      unfold phi eta
      rw [if_neg (not_lt.mpr hlt), mul_one]
    rw [hphi]
    by_cases hs1 : s ≤ 1
    · have hmin : min 1 s = s := min_eq_right hs1
      rw [hmin]
      have hdiff : B - s * l + s * k = s * t - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 := by
        dsimp only [B, t]; ring
      have hsq : 0 ≤ J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 := mul_nonneg hJ.le (sq_nonneg _)
      have hst : s * t ≤ t := by nlinarith
      linarith
    · push_neg at hs1
      have hmin : min 1 s = 1 := min_eq_left hs1.le
      rw [hmin]
      have hsl : l ≤ s * l := by nlinarith
      dsimp only [t, B, s] at *
      linarith

/-- **Unified Per-Packing Inverse Swap Bound (Eq. 19 of `codex_round6_070.md`):**
Works simultaneously for BOTH `j = 2` and `j = 3`, ANY admissible `J > 0`, ANY `r ≥ 1`,
`B ≤ 1 - y`, and `y ≤ 1/2`, with `h = min 1 (s / 2)`!
In unnormalized units (`n = γ(H)`, `y = ρ(H) / n`):
`a * |Z_R| ≤ ((j+1)*|D|/n - J*m - N*|PG|) + s * (∑_{p ∈ PG} ellG p / n) - h * (∑_{p ∈ PG} kayG p / n)
             + b * (|PG| - |R|) + (j - 1) * ∑_{g ∈ Z_R} min (|D_g|/n) (1 - y)`. -/
theorem inverse_swap_unified
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG R : Finset V} (hPG : IsPacking G PG) (hR : IsPacking G R)
    {j : ℕ} (hj : 2 ≤ j) {J r : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hy_half : (rho H : ℝ) / (gamma H : ℝ) ≤ 1 / 2)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - (rho H : ℝ) / (gamma H : ℝ)) -
      J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - (rho H : ℝ) / (gamma H : ℝ)) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let h : ℝ := min 1 (s / 2)
    let N : ℝ := (j : ℝ) + 1 - y - J
    let a : ℝ := ((j : ℝ) - 1) * (1 - y) + B
    let b : ℝ := N - B
    let WG := Finset.univ \ closedNbhdSet G PG
    let ZR := R ∩ WG
    a * (ZR.card : ℝ) ≤
      (((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (PG.card : ℝ)) +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) -
      h * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n) +
      b * ((PG.card : ℝ) - (R.card : ℝ)) +
      ((j : ℝ) - 1) * ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) := by
  classical
  intro n y s B h N a b WG ZR
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := by linarith
  have hjm1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) (by linarith)
  have hh0 : 0 ≤ h := le_min (by norm_num) (by linarith)
  have hh1 : h ≤ 1 := min_le_left _ _
  have h2h : 2 * h ≤ s := by
    have : h ≤ s / 2 := min_le_right _ _
    linarith
  have hh_min : h ≤ min 1 s := le_min hh1 (by linarith)
  -- Step 1: General potential inequality (Eq. 5) at packing R, divided by n.
  have hpot := general_potential_ineq hD hn R j hj J hJ hJ_adm
  have hNR : ((sliceG D (closedNbhdSet G R)).card : ℝ) =
      ∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ) := by
    exact_mod_cast card_filter_closedNbhdSet_of_packing D hR
  have hRsum : ((sliceG D R).card : ℝ) = ∑ g ∈ R, ((layerG D g).card : ℝ) := by
    exact_mod_cast card_filter_mem_eq_sum_layerG D R
  have hpot_div :
      ((j : ℝ) - 1) * (∑ g ∈ R, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g / n) +
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
      ((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (R.card : ℝ) := by
    have hell : ∑ g ∈ R, ellG (G := G) (H := H) D g =
        (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) - (R.card : ℝ) * n := by
      simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    have hkay : ∑ g ∈ R, kayG (G := G) (H := H) D g =
        (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) +
        (∑ g ∈ R, ((layerG D g).card : ℝ)) - (R.card : ℝ) * (2 * n - (rho H : ℝ)) := by
      simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]; ring
    have hcomb :
        ((j : ℝ) - 1) * (∑ g ∈ R, ellG (G := G) (H := H) D g) +
        (∑ g ∈ R, kayG (G := G) (H := H) D g) +
        n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
        ((j : ℝ) + 1) * (D.card : ℝ) - J * n * (gamma G : ℝ) -
          (((j : ℝ) + 1) * n - (rho H : ℝ) - J * n) * (R.card : ℝ) := by
      change J * n * ((gamma G : ℝ) - (R.card : ℝ)) +
        (j : ℝ) * ((sliceG D (closedNbhdSet G R)).card : ℝ) +
        ((sliceG D R).card : ℝ) +
        n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
        ((j : ℝ) + 1) * (D.card : ℝ) at hpot
      rw [hNR, hRsum] at hpot
      rw [hell, hkay]
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hn_pos.le
    rw [add_div, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div, mul_div_cancel_left₀ _ hn_ne] at hdiv
    have hrhs_eq :
        (((j : ℝ) + 1) * (D.card : ℝ) - J * n * (gamma G : ℝ) -
          (((j : ℝ) + 1) * n - (rho H : ℝ) - J * n) * (R.card : ℝ)) / n =
        ((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (R.card : ℝ) := by
      dsimp only [N, y]
      field_simp [hn_ne]
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- Step 2: Split R into ZR = R ∩ WG and R_occ = R \ WG, and PG into PG_out and PG_occ.
  let R_occ := R \ WG
  let PG_out := PG \ closedNbhdSet G R
  let PG_occ := PG ∩ closedNbhdSet G R
  have hR_part : Disjoint ZR R_occ ∧ ZR ∪ R_occ = R := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    · ext g; simp only [ZR, R_occ, mem_union, mem_inter, mem_sdiff]; tauto
  have hPG_part : Disjoint PG_out PG_occ ∧ PG_out ∪ PG_occ = PG := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    · ext p; simp only [PG_out, PG_occ, mem_union, mem_sdiff, mem_inter]; tauto
  -- Step 3: On ZR, (j-1)*ell/n + kay/n ≥ (j-1)*(1 - y - τ_g).
  have hZR_lb :
      ((j : ℝ) - 1) * ((1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
      ((j : ℝ) - 1) * (∑ g ∈ ZR, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ ZR, kayG (G := G) (H := H) D g / n) := by
    have h1 : (1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
        ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n := by
      have h2 : ∑ g ∈ ZR, ((1 - y) - min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
          ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n :=
        Finset.sum_le_sum fun g _ => ellG_ge_sub_tau hD hn g
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (ZR.card : ℝ)] at h2
      exact h2
    have hk_nn : 0 ≤ ∑ g ∈ ZR, kayG (G := G) (H := H) D g / n :=
      Finset.sum_nonneg fun g _ => div_nonneg (kayG_nonneg hD g) hn_pos.le
    nlinarith
  -- Step 4: Bijection between R_occ and PG_occ, and occupied-block lower bound!
  have hocc_ex : ∀ g ∈ R_occ, ∃ p ∈ PG_occ, g ∈ closedNbhd G p := by
    intro g hg
    have hgR : g ∈ R := (mem_sdiff.mp hg).1
    have hgNotW : g ∉ WG := (mem_sdiff.mp hg).2
    have hgNPG : g ∈ closedNbhdSet G PG := by
      by_contra hnot
      exact hgNotW (mem_sdiff.mpr ⟨mem_univ g, hnot⟩)
    rcases mem_closedNbhdSet.mp hgNPG with ⟨p, hpPG, hgp⟩
    exact ⟨p, mem_inter.mpr ⟨hpPG, mem_closedNbhdSet.mpr ⟨g, hgR, mem_closedNbhd_comm.mp hgp⟩⟩, hgp⟩
  let f : V → V := fun g => if hg : g ∈ R_occ then (hocc_ex g hg).choose else g
  have hf_mem : ∀ g ∈ R_occ, f g ∈ PG_occ := fun g hg => by
    simp only [f, dif_pos hg]; exact (hocc_ex g hg).choose_spec.1
  have hf_nbhd : ∀ g ∈ R_occ, g ∈ closedNbhd G (f g) := fun g hg => by
    simp only [f, dif_pos hg]; exact (hocc_ex g hg).choose_spec.2
  have hf_inj : Set.InjOn f R_occ := by
    intro g₁ hg₁ g₂ hg₂ hfeq
    by_contra hne
    have hp1 : f g₁ ∈ closedNbhd G g₁ := mem_closedNbhd_comm.mp (hf_nbhd g₁ hg₁)
    have hp2 : f g₁ ∈ closedNbhd G g₂ := by rw [hfeq]; exact mem_closedNbhd_comm.mp (hf_nbhd g₂ hg₂)
    exact Finset.disjoint_left.mp (hR g₁ (mem_sdiff.mp hg₁).1 g₂ (mem_sdiff.mp hg₂).1 hne) hp1 hp2
  have hf_surj : ∀ p ∈ PG_occ, ∃ g ∈ R_occ, f g = p := by
    intro p hp
    have hpPG : p ∈ PG := (mem_inter.mp hp).1
    rcases mem_closedNbhdSet.mp (mem_inter.mp hp).2 with ⟨g, hgR, hpg⟩
    have hgp : g ∈ closedNbhd G p := mem_closedNbhd_comm.mp hpg
    have hgOcc : g ∈ R_occ := mem_sdiff.mpr ⟨hgR, fun hgW =>
      (mem_sdiff.mp hgW).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, hgp⟩)⟩
    refine ⟨g, hgOcc, ?_⟩
    by_contra hne
    have hp'PG : f g ∈ PG := (mem_inter.mp (hf_mem g hgOcc)).1
    exact Finset.disjoint_left.mp (hPG (f g) hp'PG p hpPG hne) (hf_nbhd g hgOcc) hgp
  -- Pointwise occupied-block inequality for each g ∈ R_occ with p = f g:
  have hocc_pt : ∀ g ∈ R_occ,
      -s * (ellG (G := G) (H := H) D (f g) / n) + h * (kayG (G := G) (H := H) D (f g) / n) ≤
      ((j : ℝ) - 1) * (ellG (G := G) (H := H) D g / n) + kayG (G := G) (H := H) D g / n := by
    intro g hg
    set p := f g
    have hl_g : 0 ≤ ellG (G := G) (H := H) D g / n := div_nonneg (ellG_nonneg hD g) hn_pos.le
    have hk_g : 0 ≤ kayG (G := G) (H := H) D g / n := div_nonneg (kayG_nonneg hD g) hn_pos.le
    have hl_p : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
    have hk_p : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
    by_cases hgp : g = p
    · rw [hgp]; nlinarith
    · -- g ∈ closedNbhd G p \ {p}, so |D_g| + |D_p| ≤ |D ∩ (N[p] × W)|!
      have hsub_disj : Disjoint (D.filter (fun q => q.1 = g)) (D.filter (fun q => q.1 = p)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact hgp ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hsub_union : (D.filter (fun q => q.1 = g)) ∪ (D.filter (fun q => q.1 = p)) ⊆
          sliceG D (closedNbhd G p) := by
        intro q hq
        rcases mem_union.mp hq with h1 | h2
        · refine mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_⟩
          rw [(mem_filter.mp h1).2]; exact hf_nbhd g hg
        · refine mem_filter.mpr ⟨(mem_filter.mp h2).1, ?_⟩
          rw [(mem_filter.mp h2).2]; exact self_mem_closedNbhd G p
      have hcard_le : (layerG D g).card + (layerG D p).card ≤ (sliceG D (closedNbhd G p)).card := by
        have hg_eq : (layerG D g).card = (D.filter (fun q => q.1 = g)).card := by
          rw [card_layerG, sliceG]; congr 1; ext q; simp
        have hp_eq : (layerG D p).card = (D.filter (fun q => q.1 = p)).card := by
          rw [card_layerG, sliceG]; congr 1; ext q; simp
        rw [hg_eq, hp_eq, ← Finset.card_union_of_disjoint hsub_disj]
        exact Finset.card_le_card hsub_union
      have hreal_le : ((layerG D g).card : ℝ) + ((layerG D p).card : ℝ) ≤
          ((sliceG D (closedNbhd G p)).card : ℝ) := by exact_mod_cast hcard_le
      -- Hence ellG g / n ≥ 1 - 2*y - 2*(ellG p / n) + kayG p / n ≥ -2*(ellG p / n) + kayG p / n!
      have hell_g_lb : -2 * (ellG (G := G) (H := H) D p / n) + kayG (G := G) (H := H) D p / n ≤
          ellG (G := G) (H := H) D g / n := by
        have h1 : -2 * ellG (G := G) (H := H) D p + kayG (G := G) (H := H) D p ≤
            ellG (G := G) (H := H) D g := by
          have hk_g0 : 0 ≤ kayG (G := G) (H := H) D g := kayG_nonneg hD g
          have hy_n : (rho H : ℝ) * 2 ≤ n := by
            have := (div_le_iff₀ hn_pos).mp hy_half
            linarith
          unfold ellG kayG at *
          linarith
        have hdiv := div_le_div_of_nonneg_right h1 hn_pos.le
        rw [add_div, mul_div_assoc] at hdiv
        exact hdiv
      have hstep : h * (-2 * (ellG (G := G) (H := H) D p / n) + kayG (G := G) (H := H) D p / n) ≤
          h * (ellG (G := G) (H := H) D g / n) :=
        mul_le_mul_of_nonneg_left hell_g_lb hh0
      nlinarith
  -- Sum hocc_pt over R_occ and reindex by f : R_occ ≃ PG_occ!
  have hocc_sum :
      -s * (∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n) +
      h * (∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n) ≤
      ((j : ℝ) - 1) * (∑ g ∈ R_occ, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R_occ, kayG (G := G) (H := H) D g / n) := by
    have hsum := Finset.sum_le_sum fun g hg => hocc_pt g hg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum
    have hbij1 : ∑ g ∈ R_occ, ellG (G := G) (H := H) D (f g) / n =
        ∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n :=
      Finset.sum_nbij f hf_mem hf_inj (fun p hp => by obtain ⟨g, hg, hfg⟩ := hf_surj p hp; exact ⟨g, hg, hfg⟩)
        (fun _ _ => rfl)
    have hbij2 : ∑ g ∈ R_occ, kayG (G := G) (H := H) D (f g) / n =
        ∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n :=
      Finset.sum_nbij f hf_mem hf_inj (fun p hp => by obtain ⟨g, hg, hfg⟩ := hf_surj p hp; exact ⟨g, hg, hfg⟩)
        (fun _ _ => rfl)
    rw [hbij1, hbij2] at hsum
    exact hsum
  -- Step 5: Unoccupied blocks PG_out pay phi_tangent_all!
  have hPGout_sub : PG_out ⊆ Finset.univ \ closedNbhdSet G R :=
    Finset.sdiff_subset_sdiff (subset_univ PG) (subset_refl _)
  have hphi_lb :
      B * (PG_out.card : ℝ) - s * (∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n) +
      h * (∑ p ∈ PG_out, kayG (G := G) (H := H) D p / n) ≤
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) := by
    have h1 : ∑ p ∈ PG_out, phi J j (((layerG D p).card : ℝ) / n) ≤
        ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPGout_sub fun g _ _ =>
        phi_nonneg hJ hj (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h2 : ∑ p ∈ PG_out,
        (B - s * (ellG (G := G) (H := H) D p / n) + h * (kayG (G := G) (H := H) D p / n)) ≤
        ∑ p ∈ PG_out, phi J j (((layerG D p).card : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro p _
      have hl : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
      have hk : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
      have ht_eq : ((layerG D p).card : ℝ) / n =
          1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        unfold ellG kayG; dsimp only [y]
        field_simp [hn_ne]; ring
      have ht_nn : 0 ≤ 1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        rw [← ht_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have htan := phi_tangent_all hj hJ hr hy0 hy1 hB_le hl hk ht_nn
      rw [← ht_eq] at htan
      have hhk : h * (kayG (G := G) (H := H) D p / n) ≤ min 1 s * (kayG (G := G) (H := H) D p / n) :=
        mul_le_mul_of_nonneg_right hh_min hk
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm (PG_out.card : ℝ), ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  -- Step 6: Reassemble R = ZR ∪ R_occ and PG = PG_out ∪ PG_occ!
  have hsum_R_ell : ∑ g ∈ R, ellG (G := G) (H := H) D g / n =
      (∑ g ∈ ZR, ellG (G := G) (H := H) D g / n) + (∑ g ∈ R_occ, ellG (G := G) (H := H) D g / n) := by
    rw [← hR_part.2, Finset.sum_union hR_part.1]
  have hsum_R_kay : ∑ g ∈ R, kayG (G := G) (H := H) D g / n =
      (∑ g ∈ ZR, kayG (G := G) (H := H) D g / n) + (∑ g ∈ R_occ, kayG (G := G) (H := H) D g / n) := by
    rw [← hR_part.2, Finset.sum_union hR_part.1]
  have hsum_PG_ell : ∑ p ∈ PG, ellG (G := G) (H := H) D p / n =
      (∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n) + (∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n) := by
    rw [← hPG_part.2, Finset.sum_union hPG_part.1]
  have hsum_PG_kay : ∑ p ∈ PG, kayG (G := G) (H := H) D p / n =
      (∑ p ∈ PG_out, kayG (G := G) (H := H) D p / n) + (∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n) := by
    rw [← hPG_part.2, Finset.sum_union hPG_part.1]
  have hcard_eq : (PG_out.card : ℝ) = (PG.card : ℝ) - (R.card : ℝ) + (ZR.card : ℝ) := by
    have hnat := card_packing_outside_nbhd hPG hR
    have hreal : (PG_out.card : ℝ) + (R.card : ℝ) = (PG.card : ℝ) + (ZR.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsum_R_ell, hsum_R_kay] at hpot_div
  rw [hcard_eq] at hphi_lb
  rw [hsum_PG_ell, hsum_PG_kay]
  dsimp only [a, b]
  nlinarith

/-- **Eq. (12) Duplicate Witnesses & Pointwise Bounds:**
For any max packings `PG`, `PH` and chosen residual packings `R : W → Finset V` (with `R h ⊆ U_h`,
`2*γ(G) ≤ 2*|C_h| + |U_h| + |R h|`), letting `WG = V \ N[PG]`, `WH = W \ N[PH]`, and for each `g ∈ WG`:
`t_g = |layerG D g| / n`, `q_g = |D ∩ ({g} × WH)| / n`, `s_g = |D ∩ ({g} × (W \ PH))| / n`,
`r_g = |{h ∈ PH : g ∈ R h}| / n`, `δ_g = max 0 (t_g - q_g - y)`, we have:
1. `r_g + q_g ≤ s_g` and `r_g + t_g - s_g ≤ y` and `r_g * t_g ≤ y * s_g` for all `g ∈ WG`;
2. `∑_{h ∈ PH} (|PG| - |R h|) + ∑_{g ∈ WG} n * δ_g ≤ ∑_{h ∈ PH} kayH D h`. -/
lemma duplicate_witness_eq12
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG : Finset V} (hPG_card : PG.card = rho G)
    {PH : Finset W} (hPH : IsPacking H PH) (hPH_card : PH.card = rho H)
    (R : W → Finset V)
    (hR_sub : ∀ h ∈ PH, R h ⊆ Finset.univ \ closedNbhdSet G (layerH D h))
    (hR_2m : ∀ h ∈ PH, 2 * gamma G ≤ 2 * (layerH D h).card +
      (Finset.univ \ closedNbhdSet G (layerH D h)).card + (R h).card) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let WG := Finset.univ \ closedNbhdSet G PG
    let WH := Finset.univ \ closedNbhdSet H PH
    let t (g : V) : ℝ := ((layerG D g).card : ℝ) / n
    let q (g : V) : ℝ := ((D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)).card : ℝ) / n
    let s (g : V) : ℝ := ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) / n
    let r (g : V) : ℝ := ((PH.filter (fun h => g ∈ R h)).card : ℝ) / n
    let δ (g : V) : ℝ := max 0 (t g - q g - y)
    (∀ g ∈ WG, r g + q g ≤ s g ∧ r g + t g - s g ≤ y ∧ r g * t g ≤ y * s g) ∧
    (∑ h ∈ PH, ((PG.card : ℝ) - ((R h).card : ℝ))) + (∑ g ∈ WG, n * δ g) ≤
      ∑ h ∈ PH, kayH (G := G) (H := H) D h := by
  classical
  intro n y WG WH t q s r δ
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  -- Helper: for any g ∈ V and h ∈ PH, if g ∈ U_h = V \ N[layerH D h], then:
  -- (a) (g, h) ∉ D, and (b) ∃ h' ∈ N(h), (g, h') ∈ D!
  have hmiss_wit : ∀ (g : V) (h : W), g ∈ Finset.univ \ closedNbhdSet G (layerH D h) →
      (g, h) ∉ D ∧ ∃ h' ∈ closedNbhd H h, h' ≠ h ∧ (g, h') ∈ D := by
    intro g h hgU
    have hgNotC : g ∉ closedNbhdSet G (layerH D h) := (mem_sdiff.mp hgU).2
    have hnotD : (g, h) ∉ D := fun hmem =>
      hgNotC (mem_closedNbhdSet.mpr ⟨g, mem_image.mpr ⟨(g, h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩,
        self_mem_closedNbhd G g⟩)
    refine ⟨hnotD, ?_⟩
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exfalso
      exact hgNotC (mem_closedNbhdSet.mpr ⟨g',
        mem_image.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, mem_closedNbhd_comm.mp hg'⟩)
    · have hne : h' ≠ h := fun heq => hnotD (heq ▸ hmem)
      exact ⟨h', hh', hne, hmem⟩
  -- For EVERY g : V:
  -- (i) |{h ∈ PH : g ∈ U_h}| ≤ |D ∩ ({g} × B_H)| (disjoint open neighborhoods N(h) for h ∈ PH!)
  -- (ii) |{h ∈ PH : g ∈ U_h}| + |D ∩ ({g} × PH)| ≤ |PH|!
  have hU_le_open : ∀ g : V,
      (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card ≤
      (D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card := by
    intro g
    set M := PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))
    have hmap : ∀ h ∈ M, ∃ h' ∈ closedNbhd H h, h' ≠ h ∧ (g, h') ∈ D := fun h hh =>
      (hmiss_wit g h (mem_filter.mp hh).2).2
    choose f hf_nb hf_ne hf_D using hmap
    refine Finset.card_le_card_of_injOn (fun h => if hh : h ∈ M then (g, f h hh) else (g, h)) ?_ ?_
    · intro h hh
      have hh' : h ∈ M := hh
      simp only [dif_pos hh']
      refine mem_filter.mpr ⟨hf_D h hh', rfl, mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact mem_closedNbhdSet.mpr ⟨h, (mem_filter.mp hh').1, hf_nb h hh'⟩
      · intro hfPH
        have hdisj := hPH h (mem_filter.mp hh').1 (f h hh') hfPH (hf_ne h hh').symm
        exact Finset.disjoint_left.mp hdisj (hf_nb h hh') (self_mem_closedNbhd H (f h hh'))
    · intro h₁ hh₁ h₂ hh₂ heq
      have hh₁' : h₁ ∈ M := hh₁
      have hh₂' : h₂ ∈ M := hh₂
      simp only [dif_pos hh₁', dif_pos hh₂', Prod.mk.injEq, true_and] at heq
      by_contra hne
      have hdisj := hPH h₁ (mem_filter.mp hh₁').1 h₂ (mem_filter.mp hh₂').1 hne
      have h1 : f h₁ hh₁' ∈ closedNbhd H h₁ := hf_nb h₁ hh₁'
      have h2 : f h₁ hh₁' ∈ closedNbhd H h₂ := by rw [heq]; exact hf_nb h₂ hh₂'
      exact Finset.disjoint_left.mp hdisj h1 h2
  have hU_add_PH : ∀ g : V,
      (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card +
      (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card ≤ PH.card := by
    intro g
    have hmap_eq : (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card =
        (PH.filter (fun h => (g, h) ∈ D)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpD, hp1, hp2⟩
        exact mem_filter.mpr ⟨hp2, by rw [← hp1]; exact hpD⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((mem_filter.mp hp₁).2.1.trans (mem_filter.mp hp₂).2.1.symm) heq
      · intro h hh
        rcases mem_filter.mp hh with ⟨hhPH, hghD⟩
        exact ⟨(g, h), mem_filter.mpr ⟨hghD, rfl, hhPH⟩, rfl⟩
    rw [hmap_eq]
    have hdisj : Disjoint (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h)))
        (PH.filter (fun h => (g, h) ∈ D)) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      exact (hmiss_wit g h (mem_filter.mp h1).2).1 (mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
  -- Exact decompositions of D ∩ ({g} × W):
  have hsplit_PH : ∀ g : V,
      (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card +
      (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card = (layerG D g).card := by
    intro g
    have hdisj : Disjoint (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH))
        (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hdisj, card_layerG, sliceG]
    congr 1; ext p; simp only [mem_union, mem_filter, mem_singleton]; tauto
  have hsplit_BH : ∀ g : V,
      (D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card +
      (D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)).card =
      (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card := by
    intro g
    have hdisj : Disjoint (D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH))
        (D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).2.2).2 (mem_sdiff.mp (mem_filter.mp h1).2.2).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p
    simp only [WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨hpD, hp1, _, hpnot⟩ | ⟨hpD, hp1, hpnot⟩)
      · exact ⟨hpD, hp1, hpnot⟩
      · exact ⟨hpD, hp1, fun hpPH => hpnot (subset_closedNbhdSet H PH hpPH)⟩
    · rintro ⟨hpD, hp1, hpnot⟩
      by_cases hN : p.2 ∈ closedNbhdSet H PH
      · exact Or.inl ⟨hpD, hp1, hN, hpnot⟩
      · exact Or.inr ⟨hpD, hp1, hN⟩
  -- Part 1: Pointwise bounds for all g ∈ WG!
  have hpart1 : ∀ g ∈ WG, r g + q g ≤ s g ∧ r g + t g - s g ≤ y ∧ r g * t g ≤ y * s g := by
    intro g _
    have hR_le_U : (PH.filter (fun h => g ∈ R h)).card ≤
        (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card :=
      Finset.card_le_card fun h hh =>
        mem_filter.mpr ⟨(mem_filter.mp hh).1, hR_sub h (mem_filter.mp hh).1 (mem_filter.mp hh).2⟩
    have h1_nat : (PH.filter (fun h => g ∈ R h)).card +
        (D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)).card ≤
        (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card := by
      have := hU_le_open g; have := hsplit_BH g; omega
    have h2_nat : (PH.filter (fun h => g ∈ R h)).card +
        (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card ≤ rho H := by
      have := hU_add_PH g; rw [hPH_card] at this; omega
    have hr_nn : 0 ≤ r g := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hq_nn : 0 ≤ q g := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have h1 : r g + q g ≤ s g := by
      dsimp only [r, q, s]
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact_mod_cast h1_nat
    have h2 : r g + t g - s g ≤ y := by
      have hts_eq : t g - s g = ((D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card : ℝ) / n := by
        dsimp only [t, s]
        rw [← sub_div]; congr 1
        have := hsplit_PH g
        have hreal : ((D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card : ℝ) +
            ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) = ((layerG D g).card : ℝ) := by
          exact_mod_cast this
        linarith
      rw [show r g + t g - s g = r g + (t g - s g) by ring, hts_eq]
      dsimp only [r, y]
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact_mod_cast h2_nat
    have h3 : r g * t g ≤ y * s g := by
      have hrs : r g ≤ s g := by linarith
      have hts_le : t g - s g ≤ y - r g := by linarith
      have hmul : r g * (t g - s g) ≤ s g * (y - r g) := by
        have hts_nn : 0 ≤ t g - s g := by
          dsimp only [t, s]
          rw [← sub_div]; refine div_nonneg ?_ hn_pos.le
          have := hsplit_PH g
          have hreal : ((D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card : ℝ) +
              ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) = ((layerG D g).card : ℝ) := by
            exact_mod_cast this
          linarith [Nat.cast_nonneg (α := ℝ) (D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card]
        nlinarith
      nlinarith
    exact ⟨h1, h2, h3⟩
  -- Part 2: Duplicate witness sum bound!
  refine ⟨hpart1, ?_⟩
  -- For each h ∈ PH, |PG| - |R h| + |D ∩ (V × N(h))| - |U_h| ≤ kayH D h!
  have hper_h : ∀ h ∈ PH,
      ((PG.card : ℝ) - ((R h).card : ℝ)) +
      (((D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card : ℝ) -
        ((Finset.univ \ closedNbhdSet G (layerH D h)).card : ℝ)) ≤
      kayH (G := G) (H := H) D h := by
    intro h hh
    have h2m := hR_2m h hh
    have hopen : (D.filter (fun p => p.2 ∈ closedNbhd H h)).card =
        (layerH D h).card + (D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card := by
      rw [card_layerH]
      have hdisj : Disjoint (D.filter (fun p => p.2 = h))
          (D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · intro ⟨hpD, hpnb⟩
        by_cases heq : p.2 = h
        · exact Or.inl ⟨hpD, heq⟩
        · exact Or.inr ⟨hpD, hpnb, heq⟩
      · rintro (⟨hpD, rfl⟩ | ⟨hpD, hpnb, _⟩)
        · exact ⟨hpD, self_mem_closedNbhd H p.2⟩
        · exact ⟨hpD, hpnb⟩
    have h2m_r : (2 : ℝ) * (gamma G : ℝ) ≤ 2 * ((layerH D h).card : ℝ) +
        ((Finset.univ \ closedNbhdSet G (layerH D h)).card : ℝ) + ((R h).card : ℝ) := by
      exact_mod_cast h2m
    have hopen_r : ((D.filter (fun p => p.2 ∈ closedNbhd H h)).card : ℝ) =
        ((layerH D h).card : ℝ) + ((D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card : ℝ) := by
      exact_mod_cast hopen
    unfold kayH
    rw [hPG_card, hopen_r]
    linarith
  have hsum_h := Finset.sum_le_sum hper_h
  rw [Finset.sum_add_distrib] at hsum_h
  have hsum_sub_split :
      ∑ h ∈ PH, (((D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card : ℝ) -
        ((Finset.univ \ closedNbhdSet G (layerH D h)).card : ℝ)) =
      (∑ h ∈ PH, ((D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card : ℝ)) -
      (∑ h ∈ PH, ((Finset.univ \ closedNbhdSet G (layerH D h)).card : ℝ)) :=
    Finset.sum_sub_distrib _ _
  rw [hsum_sub_split] at hsum_h
  -- Reindex ∑_{h ∈ PH} |D ∩ (V × N(h))| = ∑_{g : V} |D ∩ ({g} × B_H)|
  have hsum_open :
      ∑ h ∈ PH, ((D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card : ℝ) =
      ∑ g : V, ((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) := by
    have hnat : ∑ h ∈ PH, (D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)).card =
        ∑ g : V, (D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card := by
      have hdisj_h : Set.PairwiseDisjoint (PH : Set W)
          (fun h => D.filter (fun p => p.2 ∈ closedNbhd H h ∧ p.2 ≠ h)) := by
        intro h₁ hh₁ h₂ hh₂ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp (hPH h₁ hh₁ h₂ hh₂ hne)
          (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
      have hdisj_g : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V)
          (fun g => D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)) := by
        intro g₁ _ g₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      rw [← Finset.card_biUnion hdisj_h, ← Finset.card_biUnion hdisj_g]
      congr 1; ext p
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff, mem_closedNbhdSet]
      constructor
      · rintro ⟨h, hhPH, hpD, hpnb, hpne⟩
        refine ⟨p.1, hpD, rfl, ⟨h, hhPH, hpnb⟩, fun hpPH => ?_⟩
        exact Finset.disjoint_left.mp (hPH h hhPH p.2 hpPH hpne.symm) hpnb (self_mem_closedNbhd H p.2)
      · rintro ⟨_, hpD, _, ⟨h, hhPH, hpnb⟩, hpnot⟩
        exact ⟨h, hhPH, hpD, hpnb, fun heq => hpnot (heq ▸ hhPH)⟩
    exact_mod_cast hnat
  -- Reindex ∑_{h ∈ PH} |U_h| = ∑_{g : V} |{h ∈ PH : g ∈ U_h}|
  have hsum_U :
      ∑ h ∈ PH, ((Finset.univ \ closedNbhdSet G (layerH D h)).card : ℝ) =
      ∑ g : V, ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ) := by
    have hnat : ∑ h ∈ PH, (Finset.univ \ closedNbhdSet G (layerH D h)).card =
        ∑ g : V, (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card := by
      calc ∑ h ∈ PH, (Finset.univ \ closedNbhdSet G (layerH D h)).card
          = ∑ h ∈ PH, ∑ g : V, if g ∈ Finset.univ \ closedNbhdSet G (layerH D h) then 1 else 0 := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_boole]; congr 1; ext g; simp
        _ = ∑ g : V, ∑ h ∈ PH, if g ∈ Finset.univ \ closedNbhdSet G (layerH D h) then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ g : V, (PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_boole]; rfl
    exact_mod_cast hnat
  rw [hsum_open, hsum_U, ← Finset.sum_sub_distrib] at hsum_h
  -- Bound ∑_{g : V} surplus(g) ≥ ∑_{g ∈ WG} n * δ_g!
  have hsurplus_ge :
      ∑ g ∈ WG, n * δ g ≤
      ∑ g : V, (((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) -
        ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ)) := by
    have hnn_all : ∀ g ∈ (Finset.univ : Finset V), g ∉ WG →
        0 ≤ ((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) -
          ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ) := by
      intro g _ _
      have hle : ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ) ≤
          ((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) := by
        exact_mod_cast hU_le_open g
      linarith
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ WG) hnn_all
    refine le_trans ?_ hsub
    apply Finset.sum_le_sum
    intro g _
    dsimp only [δ]
    rw [mul_max_of_nonneg _ _ hn_pos.le, mul_zero]
    apply max_le
    · have hle : ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ) ≤
          ((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) := by
        exact_mod_cast hU_le_open g
      linarith
    · have h1 : n * (t g - q g - y) =
          ((layerG D g).card : ℝ) - ((D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)).card : ℝ) - (rho H : ℝ) := by
        dsimp only [t, q, y]
        field_simp [hn_ne]
      rw [h1]
      have hBH_r : ((D.filter (fun p => p.1 = g ∧ p.2 ∈ closedNbhdSet H PH \ PH)).card : ℝ) +
          ((D.filter (fun p => p.1 = g ∧ p.2 ∈ WH)).card : ℝ) =
          ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) := by exact_mod_cast hsplit_BH g
      have hPH_r : ((D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card : ℝ) +
          ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) =
          ((layerG D g).card : ℝ) := by exact_mod_cast hsplit_PH g
      have hU_r : ((PH.filter (fun h => g ∈ Finset.univ \ closedNbhdSet G (layerH D h))).card : ℝ) +
          ((D.filter (fun p => p.1 = g ∧ p.2 ∈ PH)).card : ℝ) ≤ (rho H : ℝ) := by
        have := hU_add_PH g; rw [hPH_card] at this; exact_mod_cast this
      linarith
  linarith

/-- **Eq. (17) Quadratic Moment Inequality:**
For any `t : ℝ`, `w + t^2 * z - 2 * t * v ≥ 0` (proven in unnormalized sum form over `WG`). -/
lemma moment_eq17
    {WG : Finset V} {r s tau : V → ℝ} {y : ℝ}
    (hy : 0 < y)
    (hr_nn : ∀ g ∈ WG, 0 ≤ r g)
    (hs_nn : ∀ g ∈ WG, 0 ≤ s g)
    (htau_nn : ∀ g ∈ WG, 0 ≤ tau g)
    (hprod : ∀ g ∈ WG, r g * tau g ≤ y * s g)
    (t : ℝ) :
    0 ≤ (∑ g ∈ WG, s g * tau g) + t ^ 2 * ((∑ g ∈ WG, r g) / y) -
      2 * t * ((∑ g ∈ WG, r g * tau g) / y) := by
  have hpt : ∀ g ∈ WG, 0 ≤ s g * tau g + t ^ 2 * (r g / y) - 2 * t * (r g * tau g / y) := by
    intro g hg
    have hsq : 0 ≤ (r g / y) * (tau g - t) ^ 2 :=
      mul_nonneg (div_nonneg (hr_nn g hg) hy.le) (sq_nonneg _)
    have hmul : (r g / y) * tau g ^ 2 ≤ s g * tau g := by
      have h1 := mul_le_mul_of_nonneg_right (hprod g hg) (htau_nn g hg)
      have h2 := div_le_div_of_nonneg_right h1 hy.le
      have h3 : y * s g * tau g / y = s g * tau g := by field_simp [hy.ne']
      calc (r g / y) * tau g ^ 2 = r g * tau g * tau g / y := by ring
        _ ≤ y * s g * tau g / y := h2
        _ = s g * tau g := h3
    have hexp : (r g / y) * (tau g - t) ^ 2 =
        (r g / y) * tau g ^ 2 + t ^ 2 * (r g / y) - 2 * t * (r g * tau g / y) := by ring
    linarith
  have hsum := Finset.sum_nonneg hpt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div] at hsum
  exact hsum

/-- **Eq. (18) Coupled Potential Tangent Inequality (pointwise core):**
For `0 < u < 1/2`, `0 ≤ β`, `0 ≤ y ≤ 1`, `A = 2 - y`, `λ = u*(1 + β*u^2)/(2 - u)`,
`α = (1 - u)^2*(1 + 2*β*u)/(u*(2 - u))` with `β ≤ α`:
for every `t ≥ 0`, `0 ≤ s ≤ t`, `0 ≤ r ≤ y`, letting `τ = min t (1 - y)`:
`A * (λ * A * (r / y) + α * phi A 2 t - (r / y) * τ) - β * s * τ ≥ 0`. -/
lemma tangent_eq18_pointwise
    {u bt y t s r : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hbt : 0 ≤ bt)
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hst : s ≤ t) (hr0 : 0 ≤ r) (hry : r ≤ y)
    (hal_ge : bt ≤ (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))) :
    let A : ℝ := 2 - y
    let lam : ℝ := u * (1 + bt * u ^ 2) / (2 - u)
    let al : ℝ := (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))
    let tau : ℝ := min t (1 - y)
    0 ≤ A * (lam * A * (r / y) + al * phi A 2 t - (r / y) * tau) - bt * s * tau := by
  intro A lam al tau
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have h2u_pos : 0 < 2 - u := by linarith
  have hlam_pos : 0 < lam := div_pos (mul_pos hu0 (by nlinarith)) h2u_pos
  have hal_nn : 0 ≤ al := le_trans hbt hal_ge
  have htau_nn : 0 ≤ tau := le_min ht (by linarith)
  have htau_le_t : tau ≤ t := min_le_left _ _
  have htau_le_1y : tau ≤ 1 - y := min_le_right _ _
  have hstau_le : s * tau ≤ A * phi A 2 t := by
    have h2 : s * tau ≤ t * tau := mul_le_mul_of_nonneg_right hst htau_nn
    have h1 : t * tau ≤ A * phi A 2 t := by
      unfold phi eta
      by_cases hlt : t < A / ((2 : ℕ) : ℝ)
      · rw [if_pos hlt]
        have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [hjm, one_mul]
        have hden : 0 < A - t := by norm_num at hlt; linarith
        have hle1 : t * tau ≤ t * t := mul_le_mul_of_nonneg_left htau_le_t ht
        have hle2 : t * t ≤ A * (t * (t / (A - t))) := by
          rw [show A * (t * (t / (A - t))) = (A * (t * t)) / (A - t) by ring, le_div_iff₀ hden]
          nlinarith
        linarith
      · rw [if_neg hlt, mul_one]
        have hleA : tau ≤ A := by dsimp only [A]; linarith
        nlinarith
    linarith
  have hry_le1 : r / y ≤ 1 := (div_le_one hy0).mpr hry
  have hry_nn : 0 ≤ r / y := div_nonneg hr0 hy0.le
  -- First show: L := al * phi A 2 t - bt * s * tau / A ≥ 0 AND L ≥ tau - lam * A!
  have hL_nn : 0 ≤ al * phi A 2 t - bt * (s * tau) / A := by
    have h1 : bt * (s * tau) / A ≤ bt * phi A 2 t := by
      rw [div_le_iff₀ hA_pos]
      nlinarith
    have h2 : bt * phi A 2 t ≤ al * phi A 2 t :=
      mul_le_mul_of_nonneg_right hal_ge (phi_nonneg hA_pos (le_refl 2) ht)
    linarith
  have hL_ge : tau - lam * A ≤ al * phi A 2 t - bt * (s * tau) / A := by
    set a : ℝ := t / A
    have ha0 : 0 ≤ a := div_nonneg ht hA_pos.le
    by_cases hlt : t < A / 2
    · have ha_half : a < 1 / 2 := (div_lt_iff₀ hA_pos).mpr (by linarith)
      have h1ma : 0 < 1 - a := by linarith
      have hphi_eq : phi A 2 t = A * (a ^ 2 / (1 - a)) := by
        unfold phi eta
        have hlt2 : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact hlt
        rw [if_pos hlt2]
        have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [hjm, one_mul]
        dsimp only [a]; field_simp [hA_pos.ne', (show A - t ≠ 0 by linarith)]
      have hstau_a : s * tau / A ≤ A * a ^ 2 := by
        rw [div_le_iff₀ hA_pos]
        have : s * tau ≤ t * t := mul_le_mul hst htau_le_t htau_nn ht
        have : A * a ^ 2 * A = t * t := by dsimp only [a]; field_simp [hA_pos.ne']
        linarith
      -- Core algebraic identity: (1 - a) * (al * a^2 / (1 - a) - bt * a^2 - a + lam) = (a - u)^2 * (bt * a + lam / u^2) ≥ 0!
      have hident :
          al * (a ^ 2 / (1 - a)) - bt * a ^ 2 - a + lam =
          (a - u) ^ 2 * (bt * a + lam / u ^ 2) / (1 - a) := by
        dsimp only [al, lam]
        field_simp [h1ma.ne', hu0.ne', h2u_pos.ne']
        ring
      have hrhs_nn : 0 ≤ (a - u) ^ 2 * (bt * a + lam / u ^ 2) / (1 - a) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) h1ma.le
      have hscaled : 0 ≤ A * (al * (a ^ 2 / (1 - a)) - bt * a ^ 2 - a + lam) :=
        mul_nonneg hA_pos.le (by linarith)
      have hAa : A * a = t := mul_div_cancel₀ t hA_pos.ne'
      rw [hphi_eq]
      have hbt_bound : bt * (s * tau) / A ≤ bt * (A * a ^ 2) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hstau_a hbt
      nlinarith
    · push_neg at hlt
      have hphi_eq : phi A 2 t = t := by
        unfold phi eta
        have hnot : ¬ (t < A / ((2 : ℕ) : ℝ)) := by norm_num; exact hlt
        rw [if_neg hnot, mul_one]
      rw [hphi_eq]
      -- On t ≥ A/2: tau ≤ 1 - y ≤ A/2, and s * tau / A ≤ t * (A / 2) / A = t / 2!
      have htau_half : tau ≤ A / 2 := by dsimp only [A]; linarith
      have hstau_half : s * tau / A ≤ t / 2 := by
        rw [div_le_iff₀ hA_pos]
        have : s * tau ≤ t * (A / 2) := mul_le_mul hst htau_half htau_nn ht
        linarith
      -- Evaluate identity at a = 1/2: (al - bt/2)/2 ≥ 1/2 - lam, i.e., (al - bt/2) * (A/2) ≥ A/2 - lam * A!
      have hident_half :
          al / 2 - bt / 4 - 1 / 2 + lam =
          (1 / 2 - u) ^ 2 * (bt / 2 + lam / u ^ 2) * 2 := by
        dsimp only [al, lam]
        field_simp [hu0.ne', h2u_pos.ne']
        ring
      have hhalf_nn : 0 ≤ al / 2 - bt / 4 - 1 / 2 + lam := by
        rw [hident_half]; positivity
      have hal_bt2 : 0 ≤ al - bt / 2 := by linarith
      have hstep1 : (al - bt / 2) * (A / 2) ≤ (al - bt / 2) * t :=
        mul_le_mul_of_nonneg_left hlt hal_bt2
      have hstep2 : A / 2 - lam * A ≤ (al - bt / 2) * (A / 2) := by
        have := mul_le_mul_of_nonneg_left hhalf_nn hA_pos.le
        linarith
      have hstep3 : bt * (s * tau) / A ≤ bt * (t / 2) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hstau_half hbt
      linarith
  -- Multiply right side alone by r / y ∈ [0, 1]:
  have hfinal : (r / y) * (tau - lam * A) ≤ al * phi A 2 t - bt * (s * tau) / A := by
    by_cases hpos : 0 ≤ tau - lam * A
    · calc (r / y) * (tau - lam * A) ≤ 1 * (tau - lam * A) := mul_le_mul_of_nonneg_right hry_le1 hpos
        _ = tau - lam * A := one_mul _
        _ ≤ al * phi A 2 t - bt * (s * tau) / A := hL_ge
    · push_neg at hpos
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hry_nn hpos.le) hL_nn
  have hmulA := mul_le_mul_of_nonneg_left hfinal hA_pos.le
  have hdivA : A * (bt * (s * tau) / A) = bt * s * tau := by
    field_simp [hA_pos.ne']
  linarith

end Round6Core

end Vizing
