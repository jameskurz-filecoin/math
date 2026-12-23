module

public import Vizing.Swap

@[expose] public section

/-!
# Layer 5a: Residual Packings, Open-Rectangle Bound (Eq. 11), Eq. (12), and Inverse Swaps (Eqs. 13–20)

Formalizes Sections 3 (second half) and 4 of `codex_round4.md`:
1. `exists_residual_packing_h`: constructs `R_h ⊆ U_h = V \ N[C_h]` with `2m ≤ 2|C_h| + |U_h| + |R_h|`
   and `2m ≤ 2|C_h| + 2 J_h + V_h + |Z_h|`, giving `ρ(G) - |R_h| ≤ kayH D h` and `2 s_h ≥ V_h - |Z_h|`.
2. `open_rect_indicator_bound` and `directional_excess_eq11` (Eq. 11):
   `w = z + 2 e_H`, `W = Z + 2 e_G`, `e_G ≥ 0`, `e_H ≥ 0`, `e_G + e_H ≤ c - 1 + π - Q`.
3. `white_packing_eq12` (Eq. 12): `(1 - y) * |R|/m ≤ L + W + Q` for any packing `R ⊆ W_G`.
4. `inverse_swap_eq15` (Eq. 15), `inverse_swap_white_eq16` (Eq. 16), `multiplicity_eq18` (Eq. 18),
   and the `4c` inequalities `four_c_potential_eq19` (Eq. 19) & `four_c_multiplicity_eq20` (Eq. 20).
-/

namespace Vizing

open Finset

section Blocks

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Auxiliary lemma: given any subset `U₁ ⊆ V` and a set `WG ⊆ V`, we can partition `U₁` into
pairwise-disjoint pairs covered by common dominators plus a remaining packing `R ⊆ U₁`, tracking
separately the number `jMix` of pairs meeting `U₁ \ WG` and `jW` of pairs wholly inside `WG`. -/
lemma pair_peel_packing (G : SimpleGraph V) [DecidableRel G.Adj] (WG U₁ : Finset V) :
    ∃ (R M : Finset V) (jMix jW : ℕ),
      R ⊆ U₁ ∧
      IsPacking G R ∧
      Covers G (M ∪ R) U₁ ∧
      M.card ≤ jMix + jW ∧
      2 * (jMix + jW) + R.card ≤ U₁.card ∧
      jMix + (R \ WG).card ≤ (U₁ \ WG).card ∧
      2 * jW + (R ∩ WG).card ≤ (U₁ ∩ WG).card := by
  classical
  induction hcard : U₁.card using Nat.strong_induction_on generalizing U₁ with
  | ind k ih =>
    by_cases hpack : IsPacking G U₁
    · refine ⟨U₁, ∅, 0, 0, subset_refl _, hpack, ?_, by simp, by simp [hcard], by simp, by simp⟩
      intro u hu
      exact mem_closedNbhdSet.mpr ⟨u, mem_union_right ∅ hu, self_mem_closedNbhd G u⟩
    · -- Not a packing: there exist distinct u, v ∈ U₁ sharing a common dominator w ∈ N[u] ∩ N[v].
      have hex : ∃ u ∈ U₁, ∃ v ∈ U₁, u ≠ v ∧ ∃ w : V, w ∈ closedNbhd G u ∧ w ∈ closedNbhd G v := by
        unfold IsPacking at hpack
        push_neg at hpack
        obtain ⟨u, hu, v, hv, hne, hndisj⟩ := hpack
        rw [Finset.not_disjoint_iff] at hndisj
        obtain ⟨w, hwu, hwv⟩ := hndisj
        exact ⟨u, hu, v, hv, hne, w, hwu, hwv⟩
      obtain ⟨u, hu, v, hv, hne, w, hwu, hwv⟩ := hex
      let U' := (U₁.erase u).erase v
      have hv_er : v ∈ U₁.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
      have hU'card : U'.card + 2 = U₁.card := by
        have h1 : U'.card + 1 = (U₁.erase u).card := Finset.card_erase_add_one hv_er
        have h2 : (U₁.erase u).card + 1 = U₁.card := Finset.card_erase_add_one hu
        omega
      have hU'sub : U' ⊆ U₁ := (erase_subset v _).trans (erase_subset u U₁)
      obtain ⟨R, M, jMix, jW, hRU', hRpack, hcov, hMcard, htot, hmix, hW⟩ :=
        ih U'.card (by omega) U' rfl
      have hcov' : Covers G (insert w M ∪ R) U₁ := by
        intro x hx
        by_cases hxu : x = u
        · subst hxu
          exact mem_closedNbhdSet.mpr ⟨w, mem_union_left R (mem_insert_self w M),
            mem_closedNbhd_comm.mp hwu⟩
        · by_cases hxv : x = v
          · subst hxv
            exact mem_closedNbhdSet.mpr ⟨w, mem_union_left R (mem_insert_self w M),
              mem_closedNbhd_comm.mp hwv⟩
          · have hxU' : x ∈ U' := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩
            rcases mem_closedNbhdSet.mp (hcov hxU') with ⟨c, hc, hxc⟩
            rcases mem_union.mp hc with hcM | hcR
            · exact mem_closedNbhdSet.mpr ⟨c, mem_union_left R (mem_insert_of_mem hcM), hxc⟩
            · exact mem_closedNbhdSet.mpr ⟨c, mem_union_right _ hcR, hxc⟩
      have hM'card : (insert w M).card ≤ M.card + 1 := Finset.card_insert_le w M
      by_cases hboth : u ∈ WG ∧ v ∈ WG
      · -- Both in WG: increment jW!
        have hU'W : (U' ∩ WG).card + 2 = (U₁ ∩ WG).card := by
          have heq : U' ∩ WG = ((U₁ ∩ WG).erase u).erase v := by
            ext x; simp only [U', mem_inter, mem_erase]; tauto
          rw [heq]
          have huW : u ∈ U₁ ∩ WG := mem_inter.mpr ⟨hu, hboth.1⟩
          have hvW : v ∈ (U₁ ∩ WG).erase u := mem_erase.mpr ⟨hne.symm, mem_inter.mpr ⟨hv, hboth.2⟩⟩
          have h1 := Finset.card_erase_add_one hvW
          have h2 := Finset.card_erase_add_one huW
          omega
        have hU'notW : (U' \ WG).card ≤ (U₁ \ WG).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hU'sub (subset_refl WG))
        exact ⟨R, insert w M, jMix, jW + 1, hRU'.trans hU'sub, hRpack, hcov',
          by omega, by omega, by omega, by omega⟩
      · -- At least one of u, v is outside WG: increment jMix!
        have hU'notW : (U' \ WG).card + 1 ≤ (U₁ \ WG).card := by
          have hex_out : ∃ z ∈ U₁ \ WG, z ∉ U' \ WG := by
            by_cases huW : u ∈ WG
            · have hvnotW : v ∉ WG := fun hvW => hboth ⟨huW, hvW⟩
              exact ⟨v, mem_sdiff.mpr ⟨hv, hvnotW⟩, fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl⟩
            · exact ⟨u, mem_sdiff.mpr ⟨hu, huW⟩, fun h => (mem_erase.mp (mem_erase.mp (mem_sdiff.mp h).1).2).1 rfl⟩
          obtain ⟨z, hz1, hz2⟩ := hex_out
          have hsub : insert z (U' \ WG) ⊆ U₁ \ WG :=
            insert_subset hz1 (Finset.sdiff_subset_sdiff hU'sub (subset_refl WG))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hz2] at hle
          exact hle
        have hU'W : (U' ∩ WG).card ≤ (U₁ ∩ WG).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right hU'sub)
        exact ⟨R, insert w M, jMix + 1, jW, hRU'.trans hU'sub, hRpack, hcov',
          by omega, by omega, by omega, by omega⟩

/-- **Section 3 Residual Packing Construction (for fixed `h ∈ W`):**
Given a packing `PG` in `G` and `h ∈ W`, letting `C = layerH D h`, `U = V \ N[C]`, `WG = V \ N[PG]`,
`J_h = #{p ∈ PG | ∃ g ∈ N[p], g ∈ U}`, `V_h = |D ∩ (WG × N(h))|`,
there exists a packing `R_h ⊆ U` such that:
1. `2 * gamma G ≤ 2 * C.card + U.card + R_h.card`,
2. `2 * gamma G ≤ 2 * C.card + 2 * J_h + V_h + (R_h ∩ WG).card`,
3. `(R_h ∩ WG).card ≤ V_h`. -/
lemma exists_residual_packing_h
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} (hPG : IsPacking G PG) (h : W) :
    let C := layerH D h
    let U := Finset.univ \ closedNbhdSet G C
    let WG := Finset.univ \ closedNbhdSet G PG
    let J_h := (PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∈ U)).card
    let V_h := (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card
    ∃ R_h : Finset V,
      R_h ⊆ U ∧
      IsPacking G R_h ∧
      2 * gamma G ≤ 2 * C.card + U.card + R_h.card ∧
      2 * gamma G ≤ 2 * C.card + 2 * J_h + V_h + (R_h ∩ WG).card ∧
      (R_h ∩ WG).card ≤ V_h := by
  classical
  intro C U WG J_h V_h
  let PG_hit := PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∈ U)
  let PG_ge2 := PG.filter (fun p => 2 ≤ (U ∩ closedNbhd G p).card)
  let U₁ := U \ closedNbhdSet G PG_ge2
  -- First, U ∩ WG injects into V_h (vertical domination of missed vertices in WG).
  have hUWG_le_Vh : (U ∩ WG).card ≤ V_h := by
    have hsub : U ∩ WG ⊆ (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).image Prod.fst := by
      intro g hg
      have hgU : g ∈ U := (mem_inter.mp hg).1
      have hgWG : g ∈ WG := (mem_inter.mp hg).2
      rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · exfalso
        have hg'C : g' ∈ C := mem_image.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨g', hg'C, mem_closedNbhd_comm.mp hg'⟩)
      · have hne : h' ≠ h := by
          intro heq; subst heq
          have hgC : g ∈ C := mem_image.mpr ⟨(g, h'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨g, hgC, self_mem_closedNbhd G g⟩)
        exact mem_image.mpr ⟨(g, h'), mem_filter.mpr ⟨hmem, hgWG, hh', hne⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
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
  -- Also PG_ge2 ⊆ PG_hit, and every g ∈ U₁ \ WG lies in N[p] for a unique p ∈ PG_hit \ PG_ge2
  -- (with at most 1 vertex per such p!), so |U₁ \ WG| + |PG_ge2| ≤ |PG_hit| = J_h!
  have hge2_sub_hit : PG_ge2 ⊆ PG_hit := by
    intro p hp
    have hpPG : p ∈ PG := (mem_filter.mp hp).1
    have hpos : 0 < (U ∩ closedNbhd G p).card := by have := (mem_filter.mp hp).2; omega
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    exact mem_filter.mpr ⟨hpPG, g, (mem_inter.mp hg).2, (mem_inter.mp hg).1⟩
  have hU1_notW_le : (U₁ \ WG).card + PG_ge2.card ≤ J_h := by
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
    have hJeq : PG_hit.card = J_h := rfl
    omega
  -- Now peel pairs from U₁ using pair_peel_packing!
  obtain ⟨R_h, M, jMix, jW, hRU1, hRpack, hcov, hMcard, htot, hmix, hW⟩ :=
    pair_peel_packing G WG U₁
  have hRU : R_h ⊆ U := hRU1.trans (sdiff_subset)
  -- C ∪ PG_ge2 ∪ M ∪ R_h dominates G!
  have hdom : IsDomSet G (C ∪ PG_ge2 ∪ M ∪ R_h) := by
    intro g _
    by_cases hgC : g ∈ closedNbhdSet G C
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
  have hgam_le : gamma G ≤ C.card + PG_ge2.card + M.card + R_h.card := by
    calc gamma G ≤ (C ∪ PG_ge2 ∪ M ∪ R_h).card := gammaSet_le_card hdom
      _ ≤ (C ∪ PG_ge2 ∪ M).card + R_h.card := card_union_le _ _
      _ ≤ (C ∪ PG_ge2).card + M.card + R_h.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ C.card + PG_ge2.card + M.card + R_h.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have hR_split : (R_h \ WG).card + (R_h ∩ WG).card = R_h.card := by
    have hdisj : Disjoint (R_h \ WG) (R_h ∩ WG) := by
      rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hunion : (R_h \ WG) ∪ (R_h ∩ WG) = R_h := by
      ext g; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU1W_le : (U₁ ∩ WG).card ≤ (U ∩ WG).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right sdiff_subset)
  refine ⟨R_h, hRU, hRpack, ?_, ?_, ?_⟩ <;> omega

/-- Transposed `kay` slack on `H` at vertex `h ∈ W`:
`kayH D h = |D ∩ (V × N[h])| + |D ∩ (V × {h})| - (2 γ(G) - ρ(G))`. -/
noncomputable def kayH (D : Finset (V × W)) (h : W) : ℝ :=
  ((D.filter (fun q => q.2 ∈ closedNbhd H h)).card : ℝ) + ((layerH D h).card : ℝ) -
    (2 * (gamma G : ℝ) - (rho G : ℝ))

/-- From `2 * gamma G ≤ 2 * |C_h| + |U_h| + |R_h|`, we get `ρ(G) - |R_h| ≤ kayH D h`. -/
lemma residual_deficit_le_kayH
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {h : W} {R_h : Finset V}
    (h2m : 2 * gamma G ≤ 2 * (layerH D h).card + (Finset.univ \ closedNbhdSet G (layerH D h)).card + R_h.card) :
    (rho G : ℝ) - (R_h.card : ℝ) ≤ kayH (G := G) (H := H) D h := by
  set C := layerH D h
  set U := Finset.univ \ closedNbhdSet G C
  let openSliceH := D.filter (fun q => q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)
  -- Every g ∈ U needs a vertical dominator (g, h') ∈ D with h' ∈ N(h).
  have hU_le : U.card ≤ openSliceH.card := by
    have hsub : U ⊆ openSliceH.image Prod.fst := by
      intro g hg
      have hnot : g ∉ closedNbhdSet G C := (mem_sdiff.mp hg).2
      rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · exfalso
        have hg'C : g' ∈ C := mem_image.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        exact hnot (mem_closedNbhdSet.mpr ⟨g', hg'C, mem_closedNbhd_comm.mp hg'⟩)
      · have hne : h' ≠ h := by
          intro heq; subst heq
          have hgC : g ∈ C := mem_image.mpr ⟨(g, h'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          exact hnot (mem_closedNbhdSet.mpr ⟨g, hgC, self_mem_closedNbhd G g⟩)
        exact mem_image.mpr ⟨(g, h'), mem_filter.mpr ⟨hmem, hh', hne⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsplit : openSliceH.card + C.card = (D.filter (fun q => q.2 ∈ closedNbhd H h)).card := by
    have hCeq : C.card = (D.filter (fun q => q.2 = h)).card := card_layerH D h
    rw [hCeq]
    have hdisj : Disjoint openSliceH (D.filter (fun q => q.2 = h)) := by
      rw [Finset.disjoint_left]; intro q h1 h2; exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
    have hunion : openSliceH ∪ D.filter (fun q => q.2 = h) = D.filter (fun q => q.2 ∈ closedNbhd H h) := by
      ext q; simp only [openSliceH, mem_union, mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, rfl⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, self_mem_closedNbhd H q.2⟩
      · rintro ⟨h1, h2⟩
        by_cases hq : q.2 = h
        · exact Or.inr ⟨h1, hq⟩
        · exact Or.inl ⟨h1, h2, hq⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hnat : 2 * gamma G ≤ (D.filter (fun q => q.2 ∈ closedNbhd H h)).card + C.card + R_h.card := by omega
  have hreal : (2 : ℝ) * (gamma G : ℝ) ≤
      ((D.filter (fun q => q.2 ∈ closedNbhd H h)).card : ℝ) + (C.card : ℝ) + (R_h.card : ℝ) := by
    exact_mod_cast hnat
  unfold kayH
  linarith

/-- **Open-Rectangle Indicator Lemma (Section 3, line 216 of `codex_round4.md`):**
For any `(p, h) ∈ V × W`, let `I = 1[∃ g ∈ N[p], g ∉ N[layerH D h]]` and
`I' = 1[∃ h' ∈ N[h], h' ∉ N[layerG D p]]`. Then
`I + I' + 1[(p, h) ∈ D] ≤ 1 + |D ∩ (N(p) × N(h))|`. -/
lemma open_rect_indicator_bound
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (p : V) (h : W) :
    let I : ℕ := if (∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h)) then 1 else 0
    let I' : ℕ := if (∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p)) then 1 else 0
    let cD : ℕ := if (p, h) ∈ D then 1 else 0
    let openRect := (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card
    I + I' + cD ≤ 1 + openRect := by
  classical
  intro I I' cD openRect
  by_cases hph : (p, h) ∈ D
  · -- (p, h) ∈ D kills BOTH I and I'!
    have hI0 : I = 0 := by
      dsimp only [I]
      rw [if_neg]
      rintro ⟨g, hgp, hnot⟩
      have hpC : p ∈ layerH D h := mem_image.mpr ⟨(p, h), mem_filter.mpr ⟨hph, rfl⟩, rfl⟩
      exact hnot (mem_closedNbhdSet.mpr ⟨p, hpC, hgp⟩)
    have hI'0 : I' = 0 := by
      dsimp only [I']
      rw [if_neg]
      rintro ⟨h', hh'h, hnot⟩
      have hhC : h ∈ layerG D p := mem_image.mpr ⟨(p, h), mem_filter.mpr ⟨hph, rfl⟩, rfl⟩
      exact hnot (mem_closedNbhdSet.mpr ⟨h, hhC, hh'h⟩)
    have hc1 : cD = 1 := if_pos hph
    omega
  · -- (p, h) ∉ D, so cD = 0.
    have hc0 : cD = 0 := if_neg hph
    by_cases hpos : 1 ≤ openRect
    · have hI1 : I ≤ 1 := by dsimp only [I]; split_ifs <;> omega
      have hI'1 : I' ≤ 1 := by dsimp only [I']; split_ifs <;> omega
      omega
    · -- openRect = 0: impossible for BOTH I = 1 and I' = 1!
      have hrect0 : openRect = 0 := by omega
      by_cases hI : ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h)
      · by_cases hI' : ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p)
        · exfalso
          rcases box_dom_dichotomy hD p h with ⟨g', hg'p, hmem⟩ | ⟨h', hh'h, hmem⟩
          · -- (g', h) ∈ D with g' ∈ N[p]; since (p, h) ∉ D, g' ∈ layerH D h dominates p!
            obtain ⟨g₀, hg₀p, hg₀not⟩ := hI
            have hg'C : g' ∈ layerH D h := mem_image.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
            have hg₀ne : g₀ ≠ p := by
              intro heq; subst heq
              exact hg₀not (mem_closedNbhdSet.mpr ⟨g', hg'C, mem_closedNbhd_comm.mp hg'p⟩)
            -- Now dominate (g₀, h): horizontally impossible, so vertically by (g₀, h'') with h'' ∈ N(h)!
            rcases box_dom_dichotomy hD g₀ h with ⟨g'', hg''g₀, hmem2⟩ | ⟨h'', hh''h, hmem2⟩
            · have hg''C : g'' ∈ layerH D h := mem_image.mpr ⟨(g'', h), mem_filter.mpr ⟨hmem2, rfl⟩, rfl⟩
              exact hg₀not (mem_closedNbhdSet.mpr ⟨g'', hg''C, mem_closedNbhd_comm.mp hg''g₀⟩)
            · have hh''ne : h'' ≠ h := by
                intro heq; subst heq
                have hg₀C : g₀ ∈ layerH D h'' := mem_image.mpr ⟨(g₀, h''), mem_filter.mpr ⟨hmem2, rfl⟩, rfl⟩
                exact hg₀not (mem_closedNbhdSet.mpr ⟨g₀, hg₀C, self_mem_closedNbhd G g₀⟩)
              have hmem_rect : (g₀, h'') ∈ D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h) :=
                mem_filter.mpr ⟨hmem2, hg₀p, hg₀ne, hh''h, hh''ne⟩
              have hcard_pos : 0 < openRect := Finset.card_pos.mpr ⟨(g₀, h''), hmem_rect⟩
              omega
          · -- Symmetric: (p, h') ∈ D with h' ∈ N[h] dominates h in layerG D p!
            obtain ⟨h₀, hh₀h, hh₀not⟩ := hI'
            have hh'C : h' ∈ layerG D p := mem_image.mpr ⟨(p, h'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
            have hh₀ne : h₀ ≠ h := by
              intro heq; subst heq
              exact hh₀not (mem_closedNbhdSet.mpr ⟨h', hh'C, mem_closedNbhd_comm.mp hh'h⟩)
            rcases box_dom_dichotomy hD p h₀ with ⟨g'', hg''p, hmem2⟩ | ⟨h'', hh''h₀, hmem2⟩
            · have hg''ne : g'' ≠ p := by
                intro heq; subst heq
                have hh₀C : h₀ ∈ layerG D g'' := mem_image.mpr ⟨(g'', h₀), mem_filter.mpr ⟨hmem2, rfl⟩, rfl⟩
                exact hh₀not (mem_closedNbhdSet.mpr ⟨h₀, hh₀C, self_mem_closedNbhd H h₀⟩)
              have hmem_rect : (g'', h₀) ∈ D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h) :=
                mem_filter.mpr ⟨hmem2, hg''p, hg''ne, hh₀h, hh₀ne⟩
              have hcard_pos : 0 < openRect := Finset.card_pos.mpr ⟨(g'', h₀), hmem_rect⟩
              omega
            · have hh''C : h'' ∈ layerG D p := mem_image.mpr ⟨(p, h''), mem_filter.mpr ⟨hmem2, rfl⟩, rfl⟩
              exact hh₀not (mem_closedNbhdSet.mpr ⟨h'', hh''C, mem_closedNbhd_comm.mp hh''h₀⟩)
        · have hI1 : I = 1 := if_pos hI
          have hI'0 : I' = 0 := if_neg hI'
          omega
      · have hI0 : I = 0 := if_neg hI
        have hI'1 : I' ≤ 1 := by dsimp only [I']; split_ifs <;> omega
        omega

/-- **Exact Summed Open-Rectangle + Layer + Vertical Bound (Eq. 11 core):**
For packings `PG` in `G` and `PH` in `H`, let `BG = N[PG] \ PG`, `WG = V \ N[PG]`,
`BH = N[PH] \ PH`, `WH = W \ N[PH]`, `D_WW = |D ∩ (WG × WH)|`, `D_WB = |D ∩ (WG × BH)|`,
`D_BW = |D ∩ (BG × WH)|`. Then
`∑_{h ∈ PH} (|C_h| + J_h + V_h) + ∑_{p ∈ PG} (|C'_p| + J'_p + V'_p) ≤ |PG|*|PH| + |D| - D_WW`. -/
lemma summed_block_hit_bound
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} (hPG : IsPacking G PG)
    {PH : Finset W} (hPH : IsPacking H PH) :
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let BH := closedNbhdSet H PH \ PH
    let WH := Finset.univ \ closedNbhdSet H PH
    let J_h (h : W) := (PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h))).card
    let J'_p (p : V) := (PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p))).card
    let V_h (h : W) := (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card
    let V'_p (p : V) := (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ WH)).card
    let D_WW := (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card
    (∑ h ∈ PH, ((layerH D h).card + J_h h + V_h h)) +
      (∑ p ∈ PG, ((layerG D p).card + J'_p p + V'_p p)) ≤
    PG.card * PH.card + D.card - D_WW := by
  classical
  intro BG WG BH WH J_h J'_p V_h V'_p D_WW
  -- Helper: open neighborhoods of a packing are pairwise disjoint and their union is B = N[P] \ P!
  have hopenG_disj : Set.PairwiseDisjoint (PG : Set V) (fun p => closedNbhd G p \ {p}) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    exact Finset.disjoint_left.mp (hPG p₁ hp₁ p₂ hp₂ hne) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
  have hopenH_disj : Set.PairwiseDisjoint (PH : Set W) (fun h => closedNbhd H h \ {h}) := by
    intro h₁ hh₁ h₂ hh₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact Finset.disjoint_left.mp (hPH h₁ hh₁ h₂ hh₂ hne) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
  have hopenG_union : PG.biUnion (fun p => closedNbhd G p \ {p}) = BG := by
    ext g
    simp only [BG, mem_biUnion, mem_sdiff, mem_singleton, mem_closedNbhdSet]
    constructor
    · rintro ⟨p, hp, hgp, hne⟩
      refine ⟨⟨p, hp, hgp⟩, ?_⟩
      intro hgPG
      exact Finset.disjoint_left.mp (hPG p hp g hgPG (Ne.symm hne)) hgp (self_mem_closedNbhd G g)
    · rintro ⟨⟨p, hp, hgp⟩, hgNot⟩
      exact ⟨p, hp, hgp, fun heq => hgNot (heq ▸ hp)⟩
  have hopenH_union : PH.biUnion (fun h => closedNbhd H h \ {h}) = BH := by
    ext w
    simp only [BH, mem_biUnion, mem_sdiff, mem_singleton, mem_closedNbhdSet]
    constructor
    · rintro ⟨h, hh, hwh, hne⟩
      refine ⟨⟨h, hh, hwh⟩, ?_⟩
      intro hwPH
      exact Finset.disjoint_left.mp (hPH h hh w hwPH (Ne.symm hne)) hwh (self_mem_closedNbhd H w)
    · rintro ⟨⟨h, hh, hwh⟩, hwNot⟩
      exact ⟨h, hh, hwh, fun heq => hwNot (heq ▸ hh)⟩
  -- 1. Sum open_rect_indicator_bound over (p, h) ∈ PG × PH!
  have hrect_sum :
      (∑ h ∈ PH, J_h h) + (∑ p ∈ PG, J'_p p) + (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ PH)).card ≤
      PG.card * PH.card + (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ BH)).card := by
    have hpt := fun p (_ : p ∈ PG) => fun h (_ : h ∈ PH) => open_rect_indicator_bound hD p h
    have hsum2 :
        ∑ p ∈ PG, ∑ h ∈ PH,
          ((if (∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h)) then 1 else 0) +
           (if (∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p)) then 1 else 0) +
           (if (p, h) ∈ D then 1 else 0)) ≤
        ∑ p ∈ PG, ∑ h ∈ PH,
          (1 + (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun h hh => hpt p hp h hh
    simp only [Finset.sum_add_distrib] at hsum2
    -- Identify each of the 5 sums:
    have hJ : (∑ p ∈ PG, ∑ h ∈ PH, if (∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h)) then 1 else 0) =
        ∑ h ∈ PH, J_h h := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [J_h]; rw [Finset.card_filter]
    have hJ' : (∑ p ∈ PG, ∑ h ∈ PH, if (∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p)) then 1 else 0) =
        ∑ p ∈ PG, J'_p p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [J'_p]; rw [Finset.card_filter]
    have hPP : (∑ p ∈ PG, ∑ h ∈ PH, if (p, h) ∈ D then 1 else 0) =
        (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ PH)).card := by
      rw [← Finset.sum_product']
      have h1 : (∑ x ∈ PG ×ˢ PH, if x ∈ D then 1 else 0) = ((PG ×ˢ PH).filter (fun x => x ∈ D)).card := by
        rw [Finset.card_filter]
      rw [h1]
      congr 1; ext ⟨g, h⟩; simp [and_comm, and_left_comm]
    have h1s : (∑ _p ∈ PG, ∑ _h ∈ PH, (1 : ℕ)) = PG.card * PH.card := by simp
    have hBB : (∑ p ∈ PG, ∑ h ∈ PH,
        (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card) =
        (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ BH)).card := by
      rw [← Finset.sum_product']
      have hdisj : Set.PairwiseDisjoint ((PG ×ˢ PH : Finset (V × W)) : Set (V × W))
          (fun ph => D.filter (fun q => q.1 ∈ closedNbhd G ph.1 ∧ q.1 ≠ ph.1 ∧ q.2 ∈ closedNbhd H ph.2 ∧ q.2 ≠ ph.2)) := by
        rintro ⟨p₁, h₁⟩ h1 ⟨p₂, h₂⟩ h2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_coe, mem_product] at h1 h2
        simp only [mem_filter] at hq1 hq2
        by_cases hp : p₁ = p₂
        · subst hp
          have hh : h₁ ≠ h₂ := fun heq => hne (heq ▸ rfl)
          exact Finset.disjoint_left.mp (hPH h₁ h1.2 h₂ h2.2 hh) hq1.2.2.2.1 hq2.2.2.2.1
        · exact Finset.disjoint_left.mp (hPG p₁ h1.1 p₂ h2.1 hp) hq1.2.1 hq2.2.1
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q
      simp only [mem_biUnion, mem_product, mem_filter]
      constructor
      · rintro ⟨⟨p, h⟩, ⟨hp, hh⟩, hqD, hq1, hq1ne, hq2, hq2ne⟩
        refine ⟨hqD, ?_, ?_⟩
        · rw [← hopenG_union]; exact mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hq1, by simp [hq1ne]⟩⟩
        · rw [← hopenH_union]; exact mem_biUnion.mpr ⟨h, hh, mem_sdiff.mpr ⟨hq2, by simp [hq2ne]⟩⟩
      · rintro ⟨hqD, hqBG, hqBH⟩
        rw [← hopenG_union] at hqBG
        rw [← hopenH_union] at hqBH
        rcases mem_biUnion.mp hqBG with ⟨p, hp, hgp⟩
        rcases mem_biUnion.mp hqBH with ⟨h, hh, hwh⟩
        exact ⟨(p, h), ⟨hp, hh⟩, hqD, (mem_sdiff.mp hgp).1, by simpa using (mem_sdiff.mp hgp).2,
          (mem_sdiff.mp hwh).1, by simpa using (mem_sdiff.mp hwh).2⟩
    omega
  -- 2. Identify the other four sums:
  have hsum_Ch : ∑ h ∈ PH, (layerH D h).card = (D.filter (fun q => q.2 ∈ PH)).card := by
    simp_rw [card_layerH]
    have hdisj : Set.PairwiseDisjoint (PH : Set W) (fun h => D.filter (fun q => q.2 = h)) := by
      intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨h, hh, hqD, rfl⟩; exact ⟨hqD, hh⟩
    · rintro ⟨hqD, hq2⟩; exact ⟨q.2, hq2, hqD, rfl⟩
  have hsum_Cp : ∑ p ∈ PG, (layerG D p).card = (D.filter (fun q => q.1 ∈ PG)).card := by
    have h := sum_card_layerG D PG; simpa [sliceG] using h
  have hsum_Vh : ∑ h ∈ PH, V_h h = (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH)).card := by
    have hdisj : Set.PairwiseDisjoint (PH : Set W)
        (fun h => D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)) := by
      intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2; exact Finset.disjoint_left.mp (hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨h, hh, hqD, hqW, hqN, hqne⟩
      rw [← hopenH_union]
      exact ⟨hqD, hqW, mem_biUnion.mpr ⟨h, hh, mem_sdiff.mpr ⟨hqN, by simp [hqne]⟩⟩⟩
    · rintro ⟨hqD, hqW, hqBH⟩
      rw [← hopenH_union] at hqBH
      rcases mem_biUnion.mp hqBH with ⟨h, hh, hwh⟩
      exact ⟨h, hh, hqD, hqW, (mem_sdiff.mp hwh).1, by simpa using (mem_sdiff.mp hwh).2⟩
  have hsum_Vp : ∑ p ∈ PG, V'_p p = (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH)).card := by
    have hdisj : Set.PairwiseDisjoint (PG : Set V)
        (fun p => D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ WH)) := by
      intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2; exact Finset.disjoint_left.mp (hPG p₁ hp₁ p₂ hp₂ hne) (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨p, hp, hqD, hqN, hqne, hqW⟩
      rw [← hopenG_union]
      exact ⟨hqD, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hqN, by simp [hqne]⟩⟩, hqW⟩
    · rintro ⟨hqD, hqBG, hqW⟩
      rw [← hopenG_union] at hqBG
      rcases mem_biUnion.mp hqBG with ⟨p, hp, hgp⟩
      exact ⟨p, hp, hqD, (mem_sdiff.mp hgp).1, by simpa using (mem_sdiff.mp hgp).2, hqW⟩
  -- 3. Exact 9-block partition identity on D:
  -- |D(V, PH)| + |D(PG, W)| - |D(PG, PH)| + |D(BG, BH)| + |D(WG, BH)| + |D(BG, WH)| + |D(WG, WH)| = |D|!
  have h9blocks :
      (D.filter (fun q => q.2 ∈ PH)).card + (D.filter (fun q => q.1 ∈ PG)).card +
      (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ BH)).card +
      (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH)).card +
      (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH)).card + D_WW =
      D.card + (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ PH)).card := by
    -- Express every cardinality as a sum of 0/1 indicators over q ∈ D!
    have hcast : ∀ (P : V × W → Prop) [DecidablePred P],
        (D.filter P).card = ∑ q ∈ D, if P q then 1 else 0 := fun P _ => by rw [Finset.card_filter]
    dsimp only [D_WW]
    simp_rw [hcast]
    have hDcard : D.card = ∑ _q ∈ D, (1 : ℕ) := by simp
    rw [hDcard]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- Each q.1 lies in exactly one of PG, BG, WG; and q.2 in exactly one of PH, BH, WH!
    have hPG_sub : PG ⊆ closedNbhdSet G PG := fun p hp =>
      mem_closedNbhdSet.mpr ⟨p, hp, self_mem_closedNbhd G p⟩
    have hPH_sub : PH ⊆ closedNbhdSet H PH := fun h hh =>
      mem_closedNbhdSet.mpr ⟨h, hh, self_mem_closedNbhd H h⟩
    by_cases h1P : q.1 ∈ PG <;> by_cases h1N : q.1 ∈ closedNbhdSet G PG <;>
    by_cases h2P : q.2 ∈ PH <;> by_cases h2N : q.2 ∈ closedNbhdSet H PH
    all_goals
      try (exfalso; exact h1N (hPG_sub h1P))
      try (exfalso; exact h2N (hPH_sub h2P))
      try simp [BG, WG, BH, WH, h1P, h1N, h2P, h2N]
  simp only [Finset.sum_add_distrib]
  omega

/-- **Eq. (12) of `codex_round4.md` (unnormalized):**
For any packings `PG` in `G`, `PH` in `H`, and any packing `R ⊆ W_G = V \ N[PG]`,
`(γ(H) - |PH|) * |R| ≤ |D| - |PH| * γ(G) - |D ∩ (PG × W_H)|`. -/
theorem white_packing_eq12
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} (hPG : IsPacking G PG)
    {PH : Finset W} (hPH : IsPacking H PH)
    {R : Finset V} (hRsub : R ⊆ Finset.univ \ closedNbhdSet G PG) (hRpack : IsPacking G R) :
    (gamma H - PH.card) * R.card ≤
      D.card - PH.card * gamma G -
        (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ Finset.univ \ closedNbhdSet H PH)).card := by
  classical
  -- Apply exists_matching_T_set in the transposed direction (H, G, D')!
  let D' : Finset (W × V) := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := by
    intro ⟨h, g⟩ _
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exact mem_closedNbhdSet.mpr ⟨(h, g'), mem_image.mpr ⟨(g', h), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inl ⟨rfl, mem_closedNbhd_comm.mp hg'⟩)⟩
    · exact mem_closedNbhdSet.mpr ⟨(h', g), mem_image.mpr ⟨(g, h'), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inr ⟨mem_closedNbhd_comm.mp hh', rfl⟩)⟩
  have hT_ex := fun h : W => exists_matching_T_set hD' h
  let T (h : W) : Finset V := Classical.choose (hT_ex h)
  have hT_dom : ∀ h, IsDomSet G (T h) := fun h => (Classical.choose_spec (hT_ex h)).1
  have hT_pos : ∀ h g, g ∈ T h → 1 ≤ blockCount H D' h g := fun h => (Classical.choose_spec (hT_ex h)).2.1
  have hT_gain : ∀ h g,
      (∃ w ∈ closedNbhd H h, w ∈ Finset.univ \ closedNbhdSet H (layerH D' g)) →
      blockCount H D' h g ≤
        ∑ g' ∈ closedNbhd G g, (blockCount H D' h g' - if g' ∈ T h then 1 else 0) :=
    fun h => (Classical.choose_spec (hT_ex h)).2.2
  let WH := Finset.univ \ closedNbhdSet H PH
  let wCount' (g : V) : ℕ := (D'.filter (fun q => q.1 ∈ WH ∧ q.2 = g)).card
  let b0' (g : V) : ℕ :=
    (∑ h ∈ PH, (blockCount H D' h g - if g ∈ T h then 1 else 0)) + wCount' g
  -- 1. Layer decomposition in D':
  have hlayer_decomp : ∀ g : V,
      (layerH D' g).card = (∑ h ∈ PH, blockCount H D' h g) + wCount' g := by
    intro g
    rw [card_layerH]
    have hdisj_h : Set.PairwiseDisjoint (PH : Set W)
        (fun h => D'.filter (fun q => q.1 ∈ closedNbhd H h ∧ q.2 = g)) := by
      intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      exact Finset.disjoint_left.mp (hPH h₁ hh₁ h₂ hh₂ hne)
        (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hbi : ∑ h ∈ PH, blockCount H D' h g =
        (PH.biUnion (fun h => D'.filter (fun q => q.1 ∈ closedNbhd H h ∧ q.2 = g))).card :=
      (Finset.card_biUnion hdisj_h).symm
    have hdisj_w : Disjoint
        (PH.biUnion (fun h => D'.filter (fun q => q.1 ∈ closedNbhd H h ∧ q.2 = g)))
        (D'.filter (fun q => q.1 ∈ WH ∧ q.2 = g)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases mem_biUnion.mp h1 with ⟨h, hhPH, hqh⟩
      exact (mem_sdiff.mp (mem_filter.mp h2).2.1).2
        (mem_closedNbhdSet.mpr ⟨h, hhPH, (mem_filter.mp hqh).2.1⟩)
    rw [hbi, ← Finset.card_union_of_disjoint hdisj_w]
    congr 1; ext q
    simp only [WH, mem_union, mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and, mem_closedNbhdSet]
    constructor
    · intro ⟨hqD, hq2⟩
      by_cases hN : ∃ h ∈ PH, q.1 ∈ closedNbhd H h
      · rcases hN with ⟨h, hh, hqh⟩; exact Or.inl ⟨h, hh, hqD, hqh, hq2⟩
      · exact Or.inr ⟨hqD, hN, hq2⟩
    · rintro (⟨h, _, hqD, _, hq2⟩ | ⟨hqD, _, hq2⟩) <;> exact ⟨hqD, hq2⟩
  -- 2. Total sum of b0': ∑ g, b0' g + ∑ h ∈ PH, |T h| = |D'| = |D|.
  have hb0_sum : (∑ g : V, b0' g) + ∑ h ∈ PH, (T h).card = D.card := by
    have hpt : ∀ g : V, b0' g + (∑ h ∈ PH, if g ∈ T h then 1 else 0) = (layerH D' g).card := by
      intro g
      rw [hlayer_decomp g]
      have hsub : ∀ h ∈ PH, (blockCount H D' h g - if g ∈ T h then 1 else 0) +
          (if g ∈ T h then 1 else 0) = blockCount H D' h g := by
        intro h _
        by_cases hg : g ∈ T h
        · rw [if_pos hg]; have := hT_pos h g hg; omega
        · rw [if_neg hg]; omega
      have hsum_eq : (∑ h ∈ PH, (blockCount H D' h g - if g ∈ T h then 1 else 0)) +
          (∑ h ∈ PH, if g ∈ T h then 1 else 0) = ∑ h ∈ PH, blockCount H D' h g := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsub
      dsimp only [b0']; omega
    have htot : (∑ g : V, b0' g) + ∑ g : V, ∑ h ∈ PH, (if g ∈ T h then 1 else 0) =
        ∑ g : V, (layerH D' g).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => hpt g
    rw [sum_card_layerH] at htot
    have hD'card : D'.card = D.card := Finset.card_image_of_injective D Prod.swap_injective
    have hswap : (∑ g : V, ∑ h ∈ PH, (if g ∈ T h then 1 else 0)) = ∑ h ∈ PH, (T h).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext g; simp
    omega
  -- 3. Eq. (10) at every g ∈ V: gamma H ≤ PH.card + ∑_{g' ∈ N[g]} b0' g'.
  have heq10 : ∀ g : V, gamma H ≤ PH.card + ∑ g' ∈ closedNbhd G g, b0' g' := by
    intro g
    set C := layerH D' g
    set U := Finset.univ \ closedNbhdSet H C
    let PH_hit := PH.filter (fun h => ∃ w ∈ closedNbhd H h, w ∈ U)
    let V_g := (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ closedNbhd G g ∧ q.2 ≠ g)).card
    have hdom_H : IsDomSet H (C ∪ PH_hit ∪ (U ∩ WH)) := by
      intro w _
      by_cases hwC : w ∈ closedNbhdSet H C
      · rcases mem_closedNbhdSet.mp hwC with ⟨c, hc, hwc⟩
        exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ (mem_union_left _ hc), hwc⟩
      · have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w, hwC⟩
        by_cases hwPH : w ∈ closedNbhdSet H PH
        · rcases mem_closedNbhdSet.mp hwPH with ⟨h, hhPH, hwh⟩
          exact mem_closedNbhdSet.mpr ⟨h, mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hhPH, w, hwh, hwU⟩)), hwh⟩
        · exact mem_closedNbhdSet.mpr ⟨w, mem_union_right _ (mem_inter.mpr ⟨hwU, mem_sdiff.mpr ⟨mem_univ w, hwPH⟩⟩),
            self_mem_closedNbhd H w⟩
    have hgam_le : gamma H ≤ C.card + PH_hit.card + (U ∩ WH).card := by
      calc gamma H ≤ (C ∪ PH_hit ∪ (U ∩ WH)).card := gammaSet_le_card hdom_H
        _ ≤ (C ∪ PH_hit).card + (U ∩ WH).card := card_union_le _ _
        _ ≤ C.card + PH_hit.card + (U ∩ WH).card := Nat.add_le_add_right (card_union_le _ _) _
    have hUWH_le : (U ∩ WH).card ≤ ∑ g' ∈ closedNbhd G g, wCount' g' - wCount' g := by
      have hsub_inj : U ∩ WH ⊆ (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ closedNbhd G g ∧ q.2 ≠ g)).image Prod.fst := by
        intro w hw
        have hwU : w ∈ U := (mem_inter.mp hw).1
        have hwWH : w ∈ WH := (mem_inter.mp hw).2
        rcases box_dom_dichotomy hD' w g with ⟨w', hw', hmem⟩ | ⟨g', hg', hmem⟩
        · exfalso
          have hw'C : w' ∈ C := mem_image.mpr ⟨(w', g), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          exact (mem_sdiff.mp hwU).2 (mem_closedNbhdSet.mpr ⟨w', hw'C, mem_closedNbhd_comm.mp hw'⟩)
        · have hne : g' ≠ g := by
            intro heq; subst heq
            have hwC : w ∈ C := mem_image.mpr ⟨(w, g'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
            exact (mem_sdiff.mp hwU).2 (mem_closedNbhdSet.mpr ⟨w, hwC, self_mem_closedNbhd H w⟩)
          exact mem_image.mpr ⟨(w, g'), mem_filter.mpr ⟨hmem, hwWH, hg', hne⟩, rfl⟩
      have hcard_V : (U ∩ WH).card ≤ V_g := (Finset.card_le_card hsub_inj).trans Finset.card_image_le
      have hV_eq : V_g + wCount' g = ∑ g' ∈ closedNbhd G g, wCount' g' := by
        have hsum_w : ∑ g' ∈ closedNbhd G g, wCount' g' =
            (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ closedNbhd G g)).card := by
          have hdisj : Set.PairwiseDisjoint (closedNbhd G g : Set V)
              (fun g' => D'.filter (fun q => q.1 ∈ WH ∧ q.2 = g')) := by
            intro x _ y _ hne; rw [Function.onFun, Finset.disjoint_left]
            intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
          rw [← Finset.card_biUnion hdisj]
          congr 1; ext q; simp only [mem_biUnion, mem_filter]
          constructor
          · rintro ⟨g', hg', hqD, hqW, rfl⟩; exact ⟨hqD, hqW, hg'⟩
          · rintro ⟨hqD, hqW, hq2⟩; exact ⟨q.2, hq2, hqD, hqW, rfl⟩
        rw [hsum_w]
        have hdisj : Disjoint (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ closedNbhd G g ∧ q.2 ≠ g))
            (D'.filter (fun q => q.1 ∈ WH ∧ q.2 = g)) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (mem_filter.mp h1).2.2.2 (mem_filter.mp h2).2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext q; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, rfl⟩)
          · exact ⟨h1, h2, h3⟩
          · exact ⟨h1, h2, self_mem_closedNbhd G q.2⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hq2 : q.2 = g
          · exact Or.inr ⟨h1, h2, hq2⟩
          · exact Or.inl ⟨h1, h2, h3, hq2⟩
      omega
    have hblock_all : ∀ h ∈ PH,
        blockCount H D' h g + (if h ∈ PH_hit then 1 else 0) ≤
        1 + ∑ g' ∈ closedNbhd G g, (blockCount H D' h g' - if g' ∈ T h then 1 else 0) := by
      intro h hhPH
      by_cases hhit : h ∈ PH_hit
      · rw [if_pos hhit]; have := hT_gain h g (mem_filter.mp hhit).2; omega
      · rw [if_neg hhit]
        have h1 : blockCount H D' h g - (if g ∈ T h then 1 else 0) ≤
            ∑ g' ∈ closedNbhd G g, (blockCount H D' h g' - if g' ∈ T h then 1 else 0) :=
          Finset.single_le_sum (f := fun x => blockCount H D' h x - if x ∈ T h then 1 else 0)
            (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G g)
        by_cases hg : g ∈ T h
        · rw [if_pos hg] at h1; omega
        · rw [if_neg hg] at h1; omega
    have hsum_PH := Finset.sum_le_sum hblock_all
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_PH
    have hhit_card : (∑ h ∈ PH, if h ∈ PH_hit then 1 else 0) = PH_hit.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext h; simp [PH_hit]
    rw [hhit_card] at hsum_PH
    have hsum_b0 : ∑ g' ∈ closedNbhd G g, b0' g' =
        (∑ h ∈ PH, ∑ g' ∈ closedNbhd G g, (blockCount H D' h g' - if g' ∈ T h then 1 else 0)) +
        ∑ g' ∈ closedNbhd G g, wCount' g' := by
      simp only [b0', Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    have hC_eq : C.card = (∑ h ∈ PH, blockCount H D' h g) + wCount' g := hlayer_decomp g
    have hw_le : wCount' g ≤ ∑ g' ∈ closedNbhd G g, wCount' g' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G g)
    omega
  -- 4. Sum heq10 over g ∈ R! Since R ⊆ V \ N[PG] is a packing, N[R] is disjoint from PG!
  have hsum_R : (gamma H - PH.card) * R.card ≤ ∑ g' ∈ closedNbhdSet G R, b0' g' := by
    have h1 : (gamma H - PH.card) * R.card = ∑ _g ∈ R, (gamma H - PH.card) := by simp [mul_comm]
    rw [h1]
    have h2 : ∑ _g ∈ R, (gamma H - PH.card) ≤ ∑ g ∈ R, ∑ g' ∈ closedNbhd G g, b0' g' :=
      Finset.sum_le_sum fun g _ => by have := heq10 g; omega
    have hdisj : Set.PairwiseDisjoint (R : Set V) (fun g => closedNbhd G g) := hRpack
    have hbi : ∑ g ∈ R, ∑ g' ∈ closedNbhd G g, b0' g' = ∑ g' ∈ closedNbhdSet G R, b0' g' := by
      rw [← Finset.sum_biUnion hdisj]; rfl
    omega
  have hdisj_RPG : Disjoint (closedNbhdSet G R) PG := by
    rw [Finset.disjoint_left]
    intro p hpR hpPG
    rcases mem_closedNbhdSet.mp hpR with ⟨g, hgR, hpg⟩
    exact (mem_sdiff.mp (hRsub hgR)).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, mem_closedNbhd_comm.mp hpg⟩)
  have hsum_split : (∑ g' ∈ closedNbhdSet G R, b0' g') + (∑ p ∈ PG, b0' p) ≤ ∑ g : V, b0' g := by
    rw [← Finset.sum_union hdisj_RPG]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Lower bound ∑_{p ∈ PG} b0' p ≥ ∑_{p ∈ PG} wCount' p = |D ∩ (PG × WH)|!
  have hDPW_le : (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ WH)).card ≤ ∑ p ∈ PG, b0' p := by
    have h1 : ∑ p ∈ PG, wCount' p ≤ ∑ p ∈ PG, b0' p :=
      Finset.sum_le_sum fun p _ => Nat.le_add_left _ _
    have h2 : ∑ p ∈ PG, wCount' p = (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ PG)).card := by
      have hdisj : Set.PairwiseDisjoint (PG : Set V) (fun p => D'.filter (fun q => q.1 ∈ WH ∧ q.2 = p)) := by
        intro p₁ _ p₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨p, hp, hqD, hqW, rfl⟩; exact ⟨hqD, hqW, hp⟩
      · rintro ⟨hqD, hqW, hq2⟩; exact ⟨q.2, hq2, hqD, hqW, rfl⟩
    have h3 : (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ PG)).card =
        (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ WH)).card := by
      have heq : D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∈ PG) =
          (D.filter (fun q => q.1 ∈ PG ∧ q.2 ∈ WH)).image Prod.swap := by
        ext ⟨w, g⟩
        simp only [D', mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩; exact ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩; exact ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    omega
  have hT_lb : PH.card * gamma G ≤ ∑ h ∈ PH, (T h).card := by
    calc PH.card * gamma G = ∑ _h ∈ PH, gamma G := by simp
      _ ≤ ∑ h ∈ PH, (T h).card := Finset.sum_le_sum fun h _ => gammaSet_le_card (hT_dom h)
  dsimp only [WH] at hDPW_le
  omega

/-- Exact count of centers of `PG` outside `N[R]` for any packing `R`:
`|(PG \ N[R])| = |PG| - |R \ W_G| = |PG| - |R| + |R ∩ W_G|`. -/
lemma card_packing_outside_nbhd
    {PG R : Finset V} (hPG : IsPacking G PG) (hR : IsPacking G R) :
    let WG := Finset.univ \ closedNbhdSet G PG
    (PG \ closedNbhdSet G R).card + R.card = PG.card + (R ∩ WG).card := by
  classical
  intro WG
  -- Show (PG ∩ N[R]).card = (R \ WG).card via an explicit bijection!
  have hbij : (PG ∩ closedNbhdSet G R).card = (R \ WG).card := by
    have hmap : ∀ g ∈ R \ WG, ∃! p ∈ PG, g ∈ closedNbhd G p := by
      intro g hg
      have hgNotW : g ∉ WG := (mem_sdiff.mp hg).2
      have hgNPG : g ∈ closedNbhdSet G PG := by
        by_contra hnot; exact hgNotW (mem_sdiff.mpr ⟨mem_univ g, hnot⟩)
      rcases mem_closedNbhdSet.mp hgNPG with ⟨p, hpPG, hgp⟩
      refine ⟨p, ⟨hpPG, hgp⟩, ?_⟩
      rintro p' ⟨hp'PG, hgp'⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hPG p' hp'PG p hpPG hne) hgp' hgp
    have hmap2 : ∀ p ∈ PG ∩ closedNbhdSet G R, ∃! g ∈ R \ WG, p ∈ closedNbhd G g := by
      intro p hp
      have hpPG : p ∈ PG := (mem_inter.mp hp).1
      rcases mem_closedNbhdSet.mp (mem_inter.mp hp).2 with ⟨g, hgR, hpg⟩
      have hgNotW : g ∉ WG := fun hgW =>
        (mem_sdiff.mp hgW).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, mem_closedNbhd_comm.mp hpg⟩)
      refine ⟨g, ⟨mem_sdiff.mpr ⟨hgR, hgNotW⟩, hpg⟩, ?_⟩
      rintro g' ⟨hg', hpg'⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hR g' (mem_sdiff.mp hg').1 g hgR hne) hpg' hpg
    -- Count pairs (p, g) ∈ (PG ∩ N[R]) × (R \ WG) with g ∈ N[p] in two ways!
    have h1 : (PG ∩ closedNbhdSet G R).card =
        ∑ p ∈ PG ∩ closedNbhdSet G R, ∑ g ∈ R \ WG, if g ∈ closedNbhd G p then 1 else 0 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨g₀, ⟨hg₀, hpg₀⟩, huniq⟩ := hmap2 p hp
      rw [Finset.sum_eq_single g₀]
      · rw [if_pos (mem_closedNbhd_comm.mp hpg₀)]
      · intro g hg hne
        rw [if_neg]
        intro hgp
        exact hne (huniq g ⟨hg, mem_closedNbhd_comm.mp hgp⟩)
      · intro hnot; exact absurd hg₀ hnot
    have h2 : (R \ WG).card =
        ∑ g ∈ R \ WG, ∑ p ∈ PG ∩ closedNbhdSet G R, if g ∈ closedNbhd G p then 1 else 0 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨p₀, ⟨hp₀, hgp₀⟩, huniq⟩ := hmap g hg
      have hp₀mem : p₀ ∈ PG ∩ closedNbhdSet G R :=
        mem_inter.mpr ⟨hp₀, mem_closedNbhdSet.mpr ⟨g, (mem_sdiff.mp hg).1, mem_closedNbhd_comm.mp hgp₀⟩⟩
      rw [Finset.sum_eq_single p₀]
      · rw [if_pos hgp₀]
      · intro p hp hne
        rw [if_neg]
        intro hgp
        exact hne (huniq p ⟨(mem_inter.mp hp).1, hgp⟩)
      · intro hnot; exact absurd hp₀mem hnot
    rw [h1, h2, Finset.sum_comm]
  have hPG_part : (PG \ closedNbhdSet G R).card + (PG ∩ closedNbhdSet G R).card = PG.card := by
    have hdisj : Disjoint (PG \ closedNbhdSet G R) (PG ∩ closedNbhdSet G R) := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hunion : (PG \ closedNbhdSet G R) ∪ (PG ∩ closedNbhdSet G R) = PG := by
      ext p; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hR_part : (R \ WG).card + (R ∩ WG).card = R.card := by
    have hdisj : Disjoint (R \ WG) (R ∩ WG) := by
      rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hunion : (R \ WG) ∪ (R ∩ WG) = R := by
      ext g; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- For every `g ∈ V`, `ellG D g / n ≥ (1 - y) - min (|D_g|/n) (1 - y)`. -/
lemma ellG_ge_sub_tau
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H) (g : V) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let t : ℝ := ((layerG D g).card : ℝ) / n
    (1 - y) - min t (1 - y) ≤ ellG (G := G) (H := H) D g / n := by
  intro n y t
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hell : 0 ≤ ellG (G := G) (H := H) D g := ellG_nonneg hD g
  have hkay : 0 ≤ kayG (G := G) (H := H) D g := kayG_nonneg hD g
  have hrel : ellG (G := G) (H := H) D g / n + t = (1 - y) + kayG (G := G) (H := H) D g / n := by
    unfold ellG kayG
    dsimp only [y, t]
    have hn_ne : n ≠ 0 := hn_pos.ne'
    apply mul_right_cancel₀ hn_ne
    have h1 : (((sliceG D (closedNbhd G g)).card : ℝ) - n) / n * n =
        ((sliceG D (closedNbhd G g)).card : ℝ) - n := div_mul_cancel₀ _ hn_ne
    have h2 : ((layerG D g).card : ℝ) / n * n = ((layerG D g).card : ℝ) := div_mul_cancel₀ _ hn_ne
    have h3 : (rho H : ℝ) / n * n = (rho H : ℝ) := div_mul_cancel₀ _ hn_ne
    have h4 : (((sliceG D (closedNbhd G g)).card : ℝ) + ((layerG D g).card : ℝ) -
        (2 * n - (rho H : ℝ))) / n * n =
        ((sliceG D (closedNbhd G g)).card : ℝ) + ((layerG D g).card : ℝ) - (2 * n - (rho H : ℝ)) :=
      div_mul_cancel₀ _ hn_ne
    dsimp only [n] at *
    linarith [add_mul ((((sliceG D (closedNbhd G g)).card : ℝ) - (gamma H : ℝ)) / (gamma H : ℝ))
      (((layerG D g).card : ℝ) / (gamma H : ℝ)) (gamma H : ℝ),
      add_mul (1 - (rho H : ℝ) / (gamma H : ℝ))
      ((((sliceG D (closedNbhd G g)).card : ℝ) + ((layerG D g).card : ℝ) -
        (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ)) (gamma H : ℝ),
      sub_mul (1 : ℝ) ((rho H : ℝ) / (gamma H : ℝ)) (gamma H : ℝ)]
  by_cases hlt : t ≤ 1 - y
  · rw [min_eq_left hlt]
    have hkn : 0 ≤ kayG (G := G) (H := H) D g / n := div_nonneg hkay hn_pos.le
    linarith
  · push_neg at hlt
    rw [min_eq_right hlt.le, sub_self]
    exact div_nonneg hell hn_pos.le

/-- **Eq. (15) of `codex_round4.md` (exact unnormalized form for any packing `R`):**
For `r ≥ 1`, `s = r^2 - 1`, `A = 2 - y`, `B = s*(1 - y) - A*(r - 1)^2`, and any packings `PG, R` in `G`:
`(1 - y + B) * |Z_R| ≤ (3|D|/n - 2m + m y - |PG|) + s * (∑_{p ∈ PG} ellG p / n)
   + (1 - B) * (|PG| - |R|) + ∑_{g ∈ Z_R} min (|D_g|/n) (1 - y)`. -/
theorem inverse_swap_eq15
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG R : Finset V} (hPG : IsPacking G PG) (hR : IsPacking G R)
    {r : ℝ} (hr : 1 ≤ r) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let A : ℝ := 2 - y
    let s : ℝ := r ^ 2 - 1
    let B : ℝ := s * (1 - y) - A * (r - 1) ^ 2
    let WG := Finset.univ \ closedNbhdSet G PG
    let ZR := R ∩ WG
    (1 - y + B) * (ZR.card : ℝ) ≤
      (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (PG.card : ℝ)) +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) +
      (1 - B) * ((PG.card : ℝ) - (R.card : ℝ)) +
      ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) := by
  intro n y A s B WG ZR
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; nlinarith
  -- Apply packing_potential_A2 at R and divide by n > 0!
  have hpot := packing_potential_A2 hD hn hR
  dsimp only at hpot
  -- Divide hpot by n:
  have hpot_div :
      (∑ g ∈ R, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g / n) +
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) ≤
      3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (R.card : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hpot hn_pos.le
    rw [add_div, add_div, Finset.sum_div, Finset.sum_div, mul_div_cancel_left₀ _ hn_ne] at hdiv
    have hrhs_eq : (3 * (D.card : ℝ) - 2 * (gamma G : ℝ) * n + (gamma G : ℝ) * (rho H : ℝ) - n * (R.card : ℝ)) / n =
        3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (R.card : ℝ) := by
      dsimp only [y]
      apply mul_right_cancel₀ hn_ne
      rw [div_mul_cancel₀ _ hn_ne]
      have h1 : 3 * (D.card : ℝ) / n * n = 3 * (D.card : ℝ) := div_mul_cancel₀ _ hn_ne
      have h2 : (gamma G : ℝ) * ((rho H : ℝ) / n) * n = (gamma G : ℝ) * (rho H : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hn_ne]
      have h3 : (R.card : ℝ) * n = n * (R.card : ℝ) := mul_comm _ _
      linarith [sub_mul (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * ((rho H : ℝ) / n)) (R.card : ℝ) n,
        add_mul (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ)) ((gamma G : ℝ) * ((rho H : ℝ) / n)) n,
        sub_mul (3 * (D.card : ℝ) / n) (2 * (gamma G : ℝ)) n]
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- 1. Lower bound ∑_{g ∈ R} ellG/n ≥ ∑_{g ∈ ZR} ellG/n ≥ (1 - y)*|ZR| - ∑_{g ∈ ZR} τ_g.
  have hZR_sub : ZR ⊆ R := inter_subset_left
  have hell_lb : (1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
      ∑ g ∈ R, ellG (G := G) (H := H) D g / n := by
    have h1 : ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n ≤ ∑ g ∈ R, ellG (G := G) (H := H) D g / n :=
      Finset.sum_le_sum_of_subset_of_nonneg hZR_sub fun g _ _ => div_nonneg (ellG_nonneg hD g) hn_pos.le
    have h2 : ∑ g ∈ ZR, ((1 - y) - min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
        ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n :=
      Finset.sum_le_sum fun g _ => ellG_ge_sub_tau hD hn g
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (ZR.card : ℝ)] at h2
    linarith
  -- 2. Drop nonnegative kayG sum on R.
  have hkay_nn : 0 ≤ ∑ g ∈ R, kayG (G := G) (H := H) D g / n :=
    Finset.sum_nonneg fun g _ => div_nonneg (kayG_nonneg hD g) hn_pos.le
  -- 3. Restrict potential sum to PG_out = PG \ N[R] ⊆ univ \ N[R], and apply phi_packing_tangent!
  let PG_out := PG \ closedNbhdSet G R
  have hPGout_sub : PG_out ⊆ Finset.univ \ closedNbhdSet G R :=
    Finset.sdiff_subset_sdiff (subset_univ PG) (subset_refl _)
  have hphi_lb :
      B * (PG_out.card : ℝ) - s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) ≤
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) := by
    have h1 : ∑ p ∈ PG_out, phi A 2 (((layerG D p).card : ℝ) / n) ≤
        ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPGout_sub fun g _ _ =>
        phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h2 : ∑ p ∈ PG_out, (B - s * (ellG (G := G) (H := H) D p / n)) ≤
        ∑ p ∈ PG_out, phi A 2 (((layerG D p).card : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro p _
      have hl : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
      have hk : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
      have ht_eq : ((layerG D p).card : ℝ) / n =
          1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        unfold ellG kayG; dsimp only [y]
        apply mul_right_cancel₀ hn_ne
        have ha : ((layerG D p).card : ℝ) / n * n = ((layerG D p).card : ℝ) := div_mul_cancel₀ _ hn_ne
        have hb : (rho H : ℝ) / n * n = (rho H : ℝ) := div_mul_cancel₀ _ hn_ne
        have hc : (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
            (2 * n - (rho H : ℝ))) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) - (2 * n - (rho H : ℝ)) :=
          div_mul_cancel₀ _ hn_ne
        have hd : (((sliceG D (closedNbhd G p)).card : ℝ) - n) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) - n := div_mul_cancel₀ _ hn_ne
        dsimp only [n] at *
        linarith [sub_mul (1 - (rho H : ℝ) / (gamma H : ℝ) +
            (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) - (gamma H : ℝ)) / (gamma H : ℝ)) (gamma H : ℝ),
          add_mul (1 - (rho H : ℝ) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ)) (gamma H : ℝ),
          sub_mul (1 : ℝ) ((rho H : ℝ) / (gamma H : ℝ)) (gamma H : ℝ)]
      have ht_nn : 0 ≤ 1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        rw [← ht_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have htan := phi_packing_tangent hr hy0 hy1 hl hk ht_nn
      rw [← ht_eq] at htan
      have hmin_nn : 0 ≤ min 1 s * (kayG (G := G) (H := H) D p / n) :=
        mul_nonneg (le_min zero_le_one hs0) hk
      dsimp only [A, s, B] at htan ⊢
      linarith
    have hsum_sub : ∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n ≤
        ∑ p ∈ PG, ellG (G := G) (H := H) D p / n :=
      Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
        div_nonneg (ellG_nonneg hD p) hn_pos.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (PG_out.card : ℝ),
        ← Finset.mul_sum] at h2
    have hsmul : s * ∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n ≤
        s * ∑ p ∈ PG, ellG (G := G) (H := H) D p / n :=
      mul_le_mul_of_nonneg_left hsum_sub hs0
    linarith
  -- 4. Substitute |PG_out| = |PG| - |R| + |ZR| (exact identity from card_packing_outside_nbhd)!
  have hcard_eq : (PG_out.card : ℝ) = (PG.card : ℝ) - (R.card : ℝ) + (ZR.card : ℝ) := by
    have hnat := card_packing_outside_nbhd hPG hR
    have hreal : (PG_out.card : ℝ) + (R.card : ℝ) = (PG.card : ℝ) + (ZR.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hcard_eq] at hphi_lb
  linarith

/-- **Eq. (16) of `codex_round4.md` (unnormalized form for any packing `R ⊆ W_G`):**
When `R ⊆ W_G = V \ N[PG]`, ALL centers of `PG` lie outside `N[R]`, so we retain `min 1 s * k`! -/
theorem inverse_swap_white_eq16
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG R : Finset V} (hPG : IsPacking G PG)
    (hRsub : R ⊆ Finset.univ \ closedNbhdSet G PG) (hR : IsPacking G R)
    {r : ℝ} (hr : 1 ≤ r) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let A : ℝ := 2 - y
    let s : ℝ := r ^ 2 - 1
    let B : ℝ := s * (1 - y) - A * (r - 1) ^ 2
    A * (R.card : ℝ) ≤
      (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (PG.card : ℝ)) +
      (PG.card : ℝ) - (PG.card : ℝ) * B +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) -
      min 1 s * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n) +
      ∑ g ∈ R, min (((layerG D g).card : ℝ) / n) (1 - y) := by
  intro n y A s B
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hpot := packing_potential_A2 hD hn hR
  dsimp only at hpot
  have hpot_div :
      (∑ g ∈ R, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g / n) +
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) ≤
      3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (R.card : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hpot hn_pos.le
    rw [add_div, add_div, Finset.sum_div, Finset.sum_div, mul_div_cancel_left₀ _ hn_ne] at hdiv
    have hrhs_eq : (3 * (D.card : ℝ) - 2 * (gamma G : ℝ) * n + (gamma G : ℝ) * (rho H : ℝ) - n * (R.card : ℝ)) / n =
        3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * y - (R.card : ℝ) := by
      dsimp only [y]
      apply mul_right_cancel₀ hn_ne
      rw [div_mul_cancel₀ _ hn_ne]
      have h1 : 3 * (D.card : ℝ) / n * n = 3 * (D.card : ℝ) := div_mul_cancel₀ _ hn_ne
      have h2 : (gamma G : ℝ) * ((rho H : ℝ) / n) * n = (gamma G : ℝ) * (rho H : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hn_ne]
      have h3 : (R.card : ℝ) * n = n * (R.card : ℝ) := mul_comm _ _
      linarith [sub_mul (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ) + (gamma G : ℝ) * ((rho H : ℝ) / n)) (R.card : ℝ) n,
        add_mul (3 * (D.card : ℝ) / n - 2 * (gamma G : ℝ)) ((gamma G : ℝ) * ((rho H : ℝ) / n)) n,
        sub_mul (3 * (D.card : ℝ) / n) (2 * (gamma G : ℝ)) n]
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- 1. Lower bound ∑_{g ∈ R} ellG/n ≥ (1 - y)*|R| - ∑_{g ∈ R} τ_g.
  have hell_lb : (1 - y) * (R.card : ℝ) - ∑ g ∈ R, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
      ∑ g ∈ R, ellG (G := G) (H := H) D g / n := by
    have h2 : ∑ g ∈ R, ((1 - y) - min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
        ∑ g ∈ R, ellG (G := G) (H := H) D g / n :=
      Finset.sum_le_sum fun g _ => ellG_ge_sub_tau hD hn g
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (R.card : ℝ)] at h2
    linarith
  have hkay_nn : 0 ≤ ∑ g ∈ R, kayG (G := G) (H := H) D g / n :=
    Finset.sum_nonneg fun g _ => div_nonneg (kayG_nonneg hD g) hn_pos.le
  -- 2. ALL of PG is disjoint from N[R]!
  have hPG_sub : PG ⊆ Finset.univ \ closedNbhdSet G R := by
    intro p hpPG
    refine mem_sdiff.mpr ⟨mem_univ p, ?_⟩
    intro hpNR
    rcases mem_closedNbhdSet.mp hpNR with ⟨g, hgR, hpg⟩
    exact (mem_sdiff.mp (hRsub hgR)).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, mem_closedNbhd_comm.mp hpg⟩)
  have hphi_lb :
      (PG.card : ℝ) * B - s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) +
        min 1 s * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n) ≤
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) := by
    have h1 : ∑ p ∈ PG, phi A 2 (((layerG D p).card : ℝ) / n) ≤
        ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPG_sub fun g _ _ =>
        phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h2 : ∑ p ∈ PG, (B - s * (ellG (G := G) (H := H) D p / n) +
        min 1 s * (kayG (G := G) (H := H) D p / n)) ≤
        ∑ p ∈ PG, phi A 2 (((layerG D p).card : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro p _
      have hl : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
      have hk : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
      have ht_eq : ((layerG D p).card : ℝ) / n =
          1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        unfold ellG kayG; dsimp only [y]
        apply mul_right_cancel₀ hn_ne
        have ha : ((layerG D p).card : ℝ) / n * n = ((layerG D p).card : ℝ) := div_mul_cancel₀ _ hn_ne
        have hb : (rho H : ℝ) / n * n = (rho H : ℝ) := div_mul_cancel₀ _ hn_ne
        have hc : (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
            (2 * n - (rho H : ℝ))) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) - (2 * n - (rho H : ℝ)) :=
          div_mul_cancel₀ _ hn_ne
        have hd : (((sliceG D (closedNbhd G p)).card : ℝ) - n) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) - n := div_mul_cancel₀ _ hn_ne
        dsimp only [n] at *
        linarith [sub_mul (1 - (rho H : ℝ) / (gamma H : ℝ) +
            (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) - (gamma H : ℝ)) / (gamma H : ℝ)) (gamma H : ℝ),
          add_mul (1 - (rho H : ℝ) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ)) (gamma H : ℝ),
          sub_mul (1 : ℝ) ((rho H : ℝ) / (gamma H : ℝ)) (gamma H : ℝ)]
      have ht_nn : 0 ≤ 1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        rw [← ht_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have htan := phi_packing_tangent hr hy0 hy1 hl hk ht_nn
      rw [← ht_eq] at htan
      exact htan
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  have hA_eq : A * (R.card : ℝ) = (R.card : ℝ) + (1 - y) * (R.card : ℝ) := by dsimp only [A]; ring
  linarith

/-- **Scalar comparison for `4c` potential (`phi_{U_0, 3}` vs `phi_{A, 2}`, Eq. 19 core):**
When `0 < A ≤ U` and `2 * U ≤ 3 * A` (so `U/3 ≤ A/2` and `U ≤ 2 * A`),
`A * phi A 2 t ≤ U * phi U 3 t` for all `t ≥ 0`. -/
lemma phi_j3_ge_ratio {A U t : ℝ} (hA : 0 < A) (hAU : A ≤ U) (h2U : 2 * U ≤ 3 * A) (ht : 0 ≤ t) :
    A * phi A 2 t ≤ U * phi U 3 t := by
  have hU : 0 < U := lt_of_lt_of_le hA hAU
  by_cases h1 : t < U / 3
  · have h2 : t < A / 2 := by linarith
    have h1' : t < U / ((3 : ℕ) : ℝ) := by norm_num; exact h1
    have h2' : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact h2
    unfold phi eta
    rw [if_pos h1', if_pos h2']
    have hjm2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have hjm3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [hjm2, hjm3, one_mul]
    have hd1 : 0 < U - 2 * t := by linarith
    have hd2 : 0 < A - t := by linarith
    rw [show A * (t * (t / (A - t))) = (A * t ^ 2) / (A - t) by ring,
        show U * (t * (t / (U - 2 * t))) = (U * t ^ 2) / (U - 2 * t) by ring,
        div_le_div_iff₀ hd2 hd1]
    have hU2A : U ≤ 2 * A := by linarith
    have hdiff : U * t ^ 2 * (A - t) - A * t ^ 2 * (U - 2 * t) = (2 * A - U) * t ^ 3 := by ring
    have hnn : 0 ≤ (2 * A - U) * t ^ 3 := mul_nonneg (by linarith) (pow_nonneg ht 3)
    linarith
  · push_neg at h1
    have hphi3 : phi U 3 t = t := by
      unfold phi eta
      have hnot : ¬ (t < U / ((3 : ℕ) : ℝ)) := by norm_num; exact h1
      rw [if_neg hnot, mul_one]
    rw [hphi3]
    have hphi2_le : phi A 2 t ≤ t := by
      unfold phi eta
      by_cases hlt : t < A / ((2 : ℕ) : ℝ)
      · rw [if_pos hlt]
        have hjm2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [hjm2, one_mul]
        have hlt2 : t < A / 2 := by norm_num at hlt; exact hlt
        have hd : 0 < A - t := by linarith
        have hfrac : t / (A - t) ≤ 1 := (div_le_one hd).mpr (by linarith)
        nlinarith
      · rw [if_neg hlt, mul_one]
    nlinarith

/-- **Scalar tangent for `4c` potential (`phi_{U_0, 3}`, Eq. 20 core):**
For `r ≥ 2`, `s = (r^2 - 1)/2`, `U > 0`, `0 ≤ y ≤ 1`, `B = s*(1 - y) - U*(r - 1)^2/4`,
assuming `(s - 1)*(1 - y) ≤ U*(r - 1)^2/4` (i.e. `B ≤ 1 - y`), and `ℓ ≥ 0, k ≥ 0, t = 1 - y + k - ℓ ≥ 0`:
`B - s * ℓ ≤ phi U 3 t`. -/
lemma phi_j3_tangent {r U y l k : ℝ}
    (hr : 2 ≤ r) (hU : 0 < U) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hB_le : ((r ^ 2 - 1) / 2 - 1) * (1 - y) ≤ U * (r - 1) ^ 2 / 4)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (ht : 0 ≤ 1 - y + k - l) :
    let s := (r ^ 2 - 1) / 2
    let B := s * (1 - y) - U * (r - 1) ^ 2 / 4
    B - s * l ≤ phi U 3 (1 - y + k - l) := by
  intro s B
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith
  set t := 1 - y + k - l
  by_cases hlt : t < U / 3
  · have htan := phi_tangent_rational (J := U) (t := t) (r := r) (j := 3) hU (by omega) ht hlt
    have hjm : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [hjm] at htan
    have hdiff : (r ^ 2 - 1) / 2 * t - U * (r - 1) ^ 2 / (2 ^ 2) = B - s * l + s * k := by
      dsimp only [B, s, t]; ring
    have hsk : 0 ≤ s * k := mul_nonneg (by linarith) hk
    linarith
  · push_neg at hlt
    have hphi : phi U 3 t = t := by
      unfold phi eta
      have hnot : ¬ (t < U / ((3 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi]
    have hB1y : B ≤ 1 - y := by dsimp only [B, s]; linarith
    have hsl : 0 ≤ (s - 1) * l := mul_nonneg (by linarith) hl
    dsimp only [t]; linarith

/-- **Eq. (20) per-packing bound (unnormalized `4c` inverse swap for any packing `R`):**
For `r ≥ 2`, `s = (r^2 - 1)/2`, `U > 0` admissible for `j = 3`, `B = s*(1 - y) - U*(r - 1)^2/4 ≤ 1 - y`:
`(2*(1 - y) + B) * |Z_R| ≤ (4|D|/n - U*m - (4 - y - U)*|PG|) + s * (∑_{p ∈ PG} ellG p / n)
   + (4 - y - U - B) * (|PG| - |R|) + 2 * ∑_{g ∈ Z_R} min (|D_g|/n) (1 - y)`. -/
theorem inverse_swap_j3
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG R : Finset V} (hPG : IsPacking G PG) (hR : IsPacking G R)
    {U r : ℝ} (hU : 0 < U)
    (hU_adm : ∀ C : Finset W, U * (gamma H : ℝ) - (3 : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 2 ≤ r)
    (hB_le : ((r ^ 2 - 1) / 2 - 1) * (1 - (rho H : ℝ) / (gamma H : ℝ)) ≤ U * (r - 1) ^ 2 / 4) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let s : ℝ := (r ^ 2 - 1) / 2
    let B : ℝ := s * (1 - y) - U * (r - 1) ^ 2 / 4
    let WG := Finset.univ \ closedNbhdSet G PG
    let ZR := R ∩ WG
    (2 * (1 - y) + B) * (ZR.card : ℝ) ≤
      (4 * (D.card : ℝ) / n - U * (gamma G : ℝ) - (4 - y - U) * (PG.card : ℝ)) +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) +
      (4 - y - U - B) * ((PG.card : ℝ) - (R.card : ℝ)) +
      2 * ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) := by
  intro n y s B WG ZR
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hs0 : 0 ≤ s := by dsimp only [s]; nlinarith
  have hpot := packing_potential_j3 hD hn hR U hU hU_adm
  dsimp only at hpot
  have hpot_div :
      2 * (∑ g ∈ R, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g / n) +
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi U 3 (((layerG D g).card : ℝ) / n) ≤
      4 * (D.card : ℝ) / n - U * (gamma G : ℝ) - (4 - y - U) * (R.card : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hpot hn_pos.le
    rw [add_div, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div, mul_div_cancel_left₀ _ hn_ne] at hdiv
    have hrhs_eq : (4 * (D.card : ℝ) - U * (gamma G : ℝ) * n - (4 * n - (rho H : ℝ) - U * n) * (R.card : ℝ)) / n =
        4 * (D.card : ℝ) / n - U * (gamma G : ℝ) - (4 - y - U) * (R.card : ℝ) := by
      dsimp only [y]
      apply mul_right_cancel₀ hn_ne
      rw [div_mul_cancel₀ _ hn_ne]
      have h1 : 4 * (D.card : ℝ) / n * n = 4 * (D.card : ℝ) := div_mul_cancel₀ _ hn_ne
      have h2 : (rho H : ℝ) / n * n = (rho H : ℝ) := div_mul_cancel₀ _ hn_ne
      have h3 : (4 - (rho H : ℝ) / n - U) * (R.card : ℝ) * n =
          (4 * n - (rho H : ℝ) - U * n) * (R.card : ℝ) := by
        have : (4 - (rho H : ℝ) / n - U) * n = 4 * n - (rho H : ℝ) - U * n := by
          linarith [sub_mul (4 - (rho H : ℝ) / n) U n, sub_mul (4 : ℝ) ((rho H : ℝ) / n) n]
        calc (4 - (rho H : ℝ) / n - U) * (R.card : ℝ) * n
            = (4 - (rho H : ℝ) / n - U) * n * (R.card : ℝ) := by ring
          _ = (4 * n - (rho H : ℝ) - U * n) * (R.card : ℝ) := by rw [this]
      linarith [sub_mul (4 * (D.card : ℝ) / n - U * (gamma G : ℝ)) ((4 - (rho H : ℝ) / n - U) * (R.card : ℝ)) n,
        sub_mul (4 * (D.card : ℝ) / n) (U * (gamma G : ℝ)) n]
    rw [hrhs_eq] at hdiv
    exact hdiv
  have hZR_sub : ZR ⊆ R := inter_subset_left
  have hell_lb : (1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
      ∑ g ∈ R, ellG (G := G) (H := H) D g / n := by
    have h1 : ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n ≤ ∑ g ∈ R, ellG (G := G) (H := H) D g / n :=
      Finset.sum_le_sum_of_subset_of_nonneg hZR_sub fun g _ _ => div_nonneg (ellG_nonneg hD g) hn_pos.le
    have h2 : ∑ g ∈ ZR, ((1 - y) - min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
        ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n :=
      Finset.sum_le_sum fun g _ => ellG_ge_sub_tau hD hn g
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (ZR.card : ℝ)] at h2
    linarith
  have hkay_nn : 0 ≤ ∑ g ∈ R, kayG (G := G) (H := H) D g / n :=
    Finset.sum_nonneg fun g _ => div_nonneg (kayG_nonneg hD g) hn_pos.le
  let PG_out := PG \ closedNbhdSet G R
  have hPGout_sub : PG_out ⊆ Finset.univ \ closedNbhdSet G R :=
    Finset.sdiff_subset_sdiff (subset_univ PG) (subset_refl _)
  have hphi_lb :
      B * (PG_out.card : ℝ) - s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) ≤
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi U 3 (((layerG D g).card : ℝ) / n) := by
    have h1 : ∑ p ∈ PG_out, phi U 3 (((layerG D p).card : ℝ) / n) ≤
        ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi U 3 (((layerG D g).card : ℝ) / n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPGout_sub fun g _ _ =>
        phi_nonneg hU (by omega) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h2 : ∑ p ∈ PG_out, (B - s * (ellG (G := G) (H := H) D p / n)) ≤
        ∑ p ∈ PG_out, phi U 3 (((layerG D p).card : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro p _
      have hl : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
      have hk : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
      have ht_eq : ((layerG D p).card : ℝ) / n =
          1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        unfold ellG kayG; dsimp only [y]
        apply mul_right_cancel₀ hn_ne
        have ha : ((layerG D p).card : ℝ) / n * n = ((layerG D p).card : ℝ) := div_mul_cancel₀ _ hn_ne
        have hb : (rho H : ℝ) / n * n = (rho H : ℝ) := div_mul_cancel₀ _ hn_ne
        have hc : (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
            (2 * n - (rho H : ℝ))) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) - (2 * n - (rho H : ℝ)) :=
          div_mul_cancel₀ _ hn_ne
        have hd : (((sliceG D (closedNbhd G p)).card : ℝ) - n) / n * n =
            ((sliceG D (closedNbhd G p)).card : ℝ) - n := div_mul_cancel₀ _ hn_ne
        dsimp only [n] at *
        linarith [sub_mul (1 - (rho H : ℝ) / (gamma H : ℝ) +
            (((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) - (gamma H : ℝ)) / (gamma H : ℝ)) (gamma H : ℝ),
          add_mul (1 - (rho H : ℝ) / (gamma H : ℝ))
            ((((sliceG D (closedNbhd G p)).card : ℝ) + ((layerG D p).card : ℝ) -
              (2 * (gamma H : ℝ) - (rho H : ℝ))) / (gamma H : ℝ)) (gamma H : ℝ),
          sub_mul (1 : ℝ) ((rho H : ℝ) / (gamma H : ℝ)) (gamma H : ℝ)]
      have ht_nn : 0 ≤ 1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        rw [← ht_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have htan := phi_j3_tangent hr hU hy0 hy1 hB_le hl hk ht_nn
      rw [← ht_eq] at htan
      exact htan
    have hsum_sub : ∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n ≤
        ∑ p ∈ PG, ellG (G := G) (H := H) D p / n :=
      Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
        div_nonneg (ellG_nonneg hD p) hn_pos.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (PG_out.card : ℝ),
        ← Finset.mul_sum] at h2
    have hsmul : s * ∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n ≤
        s * ∑ p ∈ PG, ellG (G := G) (H := H) D p / n :=
      mul_le_mul_of_nonneg_left hsum_sub hs0
    linarith
  have hcard_eq : (PG_out.card : ℝ) = (PG.card : ℝ) - (R.card : ℝ) + (ZR.card : ℝ) := by
    have hnat := card_packing_outside_nbhd hPG hR
    have hreal : (PG_out.card : ℝ) + (R.card : ℝ) = (PG.card : ℝ) + (ZR.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hcard_eq] at hphi_lb
  linarith

end Blocks

end Vizing
