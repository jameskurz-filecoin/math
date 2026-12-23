module

public import Vizing.Round9Mass

@[expose] public section
/-! The compact certificate needs the capped number of misses in every original block.
The peeling construction clears a block as soon as it contains two misses. -/
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]


def capped (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : V) :=
  min 2 (((univ \ closedNbhdSet G C) ∩ closedNbhd G p).card)

def Cleared (G : SimpleGraph V) [DecidableRel G.Adj] (P C R : Finset V) : Prop :=
  (2 * gamma G ≤ 2*C.card + R.card +
    ((univ \ closedNbhdSet G C) ∩ (univ \ closedNbhdSet G P)).card +
    ∑ p ∈ P, capped G C p) ∧
  ∀ p ∈ P, p ∈ R → capped G C p ≤ 1

lemma extract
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
      (R_h ∩ WG).card ≤ V_h ∧ Cleared G PG C R_h := by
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
  -- (with at most 1 vertex per such p), so |U₁ \ WG| + |PG_ge2| ≤ |PG_hit| = J_h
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
  -- Now peel pairs from U₁ using pair_peel_packing
  obtain ⟨R_h, M, jMix, jW, hRU1, hRpack, hcov, hMcard, htot, hmix, hW⟩ :=
    pair_peel_packing G WG U₁
  have hRU : R_h ⊆ U := hRU1.trans (sdiff_subset)
  -- C ∪ PG_ge2 ∪ M ∪ R_h dominates G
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
  have hlimited : 2 * PG_ge2.card + (U₁ \ WG).card ≤ ∑ p ∈ PG, capped G C p := by
    let small := PG \ PG_ge2
    have hsub : U₁ \ WG ⊆ small.biUnion (fun p => U ∩ closedNbhd G p) := by
      intro g hg
      obtain ⟨hg, hn⟩ := mem_sdiff.mp hg
      obtain ⟨hu, hge⟩ := mem_sdiff.mp hg
      have hn' : g ∈ closedNbhdSet G PG := by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      obtain ⟨p,hp,hgp⟩ := mem_closedNbhdSet.mp hn'
      exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun hx =>
        hge (mem_closedNbhdSet.mpr ⟨p,hx,hgp⟩)⟩,mem_inter.mpr ⟨hu,hgp⟩⟩
    have hle := (card_le_card hsub).trans card_biUnion_le
    have he : ∑ p ∈ small, capped G C p = ∑ p ∈ small, (U ∩ closedNbhd G p).card := by
      apply sum_congr rfl
      intro p hp
      have hn : ¬ 2 ≤ (U ∩ closedNbhd G p).card :=
        fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
      exact min_eq_right (by change (U ∩ closedNbhd G p).card ≤ 2; omega)
    have hb : ∑ p ∈ PG_ge2, capped G C p = 2 * PG_ge2.card := by
      calc
        _ = ∑ _p ∈ PG_ge2, 2 := sum_congr rfl fun p hp => min_eq_left (mem_filter.mp hp).2
        _ = _ := by simp [mul_comm]
    rw [← sum_sdiff (show PG_ge2 ⊆ PG from filter_subset _ _), hb, he]
    omega
  have hu := card_sdiff_add_card_inter U₁ WG
  refine ⟨R_h, hRU, hRpack, by omega, by omega, by omega, ?_, ?_⟩
  · change 2 * gamma G ≤ 2*C.card + R_h.card + (U ∩ WG).card + ∑ p ∈ PG, capped G C p
    omega
  · intro p hp hr
    have hn : ¬ 2 ≤ (U ∩ closedNbhd G p).card := fun h =>
      (mem_sdiff.mp (hRU1 hr)).2 (mem_closedNbhdSet.mpr
        ⟨p,mem_filter.mpr ⟨hp,h⟩,self_mem_closedNbhd G p⟩)
    exact le_trans (min_le_right _ _) (show (U ∩ closedNbhd G p).card ≤ 1 by omega)

end Vizing.Round9
