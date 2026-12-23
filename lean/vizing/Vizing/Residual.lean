module

public import Vizing.Admissible

@[expose] public section

/-!
# Layer 4c: Directional Costs, Matching Set `T_p`, and `c ≥ x + (1 - x) y₂` (Section 3, Eq. 10)

Formalizes the first half of Section 3 of `codex_round4.md`:
1. Maximal independent set `T'_p` in `W \ N[D_p]` and dominating set `T_p = D_p ∪ T'_p`.
2. Block-level surplus `a_p(h') - 1_{T_p}(h')` summed over `h' ∈ N[h]`, gaining `+1` whenever
   `N[p]` meets the missed set `U_h = V \ N[C_h]`.
3. `b₀(h)` nonnegative residual horizontal count and Eq. (10):
   `|P_G| + ∑_{h' ∈ N[h]} b₀(h') ≥ |C_h| + J_h + V_h ≥ γ(G)`.
4. Testing Eq. (10) against a maximum 2-packing on `H` to prove:
   `2 * |D| ≥ 2 * |P_G| * γ(H) + (γ(G) - |P_G|) * ρ₂(H)` (i.e. `c ≥ x + (1 - x) y₂`),
   which immediately certifies `J = U₀ = 3 - 2(c - x)/(1 - x)` is admissible for `j = 3`!
-/

namespace Vizing

open Finset

section Residual

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- An independent set in `H`. -/
def IsIndep (H : SimpleGraph W) (I : Finset W) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v

/-- Every finite subset `U ⊆ W` contains a maximal independent set `I ⊆ U` (which dominates `U`). -/
lemma exists_max_indep_subset (H : SimpleGraph W) [DecidableRel H.Adj] (U : Finset W) :
    ∃ I : Finset W, I ⊆ U ∧ IsIndep H I ∧ Covers H I U := by
  classical
  let indeps := U.powerset.filter (fun I => IsIndep H I)
  have hne : indeps.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨I, hImem, hImax⟩ := indeps.exists_max_image Finset.card hne
  have hIU : I ⊆ U := mem_powerset.mp (mem_filter.mp hImem).1
  have hIind : IsIndep H I := (mem_filter.mp hImem).2
  refine ⟨I, hIU, hIind, ?_⟩
  intro u huU
  by_cases huI : u ∈ I
  · exact mem_closedNbhdSet.mpr ⟨u, huI, self_mem_closedNbhd H u⟩
  · -- By maximality of I, insert u I is NOT independent, so u is adjacent to some v ∈ I!
    by_contra hnot
    have hind' : IsIndep H (insert u I) := by
      intro x hx y hy hadj
      rcases mem_insert.mp hx with rfl | hxI <;> rcases mem_insert.mp hy with rfl | hyI
      · exact H.loopless.irrefl _ hadj
      · exact hnot (mem_closedNbhdSet.mpr ⟨y, hyI, mem_closedNbhd.mpr (Or.inr hadj.symm)⟩)
      · exact hnot (mem_closedNbhdSet.mpr ⟨x, hxI, mem_closedNbhd.mpr (Or.inr hadj)⟩)
      · exact hIind x hxI y hyI hadj
    have hmem' : insert u I ∈ indeps :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset huU hIU), hind'⟩
    have hle := hImax (insert u I) hmem'
    rw [Finset.card_insert_of_notMem huI] at hle
    omega

/-- Slice of `D` at horizontal coordinate `h`: `layerH D h = {g ∈ V | (g, h) ∈ D}`. -/
def layerH (D : Finset (V × W)) (h : W) : Finset V :=
  (D.filter (fun p => p.2 = h)).image Prod.fst

lemma card_layerH (D : Finset (V × W)) (h : W) :
    (layerH D h).card = (D.filter (fun p => p.2 = h)).card := by
  unfold layerH
  rw [Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.mem_coe, mem_filter] at hp₁ hp₂
  exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)

lemma sum_card_layerH (D : Finset (V × W)) :
    ∑ h : W, (layerH D h).card = D.card := by
  simp_rw [card_layerH]
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D) (t := Finset.univ)
    (fun p _ => mem_univ p.2)
  exact h.symm

/-- Number of points of `D` in the closed-neighborhood block `N[p] × {h}`. -/
def blockCount (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (V × W)) (p : V) (h : W) : ℕ :=
  (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 = h)).card

/-- For each `p ∈ V`, choose `T'_p` maximal independent in `W \ N_H[layerG D p]` and set `T_p = layerG D p ∪ T'_p`. -/
lemma exists_matching_T_set
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (p : V) :
    ∃ T_p : Finset W,
      IsDomSet H T_p ∧
      (∀ h ∈ T_p, 1 ≤ blockCount G D p h) ∧
      (∀ h : W,
        let C := layerH D h
        let U := Finset.univ \ closedNbhdSet G C
        (∃ g ∈ closedNbhd G p, g ∈ U) →
        blockCount G D p h ≤
          ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T_p then 1 else 0)) := by
  classical
  let Dp := layerG D p
  obtain ⟨T', hT'sub, hT'ind, hT'cov⟩ := exists_max_indep_subset H (Finset.univ \ closedNbhdSet H Dp)
  let Tp := Dp ∪ T'
  have hTp_dom : IsDomSet H Tp := by
    intro w _
    by_cases hw : w ∈ closedNbhdSet H Dp
    · rcases mem_closedNbhdSet.mp hw with ⟨d, hd, hwd⟩
      exact mem_closedNbhdSet.mpr ⟨d, mem_union_left T' hd, hwd⟩
    · rcases mem_closedNbhdSet.mp (hT'cov (mem_sdiff.mpr ⟨mem_univ w, hw⟩)) with ⟨t, ht, hwt⟩
      exact mem_closedNbhdSet.mpr ⟨t, mem_union_right Dp ht, hwt⟩
  have hTp_pos : ∀ h ∈ Tp, 1 ≤ blockCount G D p h := by
    intro h hh
    unfold blockCount
    rcases mem_union.mp hh with hDp | hT'
    · rcases mem_image.mp hDp with ⟨q, hq, rfl⟩
      have hqD : q ∈ D := (mem_filter.mp hq).1
      have hq1 : q.1 = p := (mem_filter.mp hq).2
      exact Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨hqD, hq1 ▸ self_mem_closedNbhd G p, rfl⟩⟩
    · have hnotN : h ∉ closedNbhdSet H Dp := (mem_sdiff.mp (hT'sub hT')).2
      rcases box_dom_dichotomy hD p h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · exact Finset.card_pos.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, hg', rfl⟩⟩
      · exfalso
        apply hnotN
        have hh'Dp : h' ∈ Dp := mem_image.mpr ⟨(p, h'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        exact mem_closedNbhdSet.mpr ⟨h', hh'Dp, mem_closedNbhd_comm.mp hh'⟩
  refine ⟨Tp, hTp_dom, hTp_pos, ?_⟩
  intro h C U ⟨g, hgp, hgU⟩
  by_cases hhTp : h ∈ Tp
  · -- Since g ∈ N[p] and g ∉ N[C], p ∉ C, so (p, h) ∉ D, hence h ∉ Dp and h ∈ T'!
    have hpNotC : p ∉ C := by
      intro hpC
      exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨p, hpC, hgp⟩)
    have hhNotDp : h ∉ Dp := by
      intro hhDp
      rcases mem_image.mp hhDp with ⟨q, hq, hq2⟩
      have hqD : q ∈ D := (mem_filter.mp hq).1
      have hq1 : q.1 = p := (mem_filter.mp hq).2
      apply hpNotC
      exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqD, hq2⟩, hq1⟩
    have hhT' : h ∈ T' := by
      rcases mem_union.mp hhTp with h1 | h2
      · exact absurd h1 hhNotDp
      · exact h2
    -- Since g ∈ U = univ \ N[C], (g, h) must be dominated vertically by some (g, h') ∈ D with h' ∈ N(h)!
    have hvert : ∃ h' : W, h' ≠ h ∧ h' ∈ closedNbhd H h ∧ (g, h') ∈ D := by
      rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · exfalso
        have hg'C : g' ∈ C := mem_image.mpr ⟨(g', h), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨g', hg'C, mem_closedNbhd_comm.mp hg'⟩)
      · have hne : h' ≠ h := by
          intro heq; subst heq
          have hgC : g ∈ C := mem_image.mpr ⟨(g, h'), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          exact (mem_sdiff.mp hgU).2 (mem_closedNbhdSet.mpr ⟨g, hgC, self_mem_closedNbhd G g⟩)
        exact ⟨h', hne, hh', hmem⟩
    obtain ⟨h', hh'ne, hh'N, hgh'D⟩ := hvert
    have hadj : H.Adj h h' := by
      rcases mem_closedNbhd.mp hh'N with rfl | hadj
      · exact absurd rfl hh'ne
      · exact hadj
    -- Show h' ∉ Tp!
    have hh'NotTp : h' ∉ Tp := by
      intro hh'Tp
      rcases mem_union.mp hh'Tp with h1 | h2
      · exact (mem_sdiff.mp (hT'sub hhT')).2
          (mem_closedNbhdSet.mpr ⟨h', h1, mem_closedNbhd.mpr (Or.inr hadj.symm)⟩)
      · exact hT'ind h hhT' h' h2 hadj
    have hbh'_pos : 1 ≤ blockCount G D p h' :=
      Finset.card_pos.mpr ⟨(g, h'), mem_filter.mpr ⟨hgh'D, hgp, rfl⟩⟩
    have hbh_pos : 1 ≤ blockCount G D p h := hTp_pos h hhTp
    -- Sum over {h, h'} ⊆ closedNbhd H h gives (blockCount p h - 1) + blockCount p h' ≥ blockCount p h!
    have hsub : ({h, h'} : Finset W) ⊆ closedNbhd H h := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact self_mem_closedNbhd H x
      · exact hh'N
    have hsum_le : ∑ x ∈ ({h, h'} : Finset W), (blockCount G D p x - if x ∈ Tp then 1 else 0) ≤
        ∑ x ∈ closedNbhd H h, (blockCount G D p x - if x ∈ Tp then 1 else 0) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hh'ne.symm, if_pos hhTp, if_neg hh'NotTp] at hsum_le
    omega
  · -- h ∉ Tp: the single term h ∈ closedNbhd H h already gives blockCount G D p h!
    have h1 : blockCount G D p h - (if h ∈ Tp then 1 else 0) ≤
        ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ Tp then 1 else 0) :=
      Finset.single_le_sum (f := fun x => blockCount G D p x - if x ∈ Tp then 1 else 0)
        (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd H h)
    rw [if_neg hhTp] at h1
    omega

/-- **Eq. (10) & 2-Packing Bound (`c ≥ x + (1 - x) y₂`):**
For any packing `P_G` in `G` and dominating set `D` of `G □ H`,
`2 * |D| ≥ 2 * |P_G| * γ(H) + (γ(G) - |P_G|) * ρ₂(H)`. -/
theorem two_packing_dom_bound
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} (hPG : IsPacking G PG) :
    2 * PG.card * gamma H + (gamma G - PG.card) * rho2 H ≤ 2 * D.card := by
  classical
  -- Choose T_p for every p ∈ PG via exists_matching_T_set.
  have hT_ex : ∀ p : V, ∃ T_p : Finset W,
      IsDomSet H T_p ∧
      (∀ h ∈ T_p, 1 ≤ blockCount G D p h) ∧
      (∀ h : W,
        let C := layerH D h
        let U := Finset.univ \ closedNbhdSet G C
        (∃ g ∈ closedNbhd G p, g ∈ U) →
        blockCount G D p h ≤
          ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T_p then 1 else 0)) :=
    fun p => exists_matching_T_set hD p
  let T (p : V) : Finset W := Classical.choose (hT_ex p)
  have hT_dom : ∀ p, IsDomSet H (T p) := fun p => (Classical.choose_spec (hT_ex p)).1
  have hT_pos : ∀ p h, h ∈ T p → 1 ≤ blockCount G D p h := fun p => (Classical.choose_spec (hT_ex p)).2.1
  have hT_gain : ∀ p h,
      (∃ g ∈ closedNbhd G p, g ∈ Finset.univ \ closedNbhdSet G (layerH D h)) →
      blockCount G D p h ≤
        ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T p then 1 else 0) :=
    fun p => (Classical.choose_spec (hT_ex p)).2.2
  -- Define residual count b₀(h) = |layerH D h| - ∑_{p ∈ PG} 1_{T p}(h).
  let WG := Finset.univ \ closedNbhdSet G PG
  let wCount (h : W) : ℕ := (D.filter (fun q => q.1 ∈ WG ∧ q.2 = h)).card
  -- For every h, |layerH D h| = ∑_{p ∈ PG} blockCount p h + wCount h (by disjointness of N[p]).
  have hlayer_decomp : ∀ h : W,
      (layerH D h).card = (∑ p ∈ PG, blockCount G D p h) + wCount h := by
    intro h
    rw [card_layerH]
    have hdisj_p : Set.PairwiseDisjoint (PG : Set V)
        (fun p => D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 = h)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      exact Finset.disjoint_left.mp (hPG p₁ hp₁ p₂ hp₂ hne)
        (mem_filter.mp hq1).2.1 (mem_filter.mp hq2).2.1
    have hbi : ∑ p ∈ PG, blockCount G D p h =
        (PG.biUnion (fun p => D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 = h))).card :=
      (Finset.card_biUnion hdisj_p).symm
    have hdisj_w : Disjoint
        (PG.biUnion (fun p => D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 = h)))
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 = h)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases mem_biUnion.mp hq1 with ⟨p, hpPG, hqp⟩
      have h1 : q.1 ∈ closedNbhdSet G PG := mem_closedNbhdSet.mpr ⟨p, hpPG, (mem_filter.mp hqp).2.1⟩
      exact (mem_sdiff.mp (mem_filter.mp hq2).2.1).2 h1
    rw [hbi, ← Finset.card_union_of_disjoint hdisj_w]
    congr 1; ext q
    simp only [WG, mem_union, mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and, mem_closedNbhdSet]
    constructor
    · intro ⟨hqD, hq2⟩
      by_cases hN : ∃ p ∈ PG, q.1 ∈ closedNbhd G p
      · rcases hN with ⟨p, hpPG, hqp⟩; exact Or.inl ⟨p, hpPG, hqD, hqp, hq2⟩
      · exact Or.inr ⟨hqD, hN, hq2⟩
    · rintro (⟨p, _, hqD, _, hq2⟩ | ⟨hqD, _, hq2⟩) <;> exact ⟨hqD, hq2⟩
  -- Define b₀(h) explicitly as a sum of nonnegative terms!
  let b0 (h : W) : ℕ :=
    (∑ p ∈ PG, (blockCount G D p h - if h ∈ T p then 1 else 0)) + wCount h
  -- Note: ∑_{h ∈ W} b₀(h) + ∑_{p ∈ PG} |T p| = |D|!
  have hb0_sum : (∑ h : W, b0 h) + ∑ p ∈ PG, (T p).card = D.card := by
    have hpt : ∀ h : W, b0 h + (∑ p ∈ PG, if h ∈ T p then 1 else 0) = (layerH D h).card := by
      intro h
      rw [hlayer_decomp h]
      have hsub : ∀ p ∈ PG, (blockCount G D p h - if h ∈ T p then 1 else 0) +
          (if h ∈ T p then 1 else 0) = blockCount G D p h := by
        intro p _
        by_cases hh : h ∈ T p
        · rw [if_pos hh]; have := hT_pos p h hh; omega
        · rw [if_neg hh]; omega
      have hsum_eq : (∑ p ∈ PG, (blockCount G D p h - if h ∈ T p then 1 else 0)) +
          (∑ p ∈ PG, if h ∈ T p then 1 else 0) = ∑ p ∈ PG, blockCount G D p h := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsub
      dsimp only [b0]
      omega
    have htot : (∑ h : W, b0 h) + ∑ h : W, ∑ p ∈ PG, (if h ∈ T p then 1 else 0) =
        ∑ h : W, (layerH D h).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => hpt h
    rw [sum_card_layerH] at htot
    have hswap : (∑ h : W, ∑ p ∈ PG, (if h ∈ T p then 1 else 0)) = ∑ p ∈ PG, (T p).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext h; simp
    omega
  -- Key Eq. (10) lower bound: for EVERY h ∈ W, gamma G ≤ PG.card + ∑_{h' ∈ N[h]} b₀(h')!
  have heq10 : ∀ h : W, gamma G ≤ PG.card + ∑ h' ∈ closedNbhd H h, b0 h' := by
    intro h
    set C := layerH D h
    set U := Finset.univ \ closedNbhdSet G C
    let PG_hit := PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∈ U)
    let V_h := (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card
    -- Step 1: gamma G ≤ C.card + PG_hit.card + (U ∩ WG).card, and (U ∩ WG).card ≤ V_h!
    have hdom_G : IsDomSet G (C ∪ PG_hit ∪ (U ∩ WG)) := by
      intro g _
      by_cases hgC : g ∈ closedNbhdSet G C
      · rcases mem_closedNbhdSet.mp hgC with ⟨c, hc, hgc⟩
        exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ (mem_union_left _ hc), hgc⟩
      · have hgU : g ∈ U := mem_sdiff.mpr ⟨mem_univ g, hgC⟩
        by_cases hgPG : g ∈ closedNbhdSet G PG
        · rcases mem_closedNbhdSet.mp hgPG with ⟨p, hpPG, hgp⟩
          have hpHit : p ∈ PG_hit := mem_filter.mpr ⟨hpPG, g, hgp, hgU⟩
          exact mem_closedNbhdSet.mpr ⟨p, mem_union_left _ (mem_union_right _ hpHit), hgp⟩
        · have hgWG : g ∈ WG := mem_sdiff.mpr ⟨mem_univ g, hgPG⟩
          exact mem_closedNbhdSet.mpr ⟨g, mem_union_right _ (mem_inter.mpr ⟨hgU, hgWG⟩),
            self_mem_closedNbhd G g⟩
    have hgam_le : gamma G ≤ C.card + PG_hit.card + (U ∩ WG).card := by
      calc gamma G ≤ (C ∪ PG_hit ∪ (U ∩ WG)).card := gammaSet_le_card hdom_G
        _ ≤ (C ∪ PG_hit).card + (U ∩ WG).card := card_union_le _ _
        _ ≤ C.card + PG_hit.card + (U ∩ WG).card := Nat.add_le_add_right (card_union_le _ _) _
    -- Every g ∈ U ∩ WG has a vertical dominator (g, h') ∈ D with h' ∈ N[h] and h' ≠ h!
    have hUWG_le : (U ∩ WG).card ≤ ∑ h' ∈ closedNbhd H h, wCount h' - wCount h := by
      have hsub_inj : U ∩ WG ⊆ (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).image Prod.fst := by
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
      have hcard_V : (U ∩ WG).card ≤ V_h := (Finset.card_le_card hsub_inj).trans Finset.card_image_le
      have hV_eq : V_h + wCount h = ∑ h' ∈ closedNbhd H h, wCount h' := by
        have hsum_w : ∑ h' ∈ closedNbhd H h, wCount h' =
            (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h)).card := by
          have hdisj : Set.PairwiseDisjoint (closedNbhd H h : Set W)
              (fun h' => D.filter (fun q => q.1 ∈ WG ∧ q.2 = h')) := by
            intro x _ y _ hne; rw [Function.onFun, Finset.disjoint_left]
            intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
          rw [← Finset.card_biUnion hdisj]
          congr 1; ext q; simp only [mem_biUnion, mem_filter]
          constructor
          · rintro ⟨h', hh', hqD, hqWG, rfl⟩; exact ⟨hqD, hqWG, hh'⟩
          · rintro ⟨hqD, hqWG, hq2⟩; exact ⟨q.2, hq2, hqD, hqWG, rfl⟩
        rw [hsum_w]
        have hdisj : Disjoint (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h))
            (D.filter (fun q => q.1 ∈ WG ∧ q.2 = h)) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (mem_filter.mp h1).2.2.2 (mem_filter.mp h2).2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext q; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hqD, hqWG, hqN, _⟩ | ⟨hqD, hqWG, rfl⟩)
          · exact ⟨hqD, hqWG, hqN⟩
          · exact ⟨hqD, hqWG, self_mem_closedNbhd H q.2⟩
        · rintro ⟨hqD, hqWG, hqN⟩
          by_cases hq2 : q.2 = h
          · exact Or.inr ⟨hqD, hqWG, hq2⟩
          · exact Or.inl ⟨hqD, hqWG, hqN, hq2⟩
      omega
    -- Step 2: Bound C.card + PG_hit.card + (U ∩ WG).card ≤ PG.card + ∑_{h' ∈ N[h]} b₀(h')!
    have hblock_all : ∀ p ∈ PG,
        blockCount G D p h + (if p ∈ PG_hit then 1 else 0) ≤
        1 + ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T p then 1 else 0) := by
      intro p hpPG
      by_cases hhit : p ∈ PG_hit
      · rw [if_pos hhit]
        have hg := hT_gain p h (mem_filter.mp hhit).2
        omega
      · rw [if_neg hhit]
        have h1 : blockCount G D p h - (if h ∈ T p then 1 else 0) ≤
            ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T p then 1 else 0) :=
          Finset.single_le_sum (f := fun x => blockCount G D p x - if x ∈ T p then 1 else 0)
            (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd H h)
        by_cases hh : h ∈ T p
        · rw [if_pos hh] at h1; omega
        · rw [if_neg hh] at h1; omega
    have hsum_PG := Finset.sum_le_sum hblock_all
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_PG
    have hhit_card : (∑ p ∈ PG, if p ∈ PG_hit then 1 else 0) = PG_hit.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext p; simp [PG_hit]
    rw [hhit_card] at hsum_PG
    have hsum_b0 : ∑ h' ∈ closedNbhd H h, b0 h' =
        (∑ p ∈ PG, ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T p then 1 else 0)) +
        ∑ h' ∈ closedNbhd H h, wCount h' := by
      simp only [b0, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_comm
    have hC_eq : C.card = (∑ p ∈ PG, blockCount G D p h) + wCount h := hlayer_decomp h
    have h_w_le : wCount h ≤ ∑ h' ∈ closedNbhd H h, wCount h' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd H h)
    omega
  -- Now test heq10 against any 2-packing w on H!
  have hrho2_bound : ∀ k ∈ { k : ℕ | ∃ w : W → ℕ, IsTwoPackingOn H Finset.univ w ∧ ∑ h ∈ Finset.univ, w h = k },
      2 * PG.card * gamma H + (gamma G - PG.card) * k ≤ 2 * D.card := by
    rintro k ⟨w, ⟨hw, _⟩, rfl⟩
    -- Multiply heq10(h) by w(h) and sum over h ∈ W!
    have hmul : ∑ h : W, w h * (gamma G - PG.card) ≤ ∑ h : W, w h * (∑ h' ∈ closedNbhd H h, b0 h') := by
      apply Finset.sum_le_sum
      intro h _
      have := heq10 h
      exact Nat.mul_le_mul_left (w h) (by omega)
    rw [← Finset.sum_mul] at hmul
    -- Swap sums on RHS: ∑_h w h * ∑_{h' ∈ N[h]} b0 h' = ∑_{h'} b0 h' * ∑_{h ∈ N[h']} w h ≤ 2 * ∑_{h'} b0 h'!
    have hrhs_swap : (∑ h : W, w h * (∑ h' ∈ closedNbhd H h, b0 h')) =
        ∑ h' : W, b0 h' * (∑ h ∈ closedNbhd H h', w h) := by
      calc ∑ h : W, w h * (∑ h' ∈ closedNbhd H h, b0 h')
          = ∑ h : W, ∑ h' ∈ closedNbhd H h, w h * b0 h' := by
              congr 1; ext h; rw [Finset.mul_sum]
        _ = ∑ h : W, ∑ h' : W, if h' ∈ closedNbhd H h then w h * b0 h' else 0 := by
              congr 1; ext h; rw [← Finset.sum_filter]; congr 1; ext h'; simp
        _ = ∑ h' : W, ∑ h : W, if h' ∈ closedNbhd H h then w h * b0 h' else 0 := Finset.sum_comm
        _ = ∑ h' : W, ∑ h ∈ closedNbhd H h', b0 h' * w h := by
              congr 1; ext h'
              have h1 : ∀ h : W, (if h' ∈ closedNbhd H h then w h * b0 h' else 0) =
                  (if h ∈ closedNbhd H h' then b0 h' * w h else 0) := by
                intro h
                by_cases hmem : h' ∈ closedNbhd H h
                · rw [if_pos hmem, if_pos (mem_closedNbhd_comm.mp hmem), mul_comm]
                · rw [if_neg hmem, if_neg (fun h' => hmem (mem_closedNbhd_comm.mp h'))]
              simp_rw [h1, ← Finset.sum_filter]
              congr 1; ext h; simp
        _ = ∑ h' : W, b0 h' * (∑ h ∈ closedNbhd H h', w h) := by
              congr 1; ext h'; rw [Finset.mul_sum]
    have hrhs_le : ∑ h' : W, b0 h' * (∑ h ∈ closedNbhd H h', w h) ≤ 2 * ∑ h' : W, b0 h' := by
      calc ∑ h' : W, b0 h' * (∑ h ∈ closedNbhd H h', w h)
          ≤ ∑ h' : W, b0 h' * 2 := Finset.sum_le_sum fun h' _ => Nat.mul_le_mul_left _ (hw h')
        _ = 2 * ∑ h' : W, b0 h' := by rw [← Finset.sum_mul, mul_comm]
    have hT_card_lb : PG.card * gamma H ≤ ∑ p ∈ PG, (T p).card := by
      calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
        _ ≤ ∑ p ∈ PG, (T p).card := Finset.sum_le_sum fun p _ => gammaSet_le_card (hT_dom p)
    have hcomm : (gamma G - PG.card) * ∑ h : W, w h = (∑ h : W, w h) * (gamma G - PG.card) := mul_comm _ _
    have hassoc : 2 * PG.card * gamma H = 2 * (PG.card * gamma H) := mul_assoc 2 PG.card (gamma H)
    omega
  -- Take sSup over k using rho2 = sSup {k | ...}!
  by_cases hgp : gamma G ≤ PG.card
  · have hsub0 : gamma G - PG.card = 0 := Nat.sub_eq_zero_of_le hgp
    rw [hsub0, zero_mul, add_zero]
    have hT_card_lb : PG.card * gamma H ≤ ∑ p ∈ PG, (T p).card := by
      calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
        _ ≤ ∑ p ∈ PG, (T p).card := Finset.sum_le_sum fun p _ => gammaSet_le_card (hT_dom p)
    have hassoc : 2 * PG.card * gamma H = 2 * (PG.card * gamma H) := mul_assoc 2 PG.card (gamma H)
    omega
  · -- When gamma G - PG.card > 0, use existence of a maximizing 2-packing via csSup_mem on finite Nat set?
    -- Even simpler: {k | ...} is a nonempty bounded set of ℕ, so its sSup IS an element of the set!
    let S2 := { k : ℕ | ∃ w : W → ℕ, IsTwoPackingOn H Finset.univ w ∧ ∑ h ∈ Finset.univ, w h = k }
    have hne : S2.Nonempty := ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
    have hmem : rho2 H ∈ S2 := Nat.sSup_mem hne (rho2Set_bddAbove H Finset.univ)
    exact hrho2_bound (rho2 H) hmem

end Residual

end Vizing
