module

public import Vizing.Round13
public import Vizing.Round11
public import Vizing.Residual

@[expose] public section

/-! # Coupled reception on classes of factors

`CFair` is a weighted coupled reception criterion with activity transfers. The two inequalities
`paired` and `reserved` move in opposite directions as the packing number of the first factor
varies. Their combination handles factors of bounded degree and claw-free factors. -/
namespace Vizing.Coupled
open Finset
set_option maxHeartbeats 2000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Fintype V] [Fintype W] in
lemma mem_layer {D : Finset (V × W)} {g : V} {h : W} : h ∈ layerG D g ↔ (g, h) ∈ D := by
  simp [layerG]

lemma total (D : Finset (V × W)) : ∑ g, (layerG D g).card = D.card := by
  rw [sum_card_layerG]; simp [sliceG]

/-- A label missed by a row lies in an adjacent row. -/
lemma missed {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) {g : V} {h : W}
    (hh : h ∉ closedNbhdSet H (layerG D g)) : ∃ u, G.Adj g u ∧ h ∈ layerG D u := by
  rcases box_dom_dichotomy hd g h with ⟨u,hu,m⟩ | ⟨y,hy,m⟩
  · rcases mem_closedNbhd.mp hu with rfl | e
    · exact (hh (subset_closedNbhdSet H _ (mem_layer.mpr m))).elim
    exact ⟨u,e,mem_layer.mpr m⟩
  exact (hh (mem_closedNbhdSet.mpr ⟨y,mem_layer.mpr m,mem_closedNbhd_comm.mp hy⟩)).elim

/-! ## Weighted coupled reception with transfers -/
section Transfer
variable {ι : Type*} [Fintype ι]

/-- A row of type `T` is active for the target `S` if it meets or dominates it, or carries a label in `K`. -/
def Act (H : SimpleGraph W) [DecidableRel H.Adj] (S K T : Finset W) : Prop :=
  (T ∩ S).Nonempty ∨ S ⊆ closedNbhdSet H T ∨ (T ∩ K).Nonempty

/-- A row pays twice if it meets `S`, or if none of its missed labels forces an active neighbor. -/
def Twice (H : SimpleGraph W) [DecidableRel H.Adj] (S K T : Finset W) : Prop :=
  (T ∩ S).Nonempty ∨ (S ⊆ closedNbhdSet H T ∧
    ∀ h ∈ univ \ closedNbhdSet H T, h ∉ K ∧ ¬ S ⊆ closedNbhd H h)

instance (S K T : Finset W) : Decidable (Act H S K T) := by unfold Act; infer_instance
instance (S K T : Finset W) : Decidable (Twice H S K T) := by unfold Twice; infer_instance

def CFair (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) (S K : ι → Finset W) (w : ι → ℕ) : Prop :=
  ∀ T : Finset W, ∑ i, ((if Act H (S i) (K i) T then w i else 0) +
    (if Twice H (S i) (K i) T then w i else 0)) ≤ 2 * k * T.card

/-- The two covers for one target. -/
lemma two_covers {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (S K : Finset W) :
    2 * gamma G ≤ (univ.filter fun g => Act H S K (layerG D g)).card +
      (univ.filter fun g => Twice H S K (layerG D g)).card := by
  have hit {g : V} {s : W} (hs : s ∈ S) (hn : s ∉ closedNbhdSet H (layerG D g)) :
      ∃ u, G.Adj g u ∧ (layerG D u ∩ S).Nonempty := by
    obtain ⟨u,e,m⟩ := missed hd hn
    exact ⟨u,e,s,mem_inter.mpr ⟨m,hs⟩⟩
  apply Round13.half
  · intro g hg
    rcases (mem_filter.mp hg).2 with h | h
    · exact mem_filter.mpr ⟨mem_univ _,.inl h⟩
    · exact mem_filter.mpr ⟨mem_univ _,.inr (.inl h.1)⟩
  · intro g hg
    have hs : ¬ S ⊆ closedNbhdSet H (layerG D g) := fun h =>
      hg (mem_filter.mpr ⟨mem_univ _,.inr (.inl h)⟩)
    obtain ⟨s,hs,hn⟩ := not_subset.mp hs
    obtain ⟨u,e,m⟩ := hit hs hn
    exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,.inl m⟩,mem_closedNbhd.mpr (.inr e.symm)⟩
  · intro g _ hc
    have hc' : ¬ Twice H S K (layerG D g) := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_cases hs : S ⊆ closedNbhdSet H (layerG D g)
    · unfold Twice at hc'
      push Not at hc'
      obtain ⟨h,hh,hk⟩ := hc'.2 hs
      obtain ⟨u,e,m⟩ := missed hd (mem_sdiff.mp hh).2
      refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
      by_cases k : h ∈ K
      · exact .inr (.inr ⟨h,mem_inter.mpr ⟨m,k⟩⟩)
      · exact .inr (.inl fun s hs => mem_closedNbhdSet.mpr ⟨h,m,hk k hs⟩)
    obtain ⟨s,hs,hn⟩ := not_subset.mp hs
    obtain ⟨u,e,m⟩ := hit hs hn
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,.inl m⟩,e⟩

theorem cfair_bound (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj]
    {k : ℕ} {S K : ι → Finset W} {w : ι → ℕ} (hf : CFair H k S K w) :
    gamma G * ∑ i, w i ≤ k * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  change _ ≤ k * gammaSet _ _
  rw [← he]
  have a : ∑ i, 2 * gamma G * w i ≤ ∑ g, ∑ i,
      ((if Act H (S i) (K i) (layerG D g) then w i else 0) +
        (if Twice H (S i) (K i) (layerG D g) then w i else 0)) := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (two_covers hd (S i) (K i))).trans_eq ?_
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, add_mul]
  have b := a.trans (sum_le_sum fun g _ => hf (layerG D g))
  rw [← mul_sum, ← mul_sum, total] at b
  nlinarith
end Transfer

/-! ## Two inequalities for a set of labels -/

/-- Pair the rows that share a neighbor. What remains is a packing. -/
theorem paired {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (I : Finset W) :
    2 * gamma G * I.card ≤ ∑ g, ((closedNbhdSet H (layerG D g) ∩ I).card + (layerG D g ∩ I).card)
      + I.card * rho G := by
  have line (s : W) : 2 * gamma G ≤ (univ.filter fun g => s ∈ closedNbhdSet H (layerG D g)).card +
      (univ.filter fun g => s ∈ layerG D g).card + rho G := by
    let A := univ.filter fun g => s ∈ closedNbhdSet H (layerG D g)
    let B := univ.filter fun g => s ∈ layerG D g
    have sub : B ⊆ A := fun g hg => mem_filter.mpr ⟨mem_univ _,
      subset_closedNbhdSet H _ (mem_filter.mp hg).2⟩
    obtain ⟨S,hs,he⟩ := exists_min_cover G (A \ B)
    have c : IsDomSet G (B ∪ S) := by
      intro g _
      by_cases ha : g ∈ A
      · by_cases hb : g ∈ B
        · exact subset_closedNbhdSet G _ (mem_union_left _ hb)
        obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (hs (mem_sdiff.mpr ⟨ha,hb⟩))
        exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,h⟩
      obtain ⟨u,e,m⟩ := missed hd (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩),
        mem_closedNbhd.mpr (.inr e.symm)⟩
    have h1 : gamma G ≤ B.card + S.card := (gammaSet_le_card c).trans (card_union_le _ _)
    have h2 := two_mul_gammaSet_le G (A \ B)
    have h3 : rhoSet G (A \ B) ≤ rho G := by
      obtain ⟨P,_,hp,hc⟩ := exists_max_packing G (A \ B)
      rw [← hc]; exact card_le_rhoSet (subset_univ P) hp
    have h4 := card_sdiff_add_card_eq_card sub
    change 2 * gamma G ≤ A.card + B.card + rho G
    omega
  have swap (L : V → Finset W) :
      ∑ s ∈ I, (univ.filter fun g => s ∈ L g).card = ∑ g, (L g ∩ I).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
  have b := sum_le_sum fun s (_ : s ∈ I) => line s
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,swap,swap,sum_const,smul_eq_mul] at b
  rw [sum_add_distrib]
  linarith

/-- Reserve a dominating set of labels in each packed block. The remaining marks still serve every
label. The proof is that of `two_packing_dom_bound`, stopped before its last averaging step. -/
lemma residual {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} (hPG : IsPacking G PG) : ∃ b : W → ℕ,
      ∑ h, b h + PG.card * gamma H ≤ D.card ∧
      ∀ h, gamma G ≤ PG.card + ∑ y ∈ closedNbhd H h, b y := by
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
        · rw [ite_eq_left hh]; have := hT_pos p h hh; omega
        · rw [ite_eq_right hh]; omega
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
      · rw [ite_eq_left hhit]
        have hg := hT_gain p h (mem_filter.mp hhit).2
        omega
      · rw [ite_eq_right hhit]
        have h1 : blockCount G D p h - (if h ∈ T p then 1 else 0) ≤
            ∑ h' ∈ closedNbhd H h, (blockCount G D p h' - if h' ∈ T p then 1 else 0) :=
          Finset.single_le_sum (f := fun x => blockCount G D p x - if x ∈ T p then 1 else 0)
            (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd H h)
        by_cases hh : h ∈ T p
        · rw [ite_eq_left hh] at h1; omega
        · rw [ite_eq_right hh] at h1; omega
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
  refine ⟨b0,?_,heq10⟩
  have : PG.card * gamma H ≤ ∑ p ∈ PG, (T p).card := by
    calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
      _ ≤ ∑ p ∈ PG, (T p).card := sum_le_sum fun p _ => gammaSet_le_card (hT_dom p)
  omega

/-- The reservation bound for a set of labels with load at most `c`. -/
theorem reserved {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) {I : Finset W} {c : ℕ}
    (hc : ∀ v, (closedNbhd H v ∩ I).card ≤ c) :
    c * rho G * gamma H + (gamma G - rho G) * I.card ≤ c * D.card := by
  obtain ⟨P,_,hp,he⟩ := exists_max_packing G univ
  obtain ⟨b,hb,hh⟩ := residual hd hp
  change P.card = rho G at he
  rw [he] at hb hh
  have h1 : (gamma G - rho G) * I.card ≤ ∑ h ∈ I, ∑ y ∈ closedNbhd H h, b y := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun h _ => by have := hh h; omega
  have h2 : ∑ h ∈ I, ∑ y ∈ closedNbhd H h, b y = ∑ y, (closedNbhd H y ∩ I).card * b y := by
    have : ∀ h, ∑ y ∈ closedNbhd H h, b y = ∑ y, if h ∈ closedNbhd H y then b y else 0 := by
      intro h
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp [mem_closedNbhd_comm (u := y)]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, inter_comm]
  have h3 : ∑ y, (closedNbhd H y ∩ I).card * b y ≤ c * ∑ y, b y := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => Nat.mul_le_mul_right _ (hc y)
  nlinarith

lemma rho_le (G : SimpleGraph V) [DecidableRel G.Adj] : rho G ≤ gamma G := rhoSet_le_gammaSet G univ

lemma card_nbhd_inter_le {I T : Finset W} {c : ℕ} (hc : ∀ v, (closedNbhd H v ∩ I).card ≤ c) :
    (closedNbhdSet H T ∩ I).card ≤ T.card * c := by
  unfold closedNbhdSet
  rw [biUnion_inter]
  exact card_biUnion_le_card_mul _ _ _ fun v _ => hc v

/-! ## Factors of bounded degree -/

lemma degree_pair {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) {r : ℕ}
    (hr : ∀ v, (closedNbhd H v).card ≤ r+1) :
    2 * gamma G * Fintype.card W ≤ (r+2) * D.card + Fintype.card W * rho G := by
  have a := paired hd univ
  rw [card_univ] at a
  refine a.trans (Nat.add_le_add_right ?_ _)
  rw [← total D, mul_sum]
  refine sum_le_sum fun g _ => ?_
  have := card_nbhd_inter_le (H := H) (I := univ) (T := layerG D g) (c := r+1) (fun v => by simpa using hr v)
  rw [inter_univ (layerG D g)]
  linarith

lemma degree_reserve {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) {r : ℕ}
    (hr : ∀ v, (closedNbhd H v).card ≤ r+1) :
    (r+1) * rho G * gamma H + (gamma G - rho G) * Fintype.card W ≤ (r+1) * D.card := by
  have := reserved hd (I := univ) (c := r+1) (fun v => by simpa using hr v)
  rwa [card_univ] at this

/-- With `N = |W|` and `n = γ(H)` this is
`γ(G □ H) ((r+1)(r+2)n - N) ≥ γ(G) N (2(r+1)n - N)`. -/
theorem degree_bound (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] {r : ℕ} (hr : ∀ v, (closedNbhd H v).card ≤ r+1) :
    gamma G * Fintype.card W * (2*(r+1)*gamma H) + Fintype.card W * gamma (SimpleGraph.boxProd G H)
      ≤ (r+1)*(r+2)*gamma H * gamma (SimpleGraph.boxProd G H)
        + gamma G * Fintype.card W * Fintype.card W := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  have he' : gamma (boxProd G H) = D.card := he.symm
  rw [he']
  have a := degree_pair hd hr
  have b := degree_reserve hd hr
  have hn : Fintype.card W ≤ (r+1) * gamma H := by
    obtain ⟨S,hs,hc⟩ := exists_min_cover H univ
    have h1 := card_le_card (show univ ⊆ closedNbhdSet H S from hs)
    have h2 := card_nbhd_inter_le (H := H) (I := univ) (T := S) (c := r+1) (fun v => by simpa using hr v)
    rw [inter_univ] at h2
    rw [card_univ] at h1
    change S.card = gamma H at hc
    rw [hc] at h2
    linarith
  have hp := rho_le G
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hp
  rw [hy] at a b ⊢
  rw [Nat.add_sub_cancel_left] at b
  have e1 := Nat.mul_le_mul_left x a
  have e2 := Nat.mul_le_mul_left (Fintype.card W) b
  zify at *
  linear_combination e1 + e2 + (2*(rho G+y)*Fintype.card W - (r+2)*D.card - Fintype.card W * rho G) * hx

/-! ## Cubic factors -/

/-- An elementary domination bound for cubic graphs, weaker than Reed's `8γ ≤ 3|V|`. -/
theorem cubic_dom (H : SimpleGraph W) [DecidableRel H.Adj] (h4 : ∀ v, (closedNbhd H v).card = 4) :
    26 * gamma H ≤ 11 * Fintype.card W := by
  classical
  obtain ⟨P,_,hp,he⟩ := exists_max_packing H univ
  change P.card = rho H at he
  let U := univ \ closedNbhdSet H P
  have hU : U.card + 4 * P.card = Fintype.card W := by
    have h1 : (closedNbhdSet H P).card = 4 * P.card := by
      unfold closedNbhdSet
      rw [card_biUnion hp, sum_congr rfl (fun v _ => h4 v), sum_const, smul_eq_mul, mul_comm]
    have h2 := card_sdiff_add_card_eq_card (subset_univ (closedNbhdSet H P))
    rw [card_univ] at h2
    change U.card + _ = _ at h2
    omega
  have top : gamma H ≤ P.card + gammaSet H U := by
    obtain ⟨S,hs,hc⟩ := exists_min_cover H U
    rw [← hc]
    exact gamma_le_card_add_cover P S hs
  have mono (X : Finset W) : rhoSet H X ≤ rho H := by
    obtain ⟨Q,_,hq,hc⟩ := exists_max_packing H X
    rw [← hc]; exact card_le_rhoSet (subset_univ Q) hq
  have two := two_mul_gammaSet_le H U
  have m1 := mono U
  obtain ⟨T,ts,sp,pl⟩ := Round11.peel H 2 U
  let A := T.filter fun v => ∀ u ∈ T, ¬ H.Adj v u
  let B := T \ A
  have hAT : A ⊆ T := filter_subset _ _
  have hAB : B.card + A.card = T.card := card_sdiff_add_card_eq_card hAT
  have split : gammaSet H T ≤ gammaSet H B + gammaSet H A := by
    obtain ⟨X,hx,ex⟩ := exists_min_cover H B
    obtain ⟨Y,hy,ey⟩ := exists_min_cover H A
    rw [← ex, ← ey]
    refine (gammaSet_le_card (S := X ∪ Y) ?_).trans (card_union_le _ _)
    intro v hv
    by_cases ha : v ∈ A
    · obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (hy ha)
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,h⟩
    · obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (hx (mem_sdiff.mpr ⟨hv,ha⟩))
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ hu,h⟩
  have halfB : 2 * gammaSet H B ≤ B.card := by
    obtain ⟨K,ks,ki,kc⟩ := exists_max_indep_subset H B
    have c2 : Covers H (B \ K) B := by
      intro v hv
      by_cases hk : v ∈ K
      · have hv' := mem_sdiff.mp hv
        have : ∃ u ∈ T, H.Adj v u := by
          by_contra hn
          push Not at hn
          exact hv'.2 (mem_filter.mpr ⟨hv'.1,hn⟩)
        obtain ⟨u,hu,e⟩ := this
        have hub : u ∈ B := mem_sdiff.mpr ⟨hu,fun h => (mem_filter.mp h).2 v hv'.1 e.symm⟩
        exact mem_closedNbhdSet.mpr ⟨u,mem_sdiff.mpr ⟨hub,fun h => ki v hk u h e⟩,
          mem_closedNbhd.mpr (.inr e.symm)⟩
      · exact subset_closedNbhdSet H _ (mem_sdiff.mpr ⟨hv,hk⟩)
    have a := gammaSet_le_card kc
    have b := gammaSet_le_card c2
    have := card_sdiff_add_card_eq_card ks
    omega
  have twoA := two_mul_gammaSet_le H A
  have m2 := mono A
  have m3 : rhoSet H A ≤ A.card := by
    obtain ⟨Q,hq,_,hc⟩ := exists_max_packing H A
    rw [← hc]; exact card_le_card hq
  have load : 4 * T.card + 2 * P.card + A.card ≤ 2 * Fintype.card W := by
    have e1 : ∑ v, (closedNbhd H v ∩ T).card = 4 * T.card := by
      have : ∀ v, (closedNbhd H v ∩ T).card = ∑ u ∈ T, if u ∈ closedNbhd H v then 1 else 0 := by
        intro v; rw [← card_filter, filter_mem_eq_inter, inter_comm]
      simp_rw [this]
      rw [sum_comm, sum_congr rfl (g := fun _ => 4), sum_const, smul_eq_mul, mul_comm]
      intro u _
      rw [← card_filter, ← h4 u]
      congr 1; ext v; simp [mem_closedNbhd_comm (u := u)]
    have e2 : ∑ v : W, (if v ∈ P then 2 else 0) = 2 * P.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; simp
    have e3 : ∑ v : W, (if v ∈ A then 1 else 0) = A.card := by simp
    have : ∑ v : W, ((closedNbhd H v ∩ T).card + (if v ∈ P then 2 else 0) + (if v ∈ A then 1 else 0))
        ≤ ∑ _v : W, 2 := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ P
      · have z : closedNbhd H v ∩ T = ∅ := by
          rw [← disjoint_iff_inter_eq_empty, disjoint_left]
          exact fun u h1 h2 => (mem_sdiff.mp (ts h2)).2 (mem_closedNbhdSet.mpr ⟨v,hv,h1⟩)
        have na : v ∉ A := fun h => by
          have : v ∈ closedNbhd H v ∩ T := mem_inter.mpr ⟨self_mem_closedNbhd H v,hAT h⟩
          rw [z] at this; exact notMem_empty _ this
        simp [z,hv,na]
      by_cases ha : v ∈ A
      · have z : closedNbhd H v ∩ T ⊆ {v} := by
          intro u hu
          obtain ⟨h1,h2⟩ := mem_inter.mp hu
          rcases mem_closedNbhd.mp h1 with h | e
          · exact mem_singleton.mpr h
          · exact ((mem_filter.mp ha).2 u h2 e).elim
        have := card_le_card z
        rw [card_singleton] at this
        simp only [hv,ha,ite_true,ite_false]
        omega
      · have := sp v
        simp only [hv,ha,ite_false]
        omega
    rw [sum_add_distrib,sum_add_distrib,e1,e2,e3,sum_const,card_univ,smul_eq_mul] at this
    omega
  omega

lemma card_nbhd_eq (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    (closedNbhd H v).card = H.degree v + 1 := by
  have : closedNbhd H v = insert v (H.neighborFinset v) := by ext u; simp [mem_closedNbhd]
  rw [this, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]

/-- `γ(G □ H) ≥ (806/1067) γ(G) γ(H)` for every cubic `H`; the constant exceeds `0.755`. -/
theorem vizing_cubic (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] (hr : H.IsRegularOfDegree 3) :
    806 * gamma G * gamma H ≤ 1067 * gamma (SimpleGraph.boxProd G H) := by
  have h4 (v) : (closedNbhd H v).card = 4 := by rw [card_nbhd_eq, hr v]
  have q := cubic_dom H h4
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  change _ ≤ 1067 * gammaSet _ _
  rw [← he]
  have a := degree_pair (r := 3) hd (fun v => (h4 v).le)
  have b := degree_reserve (r := 3) hd (fun v => (h4 v).le)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (rho_le G)
  rw [hy, Nat.add_sub_cancel_left] at b
  rw [hy] at a ⊢
  have c1 := Nat.mul_le_mul_left (9*(rho G+2*y)) q
  have c2 := Nat.mul_le_mul_left (13*y) q
  nlinarith

/-- Maximum degree three and `8γ(H) ≤ 3|V(H)|` give the constant `32/39 > 0.82`.
Reed's theorem supplies the second hypothesis for minimum degree at least three. -/
theorem vizing_subcubic_of_reed (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (hr : ∀ v, H.degree v ≤ 3) (reed : 8 * gamma H ≤ 3 * Fintype.card W) :
    32 * gamma G * gamma H ≤ 39 * gamma (SimpleGraph.boxProd G H) := by
  have h4 (v) : (closedNbhd H v).card ≤ 3+1 := by rw [card_nbhd_eq]; have := hr v; omega
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  change _ ≤ 39 * gammaSet _ _
  rw [← he]
  have a := degree_pair (r := 3) hd h4
  have b := degree_reserve (r := 3) hd h4
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (rho_le G)
  rw [hy, Nat.add_sub_cancel_left] at b
  rw [hy] at a ⊢
  have c1 := Nat.mul_le_mul_left (rho G+2*y) reed
  have c2 := Nat.mul_le_mul_left (2*y) reed
  nlinarith

/-! ## Claw-free factors -/

/-- No vertex has three pairwise nonadjacent neighbors. -/
def ClawFree (H : SimpleGraph W) : Prop :=
  ∀ c x y z, H.Adj c x → H.Adj c y → H.Adj c z → x ≠ y → x ≠ z → y ≠ z →
    H.Adj x y ∨ H.Adj x z ∨ H.Adj y z

lemma claw_load (hc : ClawFree H) {I : Finset W} (hi : IsIndep H I) (v : W) :
    (closedNbhd H v ∩ I).card + (if v ∈ I then 1 else 0) ≤ 2 := by
  by_cases hv : v ∈ I
  · have z : closedNbhd H v ∩ I ⊆ {v} := by
      intro u hu
      obtain ⟨h1,h2⟩ := mem_inter.mp hu
      rcases mem_closedNbhd.mp h1 with h | e
      · exact mem_singleton.mpr h
      · exact (hi v hv u h2 e).elim
    have := card_le_card z
    rw [card_singleton] at this
    simp only [hv,ite_true]
    omega
  simp only [hv,ite_false,add_zero]
  by_contra hn
  obtain ⟨x,y,z,hx,hy,hz,h1,h2,h3⟩ := two_lt_card_iff.mp (not_le.mp hn)
  have ad {u} (h : u ∈ closedNbhd H v ∩ I) : H.Adj v u := by
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    rcases mem_closedNbhd.mp h1 with rfl | e
    · exact (hv h2).elim
    · exact e
  rcases hc v x y z (ad hx) (ad hy) (ad hz) h1 h2 h3 with e | e | e
  · exact hi _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2 e
  · exact hi _ (mem_inter.mp hx).2 _ (mem_inter.mp hz).2 e
  · exact hi _ (mem_inter.mp hy).2 _ (mem_inter.mp hz).2 e

/-- Each mark pays at most two for an independent set of labels. -/
lemma claw_row (hc : ClawFree H) {I : Finset W} (hi : IsIndep H I) (T : Finset W) :
    (closedNbhdSet H T ∩ I).card + (T ∩ I).card ≤ 2 * T.card := by
  have h1 : (closedNbhdSet H T ∩ I).card ≤ ∑ v ∈ T, (closedNbhd H v ∩ I).card := by
    unfold closedNbhdSet
    rw [biUnion_inter]
    exact card_biUnion_le
  have h2 : (T ∩ I).card = ∑ v ∈ T, if v ∈ I then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter]
  rw [h2]
  calc _ ≤ ∑ v ∈ T, ((closedNbhd H v ∩ I).card + if v ∈ I then 1 else 0) := by
        rw [sum_add_distrib]; exact Nat.add_le_add_right h1 _
    _ ≤ ∑ _v ∈ T, 2 := sum_le_sum fun v _ => claw_load hc hi v
    _ = 2 * T.card := by rw [sum_const,smul_eq_mul,mul_comm]

lemma claw_pair {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H)
    {I : Finset W} (hi : IsIndep H I) :
    2 * gamma G * I.card ≤ 2 * D.card + I.card * rho G := by
  refine (paired hd I).trans (Nat.add_le_add_right ?_ _)
  rw [← total D, mul_sum]
  exact sum_le_sum fun g _ => claw_row hc hi _

lemma claw_reserve {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H)
    {I : Finset W} (hi : IsIndep H I) :
    2 * rho G * gamma H + (gamma G - rho G) * I.card ≤ 2 * D.card :=
  reserved hd fun v => by have := claw_load hc hi v; omega

/-- With `a = |I|`, any independent set satisfies `γ(G □ H) ≥ γ(G) a (1 - a/(4γ(H)))`
when `a ≤ 2γ(H)`. -/
theorem claw_indep (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] (hc : ClawFree H) {I : Finset W} (hi : IsIndep H I)
    (ha : I.card ≤ 2 * gamma H) :
    gamma G * I.card * (4 * gamma H) ≤
      4 * gamma H * gamma (SimpleGraph.boxProd G H) + gamma G * I.card * I.card := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  have he' : gamma (boxProd G H) = D.card := he.symm
  rw [he']
  have a := claw_pair hd hc hi
  have b := claw_reserve hd hc hi
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (rho_le G)
  rw [hy, Nat.add_sub_cancel_left] at b
  rw [hy] at a ⊢
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le ha
  have e1 := Nat.mul_le_mul_left x a
  have e2 := Nat.mul_le_mul_left I.card b
  zify at *
  linear_combination e1 + e2 + (2*(rho G+y)*I.card - 2*D.card - I.card*rho G) * hx

/-- An independent set of size `2γ(H)` gives the exact inequality. -/
theorem claw_exact (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] (hc : ClawFree H) {I : Finset W} (hi : IsIndep H I)
    (ha : 2 * gamma H ≤ I.card) : gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  have he' : gamma (boxProd G H) = D.card := he.symm
  rw [he']
  have b := claw_reserve hd hc hi
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (rho_le G)
  rw [hy, Nat.add_sub_cancel_left] at b
  rw [hy]
  nlinarith [Nat.mul_le_mul_left y ha]

/-- Extend an independent set to an independent dominating set. -/
lemma extend (H : SimpleGraph W) [DecidableRel H.Adj] {J : Finset W} (hj : IsIndep H J) :
    ∃ I, J ⊆ I ∧ IsIndep H I ∧ IsDomSet H I := by
  obtain ⟨K,ks,ki,kc⟩ := exists_max_indep_subset H (univ \ closedNbhdSet H J)
  have cross {x y} (hx : x ∈ J) (hy : y ∈ K) : ¬ H.Adj x y := fun e =>
    (mem_sdiff.mp (ks hy)).2 (mem_closedNbhdSet.mpr ⟨x,hx,mem_closedNbhd.mpr (.inr e)⟩)
  refine ⟨J ∪ K,subset_union_left,?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hy with h2 | h2
    · exact hj x h1 y h2 e
    · exact cross h1 h2 e
    · exact cross h2 h1 e.symm
    · exact ki x h1 y h2 e
  · intro v _
    by_cases hv : v ∈ closedNbhdSet H J
    · obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp hv
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ hu,h⟩
    · obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (kc (mem_sdiff.mpr ⟨mem_univ _,hv⟩))
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,h⟩

/-- **Strictly above three quarters for every claw-free factor.** -/
theorem vizing_clawFree_strict (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj] (hc : ClawFree H)
    (hm : 0 < gamma G) (hn : 0 < gamma H) :
    3 * gamma G * gamma H < 4 * gamma (SimpleGraph.boxProd G H) := by
  classical
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  have he' : gamma (boxProd G H) = D.card := he.symm
  rw [he']
  by_contra hlt
  push Not at hlt
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (rho_le G)
  have pos : 0 < rho G := rho_pos_of_gamma_pos G hm
  -- every maximal independent set has exactly `γ(H)` elements and both bounds are tight
  have tight (I : Finset W) (hi : IsIndep H I) (dom : IsDomSet H I) :
      I.card = gamma H ∧ 2 * D.card + I.card * rho G ≤ 2 * gamma G * I.card := by
    have a := claw_pair hd hc hi
    have b := claw_reserve hd hc hi
    have g : gamma H ≤ I.card := gammaSet_le_card dom
    rw [hy, Nat.add_sub_cancel_left] at b
    rw [hy] at a hlt hm ⊢
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le g
    have hx0 : x = 0 := by
      by_contra h
      have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr h
      have h2 : (rho G + 3*y) * x ≤ 0 := by rw [hx] at a b; nlinarith
      have h3 : 0 < (rho G + 3*y) * x := Nat.mul_pos (by omega) hx1
      omega
    rw [hx0, add_zero] at hx
    refine ⟨hx,?_⟩
    rw [hx] at a b ⊢
    nlinarith
  obtain ⟨I,-,hi,dom⟩ := extend H (J := ∅) (fun _ h => absurd h (notMem_empty _))
  obtain ⟨ci,ti⟩ := tight I hi dom
  -- some row covers a label without help from its neighbors
  have ex : ∃ s ∈ I, ∃ g, s ∈ closedNbhdSet H (layerG D g) ∧ s ∉ layerG D g ∧
      ∀ u, G.Adj g u → s ∉ closedNbhdSet H (layerG D u) := by
    by_contra hno
    push Not at hno
    have line (s) (hs : s ∈ I) : 2 * gamma G ≤
        (univ.filter fun g => s ∈ closedNbhdSet H (layerG D g)).card +
        (univ.filter fun g => s ∈ layerG D g).card := by
      apply Round13.half
      · exact fun g hg => mem_filter.mpr ⟨mem_univ _,subset_closedNbhdSet H _ (mem_filter.mp hg).2⟩
      · intro g hg
        obtain ⟨u,e,m⟩ := missed hd (fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩,mem_closedNbhd.mpr (.inr e.symm)⟩
      · intro g hg hn
        obtain ⟨u,e,h⟩ := hno s hs g (mem_filter.mp hg).2 (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
    have swap (L : V → Finset W) :
        ∑ s ∈ I, (univ.filter fun g => s ∈ L g).card = ∑ g, (L g ∩ I).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
    have b := sum_le_sum line
    rw [sum_const,smul_eq_mul,sum_add_distrib,swap,swap,← sum_add_distrib] at b
    have b' := b.trans (sum_le_sum fun g _ => claw_row hc hi (layerG D g))
    rw [← mul_sum, total] at b'
    have : 0 < I.card * rho G := Nat.mul_pos (by omega) pos
    linarith
  obtain ⟨s,-,g,hs,hsn,iso⟩ := ex
  let T := layerG D g
  -- a maximal independent set of missed labels can be joined by `s`
  obtain ⟨K,ks,ki,kc⟩ := exists_max_indep_subset H (univ \ closedNbhdSet H T)
  have far {k} (hk : k ∈ K) : ¬ H.Adj s k := by
    intro e
    obtain ⟨u,a,m⟩ := missed hd (mem_sdiff.mp (ks hk)).2
    exact iso u a (mem_closedNbhdSet.mpr ⟨k,m,mem_closedNbhd.mpr (.inr e.symm)⟩)
  have ind : IsIndep H (insert s K) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | h1 <;> rcases mem_insert.mp hy with rfl | h2
    · exact H.loopless.irrefl _ e
    · exact far h2 e
    · exact far h1 e.symm
    · exact ki x h1 y h2 e
  obtain ⟨J,js,ji,jd⟩ := extend H ind
  obtain ⟨cj,-⟩ := tight J ji jd
  have sj : s ∈ J := js (mem_insert_self _ _)
  -- the row `g` now pays strictly less than two per mark
  have split : (closedNbhdSet H T ∩ J).card + K.card = J.card := by
    have : J \ closedNbhdSet H T = K := by
      apply Subset.antisymm
      · intro v hv
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
        obtain ⟨k,hk,h⟩ := mem_closedNbhdSet.mp (kc (mem_sdiff.mpr ⟨mem_univ _,h2⟩))
        rcases mem_closedNbhd.mp h with rfl | e
        · exact hk
        · exact (ji k (js (mem_insert_of_mem hk)) v h1 e).elim
      · exact fun k hk => mem_sdiff.mpr ⟨js (mem_insert_of_mem hk),(mem_sdiff.mp (ks hk)).2⟩
    rw [← this, inter_comm]
    exact card_inter_add_card_sdiff J (closedNbhdSet H T)
  have cover : gamma H ≤ T.card + K.card := gamma_le_card_add_cover T K kc
  have less : (T ∩ J).card < (closedNbhdSet H T ∩ J).card := by
    apply card_lt_card
    refine ⟨inter_subset_inter_right (subset_closedNbhdSet H T),fun h => ?_⟩
    exact hsn (mem_inter.mp (h (mem_inter.mpr ⟨hs,sj⟩))).1
  have last : ∑ g, ((closedNbhdSet H (layerG D g) ∩ J).card + (layerG D g ∩ J).card) <
      ∑ g, 2 * (layerG D g).card := by
    refine sum_lt_sum (fun g _ => claw_row hc ji _) ⟨g,mem_univ _,?_⟩
    change (closedNbhdSet H T ∩ J).card + (T ∩ J).card < 2 * T.card
    omega
  rw [← mul_sum, total] at last
  have p := paired hd J
  have q := (tight J ji jd).2
  omega

set_option maxRecDepth 100000

/-! ## The line graph of the Moebius ladder on twelve vertices -/
section Ladder
abbrev E12 := Fin 18

/-- Endpoints of the root edges: a twelve-cycle and its six long chords. -/
def ends : List (ℕ × ℕ) := [(0,1), (0,6), (0,11), (1,2), (1,7), (2,3), (2,8), (3,4), (3,9), (4,5), (4,10), (5,6), (5,11), (6,7), (7,8), (8,9), (9,10), (10,11)]
def endpt (i : E12) : ℕ × ℕ := ends.getD i (0,0)
def touch (i j : E12) : Bool := i != j && ((endpt i).1 == (endpt j).1 || (endpt i).1 == (endpt j).2 ||
  (endpt i).2 == (endpt j).1 || (endpt i).2 == (endpt j).2)

/-- `L(M₁₂)` in edge coordinates. -/
def lineM12 : SimpleGraph E12 where
  Adj i j := touch i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel lineM12.Adj := fun _ _ => by unfold lineM12; infer_instance

/-- Neighborhood masks. -/
def nm : List ℕ := [31, 10247, 135175, 121, 24601, 488, 49256, 1952, 98720, 7808, 198272, 14850, 137732, 26642, 57424, 115008, 230656, 201732]
def nbm (i : ℕ) : ℕ := nm.getD i 0

/-- Target mask, transfer mask, mask of all labels that force an active neighbor, weight. -/
def cols : List (ℕ × ℕ × ℕ × ℕ) := [(1,0,31,1), (4,0,135175,1), (8,0,121,1), (32,0,488,1), (128,0,1952,1), (512,0,7808,1), (2048,0,14850,1), (8192,0,26642,1), (16384,0,57424,1), (32768,0,115008,1), (65536,0,230656,1), (131072,0,201732,1), (1,33280,33311,2), (4,16512,151687,2), (8,67584,67705,2), (32,139264,139752,2), (128,16388,18340,2), (512,32769,40577,2), (2048,65544,80394,2), (8192,131104,157746,2), (16384,132,57556,2), (32768,513,115521,2), (65536,2056,232712,2), (131072,8224,209956,2), (1090,0,0,2), (4368,0,0,2)]

def bits (m : ℕ) : Finset E12 := univ.filter fun i => m.testBit i
def Rep (X : Finset E12) (m : ℕ) : Prop := ∀ j : E12, m.testBit j = decide (j ∈ X)

def one (t c : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  bif t &&& x.1 != 0 then 2 * x.2.2.2 else
  bif c &&& x.1 == x.1 then (bif c &&& x.2.2.1 == x.2.2.1 then 2 * x.2.2.2 else x.2.2.2) else
  bif t &&& x.2.1 != 0 then x.2.2.2 else 0

def price (t c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => one t c x + price t c xs

def go : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, t, c, z => Nat.ble (price t c cols) (16 * z)
  | i+1, k, t, c, z => go i k t c z &&
      (match k with
        | 0 => true
        | k+1 => go i k (t ||| 1 <<< i) (c ||| nbm i) (z+1))

lemma rep_meet {X Y : Finset E12} {a b : ℕ} (ha : Rep X a) (hb : Rep Y b) (lb : b < 2^18) :
    (a &&& b != 0) = decide (X ∩ Y).Nonempty := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    have l : i < 18 := by
      by_contra hn
      have := Nat.testBit_lt_two_pow (lb.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))
      rw [this] at hi
      exact Bool.false_ne_true hi.2
    have h1 := ha ⟨i,l⟩
    have h2 := hb ⟨i,l⟩
    simp only [hi.1,hi.2] at h1 h2
    exact ⟨⟨i,l⟩,mem_inter.mpr ⟨of_decide_eq_true h1.symm,of_decide_eq_true h2.symm⟩⟩
  · rintro ⟨i,hi⟩ h
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    have : (a &&& b).testBit i = true := by rw [Nat.testBit_and,ha,hb]; simp [h1,h2]
    rw [h] at this
    simp at this

lemma rep_sub {X Y : Finset E12} {a b : ℕ} (ha : Rep X a) (hb : Rep Y b) (lb : b < 2^18) :
    (a &&& b == b) = decide (Y ⊆ X) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h i hi
    have h2 : (a &&& b).testBit i = b.testBit i := by rw [h]
    rw [Nat.testBit_and, ha, hb] at h2
    simpa [hi] using h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i < 18
    · have h1 := ha ⟨i,l⟩
      have h2 := hb ⟨i,l⟩
      simp only at h1 h2
      rw [Nat.testBit_and,h1,h2]
      by_cases hy : (⟨i,l⟩ : E12) ∈ Y
      · simp [hy,h hy]
      · simp [hy]
    · have := Nat.testBit_lt_two_pow (lb.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp l)))
      rw [Nat.testBit_and,this,Bool.and_false]

lemma rep_bits (m : ℕ) : Rep (bits m) m := fun j => by simp [bits]

lemma rep_union {X Y : Finset E12} {a b : ℕ} (ha : Rep X a) (hb : Rep Y b) : Rep (X ∪ Y) (a ||| b) := by
  intro j; rw [Nat.testBit_or,ha,hb]; simp [mem_union]

/-- The forcing masks are correct. -/
lemma cols_ok : ∀ x ∈ cols, x.1 < 2^18 ∧ x.2.1 < 2^18 ∧ x.2.2.1 < 2^18 ∧
    ∀ h : E12, x.2.2.1.testBit h = decide (h ∈ bits x.2.1 ∨ bits x.1 ⊆ closedNbhd lineM12 h) := by
  decide +kernel

lemma nb_ok : ∀ i : E12, Rep (closedNbhd lineM12 i) (nbm i) := by unfold Rep; decide +kernel

lemma one_ok {T : Finset E12} {t c : ℕ} (ht : Rep T t) (hc : Rep (closedNbhdSet lineM12 T) c)
    {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ cols) :
    (if Act lineM12 (bits x.1) (bits x.2.1) T then x.2.2.2 else 0) +
      (if Twice lineM12 (bits x.1) (bits x.2.1) T then x.2.2.2 else 0) = one t c x := by
  obtain ⟨l1,l2,l3,hf⟩ := cols_ok x hx
  let F : Finset E12 := univ.filter fun h => h ∈ bits x.2.1 ∨ bits x.1 ⊆ closedNbhd lineM12 h
  have rf : Rep F x.2.2.1 := fun h => by rw [hf h]; simp [F]
  have tw : (∀ h ∈ univ \ closedNbhdSet lineM12 T, h ∉ bits x.2.1 ∧ ¬ bits x.1 ⊆ closedNbhd lineM12 h) ↔
      F ⊆ closedNbhdSet lineM12 T := by
    constructor
    · intro h i hi
      by_contra hn
      have := h i (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
      rcases (mem_filter.mp hi).2 with a | a
      · exact this.1 a
      · exact this.2 a
    · intro h i hi
      exact ⟨fun a => (mem_sdiff.mp hi).2 (h (mem_filter.mpr ⟨mem_univ _,.inl a⟩)),
        fun a => (mem_sdiff.mp hi).2 (h (mem_filter.mpr ⟨mem_univ _,.inr a⟩))⟩
  have e1 : Act lineM12 (bits x.1) (bits x.2.1) T ↔ (T ∩ bits x.1).Nonempty ∨
    bits x.1 ⊆ closedNbhdSet lineM12 T ∨ (T ∩ bits x.2.1).Nonempty := Iff.rfl
  have e2 : Twice lineM12 (bits x.1) (bits x.2.1) T ↔ (T ∩ bits x.1).Nonempty ∨
    (bits x.1 ⊆ closedNbhdSet lineM12 T ∧ F ⊆ closedNbhdSet lineM12 T) :=
    or_congr Iff.rfl (and_congr Iff.rfl tw)
  simp only [e1, e2]
  unfold one
  rw [rep_meet ht (rep_bits _) l1, rep_sub hc (rep_bits _) l1, rep_sub hc rf l3,
    rep_meet ht (rep_bits _) l2]
  by_cases a : (T ∩ bits x.1).Nonempty
  · simp [a]; omega
  by_cases b : bits x.1 ⊆ closedNbhdSet lineM12 T
  · by_cases d : F ⊆ closedNbhdSet lineM12 T
    · simp [a,b,d]; omega
    · simp [a,b,d]
  · by_cases d : (T ∩ bits x.2.1).Nonempty <;> simp [a,b,d]

lemma price_ok {T : Finset E12} {t c : ℕ} (ht : Rep T t) (hc : Rep (closedNbhdSet lineM12 T) c) :
    ∑ i : Fin cols.length, ((if Act lineM12 (bits (cols.get i).1) (bits (cols.get i).2.1) T then (cols.get i).2.2.2 else 0) +
      (if Twice lineM12 (bits (cols.get i).1) (bits (cols.get i).2.1) T then (cols.get i).2.2.2 else 0)) = price t c cols := by
  have e : ∀ l : List (ℕ × ℕ × ℕ × ℕ), price t c l = ∑ i : Fin l.length, one t c (l.get i) := by
    intro l
    induction l with
    | nil => simp [price]
    | cons x xs ih =>
      have := Fin.sum_univ_succ (fun i : Fin (xs.length+1) => one t c ((x :: xs).get i))
      simp only [price, ih]
      exact this.symm
  rw [e]
  exact sum_congr rfl fun i _ => one_ok ht hc (List.get_mem _ _)

lemma go_ok : ∀ i ≤ 18, ∀ k t c z, go i k t c z = true → ∀ X : Finset E12, Rep X t →
    Rep (closedNbhdSet lineM12 X) c → z ≤ X.card → (∀ x ∈ X, i ≤ x.val) →
    ∀ Y : Finset E12, (∀ y ∈ Y, y.val < i) → Y.card ≤ k →
    ∃ t c, Rep (Y ∪ X) t ∧ Rep (closedNbhdSet lineM12 (Y ∪ X)) c ∧ price t c cols ≤ 16 * (Y ∪ X).card := by
  intro i
  induction i with
  | zero =>
    intro _ k t c z h X hx hc hz _ Y hy _
    have : Y = ∅ := eq_empty_of_forall_notMem fun y h => absurd (hy y h) (Nat.not_lt_zero _)
    subst this
    rw [empty_union]
    have h' : price t c cols ≤ 16 * z := Nat.le_of_ble_eq_true h
    exact ⟨t,c,hx,hc,h'.trans (Nat.mul_le_mul_left _ hz)⟩
  | succ i ih =>
    intro hi k t c z h X hx hc hz low Y hy hk
    have h0 : go i k t c z = true := by
      cases k <;> simp only [go, Bool.and_eq_true] at h <;> exact h.1
    let v : E12 := ⟨i,by omega⟩
    by_cases hv : v ∈ Y
    · cases k with
      | zero => rw [card_eq_zero.mp (Nat.le_zero.mp hk)] at hv; exact absurd hv (notMem_empty _)
      | succ k =>
        simp only [go, Bool.and_eq_true] at h
        have nx : v ∉ X := fun h => absurd (low v h) (by simp [v])
        have a := ih (by omega) k _ _ _ h.2 ({v} ∪ X) ?_ ?_ ?_ ?_ (Y.erase v) ?_ ?_
        · have e : Y.erase v ∪ ({v} ∪ X) = Y ∪ X := by
            rw [← union_assoc]; congr 1; ext x; by_cases hxv : x = v <;> simp [hxv,hv]
          rwa [e] at a
        · rw [union_comm]
          refine rep_union hx fun j => ?_
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
          congr 1
          rw [mem_singleton, Fin.ext_iff, eq_iff_iff]
          exact eq_comm
        · have : closedNbhdSet lineM12 ({v} ∪ X) = closedNbhdSet lineM12 X ∪ closedNbhd lineM12 v := by
            unfold closedNbhdSet; rw [union_biUnion, singleton_biUnion, union_comm]
          rw [this]
          exact rep_union hc (nb_ok v)
        · rw [card_union_of_disjoint (disjoint_singleton_left.mpr nx), card_singleton]; omega
        · intro x hx
          rcases mem_union.mp hx with h | h
          · rw [mem_singleton.mp h]
          · have := low x h; omega
        · intro y h
          obtain ⟨h1,h2⟩ := mem_erase.mp h
          have := hy y h2
          have : y.val ≠ i := fun e => h1 (Fin.ext e)
          omega
        · rw [card_erase_of_mem hv]; omega
    · refine ih (by omega) k t c z h0 X hx hc hz (fun x h => by have := low x h; omega) Y (fun y h => ?_) hk
      have := hy y h
      have : y.val ≠ i := fun e => hv (by have : y = v := Fin.ext e; rwa [← this])
      omega

lemma search : go 18 4 0 0 0 = true := by decide +kernel

lemma ladder_fair : CFair lineM12 8 (fun i : Fin cols.length => bits (cols.get i).1)
    (fun i => bits (cols.get i).2.1) (fun i => (cols.get i).2.2.2) := by
  intro T
  by_cases h : T.card ≤ 4
  · obtain ⟨t,c,ht,hc,hp⟩ := go_ok 18 le_rfl 4 0 0 0 search ∅ (fun j => by simp) (fun j => by simp [closedNbhdSet])
      (by simp) (by simp) T (fun y _ => y.isLt) h
    rw [union_empty] at ht hc hp
    rw [price_ok ht hc]
    exact hp
  have w : ∑ i : Fin cols.length, (cols.get i).2.2.2 = 40 := by decide +kernel
  calc _ ≤ ∑ i : Fin cols.length, 2 * (cols.get i).2.2.2 := sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega
    _ = 80 := by rw [← mul_sum, w]; rfl
    _ ≤ _ := by omega

/-- **Exact Vizing for `L(M₁₂)`**, where one-sided weighted fairness stops at `29/6 < 5`. -/
theorem vizing_lineM12 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.boxProd G lineM12).Adj] :
    gamma G * gamma lineM12 ≤ gamma (SimpleGraph.boxProd G lineM12) := by
  have a := cfair_bound G lineM12 ladder_fair
  have w : ∑ i : Fin cols.length, (cols.get i).2.2.2 = 40 := by decide +kernel
  have g : gamma lineM12 ≤ 5 := by
    have c : IsDomSet lineM12 (bits 66073) := by unfold IsDomSet Covers; decide +kernel
    exact (gammaSet_le_card c).trans (by decide +kernel)
  rw [w] at a
  have := Nat.mul_le_mul_left (gamma G) g
  omega
end Ladder

end Vizing.Coupled

#print axioms Vizing.Coupled.cfair_bound
#print axioms Vizing.Coupled.degree_bound
#print axioms Vizing.Coupled.cubic_dom
#print axioms Vizing.Coupled.vizing_cubic
#print axioms Vizing.Coupled.vizing_subcubic_of_reed
#print axioms Vizing.Coupled.claw_indep
#print axioms Vizing.Coupled.claw_exact
#print axioms Vizing.Coupled.vizing_clawFree_strict
#print axioms Vizing.Coupled.vizing_lineM12
