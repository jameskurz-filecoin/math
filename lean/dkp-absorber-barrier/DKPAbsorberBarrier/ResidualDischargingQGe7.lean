module

public import DKPAbsorberBarrier.TradeTrailsAndRank
public import Mathlib.Tactic

/-!
# Residual Discharging and Sharp Closed-Trade Lower Bound for All `q ≥ 7`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes Section 4.3 of the paper:
1. **Residual Discharging (`residual_discharging_ge_seven`):** For every simple edge-connected
   closed `K_q`-trade `(T₁, T₂)` with `q ≥ 7` (`d = q - 1 ≥ 6`) and `b > 0`,
   `4 * |X| ≤ 2 * (d * b + P) + |Bstar1| + |Bstar2|`.
2. **Mixed-Trade Bound (`closed_kq_trade_mixed_ge_seven`):** Combining with
   `TradeTrailsAndRank.mixed_L_Bstar_bound` yields `q * |V(E)| ≤ |E|` whenever `b > 0` and `q ≥ 7`.
3. **Complete Sharp Bound (`closed_kq_trade_sharp_bound_ge_seven`):** Combining with
   `TradeTrailsAndRank.pure_twin_paired_edge_bound` yields `q * |V(E)| ≤ |E| + 2 * q` for ALL
   simple edge-connected closed `K_q`-trades with `q ≥ 7`!
-/

@[expose] public section

namespace DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

open Finset TradeTrailsAndRank

section ResidualHelpers

variable {V : Type*} [DecidableEq V]
variable {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (td : TradeData q E T₁ T₂)

/-- Opposite residual block family for side `side : Bool` (`true` = `R₁`, `false` = `R₂`). -/
def sideBlocks (side : Bool) : Finset (Finset V) := if side then td.R₁ else td.R₂
def oppBlocks (side : Bool) : Finset (Finset V) := if side then td.R₂ else td.R₁
def oppEdges (side : Bool) : Finset (Finset V) := (td.oppBlocks side).biUnion cliqueEdges

/-- All `2b` tagged residual blocks `(side, A)`. -/
def resBlocks : Finset (Bool × Finset V) :=
  td.R₁.image (fun A => (true, A)) ∪ td.R₂.image (fun B => (false, B))

/-- Unmatched edge count `u(x, side, A)`: edges of `A` at `x` absent from the opposite residual family. -/
def uCount (x : V) (side : Bool) (A : Finset V) : ℕ :=
  ((cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side)).card

/-- Matched opposite block count `h(x, side, A)`: opposite residual blocks sharing an edge at `x` with `A`. -/
def hCount (x : V) (side : Bool) (A : Finset V) : ℕ :=
  ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card

/-- Positive, negative, and total residual block multiplicity at `x`. -/
def s1 (x : V) : ℕ := (td.R₁.filter (x ∈ ·)).card
def s2 (x : V) : ℕ := (td.R₂.filter (x ∈ ·)).card
def sTot (x : V) : ℕ := td.s1 x + td.s2 x

lemma mem_resBlocks_iff {p : Bool × Finset V} :
    p ∈ td.resBlocks ↔ p.2 ∈ td.sideBlocks p.1 := by
  rcases p with ⟨side, A⟩
  cases side <;> simp [resBlocks, sideBlocks]

lemma resBlocks_card : td.resBlocks.card = 2 * td.b := by
  have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  rw [resBlocks, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h => by injection h),
    Finset.card_image_of_injective _ (fun _ _ h => by injection h),
    td.card_R₂_eq_b, b]
  ring

lemma sideBlocks_card_q {side : Bool} {A : Finset V} (hA : A ∈ td.sideBlocks side) : A.card = q := by
  cases side
  · exact td.hT₂.1 A (Finset.mem_sdiff.mp hA).1
  · exact td.hT₁.1 A (Finset.mem_sdiff.mp hA).1

lemma sideBlocks_edge_disj {side : Bool} {A₁ A₂ : Finset V}
    (h1 : A₁ ∈ td.sideBlocks side) (h2 : A₂ ∈ td.sideBlocks side) (hne : A₁ ≠ A₂) :
    Disjoint (cliqueEdges A₁) (cliqueEdges A₂) := by
  cases side
  · exact td.hT₂.2.2 A₁ (Finset.mem_sdiff.mp h1).1 A₂ (Finset.mem_sdiff.mp h2).1 hne
  · exact td.hT₁.2.2 A₁ (Finset.mem_sdiff.mp h1).1 A₂ (Finset.mem_sdiff.mp h2).1 hne

lemma sideBlocks_sub_X {side : Bool} {A : Finset V} (hA : A ∈ td.sideBlocks side) : A ⊆ td.X := by
  intro x hx
  cases side
  · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_right _ hA, hx⟩
  · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left _ hA, hx⟩

lemma sTot_pos_of_mem_X {x : V} (hx : x ∈ td.X) : 1 ≤ td.sTot x := by
  rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
  rcases Finset.mem_union.mp hA with h1 | h2
  · have : 1 ≤ td.s1 x := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨h1, hxA⟩⟩
    unfold sTot; omega
  · have : 1 ≤ td.s2 x := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨h2, hxA⟩⟩
    unfold sTot; omega

/-- Every residual block shares at most `q - 2` vertices with any opposite residual block
(since all `(q - 1)`-overlaps were paired into twins!). -/
lemma residual_inter_le {side : Bool} {A B : Finset V}
    (hA : A ∈ td.sideBlocks side) (hB : B ∈ td.oppBlocks side) :
    (A ∩ B).card ≤ q - 2 := by
  have hAc := td.sideBlocks_card_q hA
  have hBc : B.card = q := by
    cases side
    · exact td.hT₁.1 B (Finset.mem_sdiff.mp hB).1
    · exact td.hT₂.1 B (Finset.mem_sdiff.mp hB).1
  have hle : (A ∩ B).card ≤ q := (Finset.card_le_card Finset.inter_subset_left).trans hAc.le
  have hne_q : (A ∩ B).card ≠ q := by
    intro hq
    have hAB : A = B :=
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
    cases side
    · exact Finset.disjoint_left.mp td.hdisj (Finset.mem_sdiff.mp hB).1 (hAB ▸ (Finset.mem_sdiff.mp hA).1)
    · exact Finset.disjoint_left.mp td.hdisj (Finset.mem_sdiff.mp hA).1 (hAB ▸ (Finset.mem_sdiff.mp hB).1)
  have hne_q1 : (A ∩ B).card ≠ q - 1 := by
    intro hq1
    cases side
    · have htp : (B, A) ∈ td.twinPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hB).1, (Finset.mem_sdiff.mp hA).1⟩, by rw [Finset.inter_comm]; exact hq1⟩
      exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_image.mpr ⟨(B, A), htp, rfl⟩)
    · have htp : (A, B) ∈ td.twinPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hA).1, (Finset.mem_sdiff.mp hB).1⟩, hq1⟩
      exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_image.mpr ⟨(A, B), htp, rfl⟩)
  omega

/-- Number of edges of `A` incident to `x ∈ A` is `d = q - 1`. -/
lemma cliqueEdges_deg {A : Finset V} (hA : A.card = q) {x : V} (hx : x ∈ A) :
    ((cliqueEdges A).filter (x ∈ ·)).card = td.d := by
  have hbij : (A.erase x).image (fun y => ({x, y} : Finset V)) = (cliqueEdges A).filter (x ∈ ·) := by
    ext e; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, mem_cliqueEdges_iff]
    constructor
    · rintro ⟨y, ⟨hyx, hyA⟩, rfl⟩
      exact ⟨⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hyx.symm⟩, by simp⟩
    · rintro ⟨⟨heA, he2⟩, hxe⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨b, ⟨hab.symm, heA (by simp)⟩, rfl⟩
      · exact ⟨a, ⟨hab, heA (by simp)⟩, Finset.pair_comm _ _⟩
  rw [← hbij, Finset.card_image_of_injOn, Finset.card_erase_of_mem hx, hA, d]
  intro y₁ hy₁ y₂ hy₂ heq
  rw [Finset.mem_coe] at hy₁
  have hne1 : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
  dsimp only at heq
  have hm : y₁ ∈ ({x, y₂} : Finset V) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.resolve_left hne1

lemma uCount_le_d {side : Bool} {A : Finset V} (hA : A ∈ td.sideBlocks side) {x : V} (hx : x ∈ A) :
    td.uCount x side A ≤ td.d := by
  rw [← td.cliqueEdges_deg (td.sideBlocks_card_q hA) hx]
  exact Finset.card_le_card fun e he => by
    rcases Finset.mem_filter.mp he with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩

/-- Exact count of matched edges of `A` at `x`:
`d - u(x, side, A) = ∑_{B ∈ oppBlocks, x ∈ B, |A ∩ B| ≥ 2} (|A ∩ B| - 1)`. -/
lemma matched_deg_eq_sum {side : Bool} {A : Finset V} (hA : A ∈ td.sideBlocks side)
    {x : V} (hx : x ∈ A) :
    td.d - td.uCount x side A =
      ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1) := by
  let S_all := (cliqueEdges A).filter (x ∈ ·)
  let S_u := (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side)
  let S_m := (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∈ td.oppEdges side)
  have hsplit : S_u.card + S_m.card = S_all.card := by
    have hd : Disjoint S_u S_m := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hu : S_u ∪ S_m = S_all := by
      ext e; simp only [S_u, S_m, S_all, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hSm_eq : S_m.card = td.d - td.uCount x side A := by
    rw [td.cliqueEdges_deg (td.sideBlocks_card_q hA) hx] at hsplit; change td.uCount x side A + S_m.card = td.d at hsplit; omega
  rw [← hSm_eq]
  -- Partition `S_m` by the unique opposite block `B ∈ oppBlocks side` covering `e`!
  let F_opp := (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)
  have hbi : S_m = F_opp.biUnion (fun B => ((A ∩ B).erase x).image (fun y => ({x, y} : Finset V))) := by
    ext e
    simp only [S_m, F_opp, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨heA, hxe, heOpp⟩
      rcases Finset.mem_biUnion.mp heOpp with ⟨B, hB, heB⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heA).2
      have haA : a ∈ A := (mem_cliqueEdges_iff.mp heA).1 (by simp)
      have hbA : b ∈ A := (mem_cliqueEdges_iff.mp heA).1 (by simp)
      have haB : a ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
      have hbB : b ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
      have h2 : 2 ≤ (A ∩ B).card := by
        have hsub : ({a, b} : Finset V) ⊆ A ∩ B := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨B, ⟨hB, haB, h2⟩, b, ⟨hab.symm, hbA, hbB⟩, rfl⟩
      · exact ⟨B, ⟨hB, hbB, h2⟩, a, ⟨hab, haA, haB⟩, Finset.pair_comm _ _⟩
    · rintro ⟨B, ⟨hB, hxB, _⟩, y, ⟨hyx, hyA, hyB⟩, rfl⟩
      exact ⟨pair_mem_cliqueEdges_iff.mpr ⟨hx, hyA, hyx.symm⟩, by simp,
        Finset.mem_biUnion.mpr ⟨B, hB, pair_mem_cliqueEdges_iff.mpr ⟨hxB, hyB, hyx.symm⟩⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun B hB => ?_
    have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hx, (Finset.mem_filter.mp hB).2.1⟩
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hxAB]
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe] at hy₁
    have hne1 : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
    dsimp only at heq
    have hm : y₁ ∈ ({x, y₂} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hne1
  · intro B₁ h1 B₂ h2 hne
    rw [Finset.mem_coe] at h1 h2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y₂, hy₂, heq⟩
    have hdisj_opp : Disjoint (cliqueEdges B₁) (cliqueEdges B₂) := by
      cases side
      · exact td.hT₁.2.2 B₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
          B₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 hne
      · exact td.hT₂.2.2 B₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
          B₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 hne
    have hm1 : ({x, y₁} : Finset V) ∈ cliqueEdges B₁ :=
      pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_inter.mp (Finset.mem_erase.mp hy₁).2).2,
        (Finset.mem_erase.mp hy₁).1.symm⟩
    have hm2 : ({x, y₂} : Finset V) ∈ cliqueEdges B₂ :=
      pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp h2).2.1, (Finset.mem_inter.mp (Finset.mem_erase.mp hy₂).2).2,
        (Finset.mem_erase.mp hy₂).1.symm⟩
    exact Finset.disjoint_left.mp hdisj_opp hm1 (heq ▸ hm2)

/-- Direct-match symmetry at vertex `x`: matched degrees on both sides are equal, hence
`∑_{A ∈ R₁, x ∈ A} (d - u) = ∑_{B ∈ R₂, x ∈ B} (d - u)`. -/
lemma matched_sum_balanced (x : V) :
    (∑ A ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A)) =
    (∑ B ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B)) := by
  -- Both sides equal `((td.Epos ∩ td.Eneg).filter (x ∈ ·)).card`!
  have hside : ∀ side : Bool,
      (∑ A ∈ (td.sideBlocks side).filter (x ∈ ·), (td.d - td.uCount x side A)) =
      ((td.Epos ∩ td.Eneg).filter (x ∈ ·)).card := by
    intro side
    have hbi : (td.Epos ∩ td.Eneg).filter (x ∈ ·) =
        ((td.sideBlocks side).filter (x ∈ ·)).biUnion
          (fun A => (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∈ td.oppEdges side)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_biUnion]
      cases side
      · simp only [sideBlocks, oppEdges, oppBlocks, Bool.false_eq_true, ↓reduceIte, Epos, Eneg]
        constructor
        · rintro ⟨⟨heP, heN⟩, hxe⟩
          rcases Finset.mem_biUnion.mp heN with ⟨B, hB, heB⟩
          exact ⟨B, ⟨hB, (mem_cliqueEdges_iff.mp heB).1 hxe⟩, heB, hxe, heP⟩
        · rintro ⟨B, ⟨hB, _⟩, heB, hxe, heP⟩
          exact ⟨⟨heP, Finset.mem_biUnion.mpr ⟨B, hB, heB⟩⟩, hxe⟩
      · simp only [sideBlocks, oppEdges, oppBlocks, ↓reduceIte, Epos, Eneg]
        constructor
        · rintro ⟨⟨heP, heN⟩, hxe⟩
          rcases Finset.mem_biUnion.mp heP with ⟨A, hA, heA⟩
          exact ⟨A, ⟨hA, (mem_cliqueEdges_iff.mp heA).1 hxe⟩, heA, hxe, heN⟩
        · rintro ⟨A, ⟨hA, _⟩, heA, hxe, heN⟩
          exact ⟨⟨Finset.mem_biUnion.mpr ⟨A, hA, heA⟩, heN⟩, hxe⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun A hA => ?_
      have hAs := (Finset.mem_filter.mp hA).1
      have hxA := (Finset.mem_filter.mp hA).2
      have htot := td.cliqueEdges_deg (td.sideBlocks_card_q hAs) hxA
      have hd : Disjoint ((cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side))
          ((cliqueEdges A).filter (fun e => x ∈ e ∧ e ∈ td.oppEdges side)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hu : (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side) ∪
          (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∈ td.oppEdges side) =
          (cliqueEdges A).filter (x ∈ ·) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsum := Finset.card_union_of_disjoint hd
      rw [hu, htot] at hsum
      change td.d = td.uCount x side A + _ at hsum
      omega
    · intro A₁ h1 A₂ h2 hne
      rw [Finset.mem_coe] at h1 h2
      dsimp only [Function.onFun]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (td.sideBlocks_edge_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
  exact (hside true).trans (hside false).symm

/-- Global sum of `uCount` over all residual incidences equals `4 * P`! -/
lemma sum_all_uCount_eq_four_P :
    (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, td.uCount x p.1 p.2) = 4 * td.P := by
  have hside : ∀ side : Bool,
      (∑ A ∈ td.sideBlocks side, ∑ x ∈ A, td.uCount x side A) = 2 * td.P := by
    intro side
    -- For each `A ∈ sideBlocks side`, `∑ x ∈ A, uCount x side A = 2 * |(cliqueEdges A) \ oppEdges side|`!
    have hper : ∀ A ∈ td.sideBlocks side,
        (∑ x ∈ A, td.uCount x side A) = 2 * ((cliqueEdges A).filter (· ∉ td.oppEdges side)).card := by
      intro A _
      calc ∑ x ∈ A, ((cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side)).card
          = ∑ x ∈ A, ∑ e ∈ (cliqueEdges A).filter (· ∉ td.oppEdges side), if x ∈ e then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => by
              rw [← Finset.card_filter]; congr 1; ext e; simp only [Finset.mem_filter]; tauto
        _ = ∑ e ∈ (cliqueEdges A).filter (· ∉ td.oppEdges side), ∑ x ∈ A, if x ∈ e then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ _e ∈ (cliqueEdges A).filter (· ∉ td.oppEdges side), 2 :=
            Finset.sum_congr rfl fun e he => by
              rw [← Finset.card_filter]
              have hcl := mem_cliqueEdges_iff.mp (Finset.mem_filter.mp he).1
              have hfeq : A.filter (· ∈ e) = e := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hcl.1 h, h⟩⟩
              rw [hfeq, hcl.2]
        _ = 2 * ((cliqueEdges A).filter (· ∉ td.oppEdges side)).card := by simp [mul_comm]
    rw [Finset.sum_congr rfl hper, ← Finset.mul_sum]
    congr 1
    rw [← Finset.card_biUnion (fun A₁ h1 A₂ h2 hne => by
      rw [Finset.mem_coe] at h1 h2
      dsimp only [Function.onFun]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (td.sideBlocks_edge_disj h1 h2 hne))]
    cases side
    · have hEq : td.R₂.biUnion (fun B => (cliqueEdges B).filter (· ∉ td.Epos)) = td.Estart := by
        ext e; simp only [Estart, Eneg, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]; tauto
      simpa [sideBlocks, oppEdges, oppBlocks, Epos, P] using congrArg Finset.card hEq
    · have hEq : td.R₁.biUnion (fun A => (cliqueEdges A).filter (· ∉ td.Eneg)) = td.Eend := by
        ext e; simp only [Eend, Epos, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]; tauto
      simpa [sideBlocks, oppEdges, oppBlocks, Eneg, td.card_Eend_eq_P] using congrArg Finset.card hEq
  have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  rw [resBlocks, Finset.sum_union hd,
    Finset.sum_image (fun _ _ _ _ h => by injection h),
    Finset.sum_image (fun _ _ _ _ h => by injection h)]
  have h1 := hside true
  have h2 := hside false
  simp only [sideBlocks, ↓reduceIte, Bool.false_eq_true] at h1 h2
  dsimp only
  rw [h1, h2]; ring

/-- Key intersection-vs-`(h + u)` bound: if `B₀ ∈ oppBlocks side` satisfies `R₀ = A ∩ B₀`,
then every `y ∈ A \ B₀` satisfies `|A ∩ B₀| ≤ h(y, side, A) + u(y, side, A)`! -/
lemma inter_le_hCount_add_uCount {side : Bool} {A B₀ : Finset V}
    (hA : A ∈ td.sideBlocks side) (hB₀ : B₀ ∈ td.oppBlocks side)
    {y : V} (hyA : y ∈ A) (hyNotB₀ : y ∉ B₀) :
    (A ∩ B₀).card ≤ td.hCount y side A + td.uCount y side A := by
  classical
  -- Map each `z ∈ A ∩ B₀` to either `{y, z}` (if unmatched, contributing to `uCount`) or its unique
  -- opposite block `B ∈ oppBlocks side` covering `{y, z}` (contributing to `hCount`)!
  let R0 := A ∩ B₀
  let R0_u := R0.filter (fun z => ({y, z} : Finset V) ∉ td.oppEdges side)
  let R0_m := R0.filter (fun z => ({y, z} : Finset V) ∈ td.oppEdges side)
  have hsplit : R0_u.card + R0_m.card = R0.card := by
    have hd : Disjoint R0_u R0_m := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : R0_u ∪ R0_m = R0 := by ext z; simp only [R0_u, R0_m, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  -- `R0_u.card ≤ uCount y side A`:
  have hle_u : R0_u.card ≤ td.uCount y side A := by
    have himg : R0_u.image (fun z => ({y, z} : Finset V)) ⊆
        (cliqueEdges A).filter (fun e => y ∈ e ∧ e ∉ td.oppEdges side) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
      rcases Finset.mem_filter.mp hz with ⟨hzR0, hnot⟩
      have hyz : y ≠ z := fun h => hyNotB₀ (h ▸ (Finset.mem_inter.mp hzR0).2)
      exact Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hyA, (Finset.mem_inter.mp hzR0).1, hyz⟩, by simp, hnot⟩
    have hinj : Set.InjOn (fun z => ({y, z} : Finset V)) ↑R0_u := by
      intro z₁ h1 z₂ h2 heq
      rw [Finset.mem_coe] at h1
      have hne1 : z₁ ≠ y := fun h => hyNotB₀ (h ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2)
      dsimp only at heq
      have hm : z₁ ∈ ({y, z₂} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hne1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  -- `R0_m.card ≤ hCount y side A`: for each `z ∈ R0_m`, pick `B(z) ∈ oppBlocks side` covering `{y, z}`!
  -- `B(z₁) = B(z₂)` with `z₁ ≠ z₂` implies `{z₁, z₂} ⊆ B(z₁) ∩ B₀`, forcing `B(z₁) = B₀`, contradicting `y ∉ B₀`!
  have hexB : ∀ z ∈ R0_m, ∃ B ∈ td.oppBlocks side, y ∈ B ∧ z ∈ B ∧ 2 ≤ (A ∩ B).card := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzR0, hm⟩
    rcases Finset.mem_biUnion.mp hm with ⟨B, hB, heB⟩
    have hyB : y ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
    have hzB : z ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
    have hyz : y ≠ z := fun h => hyNotB₀ (h ▸ (Finset.mem_inter.mp hzR0).2)
    have h2 : 2 ≤ (A ∩ B).card := by
      have hsub : ({y, z} : Finset V) ⊆ A ∩ B := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hzR0).1, hzB⟩
      exact (Finset.card_pair hyz).symm ▸ Finset.card_le_card hsub
    exact ⟨B, hB, hyB, hzB, h2⟩
  let fB (z : V) : Finset V := if h : z ∈ R0_m then Classical.choose (hexB z h) else ∅
  have hfB_mem : R0_m.image fB ⊆ (td.oppBlocks side).filter (fun B => y ∈ B ∧ 2 ≤ (A ∩ B).card) := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨z, hz, rfl⟩
    simp only [fB, hz, ↓reduceDIte]
    have hs := Classical.choose_spec (hexB z hz)
    exact Finset.mem_filter.mpr ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hfB_inj : Set.InjOn fB ↑R0_m := by
    intro z₁ h1 z₂ h2 heq
    rw [Finset.mem_coe] at h1 h2
    by_contra hne
    have hs1 := Classical.choose_spec (hexB z₁ h1)
    have hs2 := Classical.choose_spec (hexB z₂ h2)
    have hBeq : Classical.choose (hexB z₁ h1) = Classical.choose (hexB z₂ h2) := by
      simpa only [fB, h1, h2, ↓reduceDIte] using heq
    let B₁ := Classical.choose (hexB z₁ h1)
    have hz1B : z₁ ∈ B₁ := hs1.2.2.1
    have hz2B : z₂ ∈ B₁ := by change z₂ ∈ Classical.choose (hexB z₁ h1); rw [hBeq]; exact hs2.2.2.1
    have hBneB0 : B₁ ≠ B₀ := fun h => hyNotB₀ (h ▸ hs1.2.1)
    have hdisj_opp : Disjoint (cliqueEdges B₁) (cliqueEdges B₀) := by
      cases side
      · exact td.hT₁.2.2 B₁ (Finset.mem_sdiff.mp hs1.1).1 B₀ (Finset.mem_sdiff.mp hB₀).1 hBneB0
      · exact td.hT₂.2.2 B₁ (Finset.mem_sdiff.mp hs1.1).1 B₀ (Finset.mem_sdiff.mp hB₀).1 hBneB0
    exact Finset.disjoint_left.mp hdisj_opp
      (pair_mem_cliqueEdges_iff.mpr ⟨hz1B, hz2B, hne⟩)
      (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2,
        (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2, hne⟩)
  have hle_m : R0_m.card ≤ td.hCount y side A := by
    rw [← Finset.card_image_of_injOn hfB_inj]
    exact Finset.card_le_card hfB_mem
  change R0.card ≤ td.hCount y side A + td.uCount y side A
  omega

/-- **Section 4.3 Residual Discharging for All `q ≥ 7` (`b > 0`):**
  `4 * |X| ≤ 2 * (d * b + P) + |Bstar1| + |Bstar2|`! -/
theorem residual_discharging_ge_seven (hq7 : 7 ≤ q) (_hb : 0 < td.b) :
    4 * td.X.card ≤ 2 * (td.d * td.b + td.P) + td.Bstar1.card + td.Bstar2.card := by
  classical
  have hd6 : 6 ≤ td.d := by dsimp [TradeData.d]; omega
  -- Initial rational credit `cInit x side A = 1 - 4 / sTot x + uCount x side A / 2`:
  let cInit (x : V) (side : Bool) (A : Finset V) : ℚ :=
    1 - 4 / (td.sTot x : ℚ) + (td.uCount x side A : ℚ) / 2
  -- Redistributed rational credit `cFin x side A`:
  -- Keep `cInit` at singletons (`sTot = 1`) and balanced vertices (`s1 = s2`);
  -- at unbalanced vertices (`s1 ≠ s2`, `sTot ≥ 2`), set `1` if `u = d` else `1/2`!
  let cFin (x : V) (side : Bool) (A : Finset V) : ℚ :=
    if td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x then
      if td.uCount x side A = td.d then 1 else 1 / 2
    else cInit x side A
  -- Step 1: At every `x ∈ td.X`, `∑_{(side, A) at x} cFin ≤ ∑_{(side, A) at x} cInit`!
  have hvertex_le : ∀ x ∈ td.X,
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cFin x p.1 p.2) ≤
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cInit x p.1 p.2) := by
    intro x hx
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · -- Unbalanced `s ≥ 2`: compare `∑ cFin = s/2 + z/2` vs `∑ cInit = s - 4 + (∑ u)/2`!
      let Ix := td.resBlocks.filter (fun p => x ∈ p.2)
      have hIx_split : Ix = (td.R₁.filter (x ∈ ·)).image (fun A => (true, A)) ∪
          (td.R₂.filter (x ∈ ·)).image (fun B => (false, B)) := by
        ext ⟨side, A⟩; cases side <;> simp [Ix, resBlocks]
      have hd_Ix : Disjoint ((td.R₁.filter (x ∈ ·)).image (fun A => (true, A)))
          ((td.R₂.filter (x ∈ ·)).image (fun B => (false, B))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hIx_card : Ix.card = td.sTot x := by
        rw [hIx_split, Finset.card_union_of_disjoint hd_Ix,
          Finset.card_image_of_injective _ (fun _ _ h => by injection h),
          Finset.card_image_of_injective _ (fun _ _ h => by injection h), sTot, s1, s2]
      let sumU : ℕ := ∑ p ∈ Ix, td.uCount x p.1 p.2
      let zCnt : ℕ := (Ix.filter (fun p => td.uCount x p.1 p.2 = td.d)).card
      -- Bound `sumU`:
      -- (a) `sumU ≥ d * zCnt` (each `u = d` term contributes `d`):
      have hsumU_z : td.d * zCnt ≤ sumU := by
        calc td.d * zCnt = ∑ _p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = td.d), td.d := by simp [zCnt, mul_comm]
          _ = ∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = td.d), td.uCount x p.1 p.2 :=
              Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.symm
          _ ≤ ∑ p ∈ Ix, td.uCount x p.1 p.2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      -- (b) `sumU ≥ d * |s1 - s2|`:
      have hsumU_diff : ∀ j : ℕ, (td.s1 x = td.s2 x + j ∨ td.s2 x = td.s1 x + j) → td.d * j ≤ sumU := by
        intro j hj
        have hbal := td.matched_sum_balanced x
        have h1_le : ∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A ≤ td.d * td.s1 x := by
          calc ∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A
              ≤ ∑ _A ∈ td.R₁.filter (x ∈ ·), td.d := Finset.sum_le_sum fun A hA =>
                td.uCount_le_d (side := true) (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
            _ = td.d * td.s1 x := by simp [s1, mul_comm]
        have h2_le : ∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B ≤ td.d * td.s2 x := by
          calc ∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B
              ≤ ∑ _B ∈ td.R₂.filter (x ∈ ·), td.d := Finset.sum_le_sum fun B hB =>
                td.uCount_le_d (side := false) (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2
            _ = td.d * td.s2 x := by simp [s2, mul_comm]
        have hsub1 : (∑ A ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A)) +
            (∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A) = td.d * td.s1 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ A ∈ td.R₁.filter (x ∈ ·), ((td.d - td.uCount x true A) + td.uCount x true A)
              = ∑ _A ∈ td.R₁.filter (x ∈ ·), td.d := Finset.sum_congr rfl fun A hA =>
                Nat.sub_add_cancel (td.uCount_le_d (side := true) (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
            _ = td.d * td.s1 x := by simp [s1, mul_comm]
        have hsub2 : (∑ B ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B)) +
            (∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B) = td.d * td.s2 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ B ∈ td.R₂.filter (x ∈ ·), ((td.d - td.uCount x false B) + td.uCount x false B)
              = ∑ _B ∈ td.R₂.filter (x ∈ ·), td.d := Finset.sum_congr rfl fun B hB =>
                Nat.sub_add_cancel (td.uCount_le_d (side := false) (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2)
            _ = td.d * td.s2 x := by simp [s2, mul_comm]
        have hsumU_eq : sumU = (∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A) +
            (∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B) := by
          dsimp only [sumU]
          rw [hIx_split, Finset.sum_union hd_Ix,
            Finset.sum_image (fun _ _ _ _ h => by injection h),
            Finset.sum_image (fun _ _ _ _ h => by injection h)]
        rcases hj with h | h
        · rw [h, mul_add] at hsub1; omega
        · rw [h, mul_add] at hsub2; omega
      have h8_le : 8 + zCnt ≤ td.sTot x + sumU := by
        by_cases hs2 : td.sTot x = 2
        · -- `sTot = 2` and `s1 ≠ s2` ⇒ difference is `j = 2`, so `sumU ≥ 2 * d ≥ 12`, and `zCnt ≤ 2`!
          have hzle : zCnt ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hIx_card, hs2])
          have hdiff2 : td.s1 x = td.s2 x + 2 ∨ td.s2 x = td.s1 x + 2 := by unfold sTot at hs2; omega
          have h2d := hsumU_diff 2 hdiff2
          omega
        · -- `sTot ≥ 3` and `s1 ≠ s2` ⇒ difference `j ≥ 1`, so `sumU ≥ max(d, d * zCnt) ≥ 5 + zCnt`!
          have hge3 : 3 ≤ td.sTot x := by omega
          have h1d : td.d ≤ sumU := by
            by_cases hgt : td.s2 x < td.s1 x
            · have := hsumU_diff (td.s1 x - td.s2 x) (Or.inl (by omega))
              have hpos : 1 ≤ td.s1 x - td.s2 x := by omega
              nlinarith
            · have := hsumU_diff (td.s2 x - td.s1 x) (Or.inr (by omega))
              have hpos : 1 ≤ td.s2 x - td.s1 x := by omega
              nlinarith
          by_cases hz0 : zCnt = 0
          · omega
          · have hz1 : 1 ≤ zCnt := by omega
            nlinarith
      -- Compute both sums explicitly in `ℚ`!
      have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (td.sTot x : ℚ) / 2 + (zCnt : ℚ) / 2 := by
        have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (1 / 2 : ℚ) + if td.uCount x p.1 p.2 = td.d then (1 / 2 : ℚ) else 0 := by
          intro p _; dsimp only [cFin]; split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, hIx_card,
          ← Finset.sum_filter, Finset.sum_const]
        change (td.sTot x : ℚ) * (1 / 2) + (zCnt : ℚ) * (1 / 2) = _
        ring
      have hrhs : (∑ p ∈ Ix, cInit x p.1 p.2) = (td.sTot x : ℚ) - 4 + (sumU : ℚ) / 2 := by
        have hspos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by omega : td.sTot x ≠ 0)
        simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hIx_card,
          nsmul_eq_mul, mul_one, mul_div_cancel₀ _ hspos, ← Finset.sum_div]
        have hcast : (∑ p ∈ Ix, (td.uCount x p.1 p.2 : ℚ)) = (sumU : ℚ) := by simp [sumU]
        rw [hcast]
      change (∑ p ∈ Ix, cFin x p.1 p.2) ≤ ∑ p ∈ Ix, cInit x p.1 p.2
      rw [hlhs, hrhs]
      have h8q : (8 : ℚ) + (zCnt : ℚ) ≤ (td.sTot x : ℚ) + (sumU : ℚ) := by exact_mod_cast h8_le
      linarith
    · -- Singleton or balanced: `cFin = cInit`!
      refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp [cFin, hunb]
  -- Step 2: Four universal lower bounds on `cFin x side A`!
  have hcFin_nonneg : ∀ x ∈ td.X, ∀ side A, A ∈ td.sideBlocks side → x ∈ A → 0 ≤ cFin x side A := by
    intro x hx side A hA hxA
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      by_cases hs1 : td.sTot x = 1
      · -- Singleton: `uCount = d ≥ 6`, so `1 - 4/1 + d/2 ≥ 0`!
        have hu_d : td.uCount x side A = td.d := by
          have hopp0 : (td.oppBlocks side).filter (x ∈ ·) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
            have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
            have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, hB⟩
            cases side <;> (simp only [sideBlocks, oppBlocks, sTot, s1, s2, Bool.false_eq_true, ↓reduceIte] at h1 h2 hs1; omega)
          have hm0 : td.d - td.uCount x side A = 0 := by
            rw [td.matched_deg_eq_sum hA hxA]
            refine Finset.sum_eq_zero fun B hB => ?_
            exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩)
              (hopp0 ▸ Finset.notMem_empty B)
          have hle := td.uCount_le_d hA hxA; omega
        rw [hs1, hu_d]; have hdq : (6 : ℚ) ≤ (td.d : ℚ) := by exact_mod_cast hd6
        norm_num; linarith
      · -- Balanced `sTot = 2k ≥ 2`:
        have hbal : td.s1 x = td.s2 x := by have := td.sTot_pos_of_mem_X hx; omega
        have hs_ge2 : 2 ≤ td.sTot x := by have := td.sTot_pos_of_mem_X hx; omega
        by_cases hs2 : td.sTot x = 2
        · -- `s1 = s2 = 1`: unique opposite block shares `≤ q - 2` vertices, so `u ≥ 2`, `cInit = u/2 - 1 ≥ 0`!
          have hs1_1 : td.s1 x = 1 ∧ td.s2 x = 1 := by unfold sTot at hs2; omega
          have hu2 : 2 ≤ td.uCount x side A := by
            have hm := td.matched_deg_eq_sum hA hxA
            have hle1 : ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card ≤ 1 := by
              have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
                  (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
              have hc : ((td.oppBlocks side).filter (x ∈ ·)).card = 1 := by
                cases side
                · exact hs1_1.1
                · exact hs1_1.2
              exact (Finset.card_le_card hsub).trans hc.le
            have hsum_le : ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1) ≤ q - 3 := by
              calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                  ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), (q - 3) :=
                    Finset.sum_le_sum fun B hB => by
                      have := td.residual_inter_le hA (Finset.mem_filter.mp hB).1; omega
                _ = ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card * (q - 3) := by simp
                _ ≤ 1 * (q - 3) := Nat.mul_le_mul_right _ hle1
                _ = q - 3 := one_mul _
            have hdu : td.d - td.uCount x side A ≤ q - 3 := hm ▸ hsum_le
            unfold d at hdu; omega
          rw [hs2]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
          norm_num; linarith
        · -- `sTot ≥ 4`: `1 - 4 / sTot ≥ 0`!
          have hs4 : (4 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 4 ≤ td.sTot x)
          have hdiv : 4 / (td.sTot x : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hs4
          have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
          linarith
  have hcFin_u_eq_d : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      td.uCount x side A = td.d → 1 ≤ cFin x side A := by
    intro x _ hs2 side A _ _ hud
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · simp [cFin, hunb, hud]
    · simp only [cFin, hunb, ↓reduceIte, cInit, hud]
      have hs2q : (2 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast hs2
      have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hdq : (6 : ℚ) ≤ (td.d : ℚ) := by exact_mod_cast hd6
      linarith
  have hcFin_half : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      (4 ≤ td.hCount x side A + td.uCount x side A ∨ (2 ≤ td.hCount x side A ∧ 1 ≤ td.uCount x side A)) →
      (1 / 2 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A _ _ hcond
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hbal : td.s1 x = td.s2 x := by omega
      have hle_s : td.hCount x side A ≤ td.s1 x := by
        have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
            (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
        have hc := Finset.card_le_card hsub
        cases side
        · exact hc
        · change td.hCount x true A ≤ td.s2 x at hc; omega
      by_cases hs_eq2 : td.sTot x = 2
      · have hs1_1 : td.s1 x = 1 := by unfold sTot at hs_eq2; omega
        have hu3 : 3 ≤ td.uCount x side A := by omega
        rw [hs_eq2]; have huq : (3 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu3
        norm_num; linarith
      · by_cases hs_eq4 : td.sTot x = 4
        · have hs1_2 : td.s1 x = 2 := by unfold sTot at hs_eq4; omega
          have hu1 : 1 ≤ td.uCount x side A := by omega
          rw [hs_eq4]; have huq : (1 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu1
          norm_num; linarith
        · by_cases hs_eq6 : td.sTot x = 6
          · have hs1_3 : td.s1 x = 3 := by unfold sTot at hs_eq6; omega
            have hu1 : 1 ≤ td.uCount x side A := by omega
            rw [hs_eq6]; have huq : (1 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu1
            norm_num; linarith
          · have hs8 : (8 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 8 ≤ td.sTot x)
            have hdiv : 4 / (td.sTot x : ℚ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
            linarith
  have hcFin_third : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      6 ≤ 2 * td.hCount x side A + td.uCount x side A → (1 / 3 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A _ _ h6
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hbal : td.s1 x = td.s2 x := by omega
      have hle_s : td.hCount x side A ≤ td.s1 x := by
        have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
            (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
        have hc := Finset.card_le_card hsub
        cases side
        · exact hc
        · change td.hCount x true A ≤ td.s2 x at hc; omega
      by_cases hs_eq2 : td.sTot x = 2
      · have hs1_1 : td.s1 x = 1 := by unfold sTot at hs_eq2; omega
        have hu4 : 4 ≤ td.uCount x side A := by omega
        rw [hs_eq2]; have huq : (4 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu4
        norm_num; linarith
      · by_cases hs_eq4 : td.sTot x = 4
        · have hs1_2 : td.s1 x = 2 := by unfold sTot at hs_eq4; omega
          have hu2 : 2 ≤ td.uCount x side A := by omega
          rw [hs_eq4]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
          norm_num; linarith
        · have hs6 : (6 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 6 ≤ td.sTot x)
          have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
          linarith
  -- Step 3: Every residual block `p = (side, A) ∈ resBlocks` gets total credit + designated bonus `≥ 1`!
  have hblock_ge1 : ∀ p ∈ td.resBlocks,
      (1 : ℚ) ≤ (∑ x ∈ p.2, cFin x p.1 p.2) + if 2 ≤ (p.2 ∩ td.singletons).card then 1 else 0 := by
    rintro ⟨side, A⟩ hp
    have hA : A ∈ td.sideBlocks side := td.mem_resBlocks_iff.mp hp
    have hAc : A.card = q := td.sideBlocks_card_q hA
    have hnonneg : ∀ x ∈ A, 0 ≤ cFin x side A := fun x hx =>
      hcFin_nonneg x (td.sideBlocks_sub_X hA hx) side A hA hx
    by_cases hstar : 2 ≤ (A ∩ td.singletons).card
    · simp only [hstar, ↓reduceIte]
      have h0 : 0 ≤ ∑ x ∈ A, cFin x side A := Finset.sum_nonneg hnonneg
      linarith
    · simp only [hstar, ↓reduceIte, add_zero]
      have hsing_le1 : (A ∩ td.singletons).card ≤ 1 := by omega
      have hns_s2 : ∀ x ∈ A \ td.singletons, 2 ≤ td.sTot x := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxns⟩
        have hxX := td.sideBlocks_sub_X hA hxA
        have hpos := td.sTot_pos_of_mem_X hxX
        have hne1 : td.sTot x ≠ 1 := fun h1 => hxns (Finset.mem_filter.mpr ⟨hxX, h1⟩)
        omega
      by_cases hex4 : ∃ B₀ ∈ td.oppBlocks side, 4 ≤ (A ∩ B₀).card
      · -- Some opposite block `B₀` meets `A` in `4 ≤ r ≤ q - 2` vertices!
        obtain ⟨B₀, hB₀, hr4⟩ := hex4
        have hr_le : (A ∩ B₀).card ≤ q - 2 := td.residual_inter_le hA hB₀
        have hout_card : (A \ B₀).card ≥ 2 := by
          have := Finset.card_sdiff_add_card_inter A B₀; omega
        let outNS := (A \ B₀) \ td.singletons
        by_cases h2ns : 2 ≤ outNS.card
        · -- At least 2 nonsingletons `y₁ ≠ y₂` in `A \ B₀`: each gets `≥ 1/2`!
          obtain ⟨y₁, hy₁, y₂, hy₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < outNS.card)
          have hsub : ({y₁, y₂} : Finset V) ⊆ A := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy₁).1).1
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy₂).1).1
          have hc1 : (1 / 2 : ℚ) ≤ cFin y₁ side A := by
            rcases Finset.mem_sdiff.mp hy₁ with ⟨hy1o, hy1ns⟩
            rcases Finset.mem_sdiff.mp hy1o with ⟨hy1A, hy1nB⟩
            have h4 := hr4.trans (td.inter_le_hCount_add_uCount hA hB₀ hy1A hy1nB)
            exact hcFin_half y₁ (td.sideBlocks_sub_X hA hy1A)
              (hns_s2 y₁ (Finset.mem_sdiff.mpr ⟨hy1A, hy1ns⟩)) side A hA hy1A (Or.inl h4)
          have hc2 : (1 / 2 : ℚ) ≤ cFin y₂ side A := by
            rcases Finset.mem_sdiff.mp hy₂ with ⟨hy2o, hy2ns⟩
            rcases Finset.mem_sdiff.mp hy2o with ⟨hy2A, hy2nB⟩
            have h4 := hr4.trans (td.inter_le_hCount_add_uCount hA hB₀ hy2A hy2nB)
            exact hcFin_half y₂ (td.sideBlocks_sub_X hA hy2A)
              (hns_s2 y₂ (Finset.mem_sdiff.mpr ⟨hy2A, hy2ns⟩)) side A hA hy2A (Or.inl h4)
          calc (1 : ℚ) ≤ cFin y₁ side A + cFin y₂ side A := by linarith
            _ = ∑ x ∈ ({y₁, y₂} : Finset V), cFin x side A := (Finset.sum_pair (f := fun x => cFin x side A) hne12).symm
            _ ≤ ∑ x ∈ A, cFin x side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hnonneg x hx
        · -- Unique nonsingleton `y ∈ A \ B₀` and unique singleton `z_s ∈ A \ B₀` (`r = q - 2`)!
          have hsing_out : ((A \ B₀) ∩ td.singletons).card ≤ 1 :=
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans hsing_le1
          have hsplit_o := Finset.card_sdiff_add_card_inter (A \ B₀) td.singletons
          change outNS.card + ((A \ B₀) ∩ td.singletons).card = (A \ B₀).card at hsplit_o
          have hns1 : outNS.card = 1 := by omega
          have hzs1 : ((A \ B₀) ∩ td.singletons).card = 1 := by omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hns1
          obtain ⟨zs, hzs⟩ := Finset.card_eq_one.mp hzs1
          have hy_mem : y ∈ outNS := by rw [hy]; simp
          have hzs_mem : zs ∈ (A \ B₀) ∩ td.singletons := by rw [hzs]; simp
          rcases Finset.mem_sdiff.mp hy_mem with ⟨hyo, hyns⟩
          rcases Finset.mem_sdiff.mp hyo with ⟨hyA, hynB⟩
          rcases Finset.mem_inter.mp hzs_mem with ⟨hzso, hzsSing⟩
          rcases Finset.mem_sdiff.mp hzso with ⟨hzsA, hzsnB⟩
          have hy_s2 : 2 ≤ td.sTot y := hns_s2 y (Finset.mem_sdiff.mpr ⟨hyA, hyns⟩)
          by_cases huy : td.uCount y side A = td.d
          · have hc1 := hcFin_u_eq_d y (td.sideBlocks_sub_X hA hyA) hy_s2 side A hA hyA huy
            exact hc1.trans (Finset.single_le_sum hnonneg hyA)
          · -- `y` has a matched edge `{y, x}` in `A`, and `x` MUST lie in `A ∩ B₀`!
            have hule := td.uCount_le_d hA hyA
            have hm_pos : 0 < td.d - td.uCount y side A := by omega
            have hm_eq := td.matched_deg_eq_sum hA hyA
            rw [hm_eq] at hm_pos
            obtain ⟨B₁, hB₁, hB₁pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hm_pos)
            rcases Finset.mem_filter.mp hB₁ with ⟨hB₁opp, hyB₁, h2AB1⟩
            have hyAB1 : y ∈ A ∩ B₁ := Finset.mem_inter.mpr ⟨hyA, hyB₁⟩
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyAB1]; omega : 0 < ((A ∩ B₁).erase y).card)
            rcases Finset.mem_erase.mp hx with ⟨hxy, hxAB1⟩
            rcases Finset.mem_inter.mp hxAB1 with ⟨hxA, hxB₁⟩
            -- `x ≠ zs` (since `zs` is a singleton, it cannot belong to `B₁ ∈ oppBlocks side`!)
            have hxzs : x ≠ zs := by
              intro h; subst h
              have htot1 := (Finset.mem_filter.mp hzsSing).2
              have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
              have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B₁, Finset.mem_filter.mpr ⟨hB₁opp, hxB₁⟩⟩
              cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2 htot1; omega)
            -- Hence `x ∈ B₀` (since `A \ B₀ = {y, zs}`)!
            have hxB₀ : x ∈ B₀ := by
              by_contra hxnB
              have hxout : x ∈ A \ B₀ := Finset.mem_sdiff.mpr ⟨hxA, hxnB⟩
              by_cases hxSing : x ∈ td.singletons
              · have : x ∈ (A \ B₀) ∩ td.singletons := Finset.mem_inter.mpr ⟨hxout, hxSing⟩
                rw [hzs, Finset.mem_singleton] at this; exact hxzs this
              · have : x ∈ outNS := Finset.mem_sdiff.mpr ⟨hxout, hxSing⟩
                rw [hy, Finset.mem_singleton] at this; exact hxy this
            -- At `x ∈ A ∩ B₀`: `B₀ ≠ B₁` (since `y ∈ B₁ \ B₀`), so `hCount x side A ≥ 2`!
            have hB01 : B₀ ≠ B₁ := fun h => hynB (h ▸ hyB₁)
            have hhx : 2 ≤ td.hCount x side A := by
              have hsub : ({B₀, B₁} : Finset (Finset V)) ⊆ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) := by
                intro B hB; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
                rcases hB with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hB₀, hxB₀, by omega⟩
                · exact Finset.mem_filter.mpr ⟨hB₁opp, hxB₁, h2AB1⟩
              exact (Finset.card_pair hB01).symm ▸ Finset.card_le_card hsub
            -- And edge `{x, zs}` is unmatched at `x` (since `zs` is a singleton), so `uCount x side A ≥ 1`!
            have hux : 1 ≤ td.uCount x side A := by
              refine Finset.card_pos.mpr ⟨{x, zs}, Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hxA, hzsA, hxzs⟩, by simp, ?_⟩⟩
              intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨B, hBopp, heB⟩
              have hzsB : zs ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
              have htot1 := (Finset.mem_filter.mp hzsSing).2
              have h1 : 1 ≤ ((td.sideBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hzsA⟩⟩
              have h2 : 1 ≤ ((td.oppBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBopp, hzsB⟩⟩
              cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2 htot1; omega)
            have hx_s2 : 2 ≤ td.sTot x := by
              have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
              have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hxB₀⟩⟩
              cases side <;> (simp only [sideBlocks, oppBlocks, sTot, s1, s2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢; omega)
            have hcy : (1 / 2 : ℚ) ≤ cFin y side A :=
              hcFin_half y (td.sideBlocks_sub_X hA hyA) hy_s2 side A hA hyA
                (Or.inl (hr4.trans (td.inter_le_hCount_add_uCount hA hB₀ hyA hynB)))
            have hcx : (1 / 2 : ℚ) ≤ cFin x side A :=
              hcFin_half x (td.sideBlocks_sub_X hA hxA) hx_s2 side A hA hxA (Or.inr ⟨hhx, hux⟩)
            have hsub : ({x, y} : Finset V) ⊆ A := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
            calc (1 : ℚ) ≤ cFin x side A + cFin y side A := by linarith
              _ = ∑ w ∈ ({x, y} : Finset V), cFin w side A := (Finset.sum_pair (f := fun w => cFin w side A) hxy).symm
              _ ≤ ∑ w ∈ A, cFin w side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonneg w hw
      · -- Every opposite block `B` meets `A` in `≤ 3` points: every nonsingleton in `A` (`≥ 6` of them) gets `≥ 1/3`!
        push Not at hex4
        have hns_card : 6 ≤ (A \ td.singletons).card := by
          have := Finset.card_sdiff_add_card_inter A td.singletons; omega
        have hper_ns : ∀ x ∈ A \ td.singletons, (1 / 3 : ℚ) ≤ cFin x side A := by
          intro x hx
          have hxA := (Finset.mem_sdiff.mp hx).1
          have hm := td.matched_deg_eq_sum hA hxA
          have h2h : td.d - td.uCount x side A ≤ 2 * td.hCount x side A := by
            rw [hm]
            calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 2 :=
                  Finset.sum_le_sum fun B hB => by
                    have hlt4 := hex4 B (Finset.mem_filter.mp hB).1; omega
              _ = 2 * td.hCount x side A := by simp [hCount, mul_comm]
          exact hcFin_third x (td.sideBlocks_sub_X hA hxA) (hns_s2 x hx) side A hA hxA (by omega)
        calc (1 : ℚ) ≤ ((A \ td.singletons).card : ℚ) * (1 / 3) := by
              have h6q : (6 : ℚ) ≤ ((A \ td.singletons).card : ℚ) := by exact_mod_cast hns_card
              linarith
          _ = ∑ _x ∈ A \ td.singletons, (1 / 3 : ℚ) := by simp
          _ ≤ ∑ x ∈ A \ td.singletons, cFin x side A := Finset.sum_le_sum hper_ns
          _ ≤ ∑ x ∈ A, cFin x side A :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => hnonneg x hx
  -- Step 4: Sum `hblock_ge1` over all `2b` residual blocks and compare with `hvertex_le`!
  have hsum_blocks := Finset.sum_le_sum hblock_ge1
  rw [Finset.sum_const, td.resBlocks_card, nsmul_eq_mul, mul_one, Finset.sum_add_distrib] at hsum_blocks
  -- Evaluate the bonus sum = `Bstar1.card + Bstar2.card`:
  have hbonus : (∑ p ∈ td.resBlocks, if 2 ≤ (p.2 ∩ td.singletons).card then (1 : ℚ) else 0) =
      (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by
    have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [resBlocks, Finset.sum_union hd,
      Finset.sum_image (fun _ _ _ _ h => by injection h),
      Finset.sum_image (fun _ _ _ _ h => by injection h),
      Finset.sum_boole, Finset.sum_boole]
    rfl
  -- Swap double sum of `cFin` and `cInit` between blocks and vertices `x ∈ td.X`!
  have hswap : ∀ f : V → Bool → Finset V → ℚ,
      (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, f x p.1 p.2) =
      (∑ x ∈ td.X, ∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), f x p.1 p.2) := by
    intro f
    calc ∑ p ∈ td.resBlocks, ∑ x ∈ p.2, f x p.1 p.2
        = ∑ p ∈ td.resBlocks, ∑ x ∈ td.X, if x ∈ p.2 then f x p.1 p.2 else 0 :=
          Finset.sum_congr rfl fun p hp => by
            rw [← Finset.sum_filter]
            have hfeq : td.X.filter (· ∈ p.2) = p.2 := by
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨td.sideBlocks_sub_X (td.mem_resBlocks_iff.mp hp) h, h⟩⟩
            rw [hfeq]
      _ = ∑ x ∈ td.X, ∑ p ∈ td.resBlocks, if x ∈ p.2 then f x p.1 p.2 else 0 := Finset.sum_comm
      _ = ∑ x ∈ td.X, ∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), f x p.1 p.2 :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
  have hfin_le_init : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) ≤
      (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) := by
    rw [hswap cFin, hswap cInit]
    exact Finset.sum_le_sum hvertex_le
  -- Compute `∑ p ∈ resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2 = 2 * q * b - 4 * X.card + 2 * P`!
  have hinit_val : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
      2 * (q : ℚ) * (td.b : ℚ) - 4 * (td.X.card : ℚ) + 2 * (td.P : ℚ) := by
    have h1 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
        (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) -
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) +
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ) / 2) := by
      simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1]
    have hterm1 : (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) = 2 * (q : ℚ) * (td.b : ℚ) := by
      calc ∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)
          = ∑ _p ∈ td.resBlocks, (q : ℚ) := Finset.sum_congr rfl fun p hp => by
              rw [Finset.sum_const, td.sideBlocks_card_q (td.mem_resBlocks_iff.mp hp), nsmul_eq_mul, mul_one]
        _ = (td.resBlocks.card : ℚ) * (q : ℚ) := by simp
        _ = 2 * (q : ℚ) * (td.b : ℚ) := by rw [td.resBlocks_card]; push_cast; ring
    have hterm2 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) = 4 * (td.X.card : ℚ) := by
      rw [hswap (fun x _ _ => 4 / (td.sTot x : ℚ))]
      calc ∑ x ∈ td.X, ∑ _p ∈ td.resBlocks.filter (fun p => x ∈ p.2), (4 / (td.sTot x : ℚ))
          = ∑ _x ∈ td.X, (4 : ℚ) := Finset.sum_congr rfl fun x hx => by
              have hIx_card : (td.resBlocks.filter (fun p => x ∈ p.2)).card = td.sTot x := by
                have hsp : td.resBlocks.filter (fun p => x ∈ p.2) =
                    (td.R₁.filter (x ∈ ·)).image (fun A => (true, A)) ∪
                    (td.R₂.filter (x ∈ ·)).image (fun B => (false, B)) := by
                  ext ⟨side, A⟩; cases side <;> simp [resBlocks]
                have hd : Disjoint ((td.R₁.filter (x ∈ ·)).image (fun A => (true, A)))
                    ((td.R₂.filter (x ∈ ·)).image (fun B => (false, B))) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
                rw [hsp, Finset.card_union_of_disjoint hd,
                  Finset.card_image_of_injective _ (fun _ _ h => by injection h),
                  Finset.card_image_of_injective _ (fun _ _ h => by injection h), sTot, s1, s2]
              have hspos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by have := td.sTot_pos_of_mem_X hx; omega : td.sTot x ≠ 0)
              rw [Finset.sum_const, hIx_card, nsmul_eq_mul, mul_div_cancel₀ _ hspos]
        _ = 4 * (td.X.card : ℚ) := by simp [mul_comm]
    have hterm3 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ) / 2) = 2 * (td.P : ℚ) := by
      simp only [← Finset.sum_div]
      have hcast : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ)) = (4 * td.P : ℚ) := by
        have := td.sum_all_uCount_eq_four_P
        exact_mod_cast this
      rw [hcast]; ring
    rw [hterm1, hterm2, hterm3]
  -- Finish the rational inequality and cast back to `ℕ`!
  have hQ : (4 : ℚ) * (td.X.card : ℚ) ≤
      2 * ((td.d : ℚ) * (td.b : ℚ) + (td.P : ℚ)) + (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by
    have hdq : (td.d : ℚ) = (q : ℚ) - 1 := by
      have : td.d + 1 = q := by dsimp [TradeData.d]; omega
      have hq' : (td.d : ℚ) + 1 = (q : ℚ) := by exact_mod_cast this
      linarith
    rw [hbonus] at hsum_blocks
    rw [hinit_val] at hfin_le_init
    push_cast at hsum_blocks
    nlinarith
  exact_mod_cast hQ

/-- **Mixed Closed-Trade Bound for All `q ≥ 7` (`b > 0`):** `q * |V(E)| ≤ |E|`! -/
theorem closed_kq_trade_mixed_ge_seven (hq7 : 7 ≤ q) (hb : 0 < td.b) :
    q * (vertsOf E).card ≤ E.card := by
  have hL := td.mixed_L_Bstar_bound hb
  have hR := td.residual_discharging_ge_seven hq7 hb
  have hXsub : td.X ⊆ vertsOf E := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact mem_vertsOf_of_mem_clique td.hT₁ (by have := td.hq; omega) (Finset.mem_sdiff.mp h1).1 hxA
    · exact mem_vertsOf_of_mem_clique td.hT₂ (by have := td.hq; omega) (Finset.mem_sdiff.mp h2).1 hxA
  have hVsplit : (vertsOf E \ td.X).card + td.X.card = (vertsOf E).card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hcomb : 2 * (vertsOf E).card ≤ td.L + td.d * td.b := by omega
  have he := td.two_mul_edge_card
  have hmul : 2 * (q * (vertsOf E).card) ≤ 2 * E.card := by nlinarith
  omega

/-- **Strict Residual Discharging for All `q ≥ 8` (`b > 0`):**
`4 * |X| < 2 * (d * b + P) + |Bstar1| + |Bstar2|` strictly! -/
theorem residual_discharging_strict_ge_eight (hq8 : 8 ≤ q) (hb : 0 < td.b) :
    4 * td.X.card < 2 * (td.d * td.b + td.P) + td.Bstar1.card + td.Bstar2.card := by
  classical
  have hd7 : 7 ≤ td.d := by dsimp [TradeData.d]; omega
  let cInit (x : V) (side : Bool) (A : Finset V) : ℚ :=
    1 - 4 / (td.sTot x : ℚ) + (td.uCount x side A : ℚ) / 2
  let cFin (x : V) (side : Bool) (A : Finset V) : ℚ :=
    if td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x then
      if td.uCount x side A = td.d then 1 else 1 / 2
    else cInit x side A
  have hIx_card_eq : ∀ x : V, (td.resBlocks.filter (fun p => x ∈ p.2)).card = td.sTot x := by
    intro x
    have hsp : td.resBlocks.filter (fun p => x ∈ p.2) =
        (td.R₁.filter (x ∈ ·)).image (fun A => (true, A)) ∪
        (td.R₂.filter (x ∈ ·)).image (fun B => (false, B)) := by
      ext ⟨side, A⟩; cases side <;> simp [resBlocks]
    have hd : Disjoint ((td.R₁.filter (x ∈ ·)).image (fun A => (true, A)))
        ((td.R₂.filter (x ∈ ·)).image (fun B => (false, B))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [hsp, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => by injection h),
      Finset.card_image_of_injective _ (fun _ _ h => by injection h), sTot, s1, s2]
  have hvertex_unb_lt : ∀ x ∈ td.X, td.s1 x ≠ td.s2 x → 2 ≤ td.sTot x →
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cFin x p.1 p.2) <
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cInit x p.1 p.2) := by
    intro x _ hne hs2
    have hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x := ⟨hne, hs2⟩
    let Ix := td.resBlocks.filter (fun p => x ∈ p.2)
    have hIx_split : Ix = (td.R₁.filter (x ∈ ·)).image (fun A => (true, A)) ∪
        (td.R₂.filter (x ∈ ·)).image (fun B => (false, B)) := by
      ext ⟨side, A⟩; cases side <;> simp [Ix, resBlocks]
    have hd_Ix : Disjoint ((td.R₁.filter (x ∈ ·)).image (fun A => (true, A)))
        ((td.R₂.filter (x ∈ ·)).image (fun B => (false, B))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hIx_card : Ix.card = td.sTot x := hIx_card_eq x
    let sumU : ℕ := ∑ p ∈ Ix, td.uCount x p.1 p.2
    let zCnt : ℕ := (Ix.filter (fun p => td.uCount x p.1 p.2 = td.d)).card
    have hsumU_z : td.d * zCnt ≤ sumU := by
      calc td.d * zCnt = ∑ _p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = td.d), td.d := by simp [zCnt, mul_comm]
        _ = ∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = td.d), td.uCount x p.1 p.2 :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.symm
        _ ≤ ∑ p ∈ Ix, td.uCount x p.1 p.2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsumU_diff : ∀ j : ℕ, (td.s1 x = td.s2 x + j ∨ td.s2 x = td.s1 x + j) → td.d * j ≤ sumU := by
      intro j hj
      have hbal := td.matched_sum_balanced x
      have hsub1 : (∑ A ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A)) +
          (∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A) = td.d * td.s1 x := by
        rw [← Finset.sum_add_distrib]
        calc ∑ A ∈ td.R₁.filter (x ∈ ·), ((td.d - td.uCount x true A) + td.uCount x true A)
            = ∑ _A ∈ td.R₁.filter (x ∈ ·), td.d := Finset.sum_congr rfl fun A hA =>
              Nat.sub_add_cancel (td.uCount_le_d (side := true) (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
          _ = td.d * td.s1 x := by simp [s1, mul_comm]
      have hsub2 : (∑ B ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B)) +
          (∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B) = td.d * td.s2 x := by
        rw [← Finset.sum_add_distrib]
        calc ∑ B ∈ td.R₂.filter (x ∈ ·), ((td.d - td.uCount x false B) + td.uCount x false B)
            = ∑ _B ∈ td.R₂.filter (x ∈ ·), td.d := Finset.sum_congr rfl fun B hB =>
              Nat.sub_add_cancel (td.uCount_le_d (side := false) (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2)
          _ = td.d * td.s2 x := by simp [s2, mul_comm]
      have hsumU_eq : sumU = (∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A) +
          (∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B) := by
        dsimp only [sumU]
        rw [hIx_split, Finset.sum_union hd_Ix,
          Finset.sum_image (fun _ _ _ _ h => by injection h),
          Finset.sum_image (fun _ _ _ _ h => by injection h)]
      rcases hj with h | h
      · rw [h, mul_add] at hsub1; omega
      · rw [h, mul_add] at hsub2; omega
    have h8_lt : 8 + zCnt < td.sTot x + sumU := by
      by_cases hs_eq2 : td.sTot x = 2
      · have hzle : zCnt ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hIx_card, hs_eq2])
        have hdiff2 : td.s1 x = td.s2 x + 2 ∨ td.s2 x = td.s1 x + 2 := by unfold sTot at hs_eq2; omega
        have h2d := hsumU_diff 2 hdiff2
        omega
      · have hge3 : 3 ≤ td.sTot x := by omega
        have h1d : td.d ≤ sumU := by
          by_cases hgt : td.s2 x < td.s1 x
          · have := hsumU_diff (td.s1 x - td.s2 x) (Or.inl (by omega))
            have hpos : 1 ≤ td.s1 x - td.s2 x := by omega
            nlinarith
          · have := hsumU_diff (td.s2 x - td.s1 x) (Or.inr (by omega))
            have hpos : 1 ≤ td.s2 x - td.s1 x := by omega
            nlinarith
        by_cases hz0 : zCnt = 0
        · omega
        · have hz1 : 1 ≤ zCnt := by omega
          nlinarith
    have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (td.sTot x : ℚ) / 2 + (zCnt : ℚ) / 2 := by
      have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (1 / 2 : ℚ) + if td.uCount x p.1 p.2 = td.d then (1 / 2 : ℚ) else 0 := by
        intro p _; dsimp only [cFin]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, hIx_card,
        ← Finset.sum_filter, Finset.sum_const]
      change (td.sTot x : ℚ) * (1 / 2) + (zCnt : ℚ) * (1 / 2) = _
      ring
    have hrhs : (∑ p ∈ Ix, cInit x p.1 p.2) = (td.sTot x : ℚ) - 4 + (sumU : ℚ) / 2 := by
      have hspos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by omega : td.sTot x ≠ 0)
      simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hIx_card,
        nsmul_eq_mul, mul_one, mul_div_cancel₀ _ hspos, ← Finset.sum_div]
      have hcast : (∑ p ∈ Ix, (td.uCount x p.1 p.2 : ℚ)) = (sumU : ℚ) := by simp [sumU]
      rw [hcast]
    change (∑ p ∈ Ix, cFin x p.1 p.2) < ∑ p ∈ Ix, cInit x p.1 p.2
    rw [hlhs, hrhs]
    have h8q : (8 : ℚ) + (zCnt : ℚ) < (td.sTot x : ℚ) + (sumU : ℚ) := by exact_mod_cast h8_lt
    linarith
  have hvertex_le : ∀ x ∈ td.X,
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cFin x p.1 p.2) ≤
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cInit x p.1 p.2) := by
    intro x hx
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · exact (hvertex_unb_lt x hx hunb.1 hunb.2).le
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp [cFin, hunb]
  have hcFin_sing : ∀ x ∈ td.singletons, ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      (1 / 2 : ℚ) ≤ cFin x side A := by
    intro x hxSing side A hA hxA
    have hs1 : td.sTot x = 1 := (Finset.mem_filter.mp hxSing).2
    have hunb : ¬ (td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x) := by omega
    have hu_d : td.uCount x side A = td.d := by
      have hopp0 : (td.oppBlocks side).filter (x ∈ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
        have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, hB⟩
        cases side <;> (simp only [sideBlocks, oppBlocks, sTot, s1, s2, Bool.false_eq_true, ↓reduceIte] at h1 h2 hs1; omega)
      have hm0 : td.d - td.uCount x side A = 0 := by
        rw [td.matched_deg_eq_sum hA hxA]
        refine Finset.sum_eq_zero fun B hB => ?_
        exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩)
          (hopp0 ▸ Finset.notMem_empty B)
      have hle := td.uCount_le_d hA hxA; omega
    have hc_eq : cFin x side A = cInit x side A := ite_eq_right_iff.mpr fun h => absurd h hunb
    rw [hc_eq]
    dsimp only [cInit]
    rw [hs1, hu_d]
    have hdq : (7 : ℚ) ≤ (td.d : ℚ) := by exact_mod_cast hd7
    norm_num; linarith
  have hcFin_nonneg : ∀ x ∈ td.X, ∀ side A, A ∈ td.sideBlocks side → x ∈ A → 0 ≤ cFin x side A := by
    intro x hx side A hA hxA
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · by_cases hs1 : td.sTot x = 1
      · have hsing : x ∈ td.singletons := Finset.mem_filter.mpr ⟨hx, hs1⟩
        linarith [hcFin_sing x hsing side A hA hxA]
      · simp only [cFin, hunb, ↓reduceIte, cInit]
        have hbal : td.s1 x = td.s2 x := by have := td.sTot_pos_of_mem_X hx; omega
        by_cases hs2 : td.sTot x = 2
        · have hs1_1 : td.s1 x = 1 ∧ td.s2 x = 1 := by unfold sTot at hs2; omega
          have hu2 : 2 ≤ td.uCount x side A := by
            have hm := td.matched_deg_eq_sum hA hxA
            have hle1 : ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card ≤ 1 := by
              have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
                  (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
              have hc : ((td.oppBlocks side).filter (x ∈ ·)).card = 1 := by
                cases side
                · exact hs1_1.1
                · exact hs1_1.2
              exact (Finset.card_le_card hsub).trans hc.le
            have hsum_le : ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1) ≤ q - 3 := by
              calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                  ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), (q - 3) :=
                    Finset.sum_le_sum fun B hB => by
                      have := td.residual_inter_le hA (Finset.mem_filter.mp hB).1; omega
                _ = ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card * (q - 3) := by simp
                _ ≤ 1 * (q - 3) := Nat.mul_le_mul_right _ hle1
                _ = q - 3 := one_mul _
            have hdu : td.d - td.uCount x side A ≤ q - 3 := hm ▸ hsum_le
            unfold d at hdu; omega
          rw [hs2]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
          norm_num; linarith
        · have hs4 : (4 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by have := td.sTot_pos_of_mem_X hx; unfold sTot at *; omega : 4 ≤ td.sTot x)
          have hdiv : 4 / (td.sTot x : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hs4
          have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
          linarith
  have hcFin_half : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      4 ≤ td.hCount x side A + td.uCount x side A → (1 / 2 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A _ _ hcond
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hbal : td.s1 x = td.s2 x := by omega
      have hle_s : td.hCount x side A ≤ td.s1 x := by
        have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
            (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
        have hc := Finset.card_le_card hsub
        cases side
        · exact hc
        · change td.hCount x true A ≤ td.s2 x at hc; omega
      by_cases hs_eq2 : td.sTot x = 2
      · have hs1_1 : td.s1 x = 1 := by unfold sTot at hs_eq2; omega
        have hu3 : 3 ≤ td.uCount x side A := by omega
        rw [hs_eq2]; have huq : (3 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu3
        norm_num; linarith
      · by_cases hs_eq4 : td.sTot x = 4
        · have hs1_2 : td.s1 x = 2 := by unfold sTot at hs_eq4; omega
          have hu2 : 2 ≤ td.uCount x side A := by omega
          rw [hs_eq4]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
          norm_num; linarith
        · by_cases hs_eq6 : td.sTot x = 6
          · have hs1_3 : td.s1 x = 3 := by unfold sTot at hs_eq6; omega
            have hu1 : 1 ≤ td.uCount x side A := by omega
            rw [hs_eq6]; have huq : (1 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu1
            norm_num; linarith
          · have hs8 : (8 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 8 ≤ td.sTot x)
            have hdiv : 4 / (td.sTot x : ℚ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
            linarith
  have hcFin_third : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      6 ≤ 2 * td.hCount x side A + td.uCount x side A → (1 / 3 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A _ _ h6
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hbal : td.s1 x = td.s2 x := by omega
      have hle_s : td.hCount x side A ≤ td.s1 x := by
        have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
            (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
        have hc := Finset.card_le_card hsub
        cases side
        · exact hc
        · change td.hCount x true A ≤ td.s2 x at hc; omega
      by_cases hs_eq2 : td.sTot x = 2
      · have hs1_1 : td.s1 x = 1 := by unfold sTot at hs_eq2; omega
        have hu4 : 4 ≤ td.uCount x side A := by omega
        rw [hs_eq2]; have huq : (4 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu4
        norm_num; linarith
      · by_cases hs_eq4 : td.sTot x = 4
        · have hs1_2 : td.s1 x = 2 := by unfold sTot at hs_eq4; omega
          have hu2 : 2 ≤ td.uCount x side A := by omega
          rw [hs_eq4]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
          norm_num; linarith
        · have hs6 : (6 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 6 ≤ td.sTot x)
          have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
          linarith
  have hblock_ge1 : ∀ p ∈ td.resBlocks,
      (1 : ℚ) ≤ (∑ x ∈ p.2, cFin x p.1 p.2) + if 2 ≤ (p.2 ∩ td.singletons).card then 1 else 0 := by
    rintro ⟨side, A⟩ hp
    have hA : A ∈ td.sideBlocks side := td.mem_resBlocks_iff.mp hp
    have hAc : A.card = q := td.sideBlocks_card_q hA
    have hnonneg : ∀ x ∈ A, 0 ≤ cFin x side A := fun x hx =>
      hcFin_nonneg x (td.sideBlocks_sub_X hA hx) side A hA hx
    by_cases hstar : 2 ≤ (A ∩ td.singletons).card
    · simp only [hstar, ↓reduceIte]
      have h0 : 0 ≤ ∑ x ∈ A, cFin x side A := Finset.sum_nonneg hnonneg
      linarith
    · simp only [hstar, ↓reduceIte, add_zero]
      have hns_s2 : ∀ x ∈ A \ td.singletons, 2 ≤ td.sTot x := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxns⟩
        have hxX := td.sideBlocks_sub_X hA hxA
        have hpos := td.sTot_pos_of_mem_X hxX
        have hne1 : td.sTot x ≠ 1 := fun h1 => hxns (Finset.mem_filter.mpr ⟨hxX, h1⟩)
        omega
      by_cases hex4 : ∃ B₀ ∈ td.oppBlocks side, 4 ≤ (A ∩ B₀).card
      · obtain ⟨B₀, hB₀, hr4⟩ := hex4
        have hr_le : (A ∩ B₀).card ≤ q - 2 := td.residual_inter_le hA hB₀
        have hout_card : 2 ≤ (A \ B₀).card := by
          have := Finset.card_sdiff_add_card_inter A B₀; omega
        have hout_half : ∀ w ∈ A \ B₀, (1 / 2 : ℚ) ≤ cFin w side A := by
          intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwnB⟩
          by_cases hwSing : w ∈ td.singletons
          · exact hcFin_sing w hwSing side A hA hwA
          · exact hcFin_half w (td.sideBlocks_sub_X hA hwA)
              (hns_s2 w (Finset.mem_sdiff.mpr ⟨hwA, hwSing⟩)) side A hA hwA
              (hr4.trans (td.inter_le_hCount_add_uCount hA hB₀ hwA hwnB))
        calc (1 : ℚ) ≤ ((A \ B₀).card : ℚ) * (1 / 2) := by
              have h2q : (2 : ℚ) ≤ ((A \ B₀).card : ℚ) := by exact_mod_cast hout_card
              linarith
          _ = ∑ _w ∈ A \ B₀, (1 / 2 : ℚ) := by simp
          _ ≤ ∑ w ∈ A \ B₀, cFin w side A := Finset.sum_le_sum hout_half
          _ ≤ ∑ w ∈ A, cFin w side A :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w hw _ => hnonneg w hw
      · push Not at hex4
        have hns_card : 6 ≤ (A \ td.singletons).card := by
          have := Finset.card_sdiff_add_card_inter A td.singletons; omega
        have hper_ns : ∀ x ∈ A \ td.singletons, (1 / 3 : ℚ) ≤ cFin x side A := by
          intro x hx
          have hxA := (Finset.mem_sdiff.mp hx).1
          have hm := td.matched_deg_eq_sum hA hxA
          have h2h : td.d - td.uCount x side A ≤ 2 * td.hCount x side A := by
            rw [hm]
            calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 2 :=
                  Finset.sum_le_sum fun B hB => by
                    have hlt4 := hex4 B (Finset.mem_filter.mp hB).1; omega
              _ = 2 * td.hCount x side A := by simp [hCount, mul_comm]
          exact hcFin_third x (td.sideBlocks_sub_X hA hxA) (hns_s2 x hx) side A hA hxA (by omega)
        calc (1 : ℚ) ≤ ((A \ td.singletons).card : ℚ) * (1 / 3) := by
              have h6q : (6 : ℚ) ≤ ((A \ td.singletons).card : ℚ) := by exact_mod_cast hns_card
              linarith
          _ = ∑ _x ∈ A \ td.singletons, (1 / 3 : ℚ) := by simp
          _ ≤ ∑ x ∈ A \ td.singletons, cFin x side A := Finset.sum_le_sum hper_ns
          _ ≤ ∑ x ∈ A, cFin x side A :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => hnonneg x hx
  have hbonus : (∑ p ∈ td.resBlocks, if 2 ≤ (p.2 ∩ td.singletons).card then (1 : ℚ) else 0) =
      (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by
    have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [resBlocks, Finset.sum_union hd,
      Finset.sum_image (fun _ _ _ _ h => by injection h),
      Finset.sum_image (fun _ _ _ _ h => by injection h),
      Finset.sum_boole, Finset.sum_boole]
    rfl
  have hswap : ∀ f : V → Bool → Finset V → ℚ,
      (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, f x p.1 p.2) =
      (∑ x ∈ td.X, ∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), f x p.1 p.2) := by
    intro f
    calc ∑ p ∈ td.resBlocks, ∑ x ∈ p.2, f x p.1 p.2
        = ∑ p ∈ td.resBlocks, ∑ x ∈ td.X, if x ∈ p.2 then f x p.1 p.2 else 0 :=
          Finset.sum_congr rfl fun p hp => by
            rw [← Finset.sum_filter]
            have hfeq : td.X.filter (· ∈ p.2) = p.2 := by
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨td.sideBlocks_sub_X (td.mem_resBlocks_iff.mp hp) h, h⟩⟩
            rw [hfeq]
      _ = ∑ x ∈ td.X, ∑ p ∈ td.resBlocks, if x ∈ p.2 then f x p.1 p.2 else 0 := Finset.sum_comm
      _ = ∑ x ∈ td.X, ∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), f x p.1 p.2 :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
  have hinit_val : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
      2 * (q : ℚ) * (td.b : ℚ) - 4 * (td.X.card : ℚ) + 2 * (td.P : ℚ) := by
    have h1 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
        (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) -
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) +
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ) / 2) := by
      simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1]
    have hterm1 : (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) = 2 * (q : ℚ) * (td.b : ℚ) := by
      calc ∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)
          = ∑ _p ∈ td.resBlocks, (q : ℚ) := Finset.sum_congr rfl fun p hp => by
              rw [Finset.sum_const, td.sideBlocks_card_q (td.mem_resBlocks_iff.mp hp), nsmul_eq_mul, mul_one]
        _ = (td.resBlocks.card : ℚ) * (q : ℚ) := by simp
        _ = 2 * (q : ℚ) * (td.b : ℚ) := by rw [td.resBlocks_card]; push_cast; ring
    have hterm2 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) = 4 * (td.X.card : ℚ) := by
      rw [hswap (fun x _ _ => 4 / (td.sTot x : ℚ))]
      calc ∑ x ∈ td.X, ∑ _p ∈ td.resBlocks.filter (fun p => x ∈ p.2), (4 / (td.sTot x : ℚ))
          = ∑ _x ∈ td.X, (4 : ℚ) := Finset.sum_congr rfl fun x hx => by
              have hspos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by have := td.sTot_pos_of_mem_X hx; omega : td.sTot x ≠ 0)
              rw [Finset.sum_const, hIx_card_eq x, nsmul_eq_mul, mul_div_cancel₀ _ hspos]
        _ = 4 * (td.X.card : ℚ) := by simp [mul_comm]
    have hterm3 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ) / 2) = 2 * (td.P : ℚ) := by
      simp only [← Finset.sum_div]
      have hcast : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ)) = (4 * td.P : ℚ) := by
        exact_mod_cast td.sum_all_uCount_eq_four_P
      rw [hcast]; ring
    rw [hterm1, hterm2, hterm3]
  -- Establish strict inequality `2 * b < (∑ p ∈ resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) + Bstar1 + Bstar2`!
  have hstrict_sum :
      (2 * (td.b : ℚ)) <
      (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) + (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by
    by_cases hexUnb : ∃ x ∈ td.X, td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · obtain ⟨x₀, hx₀, hne₀, hs2₀⟩ := hexUnb
      have hsum_blocks := Finset.sum_le_sum hblock_ge1
      rw [Finset.sum_const, td.resBlocks_card, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, hbonus] at hsum_blocks
      have hfin_lt_init : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) <
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) := by
        rw [hswap cFin, hswap cInit]
        exact Finset.sum_lt_sum hvertex_le ⟨x₀, hx₀, hvertex_unb_lt x₀ hx₀ hne₀ hs2₀⟩
      push_cast at hsum_blocks
      linarith
    · push Not at hexUnb
      have hres_ne : td.resBlocks.Nonempty := Finset.card_pos.mp (by rw [td.resBlocks_card]; omega)
      obtain ⟨⟨side, A⟩, hpA⟩ := hres_ne
      have hA : A ∈ td.sideBlocks side := td.mem_resBlocks_iff.mp hpA
      have hAc : A.card = q := td.sideBlocks_card_q hA
      have hnonneg : ∀ x ∈ A, 0 ≤ cFin x side A := fun x hx =>
        hcFin_nonneg x (td.sideBlocks_sub_X hA hx) side A hA hx
      have hA_gt1 : (1 : ℚ) < (∑ x ∈ A, cFin x side A) + if 2 ≤ (A ∩ td.singletons).card then 1 else 0 := by
        by_cases hstar : 2 ≤ (A ∩ td.singletons).card
        · simp only [hstar, ↓reduceIte]
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ td.singletons).card)
          rcases Finset.mem_inter.mp hx₀ with ⟨hx₀A, hx₀Sing⟩
          have hc0 := hcFin_sing x₀ hx₀Sing side A hA hx₀A
          have hle := Finset.single_le_sum hnonneg hx₀A
          linarith
        · simp only [hstar, ↓reduceIte, add_zero]
          have hns_s2 : ∀ x ∈ A \ td.singletons, 2 ≤ td.sTot x := by
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxns⟩
            have hxX := td.sideBlocks_sub_X hA hxA
            have hpos := td.sTot_pos_of_mem_X hxX
            have hne1 : td.sTot x ≠ 1 := fun h1 => hxns (Finset.mem_filter.mpr ⟨hxX, h1⟩)
            omega
          by_cases hex4 : ∃ B₀ ∈ td.oppBlocks side, 4 ≤ (A ∩ B₀).card
          · obtain ⟨B₀, hB₀, hr4⟩ := hex4
            have hr_le : (A ∩ B₀).card ≤ q - 2 := td.residual_inter_le hA hB₀
            have hout_card : 2 ≤ (A \ B₀).card := by
              have := Finset.card_sdiff_add_card_inter A B₀; omega
            have hout_half : ∀ w ∈ A \ B₀, (1 / 2 : ℚ) ≤ cFin w side A := by
              intro w hw
              rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwnB⟩
              by_cases hwSing : w ∈ td.singletons
              · exact hcFin_sing w hwSing side A hA hwA
              · exact hcFin_half w (td.sideBlocks_sub_X hA hwA)
                  (hns_s2 w (Finset.mem_sdiff.mpr ⟨hwA, hwSing⟩)) side A hA hwA
                  (hr4.trans (td.inter_le_hCount_add_uCount hA hB₀ hwA hwnB))
            by_cases hout3 : 3 ≤ (A \ B₀).card
            · calc (1 : ℚ) < ((A \ B₀).card : ℚ) * (1 / 2) := by
                    have h3q : (3 : ℚ) ≤ ((A \ B₀).card : ℚ) := by exact_mod_cast hout3
                    linarith
                _ = ∑ _w ∈ A \ B₀, (1 / 2 : ℚ) := by simp
                _ ≤ ∑ w ∈ A \ B₀, cFin w side A := Finset.sum_le_sum hout_half
                _ ≤ ∑ w ∈ A, cFin w side A :=
                    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w hw _ => hnonneg w hw
            · have hout2 : (A \ B₀).card = 2 := by omega
              have hinter_eq : (A ∩ B₀).card = q - 2 := by
                have := Finset.card_sdiff_add_card_inter A B₀; omega
              obtain ⟨y₀, z₀, hyz₀, hpair₀⟩ := Finset.card_eq_two.mp hout2
              -- Pick `y ∈ {y₀, z₀}` to be a nonsingleton and `z` the other vertex of `A \ B₀`!
              have hex_yz : ∃ y z : V, y ≠ z ∧ A \ B₀ = {y, z} ∧ y ∉ td.singletons := by
                by_cases hy0s : y₀ ∈ td.singletons
                · have hz0ns : z₀ ∉ td.singletons := by
                    intro hz0s
                    have hsub : ({y₀, z₀} : Finset V) ⊆ A ∩ td.singletons := by
                      intro w hw; rw [← hpair₀] at hw
                      have hwA := (Finset.mem_sdiff.mp hw).1
                      rw [hpair₀] at hw
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨hwA, by assumption⟩
                    have h2le : 2 ≤ (A ∩ td.singletons).card := (Finset.card_pair hyz₀).symm ▸ Finset.card_le_card hsub
                    exact hstar h2le
                  exact ⟨z₀, y₀, hyz₀.symm, by rw [hpair₀, Finset.pair_comm], hz0ns⟩
                · exact ⟨y₀, z₀, hyz₀, hpair₀, hy0s⟩
              obtain ⟨y, z, hyz, hAB_eq, hy_ns⟩ := hex_yz
              have hy_out : y ∈ A \ B₀ := by rw [hAB_eq]; simp
              have hz_out : z ∈ A \ B₀ := by rw [hAB_eq]; simp
              rcases Finset.mem_sdiff.mp hy_out with ⟨hyA, hynB⟩
              rcases Finset.mem_sdiff.mp hz_out with ⟨hzA, hznB⟩
              by_cases hexPos : ∃ x ∈ A ∩ B₀, 0 < cFin x side A
              · obtain ⟨x, hxAB, hxPos⟩ := hexPos
                rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB₀⟩
                have hxy : x ≠ y := fun h => hynB (h ▸ hxB₀)
                have hxz : x ≠ z := fun h => hznB (h ▸ hxB₀)
                have hx_not_pair : x ∉ ({y, z} : Finset V) := by simp [hxy, hxz]
                have hsub : insert x ({y, z} : Finset V) ⊆ A := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hcy := hout_half y hy_out
                have hcz := hout_half z hz_out
                calc (1 : ℚ) < cFin x side A + (cFin y side A + cFin z side A) := by linarith
                  _ = cFin x side A + ∑ w ∈ ({y, z} : Finset V), cFin w side A := by
                        rw [Finset.sum_pair hyz]
                  _ = ∑ w ∈ insert x ({y, z} : Finset V), cFin w side A := by
                        rw [Finset.sum_insert hx_not_pair]
                  _ ≤ ∑ w ∈ A, cFin w side A :=
                        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonneg w hw
              · push Not at hexPos
                have hc0 : ∀ x ∈ A ∩ B₀, cFin x side A = 0 := fun x hx =>
                  le_antisymm (hexPos x hx) (hnonneg x (Finset.mem_inter.mp hx).1)
                have hopp_disj : ∀ B₁ ∈ td.oppBlocks side, ∀ B₂ ∈ td.oppBlocks side, B₁ ≠ B₂ →
                    Disjoint (cliqueEdges B₁) (cliqueEdges B₂) := by
                  intro B₁ h1 B₂ h2 hne
                  cases side
                  · exact td.hT₁.2.2 B₁ (Finset.mem_sdiff.mp h1).1 B₂ (Finset.mem_sdiff.mp h2).1 hne
                  · exact td.hT₂.2.2 B₁ (Finset.mem_sdiff.mp h1).1 B₂ (Finset.mem_sdiff.mp h2).1 hne
                let S4 := (A ∩ B₀).filter (fun x => td.sTot x = 4)
                have hS4_le1 : S4.card ≤ 1 := by
                  by_contra hgt1
                  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S4.card)
                  have hexB_S4 : ∀ x ∈ S4, ∃ B ∈ td.oppBlocks side, B ≠ B₀ ∧ x ∈ B ∧ y ∈ B ∧ z ∈ B := by
                    intro x hx
                    rcases Finset.mem_filter.mp hx with ⟨hxAB, hs4⟩
                    rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB₀⟩
                    have hbal : td.s1 x = td.s2 x := by
                      by_contra hne; have := hexUnb x (td.sideBlocks_sub_X hA hxA) hne; omega
                    have hunb_x : ¬ (td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x) := by omega
                    have hu0 : td.uCount x side A = 0 := by
                      have h0 := hc0 x hxAB
                      have hc_eq : cFin x side A = cInit x side A := ite_eq_right_iff.mpr fun h => absurd h hunb_x
                      rw [hc_eq] at h0
                      dsimp only [cInit] at h0
                      rw [hs4] at h0
                      norm_num at h0
                      exact h0
                    have hopp2 : ((td.oppBlocks side).filter (x ∈ ·)).card = 2 := by
                      cases side
                      · change td.s1 x = 2; unfold sTot at hs4; omega
                      · change td.s2 x = 2; unfold sTot at hs4; omega
                    have hcov : ∀ w : V, w ∈ A → w ∉ B₀ → ∃ B ∈ td.oppBlocks side, B ≠ B₀ ∧ x ∈ B ∧ w ∈ B := by
                      intro w hwA hwnB
                      have hxw : x ≠ w := fun h => hwnB (h ▸ hxB₀)
                      have hmem_opp : ({x, w} : Finset V) ∈ td.oppEdges side := by
                        by_contra hnot
                        have hpos : 0 < td.uCount x side A := Finset.card_pos.mpr
                          ⟨{x, w}, Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hxA, hwA, hxw⟩, by simp, hnot⟩⟩
                        omega
                      rcases Finset.mem_biUnion.mp hmem_opp with ⟨B, hBopp, heB⟩
                      have hxB : x ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
                      have hwB : w ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
                      exact ⟨B, hBopp, fun h => hwnB (h ▸ hwB), hxB, hwB⟩
                    obtain ⟨By, hBy_opp, hBy_ne, hxBy, hyBy⟩ := hcov y hyA hynB
                    obtain ⟨Bz, hBz_opp, hBz_ne, hxBz, hzBz⟩ := hcov z hzA hznB
                    have hB0_mem : B₀ ∈ (td.oppBlocks side).filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hB₀, hxB₀⟩
                    have hBy_mem : By ∈ ((td.oppBlocks side).filter (x ∈ ·)).erase B₀ :=
                      Finset.mem_erase.mpr ⟨hBy_ne, Finset.mem_filter.mpr ⟨hBy_opp, hxBy⟩⟩
                    have hBz_mem : Bz ∈ ((td.oppBlocks side).filter (x ∈ ·)).erase B₀ :=
                      Finset.mem_erase.mpr ⟨hBz_ne, Finset.mem_filter.mpr ⟨hBz_opp, hxBz⟩⟩
                    have herase_card : (((td.oppBlocks side).filter (x ∈ ·)).erase B₀).card ≤ 1 := by
                      rw [Finset.card_erase_of_mem hB0_mem, hopp2]
                    have hByBz : By = Bz := Finset.card_le_one.mp herase_card By hBy_mem Bz hBz_mem
                    exact ⟨By, hBy_opp, hBy_ne, hxBy, hyBy, hByBz ▸ hzBz⟩
                  obtain ⟨B₁, hB₁_opp, hB₁_ne, hx1B₁, hyB₁, hzB₁⟩ := hexB_S4 x₁ hx₁
                  obtain ⟨B₂, hB₂_opp, _, hx2B₂, hyB₂, hzB₂⟩ := hexB_S4 x₂ hx₂
                  have hB12 : B₁ = B₂ := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hopp_disj B₁ hB₁_opp B₂ hB₂_opp hne)
                      (pair_mem_cliqueEdges_iff.mpr ⟨hyB₁, hzB₁, hyz⟩)
                      (pair_mem_cliqueEdges_iff.mpr ⟨hyB₂, hzB₂, hyz⟩)
                  have hx2B₁ : x₂ ∈ B₁ := hB12 ▸ hx2B₂
                  have hx1B₀ : x₁ ∈ B₀ := (Finset.mem_inter.mp (Finset.mem_filter.mp hx₁).1).2
                  have hx2B₀ : x₂ ∈ B₀ := (Finset.mem_inter.mp (Finset.mem_filter.mp hx₂).1).2
                  exact Finset.disjoint_left.mp (hopp_disj B₁ hB₁_opp B₀ hB₀ hB₁_ne)
                    (pair_mem_cliqueEdges_iff.mpr ⟨hx1B₁, hx2B₁, hx12⟩)
                    (pair_mem_cliqueEdges_iff.mpr ⟨hx1B₀, hx2B₀, hx12⟩)
                have hnot_opp : ∀ x ∈ (A ∩ B₀) \ S4, ({x, y} : Finset V) ∉ td.oppEdges side := by
                  intro x hx
                  rcases Finset.mem_sdiff.mp hx with ⟨hxAB, hxNotS4⟩
                  rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB₀⟩
                  have hs1_pos : 1 ≤ td.s1 x := by
                    cases side
                    · exact Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hxB₀⟩⟩
                    · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
                  have hs2_pos : 1 ≤ td.s2 x := by
                    cases side
                    · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
                    · exact Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hxB₀⟩⟩
                  have hs_ge2 : 2 ≤ td.sTot x := by unfold sTot; omega
                  have hbal : td.s1 x = td.s2 x := by
                    by_contra hne; have := hexUnb x (td.sideBlocks_sub_X hA hxA) hne; omega
                  have hunb_x : ¬ (td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x) := by omega
                  have hne4 : td.sTot x ≠ 4 := fun h4 => hxNotS4 (Finset.mem_filter.mpr ⟨hxAB, h4⟩)
                  have hs_lt6 : td.sTot x < 6 := by
                    by_contra hge6
                    push Not at hge6
                    have h0 := hc0 x hxAB
                    simp only [cFin, hunb_x, ↓reduceIte, cInit] at h0
                    have hs6q : (6 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast hge6
                    have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                    have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
                    linarith
                  have hs_eq2 : td.sTot x = 2 := by unfold sTot at *; omega
                  have hopp1 : ((td.oppBlocks side).filter (x ∈ ·)).card = 1 := by
                    cases side
                    · change td.s1 x = 1; unfold sTot at hs_eq2; omega
                    · change td.s2 x = 1; unfold sTot at hs_eq2; omega
                  intro hmem
                  rcases Finset.mem_biUnion.mp hmem with ⟨B, hBopp, heB⟩
                  have hxB : x ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
                  have hyB : y ∈ B := (mem_cliqueEdges_iff.mp heB).1 (by simp)
                  have hBeq : B = B₀ := Finset.card_le_one.mp hopp1.le
                    B (Finset.mem_filter.mpr ⟨hBopp, hxB⟩) B₀ (Finset.mem_filter.mpr ⟨hB₀, hxB₀⟩)
                  exact hynB (hBeq ▸ hyB)
                have huy_ge : q - 3 ≤ td.uCount y side A := by
                  have hcard_rem : q - 3 ≤ ((A ∩ B₀) \ S4).card := by
                    have h1 := Finset.le_card_sdiff S4 (A ∩ B₀)
                    omega
                  have himg : ((A ∩ B₀) \ S4).image (fun x => ({x, y} : Finset V)) ⊆
                      (cliqueEdges A).filter (fun e => y ∈ e ∧ e ∉ td.oppEdges side) := by
                    intro e he
                    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
                    have hxAB := (Finset.mem_sdiff.mp hx).1
                    have hxy : x ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp hxAB).2)
                    exact Finset.mem_filter.mpr
                      ⟨pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp hxAB).1, hyA, hxy⟩, by simp, hnot_opp x hx⟩
                  have hinj : Set.InjOn (fun x => ({x, y} : Finset V)) ↑((A ∩ B₀) \ S4) := by
                    intro x₁ h1 x₂ h2 heq
                    rw [Finset.mem_coe] at h1
                    have hne1 : x₁ ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2)
                    dsimp only at heq
                    have hm : x₁ ∈ ({x₂, y} : Finset V) := by rw [← heq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    exact hm.resolve_right hne1
                  calc q - 3 ≤ ((A ∩ B₀) \ S4).card := hcard_rem
                    _ = (((A ∩ B₀) \ S4).image (fun x => ({x, y} : Finset V))).card := (Finset.card_image_of_injOn hinj).symm
                    _ ≤ td.uCount y side A := Finset.card_le_card himg
                have hy_s2 : 2 ≤ td.sTot y := hns_s2 y (Finset.mem_sdiff.mpr ⟨hyA, hy_ns⟩)
                have hunb_y : ¬ (td.s1 y ≠ td.s2 y ∧ 2 ≤ td.sTot y) := fun h => by
                  have := hexUnb y (td.sideBlocks_sub_X hA hyA) h.1; omega
                have hcy_gt1 : (1 : ℚ) < cFin y side A := by
                  simp only [cFin, hunb_y, ↓reduceIte, cInit]
                  have hs2q : (2 : ℚ) ≤ (td.sTot y : ℚ) := by exact_mod_cast hy_s2
                  have hdiv : 4 / (td.sTot y : ℚ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
                  have hu5q : (5 : ℚ) ≤ (td.uCount y side A : ℚ) := by exact_mod_cast (by omega : 5 ≤ td.uCount y side A)
                  linarith
                exact hcy_gt1.trans_le (Finset.single_le_sum hnonneg hyA)
          · push Not at hex4
            have hns_card : 6 ≤ (A \ td.singletons).card := by
              have := Finset.card_sdiff_add_card_inter A td.singletons; omega
            have hper_ns : ∀ x ∈ A \ td.singletons, (1 / 3 : ℚ) ≤ cFin x side A := by
              intro x hx
              have hxA := (Finset.mem_sdiff.mp hx).1
              have hm := td.matched_deg_eq_sum hA hxA
              have h2h : td.d - td.uCount x side A ≤ 2 * td.hCount x side A := by
                rw [hm]
                calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                    ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 2 :=
                      Finset.sum_le_sum fun B hB => by
                        have hlt4 := hex4 B (Finset.mem_filter.mp hB).1; omega
                  _ = 2 * td.hCount x side A := by simp [hCount, mul_comm]
              exact hcFin_third x (td.sideBlocks_sub_X hA hxA) (hns_s2 x hx) side A hA hxA (by omega)
            calc (1 : ℚ) < ((A \ td.singletons).card : ℚ) * (1 / 3) := by
                  have h6q : (6 : ℚ) ≤ ((A \ td.singletons).card : ℚ) := by exact_mod_cast hns_card
                  linarith
              _ = ∑ _x ∈ A \ td.singletons, (1 / 3 : ℚ) := by simp
              _ ≤ ∑ x ∈ A \ td.singletons, cFin x side A := Finset.sum_le_sum hper_ns
              _ ≤ ∑ x ∈ A, cFin x side A :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => hnonneg x hx
      have hsum_blocks :
          (∑ _p ∈ td.resBlocks, (1 : ℚ)) <
          ∑ p ∈ td.resBlocks, ((∑ x ∈ p.2, cFin x p.1 p.2) + if 2 ≤ (p.2 ∩ td.singletons).card then 1 else 0) :=
        Finset.sum_lt_sum hblock_ge1 ⟨(side, A), hpA, hA_gt1⟩
      rw [Finset.sum_const, td.resBlocks_card, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, hbonus] at hsum_blocks
      have hfin_le_init : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) ≤
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) := by
        rw [hswap cFin, hswap cInit]
        exact Finset.sum_le_sum hvertex_le
      push_cast at hsum_blocks
      linarith
  have hQ : (4 : ℚ) * (td.X.card : ℚ) <
      2 * ((td.d : ℚ) * (td.b : ℚ) + (td.P : ℚ)) + (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by
    have hdq : (td.d : ℚ) = (q : ℚ) - 1 := by
      have : td.d + 1 = q := by dsimp [TradeData.d]; omega
      have hq' : (td.d : ℚ) + 1 = (q : ℚ) := by exact_mod_cast this
      linarith
    rw [hinit_val] at hstrict_sum
    nlinarith
  exact_mod_cast hQ

/-- **Strict Mixed Closed-Trade Bound for All `q ≥ 8` (`b > 0`):**
`2 * q * |V(E)| + q ≤ 2 * |E|` (so `|E| ≥ q * |V(E)| + q / 2` and strictly `|E| > q * |V(E)|`)! -/
theorem closed_kq_trade_mixed_strict_ge_eight (hq8 : 8 ≤ q) (hb : 0 < td.b) :
    2 * q * (vertsOf E).card + q ≤ 2 * E.card := by
  have hL := td.mixed_L_Bstar_bound hb
  have hR := td.residual_discharging_strict_ge_eight hq8 hb
  have hXsub : td.X ⊆ vertsOf E := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact mem_vertsOf_of_mem_clique td.hT₁ (by have := td.hq; omega) (Finset.mem_sdiff.mp h1).1 hxA
    · exact mem_vertsOf_of_mem_clique td.hT₂ (by have := td.hq; omega) (Finset.mem_sdiff.mp h2).1 hxA
  have hVsplit : (vertsOf E \ td.X).card + td.X.card = (vertsOf E).card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hcomb : 2 * (vertsOf E).card + 1 ≤ td.L + td.d * td.b := by omega
  have he := td.two_mul_edge_card
  nlinarith

/-- **Strict Inequality `q * |V(E)| < |E|` for All Mixed Trades with `q ≥ 8` (`b > 0`).** -/
theorem closed_kq_trade_mixed_gt_ge_eight (hq8 : 8 ≤ q) (hb : 0 < td.b) :
    q * (vertsOf E).card < E.card := by
  have h := td.closed_kq_trade_mixed_strict_ge_eight hq8 hb
  nlinarith

/-- **Sharp Odd-`q` Mixed Closed-Trade Bound for All Odd `q ≥ 9` (`b > 0`):**
`q * |V(E)| + q ≤ |E|`! -/
theorem closed_kq_trade_mixed_odd_ge_nine (hq9 : 9 ≤ q) (hodd : q % 2 = 1) (hb : 0 < td.b) :
    q * (vertsOf E).card + q ≤ E.card := by
  have hL := td.mixed_L_Bstar_bound hb
  have hR := td.residual_discharging_strict_ge_eight (by omega) hb
  have hXsub : td.X ⊆ vertsOf E := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact mem_vertsOf_of_mem_clique td.hT₁ (by have := td.hq; omega) (Finset.mem_sdiff.mp h1).1 hxA
    · exact mem_vertsOf_of_mem_clique td.hT₂ (by have := td.hq; omega) (Finset.mem_sdiff.mp h2).1 hxA
  have hVsplit : (vertsOf E \ td.X).card + td.X.card = (vertsOf E).card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hcomb : 2 * (vertsOf E).card + 1 ≤ td.L + td.d * td.b := by omega
  have he := td.two_mul_edge_card
  have heven : (td.L + td.d * td.b) % 2 = 0 := by
    have hmul_even : (q * (td.L + td.d * td.b)) % 2 = 0 := by omega
    rw [Nat.mul_mod, hodd] at hmul_even
    omega
  have hcomb2 : 2 * (vertsOf E).card + 2 ≤ td.L + td.d * td.b := by omega
  have hmul : 2 * (q * (vertsOf E).card + q) ≤ 2 * E.card := by nlinarith
  omega

end ResidualHelpers

end DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

namespace DKPAbsorberBarrier.ResidualDischargingQGe7

open Finset TradeTrailsAndRank

/-- **Complete Sharp Closed-Trade Lower Bound for All `q ≥ 7`:**
Every simple edge-connected closed `K_q`-trade (`q ≥ 7`) satisfies `q * |V(E)| ≤ |E| + 2 * q`! -/
theorem closed_kq_trade_sharp_bound_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade q T₁ T₂) (hT₁ : IsKqDecomp q E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  rcases hTrade with ⟨hne, hdisj, E', hT₁', hT₂'⟩
  have hEeq : E' = E := by rw [← hT₁'.2.1, hT₁.2.1]
  rcases hEeq.symm with rfl
  let td : TradeData q E T₁ T₂ := ⟨by omega, hT₁, hT₂', hdisj, hconn, hne⟩
  by_cases hb : td.b = 0
  · exact td.pure_twin_paired_edge_bound hb
  · exact (td.closed_kq_trade_mixed_ge_seven hq7 (by omega)).trans (Nat.le_add_right _ _)

end DKPAbsorberBarrier.ResidualDischargingQGe7

end
