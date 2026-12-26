module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.UpperBase
public import DKPAbsorberBarrier.StarTransformer
public import Mathlib.Tactic

/-!
# Anti-Clique Absorber for All `q ≥ 4` (with Bridge Layer for `q ≥ 5` and Merged Layer for `q = 4`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Constructs, for every `q ≥ 4`, `ℓ ≥ 2`, and anti-clique `S_1 = ∇_q Q_0`, an explicit
`K_q`-absorber `(E_A, B_1, B_2)` using fresh vertices outside `used` with
`HasRooted2Density E_A V_S1 (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))`:
- For `q ≥ 5`: concatenates `S_0'`, `S_1'`, `S_2`, `S_2'`, each bridge `W_e` (`bridge_gadget_density_ge_five`),
  and all depth-`ℓ` star transformers (`StarTransformer.exists_star_transformer_nat`).
- For `q = 4`: concatenates `S_0'`, `S_1'`, the single merged layer `S_2 ∪ S_2' ∪ bridges`
  (integer charge transfer for rooted density + `four_degenerate_card_bound` for ordinary `2`-density),
  and all depth-`ℓ` star transformers.
-/

@[expose] public section

namespace DKPAbsorberBarrier.AntiCliqueGe4

open Finset RankAndUpperBound UpperBase StarTransformer

/-! ### Part 1: Chunk Partitioning and Iterated Star Transformer Attachment -/

/-- Partition any finset `S` whose cardinality is divisible by `d > 0` into pairwise disjoint
`d`-element chunks. -/
lemma exists_partition_into_chunks {d : ℕ} (_hd : 0 < d) :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k * d →
      ∃ P : Finset (Finset ℕ),
        (∀ C ∈ P, C.card = d) ∧
        P.biUnion id = S ∧
        ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hE : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    exact ⟨∅, fun _ h => absurd h (by simp), by simp [hE], fun _ h => absurd h (by simp)⟩
  | succ k ih =>
    intro S hS
    have hle : d ≤ S.card := by rw [hS]; nlinarith
    obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq hle
    have hS'card : (S \ C₀).card = k * d := by
      rw [Finset.card_sdiff_of_subset hC₀sub, hS, hC₀card]; ring_nf; omega
    obtain ⟨P', hP'card, hP'cov, hP'disj⟩ := ih (S \ C₀) hS'card
    have hC₀_disj : ∀ C ∈ P', Disjoint C₀ C := by
      intro C hC
      rw [Finset.disjoint_left]
      intro x hx0 hxC
      have hxS' : x ∈ S \ C₀ := hP'cov ▸ Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
      exact (Finset.mem_sdiff.mp hxS').2 hx0
    refine ⟨insert C₀ P', ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hC₀card
      · exact hP'card C hC'
    · rw [Finset.biUnion_insert, id_eq, hP'cov, Finset.union_sdiff_of_subset hC₀sub]
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_insert.mp hC₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hC₂ with rfl | h2
      · exact absurd rfl hne
      · exact hC₀_disj C₂ h2
      · exact (hC₀_disj C₁ h1).symm
      · exact hP'disj C₁ h1 C₂ h2 hne

/-- Helper: union of two edge-disjoint `K_q`-decompositions is a `K_q`-decomposition of the union. -/
lemma isKqDecomp_union {q : ℕ} {E₁ E₂ B₁ B₂ : Finset (Finset ℕ)}
    (h1 : IsKqDecomp q E₁ B₁) (h2 : IsKqDecomp q E₂ B₂) (hdisj : Disjoint E₁ E₂) :
    IsKqDecomp q (E₁ ∪ E₂) (B₁ ∪ B₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · exact h1.1 Q h
    · exact h2.1 Q h
  · rw [Finset.union_biUnion, h1.2.1, h2.2.1]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hdisj_cross : ∀ A ∈ B₁, ∀ B ∈ B₂, Disjoint (cliqueEdges A) (cliqueEdges B) := by
      intro A hA B hB
      exact Disjoint.mono (by rw [← h1.2.1]; exact Finset.subset_biUnion_of_mem cliqueEdges hA)
        (by rw [← h2.2.1]; exact Finset.subset_biUnion_of_mem cliqueEdges hB) hdisj
    rcases Finset.mem_union.mp hQ₁ with h1a | h1b <;> rcases Finset.mem_union.mp hQ₂ with h2a | h2b
    · exact h1.2.2 Q₁ h1a Q₂ h2a hne
    · exact hdisj_cross Q₁ h1a Q₂ h2b
    · exact (hdisj_cross Q₂ h2a Q₁ h1b).symm
    · exact h2.2.2 Q₁ h1b Q₂ h2b hne

/-- Star-transformer task descriptor `(u, v, L)` representing a star-swap between `u × L` and `v × L`. -/
abbrev StarTask := ℕ × ℕ × Finset ℕ

def taskStarU (t : StarTask) : Finset (Finset ℕ) :=
  t.2.2.image (fun w => ({t.1, w} : Finset ℕ))

def taskStarV (t : StarTask) : Finset (Finset ℕ) :=
  t.2.2.image (fun w => ({t.2.1, w} : Finset ℕ))

/-- Iteratively attach fresh depth-`ℓ` star transformers for a finite set of tasks `Tasks`,
each rooted in `V_base`, with pairwise edge-disjoint `taskStarU` and `taskStarV`. -/
lemma attach_star_transformers {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ)
    (Tasks : Finset StarTask) (V_base used : Finset ℕ)
    (hVsub : V_base ⊆ used)
    (hValid : ∀ t ∈ Tasks, t.1 ≠ t.2.1 ∧ t.2.2.card = q - 1 ∧
      t.1 ∉ t.2.2 ∧ t.2.1 ∉ t.2.2 ∧ ({t.1, t.2.1} ∪ t.2.2) ⊆ V_base)
    (hDisjU : ∀ t₁ ∈ Tasks, ∀ t₂ ∈ Tasks, t₁ ≠ t₂ → Disjoint (taskStarU t₁) (taskStarU t₂))
    (hDisjV : ∀ t₁ ∈ Tasks, ∀ t₂ ∈ Tasks, t₁ ≠ t₂ → Disjoint (taskStarV t₁) (taskStarV t₂)) :
    ∃ (E_ST B_u B_v : Finset (Finset ℕ)),
      IsSimpleEdgeSet E_ST ∧
      (∀ e ∈ E_ST, ¬ (e ⊆ used)) ∧
      Disjoint (vertsOf E_ST \ V_base) used ∧
      Disjoint E_ST (Tasks.biUnion taskStarU) ∧
      Disjoint E_ST (Tasks.biUnion taskStarV) ∧
      IsKqDecomp q (E_ST ∪ Tasks.biUnion taskStarU) B_u ∧
      IsKqDecomp q (E_ST ∪ Tasks.biUnion taskStarV) B_v ∧
      HasRooted2Density E_ST V_base (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
  classical
  induction Tasks using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ∅, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
      by simp [vertsOf], Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩,
      ⟨fun H hH => by rw [Finset.subset_empty.mp hH]; simp,
       fun H hH hV3 => by rw [Finset.subset_empty.mp hH] at hV3; simp [vertsOf] at hV3⟩⟩
  | @insert t₀ Ts ht₀ ih =>
    have hVal' : ∀ t ∈ Ts, t.1 ≠ t.2.1 ∧ t.2.2.card = q - 1 ∧
        t.1 ∉ t.2.2 ∧ t.2.1 ∉ t.2.2 ∧ ({t.1, t.2.1} ∪ t.2.2) ⊆ V_base :=
      fun t ht => hValid t (Finset.mem_insert_of_mem ht)
    have hDU' : ∀ t₁ ∈ Ts, ∀ t₂ ∈ Ts, t₁ ≠ t₂ → Disjoint (taskStarU t₁) (taskStarU t₂) :=
      fun t₁ h1 t₂ h2 hne => hDisjU t₁ (Finset.mem_insert_of_mem h1) t₂ (Finset.mem_insert_of_mem h2) hne
    have hDV' : ∀ t₁ ∈ Ts, ∀ t₂ ∈ Ts, t₁ ≠ t₂ → Disjoint (taskStarV t₁) (taskStarV t₂) :=
      fun t₁ h1 t₂ h2 hne => hDisjV t₁ (Finset.mem_insert_of_mem h1) t₂ (Finset.mem_insert_of_mem h2) hne
    obtain ⟨E', Bu', Bv', hSim', hNoU', hDisjV', hDU_E', hDV_E', hDecU', hDecV', hDens'⟩ :=
      ih hVal' hDU' hDV'
    obtain ⟨huv, hLcard, huNot, hvNot, hRsub⟩ := hValid t₀ (Finset.mem_insert_self t₀ Ts)
    let used' := used ∪ vertsOf E'
    have hRused' : ({t₀.1, t₀.2.1} ∪ t₀.2.2) ⊆ used' :=
      hRsub.trans (hVsub.trans Finset.subset_union_left)
    obtain ⟨E₀, Bu₀, Bv₀, hSim₀, hInd₀, hDU₀, hDV₀, hDisj₀, hDecU₀, hDecV₀, hDens₀⟩ :=
      exists_star_transformer_nat hq hℓ huv t₀.2.2 used' hLcard huNot hvNot hRused'
    let R₀ : Finset ℕ := {t₀.1, t₀.2.1} ∪ t₀.2.2
    -- Every edge of `E₀` has a vertex outside `used'` (hence outside `used` and outside `vertsOf E'`)!
    have hE₀_no_used' : ∀ e ∈ E₀, ¬ (e ⊆ used') := by
      intro e he hsub
      obtain ⟨x, hxe, hxnotR₀⟩ := Finset.not_subset.mp (hInd₀ e he)
      have hxV : x ∈ vertsOf E₀ \ R₀ := Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he, hxe⟩, hxnotR₀⟩
      exact Finset.disjoint_left.mp hDisj₀ hxV (hsub hxe)
    have hE₀_disj_base : ∀ S : Finset (Finset ℕ), vertsOf S ⊆ used' → Disjoint E₀ S := by
      intro S hS
      rw [Finset.disjoint_left]
      intro e he0 heS
      exact hE₀_no_used' e he0 fun x hx => hS (mem_vertsOf_iff.mpr ⟨e, heS, hx⟩)
    have hU_sub_used' : vertsOf (Ts.biUnion taskStarU) ⊆ used' := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
      rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
      rcases Finset.mem_image.mp het with ⟨w, hw, rfl⟩
      have htV := (hVal' t ht).2.2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (hVsub (htV (Finset.mem_union_left _ (by simp))))
      · exact Finset.mem_union_left _ (hVsub (htV (Finset.mem_union_right _ hw)))
    have hV_sub_used' : vertsOf (Ts.biUnion taskStarV) ⊆ used' := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
      rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
      rcases Finset.mem_image.mp het with ⟨w, hw, rfl⟩
      have htV := (hVal' t ht).2.2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (hVsub (htV (Finset.mem_union_left _ (by simp))))
      · exact Finset.mem_union_left _ (hVsub (htV (Finset.mem_union_right _ hw)))
    have ht0U_sub_used : vertsOf (taskStarU t₀) ⊆ used := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact hVsub (hRsub (Finset.mem_union_left _ (by simp)))
      · exact hVsub (hRsub (Finset.mem_union_right _ hw))
    have ht0V_sub_used : vertsOf (taskStarV t₀) ⊆ used := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact hVsub (hRsub (Finset.mem_union_left _ (by simp)))
      · exact hVsub (hRsub (Finset.mem_union_right _ hw))
    have hDisj_E'E₀ : Disjoint E' E₀ := (hE₀_disj_base E' Finset.subset_union_right).symm
    have hDisj_E't0U : Disjoint E' (taskStarU t₀) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact hNoU' e he1 fun x hx => ht0U_sub_used (mem_vertsOf_iff.mpr ⟨e, he2, hx⟩)
    have hDisj_E't0V : Disjoint E' (taskStarV t₀) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact hNoU' e he1 fun x hx => ht0V_sub_used (mem_vertsOf_iff.mpr ⟨e, he2, hx⟩)
    have hDisj_t0U_TsU : Disjoint (taskStarU t₀) (Ts.biUnion taskStarU) := by
      rw [Finset.disjoint_left]; intro e he0 heTs
      rcases Finset.mem_biUnion.mp heTs with ⟨t, ht, het⟩
      exact Finset.disjoint_left.mp
        (hDisjU t₀ (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht) (fun h => ht₀ (h ▸ ht))) he0 het
    have hDisj_t0V_TsV : Disjoint (taskStarV t₀) (Ts.biUnion taskStarV) := by
      rw [Finset.disjoint_left]; intro e he0 heTs
      rcases Finset.mem_biUnion.mp heTs with ⟨t, ht, het⟩
      exact Finset.disjoint_left.mp
        (hDisjV t₀ (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht) (fun h => ht₀ (h ▸ ht))) he0 het
    -- Density of `E' ∪ E₀` via `concatenation_preserves_density`!
    have hDens₀_ext : HasRooted2Density E₀ (V_base ∪ vertsOf E') (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
      have hdisj_ext : Disjoint (vertsOf E₀ \ R₀) (V_base ∪ vertsOf E') :=
        Disjoint.mono_right (Finset.union_subset (hVsub.trans Finset.subset_union_left) Finset.subset_union_right) hDisj₀
      have hExt := hasRooted2Density_extend_root_disj hdisj_ext hDens₀
      have hEq : R₀ ∪ (V_base ∪ vertsOf E') = V_base ∪ vertsOf E' :=
        Finset.union_eq_right.mpr (hRsub.trans Finset.subset_union_left)
      rwa [hEq] at hExt
    have hDens_all : HasRooted2Density (E' ∪ E₀) V_base (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) :=
      concatenation_preserves_density hSim' hDens' hDens₀_ext
    refine ⟨E' ∪ E₀, Bu' ∪ Bu₀, Bv' ∪ Bv₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDens_all⟩
    · intro e he; rcases Finset.mem_union.mp he with h | h; exact hSim' e h; exact hSim₀ e h
    · intro e he hsub; rcases Finset.mem_union.mp he with h | h
      · exact hNoU' e h hsub
      · exact hE₀_no_used' e h (hsub.trans Finset.subset_union_left)
    · rw [vertsOf_union, Finset.union_sdiff_distrib, Finset.disjoint_union_left]
      refine ⟨hDisjV', ?_⟩
      exact Disjoint.mono (Finset.sdiff_subset_sdiff Subset.rfl hRsub) Finset.subset_union_left hDisj₀
    · rw [Finset.biUnion_insert, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hDisj_E't0U, hDU_E'⟩, ⟨hDU₀, hE₀_disj_base _ hU_sub_used'⟩⟩
    · rw [Finset.biUnion_insert, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hDisj_E't0V, hDV_E'⟩, ⟨hDV₀, hE₀_disj_base _ hV_sub_used'⟩⟩
    · have hUeq : (E' ∪ E₀) ∪ (insert t₀ Ts).biUnion taskStarU =
          (E' ∪ Ts.biUnion taskStarU) ∪ (E₀ ∪ taskStarU t₀) := by
        rw [Finset.biUnion_insert]; ext e; simp only [Finset.mem_union]; tauto
      rw [hUeq]
      refine isKqDecomp_union hDecU' hDecU₀ ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hDisj_E'E₀, hDisj_E't0U⟩, ⟨(hE₀_disj_base _ hU_sub_used').symm, hDisj_t0U_TsU.symm⟩⟩
    · have hVeq : (E' ∪ E₀) ∪ (insert t₀ Ts).biUnion taskStarV =
          (E' ∪ Ts.biUnion taskStarV) ∪ (E₀ ∪ taskStarV t₀) := by
        rw [Finset.biUnion_insert]; ext e; simp only [Finset.mem_union]; tauto
      rw [hVeq]
      refine isKqDecomp_union hDecV' hDecV₀ ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hDisj_E'E₀, hDisj_E't0V⟩, ⟨(hE₀_disj_base _ hV_sub_used').symm, hDisj_t0V_TsV.symm⟩⟩

/-! ### Part 2: Bridge Gadget Edges and Density Helpers -/

/-- Edges of a bridge attached to `e = {u, v}` and its primed copy `e' = e.image φ` using
private `(q - 2)`-clique `W_e`: internal edges of `W_e` plus spokes from `e ∪ e'` to `W_e`. -/
def bridgeEdges (φ : ℕ → ℕ) (e W_e : Finset ℕ) : Finset (Finset ℕ) :=
  cliqueEdges W_e ∪ ((e ∪ e.image φ) ×ˢ W_e).image (fun p => ({p.1, p.2} : Finset ℕ))

lemma bridgeEdges_simple {φ : ℕ → ℕ} {e W_e : Finset ℕ} (hdisj : Disjoint (e ∪ e.image φ) W_e) :
    IsSimpleEdgeSet (bridgeEdges φ e W_e) := by
  intro f hf
  rcases Finset.mem_union.mp hf with h1 | h2
  · exact (mem_cliqueEdges_iff.mp h1).2
  · rcases Finset.mem_image.mp h2 with ⟨⟨x, w⟩, hxw, rfl⟩
    rcases Finset.mem_product.mp hxw with ⟨hx, hw⟩
    exact Finset.card_pair fun heq => Finset.disjoint_left.mp hdisj hx (heq ▸ hw)

/-- For `q ≥ 5`, a single bridge `bridgeEdges φ e W_e` (`|W_e| = q - 2`, `|e| = 2`, disjoint from `e ∪ e'`)
satisfies `HasRooted2Density (bridgeEdges φ e W_e) (e ∪ e.image φ) q 1`! -/
lemma bridge_density_ge5 {q : ℕ} (hq : 5 ≤ q) {φ : ℕ → ℕ} {e W_e : Finset ℕ}
    (he2 : e.card = 2) (hWcard : W_e.card = q - 2) (hdisj : Disjoint (e ∪ e.image φ) W_e) :
    HasRooted2Density (bridgeEdges φ e W_e) (e ∪ e.image φ) q 1 := by
  let R := e ∪ e.image φ
  have hRcard : R.card ≤ 4 := by
    calc R.card ≤ e.card + (e.image φ).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add he2.le (Finset.card_image_le.trans he2.le)
      _ = 4 := rfl
  have hSim := bridgeEdges_simple hdisj
  have hNoR : ∀ f ∈ bridgeEdges φ e W_e, ¬ (f ⊆ R) := by
    intro f hf hsub
    rcases Finset.mem_union.mp hf with h1 | h2
    · obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp h1).2
      exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_insert_self a {b}))
        ((mem_cliqueEdges_iff.mp h1).1 (Finset.mem_insert_self a {b}))
    · rcases Finset.mem_image.mp h2 with ⟨⟨x, w⟩, hxw, rfl⟩
      exact Finset.disjoint_left.mp hdisj (hsub (by simp)) (Finset.mem_product.mp hxw).2
  have hVsub : vertsOf (bridgeEdges φ e W_e) ⊆ R ∪ W_e := by
    intro v hv
    rcases mem_vertsOf_iff.mp hv with ⟨f, hf, hvf⟩
    rcases Finset.mem_union.mp hf with h1 | h2
    · exact Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp h1).1 hvf)
    · rcases Finset.mem_image.mp h2 with ⟨⟨x, w⟩, hxw, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_product.mp hxw).1
      · exact Finset.mem_union_right _ (Finset.mem_product.mp hxw).2
  have hrooted : ∀ H ⊆ bridgeEdges φ e W_e, H.card ≤ q * (vertsOf H \ R).card := by
    intro H hH
    let U := vertsOf H \ R
    have hUsub : U ⊆ W_e := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvH, hvnotR⟩
      exact (Finset.mem_union.mp (hVsub (vertsOf_subset_of_subset hH hvH))).resolve_left hvnotR
    have hUle : U.card ≤ q - 2 := (Finset.card_le_card hUsub).trans hWcard.le
    let H_in := H.filter (fun f => f ⊆ U)
    let H_cr := H.filter (fun f => ¬ (f ⊆ U))
    have hsplit : H.card = H_in.card + H_cr.card := (card_filter_add_not H _).symm
    have hHin : 2 * H_in.card ≤ U.card * (U.card - 1) := by
      have hsub : H_in ⊆ U.powersetCard 2 := fun f hf =>
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hf).2, hSim f (hH (Finset.mem_filter.mp hf).1)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
      have heven : 2 ∣ U.card * (U.card - 1) := Nat.even_mul_pred_self U.card |>.two_dvd
      omega
    have hHcr : H_cr.card ≤ 4 * U.card := by
      have hsub : H_cr ⊆ (R ×ˢ U).image (fun p => ({p.1, p.2} : Finset ℕ)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfH, hnotU⟩
        obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim f (hH hfH))
        have haV : a ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
        have hbV : b ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
        by_cases haR : a ∈ R
        · have hbNotR : b ∉ R := fun hbR => hNoR {a, b} (hH hfH) fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haR, Finset.mem_sdiff.mpr ⟨hbV, hbNotR⟩⟩, rfl⟩
        · have hbR : b ∈ R := by
            by_contra hbNotR
            exact hnotU fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨haV, haR⟩
              · exact Finset.mem_sdiff.mpr ⟨hbV, hbNotR⟩
          exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hbR, Finset.mem_sdiff.mpr ⟨haV, haR⟩⟩,
            Finset.pair_comm b a⟩
      calc H_cr.card ≤ ((R ×ˢ U).image _).card := Finset.card_le_card hsub
        _ ≤ (R ×ˢ U).card := Finset.card_image_le
        _ = R.card * U.card := Finset.card_product _ _
        _ ≤ 4 * U.card := Nat.mul_le_mul_right _ hRcard
    have hbr := bridge_gadget_density_ge_five q U.card hq hUle
    have h2 : 2 * H.card ≤ 2 * (q * U.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  refine ⟨fun H hH => by simpa using hrooted H hH, fun H hH hV3 => ?_⟩
  let R0 := vertsOf H ∩ R
  let U := vertsOf H \ R
  have hVsplit : R0.card + U.card = (vertsOf H).card := by
    rw [Nat.add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  by_cases hR2 : 2 ≤ R0.card
  · have hrb : H.card ≤ q * U.card := hrooted H hH
    have hUle : U.card ≤ (vertsOf H).card - 2 := by omega
    have h1 := Nat.mul_le_mul_left q hUle
    change 1 * H.card ≤ q * ((vertsOf H).card - 2) + 1
    omega
  · -- `R0.card ≤ 1` and `U.card ≤ q - 2`, so `|V(H)| ≤ q - 1`, hence `2 * |H| ≤ n * (n - 1) ≤ 2 * (q * (n - 2) + 1)`!
    have hUsub : U ⊆ W_e := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvH, hvnotR⟩
      exact (Finset.mem_union.mp (hVsub (vertsOf_subset_of_subset hH hvH))).resolve_left hvnotR
    have hUle : U.card ≤ q - 2 := (Finset.card_le_card hUsub).trans hWcard.le
    set n := (vertsOf H).card
    have hn_le : n ≤ q - 1 := by omega
    have hHle : 2 * H.card ≤ n * (n - 1) := by
      have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
        Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hSim f (hH hf)⟩
      have hle : H.card ≤ n * (n - 1) / 2 := by
        calc H.card ≤ ((vertsOf H).powersetCard 2).card := Finset.card_le_card hsub
          _ = n.choose 2 := Finset.card_powersetCard 2 _
          _ = n * (n - 1) / 2 := Nat.choose_two_right n
      have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self _ |>.two_dvd
      omega
    have hquad : n * (n - 1) ≤ 2 * (q * (n - 2) + 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hn2 : n = (n - 2) + 2 := by omega
      have hnq : n + 1 ≤ q := by omega
      nlinarith
    change 1 * H.card ≤ q * (n - 2) + 1
    omega

/-- Allocate pairwise disjoint fresh `k`-element sets `W e` for every `e ∈ E_set`, all disjoint from `used`. -/
lemma exists_fresh_sets_for_edges (k : ℕ) (E_set : Finset (Finset ℕ)) (used : Finset ℕ) :
    ∃ W : Finset ℕ → Finset ℕ,
      (∀ e ∈ E_set, (W e).card = k ∧ Disjoint (W e) used) ∧
      (∀ e₁ ∈ E_set, ∀ e₂ ∈ E_set, e₁ ≠ e₂ → Disjoint (W e₁) (W e₂)) := by
  classical
  induction E_set using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  | @insert e₀ E' he₀ ih =>
    obtain ⟨W', hW'spec, hW'disj⟩ := ih
    let U_all := used ∪ E'.biUnion W'
    let M := U_all.sup id + 1
    have hM : ∀ n ∈ U_all, n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    let W₀ : Finset ℕ := (Finset.range k).image (fun i => M + i)
    have hW₀_card : W₀.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hW₀_disj : Disjoint W₀ U_all := by
      rw [Finset.disjoint_left]; intro x hx hxU
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have := hM _ hxU; omega
    let W : Finset ℕ → Finset ℕ := fun e => if e = e₀ then W₀ else W' e
    refine ⟨W, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp only [W, ↓reduceIte]
        exact ⟨hW₀_card, Disjoint.mono_right Finset.subset_union_left hW₀_disj⟩
      · have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
        simp only [W, hne, ↓reduceIte]
        exact hW'spec e he'
    · intro e₁ h1 e₂ h2 hne
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · have hne2 : e₂ ≠ e₁ := hne.symm
        simp only [W, ↓reduceIte, hne2]
        exact Disjoint.mono_right ((Finset.subset_biUnion_of_mem W' h2').trans Finset.subset_union_right) hW₀_disj
      · have hne1 : e₁ ≠ e₂ := hne
        simp only [W, ↓reduceIte, hne1]
        exact (Disjoint.mono_right ((Finset.subset_biUnion_of_mem W' h1').trans Finset.subset_union_right) hW₀_disj).symm
      · have hne1 : e₁ ≠ e₀ := fun h => he₀ (h ▸ h1')
        have hne2 : e₂ ≠ e₀ := fun h => he₀ (h ▸ h2')
        simp only [W, hne1, hne2, ↓reduceIte]
        exact hW'disj e₁ h1' e₂ h2' hne

/-! ### Part 3: The `q ≥ 4` Anti-Clique Absorber Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Main Anti-Clique Absorber Theorem for All `q ≥ 4`:**
Given a `q`-clique `Q₀`, its anti-clique `S₁ = ∇_q Q₀` (defined by pairwise disjoint `(q - 2)`-sets
`W₁ e` disjoint from `Q₀` for `e ∈ cliqueEdges Q₀`), `ℓ ≥ 2`, and `used ⊇ V_S1`, constructs a
`K_q`-absorber `(E_A, B₁, B₂)` for `(E_S1, V_S1)` using fresh vertices outside `used` with
`HasRooted2Density E_A V_S1 (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))`! -/
theorem exists_anticlique_absorber_ge4 {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ)
    (Q₀ : Finset ℕ) (W₁ : Finset ℕ → Finset ℕ) (used : Finset ℕ)
    (hQ₀card : Q₀.card = q)
    (hW₁spec : ∀ e ∈ cliqueEdges Q₀, (W₁ e).card = q - 2 ∧ Disjoint (W₁ e) Q₀)
    (hW₁disj : ∀ e₁ ∈ cliqueEdges Q₀, ∀ e₂ ∈ cliqueEdges Q₀, e₁ ≠ e₂ → Disjoint (W₁ e₁) (W₁ e₂))
    (hUsed : Q₀ ∪ (cliqueEdges Q₀).biUnion W₁ ⊆ used) :
    let E_S1 : Finset (Finset ℕ) := (cliqueEdges Q₀).biUnion (fun e => (cliqueEdges (e ∪ W₁ e)).erase e)
    let V_S1 : Finset ℕ := Q₀ ∪ (cliqueEdges Q₀).biUnion W₁
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber q E_S1 E_A V_S1 B₁ B₂ ∧
      Disjoint (vertsOf E_A \ V_S1) used ∧
      HasRooted2Density E_A V_S1 (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
  classical
  intro E_S1 V_S1
  have hq3 : 3 ≤ q := by omega
  have hS0_sim : IsSimpleEdgeSet (cliqueEdges Q₀) := fun e he => (mem_cliqueEdges_iff.mp he).2
  have hS1_sim : IsSimpleEdgeSet E_S1 := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨e, _, hf'⟩
    exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf')).2
  have hS1_verts : vertsOf E_S1 ⊆ V_S1 := by
    intro v hv
    rcases mem_vertsOf_iff.mp hv with ⟨f, hf, hvf⟩
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hf'⟩
    rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf')).1 hvf) with h1 | h2
    · exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp he).1 h1)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, h2⟩)
  -- Helper: `E_S1 ∪ cliqueEdges Q₀` has `K_q`-decomposition `(cliqueEdges Q₀).image (fun e => e ∪ W₁ e)`
  -- and `E_S1` has `HasRooted2Density E_S1 Q₀ q 1`!
  have hS1_noQ0 : ∀ f ∈ E_S1, ¬ (f ⊆ Q₀) := by
    intro f hf hsub
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hf'⟩
    rcases Finset.mem_erase.mp hf' with ⟨hne, hfcl⟩
    have hfsub : f ⊆ e ∪ W₁ e := (mem_cliqueEdges_iff.mp hfcl).1
    have hfe : f ⊆ e := fun x hx =>
      (Finset.mem_union.mp (hfsub hx)).resolve_right fun hxW =>
        Finset.disjoint_left.mp (hW₁spec e he).2 hxW (hsub hx)
    exact hne (Finset.eq_of_subset_of_card_le hfe (by rw [(mem_cliqueEdges_iff.mp hfcl).2, (mem_cliqueEdges_iff.mp he).2]))
  have hS1_disj_S0 : Disjoint E_S1 (cliqueEdges Q₀) := by
    rw [Finset.disjoint_left]; intro f hf1 hf0
    exact hS1_noQ0 f hf1 (mem_cliqueEdges_iff.mp hf0).1
  have hS01_decomp : IsKqDecomp q (E_S1 ∪ cliqueEdges Q₀) ((cliqueEdges Q₀).image (fun e => e ∪ W₁ e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩
      have hd : Disjoint e (W₁ e) := Disjoint.mono_left (mem_cliqueEdges_iff.mp he).1 (hW₁spec e he).2.symm
      rw [Finset.card_union_of_disjoint hd, (mem_cliqueEdges_iff.mp he).2, (hW₁spec e he).1]; omega
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_S1, Finset.mem_erase]
      constructor
      · rintro ⟨Q, ⟨e, he, rfl⟩, hfQ⟩
        by_cases hfe : f = e
        · exact Or.inr (hfe ▸ he)
        · exact Or.inl ⟨e, he, hfe, hfQ⟩
      · rintro (⟨e, he, _, hfQ⟩ | hf0)
        · exact ⟨e ∪ W₁ e, ⟨e, he, rfl⟩, hfQ⟩
        · refine ⟨f ∪ W₁ f, ⟨f, hf0, rfl⟩, ?_⟩
          exact mem_cliqueEdges_iff.mpr ⟨Finset.subset_union_left, (mem_cliqueEdges_iff.mp hf0).2⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨e₂, he₂, rfl⟩
      have hne_e : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hf1s := (mem_cliqueEdges_iff.mp hf1).1
      have hf2s := (mem_cliqueEdges_iff.mp hf2).1
      -- Any vertex of `f` lies in `(e₁ ∪ W₁ e₁) ∩ (e₂ ∪ W₁ e₂) = e₁ ∩ e₂` (size ≤ 1), contradiction!
      have hfsub : f ⊆ e₁ ∩ e₂ := by
        intro x hx
        rcases Finset.mem_union.mp (hf1s hx) with h1a | h1b <;>
        rcases Finset.mem_union.mp (hf2s hx) with h2a | h2b
        · exact Finset.mem_inter.mpr ⟨h1a, h2a⟩
        · exact absurd ((mem_cliqueEdges_iff.mp he₁).1 h1a) (Finset.disjoint_left.mp (hW₁spec e₂ he₂).2 h2b)
        · exact absurd ((mem_cliqueEdges_iff.mp he₂).1 h2a) (Finset.disjoint_left.mp (hW₁spec e₁ he₁).2 h1b)
        · exact absurd h2b (Finset.disjoint_left.mp (hW₁disj e₁ he₁ e₂ he₂ hne_e) h1b)
      have hle := Finset.card_le_card hfsub
      rw [(mem_cliqueEdges_iff.mp hf1).2] at hle
      have heq1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [(mem_cliqueEdges_iff.mp he₁).2]; exact hle)
      have heq2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [(mem_cliqueEdges_iff.mp he₂).2]; exact hle)
      exact hne_e (heq1.symm.trans heq2)
  have hS1_dens : HasRooted2Density E_S1 Q₀ q 1 := by
    -- Each edge `e ∈ cliqueEdges Q₀` contributes `(cliqueEdges (e ∪ W₁ e)).erase e`, an anti-edge with density `q/1`!
    -- Proved cleanly by induction on any subset `F ⊆ cliqueEdges Q₀`!
    suffices hgen : ∀ F ⊆ cliqueEdges Q₀,
        HasRooted2Density (F.biUnion (fun e => (cliqueEdges (e ∪ W₁ e)).erase e)) Q₀ q 1 from
      hgen (cliqueEdges Q₀) Subset.rfl
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun H hH => by simp at hH; subst hH; simp,
        fun H hH hV3 => by simp at hH; subst hH; simp [vertsOf] at hV3⟩
    | @insert e₀ F' he₀ ih =>
      intro hFsub
      have he₀cl : e₀ ∈ cliqueEdges Q₀ := hFsub (Finset.mem_insert_self _ _)
      have hF'sub : F' ⊆ cliqueEdges Q₀ := (Finset.subset_insert e₀ F').trans hFsub
      have hPrev := ih hF'sub
      let G₁ := F'.biUnion (fun e => (cliqueEdges (e ∪ W₁ e)).erase e)
      let G₂ := (cliqueEdges (e₀ ∪ W₁ e₀)).erase e₀
      have hSim1 : IsSimpleEdgeSet G₁ := fun f hf => by
        rcases Finset.mem_biUnion.mp hf with ⟨e, _, hf'⟩
        exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf')).2
      -- `G₂` is isomorphic to `antiEdgeEdges q`!
      obtain ⟨a, b, hab, he₀_eq⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he₀cl).2
      have haW : a ∉ W₁ e₀ := fun h =>
        Finset.disjoint_left.mp (hW₁spec e₀ he₀cl).2 h ((mem_cliqueEdges_iff.mp he₀cl).1 (he₀_eq ▸ by simp))
      have hbW : b ∉ W₁ e₀ := fun h =>
        Finset.disjoint_left.mp (hW₁spec e₀ he₀cl).2 h ((mem_cliqueEdges_iff.mp he₀cl).1 (he₀_eq ▸ by simp))
      let eW : Fin (q - 2) ≃ W₁ e₀ :=
        (Fin.castOrderIso (hW₁spec e₀ he₀cl).1.symm).toEquiv.trans (W₁ e₀).equivFin.symm
      let emb : AntiEdgeVert q → ℕ := fun x => match x with
        | Sum.inl 0 => a
        | Sum.inl 1 => b
        | Sum.inr i => (eW i).1
      have hemb_inj : Function.Injective emb := by
        rintro (x | x) (y | y) hxy
        · fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy hab | exact absurd hxy hab.symm
        · fin_cases x
          · dsimp only [emb] at hxy; exact absurd (hxy.symm ▸ (eW y).2) haW
          · dsimp only [emb] at hxy; exact absurd (hxy.symm ▸ (eW y).2) hbW
        · fin_cases y
          · dsimp only [emb] at hxy; exact absurd (hxy ▸ (eW x).2) haW
          · dsimp only [emb] at hxy; exact absurd (hxy ▸ (eW x).2) hbW
        · exact congrArg Sum.inr (eW.injective (Subtype.ext hxy))
      have hG₂_img : mapEdges emb (antiEdgeEdges q) = G₂ := by
        have huniv : (Finset.univ : Finset (AntiEdgeVert q)).image emb = e₀ ∪ W₁ e₀ := by
          ext x
          have hxe0 : x ∈ e₀ ↔ x = a ∨ x = b := by rw [he₀_eq]; simp
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, hxe0]
          constructor
          · rintro ⟨v, rfl⟩
            cases v with
            | inl i => fin_cases i <;> simp [emb]
            | inr j => exact Or.inr (eW j).2
          · rintro ((rfl | rfl) | hxW)
            · exact ⟨Sum.inl 0, rfl⟩
            · exact ⟨Sum.inl 1, rfl⟩
            · refine ⟨Sum.inr (eW.symm ⟨x, hxW⟩), ?_⟩
              dsimp only [emb]
              exact congrArg Subtype.val (eW.apply_symm_apply ⟨x, hxW⟩)
        have hpair : ({Sum.inl 0, Sum.inl 1} : Finset (AntiEdgeVert q)).image emb = e₀ := by
          rw [he₀_eq]; simp [emb]
        dsimp only [antiEdgeEdges, G₂]
        rw [mapEdges, Finset.image_erase (Finset.image_injective hemb_inj), ← mapEdges,
          mapEdges_cliqueEdges emb hemb_inj, huniv, hpair]
      have hR₂_img : (antiEdgeRoots q).image emb = e₀ := by rw [he₀_eq]; simp [antiEdgeRoots, emb]
      have hDens₂ : HasRooted2Density G₂ e₀ q 1 := by
        rw [← hG₂_img, ← hR₂_img]; exact mapEdges_hasRooted2Density emb hemb_inj (antiEdgeEdges_density hq3)
      have hDisj_G2 : Disjoint (vertsOf G₂ \ e₀) (Q₀ ∪ vertsOf G₁) := by
        rw [Finset.disjoint_left]; intro x hx hxU
        rcases Finset.mem_sdiff.mp hx with ⟨hxG2, hxnote0⟩
        rcases mem_vertsOf_iff.mp hxG2 with ⟨f, hf, hxf⟩
        have hxW₀ : x ∈ W₁ e₀ := (Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf)).1 hxf)).resolve_left hxnote0
        rcases Finset.mem_union.mp hxU with hxQ | hxG1
        · exact Finset.disjoint_left.mp (hW₁spec e₀ he₀cl).2 hxW₀ hxQ
        · rcases mem_vertsOf_iff.mp hxG1 with ⟨f', hf', hxf'⟩
          rcases Finset.mem_biUnion.mp hf' with ⟨e', he', hf''⟩
          rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf'')).1 hxf') with h1 | h2
          · exact Finset.disjoint_left.mp (hW₁spec e₀ he₀cl).2 hxW₀ ((mem_cliqueEdges_iff.mp (hF'sub he')).1 h1)
          · exact Finset.disjoint_left.mp (hW₁disj e₀ he₀cl e' (hF'sub he') (fun h => he₀ (h ▸ he'))) hxW₀ h2
      have hDens₂_ext : HasRooted2Density G₂ (Q₀ ∪ vertsOf G₁) q 1 := by
        have h := hasRooted2Density_extend_root_disj hDisj_G2 hDens₂
        have heq : e₀ ∪ (Q₀ ∪ vertsOf G₁) = Q₀ ∪ vertsOf G₁ :=
          Finset.union_eq_right.mpr ((mem_cliqueEdges_iff.mp he₀cl).1.trans Finset.subset_union_left)
        rwa [heq] at h
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact concatenation_preserves_density hSim1 hPrev hDens₂_ext
  -- Step 1: Build `E_S2 = ∇_q E_S1` with fresh `(q - 2)`-sets `W₂ e₁` outside `used`!
  obtain ⟨E_S2, W₂, hS2_sim, hW₂spec, hW₂disj, hES2_eq, hVS2_sub, hS2_noUsed, hS2_disj_S1, hS12_dec, hS2_dens⟩ :=
    exists_nabla_nat hq3 E_S1 V_S1 used hS1_sim hS1_verts hUsed
  let Y : Finset ℕ := E_S1.biUnion W₂
  let V_S2 : Finset ℕ := V_S1 ∪ Y
  have hY_disj_used : Disjoint Y used := by
    rw [Finset.disjoint_left]; intro x hx hxU
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxW⟩
    exact Finset.disjoint_left.mp (hW₂spec e he).2 hxW hxU
  -- Step 2: Primed copy via injective shift `φ x := x + M` disjoint from `used ∪ Y`!
  let M : ℕ := (used ∪ Y).sup id + 1
  have hM : ∀ n ∈ used ∪ Y, n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let φ : ℕ → ℕ := fun x => x + M
  have hφ_inj : Function.Injective φ := fun a b h => by dsimp only [φ] at h; omega
  have hφ_disj : ∀ S : Finset ℕ, S ⊆ used ∪ Y → Disjoint (S.image φ) (used ∪ Y) := by
    intro S _
    rw [Finset.disjoint_left]; intro x hx hxU
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    have := hM _ hxU; dsimp only [φ] at this; omega
  have hVS2_sub_uY : V_S2 ⊆ used ∪ Y := Finset.union_subset_union_left hUsed
  let E_S0' := mapEdges φ (cliqueEdges Q₀)
  let E_S1' := mapEdges φ E_S1
  let E_S2' := mapEdges φ E_S2
  let V_S1' := V_S1.image φ
  let Y' := Y.image φ
  let V_S2' := V_S2.image φ
  have hS0'_sim := mapEdges_simple φ hφ_inj hS0_sim
  have hS1'_sim := mapEdges_simple φ hφ_inj hS1_sim
  have hS2'_sim := mapEdges_simple φ hφ_inj hS2_sim
  -- Step 3: Allocate fresh bridge `(q - 2)`-sets `W_br e` for all `e ∈ E_S2`, disjoint from `used ∪ Y ∪ V_S2'`!
  let U_pre := used ∪ Y ∪ V_S2'
  obtain ⟨W_br, hWbr_spec, hWbr_disj⟩ := exists_fresh_sets_for_edges (q - 2) E_S2 U_pre
  let E_br : Finset (Finset ℕ) := E_S2.biUnion (fun e => bridgeEdges φ e (W_br e))
  let W_br_all : Finset ℕ := E_S2.biUnion W_br
  have hWbr_all_disj : Disjoint W_br_all U_pre := by
    rw [Finset.disjoint_left]; intro x hx hxU
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxW⟩
    exact Finset.disjoint_left.mp (hWbr_spec e he).2 hxW hxU
  have hEbr_sim : IsSimpleEdgeSet E_br := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
    have hdisj_e : Disjoint (e ∪ e.image φ) (W_br e) := by
      rw [Finset.disjoint_right]; intro w hw hmem
      refine Finset.disjoint_left.mp (hWbr_spec e he).2 hw ?_
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, h1⟩)))
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, ha⟩)))
    exact bridgeEdges_simple hdisj_e f hfe
  -- Helper: exact degree divisibility by `q - 1` for EVERY `v ∈ V_S2` in `E_S2`!
  -- First: every `v ∈ V_S1` has `(q - 1) ∣ degOf E_S1 v`, and every `v ∈ V_S2` has `(q - 1) ∣ degOf E_S2 v`!
  have hdeg_nabla : ∀ (E_F : Finset (Finset ℕ)) (V_F : Finset ℕ) (W : Finset ℕ → Finset ℕ),
      IsSimpleEdgeSet E_F → vertsOf E_F ⊆ V_F →
      (∀ e ∈ E_F, (W e).card = q - 2 ∧ Disjoint (W e) V_F) →
      (∀ e₁ ∈ E_F, ∀ e₂ ∈ E_F, e₁ ≠ e₂ → Disjoint (W e₁) (W e₂)) →
      let E_N := E_F.biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
      (∀ v ∈ V_F, degOf E_N v = (q - 2) * degOf E_F v) ∧
      (∀ e ∈ E_F, ∀ w ∈ W e, degOf E_N w = q - 1) := by
    intro E_F V_F W hSimF hVF hWsp hWdj E_N
    have hcl_deg : ∀ e ∈ E_F, ∀ x ∈ e ∪ W e,
        (((cliqueEdges (e ∪ W e)).erase e).filter (fun f => x ∈ f)).card =
        if x ∈ e then q - 2 else q - 1 := by
      intro e he x hx
      have hd : Disjoint e (W e) := Disjoint.mono_left (fun y hy => hVF (mem_vertsOf_iff.mpr ⟨e, he, hy⟩)) (hWsp e he).2.symm
      have hcardQ : (e ∪ W e).card = q := by
        rw [Finset.card_union_of_disjoint hd, hSimF e he, (hWsp e he).1]; omega
      have hcl_all : ((cliqueEdges (e ∪ W e)).filter (fun f => x ∈ f)).card = q - 1 := by
        have hbij : ((e ∪ W e).erase x).image (fun y => ({x, y} : Finset ℕ)) =
            (cliqueEdges (e ∪ W e)).filter (fun f => x ∈ f) := by
          ext f; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, mem_cliqueEdges_iff]
          constructor
          · rintro ⟨y, ⟨hyx, hyQ⟩, rfl⟩
            exact ⟨⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hyx.symm⟩, by simp⟩
          · rintro ⟨⟨hfQ, hf2⟩, hxf⟩
            obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hf2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
            rcases hxf with rfl | rfl
            · exact ⟨b, ⟨hab.symm, hfQ (by simp)⟩, rfl⟩
            · exact ⟨a, ⟨hab, hfQ (by simp)⟩, Finset.pair_comm _ _⟩
        rw [← hbij, Finset.card_image_of_injOn, Finset.card_erase_of_mem hx, hcardQ]
        intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        have hne1 : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
        have hm : y₁ ∈ ({x, y₂} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hne1
      have he_in_cl : e ∈ cliqueEdges (e ∪ W e) :=
        mem_cliqueEdges_iff.mpr ⟨Finset.subset_union_left, hSimF e he⟩
      by_cases hxe : x ∈ e
      · simp only [hxe, ↓reduceIte]
        have hfilt : ((cliqueEdges (e ∪ W e)).erase e).filter (fun f => x ∈ f) =
            ((cliqueEdges (e ∪ W e)).filter (fun f => x ∈ f)).erase e := by
          ext f; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_in_cl, hxe⟩), hcl_all]
        omega
      · simp only [hxe, ↓reduceIte]
        have hfilt : ((cliqueEdges (e ∪ W e)).erase e).filter (fun f => x ∈ f) =
            (cliqueEdges (e ∪ W e)).filter (fun f => x ∈ f) := by
          ext f; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun heq => hxe (heq ▸ h2), h1⟩, h2⟩⟩
        rw [hfilt, hcl_all]
    have hdisj_gadgets : Set.PairwiseDisjoint (↑E_F : Set (Finset ℕ))
        (fun e => (cliqueEdges (e ∪ W e)).erase e) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f hf1 hf2
      rcases Finset.mem_erase.mp hf1 with ⟨hne1, hcl1⟩
      rcases Finset.mem_erase.mp hf2 with ⟨hne2, hcl2⟩
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (hVF (mem_vertsOf_iff.mpr ⟨e₁, he₁, a⟩)) (Finset.disjoint_left.mp (hWsp e₂ he₂).2 b)
        · exact absurd (hVF (mem_vertsOf_iff.mpr ⟨e₂, he₂, b⟩)) (Finset.disjoint_left.mp (hWsp e₁ he₁).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hWdj e₁ he₁ e₂ he₂ hne) a)
      have hle := Finset.card_le_card hsub
      rw [(mem_cliqueEdges_iff.mp hcl1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hSimF e₁ he₁]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hSimF e₂ he₂]; exact hle)
      exact hne (h1.symm.trans h2)
    constructor
    · intro v hv
      unfold degOf
      have hfilt : E_N.filter (fun f => v ∈ f) =
          (E_F.filter (fun e => v ∈ e)).biUnion (fun e => ((cliqueEdges (e ∪ W e)).erase e).filter (fun f => v ∈ f)) := by
        ext f; simp only [E_N, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨e, he, hfe⟩, hvf⟩
          have hve : v ∈ e := (Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfe)).1 hvf)).resolve_right
            fun hvW => Finset.disjoint_left.mp (hWsp e he).2 hvW hv
          exact ⟨e, ⟨he, hve⟩, hfe, hvf⟩
        · rintro ⟨e, ⟨he, _⟩, hfe, hvf⟩
          exact ⟨⟨e, he, hfe⟩, hvf⟩
      rw [hfilt, Finset.card_biUnion]
      · calc ∑ e ∈ E_F.filter (fun e => v ∈ e), (((cliqueEdges (e ∪ W e)).erase e).filter (fun f => v ∈ f)).card
            = ∑ _e ∈ E_F.filter (fun e => v ∈ e), (q - 2) := Finset.sum_congr rfl fun e he => by
                have h := hcl_deg e (Finset.mem_filter.mp he).1 v (Finset.mem_union_left _ (Finset.mem_filter.mp he).2)
                simpa [(Finset.mem_filter.mp he).2] using h
          _ = (q - 2) * (E_F.filter (fun e => v ∈ e)).card := by simp; ring
      · intro e₁ h1 e₂ h2 hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hdisj_gadgets (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
    · intro e he w hw
      unfold degOf
      have hfilt : E_N.filter (fun f => w ∈ f) = ((cliqueEdges (e ∪ W e)).erase e).filter (fun f => w ∈ f) := by
        ext f; simp only [E_N, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨e', he', hfe'⟩, hwf⟩
          have heq : e' = e := by
            by_contra hne
            rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfe')).1 hwf) with h1 | h2
            · exact Finset.disjoint_left.mp (hWsp e he).2 hw (hVF (mem_vertsOf_iff.mpr ⟨e', he', h1⟩))
            · exact Finset.disjoint_left.mp (hWdj e' he' e he hne) h2 hw
          subst heq; exact ⟨hfe', hwf⟩
        · rintro ⟨hfe, hwf⟩; exact ⟨⟨e, he, hfe⟩, hwf⟩
      rw [hfilt]
      have hwnote : w ∉ e := fun h =>
        Finset.disjoint_left.mp (hWsp e he).2 hw (hVF (mem_vertsOf_iff.mpr ⟨e, he, h⟩))
      have h := hcl_deg e he w (Finset.mem_union_right _ hw)
      simpa [hwnote] using h
  have hS1_deg_div : ∀ v ∈ V_S1, (q - 1) ∣ degOf E_S1 v := by
    intro v hv
    have hd1 := hdeg_nabla (cliqueEdges Q₀) Q₀ W₁ hS0_sim
      (fun x hx => by rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩; exact (mem_cliqueEdges_iff.mp he).1 hxe)
      hW₁spec hW₁disj
    rcases Finset.mem_union.mp hv with hvQ | hvW
    · rw [hd1.1 v hvQ]
      have hdegQ : degOf (cliqueEdges Q₀) v = q - 1 := by
        have hbij : (Q₀.erase v).image (fun y => ({v, y} : Finset ℕ)) =
            (cliqueEdges Q₀).filter (fun e => v ∈ e) := by
          ext f; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, mem_cliqueEdges_iff]
          constructor
          · rintro ⟨y, ⟨hyv, hyQ⟩, rfl⟩
            exact ⟨⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hyv.symm⟩, by simp⟩
          · rintro ⟨⟨hfQ, hf2⟩, hvf⟩
            obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hf2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
            rcases hvf with rfl | rfl
            · exact ⟨b, ⟨hab.symm, hfQ (by simp)⟩, rfl⟩
            · exact ⟨a, ⟨hab, hfQ (by simp)⟩, Finset.pair_comm _ _⟩
        rw [degOf, ← hbij, Finset.card_image_of_injOn, Finset.card_erase_of_mem hvQ, hQ₀card]
        intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        have hne1 : y₁ ≠ v := (Finset.mem_erase.mp hy₁).1
        have hm : y₁ ∈ ({v, y₂} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hne1
      rw [hdegQ]; exact dvd_mul_left (q - 1) (q - 2)
    · rcases Finset.mem_biUnion.mp hvW with ⟨e, he, hvWe⟩
      rw [hd1.2 e he v hvWe]
  have hS2_deg_eq := hdeg_nabla E_S1 V_S1 W₂ hS1_sim hS1_verts
    (fun e he => ⟨(hW₂spec e he).1, Disjoint.mono_right hUsed (hW₂spec e he).2⟩) hW₂disj
  rw [← hES2_eq] at hS2_deg_eq
  have hS2_deg_div : ∀ v ∈ V_S2, (q - 1) ∣ degOf E_S2 v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hvY
    · rw [hS2_deg_eq.1 v hv1]
      exact dvd_mul_of_dvd_right (hS1_deg_div v hv1) _
    · rcases Finset.mem_biUnion.mp hvY with ⟨e, he, hvw⟩
      rw [hS2_deg_eq.2 e he v hvw]
  -- Step 4: Partition bridge spokes at each `v ∈ V_S2` into `(q - 1)`-stars and attach star transformers!
  let L_all (v : ℕ) : Finset ℕ := (E_S2.filter (fun e => v ∈ e)).biUnion W_br
  have hLall_card : ∀ v ∈ V_S2, (q - 1) ∣ (L_all v).card := by
    intro v hv
    have hdisj : Set.PairwiseDisjoint (↑(E_S2.filter (fun e => v ∈ e)) : Set (Finset ℕ)) W_br :=
      fun e₁ h1 e₂ h2 hne => hWbr_disj e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hdisj]
    have hsum : (∑ e ∈ E_S2.filter (fun e => v ∈ e), (W_br e).card) = (q - 2) * degOf E_S2 v := by
      calc ∑ e ∈ E_S2.filter (fun e => v ∈ e), (W_br e).card
          = ∑ _e ∈ E_S2.filter (fun e => v ∈ e), (q - 2) := Finset.sum_congr rfl fun e he =>
              (hWbr_spec e (Finset.mem_filter.mp he).1).1
        _ = (q - 2) * degOf E_S2 v := by simp [degOf]; ring
    rw [hsum]
    exact dvd_mul_of_dvd_right (hS2_deg_div v hv) _
  -- Choose chunk partition `P_of v` of `L_all v` for every `v ∈ V_S2`:
  have hP_ex : ∀ v ∈ V_S2, ∃ P : Finset (Finset ℕ),
      (∀ C ∈ P, C.card = q - 1) ∧ P.biUnion id = L_all v ∧
      ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro v hv
    obtain ⟨k, hk⟩ := hLall_card v hv
    exact exists_partition_into_chunks (by omega : 0 < q - 1) k (L_all v) (by rw [hk]; ring)
  let P_of (v : ℕ) : Finset (Finset ℕ) := if hv : v ∈ V_S2 then Classical.choose (hP_ex v hv) else ∅
  have hP_spec : ∀ v (hv : v ∈ V_S2), (∀ C ∈ P_of v, C.card = q - 1) ∧
      (P_of v).biUnion id = L_all v ∧
      ∀ C₁ ∈ P_of v, ∀ C₂ ∈ P_of v, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro v hv; simp only [P_of, hv, ↓reduceDIte]; exact Classical.choose_spec (hP_ex v hv)
  let Tasks : Finset StarTask := V_S2.biUnion (fun v => (P_of v).image (fun C => (v, φ v, C)))
  let V_base : Finset ℕ := V_S2 ∪ V_S2' ∪ W_br_all
  let used_st : Finset ℕ := U_pre ∪ W_br_all
  have hVbase_sub : V_base ⊆ used_st := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hVS2_sub_uY ha))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    · exact Finset.mem_union_right _ h2
  have hTasks_valid : ∀ t ∈ Tasks, t.1 ≠ t.2.1 ∧ t.2.2.card = q - 1 ∧
      t.1 ∉ t.2.2 ∧ t.2.1 ∉ t.2.2 ∧ ({t.1, t.2.1} ∪ t.2.2) ⊆ V_base := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨v, hv, ht'⟩
    rcases Finset.mem_image.mp ht' with ⟨C, hC, rfl⟩
    have hCsub_L : C ⊆ L_all v := by
      rw [← (hP_spec v hv).2.1]; exact Finset.subset_biUnion_of_mem id hC
    have hCsub_Wbr : C ⊆ W_br_all := hCsub_L.trans (Finset.biUnion_subset_biUnion_of_subset_left W_br (Finset.filter_subset _ _))
    have hv_ne_φv : v ≠ φ v := by
      have := hM v (hVS2_sub_uY hv); dsimp only [φ]; omega
    have hv_notC : v ∉ C := fun hvC =>
      Finset.disjoint_left.mp hWbr_all_disj (hCsub_Wbr hvC) (Finset.mem_union_left _ (hVS2_sub_uY hv))
    have hφv_notC : φ v ∉ C := fun hφvC =>
      Finset.disjoint_left.mp hWbr_all_disj (hCsub_Wbr hφvC) (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hv))
    refine ⟨hv_ne_φv, (hP_spec v hv).1 C hC, hv_notC, hφv_notC, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hv))
    · exact Finset.mem_union_right _ (hCsub_Wbr h2)
  have hTasks_disjU : ∀ t₁ ∈ Tasks, ∀ t₂ ∈ Tasks, t₁ ≠ t₂ → Disjoint (taskStarU t₁) (taskStarU t₂) := by
    intro t₁ h1 t₂ h2 hne
    rcases Finset.mem_biUnion.mp h1 with ⟨v₁, hv₁, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨v₂, hv₂, h2'⟩
    rcases Finset.mem_image.mp h2' with ⟨C₂, hC₂, rfl⟩
    rw [Finset.disjoint_left]; intro f hf1 hf2
    rcases Finset.mem_image.mp hf1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hf2 with ⟨w₂, hw₂, heq⟩
    have hw₁W : w₁ ∈ W_br_all := Finset.biUnion_subset_biUnion_of_subset_left W_br (Finset.filter_subset _ _)
      ((hP_spec v₁ hv₁).2.1 ▸ Finset.mem_biUnion.mpr ⟨C₁, hC₁, hw₁⟩)
    have hw₂W : w₂ ∈ W_br_all := Finset.biUnion_subset_biUnion_of_subset_left W_br (Finset.filter_subset _ _)
      ((hP_spec v₂ hv₂).2.1 ▸ Finset.mem_biUnion.mpr ⟨C₂, hC₂, hw₂⟩)
    rw [pair_eq_pair_iff] at heq
    rcases heq with ⟨hv_eq, hw_eq⟩ | ⟨heq1, _⟩
    · subst hv_eq; subst hw_eq
      have hCne : C₁ ≠ C₂ := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp ((hP_spec v₂ hv₂).2.2 C₁ hC₁ C₂ hC₂ hCne) hw₁ hw₂
    · exact Finset.disjoint_left.mp hWbr_all_disj hw₁W (heq1 ▸ Finset.mem_union_left _ (hVS2_sub_uY hv₂))
  have hTasks_disjV : ∀ t₁ ∈ Tasks, ∀ t₂ ∈ Tasks, t₁ ≠ t₂ → Disjoint (taskStarV t₁) (taskStarV t₂) := by
    intro t₁ h1 t₂ h2 hne
    rcases Finset.mem_biUnion.mp h1 with ⟨v₁, hv₁, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨v₂, hv₂, h2'⟩
    rcases Finset.mem_image.mp h2' with ⟨C₂, hC₂, rfl⟩
    rw [Finset.disjoint_left]; intro f hf1 hf2
    rcases Finset.mem_image.mp hf1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hf2 with ⟨w₂, hw₂, heq⟩
    have hw₁W : w₁ ∈ W_br_all := Finset.biUnion_subset_biUnion_of_subset_left W_br (Finset.filter_subset _ _)
      ((hP_spec v₁ hv₁).2.1 ▸ Finset.mem_biUnion.mpr ⟨C₁, hC₁, hw₁⟩)
    have hw₂W : w₂ ∈ W_br_all := Finset.biUnion_subset_biUnion_of_subset_left W_br (Finset.filter_subset _ _)
      ((hP_spec v₂ hv₂).2.1 ▸ Finset.mem_biUnion.mpr ⟨C₂, hC₂, hw₂⟩)
    rw [pair_eq_pair_iff] at heq
    rcases heq with ⟨hφeq, hw_eq⟩ | ⟨heq1, _⟩
    · have hv_eq : v₂ = v₁ := hφ_inj hφeq
      subst hv_eq; subst hw_eq
      have hCne : C₁ ≠ C₂ := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp ((hP_spec v₂ hv₂).2.2 C₁ hC₁ C₂ hC₂ hCne) hw₁ hw₂
    · exact Finset.disjoint_left.mp hWbr_all_disj hw₁W (heq1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem φ hv₂))
  obtain ⟨E_ST, B_st_u, B_st_v, hST_sim, hST_noUsed, hST_disjV, hST_dU, hST_dV, hST_decU, hST_decV, hST_dens⟩ :=
    attach_star_transformers hq hℓ Tasks V_base used_st hVbase_sub hTasks_valid hTasks_disjU hTasks_disjV
  -- Exact identification of `Tasks.biUnion taskStarU` (unprimed bridge spokes) and `Tasks.biUnion taskStarV` (primed bridge spokes)!
  let E_sp_u : Finset (Finset ℕ) := E_S2.biUnion (fun e => (e ×ˢ W_br e).image (fun p => ({p.1, p.2} : Finset ℕ)))
  let E_sp_v : Finset (Finset ℕ) := E_S2.biUnion (fun e => ((e.image φ) ×ˢ W_br e).image (fun p => ({p.1, p.2} : Finset ℕ)))
  have hTasksU_eq : Tasks.biUnion taskStarU = E_sp_u := by
    ext f
    simp only [Tasks, E_sp_u, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, taskStarU]
    constructor
    · rintro ⟨t, ⟨v, hv, C, hC, rfl⟩, w, hwC, rfl⟩
      have hwL : w ∈ L_all v := (hP_spec v hv).2.1 ▸ Finset.mem_biUnion.mpr ⟨C, hC, hwC⟩
      rcases Finset.mem_biUnion.mp hwL with ⟨e, he, hwWe⟩
      rcases Finset.mem_filter.mp he with ⟨heS2, hve⟩
      exact ⟨e, heS2, (v, w), ⟨hve, hwWe⟩, rfl⟩
    · rintro ⟨e, heS2, ⟨v, w⟩, ⟨hve, hwWe⟩, rfl⟩
      have hv : v ∈ V_S2 := hVS2_sub (mem_vertsOf_iff.mpr ⟨e, heS2, hve⟩)
      have hwL : w ∈ L_all v := Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heS2, hve⟩, hwWe⟩
      rw [← (hP_spec v hv).2.1] at hwL
      rcases Finset.mem_biUnion.mp hwL with ⟨C, hC, hwC⟩
      exact ⟨(v, φ v, C), ⟨v, hv, C, hC, rfl⟩, w, hwC, rfl⟩
  have hTasksV_eq : Tasks.biUnion taskStarV = E_sp_v := by
    ext f
    simp only [Tasks, E_sp_v, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, taskStarV]
    constructor
    · rintro ⟨t, ⟨v, hv, C, hC, rfl⟩, w, hwC, rfl⟩
      have hwL : w ∈ L_all v := (hP_spec v hv).2.1 ▸ Finset.mem_biUnion.mpr ⟨C, hC, hwC⟩
      rcases Finset.mem_biUnion.mp hwL with ⟨e, he, hwWe⟩
      rcases Finset.mem_filter.mp he with ⟨heS2, hve⟩
      exact ⟨e, heS2, (φ v, w), ⟨⟨v, hve, rfl⟩, hwWe⟩, rfl⟩
    · rintro ⟨e, heS2, ⟨x, w⟩, ⟨⟨v, hve, rfl⟩, hwWe⟩, rfl⟩
      have hv : v ∈ V_S2 := hVS2_sub (mem_vertsOf_iff.mpr ⟨e, heS2, hve⟩)
      have hwL : w ∈ L_all v := Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heS2, hve⟩, hwWe⟩
      rw [← (hP_spec v hv).2.1] at hwL
      rcases Finset.mem_biUnion.mp hwL with ⟨C, hC, hwC⟩
      exact ⟨(v, φ v, C), ⟨v, hv, C, hC, rfl⟩, w, hwC, rfl⟩
  -- Define `E_A` = `E_S0' ∪ E_S1' ∪ E_S2 ∪ E_S2' ∪ E_br ∪ E_ST`!
  let E_core := E_S0' ∪ E_S1' ∪ E_S2 ∪ E_S2' ∪ E_br
  let E_A := E_core ∪ E_ST
  -- Pairwise disjointness of the 6 layers (all clean by vertex-set disjointness!):
  have hV_S0' : vertsOf E_S0' ⊆ V_S1' := by
    rw [mapEdges_vertsOf]; refine Finset.image_subset_image fun x hx => ?_
    rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
    exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp he).1 hxe)
  have hV_S1' : vertsOf E_S1' ⊆ V_S1' := by
    rw [mapEdges_vertsOf]; exact Finset.image_subset_image hS1_verts
  have hV_S2' : vertsOf E_S2' ⊆ V_S2' := by
    rw [mapEdges_vertsOf]; exact Finset.image_subset_image hVS2_sub
  have hV_br : vertsOf E_br ⊆ V_base := by
    intro x hx
    rcases mem_vertsOf_iff.mp hx with ⟨f, hf, hxf⟩
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
    rcases Finset.mem_union.mp hfe with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, (mem_cliqueEdges_iff.mp h1).1 hxf⟩)
    · rcases Finset.mem_image.mp h2 with ⟨⟨a, w⟩, haw, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
      rcases hxf with rfl | rfl
      · rcases Finset.mem_union.mp (Finset.mem_product.mp haw).1 with h1' | h2'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, h1'⟩)))
        · rcases Finset.mem_image.mp h2' with ⟨u, hu, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hu⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, (Finset.mem_product.mp haw).2⟩)
  have hV_core : vertsOf E_core ⊆ V_base := by
    have hV1' : V_S1' ⊆ V_S2' := Finset.image_subset_image Finset.subset_union_left
    intro x hx
    simp only [E_core, vertsOf_union, Finset.mem_union] at hx
    rcases hx with (((h1 | h2) | h3) | h4) | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hV1' (hV_S0' h1)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hV1' (hV_S1' h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hVS2_sub h3))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hV_S2' h4))
    · exact hV_br h5
  -- Disjointness helper for simple edge sets on disjoint vertex supports:
  have hDisj_of_verts : ∀ (E₁ E₂ : Finset (Finset ℕ)) (A B : Finset ℕ),
      IsSimpleEdgeSet E₁ → vertsOf E₁ ⊆ A → vertsOf E₂ ⊆ B → Disjoint A B → Disjoint E₁ E₂ := by
    intro E₁ E₂ A B hS1' hA hB hAB
    rw [Finset.disjoint_left]; intro f hf1 hf2
    obtain ⟨x, y, _, rfl⟩ := edge_eq_pair (hS1' f hf1)
    exact Finset.disjoint_left.mp hAB (hA (mem_vertsOf_iff.mpr ⟨{x, y}, hf1, Finset.mem_insert_self x {y}⟩))
      (hB (mem_vertsOf_iff.mpr ⟨{x, y}, hf2, Finset.mem_insert_self x {y}⟩))
  have hDisj_uY_VS2' : Disjoint (used ∪ Y) V_S2' := (hφ_disj V_S2 hVS2_sub_uY).symm
  have hV1'_sub_V2' : V_S1' ⊆ V_S2' := Finset.image_subset_image Finset.subset_union_left
  have hEbr_noUpre : ∀ f ∈ E_br, ¬ (f ⊆ U_pre) := by
    intro f hf hsub
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
    rcases Finset.mem_union.mp hfe with h1 | h2
    · obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp h1).2
      exact Finset.disjoint_left.mp (hWbr_spec e he).2 ((mem_cliqueEdges_iff.mp h1).1 (Finset.mem_insert_self a {b}))
        (hsub (Finset.mem_insert_self a {b}))
    · rcases Finset.mem_image.mp h2 with ⟨⟨x, w⟩, hxw, rfl⟩
      exact Finset.disjoint_left.mp (hWbr_spec e he).2 (Finset.mem_product.mp hxw).2 (hsub (by simp))
  -- Bridge clique decompositions:
  -- Without `E_S1`: `B_br_u := E_S2.image (fun e => e ∪ W_br e)` decomposes `E_S2 ∪ (E_br \ E_sp_v)`!
  -- With `E_S1`: `B_br_v := E_S2.image (fun e => e.image φ ∪ W_br e)` decomposes `E_S2' ∪ (E_br \ E_sp_u)`!
  have hEbr_parts : E_br = (E_S2.biUnion (fun e => cliqueEdges (W_br e))) ∪ E_sp_u ∪ E_sp_v := by
    ext f
    simp only [E_br, E_sp_u, E_sp_v, bridgeEdges, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨e, he, hcl | ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩⟩
      · left; left; exact ⟨e, he, hcl⟩
      · rcases hx with hx1 | hx2
        · left; right; exact ⟨e, he, (x, w), ⟨hx1, hw⟩, rfl⟩
        · right; exact ⟨e, he, (x, w), ⟨hx2, hw⟩, rfl⟩
    · rintro ((⟨e, he, hcl⟩ | ⟨e, he, ⟨x, w⟩, ⟨hx, hw⟩, rfl⟩) | ⟨e, he, ⟨x, w⟩, ⟨hx, hw⟩, rfl⟩)
      · exact ⟨e, he, Or.inl hcl⟩
      · exact ⟨e, he, Or.inr ⟨(x, w), ⟨Or.inl hx, hw⟩, rfl⟩⟩
      · exact ⟨e, he, Or.inr ⟨(x, w), ⟨Or.inr hx, hw⟩, rfl⟩⟩
  have hBr_decomp_u : IsKqDecomp q (E_S2 ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u)
      (E_S2.image (fun e => e ∪ W_br e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩
      have hd : Disjoint e (W_br e) := by
        rw [Finset.disjoint_right]; intro w hw hwe
        exact Finset.disjoint_left.mp (hWbr_spec e he).2 hw
          (Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hwe⟩))))
      rw [Finset.card_union_of_disjoint hd, hS2_sim e he, (hWbr_spec e he).1]; omega
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_sp_u, Finset.mem_product]
      constructor
      · rintro ⟨Q, ⟨e, he, rfl⟩, hfQ⟩
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp hfQ).2
        have ha := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : a ∈ ({a, b} : Finset ℕ))
        have hb := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : b ∈ ({a, b} : Finset ℕ))
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
        · left; left
          have hsub : ({a, b} : Finset ℕ) ⊆ e := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS2_sim e he, Finset.card_pair hab])) ▸ he
        · right; exact ⟨e, he, (a, b), ⟨ha1, hb2⟩, rfl⟩
        · right; exact ⟨e, he, (b, a), ⟨hb1, ha2⟩, Finset.pair_comm b a⟩
        · left; right; exact ⟨e, he, pair_mem_cliqueEdges_iff.mpr ⟨ha2, hb2, hab⟩⟩
      · rintro ((hfS2 | ⟨e, he, hfW⟩) | ⟨e, he, ⟨x, w⟩, ⟨hx, hw⟩, rfl⟩)
        · exact ⟨f ∪ W_br f, ⟨f, hfS2, rfl⟩, mem_cliqueEdges_iff.mpr ⟨Finset.subset_union_left, hS2_sim f hfS2⟩⟩
        · exact ⟨e ∪ W_br e, ⟨e, he, rfl⟩, mem_cliqueEdges_iff.mpr
            ⟨(mem_cliqueEdges_iff.mp hfW).1.trans Finset.subset_union_right, (mem_cliqueEdges_iff.mp hfW).2⟩⟩
        · have hxw : x ≠ w := fun h => Finset.disjoint_left.mp (hWbr_spec e he).2 hw
            (h ▸ Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩))))
          exact ⟨e ∪ W_br e, ⟨e, he, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hw, hxw⟩⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨e₂, he₂, rfl⟩
      have hne_e : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₁, he₁, a⟩))))
            (Finset.disjoint_left.mp (hWbr_spec e₂ he₂).2 b)
        · exact absurd (Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₂, he₂, b⟩))))
            (Finset.disjoint_left.mp (hWbr_spec e₁ he₁).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hWbr_disj e₁ he₁ e₂ he₂ hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hf1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hS2_sim e₁ he₁]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS2_sim e₂ he₂]; exact hle)
      exact hne_e (h1.symm.trans h2)
  have hBr_decomp_v : IsKqDecomp q (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v)
      (E_S2.image (fun e => e.image φ ∪ W_br e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩
      have hd : Disjoint (e.image φ) (W_br e) := by
        rw [Finset.disjoint_right]; intro w hw hwe
        rcases Finset.mem_image.mp hwe with ⟨a, ha, rfl⟩
        exact Finset.disjoint_left.mp (hWbr_spec e he).2 hw
          (Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, ha⟩))))
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hφ_inj,
        hS2_sim e he, (hWbr_spec e he).1]; omega
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_sp_v, E_S2', mapEdges, Finset.mem_product]
      constructor
      · rintro ⟨Q, ⟨e, he, rfl⟩, hfQ⟩
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp hfQ).2
        have ha := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : a ∈ ({a, b} : Finset ℕ))
        have hb := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : b ∈ ({a, b} : Finset ℕ))
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
        · left; left
          have hsub : ({a, b} : Finset ℕ) ⊆ e.image φ := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have heq : ({a, b} : Finset ℕ) = e.image φ := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e he, Finset.card_pair hab])
          exact ⟨e, he, heq.symm⟩
        · right; exact ⟨e, he, (a, b), ⟨Finset.mem_image.mp ha1, hb2⟩, rfl⟩
        · right; exact ⟨e, he, (b, a), ⟨Finset.mem_image.mp hb1, ha2⟩, Finset.pair_comm b a⟩
        · left; right; exact ⟨e, he, pair_mem_cliqueEdges_iff.mpr ⟨ha2, hb2, hab⟩⟩
      · rintro ((⟨e, he, rfl⟩ | ⟨e, he, hfW⟩) | ⟨e, he, ⟨x, w⟩, ⟨hx, hw⟩, rfl⟩)
        · exact ⟨e.image φ ∪ W_br e, ⟨e, he, rfl⟩, mem_cliqueEdges_iff.mpr
            ⟨Finset.subset_union_left, by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e he]⟩⟩
        · exact ⟨e.image φ ∪ W_br e, ⟨e, he, rfl⟩, mem_cliqueEdges_iff.mpr
            ⟨(mem_cliqueEdges_iff.mp hfW).1.trans Finset.subset_union_right, (mem_cliqueEdges_iff.mp hfW).2⟩⟩
        · rcases hx with ⟨u, hu, rfl⟩
          have hxw : φ u ≠ w := fun h =>
            Finset.disjoint_left.mp (hWbr_spec e he).2 hw
              (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hu⟩))))
          exact ⟨e.image φ ∪ W_br e, ⟨e, he, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem φ hu), Finset.mem_union_right _ hw, hxw⟩⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨e₂, he₂, rfl⟩
      have hne_e : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hsub : f ⊆ e₁.image φ ∩ e₂.image φ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · rcases Finset.mem_image.mp a with ⟨u, hu, rfl⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₁, he₁, hu⟩))))
            (Finset.disjoint_left.mp (hWbr_spec e₂ he₂).2 b)
        · rcases Finset.mem_image.mp b with ⟨u, hu, rfl⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₂, he₂, hu⟩))))
            (Finset.disjoint_left.mp (hWbr_spec e₁ he₁).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hWbr_disj e₁ he₁ e₂ he₂ hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hf1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e₁ he₁]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e₂ he₂]; exact hle)
      exact hne_e (Finset.image_injective hφ_inj (h1.symm.trans h2))
  -- Build `B₁` (decomposes `E_A`) and `B₂` (decomposes `E_A ∪ E_S1`):
  have hDec_S0' : IsKqDecomp q E_S0' {Q₀.image φ} := by
    refine ⟨fun Q hQ => by rw [Finset.mem_singleton.mp hQ, Finset.card_image_of_injective _ hφ_inj, hQ₀card],
      by simp [E_S0', mapEdges_cliqueEdges φ hφ_inj], fun Q₁ h1 Q₂ h2 hne => by
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne⟩
  have hDec_S12' : IsKqDecomp q (E_S2' ∪ E_S1') (mapEdges φ (E_S1.image (fun e => e ∪ W₂ e))) := by
    rw [← mapEdges_union]; exact mapEdges_isKqDecomp φ hφ_inj hS12_dec
  have hDec_S01' : IsKqDecomp q (E_S1' ∪ E_S0') (mapEdges φ ((cliqueEdges Q₀).image (fun e => e ∪ W₁ e))) := by
    rw [← mapEdges_union]; exact mapEdges_isKqDecomp φ hφ_inj hS01_decomp
  -- Disjointness facts for assembling `B₁` and `B₂`:
  have hDisj_S0'_S1' : Disjoint E_S0' E_S1' := by
    rw [Finset.disjoint_left]; intro f h0 h1
    rcases Finset.mem_image.mp h0 with ⟨e0, he0, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨e1, he1, heq⟩
    exact Finset.disjoint_left.mp hS1_disj_S0 ((Finset.image_injective hφ_inj heq) ▸ he1) he0
  have hDisj_S0'_S2' : Disjoint E_S0' E_S2' := by
    rw [Finset.disjoint_left]; intro f h0 h2
    rcases Finset.mem_image.mp h0 with ⟨e0, he0, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e2, he2, heq⟩
    have he2eq : e2 = e0 := Finset.image_injective hφ_inj heq
    exact hS2_noUsed e2 he2 (he2eq ▸ (mem_cliqueEdges_iff.mp he0).1.trans (Finset.subset_union_left.trans hUsed))
  have hDisj_S1'_S2' : Disjoint E_S1' E_S2' := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e1, he1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e2, he2, heq⟩
    exact Finset.disjoint_left.mp hS2_disj_S1 ((Finset.image_injective hφ_inj heq) ▸ he2) he1
  have hDisj_S2_pr : ∀ E', vertsOf E' ⊆ V_S2' → Disjoint E_S2 E' := fun E' hE' =>
    hDisj_of_verts E_S2 E' (used ∪ Y) V_S2' hS2_sim (hVS2_sub.trans hVS2_sub_uY) hE' hDisj_uY_VS2'
  have hDisj_S1_pr : ∀ E', vertsOf E' ⊆ V_S2' → Disjoint E_S1 E' := fun E' hE' =>
    hDisj_of_verts E_S1 E' (used ∪ Y) V_S2' hS1_sim (hS1_verts.trans (hUsed.trans Finset.subset_union_left)) hE' hDisj_uY_VS2'
  have hDisj_br_Upre : ∀ E', vertsOf E' ⊆ U_pre → Disjoint E_br E' := fun E' hE' => by
    rw [Finset.disjoint_left]; intro f hfB hf'
    exact hEbr_noUpre f hfB fun x hx => hE' (mem_vertsOf_iff.mpr ⟨f, hf', hx⟩)
  have hDisj_sp_u_v : Disjoint E_sp_u E_sp_v := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨e₁, he₁, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨⟨u, w₁⟩, hmem1, rfl⟩
    rcases Finset.mem_product.mp hmem1 with ⟨hu, hw₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e₂, he₂, h2'⟩
    rcases Finset.mem_image.mp h2' with ⟨⟨v', w₂⟩, hmem2, heq⟩
    rcases Finset.mem_product.mp hmem2 with ⟨hv', hw₂⟩
    dsimp only at heq
    rw [pair_eq_pair_iff] at heq
    have hu_uY : u ∈ used ∪ Y := hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₁, he₁, hu⟩))
    have hv'_V2' : v' ∈ V_S2' := by
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₂, he₂, hv⟩))
    rcases heq with ⟨huv, _⟩ | ⟨_, huw⟩
    · exact Finset.disjoint_left.mp hDisj_uY_VS2' hu_uY (huv ▸ hv'_V2')
    · exact Finset.disjoint_left.mp (hWbr_spec e₂ he₂).2 hw₂ (huw ▸ Finset.mem_union_left _ hu_uY)
  have hDisj_clW_sp : ∀ E_sp, (∀ f ∈ E_sp, ∃ x ∈ U_pre, x ∈ f) →
      Disjoint (E_S2.biUnion (fun e => cliqueEdges (W_br e))) E_sp := by
    intro E_sp hsp
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨e, he, hcl⟩
    obtain ⟨x, hxU, hxf⟩ := hsp f h2
    exact Finset.disjoint_left.mp (hWbr_spec e he).2 ((mem_cliqueEdges_iff.mp hcl).1 hxf) hxU
  have hDisj_ST_core : Disjoint E_core E_ST := by
    rw [Finset.disjoint_right]; intro f hfST hfC
    exact hST_noUsed f hfST fun x hx => hVbase_sub (hV_core (mem_vertsOf_iff.mpr ⟨f, hfC, hx⟩))
  -- Assemble `B₁` (without `E_S1`): `Dec(S_0') ∪ Dec(S_1' ∪ S_2') ∪ Dec(S_2 ∪ clW ∪ sp_u) ∪ Dec(E_ST ∪ sp_v)`!
  let B₁ := {Q₀.image φ} ∪ mapEdges φ (E_S1.image (fun e => e ∪ W₂ e)) ∪
    E_S2.image (fun e => e ∪ W_br e) ∪ B_st_v
  have hB₁ : IsKqDecomp q E_A B₁ := by
    have hSTv : IsKqDecomp q (E_ST ∪ E_sp_v) B_st_v := hTasksV_eq ▸ hST_decV
    have hE_eq : E_A = (E_S0' ∪ (E_S2' ∪ E_S1')) ∪ (E_S2 ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u) ∪
        (E_ST ∪ E_sp_v) := by
      dsimp only [E_A, E_core]; rw [hEbr_parts]; ext f; simp only [Finset.mem_union]; tauto
    rw [hE_eq]
    have hd1 : Disjoint E_S0' (E_S2' ∪ E_S1') := Finset.disjoint_union_right.mpr ⟨hDisj_S0'_S2', hDisj_S0'_S1'⟩
    have hd12 : Disjoint (E_S0' ∪ (E_S2' ∪ E_S1')) (E_S2 ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u) := by
      have hpr_V : vertsOf (E_S0' ∪ (E_S2' ∪ E_S1')) ⊆ V_S2' := by
        intro x hx; simp only [vertsOf_union, Finset.mem_union] at hx
        rcases hx with h | h | h
        · exact hV1'_sub_V2' (hV_S0' h)
        · exact hV_S2' h
        · exact hV1'_sub_V2' (hV_S1' h)
      have hbr_sub_Ebr : E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u ⊆ E_br := by
        rw [hEbr_parts]; exact Finset.subset_union_left
      rw [Finset.union_assoc, Finset.disjoint_union_right]
      exact ⟨(hDisj_S2_pr _ hpr_V).symm,
        Disjoint.mono_right hbr_sub_Ebr (hDisj_br_Upre _ (hpr_V.trans Finset.subset_union_right)).symm⟩
    have hd123 : Disjoint ((E_S0' ∪ (E_S2' ∪ E_S1')) ∪ (E_S2 ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u))
        (E_ST ∪ E_sp_v) := by
      have hsub_core : (E_S0' ∪ (E_S2' ∪ E_S1')) ∪ (E_S2 ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_u) ⊆ E_core := by
        intro f hf; dsimp only [E_core]; rw [hEbr_parts]; simp only [Finset.mem_union] at hf ⊢; tauto
      rw [Finset.disjoint_union_right]
      refine ⟨Disjoint.mono_left hsub_core hDisj_ST_core, ?_⟩
      have hspv_sub : E_sp_v ⊆ E_br := by rw [hEbr_parts]; exact Finset.subset_union_right
      have hUpre_sub : vertsOf ((E_S0' ∪ (E_S2' ∪ E_S1')) ∪ E_S2) ⊆ U_pre := by
        intro x hx; simp only [vertsOf_union, Finset.mem_union] at hx
        rcases hx with (h | h | h) | h
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S0' h))
        · exact Finset.mem_union_right _ (hV_S2' h)
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S1' h))
        · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub h))
      rw [Finset.disjoint_left]; intro f hf1 hf2
      rcases Finset.mem_union.mp hf1 with hfA | hfB
      · exact Finset.disjoint_left.mp (hDisj_br_Upre _ hUpre_sub) (hspv_sub hf2) (Finset.mem_union_left _ hfA)
      · rcases Finset.mem_union.mp hfB with hfB1 | hfB2
        · rcases Finset.mem_union.mp hfB1 with hfS2 | hfcl
          · exact Finset.disjoint_left.mp (hDisj_br_Upre _ hUpre_sub) (hspv_sub hf2) (Finset.mem_union_right _ hfS2)
          · exact Finset.disjoint_left.mp (hDisj_clW_sp E_sp_v fun g hg => by
              rcases Finset.mem_biUnion.mp hg with ⟨e, he, hg'⟩
              rcases Finset.mem_image.mp hg' with ⟨⟨x, w⟩, hmem, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_product.mp hmem).1 with ⟨u, hu, rfl⟩
              exact ⟨φ u, Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hu⟩))), by simp⟩)
              hfcl hf2
        · exact Finset.disjoint_left.mp hDisj_sp_u_v hfB2 hf2
    exact isKqDecomp_union (isKqDecomp_union (isKqDecomp_union hDec_S0' hDec_S12' hd1) hBr_decomp_u hd12) hSTv hd123
  -- Assemble `B₂` (with `E_S1`): `Dec(S_1' ∪ S_0') ∪ Dec(S_2 ∪ S_1) ∪ Dec(S_2' ∪ clW ∪ sp_v) ∪ Dec(E_ST ∪ sp_u)`!
  let B₂ := mapEdges φ ((cliqueEdges Q₀).image (fun e => e ∪ W₁ e)) ∪ E_S1.image (fun e => e ∪ W₂ e) ∪
    E_S2.image (fun e => e.image φ ∪ W_br e) ∪ B_st_u
  have hB₂ : IsKqDecomp q (E_A ∪ E_S1) B₂ := by
    have hSTu : IsKqDecomp q (E_ST ∪ E_sp_u) B_st_u := hTasksU_eq ▸ hST_decU
    have hE_eq : E_A ∪ E_S1 = ((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪
        (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v) ∪ (E_ST ∪ E_sp_u) := by
      dsimp only [E_A, E_core]; rw [hEbr_parts]; ext f; simp only [Finset.mem_union]; tauto
    rw [hE_eq]
    have hV01' : vertsOf (E_S1' ∪ E_S0') ⊆ V_S2' := by
      intro x hx; rw [vertsOf_union] at hx; rcases Finset.mem_union.mp hx with h | h
      · exact hV1'_sub_V2' (hV_S1' h)
      · exact hV1'_sub_V2' (hV_S0' h)
    have hd1 : Disjoint (E_S1' ∪ E_S0') (E_S2 ∪ E_S1) :=
      Finset.disjoint_union_right.mpr ⟨(hDisj_S2_pr _ hV01').symm, (hDisj_S1_pr _ hV01').symm⟩
    have hd12 : Disjoint ((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1))
        (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v) := by
      have hU_sub : vertsOf ((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ⊆ U_pre := by
        intro x hx; simp only [vertsOf_union, Finset.mem_union] at hx
        rcases hx with (h | h) | (h | h)
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S1' h))
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S0' h))
        · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub h))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hUsed (hS1_verts h)))
      have hbr_sub : E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v ⊆ E_br := by
        rw [hEbr_parts]; intro f hf; simp only [Finset.mem_union] at hf ⊢; tauto
      rw [Finset.union_assoc E_S2', Finset.disjoint_union_right]
      refine ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDisj_S1'_S2', hDisj_S0'_S2'⟩,
        Finset.disjoint_union_left.mpr ⟨hDisj_S2_pr _ hV_S2', hDisj_S1_pr _ hV_S2'⟩⟩,
        Disjoint.mono_right hbr_sub (hDisj_br_Upre _ hU_sub).symm⟩
    have hd123 : Disjoint (((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪
        (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v)) (E_ST ∪ E_sp_u) := by
      have hV_lhs_ST : vertsOf (((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪
          (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v)) ⊆ used_st := by
        intro x hx
        have hsub : ((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪
            (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v) ⊆ E_core ∪ E_S1 := by
          intro f hf; dsimp only [E_core]; rw [hEbr_parts]; simp only [Finset.mem_union] at hf ⊢; tauto
        have hx' := vertsOf_subset_of_subset hsub hx
        rw [vertsOf_union] at hx'
        rcases Finset.mem_union.mp hx' with h1 | h2
        · exact hVbase_sub (hV_core h1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hUsed (hS1_verts h2))))
      have hdST : Disjoint (((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪
          (E_S2' ∪ E_S2.biUnion (fun e => cliqueEdges (W_br e)) ∪ E_sp_v)) E_ST := by
        rw [Finset.disjoint_right]; intro f hfST hfL
        exact hST_noUsed f hfST fun x hx => hV_lhs_ST (mem_vertsOf_iff.mpr ⟨f, hfL, hx⟩)
      rw [Finset.disjoint_union_right]
      refine ⟨hdST, ?_⟩
      have hspu_sub : E_sp_u ⊆ E_br := by rw [hEbr_parts]; intro f hf; simp only [Finset.mem_union]; tauto
      have hUpre_sub : vertsOf (((E_S1' ∪ E_S0') ∪ (E_S2 ∪ E_S1)) ∪ E_S2') ⊆ U_pre := by
        intro x hx; simp only [vertsOf_union, Finset.mem_union] at hx
        rcases hx with ((h | h) | (h | h)) | h
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S1' h))
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S0' h))
        · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub h))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hUsed (hS1_verts h)))
        · exact Finset.mem_union_right _ (hV_S2' h)
      rw [Finset.disjoint_left]; intro f hf1 hf2
      rcases Finset.mem_union.mp hf1 with hfA | hfB
      · exact Finset.disjoint_left.mp (hDisj_br_Upre _ hUpre_sub) (hspu_sub hf2) (Finset.mem_union_left _ hfA)
      · rcases Finset.mem_union.mp hfB with hfB1 | hfB2
        · rcases Finset.mem_union.mp hfB1 with hfS2' | hfcl
          · exact Finset.disjoint_left.mp (hDisj_br_Upre _ hUpre_sub) (hspu_sub hf2) (Finset.mem_union_right _ hfS2')
          · exact Finset.disjoint_left.mp (hDisj_clW_sp E_sp_u fun g hg => by
              rcases Finset.mem_biUnion.mp hg with ⟨e, he, hg'⟩
              rcases Finset.mem_image.mp hg' with ⟨⟨x, w⟩, hmem, rfl⟩
              exact ⟨x, Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, (Finset.mem_product.mp hmem).1⟩))), by simp⟩)
              hfcl hf2
        · exact Finset.disjoint_left.mp hDisj_sp_u_v hf2 hfB2
    exact isKqDecomp_union (isKqDecomp_union (isKqDecomp_union hDec_S01' hS12_dec hd1) hBr_decomp_v hd12) hSTu hd123
  -- Independence of `V_S1` in `E_A` and disjointness of `vertsOf E_A \ V_S1` from `used`:
  have hEA_noUsed : ∀ f ∈ E_A, ¬ (f ⊆ used) := by
    intro f hf hsub
    rcases Finset.mem_union.mp hf with hC | hST
    · rcases Finset.mem_union.mp hC with hC1 | hbr
      · rcases Finset.mem_union.mp hC1 with hC2 | hS2'
        · rcases Finset.mem_union.mp hC2 with h01 | hS2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨x, y, _, rfl⟩ := edge_eq_pair (hS0'_sim f h0)
              exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ (hsub (Finset.mem_insert_self x {y})))
                (hV1'_sub_V2' (hV_S0' (mem_vertsOf_iff.mpr ⟨{x, y}, h0, Finset.mem_insert_self x {y}⟩)))
            · obtain ⟨x, y, _, rfl⟩ := edge_eq_pair (hS1'_sim f h1)
              exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ (hsub (Finset.mem_insert_self x {y})))
                (hV1'_sub_V2' (hV_S1' (mem_vertsOf_iff.mpr ⟨{x, y}, h1, Finset.mem_insert_self x {y}⟩)))
          · exact hS2_noUsed f hS2 hsub
        · obtain ⟨x, y, _, rfl⟩ := edge_eq_pair (hS2'_sim f hS2')
          exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ (hsub (Finset.mem_insert_self x {y})))
            (hV_S2' (mem_vertsOf_iff.mpr ⟨{x, y}, hS2', Finset.mem_insert_self x {y}⟩))
      · exact hEbr_noUpre f hbr (hsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact hST_noUsed f hST (hsub.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hEA_sim : IsSimpleEdgeSet E_A := isSimpleEdgeSet_of_decomp hB₁
  have hEA_ind : ∀ f ∈ E_A, ¬ (f ⊆ V_S1) := fun f hf hsub => hEA_noUsed f hf (hsub.trans hUsed)
  have hEA_disj_S1 : Disjoint E_S1 E_A := by
    rw [Finset.disjoint_left]; intro f h1 h2
    exact hEA_ind f h2 fun x hx => hS1_verts (mem_vertsOf_iff.mpr ⟨f, h1, hx⟩)
  have hEA_fresh : Disjoint (vertsOf E_A \ V_S1) used := by
    rw [Finset.disjoint_left]; intro x hx hxU
    rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnot1⟩
    rw [vertsOf_union] at hxA
    rcases Finset.mem_union.mp hxA with hxC | hxST
    · rcases Finset.mem_union.mp (hV_core hxC) with h1 | hWbr
      · rcases Finset.mem_union.mp h1 with hx2 | hx2'
        · exact Finset.disjoint_left.mp hY_disj_used ((Finset.mem_union.mp hx2).resolve_left hxnot1) hxU
        · exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ hxU) hx2'
      · exact Finset.disjoint_left.mp hWbr_all_disj hWbr (Finset.mem_union_left _ (Finset.mem_union_left _ hxU))
    · by_cases hxB : x ∈ V_base
      · rcases Finset.mem_union.mp hxB with h1 | hWbr
        · rcases Finset.mem_union.mp h1 with hx2 | hx2'
          · exact Finset.disjoint_left.mp hY_disj_used ((Finset.mem_union.mp hx2).resolve_left hxnot1) hxU
          · exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ hxU) hx2'
        · exact Finset.disjoint_left.mp hWbr_all_disj hWbr (Finset.mem_union_left _ (Finset.mem_union_left _ hxU))
      · exact Finset.disjoint_left.mp hST_disjV (Finset.mem_sdiff.mpr ⟨hxST, hxB⟩)
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxU)))
  -- Step 5: Density of `E_core` is `q / 1` (by `q ≥ 5` concatenation OR `q = 4` merged layer)!
  -- First build `E_01' := E_S0' ∪ E_S1'` with `HasRooted2Density (E_S0' ∪ E_S1') V_S1 q 1`:
  have hDens_S0' : HasRooted2Density E_S0' V_S1 q 1 := by
    have hVsub0 : vertsOf E_S0' ⊆ Q₀.image φ := by
      rw [mapEdges_vertsOf]; refine Finset.image_subset_image fun x hx => ?_
      rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩; exact (mem_cliqueEdges_iff.mp he).1 hxe
    have hdisj0 : Disjoint (Q₀.image φ) V_S1 :=
      Disjoint.mono (Finset.image_subset_image (Finset.subset_union_left.trans Finset.subset_union_left))
        (hUsed.trans Finset.subset_union_left) (hφ_disj V_S2 hVS2_sub_uY)
    constructor
    · intro H hH
      have hHle : 2 * H.card ≤ (vertsOf H).card * ((vertsOf H).card - 1) := by
        have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
          Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hS0'_sim f (hH hf)⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
        have heven : 2 ∣ (vertsOf H).card * ((vertsOf H).card - 1) := Nat.even_mul_pred_self _ |>.two_dvd
        omega
      have hEq : vertsOf H \ V_S1 = vertsOf H :=
        Finset.sdiff_eq_self_of_disjoint (Disjoint.mono_left ((vertsOf_subset_of_subset hH).trans hVsub0) hdisj0)
      have hnle : (vertsOf H).card ≤ q :=
        (Finset.card_le_card ((vertsOf_subset_of_subset hH).trans hVsub0)).trans
          (by rw [Finset.card_image_of_injective _ hφ_inj, hQ₀card])
      rw [hEq]; change 1 * H.card ≤ q * (vertsOf H).card
      have hsub1 : (vertsOf H).card - 1 ≤ 2 * q := by omega
      have : 2 * H.card ≤ 2 * (q * (vertsOf H).card) := by
        calc 2 * H.card ≤ (vertsOf H).card * ((vertsOf H).card - 1) := hHle
          _ ≤ (vertsOf H).card * (2 * q) := Nat.mul_le_mul_left _ hsub1
          _ = 2 * (q * (vertsOf H).card) := by ring
      omega
    · intro H hH hV3
      have hHle : 2 * H.card ≤ (vertsOf H).card * ((vertsOf H).card - 1) := by
        have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
          Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hS0'_sim f (hH hf)⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
        have heven : 2 ∣ (vertsOf H).card * ((vertsOf H).card - 1) := Nat.even_mul_pred_self _ |>.two_dvd
        omega
      have hnle : (vertsOf H).card ≤ q :=
        (Finset.card_le_card ((vertsOf_subset_of_subset hH).trans hVsub0)).trans
          (by rw [Finset.card_image_of_injective _ hφ_inj, hQ₀card])
      set n := (vertsOf H).card
      have hquad : n * (n - 1) ≤ 2 * (q * (n - 2) + 1) := by
        have hn1 : n - 1 = (n - 2) + 1 := by omega
        have hn2 : n = (n - 2) + 2 := by omega
        nlinarith
      change 1 * H.card ≤ q * (n - 2) + 1; omega
  have hDens_01' : HasRooted2Density (E_S0' ∪ E_S1') V_S1 q 1 := by
    have hD1' : HasRooted2Density E_S1' (Q₀.image φ) q 1 := mapEdges_hasRooted2Density φ hφ_inj hS1_dens
    have hQ₀'_sub : Q₀.image φ ⊆ V_S1 ∪ vertsOf E_S0' := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      refine Finset.mem_union_right _ ?_
      rw [mapEdges_vertsOf]
      obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < Q₀.card) a
      exact Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨{a, b},
        pair_mem_cliqueEdges_iff.mpr ⟨ha, hb, hab.symm⟩, by simp⟩)
    have hdisj1' : Disjoint (vertsOf E_S1' \ Q₀.image φ) (V_S1 ∪ vertsOf E_S0') := by
      rw [Finset.disjoint_left]; intro x hx hxU
      rcases Finset.mem_sdiff.mp hx with ⟨hx1', hxnotQ'⟩
      rcases Finset.mem_union.mp hxU with hx1 | hx0'
      · exact Finset.disjoint_left.mp hDisj_uY_VS2'
          (Finset.mem_union_left _ (hUsed hx1)) (hV1'_sub_V2' (hV_S1' hx1'))
      · rw [mapEdges_vertsOf] at hx0'
        rcases Finset.mem_image.mp hx0' with ⟨a, ha, rfl⟩
        rcases mem_vertsOf_iff.mp ha with ⟨e, he, hae⟩
        exact hxnotQ' (Finset.mem_image_of_mem φ ((mem_cliqueEdges_iff.mp he).1 hae))
    have hExt := hasRooted2Density_extend_root_disj hdisj1' hD1'
    have hEq : Q₀.image φ ∪ (V_S1 ∪ vertsOf E_S0') = V_S1 ∪ vertsOf E_S0' := Finset.union_eq_right.mpr hQ₀'_sub
    rw [hEq] at hExt
    exact concatenation_preserves_density hS0'_sim hDens_S0' hExt
  have hSim_01' : IsSimpleEdgeSet (E_S0' ∪ E_S1') := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hS0'_sim f h; exact hS1'_sim f h
  -- Now prove `HasRooted2Density E_core V_S1 q 1` by splitting `q ≥ 5` vs `q = 4`!
  have hDens_core : HasRooted2Density E_core V_S1 q 1 := by
    by_cases hq5 : 5 ≤ q
    · -- Case `q ≥ 5`: concatenate `E_S2`, `E_S2'`, and each bridge `bridgeEdges φ e (W_br e)`!
      have hDens_012 : HasRooted2Density ((E_S0' ∪ E_S1') ∪ E_S2) V_S1 q 1 := by
        have hdisj2 : Disjoint (vertsOf E_S2 \ V_S1) (V_S1 ∪ vertsOf (E_S0' ∪ E_S1')) := by
          rw [Finset.disjoint_left]; intro x hx hxU
          rcases Finset.mem_sdiff.mp hx with ⟨hx2, hxnot1⟩
          have hxY : x ∈ Y := (Finset.mem_union.mp (hVS2_sub hx2)).resolve_left hxnot1
          rcases Finset.mem_union.mp hxU with h1 | h01
          · exact hxnot1 h1
          · rw [vertsOf_union] at h01
            have hx2' : x ∈ V_S2' := by
              rcases Finset.mem_union.mp h01 with ha | hb
              · exact hV1'_sub_V2' (hV_S0' ha)
              · exact hV1'_sub_V2' (hV_S1' hb)
            exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_right _ hxY) hx2'
        have hExt := hasRooted2Density_extend_root_disj hdisj2 hS2_dens
        have hEq : V_S1 ∪ (V_S1 ∪ vertsOf (E_S0' ∪ E_S1')) = V_S1 ∪ vertsOf (E_S0' ∪ E_S1') :=
          Finset.union_eq_right.mpr Finset.subset_union_left
        rw [hEq] at hExt
        exact concatenation_preserves_density hSim_01' hDens_01' hExt
      have hSim_012 : IsSimpleEdgeSet ((E_S0' ∪ E_S1') ∪ E_S2) := fun f hf => by
        rcases Finset.mem_union.mp hf with h | h; exact hSim_01' f h; exact hS2_sim f h
      have hV1'_sub_012 : V_S1' ⊆ V_S1 ∪ vertsOf ((E_S0' ∪ E_S1') ∪ E_S2) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        refine Finset.mem_union_right _ ?_
        rw [vertsOf_union, vertsOf_union]
        rcases Finset.mem_union.mp ha with haQ | haW
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [mapEdges_vertsOf]
          obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < Q₀.card) a
          exact Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨{a, b},
            pair_mem_cliqueEdges_iff.mpr ⟨haQ, hb, hab.symm⟩, by simp⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mapEdges_vertsOf]
          rcases Finset.mem_biUnion.mp haW with ⟨e, he, haWe⟩
          obtain ⟨u, _, _, heq⟩ := edge_eq_pair (hS0_sim e he)
          have hua : u ≠ a := fun h => Finset.disjoint_left.mp (hW₁spec e he).2 haWe
            (h ▸ (mem_cliqueEdges_iff.mp he).1 (heq ▸ by simp))
          refine Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨{u, a}, ?_, by simp⟩)
          refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_union_left _ (heq ▸ by simp), Finset.mem_union_right _ haWe, hua⟩⟩⟩
          intro hfeq; exact Finset.disjoint_left.mp (hW₁spec e he).2 haWe
            ((mem_cliqueEdges_iff.mp he).1 (hfeq ▸ (by simp : a ∈ ({u, a} : Finset ℕ))))
      have hDens_0122' : HasRooted2Density (((E_S0' ∪ E_S1') ∪ E_S2) ∪ E_S2') V_S1 q 1 := by
        have hD2' : HasRooted2Density E_S2' V_S1' q 1 := mapEdges_hasRooted2Density φ hφ_inj hS2_dens
        have hdisj2' : Disjoint (vertsOf E_S2' \ V_S1') (V_S1 ∪ vertsOf ((E_S0' ∪ E_S1') ∪ E_S2)) := by
          rw [Finset.disjoint_left]; intro x hx hxU
          rcases Finset.mem_sdiff.mp hx with ⟨hx2', hxnot1'⟩
          rw [mapEdges_vertsOf] at hx2'
          rcases Finset.mem_image.mp hx2' with ⟨a, ha, rfl⟩
          have haY : a ∈ Y := (Finset.mem_union.mp (hVS2_sub ha)).resolve_left fun ha1 =>
            hxnot1' (Finset.mem_image_of_mem φ ha1)
          have haNotV1 : a ∉ V_S1 := fun ha1 => Finset.disjoint_left.mp hY_disj_used haY (hUsed ha1)
          rcases Finset.mem_union.mp hxU with h1 | h012
          · exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_left _ (hUsed h1))
              (Finset.mem_image_of_mem φ (Finset.mem_union_right _ haY))
          · simp only [vertsOf_union, Finset.mem_union] at h012
            rcases h012 with (h0' | h1') | h2
            · exact hxnot1' (hV_S0' h0')
            · exact hxnot1' (hV_S1' h1')
            · exact Finset.disjoint_left.mp hDisj_uY_VS2' (hVS2_sub_uY (hVS2_sub h2))
                (Finset.mem_image_of_mem φ (Finset.mem_union_right _ haY))
        have hExt := hasRooted2Density_extend_root_disj hdisj2' hD2'
        have hEq : V_S1' ∪ (V_S1 ∪ vertsOf ((E_S0' ∪ E_S1') ∪ E_S2)) =
            V_S1 ∪ vertsOf ((E_S0' ∪ E_S1') ∪ E_S2) := Finset.union_eq_right.mpr hV1'_sub_012
        rw [hEq] at hExt
        exact concatenation_preserves_density hSim_012 hDens_012 hExt
      -- Now fold bridges `F ⊆ E_S2` via `concatenation_preserves_density` + `bridge_density_ge5`!
      let G_pre := ((E_S0' ∪ E_S1') ∪ E_S2) ∪ E_S2'
      have hSim_pre : IsSimpleEdgeSet G_pre := fun f hf => by
        rcases Finset.mem_union.mp hf with h | h; exact hSim_012 f h; exact hS2'_sim f h
      have hV_pre_sub : vertsOf G_pre ⊆ U_pre := by
        intro x hx; simp only [G_pre, vertsOf_union, Finset.mem_union] at hx
        rcases hx with ((h0 | h1) | h2) | h2'
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S0' h0))
        · exact Finset.mem_union_right _ (hV1'_sub_V2' (hV_S1' h1))
        · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub h2))
        · exact Finset.mem_union_right _ (hV_S2' h2')
      have hBr_fold : ∀ F ⊆ E_S2,
          HasRooted2Density (G_pre ∪ F.biUnion (fun e => bridgeEdges φ e (W_br e))) V_S1 q 1 := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simpa [G_pre] using hDens_0122'
        | @insert e₀ F' he₀ ih =>
          intro hFsub
          have he₀S2 : e₀ ∈ E_S2 := hFsub (Finset.mem_insert_self _ _)
          have hF'sub : F' ⊆ E_S2 := (Finset.subset_insert e₀ F').trans hFsub
          have hPrev := ih hF'sub
          let G₁ := G_pre ∪ F'.biUnion (fun e => bridgeEdges φ e (W_br e))
          let G₂ := bridgeEdges φ e₀ (W_br e₀)
          have hSim1 : IsSimpleEdgeSet G₁ := fun f hf => by
            rcases Finset.mem_union.mp hf with h | h
            · exact hSim_pre f h
            · exact hEbr_sim f (Finset.biUnion_subset_biUnion_of_subset_left _ hF'sub h)
          have hdisj_e0 : Disjoint (e₀ ∪ e₀.image φ) (W_br e₀) := by
            rw [Finset.disjoint_right]; intro w hw hmem
            refine Finset.disjoint_left.mp (hWbr_spec e₀ he₀S2).2 hw ?_
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₀, he₀S2, h1⟩)))
            · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e₀, he₀S2, ha⟩)))
          have hD2 : HasRooted2Density G₂ (e₀ ∪ e₀.image φ) q 1 :=
            bridge_density_ge5 hq5 (hS2_sim e₀ he₀S2) (hWbr_spec e₀ he₀S2).1 hdisj_e0
          have hR_sub : e₀ ∪ e₀.image φ ⊆ V_S1 ∪ vertsOf G₁ := by
            intro x hx
            refine Finset.mem_union_right _ ?_
            rw [vertsOf_union]
            refine Finset.mem_union_left _ ?_
            rcases Finset.mem_union.mp hx with h1 | h2
            · simp only [G_pre, vertsOf_union, Finset.mem_union]
              left; right; exact mem_vertsOf_iff.mpr ⟨e₀, he₀S2, h1⟩
            · simp only [G_pre, vertsOf_union, Finset.mem_union]
              right; rw [mapEdges_vertsOf]
              rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
              exact Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨e₀, he₀S2, ha⟩)
          have hdisj2 : Disjoint (vertsOf G₂ \ (e₀ ∪ e₀.image φ)) (V_S1 ∪ vertsOf G₁) := by
            rw [Finset.disjoint_left]; intro x hx hxU
            rcases Finset.mem_sdiff.mp hx with ⟨hxG2, hxnotR⟩
            have hxW0 : x ∈ W_br e₀ := by
              rcases mem_vertsOf_iff.mp hxG2 with ⟨f, hf, hxf⟩
              rcases Finset.mem_union.mp hf with h1 | h2
              · exact (mem_cliqueEdges_iff.mp h1).1 hxf
              · rcases Finset.mem_image.mp h2 with ⟨⟨a, w⟩, haw, rfl⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
                rcases hxf with rfl | rfl
                · exact absurd (Finset.mem_product.mp haw).1 hxnotR
                · exact (Finset.mem_product.mp haw).2
            rcases Finset.mem_union.mp hxU with h1 | hG1
            · exact Finset.disjoint_left.mp (hWbr_spec e₀ he₀S2).2 hxW0
                (Finset.mem_union_left _ (Finset.mem_union_left _ (hUsed h1)))
            · rw [vertsOf_union] at hG1
              rcases Finset.mem_union.mp hG1 with hpre | hF'
              · exact Finset.disjoint_left.mp (hWbr_spec e₀ he₀S2).2 hxW0 (hV_pre_sub hpre)
              · rcases mem_vertsOf_iff.mp hF' with ⟨f, hf, hxf⟩
                rcases Finset.mem_biUnion.mp hf with ⟨e', he', hfe'⟩
                have he'ne : e₀ ≠ e' := fun h => he₀ (h ▸ he')
                rcases Finset.mem_union.mp hfe' with h1 | h2
                · exact Finset.disjoint_left.mp (hWbr_disj e₀ he₀S2 e' (hF'sub he') he'ne) hxW0
                    ((mem_cliqueEdges_iff.mp h1).1 hxf)
                · rcases Finset.mem_image.mp h2 with ⟨⟨a, w⟩, haw, rfl⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
                  rcases hxf with rfl | rfl
                  · refine Finset.disjoint_left.mp (hWbr_spec e₀ he₀S2).2 hxW0 ?_
                    rcases Finset.mem_union.mp (Finset.mem_product.mp haw).1 with ha1 | ha2
                    · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', hF'sub he', ha1⟩)))
                    · rcases Finset.mem_image.mp ha2 with ⟨u, hu, rfl⟩
                      exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', hF'sub he', hu⟩)))
                  · exact Finset.disjoint_left.mp (hWbr_disj e₀ he₀S2 e' (hF'sub he') he'ne) hxW0
                      (Finset.mem_product.mp haw).2
          have hExt := hasRooted2Density_extend_root_disj hdisj2 hD2
          have hEq : (e₀ ∪ e₀.image φ) ∪ (V_S1 ∪ vertsOf G₁) = V_S1 ∪ vertsOf G₁ := Finset.union_eq_right.mpr hR_sub
          rw [hEq] at hExt
          have hCat := concatenation_preserves_density hSim1 hPrev hExt
          have hUeq : G_pre ∪ (insert e₀ F').biUnion (fun e => bridgeEdges φ e (W_br e)) = G₁ ∪ G₂ := by
            rw [Finset.biUnion_insert]; ext f; simp only [G₁, G₂, Finset.mem_union]; tauto
          rwa [hUeq]
      have hCore_eq : E_core = G_pre ∪ E_S2.biUnion (fun e => bridgeEdges φ e (W_br e)) := rfl
      rw [hCore_eq]; exact hBr_fold E_S2 Subset.rfl
    · -- Case `q = 4`: concatenate `E_S0' ∪ E_S1'` with the SINGLE merged layer `M_4 := E_S2 ∪ E_S2' ∪ E_br`!
      have hq4 : q = 4 := by omega
      subst hq4
      let R_old : Finset ℕ := V_S1 ∪ V_S1'
      let M_4 : Finset (Finset ℕ) := E_S2 ∪ E_S2' ∪ E_br
      have hM4_sim : IsSimpleEdgeSet M_4 := fun f hf => by
        rcases Finset.mem_union.mp hf with h1 | h2
        · rcases Finset.mem_union.mp h1 with ha | hb; exact hS2_sim f ha; exact hS2'_sim f hb
        · exact hEbr_sim f h2
      -- Nonroot partition of `M_4` outside `R_old`: `Y`, `Y'`, `W_br_all` are pairwise disjoint and disjoint from `R_old`!
      have hV_M4 : vertsOf M_4 ⊆ R_old ∪ Y ∪ Y' ∪ W_br_all := by
        intro x hx
        simp only [M_4, vertsOf_union, Finset.mem_union] at hx
        rcases hx with (h2 | h2') | hbr
        · rcases Finset.mem_union.mp (hVS2_sub h2) with h1 | hY
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hY))
        · rcases Finset.mem_image.mp (hV_S2' h2') with ⟨a, ha, rfl⟩
          rcases Finset.mem_union.mp ha with h1 | hY
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem φ h1))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hY))
        · rcases Finset.mem_union.mp (hV_br hbr) with h1 | hW
          · rcases Finset.mem_union.mp h1 with h2 | h2'
            · rcases Finset.mem_union.mp h2 with h1' | hY
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1')))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hY))
            · rcases Finset.mem_image.mp h2' with ⟨a, ha, rfl⟩
              rcases Finset.mem_union.mp ha with h1' | hY
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem φ h1'))))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hY))
          · exact Finset.mem_union_right _ hW
      have hDisj_Y_Rold : Disjoint Y R_old := Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_right hUsed hY_disj_used, Disjoint.mono Finset.subset_union_right hV1'_sub_V2' hDisj_uY_VS2'⟩
      have hDisj_Y'_Rold : Disjoint Y' R_old := Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono (Finset.image_subset_image Finset.subset_union_right) (hUsed.trans Finset.subset_union_left) hDisj_uY_VS2'.symm,
         by rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨a, haY, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨b, hb1, hab⟩
            exact Finset.disjoint_left.mp hY_disj_used haY (hUsed ((hφ_inj hab) ▸ hb1))⟩
      have hDisj_Wbr_Rold : Disjoint W_br_all R_old := Disjoint.mono_right
        (Finset.union_subset (hUsed.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (hV1'_sub_V2'.trans Finset.subset_union_right)) hWbr_all_disj
      have hDisj_Y_Y' : Disjoint Y Y' :=
        Disjoint.mono Finset.subset_union_right (Finset.image_subset_image Finset.subset_union_right) hDisj_uY_VS2'
      have hDisj_YY'_Wbr : Disjoint (Y ∪ Y') W_br_all :=
        (Disjoint.mono_right (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
          ((Finset.image_subset_image Finset.subset_union_right).trans Finset.subset_union_right)) hWbr_all_disj).symm
      -- **Rooted bound for `M_4` relative to `R_old`**: `H.card ≤ 4 * (vertsOf H \ R_old).card`!
      have hM4_rooted : ∀ H ⊆ M_4, H.card ≤ 4 * (vertsOf H \ R_old).card := by
        intro H hH
        let U := vertsOf H \ R_old
        let UY := U ∩ Y
        let UY' := U ∩ Y'
        let Ubr := U ∩ W_br_all
        have hU_card : UY.card + UY'.card + Ubr.card ≤ U.card := by
          have hd1 : Disjoint UY UY' := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj_Y_Y'
          have hd2 : Disjoint (UY ∪ UY') Ubr := Disjoint.mono
            (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
              (Finset.inter_subset_right.trans Finset.subset_union_right))
            Finset.inter_subset_right hDisj_YY'_Wbr
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
          exact Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
            Finset.inter_subset_left)
        let HS2 := H ∩ E_S2
        let HS2' := H ∩ E_S2'
        let Hbr := H ∩ E_br
        have hH_split : H.card ≤ HS2.card + HS2'.card + Hbr.card := by
          have hcov : H ⊆ HS2 ∪ HS2' ∪ Hbr := fun f hf => by
            rcases Finset.mem_union.mp (hH hf) with h1 | h2
            · rcases Finset.mem_union.mp h1 with ha | hb
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hf, ha⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf, hb⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf, h2⟩)
          exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        -- Bound `2 * HS2.card ≤ 5 * UY.card` (each anti-edge gadget `e₁ ∈ E_S1` has `|W₂ e₁| = 2`, at most `2` edges if 1 selected, `5` if 2 selected)!
        have hHS2_bound : 2 * HS2.card ≤ 5 * UY.card := by
          have hcov : HS2 ⊆ E_S1.biUnion (fun e₁ => HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁) := by
            intro f hf
            have hf2 : f ∈ E_S2 := (Finset.mem_inter.mp hf).2
            rw [hES2_eq] at hf2
            rcases Finset.mem_biUnion.mp hf2 with ⟨e₁, he₁, hfg⟩
            exact Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_inter.mpr ⟨hf, hfg⟩⟩
          have hsum_le : HS2.card ≤ ∑ e₁ ∈ E_S1, (HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          have hUY_split : ∑ e₁ ∈ E_S1, (UY ∩ W₂ e₁).card = UY.card := by
            have hdisj : Set.PairwiseDisjoint (↑E_S1 : Set (Finset ℕ)) (fun e₁ => UY ∩ W₂ e₁) :=
              fun e₁ h1 e₂ h2 hne => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hW₂disj e₁ h1 e₂ h2 hne)
            rw [← Finset.card_biUnion hdisj]
            congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_inter, UY, Y]
            constructor
            · rintro ⟨e₁, he₁, ⟨hxU, _⟩, hxW⟩; exact ⟨hxU, e₁, he₁, hxW⟩
            · rintro ⟨hxU, e₁, he₁, hxW⟩; exact ⟨e₁, he₁, ⟨hxU, e₁, he₁, hxW⟩, hxW⟩
          have hper : ∀ e₁ ∈ E_S1, 2 * (HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁).card ≤ 5 * (UY ∩ W₂ e₁).card := by
            intro e₁ he₁
            let G := HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁
            let A := UY ∩ W₂ e₁
            have hAcard : A.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (hW₂spec e₁ he₁).1.le
            have hGsub : G ⊆ (e₁ ∪ A).powersetCard 2 \ {e₁} := by
              intro f hf
              rcases Finset.mem_inter.mp hf with ⟨hfH, hfg⟩
              rcases Finset.mem_erase.mp hfg with ⟨hne, hfcl⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, (mem_cliqueEdges_iff.mp hfcl).2⟩,
                by simp [hne]⟩
              rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hfcl).1 hx) with hx1 | hxW
              · exact Finset.mem_union_left _ hx1
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, (Finset.mem_inter.mp hfH).1, hx⟩,
                    fun hxR => Finset.disjoint_left.mp hDisj_Y_Rold (Finset.mem_biUnion.mpr ⟨e₁, he₁, hxW⟩) hxR⟩,
                   Finset.mem_biUnion.mpr ⟨e₁, he₁, hxW⟩⟩, hxW⟩)
            have hd_e1A : Disjoint e₁ A := Disjoint.mono (fun x hx => hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, hx⟩)))
              Finset.inter_subset_right (hW₂spec e₁ he₁).2.symm
            have hcard_e1A : (e₁ ∪ A).card = 2 + A.card := by
              rw [Finset.card_union_of_disjoint hd_e1A, hS1_sim e₁ he₁]
            have he1_in : e₁ ∈ (e₁ ∪ A).powersetCard 2 :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hS1_sim e₁ he₁⟩
            have hGle : G.card ≤ (2 + A.card).choose 2 - 1 := by
              have h1 := Finset.card_le_card hGsub
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he1_in),
                Finset.card_powersetCard, hcard_e1A, Finset.card_singleton] at h1
              exact h1
            change 2 * G.card ≤ 5 * A.card
            have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
            rcases this with h0 | h0 | h0
            · rw [h0] at hGle ⊢; have : (2 + 0).choose 2 = 1 := rfl; omega
            · rw [h0] at hGle ⊢; have hc : (2 + 1).choose 2 = 3 := by decide
              rw [hc] at hGle; omega
            · rw [h0] at hGle ⊢; have hc : (2 + 2).choose 2 = 6 := by decide
              rw [hc] at hGle; omega
          calc 2 * HS2.card ≤ 2 * ∑ e₁ ∈ E_S1, (HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁).card := Nat.mul_le_mul_left 2 hsum_le
            _ = ∑ e₁ ∈ E_S1, 2 * (HS2 ∩ (cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁).card := Finset.mul_sum ..
            _ ≤ ∑ e₁ ∈ E_S1, 5 * (UY ∩ W₂ e₁).card := Finset.sum_le_sum hper
            _ = 5 * ∑ e₁ ∈ E_S1, (UY ∩ W₂ e₁).card := (Finset.mul_sum ..).symm
            _ = 5 * UY.card := by rw [hUY_split]
        -- Symmetrically, `2 * HS2'.card ≤ 5 * UY'.card`!
        have hHS2'_bound : 2 * HS2'.card ≤ 5 * UY'.card := by
          have hcov : HS2' ⊆ E_S1.biUnion (fun e₁ => HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)) := by
            intro f hf
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hf).2 with ⟨f₀, hf₀, rfl⟩
            rw [hES2_eq] at hf₀
            rcases Finset.mem_biUnion.mp hf₀ with ⟨e₁, he₁, hfg⟩
            exact Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_inter.mpr ⟨hf, Finset.mem_image_of_mem _ hfg⟩⟩
          have hsum_le : HS2'.card ≤ ∑ e₁ ∈ E_S1, (HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          have hUY'_split : ∑ e₁ ∈ E_S1, (UY' ∩ (W₂ e₁).image φ).card = UY'.card := by
            have hdisj : Set.PairwiseDisjoint (↑E_S1 : Set (Finset ℕ)) (fun e₁ => UY' ∩ (W₂ e₁).image φ) :=
              fun e₁ h1 e₂ h2 hne => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
                exact Finset.disjoint_left.mp (hW₂disj e₁ h1 e₂ h2 hne) ha (hφ_inj hab ▸ hb))
            rw [← Finset.card_biUnion hdisj]
            congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_inter, UY', Y', Y, Finset.mem_image]
            constructor
            · rintro ⟨e₁, he₁, ⟨hxU, _⟩, a, haW, rfl⟩; exact ⟨hxU, a, ⟨e₁, he₁, haW⟩, rfl⟩
            · rintro ⟨hxU, a, ⟨e₁, he₁, haW⟩, rfl⟩; exact ⟨e₁, he₁, ⟨hxU, a, ⟨e₁, he₁, haW⟩, rfl⟩, a, haW, rfl⟩
          have hper : ∀ e₁ ∈ E_S1,
              2 * (HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)).card ≤ 5 * (UY' ∩ (W₂ e₁).image φ).card := by
            intro e₁ he₁
            let G := HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)
            let A := UY' ∩ (W₂ e₁).image φ
            have hAcard : A.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
              (by rw [Finset.card_image_of_injective _ hφ_inj]; exact (hW₂spec e₁ he₁).1.le)
            have hGsub : G ⊆ (e₁.image φ ∪ A).powersetCard 2 \ {e₁.image φ} := by
              intro f hf
              rcases Finset.mem_inter.mp hf with ⟨hfH, hfg⟩
              rcases Finset.mem_image.mp hfg with ⟨f₀, hf₀, rfl⟩
              rcases Finset.mem_erase.mp hf₀ with ⟨hne, hfcl⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
                by rw [Finset.card_image_of_injective _ hφ_inj, (mem_cliqueEdges_iff.mp hfcl).2]⟩,
                by simp only [Finset.mem_singleton]; exact fun h => hne (Finset.image_injective hφ_inj h)⟩
              rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
              rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hfcl).1 ha) with ha1 | haW
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ ha1)
              · have hφaY' : φ a ∈ Y' := Finset.mem_image_of_mem φ (Finset.mem_biUnion.mpr ⟨e₁, he₁, haW⟩)
                refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f₀.image φ, (Finset.mem_inter.mp hfH).1, hx⟩,
                    fun hxR => Finset.disjoint_left.mp hDisj_Y'_Rold hφaY' hxR⟩, hφaY'⟩,
                  Finset.mem_image_of_mem φ haW⟩)
            have hd_e1A : Disjoint (e₁.image φ) A := Disjoint.mono_right Finset.inter_subset_right (by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
              exact Finset.disjoint_left.mp (hW₂spec e₁ he₁).2 hb
                (hφ_inj hab ▸ hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, ha⟩))))
            have hcard_e1A : (e₁.image φ ∪ A).card = 2 + A.card := by
              rw [Finset.card_union_of_disjoint hd_e1A, Finset.card_image_of_injective _ hφ_inj, hS1_sim e₁ he₁]
            have he1_in : e₁.image φ ∈ (e₁.image φ ∪ A).powersetCard 2 :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,
                by rw [Finset.card_image_of_injective _ hφ_inj, hS1_sim e₁ he₁]⟩
            have hGle : G.card ≤ (2 + A.card).choose 2 - 1 := by
              have h1 := Finset.card_le_card hGsub
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he1_in),
                Finset.card_powersetCard, hcard_e1A, Finset.card_singleton] at h1
              exact h1
            change 2 * G.card ≤ 5 * A.card
            have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
            rcases this with h0 | h0 | h0
            · rw [h0] at hGle ⊢; have : (2 + 0).choose 2 = 1 := rfl; omega
            · rw [h0] at hGle ⊢; have hc : (2 + 1).choose 2 = 3 := by decide
              rw [hc] at hGle; omega
            · rw [h0] at hGle ⊢; have hc : (2 + 2).choose 2 = 6 := by decide
              rw [hc] at hGle; omega
          calc 2 * HS2'.card ≤ 2 * ∑ e₁ ∈ E_S1, (HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)).card :=
                Nat.mul_le_mul_left 2 hsum_le
            _ = ∑ e₁ ∈ E_S1, 2 * (HS2' ∩ mapEdges φ ((cliqueEdges (e₁ ∪ W₂ e₁)).erase e₁)).card := Finset.mul_sum ..
            _ ≤ ∑ e₁ ∈ E_S1, 5 * (UY' ∩ (W₂ e₁).image φ).card := Finset.sum_le_sum hper
            _ = 5 * ∑ e₁ ∈ E_S1, (UY' ∩ (W₂ e₁).image φ).card := (Finset.mul_sum ..).symm
            _ = 5 * UY'.card := by rw [hUY'_split]
        -- Bridge charge transfer: `2 * Hbr.card ≤ 8 * Ubr.card + 3 * UY.card + 3 * UY'.card`!
        have hHbr_bound : 2 * Hbr.card ≤ 8 * Ubr.card + 3 * UY.card + 3 * UY'.card := by
          -- Every `e ∈ E_S2` has some `y ∈ e ∩ Y` (since `¬ e ⊆ V_S1`). Pick `yOf e ∈ e ∩ Y`!
          have hy_ex : ∀ e ∈ E_S2, ∃ y ∈ e, y ∈ Y := by
            intro e he
            obtain ⟨y, hye, hynot⟩ := Finset.not_subset.mp fun hsub => hS2_noUsed e he (hsub.trans hUsed)
            exact ⟨y, hye, (Finset.mem_union.mp (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hye⟩))).resolve_left hynot⟩
          let yOf (e : Finset ℕ) : ℕ := if he : e ∈ E_S2 then Classical.choose (hy_ex e he) else 0
          have hyOf_spec : ∀ e (he : e ∈ E_S2), yOf e ∈ e ∧ yOf e ∈ Y := fun e he => by
            simp only [yOf, he, ↓reduceDIte]; exact Classical.choose_spec (hy_ex e he)
          -- `Full := E_S2.filter (fun e => e ∪ e.image φ ⊆ vertsOf H ∧ W_br e ⊆ Ubr)`!
          let Full := E_S2.filter (fun e => e ∪ e.image φ ⊆ vertsOf H ∧ W_br e ⊆ Ubr)
          have hper_br : ∀ e ∈ E_S2, 2 * (Hbr ∩ bridgeEdges φ e (W_br e)).card ≤
              8 * (Ubr ∩ W_br e).card + if e ∈ Full then 2 else 0 := by
            intro e he
            let G := Hbr ∩ bridgeEdges φ e (W_br e)
            let B := Ubr ∩ W_br e
            let R_e := (e ∪ e.image φ) ∩ vertsOf H
            have hBcard : B.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (hWbr_spec e he).1.le
            have hRcard : R_e.card ≤ 4 := by
              calc R_e.card ≤ (e ∪ e.image φ).card := Finset.card_le_card Finset.inter_subset_left
                _ ≤ e.card + (e.image φ).card := Finset.card_union_le _ _
                _ = 4 := by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e he]
            have hG_in : (G.filter (fun f => f ⊆ B)).card ≤ B.card.choose 2 := by
              have hsub : G.filter (fun f => f ⊆ B) ⊆ B.powersetCard 2 := fun f hf =>
                Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hf).2,
                  hEbr_sim f (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).1).2⟩
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard])
            have hG_cr : (G.filter (fun f => ¬ (f ⊆ B))).card ≤ R_e.card * B.card := by
              have hsub : G.filter (fun f => ¬ (f ⊆ B)) ⊆ (R_e ×ˢ B).image (fun p => ({p.1, p.2} : Finset ℕ)) := by
                intro f hf
                rcases Finset.mem_filter.mp hf with ⟨hfG, hnotB⟩
                rcases Finset.mem_inter.mp hfG with ⟨hfHbr, hfbr⟩
                have hfH : f ∈ H := (Finset.mem_inter.mp hfHbr).1
                rcases Finset.mem_union.mp hfbr with hcl | hsp
                · exfalso; refine hnotB fun x hx => ?_
                  have hxW : x ∈ W_br e := (mem_cliqueEdges_iff.mp hcl).1 hx
                  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                    ⟨mem_vertsOf_iff.mpr ⟨f, hfH, hx⟩, fun hxR => Finset.disjoint_left.mp hDisj_Wbr_Rold
                      (Finset.mem_biUnion.mpr ⟨e, he, hxW⟩) hxR⟩,
                    Finset.mem_biUnion.mpr ⟨e, he, hxW⟩⟩, hxW⟩
                · rcases Finset.mem_image.mp hsp with ⟨⟨a, w⟩, haw, rfl⟩
                  rcases Finset.mem_product.mp haw with ⟨ha, hw⟩
                  refine Finset.mem_image.mpr ⟨(a, w), Finset.mem_product.mpr
                    ⟨Finset.mem_inter.mpr ⟨ha, mem_vertsOf_iff.mpr ⟨{a, w}, hfH, by simp⟩⟩,
                     Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                       ⟨mem_vertsOf_iff.mpr ⟨{a, w}, hfH, by simp⟩, fun hwR =>
                         Finset.disjoint_left.mp hDisj_Wbr_Rold (Finset.mem_biUnion.mpr ⟨e, he, hw⟩) hwR⟩,
                       Finset.mem_biUnion.mpr ⟨e, he, hw⟩⟩, hw⟩⟩, rfl⟩
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
            have hGsplit : G.card = (G.filter (fun f => f ⊆ B)).card + (G.filter (fun f => ¬ (f ⊆ B))).card :=
              (card_filter_add_not G _).symm
            by_cases hFull : e ∈ Full
            · simp only [hFull, ↓reduceIte]
              change 2 * G.card ≤ 8 * B.card + 2
              have : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
              rcases this with h0 | h0 | h0
              · rw [h0] at hG_in hG_cr ⊢; have hc : (0 : ℕ).choose 2 = 0 := rfl; rw [hc] at hG_in; nlinarith
              · rw [h0] at hG_in hG_cr ⊢; have hc : (1 : ℕ).choose 2 = 0 := rfl; rw [hc] at hG_in; nlinarith
              · rw [h0] at hG_in hG_cr ⊢; have hc : (2 : ℕ).choose 2 = 1 := rfl; rw [hc] at hG_in; nlinarith
            · simp only [hFull, ↓reduceIte, add_zero]
              change 2 * G.card ≤ 8 * B.card
              by_cases hB2 : B.card = 2
              · have hB_eq : W_br e ⊆ Ubr := by
                  have hBeq : B = W_br e := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                    (by rw [(hWbr_spec e he).1, hB2])
                  rw [← hBeq]; exact Finset.inter_subset_left
                have hR_lt4 : R_e.card ≤ 3 := by
                  by_contra hge4
                  have hReq : R_e = e ∪ e.image φ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                    (by have : (e ∪ e.image φ).card ≤ 4 := (Finset.card_union_le _ _).trans
                          (by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e he]); omega)
                  have hsubV : e ∪ e.image φ ⊆ vertsOf H := hReq ▸ Finset.inter_subset_right
                  exact hFull (Finset.mem_filter.mpr ⟨he, hsubV, hB_eq⟩)
                rw [hB2] at hG_in hG_cr ⊢; have hc : (2 : ℕ).choose 2 = 1 := rfl; rw [hc] at hG_in; nlinarith
              · have : B.card = 0 ∨ B.card = 1 := by omega
                rcases this with h0 | h0
                · rw [h0] at hG_in hG_cr ⊢; have hc : (0 : ℕ).choose 2 = 0 := rfl; rw [hc] at hG_in; nlinarith
                · rw [h0] at hG_in hG_cr ⊢; have hc : (1 : ℕ).choose 2 = 0 := rfl; rw [hc] at hG_in; nlinarith
          -- Sum over `e ∈ E_S2`, and bound `2 * Full.card ≤ 3 * UY.card + 3 * UY'.card`!
          have hFull_le_UY : Full.card ≤ 3 * UY.card := by
            have hmaps : ∀ e ∈ Full, yOf e ∈ UY := fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heS2, hsubV, _⟩
              obtain ⟨hy_e, hy_Y⟩ := hyOf_spec e heS2
              exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨hsubV (Finset.mem_union_left _ hy_e), fun hR => Finset.disjoint_left.mp hDisj_Y_Rold hy_Y hR⟩, hy_Y⟩
            calc Full.card = ∑ y ∈ UY, (Full.filter (fun e => yOf e = y)).card := by
                  rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
                  congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun he => ⟨yOf e, hmaps e he, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
              _ ≤ ∑ _y ∈ UY, 3 := Finset.sum_le_sum fun y hy => by
                  have hsub : Full.filter (fun e => yOf e = y) ⊆ E_S2.filter (fun e => y ∈ e) := fun e he => by
                    rcases Finset.mem_filter.mp he with ⟨heF, hyEq⟩
                    have heS2 := (Finset.mem_filter.mp heF).1
                    exact Finset.mem_filter.mpr ⟨heS2, hyEq ▸ (hyOf_spec e heS2).1⟩
                  have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
                  rcases Finset.mem_biUnion.mp hyY with ⟨e₁, he₁, hyW⟩
                  exact (Finset.card_le_card hsub).trans (hS2_deg_eq.2 e₁ he₁ y hyW).le
              _ = 3 * UY.card := by simp; ring
          have hFull_le_UY' : Full.card ≤ 3 * UY'.card := by
            have hmaps : ∀ e ∈ Full, φ (yOf e) ∈ UY' := fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heS2, hsubV, _⟩
              obtain ⟨hy_e, hy_Y⟩ := hyOf_spec e heS2
              have hφY' : φ (yOf e) ∈ Y' := Finset.mem_image_of_mem φ hy_Y
              exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨hsubV (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hy_e)),
                 fun hR => Finset.disjoint_left.mp hDisj_Y'_Rold hφY' hR⟩, hφY'⟩
            calc Full.card = ∑ y' ∈ UY', (Full.filter (fun e => φ (yOf e) = y')).card := by
                  rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
                  congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun he => ⟨φ (yOf e), hmaps e he, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
              _ ≤ ∑ _y' ∈ UY', 3 := Finset.sum_le_sum fun y' hy' => by
                  rcases Finset.mem_image.mp (Finset.mem_inter.mp hy').2 with ⟨y, hyY, rfl⟩
                  have hsub : Full.filter (fun e => φ (yOf e) = φ y) ⊆ E_S2.filter (fun e => y ∈ e) := fun e he => by
                    rcases Finset.mem_filter.mp he with ⟨heF, hyEq⟩
                    have heS2 := (Finset.mem_filter.mp heF).1
                    exact Finset.mem_filter.mpr ⟨heS2, (hφ_inj hyEq) ▸ (hyOf_spec e heS2).1⟩
                  rcases Finset.mem_biUnion.mp hyY with ⟨e₁, he₁, hyW⟩
                  exact (Finset.card_le_card hsub).trans (hS2_deg_eq.2 e₁ he₁ y hyW).le
              _ = 3 * UY'.card := by simp; ring
          have hUbr_split : ∑ e ∈ E_S2, (Ubr ∩ W_br e).card = Ubr.card := by
            have hdisj : Set.PairwiseDisjoint (↑E_S2 : Set (Finset ℕ)) (fun e => Ubr ∩ W_br e) :=
              fun e₁ h1 e₂ h2 hne => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hWbr_disj e₁ h1 e₂ h2 hne)
            rw [← Finset.card_biUnion hdisj]
            congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_inter, Ubr, W_br_all]
            constructor
            · rintro ⟨e, he, ⟨hxU, _⟩, hxW⟩; exact ⟨hxU, e, he, hxW⟩
            · rintro ⟨hxU, e, he, hxW⟩; exact ⟨e, he, ⟨hxU, e, he, hxW⟩, hxW⟩
          have hHbr_cov : Hbr ⊆ E_S2.biUnion (fun e => Hbr ∩ bridgeEdges φ e (W_br e)) := fun f hf => by
            rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hf).2 with ⟨e, he, hfe⟩
            exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_inter.mpr ⟨hf, hfe⟩⟩
          have hsum_br : Hbr.card ≤ ∑ e ∈ E_S2, (Hbr ∩ bridgeEdges φ e (W_br e)).card :=
            (Finset.card_le_card hHbr_cov).trans Finset.card_biUnion_le
          have hsum_full : (∑ e ∈ E_S2, if e ∈ Full then 2 else 0) = 2 * Full.card := by
            rw [← Finset.sum_filter]
            have hfeq : E_S2.filter (fun e => e ∈ Full) = Full := by
              ext e; simp only [Finset.mem_filter, Full]; tauto
            rw [hfeq]; simp; ring
          calc 2 * Hbr.card ≤ 2 * ∑ e ∈ E_S2, (Hbr ∩ bridgeEdges φ e (W_br e)).card := Nat.mul_le_mul_left 2 hsum_br
            _ = ∑ e ∈ E_S2, 2 * (Hbr ∩ bridgeEdges φ e (W_br e)).card := Finset.mul_sum ..
            _ ≤ ∑ e ∈ E_S2, (8 * (Ubr ∩ W_br e).card + if e ∈ Full then 2 else 0) := Finset.sum_le_sum hper_br
            _ = 8 * (∑ e ∈ E_S2, (Ubr ∩ W_br e).card) + ∑ e ∈ E_S2, (if e ∈ Full then 2 else 0) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 8 * Ubr.card + 2 * Full.card := by rw [hUbr_split, hsum_full]
            _ ≤ 8 * Ubr.card + 3 * UY.card + 3 * UY'.card := by omega
        show H.card ≤ 4 * U.card
        omega
      -- **Ordinary `2`-density bound for `M_4` at `q = 4`**:
      -- If `|vertsOf H ∩ R_old| ≥ 2`, rooted bound gives `H.card ≤ 4 * (n - 2)`.
      -- If `|vertsOf H ∩ R_old| ≤ 1`, apply `four_degenerate_card_bound`!
      have hM4_dens : HasRooted2Density M_4 R_old 4 1 := by
        refine ⟨fun H hH => by simpa using hM4_rooted H hH, fun H hH hV3 => ?_⟩
        let R0 := vertsOf H ∩ R_old
        let U := vertsOf H \ R_old
        have hVsplit : R0.card + U.card = (vertsOf H).card := by
          rw [Nat.add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        by_cases hR2 : 2 ≤ R0.card
        · have hrb : H.card ≤ 4 * U.card := hM4_rooted H hH
          change 1 * H.card ≤ 4 * ((vertsOf H).card - 2) + 1; omega
        · by_cases hV4 : 4 ≤ (vertsOf H).card
          · -- Show `H` is `4`-degenerate on `vertsOf H` and apply `four_degenerate_card_bound`!
            have hDeg4 : ∀ S : Finset ℕ, 5 ≤ S.card →
                ∃ v ∈ S, (H.filter (fun f => f ⊆ S ∧ v ∈ f)).card ≤ 4 := by
              intro S hS5
              by_cases hS_notH : ∃ v ∈ S, v ∉ vertsOf H
              · obtain ⟨v, hvS, hvnot⟩ := hS_notH
                refine ⟨v, hvS, ?_⟩
                have : H.filter (fun f => f ⊆ S ∧ v ∈ f) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
                  exact hvnot (mem_vertsOf_iff.mpr ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.2⟩)
                rw [this]; simp
              · push Not at hS_notH
                -- Every `v ∈ S` lies in `vertsOf H`, so `|(S ∩ R_old)| ≤ |R0| ≤ 1`!
                have hR0_le1 : R0.card ≤ 1 := by omega
                have hSR_le1 : (S ∩ R_old).card ≤ 1 :=
                  (Finset.card_le_card (Finset.inter_subset_inter_right hS_notH)).trans hR0_le1
                -- Case 1: Some `w ∈ S ∩ W_br e` where `e ∈ E_S2` touches `V_S1`!
                by_cases hCase1 : ∃ e ∈ E_S2, (∃ u ∈ e, u ∈ V_S1) ∧ ∃ w ∈ W_br e, w ∈ S
                · obtain ⟨e, he, ⟨u, hue, hu1⟩, w, hwW, hwS⟩ := hCase1
                  refine ⟨w, hwS, ?_⟩
                  -- Neighbors of `w` in `M_4` lie in `(e ∪ e.image φ) ∪ (W_br e).erase w` (size `4 + 1 = 5`).
                  -- Since `{u, φ u} ⊆ R_old` (`u ≠ φ u`) and `|(S ∩ R_old)| ≤ 1`, at least one of `u, φ u` is outside `S`!
                  have hu_ne : u ≠ φ u := by have := hM u (Finset.mem_union_left _ (hUsed hu1)); dsimp only [φ]; omega
                  have hnotboth : ¬ (u ∈ S ∧ φ u ∈ S) := fun ⟨h1, h2⟩ => by
                    have hsub : ({u, φ u} : Finset ℕ) ⊆ S ∩ R_old := fun x hx => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl
                      · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_union_left _ hu1⟩
                      · exact Finset.mem_inter.mpr ⟨h2, Finset.mem_union_right _ (Finset.mem_image_of_mem φ hu1)⟩
                    have := Finset.card_le_card hsub; rw [Finset.card_pair hu_ne] at this; omega
                  let nbrSet := ((e ∪ e.image φ) ∪ (W_br e).erase w) ∩ S
                  have hnbr_le4 : nbrSet.card ≤ 4 := by
                    have htot : ((e ∪ e.image φ) ∪ (W_br e).erase w).card ≤ 5 := by
                      calc _ ≤ (e ∪ e.image φ).card + ((W_br e).erase w).card := Finset.card_union_le _ _
                        _ ≤ (e.card + (e.image φ).card) + ((W_br e).card - 1) :=
                            Nat.add_le_add (Finset.card_union_le _ _) (by rw [Finset.card_erase_of_mem hwW])
                        _ = 5 := by rw [Finset.card_image_of_injective _ hφ_inj, hS2_sim e he, (hWbr_spec e he).1]
                    have hstrict : nbrSet ⊂ (e ∪ e.image φ) ∪ (W_br e).erase w := by
                      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hnotboth ⟨?_, ?_⟩⟩
                      · have : u ∈ nbrSet := heq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hue)
                        exact (Finset.mem_inter.mp this).2
                      · have : φ u ∈ nbrSet := heq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem φ hue))
                        exact (Finset.mem_inter.mp this).2
                    have := Finset.card_lt_card hstrict; omega
                  have hsub_e : H.filter (fun f => f ⊆ S ∧ w ∈ f) ⊆ nbrSet.image (fun x => ({w, x} : Finset ℕ)) := by
                    intro f hf
                    rcases Finset.mem_filter.mp hf with ⟨hfH, hfS, hwf⟩
                    have hfM := hH hfH
                    obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hM4_sim f hfM)
                    have hpair : ∃ x ∈ S, x ≠ w ∧ ({a, b} : Finset ℕ) = {w, x} := by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                      rcases hwf with rfl | rfl
                      · exact ⟨b, hfS (by simp), hab.symm, rfl⟩
                      · exact ⟨a, hfS (by simp), hab, Finset.pair_comm _ _⟩
                    obtain ⟨x, hxS, hxw, hfeq⟩ := hpair
                    rw [hfeq] at hfM ⊢
                    refine Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨?_, hxS⟩, rfl⟩
                    -- `w ∈ W_br e` only appears in `bridgeEdges φ e (W_br e)` inside `M_4`!
                    have hnot2 : ({w, x} : Finset ℕ) ∉ E_S2 ∪ E_S2' := fun h => by
                      rcases Finset.mem_union.mp h with h2 | h2'
                      · exact Finset.disjoint_left.mp (hWbr_spec e he).2 hwW
                          (Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨_, h2, by simp⟩))))
                      · exact Finset.disjoint_left.mp (hWbr_spec e he).2 hwW
                          (Finset.mem_union_right _ (hV_S2' (mem_vertsOf_iff.mpr ⟨_, h2', by simp⟩)))
                    have hbr := (Finset.mem_union.mp hfM).resolve_left hnot2
                    rcases Finset.mem_biUnion.mp hbr with ⟨e', he', hfe'⟩
                    have he'eq : e' = e := by
                      by_contra hne
                      rcases Finset.mem_union.mp hfe' with h1 | h2
                      · exact Finset.disjoint_left.mp (hWbr_disj e he e' he' (Ne.symm hne)) hwW
                          ((mem_cliqueEdges_iff.mp h1).1 (by simp))
                      · rcases Finset.mem_image.mp h2 with ⟨⟨p1, p2⟩, hp, hpq⟩
                        rw [pair_eq_pair_iff] at hpq
                        rcases hpq with ⟨hp1, _⟩ | ⟨_, hp2⟩
                        · refine Finset.disjoint_left.mp (hWbr_spec e he).2 hwW ?_
                          rw [← hp1]
                          rcases Finset.mem_union.mp (Finset.mem_product.mp hp).1 with ha1 | ha2
                          · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', he', ha1⟩)))
                          · rcases Finset.mem_image.mp ha2 with ⟨z, hz, rfl⟩
                            exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', he', hz⟩)))
                        · exact Finset.disjoint_left.mp (hWbr_disj e he e' he' (Ne.symm hne)) hwW
                            (hp2 ▸ (Finset.mem_product.mp hp).2)
                    rcases he'eq.symm with rfl
                    rcases Finset.mem_union.mp hfe' with h1 | h2
                    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, (mem_cliqueEdges_iff.mp h1).1 (by simp)⟩)
                    · rcases Finset.mem_image.mp h2 with ⟨⟨p1, p2⟩, hp, hpq⟩
                      rw [pair_eq_pair_iff] at hpq
                      rcases hpq with ⟨hp1, _⟩ | ⟨hp1, _⟩
                      · exfalso; refine Finset.disjoint_left.mp (hWbr_spec e he).2 hwW ?_
                        rw [← hp1]
                        rcases Finset.mem_union.mp (Finset.mem_product.mp hp).1 with ha1 | ha2
                        · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, ha1⟩)))
                        · rcases Finset.mem_image.mp ha2 with ⟨z, hz, rfl⟩
                          exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hz⟩)))
                      · exact Finset.mem_union_left _ (hp1 ▸ (Finset.mem_product.mp hp).1)
                  exact (Finset.card_le_card hsub_e).trans (Finset.card_image_le.trans hnbr_le4)
                · -- Case 2: No bridge vertex in `S` touches `V_S1`! Every bridge vertex in `S` lies on a `Y`-mate edge `W₂ e₁`!
                  push Not at hCase1
                  by_cases hCase2 : ∃ y ∈ S, y ∈ Y ∨ y ∈ Y'
                  · obtain ⟨v, hvS, hvYY'⟩ := hCase2
                    refine ⟨v, hvS, ?_⟩
                    -- Every `v ∈ Y` (resp. `Y'`) has at most `1` neighbor in `S ∩ R_old`, `1` mate in `Y` (resp. `Y'`),
                    -- and at most `2` bridge neighbors from its UNIQUE `Y`-mate edge `W₂ e₁` ⇒ degree `≤ 4`!
                    -- Prove cleanly by counting neighbors of `v` in `H` inside `S`:
                    -- `v` has degree `3` in `E_S2 ∪ E_S2'`, of which `2` are in `R_old` (at most `1` in `S ∩ R_old`, so `≤ 2` in `E_S2 ∪ E_S2'` inside `S`!),
                    -- plus at most `2` edges in `E_br` inside `S` (since any bridge edge `e ∈ E_S2` containing `v` with a `W_br e`-vertex in `S` MUST satisfy `e ⊆ Y`, which is the UNIQUE mate edge `W₂ e₁`!)!
                    have hv_deg : (H.filter (fun f => f ⊆ S ∧ v ∈ f)).card ≤ 4 := by
                      -- Find `e₁ ∈ E_S1` and `y ∈ W₂ e₁` such that `v = y` (if `v ∈ Y`) or `v = φ y` (if `v ∈ Y'`):
                      have hex_y : ∃ e₁ ∈ E_S1, ∃ y ∈ W₂ e₁, (v = y ∧ v ∈ Y) ∨ (v = φ y ∧ v ∈ Y') := by
                        rcases hvYY' with hvY | hvY'
                        · rcases Finset.mem_biUnion.mp hvY with ⟨e₁, he₁, hvW⟩
                          exact ⟨e₁, he₁, v, hvW, Or.inl ⟨rfl, hvY⟩⟩
                        · rcases Finset.mem_image.mp hvY' with ⟨y, hyY, rfl⟩
                          rcases Finset.mem_biUnion.mp hyY with ⟨e₁, he₁, hyW⟩
                          exact ⟨e₁, he₁, y, hyW, Or.inr ⟨rfl, hvY'⟩⟩
                      obtain ⟨e₁, he₁, y, hyW, hvCase⟩ := hex_y
                      -- Every edge of `H` in `S` incident to `v` is either in `E_S2 ∪ E_S2'` (at most 2 in `S`!) or in `bridgeEdges φ (W₂ e₁) (W_br (W₂ e₁))` (at most 2)!
                      let E_s := H.filter (fun f => f ⊆ S ∧ v ∈ f ∧ f ∈ E_S2 ∪ E_S2')
                      let E_b := H.filter (fun f => f ⊆ S ∧ v ∈ f ∧ f ∈ E_br)
                      have hcov : H.filter (fun f => f ⊆ S ∧ v ∈ f) ⊆ E_s ∪ E_b := fun f hf => by
                        rcases Finset.mem_filter.mp hf with ⟨hfH, hfS, hvf⟩
                        rcases Finset.mem_union.mp (hH hfH) with h1 | h2
                        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfH, hfS, hvf, h1⟩)
                        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfH, hfS, hvf, h2⟩)
                      -- Bound `E_s.card ≤ 2`: `v` has `2` neighbors in `R_old` (at most `1` in `S`) and `1` mate!
                      have hEs_le2 : E_s.card ≤ 2 := by
                        have hsub_tot : E_s ⊆ (((if v ∈ Y then (e₁ ∪ W₂ e₁).erase y
                            else (e₁.image φ ∪ (W₂ e₁).image φ).erase (φ y)).filter (· ∈ S)).image
                            (fun x => ({v, x} : Finset ℕ))) := by
                          intro f hf
                          rcases Finset.mem_filter.mp hf with ⟨hfH, hfS, hvf, hf22⟩
                          obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hM4_sim f (hH hfH))
                          have hpair : ∃ x ∈ S, x ≠ v ∧ ({a, b} : Finset ℕ) = {v, x} := by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
                            rcases hvf with rfl | rfl
                            · exact ⟨b, hfS (by simp), hab.symm, rfl⟩
                            · exact ⟨a, hfS (by simp), hab, Finset.pair_comm _ _⟩
                          obtain ⟨x, hxS, hxv, hfeq⟩ := hpair
                          rw [hfeq] at hf22 ⊢
                          refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨?_, hxS⟩, rfl⟩
                          rcases hvCase with ⟨hvy, hvY⟩ | ⟨hvy, hvY'⟩
                          · subst v
                            simp only [hvY, ↓reduceIte, Finset.mem_erase]
                            refine ⟨hxv, ?_⟩
                            have hf2 : ({y, x} : Finset ℕ) ∈ E_S2 := (Finset.mem_union.mp hf22).resolve_right fun h2' =>
                              Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_right _ hvY)
                                (hV_S2' (mem_vertsOf_iff.mpr ⟨{y, x}, h2', Finset.mem_insert_self y {x}⟩))
                            rw [hES2_eq] at hf2
                            rcases Finset.mem_biUnion.mp hf2 with ⟨e', he', hfg⟩
                            have he'eq : e' = e₁ := by
                              by_contra hne
                              rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1
                                (Finset.mem_insert_self y {x})) with h1 | h2
                              · exact Finset.disjoint_left.mp (hW₂spec e₁ he₁).2 hyW (hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e', he', h1⟩)))
                              · exact Finset.disjoint_left.mp (hW₂disj e' he' e₁ he₁ hne) h2 hyW
                            rcases he'eq.symm with rfl
                            exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1
                              (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
                          · subst v
                            have hnotY : φ y ∉ Y := Finset.disjoint_right.mp hDisj_Y_Y' hvY'
                            simp only [hnotY, ↓reduceIte, Finset.mem_erase]
                            refine ⟨hxv, ?_⟩
                            have hf2' : ({φ y, x} : Finset ℕ) ∈ E_S2' := (Finset.mem_union.mp hf22).resolve_left fun h2 =>
                              Finset.disjoint_left.mp hDisj_uY_VS2' (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨_, h2, by simp⟩)))
                                (Finset.mem_image_of_mem φ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₁, he₁, hyW⟩)))
                            rcases Finset.mem_image.mp hf2' with ⟨f₀, hf₀, hf₀eq⟩
                            rw [hES2_eq] at hf₀
                            rcases Finset.mem_biUnion.mp hf₀ with ⟨e', he', hfg⟩
                            have hyf0 : y ∈ f₀ := by
                              have hmem : φ y ∈ f₀.image φ := by rw [hf₀eq]; simp
                              rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
                              exact (hφ_inj hzy) ▸ hz
                            have he'eq : e' = e₁ := by
                              by_contra hne
                              rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1 hyf0) with h1 | h2
                              · exact Finset.disjoint_left.mp (hW₂spec e₁ he₁).2 hyW (hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e', he', h1⟩)))
                              · exact Finset.disjoint_left.mp (hW₂disj e' he' e₁ he₁ hne) h2 hyW
                            subst he'eq
                            have hxmem : x ∈ f₀.image φ := by rw [hf₀eq]; simp
                            rcases Finset.mem_image.mp hxmem with ⟨z, hz, rfl⟩
                            rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1 hz) with h1 | h2
                            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ h1)
                            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ h2)
                        refine (Finset.card_le_card hsub_tot).trans (Finset.card_image_le.trans ?_)
                        rcases hvCase with ⟨hvy, hvY⟩ | ⟨hvy, hvY'⟩
                        · subst v
                          simp only [hvY, ↓reduceIte]
                          have hsplit : ((e₁ ∪ W₂ e₁).erase y).filter (· ∈ S) ⊆
                              (e₁ ∩ S) ∪ ((W₂ e₁).erase y) := fun x hx => by
                            rcases Finset.mem_filter.mp hx with ⟨hxe, hxS⟩
                            rcases Finset.mem_erase.mp hxe with ⟨hxy, hxu⟩
                            rcases Finset.mem_union.mp hxu with h1 | h2
                            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hxS⟩)
                            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxy, h2⟩)
                          have he1S : (e₁ ∩ S).card ≤ 1 := (Finset.card_le_card fun x hx =>
                            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
                              Finset.mem_union_left _ (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, (Finset.mem_inter.mp hx).1⟩))⟩).trans hSR_le1
                          calc (((e₁ ∪ W₂ e₁).erase y).filter (· ∈ S)).card
                              ≤ (e₁ ∩ S).card + ((W₂ e₁).erase y).card := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
                            _ ≤ 1 + 1 := Nat.add_le_add he1S (by rw [Finset.card_erase_of_mem hyW, (hW₂spec e₁ he₁).1])
                            _ = 2 := rfl
                        · subst v
                          have hnotY : φ y ∉ Y := Finset.disjoint_right.mp hDisj_Y_Y' hvY'
                          simp only [hnotY, ↓reduceIte]
                          have hsplit : ((e₁.image φ ∪ (W₂ e₁).image φ).erase (φ y)).filter (· ∈ S) ⊆
                              (e₁.image φ ∩ S) ∪ (((W₂ e₁).image φ).erase (φ y)) := fun x hx => by
                            rcases Finset.mem_filter.mp hx with ⟨hxe, hxS⟩
                            rcases Finset.mem_erase.mp hxe with ⟨hxy, hxu⟩
                            rcases Finset.mem_union.mp hxu with h1 | h2
                            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hxS⟩)
                            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxy, h2⟩)
                          have he1S : (e₁.image φ ∩ S).card ≤ 1 := (Finset.card_le_card fun x hx => by
                            rcases Finset.mem_inter.mp hx with ⟨hx1, hxS⟩
                            rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
                            exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_union_right _
                              (Finset.mem_image_of_mem φ (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, ha⟩)))⟩).trans hSR_le1
                          calc (((e₁.image φ ∪ (W₂ e₁).image φ).erase (φ y)).filter (· ∈ S)).card
                              ≤ (e₁.image φ ∩ S).card + (((W₂ e₁).image φ).erase (φ y)).card :=
                                (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
                            _ ≤ 1 + 1 := Nat.add_le_add he1S (by
                                rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem φ hyW),
                                  Finset.card_image_of_injective _ hφ_inj, (hW₂spec e₁ he₁).1])
                            _ = 2 := rfl
                      -- Bound `E_b.card ≤ 2`: any bridge edge in `E_b` belongs to the unique mate edge `W₂ e₁`!
                      have hEb_le2 : E_b.card ≤ 2 := by
                        have hsub : E_b ⊆ (W_br (W₂ e₁)).image (fun w => ({v, w} : Finset ℕ)) := by
                          intro f hf
                          rcases Finset.mem_filter.mp hf with ⟨hfH, hfS, hvf, hfbr⟩
                          rcases Finset.mem_biUnion.mp hfbr with ⟨e, he, hfe⟩
                          have hnotcl : f ∉ cliqueEdges (W_br e) := fun hcl => by
                            have hvW : v ∈ W_br e := (mem_cliqueEdges_iff.mp hcl).1 hvf
                            exact Finset.disjoint_left.mp hDisj_YY'_Wbr
                              (hvYY'.elim (Finset.mem_union_left _) (Finset.mem_union_right _))
                              (Finset.mem_biUnion.mpr ⟨e, he, hvW⟩)
                          have hsp := (Finset.mem_union.mp hfe).resolve_left hnotcl
                          rcases Finset.mem_image.mp hsp with ⟨⟨a, w⟩, haw, rfl⟩
                          rcases Finset.mem_product.mp haw with ⟨ha, hw⟩
                          have hva : v = a := by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
                            exact hvf.resolve_right fun h =>
                              Finset.disjoint_left.mp hDisj_YY'_Wbr
                                (hvYY'.elim (Finset.mem_union_left _) (Finset.mem_union_right _))
                                (h ▸ Finset.mem_biUnion.mpr ⟨e, he, hw⟩)
                          subst hva
                          -- Since `w ∈ S` and `w ∈ W_br e`, by `hCase1`, `e` has NO vertex in `V_S1`!
                          have he_noV1 : ∀ u ∈ e, u ∉ V_S1 := fun u hue hu1 =>
                            hCase1 e he ⟨u, hue, hu1⟩ w hw (hfS (by simp))
                          -- And `y ∈ e` (whether `v = y` or `v = φ y`)!
                          have hye : y ∈ e := by
                            rcases hvCase with ⟨hvy, hvY⟩ | ⟨hvy, hvY'⟩
                            · subst v
                              exact (Finset.mem_union.mp ha).resolve_right fun h => by
                                rcases Finset.mem_image.mp h with ⟨z, hz, hzy⟩
                                exact Finset.disjoint_left.mp hDisj_uY_VS2' (Finset.mem_union_right _ hvY)
                                  (by show y ∈ V_S2'; dsimp only at hzy; rw [← hzy]; exact Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hz⟩)))
                            · subst v
                              have h' := (Finset.mem_union.mp ha).resolve_left fun h =>
                                Finset.disjoint_left.mp hDisj_uY_VS2' (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, h⟩)))
                                  (Finset.mem_image_of_mem φ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₁, he₁, hyW⟩)))
                              rcases Finset.mem_image.mp h' with ⟨z, hz, hzy⟩
                              exact (hφ_inj hzy) ▸ hz
                          -- Since `e ∈ E_S2`, `y ∈ e`, and `e` avoids `V_S1`, `e = W₂ e₁`!
                          have he_eq : e = W₂ e₁ := by
                            have he2 := he; rw [hES2_eq] at he2
                            rcases Finset.mem_biUnion.mp he2 with ⟨e', he', hfg⟩
                            have he'eq : e' = e₁ := by
                              by_contra hne
                              rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1 hye) with h1 | h2
                              · exact Finset.disjoint_left.mp (hW₂spec e₁ he₁).2 hyW (hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e', he', h1⟩)))
                              · exact Finset.disjoint_left.mp (hW₂disj e' he' e₁ he₁ hne) h2 hyW
                            rcases he'eq.symm with rfl
                            have hsubW : e ⊆ W₂ e₁ := fun z hz =>
                              (Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfg)).1 hz)).resolve_left
                                fun hz1 => he_noV1 z hz (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, hz1⟩))
                            exact Finset.eq_of_subset_of_card_le hsubW (by rw [(hW₂spec e₁ he₁).1, hS2_sim e he])
                          subst he_eq
                          exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
                        have hW2_in : W₂ e₁ ∈ E_S2 := by
                          rw [hES2_eq]
                          refine Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_erase.mpr ⟨?_, mem_cliqueEdges_iff.mpr
                            ⟨Finset.subset_union_right, (hW₂spec e₁ he₁).1⟩⟩⟩
                          intro heq
                          exact Finset.disjoint_left.mp (hW₂spec e₁ he₁).2 hyW
                            (hUsed (hS1_verts (mem_vertsOf_iff.mpr ⟨e₁, he₁, heq ▸ hyW⟩)))
                        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hWbr_spec (W₂ e₁) hW2_in).1.le)
                      calc (H.filter (fun f => f ⊆ S ∧ v ∈ f)).card
                          ≤ E_s.card + E_b.card := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
                        _ ≤ 2 + 2 := Nat.add_le_add hEs_le2 hEb_le2
                        _ = 4 := rfl
                    exact hv_deg
                  · -- Case 3: `S` avoids `Y ∪ Y'` AND avoids all bridges touching `V_S1`!
                    -- Pick any `v ∈ S \ R_old` (exists since `|S| ≥ 5` and `|S ∩ R_old| ≤ 1`): then `v ∈ W_br e` for some `e ⊆ Y`,
                    -- and its ONLY possible neighbor in `S` is its single bridge mate in `W_br e` ⇒ degree `≤ 1 ≤ 4`!
                    push Not at hCase2
                    have hne : (S \ R_old).Nonempty := Finset.card_pos.mp (by
                      have := Finset.card_sdiff_add_card_inter S R_old; omega)
                    obtain ⟨w, hw⟩ := hne
                    rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwnotR⟩
                    have hwM : w ∈ vertsOf M_4 := vertsOf_subset_of_subset hH (hS_notH w hwS)
                    have hwWbr : w ∈ W_br_all := by
                      rcases Finset.mem_union.mp (hV_M4 hwM) with h1 | hW
                      · rcases Finset.mem_union.mp h1 with h2 | hY'
                        · rcases Finset.mem_union.mp h2 with hR | hY
                          · exact absurd hR hwnotR
                          · exact absurd hY (hCase2 w hwS).1
                        · exact absurd hY' (hCase2 w hwS).2
                      · exact hW
                    rcases Finset.mem_biUnion.mp hwWbr with ⟨e, he, hwW⟩
                    refine ⟨w, hwS, ?_⟩
                    have hsub : H.filter (fun f => f ⊆ S ∧ w ∈ f) ⊆ ((W_br e).erase w).image (fun x => ({w, x} : Finset ℕ)) := by
                      intro f hf
                      rcases Finset.mem_filter.mp hf with ⟨hfH, hfS, hwf⟩
                      have hfM := hH hfH
                      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hM4_sim f hfM)
                      have hpair : ∃ x ∈ S, x ≠ w ∧ ({a, b} : Finset ℕ) = {w, x} := by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                        rcases hwf with rfl | rfl
                        · exact ⟨b, hfS (by simp), hab.symm, rfl⟩
                        · exact ⟨a, hfS (by simp), hab, Finset.pair_comm _ _⟩
                      obtain ⟨x, hxS, hxw, hfeq⟩ := hpair
                      rw [hfeq] at hfM ⊢
                      have hnot2 : ({w, x} : Finset ℕ) ∉ E_S2 ∪ E_S2' := fun h => by
                        rcases Finset.mem_union.mp h with h2 | h2'
                        · exact Finset.disjoint_left.mp (hWbr_spec e he).2 hwW
                            (Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨_, h2, by simp⟩))))
                        · exact Finset.disjoint_left.mp (hWbr_spec e he).2 hwW
                            (Finset.mem_union_right _ (hV_S2' (mem_vertsOf_iff.mpr ⟨_, h2', by simp⟩)))
                      have hbr := (Finset.mem_union.mp hfM).resolve_left hnot2
                      rcases Finset.mem_biUnion.mp hbr with ⟨e', he', hfe'⟩
                      have he'eq : e' = e := by
                        by_contra hne
                        rcases Finset.mem_union.mp hfe' with h1 | h2
                        · exact Finset.disjoint_left.mp (hWbr_disj e he e' he' (Ne.symm hne)) hwW ((mem_cliqueEdges_iff.mp h1).1 (by simp))
                        · rcases Finset.mem_image.mp h2 with ⟨⟨p1, p2⟩, hp, hpq⟩
                          rw [pair_eq_pair_iff] at hpq
                          rcases hpq with ⟨hp1, _⟩ | ⟨_, hp2⟩
                          · refine Finset.disjoint_left.mp (hWbr_spec e he).2 hwW ?_
                            rw [← hp1]
                            rcases Finset.mem_union.mp (Finset.mem_product.mp hp).1 with ha1 | ha2
                            · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', he', ha1⟩)))
                            · rcases Finset.mem_image.mp ha2 with ⟨z, hz, rfl⟩
                              exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e', he', hz⟩)))
                          · exact Finset.disjoint_left.mp (hWbr_disj e he e' he' (Ne.symm hne)) hwW (hp2 ▸ (Finset.mem_product.mp hp).2)
                      rcases he'eq.symm with rfl
                      rcases Finset.mem_union.mp hfe' with h1 | h2
                      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxw, (mem_cliqueEdges_iff.mp h1).1 (by simp)⟩, rfl⟩
                      · exfalso
                        rcases Finset.mem_image.mp h2 with ⟨⟨p1, p2⟩, hp, hpq⟩
                        rw [pair_eq_pair_iff] at hpq
                        have hx_ep : x ∈ e ∪ e.image φ := by
                          rcases hpq with ⟨hp1, _⟩ | ⟨hp1, _⟩
                          · exfalso; refine Finset.disjoint_left.mp (hWbr_spec e he).2 hwW ?_
                            rw [← hp1]
                            rcases Finset.mem_union.mp (Finset.mem_product.mp hp).1 with ha1 | ha2
                            · exact Finset.mem_union_left _ (hVS2_sub_uY (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, ha1⟩)))
                            · rcases Finset.mem_image.mp ha2 with ⟨z, hz, rfl⟩
                              exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hz⟩)))
                          · exact hp1 ▸ (Finset.mem_product.mp hp).1
                        rcases Finset.mem_union.mp hx_ep with hx1 | hx2
                        · by_cases hxV1 : x ∈ V_S1
                          · exact hCase1 e he ⟨x, hx1, hxV1⟩ w hwW hwS
                          · exact (hCase2 x hxS).1 ((Finset.mem_union.mp (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hx1⟩))).resolve_left hxV1)
                        · rcases Finset.mem_image.mp hx2 with ⟨z, hz, rfl⟩
                          by_cases hzV1 : z ∈ V_S1
                          · exact hCase1 e he ⟨z, hz, hzV1⟩ w hwW hwS
                          · exact (hCase2 (φ z) hxS).2 (Finset.mem_image_of_mem φ
                              ((Finset.mem_union.mp (hVS2_sub (mem_vertsOf_iff.mpr ⟨e, he, hz⟩))).resolve_left hzV1))
                    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
                      rw [Finset.card_erase_of_mem hwW, (hWbr_spec e he).1]; omega))
            have h4d := four_degenerate_card_bound H (fun f hf => hM4_sim f (hH hf)) hDeg4
              (vertsOf H).card (vertsOf H) rfl hV4
            have hfilt_eq : H.filter (fun f => f ⊆ vertsOf H) = H := by
              ext f; simp only [Finset.mem_filter, and_iff_left_iff_imp]
              exact fun hf x hx => mem_vertsOf_iff.mpr ⟨f, hf, hx⟩
            rw [hfilt_eq] at h4d
            change 1 * H.card ≤ 4 * ((vertsOf H).card - 2) + 1; omega
          · -- `|(vertsOf H)| = 3`: simple graph has `≤ 3 ≤ 4 * 1 + 1 = 5` edges!
            have hVeq3 : (vertsOf H).card = 3 := by omega
            have hHle : H.card ≤ 3 := by
              have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
                Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hM4_sim f (hH hf)⟩
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, hVeq3]; decide)
            change 1 * H.card ≤ 4 * ((vertsOf H).card - 2) + 1; omega
      -- Concatenate `E_S0' ∪ E_S1'` and `M_4`!
      have hRold_eq : R_old = V_S1 ∪ vertsOf (E_S0' ∪ E_S1') := by
        ext x; simp only [R_old, Finset.mem_union]
        constructor
        · rintro (h1 | h1')
          · exact Or.inl h1
          · right; rw [vertsOf_union]
            rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩
            rcases Finset.mem_union.mp ha with haQ | haW
            · refine Finset.mem_union_left _ ?_
              rw [mapEdges_vertsOf]
              obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < Q₀.card) a
              exact Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨{a, b},
                pair_mem_cliqueEdges_iff.mpr ⟨haQ, hb, hab.symm⟩, by simp⟩)
            · refine Finset.mem_union_right _ ?_
              rw [mapEdges_vertsOf]
              rcases Finset.mem_biUnion.mp haW with ⟨e, he, haWe⟩
              obtain ⟨u, _, _, heq⟩ := edge_eq_pair (hS0_sim e he)
              have hua : u ≠ a := fun h => Finset.disjoint_left.mp (hW₁spec e he).2 haWe
                (h ▸ (mem_cliqueEdges_iff.mp he).1 (heq ▸ by simp))
              refine Finset.mem_image_of_mem φ (mem_vertsOf_iff.mpr ⟨{u, a}, ?_, by simp⟩)
              refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
                ⟨Finset.mem_union_left _ (heq ▸ by simp), Finset.mem_union_right _ haWe, hua⟩⟩⟩
              intro hfeq; exact Finset.disjoint_left.mp (hW₁spec e he).2 haWe
                ((mem_cliqueEdges_iff.mp he).1 (hfeq ▸ (by simp : a ∈ ({u, a} : Finset ℕ))))
        · rintro (h1 | h01)
          · exact Or.inl h1
          · right; rw [vertsOf_union] at h01
            rcases Finset.mem_union.mp h01 with ha | hb; exact hV_S0' ha; exact hV_S1' hb
      rw [hRold_eq] at hM4_dens
      have hCore_eq : E_core = (E_S0' ∪ E_S1') ∪ M_4 := by
        dsimp only [E_core, M_4]; ext f; simp only [Finset.mem_union]; tauto
      rw [hCore_eq]
      exact concatenation_preserves_density hSim_01' hDens_01' hM4_dens
  -- Step 6: Lift `E_core` rate from `q / 1` to `(2*q*(ℓ-1) + 1) / (2*(ℓ-1))` and concatenate `E_ST`!
  have hDens_core_lift : HasRooted2Density E_core V_S1 (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) :=
    hasRooted2Density_mono_rate Nat.one_pos (by nlinarith) hDens_core
  have hDens_ST_ext : HasRooted2Density E_ST (V_S1 ∪ vertsOf E_core) (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
    have hV1_sub_Vb : V_S1 ⊆ V_base := Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    exact hasRooted2Density_mono_root (Finset.union_subset hV1_sub_Vb hV_core) hST_dens
  have hSim_core : IsSimpleEdgeSet E_core := fun f hf => hEA_sim f (Finset.mem_union_left _ hf)
  have hDens_EA : HasRooted2Density E_A V_S1 (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) :=
    concatenation_preserves_density hSim_core hDens_core_lift hDens_ST_ext
  exact ⟨E_A, B₁, B₂, ⟨hS1_sim, hEA_sim, hS1_verts, hEA_ind, hEA_disj_S1, hB₁, hB₂⟩, hEA_fresh, hDens_EA⟩

end DKPAbsorberBarrier.AntiCliqueGe4
