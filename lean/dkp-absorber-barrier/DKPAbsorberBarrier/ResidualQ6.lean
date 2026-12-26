module

public import DKPAbsorberBarrier.ResidualDischargingQGe7
public import Mathlib.Tactic

/-!
# Residual Discharging and Exceptional Pairs at `q = 6` (Part A)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the first half of Section 4.4 (Paper Eq. 12) for simple edge-connected closed
`K_6`-trades (`d = 5`, `b > 0`):
1. Explicit marked edge sets `markEdgesQ6` on singletons of each residual block (max degree `≤ 2`,
   counts `0, 1, 3, 4` for `a ≤ 1`, `a = 2`, `a ∈ {3, 4}`, `a ∈ {5, 6}`).
2. Exceptional `4`-intersection opposite residual pairs `excPairsQ6` with demands `demandQ6 ∈ {1, 2}`
   (`2` for full pairs, `1` for partial pairs), private vertex sets `privSetQ6`, and shared points.
3. Redistributed rational discharging over `ℚ` proving Paper Eq. (12):
   `4 * |X| ≤ 10 * b + 2 * P + |M₁| + |M₂| + ∑ p ∈ excPairsQ6, demandQ6 p`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

open Finset TradeTrailsAndRank

section ResidualQ6Defs

variable {V : Type*} [DecidableEq V]

/-- Target marked-edge count for a residual block at `q = 6` with `a` singletons. -/
def markCountOfCard (a : ℕ) : ℕ :=
  if a ≤ 1 then 0 else if a = 2 then 1 else if a ≤ 4 then 3 else 4

/-- Existence of a subgraph `M ⊆ cliqueEdges S` with `|M| = markCountOfCard |S|` and max degree `≤ 2`. -/
lemma exists_markEdges_of_finset (S : Finset V) (hS : S.card ≤ 6) :
    ∃ M ⊆ cliqueEdges S, M.card = markCountOfCard S.card ∧
      ∀ x : V, (M.filter (x ∈ ·)).card ≤ 2 := by
  by_cases h1 : S.card ≤ 1
  · refine ⟨∅, Finset.empty_subset _, ?_, fun _ => by simp⟩
    simp [markCountOfCard, h1]
  · by_cases h2 : S.card = 2
    · refine ⟨{S}, ?_, ?_, fun x => ?_⟩
      · intro e he; rw [Finset.mem_singleton] at he; subst he
        exact mem_cliqueEdges_iff.mpr ⟨Subset.rfl, h2⟩
      · simp [markCountOfCard, h2]
      · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    · by_cases h34 : S.card ≤ 4
      · -- Pick a 3-subset `T ⊆ S` and take the triangle `cliqueEdges T`!
        obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
        refine ⟨cliqueEdges T, fun e he => mem_cliqueEdges_iff.mpr
          ⟨(mem_cliqueEdges_iff.mp he).1.trans hTS, (mem_cliqueEdges_iff.mp he).2⟩, ?_, fun x => ?_⟩
        · have hmc : markCountOfCard S.card = 3 := by simp [markCountOfCard, h1, h2, h34]
          rw [hmc, cliqueEdges, Finset.card_powersetCard, hT3]; decide
        · by_cases hxT : x ∈ T
          · have hdeg : ((cliqueEdges T).filter (x ∈ ·)).card = T.card - 1 := by
              have himg : (T.erase x).image (fun y => ({x, y} : Finset V)) = (cliqueEdges T).filter (x ∈ ·) := by
                ext e; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, mem_cliqueEdges_iff]
                constructor
                · rintro ⟨y, ⟨hyx, hyT⟩, rfl⟩
                  exact ⟨⟨fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption, Finset.card_pair (Ne.symm hyx)⟩, by simp⟩
                · rintro ⟨⟨heT, he2⟩, hxe⟩
                  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe, he2])
                  have hy_mem : y ∈ e.erase x := by rw [hy]; simp
                  rcases Finset.mem_erase.mp hy_mem with ⟨hyx, hye⟩
                  refine ⟨y, ⟨hyx, heT hye⟩, ?_⟩
                  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (rfl | rfl); exact hxe; exact hye
                  · intro hze
                    by_cases hzx : z = x
                    · exact Or.inl hzx
                    · have : z ∈ e.erase x := Finset.mem_erase.mpr ⟨hzx, hze⟩
                      rw [hy, Finset.mem_singleton] at this; exact Or.inr this
              rw [← himg, Finset.card_image_of_injOn, Finset.card_erase_of_mem hxT]
              intro y₁ h1 y₂ h2 heq
              have hy1 := (Finset.mem_erase.mp h1).1
              have hy2 := (Finset.mem_erase.mp h2).1
              have hmem : y₁ ∈ ({x, y₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hmem.resolve_left hy1
            rw [hdeg, hT3]
          · have hempty : (cliqueEdges T).filter (x ∈ ·) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro e he
              exact hxT ((mem_cliqueEdges_iff.mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2)
            rw [hempty]; simp
      · -- `S.card ∈ {5, 6}`: pick a 4-subset `T ⊆ S` and take a 4-cycle on its 4 distinct vertices!
        obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
        obtain ⟨a, T₁, haT₁, rfl, hT₁⟩ := Finset.card_eq_succ.mp hT4
        obtain ⟨b, T₂, hbT₂, rfl, hT₂⟩ := Finset.card_eq_succ.mp hT₁
        obtain ⟨c, T₃, hcT₃, rfl, hT₃⟩ := Finset.card_eq_succ.mp hT₂
        obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hT₃
        have hab : a ≠ b := fun h => haT₁ (by simp [h])
        have hac : a ≠ c := fun h => haT₁ (by simp [h])
        have had : a ≠ d := fun h => haT₁ (by simp [h])
        have hbc : b ≠ c := fun h => hbT₂ (by simp [h])
        have hbd : b ≠ d := fun h => hbT₂ (by simp [h])
        have hcd : c ≠ d := fun h => hcT₃ (by simp [h])
        have haS : a ∈ S := hTS (by simp)
        have hbS : b ∈ S := hTS (by simp)
        have hcS : c ∈ S := hTS (by simp)
        have hdS : d ∈ S := hTS (by simp)
        let e1 : Finset V := {a, b}
        let e2 : Finset V := {b, c}
        let e3 : Finset V := {c, d}
        let e4 : Finset V := {d, a}
        let M : Finset (Finset V) := {e1, e2, e3, e4}
        have h12 : e1 ≠ e2 := fun h => by have ha : a ∈ e2 := h ▸ Finset.mem_insert_self a {b}; simp [e2, hab, hac] at ha
        have h13 : e1 ≠ e3 := fun h => by have ha : a ∈ e3 := h ▸ Finset.mem_insert_self a {b}; simp [e3, hac, had] at ha
        have h14 : e1 ≠ e4 := fun h => by have hb : b ∈ e4 := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b); simp [e4, hbd, hab.symm] at hb
        have h23 : e2 ≠ e3 := fun h => by have hb : b ∈ e3 := h ▸ Finset.mem_insert_self b {c}; simp [e3, hbc, hbd] at hb
        have h24 : e2 ≠ e4 := fun h => by have hb : b ∈ e4 := h ▸ Finset.mem_insert_self b {c}; simp [e4, hbd, hab.symm] at hb
        have he34 : e3 ≠ e4 := fun h => by have hc : c ∈ e4 := h ▸ Finset.mem_insert_self c {d}; simp [e4, hcd, hac.symm] at hc
        refine ⟨M, ?_, ?_, fun x => ?_⟩
        · intro e he
          simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact pair_mem_cliqueEdges_iff.mpr ⟨haS, hbS, hab⟩
          · exact pair_mem_cliqueEdges_iff.mpr ⟨hbS, hcS, hbc⟩
          · exact pair_mem_cliqueEdges_iff.mpr ⟨hcS, hdS, hcd⟩
          · exact pair_mem_cliqueEdges_iff.mpr ⟨hdS, haS, had.symm⟩
        · have hmc : markCountOfCard S.card = 4 := by simp [markCountOfCard, h1, h2, h34]
          rw [hmc]
          simp only [M, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
            h12, h13, h14, h23, h24, he34, or_self, not_false_eq_true, Finset.card_singleton]
        · -- Every vertex `x` is in at most 2 of `{e1, e2, e3, e4}`!
          have hsub : M.filter (x ∈ ·) ⊆
              (if x = a then {e1, e4} else if x = b then {e1, e2}
               else if x = c then {e2, e3} else if x = d then {e3, e4} else ∅) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heM, hxe⟩
            simp only [M, Finset.mem_insert, Finset.mem_singleton] at heM
            rcases heM with rfl | rfl | rfl | rfl
            · simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hxe
              rcases hxe with rfl | rfl
              · simp
              · simp [hab.symm]
            · simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hxe
              rcases hxe with rfl | rfl
              · simp [hab.symm]
              · simp [hac.symm, hbc.symm]
            · simp only [e3, Finset.mem_insert, Finset.mem_singleton] at hxe
              rcases hxe with rfl | rfl
              · simp [hac.symm, hbc.symm]
              · simp [had.symm, hbd.symm, hcd.symm]
            · simp only [e4, Finset.mem_insert, Finset.mem_singleton] at hxe
              rcases hxe with rfl | rfl
              · simp [had.symm, hbd.symm, hcd.symm]
              · simp
          refine (Finset.card_le_card hsub).trans ?_
          split_ifs <;> first | exact (Finset.card_insert_le _ _).trans (by simp) | simp

variable {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (td : TradeData q E T₁ T₂)

/-- Chosen marked edges on the singletons of residual block `A` at `q = 6`. -/
noncomputable def markEdgesQ6 (A : Finset V) : Finset (Finset V) :=
  if h : (A ∩ td.singletons).card ≤ 6 then
    Classical.choose (exists_markEdges_of_finset (A ∩ td.singletons) h)
  else ∅

lemma markEdgesQ6_spec (hq6 : q = 6) {side : Bool} {A : Finset V} (hA : A ∈ td.sideBlocks side) :
    td.markEdgesQ6 A ⊆ cliqueEdges (A ∩ td.singletons) ∧
    (td.markEdgesQ6 A).card = markCountOfCard (A ∩ td.singletons).card ∧
    ∀ x : V, ((td.markEdgesQ6 A).filter (x ∈ ·)).card ≤ 2 := by
  have hle6 : (A ∩ td.singletons).card ≤ 6 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by rw [td.sideBlocks_card_q hA, hq6])
  simpa only [markEdgesQ6, hle6, ↓reduceDIte] using
    Classical.choose_spec (exists_markEdges_of_finset (A ∩ td.singletons) hle6)

/-- All marked edges on the positive (`R₁`, inside `Eend`) and negative (`R₂`, inside `Estart`) sides. -/
noncomputable def M1Q6 : Finset (Finset V) := td.R₁.biUnion td.markEdgesQ6
noncomputable def M2Q6 : Finset (Finset V) := td.R₂.biUnion td.markEdgesQ6

lemma markEdgesQ6_sub_Eend (hq6 : q = 6) {A : Finset V} (hA : A ∈ td.R₁) :
    td.markEdgesQ6 A ⊆ td.Eend := by
  intro e he
  have hspec := (td.markEdgesQ6_spec hq6 (side := true) hA).1 he
  have hcl := mem_cliqueEdges_iff.mp hspec
  have heA : e ∈ cliqueEdges A :=
    mem_cliqueEdges_iff.mpr ⟨hcl.1.trans Finset.inter_subset_left, hcl.2⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, heA⟩, ?_⟩
  intro hneg
  rcases Finset.mem_biUnion.mp hneg with ⟨B, hB, heB⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hcl.2]; omega)
  have huSing := (Finset.mem_inter.mp (hcl.1 hu)).2
  have huA := (Finset.mem_inter.mp (hcl.1 hu)).1
  have huB := (mem_cliqueEdges_iff.mp heB).1 hu
  have hc := (Finset.mem_filter.mp huSing).2
  have h1 : 1 ≤ (td.R₁.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, huA⟩⟩
  have h2 : 1 ≤ (td.R₂.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, huB⟩⟩
  omega

lemma markEdgesQ6_sub_Estart (hq6 : q = 6) {B : Finset V} (hB : B ∈ td.R₂) :
    td.markEdgesQ6 B ⊆ td.Estart := by
  intro e he
  have hspec := (td.markEdgesQ6_spec hq6 (side := false) hB).1 he
  have hcl := mem_cliqueEdges_iff.mp hspec
  have heB : e ∈ cliqueEdges B :=
    mem_cliqueEdges_iff.mpr ⟨hcl.1.trans Finset.inter_subset_left, hcl.2⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hB, heB⟩, ?_⟩
  intro hpos
  rcases Finset.mem_biUnion.mp hpos with ⟨A, hA, heA⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hcl.2]; omega)
  have huSing := (Finset.mem_inter.mp (hcl.1 hu)).2
  have huB := (Finset.mem_inter.mp (hcl.1 hu)).1
  have huA := (mem_cliqueEdges_iff.mp heA).1 hu
  have hc := (Finset.mem_filter.mp huSing).2
  have h1 : 1 ≤ (td.R₁.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, huA⟩⟩
  have h2 : 1 ≤ (td.R₂.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, huB⟩⟩
  omega

lemma M1Q6_sub_Eend (hq6 : q = 6) : td.M1Q6 ⊆ td.Eend := by
  intro e he; rcases Finset.mem_biUnion.mp he with ⟨A, hA, heA⟩
  exact td.markEdgesQ6_sub_Eend hq6 hA heA

lemma M2Q6_sub_Estart (hq6 : q = 6) : td.M2Q6 ⊆ td.Estart := by
  intro e he; rcases Finset.mem_biUnion.mp he with ⟨B, hB, heB⟩
  exact td.markEdgesQ6_sub_Estart hq6 hB heB

lemma markEdgesQ6_pairwise_disj (hq6 : q = 6) (side : Bool) :
    Set.PairwiseDisjoint (↑(td.sideBlocks side) : Set (Finset V)) td.markEdgesQ6 := by
  intro A₁ h1 A₂ h2 hne
  rw [Finset.mem_coe] at h1 h2
  dsimp only [Function.onFun]
  have hsub1 : td.markEdgesQ6 A₁ ⊆ cliqueEdges A₁ := fun e he =>
    mem_cliqueEdges_iff.mpr ⟨(mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 h1).1 he)).1.trans Finset.inter_subset_left,
      (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 h1).1 he)).2⟩
  have hsub2 : td.markEdgesQ6 A₂ ⊆ cliqueEdges A₂ := fun e he =>
    mem_cliqueEdges_iff.mpr ⟨(mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 h2).1 he)).1.trans Finset.inter_subset_left,
      (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 h2).1 he)).2⟩
  exact Disjoint.mono hsub1 hsub2 (td.sideBlocks_edge_disj h1 h2 hne)

lemma M1Q6_add_M2Q6_card (hq6 : q = 6) :
    td.M1Q6.card + td.M2Q6.card = ∑ p ∈ td.resBlocks, markCountOfCard (p.2 ∩ td.singletons).card := by
  have h1 : td.M1Q6.card = ∑ A ∈ td.R₁, markCountOfCard (A ∩ td.singletons).card := by
    change ((td.sideBlocks true).biUnion td.markEdgesQ6).card = _
    rw [Finset.card_biUnion (td.markEdgesQ6_pairwise_disj hq6 true)]
    exact Finset.sum_congr rfl fun A hA => (td.markEdgesQ6_spec hq6 (side := true) hA).2.1
  have h2 : td.M2Q6.card = ∑ B ∈ td.R₂, markCountOfCard (B ∩ td.singletons).card := by
    change ((td.sideBlocks false).biUnion td.markEdgesQ6).card = _
    rw [Finset.card_biUnion (td.markEdgesQ6_pairwise_disj hq6 false)]
    exact Finset.sum_congr rfl fun B hB => (td.markEdgesQ6_spec hq6 (side := false) hB).2.1
  have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩; cases h
  rw [resBlocks, Finset.sum_union hd,
    Finset.sum_image (fun _ _ _ _ h => by injection h),
    Finset.sum_image (fun _ _ _ _ h => by injection h), h1, h2]

/-- Opposite `4`-intersection pairs `(A, B) ∈ R₁ × R₂` at `q = 6`. -/
def fourInterPairs : Finset (Finset V × Finset V) :=
  (td.R₁ ×ˢ td.R₂).filter (fun p => (p.1 ∩ p.2).card = 4)

/-- Exceptional pairs `(A, B) ∈ fourInterPairs`: all 4 core vertices have `sTot = 2` and
at least 3 of the 4 outside vertices are singletons. -/
def excPairsQ6 : Finset (Finset V × Finset V) :=
  td.fourInterPairs.filter (fun p =>
    (∀ x ∈ p.1 ∩ p.2, td.sTot x = 2) ∧
    3 ≤ (p.1 ∩ td.singletons).card + (p.2 ∩ td.singletons).card)

/-- Demand `D(p) ∈ {1, 2}` of an exceptional pair: `2` if full (`a₁ + a₂ = 4`), `1` if partial (`a₁ + a₂ = 3`). -/
def demandQ6 (p : Finset V × Finset V) : ℕ :=
  if (p.1 ∩ td.singletons).card + (p.2 ∩ td.singletons).card = 4 then 2 else 1

/-- The 8-vertex label set `A ∪ B` of an exceptional pair. -/
def labelSetQ6 (p : Finset V × Finset V) : Finset V := p.1 ∪ p.2

/-- The private vertices of an exceptional pair: core `A ∩ B` plus all singletons in `A ∪ B`. -/
def privSetQ6 (p : Finset V × Finset V) : Finset V :=
  (p.1 ∩ p.2) ∪ ((p.1 ∪ p.2) ∩ td.singletons)

/-- Unique matching property of `fourInterPairs` at `q = 6`: no `A ∈ R₁` (resp. `B ∈ R₂`) can
meet two distinct opposite blocks in `4` points! -/
lemma fourInter_unique_right (hq6 : q = 6) {A B₁ B₂ : Finset V}
    (hA : A ∈ td.R₁) (hB₁ : B₁ ∈ td.R₂) (hB₂ : B₂ ∈ td.R₂)
    (h41 : (A ∩ B₁).card = 4) (h42 : (A ∩ B₂).card = 4) : B₁ = B₂ := by
  by_contra hne
  have hA6 : A.card = 6 := by rw [td.sideBlocks_card_q (side := true) hA, hq6]
  have hsub : (A ∩ B₁) ∪ (A ∩ B₂) ⊆ A := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hu := Finset.card_union_add_card_inter (A ∩ B₁) (A ∩ B₂)
  have hle : ((A ∩ B₁) ∪ (A ∩ B₂)).card ≤ 6 := (Finset.card_le_card hsub).trans (by omega)
  have h2 : 2 ≤ ((A ∩ B₁) ∩ (A ∩ B₂)).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A ∩ B₁) ∩ (A ∩ B₂)).card)
  exact Finset.disjoint_left.mp (td.sideBlocks_edge_disj (side := false) hB₁ hB₂ hne)
    (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2, huv⟩)
    (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2, huv⟩)

lemma fourInter_unique_left (hq6 : q = 6) {A₁ A₂ B : Finset V}
    (hA₁ : A₁ ∈ td.R₁) (hA₂ : A₂ ∈ td.R₁) (hB : B ∈ td.R₂)
    (h41 : (A₁ ∩ B).card = 4) (h42 : (A₂ ∩ B).card = 4) : A₁ = A₂ := by
  by_contra hne
  have hB6 : B.card = 6 := by rw [td.sideBlocks_card_q (side := false) hB, hq6]
  have hsub : (A₁ ∩ B) ∪ (A₂ ∩ B) ⊆ B := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hu := Finset.card_union_add_card_inter (A₁ ∩ B) (A₂ ∩ B)
  have hle : ((A₁ ∩ B) ∪ (A₂ ∩ B)).card ≤ 6 := (Finset.card_le_card hsub).trans (by omega)
  have h2 : 2 ≤ ((A₁ ∩ B) ∩ (A₂ ∩ B)).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A₁ ∩ B) ∩ (A₂ ∩ B)).card)
  exact Finset.disjoint_left.mp (td.sideBlocks_edge_disj (side := true) hA₁ hA₂ hne)
    (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1, huv⟩)
    (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1, huv⟩)

lemma mem_privSetQ6_only_pair {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    {x : V} (hx : x ∈ td.privSetQ6 p) {side : Bool} {Q : Finset V}
    (hQ : Q ∈ td.sideBlocks side) (hxQ : x ∈ Q) :
    (side = true ∧ Q = p.1) ∨ (side = false ∧ Q = p.2) := by
  rcases Finset.mem_filter.mp hp with ⟨hp4, hcore2, _⟩
  rcases Finset.mem_filter.mp hp4 with ⟨hpProd, _⟩
  rcases Finset.mem_product.mp hpProd with ⟨hA, hB⟩
  rcases Finset.mem_union.mp hx with hxCore | hxSing
  · have hs2 := hcore2 x hxCore
    have hxA := (Finset.mem_inter.mp hxCore).1
    have hxB := (Finset.mem_inter.mp hxCore).2
    have h1 : 1 ≤ td.s1 x := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
    have h2 : 1 ≤ td.s2 x := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
    cases side
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hne
      have hsub : ({Q, p.2} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun R hR => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
        · exact Finset.mem_filter.mpr ⟨hB, hxB⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle
      change 2 ≤ td.s2 x at hle; unfold sTot at hs2; omega
    · refine Or.inl ⟨rfl, ?_⟩
      by_contra hne
      have hsub : ({Q, p.1} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun R hR => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
        · exact Finset.mem_filter.mpr ⟨hA, hxA⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle
      change 2 ≤ td.s1 x at hle; unfold sTot at hs2; omega
  · rcases Finset.mem_inter.mp hxSing with ⟨hxAB, hxS⟩
    have hs1 := (Finset.mem_filter.mp hxS).2
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · have h1 : 1 ≤ td.s1 x := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      cases side
      · have h2 : 1 ≤ td.s2 x := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
        unfold s1 at h1; unfold s2 at h2; omega
      · refine Or.inl ⟨rfl, ?_⟩
        by_contra hne
        have hsub : ({Q, p.1} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun R hR => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
          · exact Finset.mem_filter.mpr ⟨hA, hxA⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega
    · have h2 : 1 ≤ td.s2 x := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
      cases side
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hne
        have hsub : ({Q, p.2} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun R hR => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
          · exact Finset.mem_filter.mpr ⟨hB, hxB⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega
      · have h1 : 1 ≤ td.s1 x := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
        unfold s1 at h1; unfold s2 at h2; omega

lemma excPairsQ6_sing_le_two (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.fourInterPairs) :
    (p.1 ∩ td.singletons).card ≤ 2 ∧ (p.2 ∩ td.singletons).card ≤ 2 := by
  rcases Finset.mem_filter.mp hp with ⟨hpProd, h4⟩
  rcases Finset.mem_product.mp hpProd with ⟨hA, hB⟩
  have hA6 : p.1.card = 6 := by rw [td.sideBlocks_card_q (side := true) hA, hq6]
  have hB6 : p.2.card = 6 := by rw [td.sideBlocks_card_q (side := false) hB, hq6]
  have hnoCore : ∀ x ∈ p.1 ∩ p.2, x ∉ td.singletons := by
    intro x hx hxS
    have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hx).1⟩⟩
    have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hx).2⟩⟩
    have hc := (Finset.mem_filter.mp hxS).2; omega
  have hsub1 : p.1 ∩ td.singletons ⊆ p.1 \ p.2 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hx2 =>
      hnoCore x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx2⟩) (Finset.mem_inter.mp hx).2⟩
  have hsub2 : p.2 ∩ td.singletons ⊆ p.2 \ p.1 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hx1 =>
      hnoCore x (Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩
  have hc1 := Finset.card_sdiff_add_card_inter p.1 p.2
  have hc2 := Finset.card_sdiff_add_card_inter p.2 p.1
  rw [Finset.inter_comm] at hc2
  exact ⟨(Finset.card_le_card hsub1).trans (by omega), (Finset.card_le_card hsub2).trans (by omega)⟩

lemma excPairsQ6_labelSet_sdiff_privSet_card (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    (labelSetQ6 p \ td.privSetQ6 p).card = 2 - td.demandQ6 p := by
  rcases Finset.mem_filter.mp hp with ⟨hp4, _, h3⟩
  rcases Finset.mem_filter.mp hp4 with ⟨hpProd, h4⟩
  rcases Finset.mem_product.mp hpProd with ⟨hA, hB⟩
  have hA6 : p.1.card = 6 := by rw [td.sideBlocks_card_q (side := true) hA, hq6]
  have hB6 : p.2.card = 6 := by rw [td.sideBlocks_card_q (side := false) hB, hq6]
  have hU8 : (p.1 ∪ p.2).card = 8 := by
    have := Finset.card_union_add_card_inter p.1 p.2; omega
  have hdisjCoreSing : Disjoint (p.1 ∩ p.2) ((p.1 ∪ p.2) ∩ td.singletons) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hx1).1⟩⟩
    have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hx1).2⟩⟩
    have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2; omega
  have hdisjS12 : Disjoint (p.1 ∩ td.singletons) (p.2 ∩ td.singletons) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisjCoreSing
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx1).2⟩)
  have hsingEq : (p.1 ∪ p.2) ∩ td.singletons = (p.1 ∩ td.singletons) ∪ (p.2 ∩ td.singletons) :=
    Finset.union_inter_distrib_right _ _ _
  have hprivCard : (td.privSetQ6 p).card = 4 + ((p.1 ∩ td.singletons).card + (p.2 ∩ td.singletons).card) := by
    rw [privSetQ6, Finset.card_union_of_disjoint hdisjCoreSing, h4, hsingEq, Finset.card_union_of_disjoint hdisjS12]
  have hsub : td.privSetQ6 p ⊆ labelSetQ6 p :=
    Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_left) Finset.inter_subset_left
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hle2 := td.excPairsQ6_sing_le_two hq6 hp4
  dsimp only [demandQ6, labelSetQ6] at hsdiff ⊢
  split_ifs with h4s <;> omega

set_option maxHeartbeats 800000 in
/-- **Section 4.4 Residual Discharging at `q = 6` (`d = 5`, `b > 0`, Paper Eq. 12):**
  `4 * |X| ≤ 10 * b + 2 * P + |M₁| + |M₂| + ∑ p ∈ excPairsQ6, demandQ6 p`! -/
theorem residual_discharging_six (hq6 : q = 6) (_hb : 0 < td.b) :
    4 * td.X.card ≤ 10 * td.b + 2 * td.P + td.M1Q6.card + td.M2Q6.card +
      ∑ p ∈ td.excPairsQ6, td.demandQ6 p := by
  classical
  have hd5 : td.d = 5 := by dsimp [TradeData.d]; omega
  -- Initial rational credit `cInit x side A = 1 - 4 / sTot x + uCount x side A / 2`:
  let cInit (x : V) (side : Bool) (A : Finset V) : ℚ :=
    1 - 4 / (td.sTot x : ℚ) + (td.uCount x side A : ℚ) / 2
  -- Minority `u`-sum at `x` when `sTot x = 3` and `2:1` split:
  let minU (x : V) : ℕ :=
    if td.s1 x = 2 then ∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B
    else ∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A
  -- Canonical redistributed rational credit `cFin x side A` at `q = 6`:
  let cFin (x : V) (side : Bool) (A : Finset V) : ℚ :=
    if td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x then
      if td.sTot x = 2 then (3 / 2 : ℚ)
      else if td.sTot x = 3 then
        if td.s1 x = 0 ∨ td.s2 x = 0 then (3 / 2 : ℚ)
        else if minU x = 0 then (1 / 2 : ℚ)
        else if minU x = 1 then
          if (side = true ∧ td.s1 x = 1) ∨ (side = false ∧ td.s2 x = 1) then (1 : ℚ)
          else if td.uCount x side A = 4 then (1 : ℚ)
          else if td.uCount x side A = 2 then (1 / 2 : ℚ)
          else (3 / 4 : ℚ)
        else
          if td.uCount x side A = 5 then (3 / 2 : ℚ) else (1 : ℚ)
      else
        if td.uCount x side A = 5 then (3 / 2 : ℚ)
        else if 2 ≤ td.uCount x side A then (1 : ℚ)
        else (1 / 2 : ℚ)
    else cInit x side A
  -- Helper: `uCount x side A ≥ 2` when `sTot x = 2` (or on majority side of a `2:1` split at `sTot = 3`)!
  have hu_ge2_of_opp_le1 : ∀ {x : V} {side : Bool} {A : Finset V},
      A ∈ td.sideBlocks side → x ∈ A → ((td.oppBlocks side).filter (x ∈ ·)).card ≤ 1 →
      2 ≤ td.uCount x side A := by
    intro x side A hA hxA hopp1
    have hm := td.matched_deg_eq_sum hA hxA
    have hsub : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
        (td.oppBlocks side).filter (x ∈ ·) := fun B hB =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
    have hle : td.d - td.uCount x side A ≤ 3 := by
      rw [hm]
      calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
          ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 3 :=
            Finset.sum_le_sum fun B hB => by
              have := td.residual_inter_le hA (Finset.mem_filter.mp hB).1; omega
        _ = ((td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card)).card * 3 := by simp
        _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 ((Finset.card_le_card hsub).trans hopp1)
        _ = 3 := by omega
    omega
  -- Step 1: At every `x ∈ td.X`, `∑_{(side, A) at x} cFin ≤ ∑_{(side, A) at x} cInit`!
  have hvertex_le : ∀ x ∈ td.X,
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cFin x p.1 p.2) ≤
      (∑ p ∈ td.resBlocks.filter (fun p => x ∈ p.2), cInit x p.1 p.2) := by
    intro x hx
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · let Ix := td.resBlocks.filter (fun p => x ∈ p.2)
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
      let sumU1 : ℕ := ∑ A ∈ td.R₁.filter (x ∈ ·), td.uCount x true A
      let sumU2 : ℕ := ∑ B ∈ td.R₂.filter (x ∈ ·), td.uCount x false B
      let sumU : ℕ := ∑ p ∈ Ix, td.uCount x p.1 p.2
      have hsumU_eq : sumU = sumU1 + sumU2 := by
        dsimp only [sumU, sumU1, sumU2]
        rw [hIx_split, Finset.sum_union hd_Ix,
          Finset.sum_image (fun _ _ _ _ h => by injection h),
          Finset.sum_image (fun _ _ _ _ h => by injection h)]
      -- Fundamental balance: `5 * s1 - sumU1 = 5 * s2 - sumU2`, i.e., `sumU1 + 5 * s2 = sumU2 + 5 * s1`!
      have hbal_eq : sumU1 + 5 * td.s2 x = sumU2 + 5 * td.s1 x := by
        have hbal := td.matched_sum_balanced x
        have hsub1 : (∑ A ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A)) + sumU1 = 5 * td.s1 x := by
          dsimp only [sumU1]; rw [← Finset.sum_add_distrib]
          calc ∑ A ∈ td.R₁.filter (x ∈ ·), ((td.d - td.uCount x true A) + td.uCount x true A)
              = ∑ _A ∈ td.R₁.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun A hA => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := true) (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2), hd5]
            _ = 5 * td.s1 x := by simp [s1, mul_comm]
        have hsub2 : (∑ B ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B)) + sumU2 = 5 * td.s2 x := by
          dsimp only [sumU2]; rw [← Finset.sum_add_distrib]
          calc ∑ B ∈ td.R₂.filter (x ∈ ·), ((td.d - td.uCount x false B) + td.uCount x false B)
              = ∑ _B ∈ td.R₂.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun B hB => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := false) (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2), hd5]
            _ = 5 * td.s2 x := by simp [s2, mul_comm]
        omega
      have hrhs : (∑ p ∈ Ix, cInit x p.1 p.2) = (td.sTot x : ℚ) - 4 + (sumU : ℚ) / 2 := by
        have hspos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by omega : td.sTot x ≠ 0)
        simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hIx_card,
          nsmul_eq_mul, mul_one, mul_div_cancel₀ _ hspos, ← Finset.sum_div]
        have hcast : (∑ p ∈ Ix, (td.uCount x p.1 p.2 : ℚ)) = (sumU : ℚ) := by simp [sumU]
        rw [hcast]
      change (∑ p ∈ Ix, cFin x p.1 p.2) ≤ ∑ p ∈ Ix, cInit x p.1 p.2
      rw [hrhs]
      by_cases hs2 : td.sTot x = 2
      · -- `sTot = 2` unbalanced (`2:0` or `0:2`): `sumU ≥ 10`, `∑ cFin = 3 = 2 - 4 + 10/2`!
        have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = 3 := by
          have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (3 / 2 : ℚ) := by
            intro p _; dsimp only [cFin]; split_ifs; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hIx_card, hs2]; norm_num
        have hsum10 : 10 ≤ sumU := by unfold sTot at hs2; omega
        rw [hlhs, hs2]; have h10q : (10 : ℚ) ≤ (sumU : ℚ) := by exact_mod_cast hsum10
        linarith
      · by_cases hs3 : td.sTot x = 3
        · -- `sTot = 3`: either `3:0`/`0:3` or `2:1`/`1:2`!
          by_cases h30 : td.s1 x = 0 ∨ td.s2 x = 0
          · have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (9 / 2 : ℚ) := by
              have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (3 / 2 : ℚ) := by
                intro p _; dsimp only [cFin]; split_ifs; rfl
              rw [Finset.sum_congr rfl h1, Finset.sum_const, hIx_card, hs3]; norm_num
            have hsum15 : 15 ≤ sumU := by unfold sTot at hs3; omega
            rw [hlhs, hs3]; have h15q : (15 : ℚ) ≤ (sumU : ℚ) := by exact_mod_cast hsum15
            linarith
          · -- `2:1` or `1:2` split!
            have hminU_rel : sumU = 5 + 2 * minU x := by
              dsimp only [minU]; unfold sTot at hs3
              split_ifs with h21
              · change sumU = 5 + 2 * sumU2; omega
              · change sumU = 5 + 2 * sumU1; omega
            by_cases hm0 : minU x = 0
            · have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (3 / 2 : ℚ) := by
                have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (1 / 2 : ℚ) := by
                  intro p _; dsimp only [cFin]; split_ifs; rfl
                rw [Finset.sum_congr rfl h1, Finset.sum_const, hIx_card, hs3]; norm_num
              rw [hlhs, hs3, hminU_rel, hm0]; norm_num
            · by_cases hm1 : minU x = 1
              · -- `m0 = 1`: `∑ cInit = 3 - 4 + 7/2 = 5/2`, check `∑ cFin = 5/2` directly by splitting `Ix`!
                have hsumMaj : ∀ (S : Finset (Finset V)) (side : Bool),
                    S = (td.sideBlocks side).filter (x ∈ ·) → S.card = 2 →
                    ((td.oppBlocks side).filter (x ∈ ·)).card = 1 →
                    (∑ A ∈ S, td.uCount x side A) = 6 →
                    (∑ A ∈ S, (if td.uCount x side A = 4 then (1 : ℚ) else if td.uCount x side A = 2 then 1 / 2 else 3 / 4)) = 3 / 2 := by
                  intro S side hSeq hSc hopp1 hSsum
                  obtain ⟨A₁, A₂, hne, hpair⟩ := Finset.card_eq_two.mp hSc
                  subst hpair
                  have hA1 : A₁ ∈ td.sideBlocks side ∧ x ∈ A₁ := Finset.mem_filter.mp (hSeq ▸ Finset.mem_insert_self A₁ {A₂})
                  have hA2 : A₂ ∈ td.sideBlocks side ∧ x ∈ A₂ := Finset.mem_filter.mp (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A₂))
                  have hu1_ge2 := hu_ge2_of_opp_le1 hA1.1 hA1.2 (by omega)
                  have hu2_ge2 := hu_ge2_of_opp_le1 hA2.1 hA2.2 (by omega)
                  rw [Finset.sum_pair hne] at hSsum ⊢
                  split_ifs <;> first | omega | norm_num
                have hsplit_sum : (∑ p ∈ Ix, cFin x p.1 p.2) =
                    (∑ A ∈ td.R₁.filter (x ∈ ·), cFin x true A) +
                    (∑ B ∈ td.R₂.filter (x ∈ ·), cFin x false B) := by
                  rw [hIx_split, Finset.sum_union hd_Ix,
                    Finset.sum_image (fun _ _ _ _ h => by injection h),
                    Finset.sum_image (fun _ _ _ _ h => by injection h)]
                have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (5 / 2 : ℚ) := by
                  rw [hsplit_sum]
                  have hs3_sum : td.s1 x + td.s2 x = 3 := hs3
                  by_cases h21 : td.s1 x = 2
                  · have hs2_1 : td.s2 x = 1 := by omega
                    have hsum1_6 : sumU1 = 6 := by
                      dsimp only [minU] at hm1; simp only [h21, ↓reduceIte] at hm1; change sumU2 = 1 at hm1; omega
                    have hT1 : (∑ A ∈ td.R₁.filter (x ∈ ·), cFin x true A) = 3 / 2 := by
                      have hcongr : ∀ A ∈ td.R₁.filter (x ∈ ·), cFin x true A =
                          if td.uCount x true A = 4 then (1 : ℚ) else if td.uCount x true A = 2 then 1 / 2 else 3 / 4 := by
                        intro A _; dsimp only [cFin]
                        simp only [eq_true hunb, ↓reduceIte]
                        simp only [hs3, eq_false h30, hm1, ↓reduceIte, Nat.reduceEqDiff]
                        simp [h21]
                      rw [Finset.sum_congr rfl hcongr]
                      exact hsumMaj _ true rfl h21 hs2_1 hsum1_6
                    have hT2 : (∑ B ∈ td.R₂.filter (x ∈ ·), cFin x false B) = 1 := by
                      have hcongr : ∀ B ∈ td.R₂.filter (x ∈ ·), cFin x false B = 1 := by
                        intro B _; dsimp only [cFin]
                        simp only [eq_true hunb, ↓reduceIte]
                        simp only [hs3, eq_false h30, hm1, ↓reduceIte, Nat.reduceEqDiff]
                        simp [hs2_1]
                      rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
                      change td.s2 x • (1 : ℚ) = 1; rw [hs2_1]; norm_num
                    rw [hT1, hT2]; norm_num
                  · have hs1_1 : td.s1 x = 1 := by omega
                    have hs2_2 : td.s2 x = 2 := by omega
                    have hsum2_6 : sumU2 = 6 := by
                      dsimp only [minU] at hm1; simp only [h21, ↓reduceIte] at hm1; change sumU1 = 1 at hm1; omega
                    have hT1 : (∑ A ∈ td.R₁.filter (x ∈ ·), cFin x true A) = 1 := by
                      have hcongr : ∀ A ∈ td.R₁.filter (x ∈ ·), cFin x true A = 1 := by
                        intro A _; dsimp only [cFin]
                        simp only [eq_true hunb, ↓reduceIte]
                        simp only [hs3, eq_false h30, hm1, ↓reduceIte, Nat.reduceEqDiff]
                        simp [hs1_1]
                      rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
                      change td.s1 x • (1 : ℚ) = 1; rw [hs1_1]; norm_num
                    have hT2 : (∑ B ∈ td.R₂.filter (x ∈ ·), cFin x false B) = 3 / 2 := by
                      have hcongr : ∀ B ∈ td.R₂.filter (x ∈ ·), cFin x false B =
                          if td.uCount x false B = 4 then (1 : ℚ) else if td.uCount x false B = 2 then 1 / 2 else 3 / 4 := by
                        intro B _; dsimp only [cFin]
                        simp only [eq_true hunb, ↓reduceIte]
                        simp only [hs3, eq_false h30, hm1, ↓reduceIte, Nat.reduceEqDiff]
                        simp [hs2_2]
                      rw [Finset.sum_congr rfl hcongr]
                      exact hsumMaj _ false rfl hs2_2 hs1_1 hsum2_6
                    rw [hT1, hT2]; norm_num
                rw [hlhs, hs3, hminU_rel, hm1]; norm_num
              · -- `m0 ≥ 2`: `cFin = if u = 5 then 3/2 else 1`, so `∑ cFin = 3 + z/2` vs `∑ cInit = -1 + (5 + 2*m0)/2`!
                let zCnt := (Ix.filter (fun p => td.uCount x p.1 p.2 = 5)).card
                have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = 3 + (zCnt : ℚ) / 2 := by
                  have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = 1 + if td.uCount x p.1 p.2 = 5 then (1 / 2 : ℚ) else 0 := by
                    intro p _; dsimp only [cFin]; split_ifs <;> ring
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, hIx_card, hs3,
                    ← Finset.sum_filter, Finset.sum_const]
                  change (3 : ℚ) * 1 + (zCnt : ℚ) * (1 / 2) = _; ring
                have hz_le3 : zCnt ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hIx_card, hs3])
                have h5z : 5 * zCnt ≤ sumU := by
                  calc 5 * zCnt = ∑ _p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), 5 := by simp [zCnt, mul_comm]
                    _ = ∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), td.uCount x p.1 p.2 :=
                        Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.symm
                    _ ≤ sumU := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                have h8z : 8 + zCnt ≤ sumU := by
                  by_cases hm2 : minU x = 2
                  · -- `sumU = 9`, so `5 * zCnt ≤ 9 ⇒ zCnt ≤ 1`, and `8 + 1 = 9 ≤ 9`!
                    omega
                  · -- `minU x ≥ 3 ⇒ sumU ≥ 11 = 8 + 3 ≥ 8 + zCnt`!
                    omega
                rw [hlhs, hs3]
                have h8zq : (8 : ℚ) + (zCnt : ℚ) ≤ (sumU : ℚ) := by exact_mod_cast h8z
                linarith
        · -- `sTot ≥ 4` unbalanced: `cFin = 1 + (u=5)/2 - (u<2)/2`, need `8 + z ≤ sumU + w`!
          have hs4 : 4 ≤ td.sTot x := by omega
          let zCnt := (Ix.filter (fun p => td.uCount x p.1 p.2 = 5)).card
          let wCnt := (Ix.filter (fun p => td.uCount x p.1 p.2 < 2)).card
          have h5z : 5 * zCnt ≤ sumU := by
            calc 5 * zCnt = ∑ _p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), 5 := by simp [zCnt, mul_comm]
              _ = ∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), td.uCount x p.1 p.2 :=
                  Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.symm
              _ ≤ sumU := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hlhs : (∑ p ∈ Ix, cFin x p.1 p.2) = (td.sTot x : ℚ) + (zCnt : ℚ) / 2 - (wCnt : ℚ) / 2 := by
            have h1 : ∀ p ∈ Ix, cFin x p.1 p.2 = (1 : ℚ) +
                (if td.uCount x p.1 p.2 = 5 then (1 / 2 : ℚ) else 0) -
                (if td.uCount x p.1 p.2 < 2 then (1 / 2 : ℚ) else 0) := by
              intro p _; dsimp only [cFin]; split_ifs <;> first | omega | ring
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_const, hIx_card, ← Finset.sum_filter, ← Finset.sum_filter,
              Finset.sum_const, Finset.sum_const]
            change (td.sTot x : ℚ) * 1 + (zCnt : ℚ) * (1 / 2) - (wCnt : ℚ) * (1 / 2) = _
            ring
          have h8zw : 8 + zCnt ≤ sumU + wCnt := by
            by_cases heven : 2 ∣ td.sTot x
            · -- Even unbalanced `s ≥ 4`: `|s1 - s2| ≥ 2 ⇒ sumU ≥ 10` and `sumU ≥ 5 * zCnt`!
              have hsum10 : 10 ≤ sumU := by
                rcases heven with ⟨k, hk⟩; unfold sTot at hk; omega
              omega
            · -- Odd `s ≥ 5`:
              -- Note `∑ (u + (u < 2) - (u = 5))` has every term `≥ 1` and `≥ 2` whenever `u ≥ 1`!
              have hsum_pos : ∀ p ∈ Ix, 1 + (if td.uCount x p.1 p.2 = 5 then 1 else 0) ≤
                  td.uCount x p.1 p.2 + (if td.uCount x p.1 p.2 < 2 then 1 else 0) := by
                intro p _; split_ifs <;> omega
              by_cases hs7 : 7 ≤ td.sTot x
              · -- `s ≥ 7` odd: `sumU ≥ 5` so at least one `p₀ ∈ Ix` has `u ≥ 1` (giving `≥ 2` instead of `1`)!
                have hsum5 : 5 ≤ sumU := by omega
                obtain ⟨p₀, hp₀, hp₀pos⟩ : ∃ p₀ ∈ Ix, 1 ≤ td.uCount x p₀.1 p₀.2 := by
                  by_contra hall0; push Not at hall0
                  have h0 : sumU = 0 := Finset.sum_eq_zero fun p hp => by have := hall0 p hp; omega
                  omega
                have hstrict : (Ix.card + 1) + zCnt ≤ sumU + wCnt := by
                  have hle1 : ∑ p ∈ Ix.erase p₀, (1 + if td.uCount x p.1 p.2 = 5 then 1 else 0) ≤
                      ∑ p ∈ Ix.erase p₀, (td.uCount x p.1 p.2 + if td.uCount x p.1 p.2 < 2 then 1 else 0) :=
                    Finset.sum_le_sum fun p hp => hsum_pos p (Finset.mem_of_mem_erase hp)
                  have hp0_2 : (2 + if td.uCount x p₀.1 p₀.2 = 5 then 1 else 0) ≤
                      td.uCount x p₀.1 p₀.2 + if td.uCount x p₀.1 p₀.2 < 2 then 1 else 0 := by
                    split_ifs <;> omega
                  have htot := add_le_add hp0_2 hle1
                  have hL : (2 + if td.uCount x p₀.1 p₀.2 = 5 then 1 else 0) +
                      ∑ p ∈ Ix.erase p₀, (1 + if td.uCount x p.1 p.2 = 5 then 1 else 0) =
                      (Ix.card + 1) + zCnt := by
                    have hsum_z : ∑ p ∈ Ix, (1 + if td.uCount x p.1 p.2 = 5 then 1 else 0) = Ix.card + zCnt := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                    have heq := Finset.add_sum_erase Ix (fun p => 1 + if td.uCount x p.1 p.2 = 5 then 1 else 0) hp₀
                    omega
                  have hR : (td.uCount x p₀.1 p₀.2 + if td.uCount x p₀.1 p₀.2 < 2 then 1 else 0) +
                      ∑ p ∈ Ix.erase p₀, (td.uCount x p.1 p.2 + if td.uCount x p.1 p.2 < 2 then 1 else 0) =
                      sumU + wCnt := by
                    rw [Finset.add_sum_erase Ix (fun p => td.uCount x p.1 p.2 + if td.uCount x p.1 p.2 < 2 then 1 else 0) hp₀,
                      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                  omega
                omega
              · -- `sTot = 5`:
                have hs5 : td.sTot x = 5 := by omega
                by_cases hdiff3 : td.s1 x + 3 ≤ td.s2 x ∨ td.s2 x + 3 ≤ td.s1 x
                · -- `5:0` or `4:1`: `sumU ≥ 15`, `zCnt ≤ 5`!
                  have hz5 : zCnt ≤ 5 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hIx_card, hs5])
                  omega
                · -- `3:2` or `2:3` split: let `M = min(sumU1, sumU2)`!
                  -- Helper: if `|S| = 2` and `∑_{p ∈ S} u ≤ 1`, then ALL 2 elements have `u < 2`;
                  -- if `|S| = 3` and `∑_{p ∈ S} u = 5`: if `z_S = 0` then `≥ 1` has `u < 2`, if `z_S = 1` then `≥ 2` have `u < 2`!
                  -- Actually even simpler: for ANY `Ix` with `|Ix| = 5`:
                  --   If `sumU ≥ 9`: `5 * zCnt ≤ sumU` immediately gives `8 + zCnt ≤ sumU`!
                  --   If `sumU = 7` (i.e. `M = 1`): `zCnt ≤ 1`, AND `∑_{p ∈ Ix} u = 7 < 2 * 4`:
                  --     - if `zCnt = 0`: `2 * (5 - wCnt) ≤ sumU = 7 ⇒ 5 - wCnt ≤ 3 ⇒ wCnt ≥ 2 ⇒ sumU + wCnt ≥ 9 ≥ 8`!
                  --     - if `zCnt = 1`: `5 + 2 * (4 - wCnt) ≤ sumU = 7 ⇒ 4 - wCnt ≤ 1 ⇒ wCnt ≥ 3 ⇒ sumU + wCnt ≥ 10 ≥ 9 = 8 + 1`!
                  --   If `sumU = 5` (i.e. `M = 0`): `zCnt ≤ 1`, AND:
                  --     - if `zCnt = 0`: `2 * (5 - wCnt) ≤ sumU = 5 ⇒ 5 - wCnt ≤ 2 ⇒ wCnt ≥ 3 ⇒ sumU + wCnt ≥ 8 = 8 + 0`!
                  --     - if `zCnt = 1`: `5 + 2 * (4 - wCnt) ≤ sumU = 5 ⇒ 4 - wCnt ≤ 0 ⇒ wCnt ≥ 4 ⇒ sumU + wCnt ≥ 9 = 8 + 1`!
                  -- WHOA!! WE DON'T EVEN NEED TO SPLIT `3:2` BY SIDE!!
                  -- `2 * (Ix.card - wCnt - zCnt) + 5 * zCnt ≤ sumU` ALWAYS HOLDS!!
                  have hdisj_wz : Disjoint (Ix.filter (fun p => td.uCount x p.1 p.2 < 2))
                      (Ix.filter (fun p => td.uCount x p.1 p.2 = 5)) := by
                    rw [Finset.disjoint_left]; intro p h1 h2
                    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
                  let mid := Ix.filter (fun p => 2 ≤ td.uCount x p.1 p.2 ∧ td.uCount x p.1 p.2 ≠ 5)
                  have hpart : wCnt + zCnt + mid.card = 5 := by
                    have h1 : Ix.filter (fun p => td.uCount x p.1 p.2 < 2) ∪
                        Ix.filter (fun p => td.uCount x p.1 p.2 = 5) ∪ mid = Ix := by
                      ext p; simp only [Finset.mem_union, Finset.mem_filter, mid]
                      constructor
                      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
                      · intro hp
                        by_cases hlt : td.uCount x p.1 p.2 < 2
                        · exact Or.inl (Or.inl ⟨hp, hlt⟩)
                        · by_cases heq : td.uCount x p.1 p.2 = 5
                          · exact Or.inl (Or.inr ⟨hp, heq⟩)
                          · exact Or.inr ⟨hp, by omega, heq⟩
                    have hdisj_m : Disjoint (Ix.filter (fun p => td.uCount x p.1 p.2 < 2) ∪
                        Ix.filter (fun p => td.uCount x p.1 p.2 = 5)) mid := by
                      rw [Finset.disjoint_left]; intro p h1 h2
                      rcases (Finset.mem_filter.mp h2).2 with ⟨hge2, hne5⟩
                      rcases Finset.mem_union.mp h1 with hlt | heq
                      · have := (Finset.mem_filter.mp hlt).2; omega
                      · exact hne5 (Finset.mem_filter.mp heq).2
                    have hc := congrArg Finset.card h1
                    rw [Finset.card_union_of_disjoint hdisj_m, Finset.card_union_of_disjoint hdisj_wz, hIx_card, hs5] at hc
                    exact hc
                  have hsum_lb : 5 * zCnt + 2 * mid.card ≤ sumU := by
                    have hdisj_zm : Disjoint (Ix.filter (fun p => td.uCount x p.1 p.2 = 5)) mid := by
                      rw [Finset.disjoint_left]; intro p h1 h2
                      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
                    calc 5 * zCnt + 2 * mid.card
                        = (∑ _p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), 5) + (∑ _p ∈ mid, 2) := by
                            simp [zCnt, mul_comm]
                      _ ≤ (∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5), td.uCount x p.1 p.2) +
                          (∑ p ∈ mid, td.uCount x p.1 p.2) :=
                            add_le_add (Finset.sum_le_sum fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
                              (Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.1)
                      _ = ∑ p ∈ Ix.filter (fun p => td.uCount x p.1 p.2 = 5) ∪ mid, td.uCount x p.1 p.2 :=
                            (Finset.sum_union hdisj_zm).symm
                      _ ≤ sumU := Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                  -- Notice `sumU ≥ 5` AND `sumU` is ODD (`sumU = 5 + 2 * M`)!
                  -- With `wCnt + zCnt + mid.card = 5` and `5*zCnt + 2*mid.card ≤ sumU` and `sumU ≥ 5` odd:
                  -- `omega` solves `8 + zCnt ≤ sumU + wCnt` INSTANTLY!
                  have hsum_odd : sumU ≥ 5 ∧ sumU ≠ 6 ∧ sumU ≠ 8 := by
                    unfold sTot at hs5; omega
                  omega
          rw [hlhs]
          have h8zwq : (8 : ℚ) + (zCnt : ℚ) ≤ (sumU : ℚ) + (wCnt : ℚ) := by exact_mod_cast h8zw
          linarith
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
      simp [cFin, hunb]
  -- Step 2: Universal lower bounds on `cFin x side A` for nonsingletons (`sTot x ≥ 2`)!
  have hcFin_nonneg_ns : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A → 0 ≤ cFin x side A := by
    intro x _ hs2 side A hA hxA
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]; split_ifs <;> norm_num
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hbal : td.s1 x = td.s2 x := by omega
      by_cases hs_eq2 : td.sTot x = 2
      · have hs1_1 : td.s1 x = 1 ∧ td.s2 x = 1 := by unfold sTot at hs_eq2; omega
        have hu2 : 2 ≤ td.uCount x side A := hu_ge2_of_opp_le1 hA hxA (by cases side <;> simp [oppBlocks, s1, s2] at hs1_1 ⊢ <;> omega)
        rw [hs_eq2]; have huq : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
        norm_num; linarith
      · have hs4 : (4 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 4 ≤ td.sTot x)
        have hdiv : 4 / (td.sTot x : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs4
        have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
        linarith
  have hcFin_sing : ∀ x ∈ td.singletons, ∀ side A, A ∈ td.sideBlocks side → x ∈ A → cFin x side A = -(1 / 2 : ℚ) := by
    intro x hxS side A hA hxA
    have hs1 : td.sTot x = 1 := (Finset.mem_filter.mp hxS).2
    have hunb : ¬ (td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x) := by omega
    dsimp only [cFin]; split_ifs; dsimp only [cInit]
    have hu5 : td.uCount x side A = 5 := by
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
    rw [hs1, hu5]; norm_num
  have hcFin_u5 : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      td.uCount x side A = 5 → (3 / 2 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A hA hxA hu5
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]
      have hnot_m01 : ¬ (td.sTot x = 3 ∧ ¬ (td.s1 x = 0 ∨ td.s2 x = 0) ∧ (minU x = 0 ∨ minU x = 1)) := by
        rintro ⟨hs3, h30, hm01⟩
        have hbal := td.matched_sum_balanced x
        have hsub1 : (∑ A' ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A')) +
            (∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A') = 5 * td.s1 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ A' ∈ td.R₁.filter (x ∈ ·), ((td.d - td.uCount x true A') + td.uCount x true A')
              = ∑ _A' ∈ td.R₁.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun A' hA' => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := true) (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hA').2), hd5]
            _ = 5 * td.s1 x := by simp [s1, mul_comm]
        have hsub2 : (∑ B' ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B')) +
            (∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B') = 5 * td.s2 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ B' ∈ td.R₂.filter (x ∈ ·), ((td.d - td.uCount x false B') + td.uCount x false B')
              = ∑ _B' ∈ td.R₂.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun B' hB' => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := false) (Finset.mem_filter.mp hB').1 (Finset.mem_filter.mp hB').2), hd5]
            _ = 5 * td.s2 x := by simp [s2, mul_comm]
        -- On the majority side (`card = 2`), every incidence has `u ≥ 2`; on minority side (`card = 1`), `u = minU x ≤ 1`!
        -- So if `u = 5`, it MUST be on the majority side, forcing `sumU_maj ≥ 5 + 2 = 7 > 5 + minU x`!
        unfold sTot at hs3
        cases side
        · have hA_mem : A ∈ td.R₂.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hA, hxA⟩
          by_cases h21 : td.s1 x = 2
          · have hs2_1 : td.s2 x = 1 := by omega
            have hmin : minU x = ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by simp [minU, h21]
            have h5le : 5 ≤ minU x := hmin ▸ hu5 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA_mem
            omega
          · have hs2_2 : td.s2 x = 2 := by omega
            have hs1_1 : td.s1 x = 1 := by omega
            have hmin : minU x = ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by simp [minU, h21]
            obtain ⟨A', hA'mem, hA'ne⟩ := Finset.exists_mem_ne (by change 1 < td.s2 x; omega) A
            have hA'f := Finset.mem_filter.mp hA'mem
            have huA'_ge2 := hu_ge2_of_opp_le1 (side := false) hA'f.1 hA'f.2 (by change td.s1 x ≤ 1; omega)
            have h7le : 7 ≤ ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by
              have hsub : ({A, A'} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun Q hQ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hQ; rcases hQ with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset (f := fun B' => td.uCount x false B') hsub; rw [Finset.sum_pair hA'ne.symm, hu5] at this; omega
            omega
        · have hA_mem : A ∈ td.R₁.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hA, hxA⟩
          by_cases h21 : td.s1 x = 2
          · have hs2_1 : td.s2 x = 1 := by omega
            have hmin : minU x = ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by simp [minU, h21]
            obtain ⟨A', hA'mem, hA'ne⟩ := Finset.exists_mem_ne (by change 1 < td.s1 x; omega) A
            have hA'f := Finset.mem_filter.mp hA'mem
            have huA'_ge2 := hu_ge2_of_opp_le1 (side := true) hA'f.1 hA'f.2 (by change td.s2 x ≤ 1; omega)
            have h7le : 7 ≤ ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by
              have hsub : ({A, A'} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun Q hQ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hQ; rcases hQ with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset (f := fun A' => td.uCount x true A') hsub; rw [Finset.sum_pair hA'ne.symm, hu5] at this; omega
            omega
          · have hs1_1 : td.s1 x = 1 := by omega
            have hmin : minU x = ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by simp [minU, h21]
            have h5le : 5 ≤ minU x := hmin ▸ hu5 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA_mem
            omega
      simp only [eq_true hunb, ↓reduceIte]
      by_cases hs2' : td.sTot x = 2
      · simp [hs2']
      · by_cases hs3' : td.sTot x = 3
        · by_cases h30' : td.s1 x = 0 ∨ td.s2 x = 0
          · simp [hs3', h30']
          · have hm_ge2 : ¬ (minU x = 0) ∧ ¬ (minU x = 1) :=
              ⟨fun h => hnot_m01 ⟨hs3', h30', Or.inl h⟩, fun h => hnot_m01 ⟨hs3', h30', Or.inr h⟩⟩
            simp [hs3', h30', hm_ge2.1, hm_ge2.2, hu5]
        · simp [hs2', hs3', hu5]
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      rw [hu5]
      have hs2q : (2 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast hs2
      have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  have hcFin_u4 : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      4 ≤ td.uCount x side A → (1 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A hA hxA hu4
    by_cases hunb : td.s1 x ≠ td.s2 x ∧ 2 ≤ td.sTot x
    · dsimp only [cFin]
      have hnot_m0 : ¬ (td.sTot x = 3 ∧ ¬ (td.s1 x = 0 ∨ td.s2 x = 0) ∧ minU x = 0) := by
        rintro ⟨hs3, h30, hm0⟩
        have hbal := td.matched_sum_balanced x
        have hsub1 : (∑ A' ∈ td.R₁.filter (x ∈ ·), (td.d - td.uCount x true A')) +
            (∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A') = 5 * td.s1 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ A' ∈ td.R₁.filter (x ∈ ·), ((td.d - td.uCount x true A') + td.uCount x true A')
              = ∑ _A' ∈ td.R₁.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun A' hA' => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := true) (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hA').2), hd5]
            _ = 5 * td.s1 x := by simp [s1, mul_comm]
        have hsub2 : (∑ B' ∈ td.R₂.filter (x ∈ ·), (td.d - td.uCount x false B')) +
            (∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B') = 5 * td.s2 x := by
          rw [← Finset.sum_add_distrib]
          calc ∑ B' ∈ td.R₂.filter (x ∈ ·), ((td.d - td.uCount x false B') + td.uCount x false B')
              = ∑ _B' ∈ td.R₂.filter (x ∈ ·), 5 := Finset.sum_congr rfl fun B' hB' => by
                  rw [Nat.sub_add_cancel (td.uCount_le_d (side := false) (Finset.mem_filter.mp hB').1 (Finset.mem_filter.mp hB').2), hd5]
            _ = 5 * td.s2 x := by simp [s2, mul_comm]
        unfold sTot at hs3
        cases side
        · have hA_mem : A ∈ td.R₂.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hA, hxA⟩
          by_cases h21 : td.s1 x = 2
          · have hmin : minU x = ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by simp [minU, h21]
            have := Finset.single_le_sum (f := fun B' => td.uCount x false B') (fun _ _ => Nat.zero_le _) hA_mem
            omega
          · have hs2_2 : td.s2 x = 2 := by omega
            have hs1_1 : td.s1 x = 1 := by omega
            have hmin : minU x = ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by simp [minU, h21]
            obtain ⟨A', hA'mem, hA'ne⟩ := Finset.exists_mem_ne (by change 1 < td.s2 x; omega) A
            have hA'f := Finset.mem_filter.mp hA'mem
            have huA'_ge2 := hu_ge2_of_opp_le1 (side := false) hA'f.1 hA'f.2 (by change td.s1 x ≤ 1; omega)
            have h6le : 6 ≤ ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by
              have hsub : ({A, A'} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun Q hQ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hQ; rcases hQ with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset (f := fun B' => td.uCount x false B') hsub; rw [Finset.sum_pair hA'ne.symm] at this; omega
            omega
        · have hA_mem : A ∈ td.R₁.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hA, hxA⟩
          by_cases h21 : td.s1 x = 2
          · have hs2_1 : td.s2 x = 1 := by omega
            have hmin : minU x = ∑ B' ∈ td.R₂.filter (x ∈ ·), td.uCount x false B' := by simp [minU, h21]
            obtain ⟨A', hA'mem, hA'ne⟩ := Finset.exists_mem_ne (by change 1 < td.s1 x; omega) A
            have hA'f := Finset.mem_filter.mp hA'mem
            have huA'_ge2 := hu_ge2_of_opp_le1 (side := true) hA'f.1 hA'f.2 (by change td.s2 x ≤ 1; omega)
            have h6le : 6 ≤ ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by
              have hsub : ({A, A'} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun Q hQ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hQ; rcases hQ with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset (f := fun A' => td.uCount x true A') hsub; rw [Finset.sum_pair hA'ne.symm] at this; omega
            omega
          · have hmin : minU x = ∑ A' ∈ td.R₁.filter (x ∈ ·), td.uCount x true A' := by simp [minU, h21]
            have := Finset.single_le_sum (f := fun A' => td.uCount x true A') (fun _ _ => Nat.zero_le _) hA_mem
            omega
      have hu_le5 : td.uCount x side A ≤ 5 := by have := td.uCount_le_d hA hxA; omega
      by_cases hu5 : td.uCount x side A = 5
      · exact (by norm_num : (1 : ℚ) ≤ 3 / 2).trans (hcFin_u5 x ‹_› hs2 side A hA hxA hu5)
      · have hu_eq4 : td.uCount x side A = 4 := by omega
        simp only [eq_true hunb, ↓reduceIte]
        by_cases hs2' : td.sTot x = 2
        · simp [hs2']; norm_num
        · by_cases hs3' : td.sTot x = 3
          · by_cases h30' : td.s1 x = 0 ∨ td.s2 x = 0
            · simp [hs3', h30']; norm_num
            · have hm_ne0 : minU x ≠ 0 := fun h => hnot_m0 ⟨hs3', h30', h⟩
              by_cases hm1' : minU x = 1
              · simp only [hs3', eq_false h30', hm1', hu_eq4, ↓reduceIte, Nat.reduceEqDiff]; split_ifs <;> norm_num
              · simp [hs3', h30', hm_ne0, hm1', hu_eq4]
          · simp [hs2', hs3', hu_eq4]
    · dsimp only [cFin]; split_ifs; dsimp only [cInit]
      have hs2q : (2 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast hs2
      have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hu4q : (4 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu4
      linarith
  have hcFin_half : ∀ x ∈ td.X, 2 ≤ td.sTot x → ∀ side A, A ∈ td.sideBlocks side → x ∈ A →
      (4 ≤ td.hCount x side A + td.uCount x side A ∨
       (2 ≤ td.hCount x side A ∧ 1 ≤ td.uCount x side A) ∨
       (3 ≤ td.sTot x ∧ 2 ≤ td.uCount x side A)) →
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
      5 ≤ 2 * td.hCount x side A + td.uCount x side A → (1 / 3 : ℚ) ≤ cFin x side A := by
    intro x _ hs2 side A _ _ h5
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
        · have hs6 : (6 : ℚ) ≤ (td.sTot x : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 6 ≤ td.sTot x)
          have hdiv : 4 / (td.sTot x : ℚ) ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hu0 : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
          linarith
  -- Helper: split block total `∑ x ∈ A, cFin x side A + markCount = ∑_{ns} cFin + (markCount - a/2)`!
  have hblock_split : ∀ {side : Bool} {A : Finset V} (_hA : A ∈ td.sideBlocks side),
      (∑ x ∈ A, cFin x side A) + (markCountOfCard (A ∩ td.singletons).card : ℚ) =
      (∑ x ∈ A \ td.singletons, cFin x side A) +
      ((markCountOfCard (A ∩ td.singletons).card : ℚ) - ((A ∩ td.singletons).card : ℚ) / 2) := by
    intro side A hA
    have hdisj : Disjoint (A \ td.singletons) (A ∩ td.singletons) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : (A \ td.singletons) ∪ (A ∩ td.singletons) = A := Finset.sdiff_union_inter _ _
    have hsplit_sum : (∑ x ∈ A, cFin x side A) =
        (∑ x ∈ A \ td.singletons, cFin x side A) + (∑ x ∈ A ∩ td.singletons, cFin x side A) := by
      have h := Finset.sum_union (f := fun x => cFin x side A) hdisj
      rw [hu] at h; exact h
    rw [hsplit_sum]
    have hsing : (∑ x ∈ A ∩ td.singletons, cFin x side A) = -(((A ∩ td.singletons).card : ℚ) / 2) := by
      have h1 : ∀ x ∈ A ∩ td.singletons, cFin x side A = -(1 / 2 : ℚ) := fun x hx =>
        hcFin_sing x (Finset.mem_inter.mp hx).2 side A hA (Finset.mem_inter.mp hx).1
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsing]; ring
  -- Helper: nonsingletons of `A` have `2 ≤ sTot x` and `0 ≤ cFin x side A`!
  have hns_s2 : ∀ {side : Bool} {A : Finset V}, A ∈ td.sideBlocks side →
      ∀ x ∈ A \ td.singletons, 2 ≤ td.sTot x := by
    intro side A hA x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxns⟩
    have hxX := td.sideBlocks_sub_X hA hxA
    have hpos := td.sTot_pos_of_mem_X hxX
    have hne1 : td.sTot x ≠ 1 := fun h1 => hxns (Finset.mem_filter.mpr ⟨hxX, h1⟩)
    omega
  -- Helper: block credit `val side A := ∑ x ∈ A, cFin x side A + markCount`!
  let val (side : Bool) (A : Finset V) : ℚ :=
    (∑ x ∈ A, cFin x side A) + (markCountOfCard (A ∩ td.singletons).card : ℚ)
  -- Subclaim B1: Any block `A` NOT meeting any opposite block in 4 points satisfies `1 ≤ val side A`!
  have hval_no4 : ∀ {side : Bool} {A : Finset V}, A ∈ td.sideBlocks side →
      (∀ B ∈ td.oppBlocks side, (A ∩ B).card ≤ 3) → (1 : ℚ) ≤ val side A := by
    intro side A hA hle3
    dsimp only [val]; rw [hblock_split hA]
    have hA6 : A.card = 6 := by rw [td.sideBlocks_card_q hA, hq6]
    have hnonneg : ∀ x ∈ A \ td.singletons, (0 : ℚ) ≤ cFin x side A := fun x hx =>
      hcFin_nonneg_ns x (td.sideBlocks_sub_X hA (Finset.mem_sdiff.mp hx).1) (hns_s2 hA x hx) side A hA (Finset.mem_sdiff.mp hx).1
    have hns_ge0 : (0 : ℚ) ≤ ∑ x ∈ A \ td.singletons, cFin x side A := Finset.sum_nonneg hnonneg
    have ha_le6 : (A ∩ td.singletons).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    by_cases ha3 : 3 ≤ (A ∩ td.singletons).card
    · -- `a ∈ {3, 4, 5, 6}`: `markCount - a/2 ≥ 1`!
      have hmc : (1 : ℚ) ≤ (markCountOfCard (A ∩ td.singletons).card : ℚ) - ((A ∩ td.singletons).card : ℚ) / 2 := by
        dsimp only [markCountOfCard]
        interval_cases (A ∩ td.singletons).card <;> norm_num
      linarith
    · -- `a ≤ 2`: every nonsingleton (`6 - a ≥ 4` of them) gets `≥ 1/3`!
      have hper : ∀ x ∈ A \ td.singletons, (1 / 3 : ℚ) ≤ cFin x side A := by
        intro x hx
        have hxA := (Finset.mem_sdiff.mp hx).1
        have hm := td.matched_deg_eq_sum hA hxA
        have h2h : 5 - td.uCount x side A ≤ 2 * td.hCount x side A := by
          rw [← hd5, hm]
          calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
              ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 2 :=
                Finset.sum_le_sum fun B hB => by have := hle3 B (Finset.mem_filter.mp hB).1; omega
            _ = 2 * td.hCount x side A := by simp [hCount, mul_comm]
        exact hcFin_third x (td.sideBlocks_sub_X hA hxA) (hns_s2 hA x hx) side A hA hxA (by omega)
      have hsum_ns : ((A \ td.singletons).card : ℚ) * (1 / 3) ≤ ∑ x ∈ A \ td.singletons, cFin x side A := by
        calc ((A \ td.singletons).card : ℚ) * (1 / 3) = ∑ _x ∈ A \ td.singletons, (1 / 3 : ℚ) := by simp
          _ ≤ ∑ x ∈ A \ td.singletons, cFin x side A := Finset.sum_le_sum hper
      have hsplit_a := Finset.card_sdiff_add_card_inter A td.singletons
      have hns_card : (A \ td.singletons).card = 6 - (A ∩ td.singletons).card := by omega
      rw [hns_card] at hsum_ns
      dsimp only [markCountOfCard]
      interval_cases h : (A ∩ td.singletons).card <;> norm_num at hsum_ns ⊢ <;> linarith
  -- Subclaim B2: For any `4`-intersection pair `(A, B)` (`side`, `A ∈ sideBlocks side`, `B ∈ oppBlocks side`, `|A ∩ B| = 4`),
  -- if `(A ∩ singletons).card ≤ 1` then `1 ≤ val side A`!
  have hval_4_le1 : ∀ {side : Bool} {A B : Finset V},
      A ∈ td.sideBlocks side → B ∈ td.oppBlocks side → (A ∩ B).card = 4 →
      (A ∩ td.singletons).card ≤ 1 → (1 : ℚ) ≤ val side A := by
    intro side A B hA hB h4 ha1
    dsimp only [val]; rw [hblock_split hA]
    have hA6 : A.card = 6 := by rw [td.sideBlocks_card_q hA, hq6]
    have hnonneg : ∀ x ∈ A \ td.singletons, (0 : ℚ) ≤ cFin x side A := fun x hx =>
      hcFin_nonneg_ns x (td.sideBlocks_sub_X hA (Finset.mem_sdiff.mp hx).1) (hns_s2 hA x hx) side A hA (Finset.mem_sdiff.mp hx).1
    have hout2 : (A \ B).card = 2 := by have := Finset.card_sdiff_add_card_inter A B; omega
    -- No vertex of `A ∩ B` is a singleton!
    have hsing_sub : A ∩ td.singletons ⊆ A \ B := fun x hx => by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxB => ?_⟩
      have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hx).1⟩⟩
      have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
      cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
    by_cases ha0 : (A ∩ td.singletons).card = 0
    · -- `a = 0`: both outside points `y₁ ≠ y₂ ∈ A \ B` get `≥ 1/2`!
      rw [ha0]; simp only [markCountOfCard, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero, add_zero]
      obtain ⟨y₁, y₂, hne, hpair⟩ := Finset.card_eq_two.mp hout2
      have hy1_out : y₁ ∈ A \ B := by rw [hpair]; simp
      have hy2_out : y₂ ∈ A \ B := by rw [hpair]; simp
      have hy1 : y₁ ∈ A \ td.singletons := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hy1_out).1, fun h => by
          have : 0 < (A ∩ td.singletons).card := Finset.card_pos.mpr ⟨y₁, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy1_out).1, h⟩⟩
          omega⟩
      have hy2 : y₂ ∈ A \ td.singletons := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hy2_out).1, fun h => by
          have : 0 < (A ∩ td.singletons).card := Finset.card_pos.mpr ⟨y₂, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy2_out).1, h⟩⟩
          omega⟩
      have hc1 : (1 / 2 : ℚ) ≤ cFin y₁ side A :=
        hcFin_half y₁ (td.sideBlocks_sub_X hA (Finset.mem_sdiff.mp hy1).1) (hns_s2 hA y₁ hy1) side A hA
          (Finset.mem_sdiff.mp hy1).1 (Or.inl (h4 ▸ td.inter_le_hCount_add_uCount hA hB (Finset.mem_sdiff.mp hy1).1
            (Finset.mem_sdiff.mp hy1_out).2))
      have hc2 : (1 / 2 : ℚ) ≤ cFin y₂ side A :=
        hcFin_half y₂ (td.sideBlocks_sub_X hA (Finset.mem_sdiff.mp hy2).1) (hns_s2 hA y₂ hy2) side A hA
          (Finset.mem_sdiff.mp hy2).1 (Or.inl (h4 ▸ td.inter_le_hCount_add_uCount hA hB (Finset.mem_sdiff.mp hy2).1
            (Finset.mem_sdiff.mp hy2_out).2))
      have hsub : ({y₁, y₂} : Finset V) ⊆ A \ td.singletons := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      calc (1 : ℚ) ≤ cFin y₁ side A + cFin y₂ side A := by linarith
        _ = ∑ w ∈ ({y₁, y₂} : Finset V), cFin w side A := (Finset.sum_pair (f := fun w => cFin w side A) hne).symm
        _ ≤ ∑ w ∈ A \ td.singletons, cFin w side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonneg w hw
    · -- `a = 1`: `A \ B = {y, zs}` with `zs` singleton, `y` nonsingleton!
      have ha_eq1 : (A ∩ td.singletons).card = 1 := by omega
      rw [ha_eq1]; simp only [markCountOfCard, le_refl, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_sub]
      obtain ⟨zs, hzs⟩ := Finset.card_eq_one.mp ha_eq1
      have hzs_mem : zs ∈ A ∩ td.singletons := by rw [hzs]; simp
      have hzsA := (Finset.mem_inter.mp hzs_mem).1
      have hzsS := (Finset.mem_inter.mp hzs_mem).2
      have hzs_out : zs ∈ A \ B := hsing_sub hzs_mem
      have hrem1 : ((A \ B).erase zs).card = 1 := by rw [Finset.card_erase_of_mem hzs_out, hout2]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hrem1
      have hy_er : y ∈ (A \ B).erase zs := by rw [hy]; simp
      rcases Finset.mem_erase.mp hy_er with ⟨hyzs, hy_out⟩
      rcases Finset.mem_sdiff.mp hy_out with ⟨hyA, hynB⟩
      have hy_ns : y ∈ A \ td.singletons := Finset.mem_sdiff.mpr ⟨hyA, fun h => by
        have : y ∈ A ∩ td.singletons := Finset.mem_inter.mpr ⟨hyA, h⟩
        rw [hzs, Finset.mem_singleton] at this; exact hyzs this⟩
      -- Crucial: every opposite block `B'` through `y` meets `A` in `≤ 2` points (`|A ∩ B'| ≤ 2`)!
      have hAB'_le2 : ∀ B' ∈ td.oppBlocks side, y ∈ B' → (A ∩ B').card ≤ 2 := by
        intro B' hB' hyB'
        have hB'neB : B' ≠ B := fun h => hynB (h ▸ hyB')
        have hzsNotB' : zs ∉ B' := by
          intro hzsB'
          have hc := (Finset.mem_filter.mp hzsS).2
          have h1 : 1 ≤ ((td.sideBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hzsA⟩⟩
          have h2 : 1 ≤ ((td.oppBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨B', Finset.mem_filter.mpr ⟨hB', hzsB'⟩⟩
          cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
        have hB'B_le1 : (B' ∩ B).card ≤ 1 := by
          by_contra hgt1
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (B' ∩ B).card)
          have hd_opp : Disjoint (cliqueEdges B') (cliqueEdges B) := by
            cases side
            · exact td.hT₁.2.2 B' (Finset.mem_sdiff.mp hB').1 B (Finset.mem_sdiff.mp hB).1 hB'neB
            · exact td.hT₂.2.2 B' (Finset.mem_sdiff.mp hB').1 B (Finset.mem_sdiff.mp hB).1 hB'neB
          exact Finset.disjoint_left.mp hd_opp
            (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1, huv⟩)
            (pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv⟩)
        have hsub : A ∩ B' ⊆ insert y (B' ∩ B) := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwA, hwB'⟩
          by_cases hwy : w = y
          · exact Finset.mem_insert.mpr (Or.inl hwy)
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hwB', ?_⟩))
            by_contra hwnB
            have hwout : w ∈ A \ B := Finset.mem_sdiff.mpr ⟨hwA, hwnB⟩
            by_cases hwzs : w = zs
            · exact hzsNotB' (hwzs ▸ hwB')
            · have : w ∈ (A \ B).erase zs := Finset.mem_erase.mpr ⟨hwzs, hwout⟩
              rw [hy, Finset.mem_singleton] at this; exact hwy this
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      -- Therefore `5 - u(y, A) = h(y, A)`!
      have hhu5 : td.hCount y side A + td.uCount y side A = 5 := by
        have hm := td.matched_deg_eq_sum hA hyA
        have heq : ∑ B' ∈ (td.oppBlocks side).filter (fun B' => y ∈ B' ∧ 2 ≤ (A ∩ B').card), ((A ∩ B').card - 1) =
            td.hCount y side A := by
          calc ∑ B' ∈ (td.oppBlocks side).filter (fun B' => y ∈ B' ∧ 2 ≤ (A ∩ B').card), ((A ∩ B').card - 1)
              = ∑ _B' ∈ (td.oppBlocks side).filter (fun B' => y ∈ B' ∧ 2 ≤ (A ∩ B').card), 1 :=
                Finset.sum_congr rfl fun B' hB' => by
                  rcases Finset.mem_filter.mp hB' with ⟨hB'o, hyB', h2⟩
                  have := hAB'_le2 B' hB'o hyB'; omega
            _ = td.hCount y side A := by simp [hCount]
        have hle := td.uCount_le_d hA hyA; omega
      -- Every `x ∈ A ∩ B` matched with `y` by some `B' ∈ oppBlocks` has `h(x, A) ≥ 2` and `u(x, A) ≥ 1`, so `cFin x ≥ 1/2`!
      have hmatch_x : ∀ B' ∈ (td.oppBlocks side).filter (fun B' => y ∈ B' ∧ 2 ≤ (A ∩ B').card),
          ∃ x ∈ A ∩ B, x ∈ B' ∧ (1 / 2 : ℚ) ≤ cFin x side A := by
        intro B' hB'
        rcases Finset.mem_filter.mp hB' with ⟨hB'o, hyB', h2⟩
        have hyAB' : y ∈ A ∩ B' := Finset.mem_inter.mpr ⟨hyA, hyB'⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyAB']; omega : 0 < ((A ∩ B').erase y).card)
        rcases Finset.mem_erase.mp hx with ⟨hxy, hxAB'⟩
        rcases Finset.mem_inter.mp hxAB' with ⟨hxA, hxB'⟩
        have hxzs : x ≠ zs := by
          intro h; subst h
          have hc := (Finset.mem_filter.mp hzsS).2
          have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
          have h2' : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'o, hxB'⟩⟩
          cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2'; omega)
        have hxB : x ∈ B := by
          by_contra hxnB
          have : x ∈ (A \ B).erase zs := Finset.mem_erase.mpr ⟨hxzs, Finset.mem_sdiff.mpr ⟨hxA, hxnB⟩⟩
          rw [hy, Finset.mem_singleton] at this; exact hxy this
        have hBneB' : B ≠ B' := fun h => hynB (h ▸ hyB')
        have hhx : 2 ≤ td.hCount x side A := by
          have hsub : ({B, B'} : Finset (Finset V)) ⊆ (td.oppBlocks side).filter (fun Q => x ∈ Q ∧ 2 ≤ (A ∩ Q).card) := fun Q hQ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
            rcases hQ with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hB, hxB, by omega⟩
            · exact Finset.mem_filter.mpr ⟨hB'o, hxB', h2⟩
          exact (Finset.card_pair hBneB').symm ▸ Finset.card_le_card hsub
        have hux : 1 ≤ td.uCount x side A := by
          refine Finset.card_pos.mpr ⟨{x, zs}, Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hxA, hzsA, hxzs⟩, by simp, ?_⟩⟩
          intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨Q, hQo, heQ⟩
          have hzsQ : zs ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp : zs ∈ ({x, zs} : Finset V))
          have hc := (Finset.mem_filter.mp hzsS).2
          have h1 : 1 ≤ ((td.sideBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hzsA⟩⟩
          have h2' : 1 ≤ ((td.oppBlocks side).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQo, hzsQ⟩⟩
          cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2'; omega)
        have hxns : x ∈ A \ td.singletons := Finset.mem_sdiff.mpr ⟨hxA, fun h => by
          have : x ∈ A ∩ td.singletons := Finset.mem_inter.mpr ⟨hxA, h⟩
          rw [hzs, Finset.mem_singleton] at this; exact hxzs this⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩, hxB',
          hcFin_half x (td.sideBlocks_sub_X hA hxA) (hns_s2 hA x hxns) side A hA hxA (Or.inr (Or.inl ⟨hhx, hux⟩))⟩
      -- Split on `hCount y side A`: `0`, `1`, or `≥ 2`!
      by_cases hhy0 : td.hCount y side A = 0
      · have huy5 : td.uCount y side A = 5 := by omega
        have hcy := hcFin_u5 y (td.sideBlocks_sub_X hA hyA) (hns_s2 hA y hy_ns) side A hA hyA huy5
        have hle := Finset.single_le_sum hnonneg hy_ns
        linarith
      · by_cases hhy1 : td.hCount y side A = 1
        · have huy4 : 4 ≤ td.uCount y side A := by omega
          have hcy := hcFin_u4 y (td.sideBlocks_sub_X hA hyA) (hns_s2 hA y hy_ns) side A hA hyA huy4
          obtain ⟨B', hB'⟩ := Finset.card_pos.mp (by omega : 0 < td.hCount y side A)
          obtain ⟨x, hxAB, _, hcx⟩ := hmatch_x B' hB'
          have hxy : x ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp hxAB).2)
          have hxns : x ∈ A \ td.singletons := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hxAB).1, fun h =>
            (Finset.mem_sdiff.mp (hsing_sub (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxAB).1, h⟩))).2 (Finset.mem_inter.mp hxAB).2⟩
          have hsub : ({x, y} : Finset V) ⊆ A \ td.singletons := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
          have hsum2 : (3 / 2 : ℚ) ≤ ∑ w ∈ A \ td.singletons, cFin w side A := by
            calc (3 / 2 : ℚ) ≤ cFin x side A + cFin y side A := by linarith
              _ = ∑ w ∈ ({x, y} : Finset V), cFin w side A := (Finset.sum_pair (f := fun w => cFin w side A) hxy).symm
              _ ≤ ∑ w ∈ A \ td.singletons, cFin w side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonneg w hw
          linarith
        · -- `hCount y side A ≥ 2`: pick 2 distinct opposite blocks `B₁ ≠ B₂` giving 2 distinct `x₁ ≠ x₂ ∈ A ∩ B`!
          obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := Finset.one_lt_card.mp (by omega : 1 < td.hCount y side A)
          obtain ⟨x₁, hx1AB, hx1B1, hcx1⟩ := hmatch_x B₁ hB₁
          obtain ⟨x₂, hx2AB, hx2B2, hcx2⟩ := hmatch_x B₂ hB₂
          have hx12 : x₁ ≠ x₂ := by
            intro heq; subst heq
            have hd_opp : Disjoint (cliqueEdges B₁) (cliqueEdges B₂) := by
              cases side
              · exact td.hT₁.2.2 B₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₁).1).1 B₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₂).1).1 hB12
              · exact td.hT₂.2.2 B₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₁).1).1 B₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB₂).1).1 hB12
            have hne : x₁ ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp hx1AB).2)
            exact Finset.disjoint_left.mp hd_opp
              (pair_mem_cliqueEdges_iff.mpr ⟨hx1B1, (Finset.mem_filter.mp hB₁).2.1, hne⟩)
              (pair_mem_cliqueEdges_iff.mpr ⟨hx2B2, (Finset.mem_filter.mp hB₂).2.1, hne⟩)
          have hx1y : x₁ ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp hx1AB).2)
          have hx2y : x₂ ≠ y := fun h => hynB (h ▸ (Finset.mem_inter.mp hx2AB).2)
          have hx1ns : x₁ ∈ A \ td.singletons := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx1AB).1, fun h =>
            (Finset.mem_sdiff.mp (hsing_sub (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1AB).1, h⟩))).2 (Finset.mem_inter.mp hx1AB).2⟩
          have hx2ns : x₂ ∈ A \ td.singletons := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx2AB).1, fun h =>
            (Finset.mem_sdiff.mp (hsing_sub (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2AB).1, h⟩))).2 (Finset.mem_inter.mp hx2AB).2⟩
          have hcy : (1 / 2 : ℚ) ≤ cFin y side A :=
            hcFin_half y (td.sideBlocks_sub_X hA hyA) (hns_s2 hA y hy_ns) side A hA hyA (Or.inl (by omega))
          have hsub : ({x₁, x₂, y} : Finset V) ⊆ A \ td.singletons := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
          have hsum3 : (3 / 2 : ℚ) ≤ ∑ w ∈ A \ td.singletons, cFin w side A := by
            have h3eq : (∑ w ∈ ({x₁, x₂, y} : Finset V), cFin w side A) =
                cFin x₁ side A + cFin x₂ side A + cFin y side A := by
              rw [Finset.sum_insert (by simp [hx12, hx1y]), Finset.sum_pair (f := fun w => cFin w side A) hx2y]; ring
            calc (3 / 2 : ℚ) ≤ cFin x₁ side A + cFin x₂ side A + cFin y side A := by linarith
              _ = ∑ w ∈ ({x₁, x₂, y} : Finset V), cFin w side A := h3eq.symm
              _ ≤ ∑ w ∈ A \ td.singletons, cFin w side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonneg w hw
          linarith
  -- Subclaim B3: For EVERY `4`-intersection pair `p = (A, B) ∈ fourInterPairs`,
  -- `2 ≤ val true A + val false B + (if p ∈ excPairsQ6 then demandQ6 p else 0)`!
  have hval_pair : ∀ p ∈ td.fourInterPairs,
      (2 : ℚ) ≤ val true p.1 + val false p.2 + if p ∈ td.excPairsQ6 then (td.demandQ6 p : ℚ) else 0 := by
    -- Prove symmetric helper: given `side`, `A ∈ sideBlocks side`, `B ∈ oppBlocks side`, `|A ∩ B| = 4`,
    -- and `(A ∩ singletons).card = 2`, prove `2 ≤ val side A + val (!side) B + bonus`!
    have hsym : ∀ (side : Bool) (A B : Finset V),
        A ∈ td.sideBlocks side → B ∈ td.oppBlocks side → (A ∩ B).card = 4 →
        (A ∩ td.singletons).card = 2 →
        (2 : ℚ) ≤ val side A + val (!side) B +
          if (∀ x ∈ A ∩ B, td.sTot x = 2) ∧ 3 ≤ (A ∩ td.singletons).card + (B ∩ td.singletons).card then
            (if (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 then (2 : ℚ) else 1)
          else 0 := by
      intro side A B hA hB h4 haA2
      have hB_side : B ∈ td.sideBlocks (!side) := by cases side <;> simpa [sideBlocks, oppBlocks] using hB
      have hA_opp : A ∈ td.oppBlocks (!side) := by cases side <;> simpa [sideBlocks, oppBlocks] using hA
      have hBA4 : (B ∩ A).card = 4 := by rw [Finset.inter_comm]; exact h4
      have hA6 : A.card = 6 := by rw [td.sideBlocks_card_q hA, hq6]
      have hB6 : B.card = 6 := by rw [td.sideBlocks_card_q hB_side, hq6]
      have hnonnegA : ∀ x ∈ A \ td.singletons, (0 : ℚ) ≤ cFin x side A := fun x hx =>
        hcFin_nonneg_ns x (td.sideBlocks_sub_X hA (Finset.mem_sdiff.mp hx).1) (hns_s2 hA x hx) side A hA (Finset.mem_sdiff.mp hx).1
      have hnonnegB : ∀ x ∈ B \ td.singletons, (0 : ℚ) ≤ cFin x (!side) B := fun x hx =>
        hcFin_nonneg_ns x (td.sideBlocks_sub_X hB_side (Finset.mem_sdiff.mp hx).1) (hns_s2 hB_side x hx) (!side) B hB_side (Finset.mem_sdiff.mp hx).1
      -- Since `a_A = 2` and no vertex of `A ∩ B` is a singleton, `A ∩ singletons = A \ B` and `A \ singletons = A ∩ B`!
      have hnoCoreSing : ∀ x ∈ A ∩ B, x ∉ td.singletons := by
        intro x hx hxS
        have hc := (Finset.mem_filter.mp hxS).2
        have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hx).1⟩⟩
        have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hx).2⟩⟩
        cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
      have hAsing_eq : A ∩ td.singletons = A \ B := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxB =>
          hnoCoreSing x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxB⟩) (Finset.mem_inter.mp hx).2⟩) ?_
        have := Finset.card_sdiff_add_card_inter A B; omega
      have hAns_eq : A \ td.singletons = A ∩ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hxA, hxns⟩
          refine ⟨hxA, ?_⟩; by_contra hxnB
          have : x ∈ A ∩ td.singletons := hAsing_eq ▸ Finset.mem_sdiff.mpr ⟨hxA, hxnB⟩
          exact hxns (Finset.mem_inter.mp this).2
        · rintro ⟨hxA, hxB⟩
          exact ⟨hxA, hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
      -- Every `x ∈ A ∩ B` has `uCount x side A = 2`!
      have huA_eq2 : ∀ x ∈ A ∩ B, td.uCount x side A = 2 := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        -- The 3 edges from `x` into `(A ∩ B).erase x` are in `cliqueEdges B ⊆ oppEdges side`;
        -- the 2 edges from `x` into `A \ B = A ∩ singletons` are NOT in `oppEdges side`!
        have hfeq : (cliqueEdges A).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges side) =
            (A \ B).image (fun z => ({x, z} : Finset V)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, mem_cliqueEdges_iff]
          constructor
          · rintro ⟨⟨heA, he2⟩, hxe, hnotOpp⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe, he2])
            have hz_er : z ∈ e.erase x := by rw [hz]; simp
            rcases Finset.mem_erase.mp hz_er with ⟨hzx, hze⟩
            have he_pair : e = {x, z} := by
              ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hw; by_cases hwx : w = x; exact Or.inl hwx
                have : w ∈ e.erase x := Finset.mem_erase.mpr ⟨hwx, hw⟩
                rw [hz, Finset.mem_singleton] at this; exact Or.inr this
              · rintro (rfl | rfl); exact hxe; exact hze
            have hznB : z ∉ B := fun hzB => hnotOpp (Finset.mem_biUnion.mpr ⟨B, hB,
              he_pair ▸ pair_mem_cliqueEdges_iff.mpr ⟨hxB, hzB, Ne.symm hzx⟩⟩)
            exact ⟨z, Finset.mem_sdiff.mpr ⟨heA hze, hznB⟩, he_pair.symm⟩
          · rintro ⟨z, hz, rfl⟩
            rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznB⟩
            have hxz : x ≠ z := fun h => hznB (h ▸ hxB)
            refine ⟨⟨(pair_mem_cliqueEdges_iff.mpr ⟨hxA, hzA, hxz⟩ |> mem_cliqueEdges_iff.mp).1,
              Finset.card_pair hxz⟩, by simp, ?_⟩
            intro hopp
            rcases Finset.mem_biUnion.mp hopp with ⟨B', hB'o, heB'⟩
            have hzB' : z ∈ B' := (mem_cliqueEdges_iff.mp heB').1 (by simp : z ∈ ({x, z} : Finset V))
            have hzS := (Finset.mem_inter.mp (hAsing_eq.symm ▸ hz)).2
            have hc := (Finset.mem_filter.mp hzS).2
            have h1 : 1 ≤ ((td.sideBlocks side).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hzA⟩⟩
            have h2 : 1 ≤ ((td.oppBlocks side).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'o, hzB'⟩⟩
            cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
        unfold uCount; rw [hfeq, Finset.card_image_of_injOn]
        · have := Finset.card_sdiff_add_card_inter A B; omega
        · intro z₁ h1 z₂ h2 heq
          have hxne1 : x ≠ z₁ := fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ hxB)
          have hmem : z₁ ∈ ({x, z₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left (Ne.symm hxne1)
      have hvalA_eq : val side A = ∑ x ∈ A ∩ B, cFin x side A := by
        dsimp only [val]; rw [hblock_split hA, haA2, hAns_eq]; simp [markCountOfCard]
      have hvalA_ge0 : (0 : ℚ) ≤ val side A := by
        rw [hvalA_eq]; exact Finset.sum_nonneg fun x hx => hnonnegA x (hAns_eq.symm ▸ hx)
      have hvalB_ge0 : (0 : ℚ) ≤ val (!side) B := by
        have hBsing_le2 : (B ∩ td.singletons).card ≤ 2 := by
          have hsub : B ∩ td.singletons ⊆ B \ A := fun x hx => Finset.mem_sdiff.mpr
            ⟨(Finset.mem_inter.mp hx).1, fun hxA => hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩
          have hle := Finset.card_le_card hsub; have := Finset.card_sdiff_add_card_inter B A; omega
        dsimp only [val]; rw [hblock_split hB_side]
        by_cases haB2 : (B ∩ td.singletons).card = 2
        · rw [haB2]; simp only [markCountOfCard, Nat.reduceLeDiff, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
          have := Finset.sum_nonneg hnonnegB; linarith
        · have := hval_4_le1 hB_side hA_opp hBA4 (by omega)
          dsimp only [val] at this; rw [hblock_split hB_side] at this; linarith
      let tSet := (A ∩ B).filter (fun x => 2 < td.sTot x)
      by_cases ht2 : 2 ≤ tSet.card
      · -- `t ≥ 2`: at least 2 vertices of `A ∩ B` have `sTot ≥ 3` and `u = 2`, giving `val A ≥ 1` (and `val B ≥ 1` too)!
        have hvalA_ge1 : (1 : ℚ) ≤ val side A := by
          obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < tSet.card)
          have hc1 : (1 / 2 : ℚ) ≤ cFin x₁ side A := by
            rcases Finset.mem_filter.mp hx₁ with ⟨hx1AB, hx1s3⟩
            exact hcFin_half x₁ (td.sideBlocks_sub_X hA (Finset.mem_inter.mp hx1AB).1) (by omega) side A hA
              (Finset.mem_inter.mp hx1AB).1 (Or.inr (Or.inr ⟨hx1s3, by rw [huA_eq2 x₁ hx1AB]⟩))
          have hc2 : (1 / 2 : ℚ) ≤ cFin x₂ side A := by
            rcases Finset.mem_filter.mp hx₂ with ⟨hx2AB, hx2s3⟩
            exact hcFin_half x₂ (td.sideBlocks_sub_X hA (Finset.mem_inter.mp hx2AB).1) (by omega) side A hA
              (Finset.mem_inter.mp hx2AB).1 (Or.inr (Or.inr ⟨hx2s3, by rw [huA_eq2 x₂ hx2AB]⟩))
          have hsub : ({x₁, x₂} : Finset V) ⊆ A ∩ B := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (Finset.mem_filter.mp hx₁).1
            · exact (Finset.mem_filter.mp hx₂).1
          rw [hvalA_eq]
          calc (1 : ℚ) ≤ cFin x₁ side A + cFin x₂ side A := by linarith
            _ = ∑ w ∈ ({x₁, x₂} : Finset V), cFin w side A := (Finset.sum_pair (f := fun w => cFin w side A) hne12).symm
            _ ≤ ∑ w ∈ A ∩ B, cFin w side A := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegA w (hAns_eq.symm ▸ hw)
        have hvalB_ge1 : (1 : ℚ) ≤ val (!side) B := by
          by_cases haB1 : (B ∩ td.singletons).card ≤ 1
          · exact hval_4_le1 hB_side hA_opp hBA4 haB1
          · -- `a_B = 2`: symmetrically every `x ∈ A ∩ B` has `uCount x (!side) B = 2`!
            have haB2 : (B ∩ td.singletons).card = 2 := by
              have hsub : B ∩ td.singletons ⊆ B \ A := fun x hx => Finset.mem_sdiff.mpr
                ⟨(Finset.mem_inter.mp hx).1, fun hxA => hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩
              have hle := Finset.card_le_card hsub; have := Finset.card_sdiff_add_card_inter B A; omega
            have hBsing_eq : B ∩ td.singletons = B \ A := by
              refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxA =>
                hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩) ?_
              have := Finset.card_sdiff_add_card_inter B A; omega
            have hBns_eq : B \ td.singletons = B ∩ A := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · rintro ⟨hxB, hxns⟩; refine ⟨hxB, ?_⟩; by_contra hxnA
                exact hxns (Finset.mem_inter.mp (hBsing_eq ▸ Finset.mem_sdiff.mpr ⟨hxB, hxnA⟩)).2
              · rintro ⟨hxB, hxA⟩; exact ⟨hxB, hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
            have huB_eq2 : ∀ x ∈ B ∩ A, td.uCount x (!side) B = 2 := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxB, hxA⟩
              have hfeq : (cliqueEdges B).filter (fun e => x ∈ e ∧ e ∉ td.oppEdges (!side)) =
                  (B \ A).image (fun z => ({x, z} : Finset V)) := by
                ext e; simp only [Finset.mem_filter, Finset.mem_image, mem_cliqueEdges_iff]
                constructor
                · rintro ⟨⟨heB, he2⟩, hxe, hnotOpp⟩
                  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe, he2])
                  have hz_er : z ∈ e.erase x := by rw [hz]; simp
                  rcases Finset.mem_erase.mp hz_er with ⟨hzx, hze⟩
                  have he_pair : e = {x, z} := by
                    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro hw; by_cases hwx : w = x; exact Or.inl hwx
                      have : w ∈ e.erase x := Finset.mem_erase.mpr ⟨hwx, hw⟩
                      rw [hz, Finset.mem_singleton] at this; exact Or.inr this
                    · rintro (rfl | rfl); exact hxe; exact hze
                  have hznA : z ∉ A := fun hzA => hnotOpp (Finset.mem_biUnion.mpr ⟨A, hA_opp,
                    he_pair ▸ pair_mem_cliqueEdges_iff.mpr ⟨hxA, hzA, Ne.symm hzx⟩⟩)
                  exact ⟨z, Finset.mem_sdiff.mpr ⟨heB hze, hznA⟩, he_pair.symm⟩
                · rintro ⟨z, hz, rfl⟩
                  rcases Finset.mem_sdiff.mp hz with ⟨hzB, hznA⟩
                  have hxz : x ≠ z := fun h => hznA (h ▸ hxA)
                  refine ⟨⟨(pair_mem_cliqueEdges_iff.mpr ⟨hxB, hzB, hxz⟩ |> mem_cliqueEdges_iff.mp).1,
                    Finset.card_pair hxz⟩, by simp, ?_⟩
                  intro hopp
                  rcases Finset.mem_biUnion.mp hopp with ⟨A', hA'o, heA'⟩
                  have hzA' : z ∈ A' := (mem_cliqueEdges_iff.mp heA').1 (by simp : z ∈ ({x, z} : Finset V))
                  have hzS := (Finset.mem_inter.mp (hBsing_eq.symm ▸ hz)).2
                  have hc := (Finset.mem_filter.mp hzS).2
                  have h1 : 1 ≤ ((td.sideBlocks (!side)).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hzB⟩⟩
                  have h2 : 1 ≤ ((td.oppBlocks (!side)).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'o, hzA'⟩⟩
                  cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
              unfold uCount; rw [hfeq, Finset.card_image_of_injOn]
              · have := Finset.card_sdiff_add_card_inter B A; omega
              · intro z₁ h1 z₂ h2 heq
                have hxne1 : x ≠ z₁ := fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ hxA)
                have hmem : z₁ ∈ ({x, z₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.resolve_left (Ne.symm hxne1)
            obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < tSet.card)
            have hx1BA : x₁ ∈ B ∩ A := Finset.inter_comm A B ▸ (Finset.mem_filter.mp hx₁).1
            have hx2BA : x₂ ∈ B ∩ A := Finset.inter_comm A B ▸ (Finset.mem_filter.mp hx₂).1
            have hc1 : (1 / 2 : ℚ) ≤ cFin x₁ (!side) B :=
              hcFin_half x₁ (td.sideBlocks_sub_X hB_side (Finset.mem_inter.mp hx1BA).1) (by have := (Finset.mem_filter.mp hx₁).2; omega)
                (!side) B hB_side (Finset.mem_inter.mp hx1BA).1 (Or.inr (Or.inr ⟨(Finset.mem_filter.mp hx₁).2, by rw [huB_eq2 x₁ hx1BA]⟩))
            have hc2 : (1 / 2 : ℚ) ≤ cFin x₂ (!side) B :=
              hcFin_half x₂ (td.sideBlocks_sub_X hB_side (Finset.mem_inter.mp hx2BA).1) (by have := (Finset.mem_filter.mp hx₂).2; omega)
                (!side) B hB_side (Finset.mem_inter.mp hx2BA).1 (Or.inr (Or.inr ⟨(Finset.mem_filter.mp hx₂).2, by rw [huB_eq2 x₂ hx2BA]⟩))
            have hsub : ({x₁, x₂} : Finset V) ⊆ B ∩ A := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
            dsimp only [val]; rw [hblock_split hB_side, haB2, hBns_eq]
            simp only [markCountOfCard, Nat.reduceLeDiff, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
            have hsum : (1 : ℚ) ≤ ∑ w ∈ B ∩ A, cFin w (!side) B :=
              calc (1 : ℚ) ≤ cFin x₁ (!side) B + cFin x₂ (!side) B := by linarith
                _ = ∑ w ∈ ({x₁, x₂} : Finset V), cFin w (!side) B := (Finset.sum_pair (f := fun w => cFin w (!side) B) hne12).symm
                _ ≤ ∑ w ∈ B ∩ A, cFin w (!side) B := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegB w (hBns_eq.symm ▸ hw)
            linarith
        have hbon0 : (0 : ℚ) ≤ if (∀ x ∈ A ∩ B, td.sTot x = 2) ∧ 3 ≤ (A ∩ td.singletons).card + (B ∩ td.singletons).card then
            (if (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 then (2 : ℚ) else 1) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases ht0 : tSet.card = 0
        · -- `t = 0`: every `x ∈ A ∩ B` has `sTot x = 2`!
          have hcore2 : ∀ x ∈ A ∩ B, td.sTot x = 2 := by
            intro x hx
            have hge2 : 2 ≤ td.sTot x := by
              have h1 : 1 ≤ ((td.sideBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hx).1⟩⟩
              have h2 : 1 ≤ ((td.oppBlocks side).filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hx).2⟩⟩
              cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at h1 h2; unfold sTot s1 s2; omega)
            have hnotgt : ¬ (2 < td.sTot x) := fun hgt =>
              Finset.notMem_empty x ((Finset.card_eq_zero.mp ht0) ▸ Finset.mem_filter.mpr ⟨hx, hgt⟩)
            omega
          by_cases haB0 : (B ∩ td.singletons).card = 0
          · -- `a_B = 0`: both `y₁ ≠ y₂ ∈ B \ A` have NO matched edges into `A ∩ B`, so `u ≥ 4`, giving `val B ≥ 2`!
            have houtB2 : (B \ A).card = 2 := by have := Finset.card_sdiff_add_card_inter B A; omega
            obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp houtB2
            have hu4_out : ∀ y ∈ B \ A, 4 ≤ td.uCount y (!side) B := by
              intro y hy
              rcases Finset.mem_sdiff.mp hy with ⟨hyB, hynA⟩
              -- For every `x ∈ A ∩ B`, `{y, x}` is NOT in `oppEdges (!side)` (since `sTot x = 2` means `A` is the ONLY `oppBlocks (!side)` block containing `x`, and `y ∉ A`!)
              have hsub : (A ∩ B).image (fun x => ({y, x} : Finset V)) ⊆
                  (cliqueEdges B).filter (fun e => y ∈ e ∧ e ∉ td.oppEdges (!side)) := by
                intro e he
                rcases Finset.mem_image.mp he with ⟨x, hxAB, rfl⟩
                have hxA := (Finset.mem_inter.mp hxAB).1
                have hxB := (Finset.mem_inter.mp hxAB).2
                have hyx : y ≠ x := fun h => hynA (h ▸ hxA)
                refine Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hyB, hxB, hyx⟩, by simp, ?_⟩
                intro hopp
                rcases Finset.mem_biUnion.mp hopp with ⟨A', hA'o, heA'⟩
                have hxA' : x ∈ A' := (mem_cliqueEdges_iff.mp heA').1 (by simp : x ∈ ({y, x} : Finset V))
                have hyA' : y ∈ A' := (mem_cliqueEdges_iff.mp heA').1 (by simp : y ∈ ({y, x} : Finset V))
                have hA'neA : A' ≠ A := fun h => hynA (h ▸ hyA')
                have hs2 := hcore2 x hxAB
                have h2opp : 2 ≤ ((td.oppBlocks (!side)).filter (x ∈ ·)).card := by
                  have hsub2 : ({A', A} : Finset (Finset V)) ⊆ (td.oppBlocks (!side)).filter (x ∈ ·) := fun Q hQ => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
                    rcases hQ with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨hA'o, hxA'⟩
                    · exact Finset.mem_filter.mpr ⟨hA_opp, hxA⟩
                  exact (Finset.card_pair hA'neA).symm ▸ Finset.card_le_card hsub2
                have h1side : 1 ≤ ((td.sideBlocks (!side)).filter (x ∈ ·)).card :=
                  Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hxB⟩⟩
                cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h2opp h1side; unfold sTot s1 s2 at hs2; omega)
              have hinj : Set.InjOn (fun x => ({y, x} : Finset V)) ↑(A ∩ B) := fun x₁ h1 x₂ h2 heq => by
                have hyne1 : y ≠ x₁ := fun h => hynA (h ▸ (Finset.mem_inter.mp h1).1)
                have hmem : x₁ ∈ ({y, x₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.resolve_left (Ne.symm hyne1)
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_image_of_injOn hinj, h4] at hcard; exact hcard
            have hy1_mem : y₁ ∈ B \ A := hpair ▸ by simp
            have hy2_mem : y₂ ∈ B \ A := hpair ▸ by simp
            have hy1_ns : y₁ ∈ B \ td.singletons := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy1_mem).1, fun h => by
              have : 0 < (B ∩ td.singletons).card := Finset.card_pos.mpr ⟨y₁, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy1_mem).1, h⟩⟩
              omega⟩
            have hy2_ns : y₂ ∈ B \ td.singletons := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy2_mem).1, fun h => by
              have : 0 < (B ∩ td.singletons).card := Finset.card_pos.mpr ⟨y₂, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy2_mem).1, h⟩⟩
              omega⟩
            have hc1 := hcFin_u4 y₁ (td.sideBlocks_sub_X hB_side (Finset.mem_sdiff.mp hy1_mem).1) (hns_s2 hB_side y₁ hy1_ns)
              (!side) B hB_side (Finset.mem_sdiff.mp hy1_mem).1 (hu4_out y₁ hy1_mem)
            have hc2 := hcFin_u4 y₂ (td.sideBlocks_sub_X hB_side (Finset.mem_sdiff.mp hy2_mem).1) (hns_s2 hB_side y₂ hy2_ns)
              (!side) B hB_side (Finset.mem_sdiff.mp hy2_mem).1 (hu4_out y₂ hy2_mem)
            have hvalB_ge2 : (2 : ℚ) ≤ val (!side) B := by
              dsimp only [val]; rw [hblock_split hB_side, haB0]
              simp only [markCountOfCard, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero, add_zero]
              have hsub : ({y₁, y₂} : Finset V) ⊆ B \ td.singletons := fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
              calc (2 : ℚ) ≤ cFin y₁ (!side) B + cFin y₂ (!side) B := by linarith
                _ = ∑ w ∈ ({y₁, y₂} : Finset V), cFin w (!side) B := (Finset.sum_pair (f := fun w => cFin w (!side) B) hne12).symm
                _ ≤ ∑ w ∈ B \ td.singletons, cFin w (!side) B := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegB w hw
            have hbon0 : (0 : ℚ) ≤ if (∀ x ∈ A ∩ B, td.sTot x = 2) ∧ 3 ≤ (A ∩ td.singletons).card + (B ∩ td.singletons).card then
                (if (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 then (2 : ℚ) else 1) else 0 := by split_ifs <;> norm_num
            linarith
          · -- `a_B ∈ {1, 2}`: exceptional pair!
            have haB_le2 : (B ∩ td.singletons).card ≤ 2 := by
              have hsub : B ∩ td.singletons ⊆ B \ A := fun x hx => Finset.mem_sdiff.mpr
                ⟨(Finset.mem_inter.mp hx).1, fun hxA => hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩
              have hle := Finset.card_le_card hsub; have := Finset.card_sdiff_add_card_inter B A; omega
            have hexc_cond : (∀ x ∈ A ∩ B, td.sTot x = 2) ∧ 3 ≤ (A ∩ td.singletons).card + (B ∩ td.singletons).card :=
              ⟨hcore2, by omega⟩
            simp only [eq_true hexc_cond, ↓reduceIte]
            by_cases haB2 : (B ∩ td.singletons).card = 2
            · have h4s : (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 := by omega
              simp only [h4s, ↓reduceIte]; linarith
            · have haB1 : (B ∩ td.singletons).card = 1 := by omega
              have hn4s : ¬ (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 := by omega
              simp only [hn4s, ↓reduceIte]
              have hB1 := hval_4_le1 hB_side hA_opp hBA4 (by omega)
              linarith
        · -- `t = 1`: unique `v ∈ A ∩ B` with `sTot v ≥ 3`, and the other 3 vertices of `A ∩ B` have `sTot = 2`!
          have ht1 : tSet.card = 1 := by omega
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp ht1
          have hv_mem : v ∈ tSet := by rw [hv]; simp
          rcases Finset.mem_filter.mp hv_mem with ⟨hvAB, hvs3⟩
          have hvA := (Finset.mem_inter.mp hvAB).1
          have hvB := (Finset.mem_inter.mp hvAB).2
          have huvA2 : td.uCount v side A = 2 := huA_eq2 v hvAB
          have hvalA_ge_cv : cFin v side A ≤ val side A := by
            rw [hvalA_eq]; exact Finset.single_le_sum (fun x hx => hnonnegA x (hAns_eq.symm ▸ hx)) hvAB
          have hbon0 : (0 : ℚ) ≤ if (∀ x ∈ A ∩ B, td.sTot x = 2) ∧ 3 ≤ (A ∩ td.singletons).card + (B ∩ td.singletons).card then
              (if (A ∩ td.singletons).card + (B ∩ td.singletons).card = 4 then (2 : ℚ) else 1) else 0 := by split_ifs <;> norm_num
          -- Helper: if `1 ≤ cFin v side A`, then either `a_B ≤ 1` (`val B ≥ 1`, done!) or `a_B = 2` (`u(v, B) = 2` too, so `1 ≤ cFin v (!side) B` too!)!
          -- Check when `cFin v side A < 1` (knowing `u(v, A) = 2` and `sTot v ≥ 3` and `s1 v ≥ 1, s2 v ≥ 1`)!
          have hs1_pos : 1 ≤ td.s1 v := by
            cases side
            · exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hvB⟩⟩
            · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hvA⟩⟩
          have hs2_pos : 1 ≤ td.s2 v := by
            cases side
            · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hvA⟩⟩
            · exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hvB⟩⟩
          by_cases hcv1 : (1 : ℚ) ≤ cFin v side A
          · by_cases haB1 : (B ∩ td.singletons).card ≤ 1
            · have hB1 := hval_4_le1 hB_side hA_opp hBA4 haB1; linarith
            · -- `a_B = 2` as well! Then `u(v, B) = 2`, so `1 ≤ cFin v (!side) B` too!
              have haB2 : (B ∩ td.singletons).card = 2 := by
                have hsub : B ∩ td.singletons ⊆ B \ A := fun x hx => Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_inter.mp hx).1, fun hxA => hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩
                have hle := Finset.card_le_card hsub; have := Finset.card_sdiff_add_card_inter B A; omega
              have hBsing_eq : B ∩ td.singletons = B \ A := by
                refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxA =>
                  hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩) ?_
                have := Finset.card_sdiff_add_card_inter B A; omega
              have hBns_eq : B \ td.singletons = B ∩ A := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
                constructor
                · rintro ⟨hxB, hxns⟩; refine ⟨hxB, ?_⟩; by_contra hxnA
                  exact hxns (Finset.mem_inter.mp (hBsing_eq ▸ Finset.mem_sdiff.mpr ⟨hxB, hxnA⟩)).2
                · rintro ⟨hxB, hxA⟩; exact ⟨hxB, hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
              have huvB2 : td.uCount v (!side) B = 2 := by
                have hfeq : (cliqueEdges B).filter (fun e => v ∈ e ∧ e ∉ td.oppEdges (!side)) =
                    (B \ A).image (fun z => ({v, z} : Finset V)) := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_image, mem_cliqueEdges_iff]
                  constructor
                  · rintro ⟨⟨heB, he2⟩, hve, hnotOpp⟩
                    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hve, he2])
                    have hz_er : z ∈ e.erase v := by rw [hz]; simp
                    rcases Finset.mem_erase.mp hz_er with ⟨hzv, hze⟩
                    have he_pair : e = {v, z} := by
                      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · intro hw; by_cases hwv : w = v; exact Or.inl hwv
                        have : w ∈ e.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
                        rw [hz, Finset.mem_singleton] at this; exact Or.inr this
                      · rintro (rfl | rfl); exact hve; exact hze
                    have hznA : z ∉ A := fun hzA => hnotOpp (Finset.mem_biUnion.mpr ⟨A, hA_opp,
                      he_pair ▸ pair_mem_cliqueEdges_iff.mpr ⟨hvA, hzA, Ne.symm hzv⟩⟩)
                    exact ⟨z, Finset.mem_sdiff.mpr ⟨heB hze, hznA⟩, he_pair.symm⟩
                  · rintro ⟨z, hz, rfl⟩
                    rcases Finset.mem_sdiff.mp hz with ⟨hzB, hznA⟩
                    have hvz : v ≠ z := fun h => hznA (h ▸ hvA)
                    refine ⟨⟨(pair_mem_cliqueEdges_iff.mpr ⟨hvB, hzB, hvz⟩ |> mem_cliqueEdges_iff.mp).1,
                      Finset.card_pair hvz⟩, by simp, ?_⟩
                    intro hopp
                    rcases Finset.mem_biUnion.mp hopp with ⟨A', hA'o, heA'⟩
                    have hzA' : z ∈ A' := (mem_cliqueEdges_iff.mp heA').1 (by simp : z ∈ ({v, z} : Finset V))
                    have hzS := (Finset.mem_inter.mp (hBsing_eq.symm ▸ hz)).2
                    have hc := (Finset.mem_filter.mp hzS).2
                    have h1 : 1 ≤ ((td.sideBlocks (!side)).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hzB⟩⟩
                    have h2 : 1 ≤ ((td.oppBlocks (!side)).filter (z ∈ ·)).card := Finset.card_pos.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'o, hzA'⟩⟩
                    cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
                unfold uCount; rw [hfeq, Finset.card_image_of_injOn]
                · have := Finset.card_sdiff_add_card_inter B A; omega
                · intro z₁ h1 z₂ h2 heq
                  have hvne1 : v ≠ z₁ := fun h => (Finset.mem_sdiff.mp h1).2 (h ▸ hvA)
                  have hmem : z₁ ∈ ({v, z₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  exact hmem.resolve_left (Ne.symm hvne1)
              have hcvB1 : (1 : ℚ) ≤ cFin v (!side) B := by
                by_cases hunb : td.s1 v ≠ td.s2 v ∧ 2 ≤ td.sTot v
                · dsimp only [cFin]
                  have hm_ge2 : td.sTot v = 3 → 2 ≤ minU v := by
                    intro hs3
                    dsimp only [minU]; unfold sTot at hs3
                    by_cases h21 : td.s1 v = 2
                    · simp only [h21, ↓reduceIte]
                      have : v ∈ B ∨ v ∈ A := Or.inl hvB
                      cases side
                      · exact huvA2 ▸ Finset.single_le_sum (f := fun Q => td.uCount v false Q) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hA, hvA⟩)
                      · exact huvB2 ▸ Finset.single_le_sum (f := fun Q => td.uCount v false Q) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB_side, hvB⟩)
                    · simp only [h21, ↓reduceIte]
                      cases side
                      · exact huvB2 ▸ Finset.single_le_sum (f := fun Q => td.uCount v true Q) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB_side, hvB⟩)
                      · exact huvA2 ▸ Finset.single_le_sum (f := fun Q => td.uCount v true Q) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hA, hvA⟩)
                  have hne2 : td.sTot v ≠ 2 := by omega
                  simp only [eq_true hunb, eq_false hne2, ↓reduceIte]
                  by_cases hs3 : td.sTot v = 3
                  · have hm2 := hm_ge2 hs3
                    have hne0 : minU v ≠ 0 := by omega
                    have hne1 : minU v ≠ 1 := by omega
                    by_cases h30 : td.s1 v = 0 ∨ td.s2 v = 0
                    · simp [hs3, h30]; norm_num
                    · simp [hs3, h30, hne0, hne1, huvB2]
                  · simp [hs3, huvB2]
                · dsimp only [cFin]; split_ifs; dsimp only [cInit]
                  have hs4 : (4 : ℚ) ≤ (td.sTot v : ℚ) := by exact_mod_cast (by unfold sTot at *; omega : 4 ≤ td.sTot v)
                  have hdiv : 4 / (td.sTot v : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs4
                  rw [huvB2]; norm_num; linarith
              have hvalB_ge1 : (1 : ℚ) ≤ val (!side) B := by
                dsimp only [val]; rw [hblock_split hB_side, haB2, hBns_eq]
                simp only [markCountOfCard, Nat.reduceLeDiff, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
                have := Finset.single_le_sum (f := fun x => cFin x (!side) B)
                  (fun x hx => hnonnegB x (hBns_eq.symm ▸ hx)) (Finset.mem_inter.mpr ⟨hvB, hvA⟩)
                linarith
              linarith
          · -- `cFin v side A < 1` with `u(v, A) = 2` and `sTot v ≥ 3`!
            -- This forces `sTot v = 3`, `A` on majority side, `B` unique minority block, and `minU v = u(v, B) ≤ 1`!
            have hforced : td.sTot v = 3 ∧ ((td.sideBlocks side).filter (v ∈ ·)).card = 2 ∧
                ((td.oppBlocks side).filter (v ∈ ·)).card = 1 ∧ td.uCount v (!side) B = minU v ∧
                minU v ≤ 1 := by
              by_cases hs4 : 4 ≤ td.sTot v
              · exfalso; apply hcv1
                by_cases hunb : td.s1 v ≠ td.s2 v ∧ 2 ≤ td.sTot v
                · dsimp only [cFin]
                  have hne2 : td.sTot v ≠ 2 := by omega
                  have hne3 : td.sTot v ≠ 3 := by omega
                  simp only [eq_true hunb, eq_false hne2, eq_false hne3, huvA2, ↓reduceIte]; norm_num
                · dsimp only [cFin]; split_ifs; dsimp only [cInit]
                  have hs4q : (4 : ℚ) ≤ (td.sTot v : ℚ) := by exact_mod_cast hs4
                  have hdiv : 4 / (td.sTot v : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs4q
                  rw [huvA2]; norm_num; linarith
              · have hs3 : td.sTot v = 3 := by omega
                have hunb : td.s1 v ≠ td.s2 v ∧ 2 ≤ td.sTot v := by unfold sTot at hs3; omega
                have hnot30 : ¬ (td.s1 v = 0 ∨ td.s2 v = 0) := by omega
                -- Show `A` is on majority side (if `A` were on minority side, `minU v = u(v, A) = 2`, giving `cFin v side A = 1`!)
                have hmaj : ((td.sideBlocks side).filter (v ∈ ·)).card = 2 := by
                  by_contra hnmaj
                  have hs3_sum : td.s1 v + td.s2 v = 3 := hs3
                  have hminA : ((td.sideBlocks side).filter (v ∈ ·)).card = 1 := by
                    cases side
                    · change td.s2 v = 1; change td.s2 v ≠ 2 at hnmaj; omega
                    · change td.s1 v = 1; change td.s1 v ≠ 2 at hnmaj; omega
                  have hm2 : minU v = 2 := by
                    have hsing_f : (td.sideBlocks side).filter (v ∈ ·) = {A} := by
                      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hminA
                      have : A ∈ ({Q} : Finset (Finset V)) := hQ ▸ Finset.mem_filter.mpr ⟨hA, hvA⟩
                      rw [Finset.mem_singleton] at this; subst this; exact hQ
                    cases side
                    · have h21 : td.s1 v = 2 := by change td.s2 v = 1 at hminA; omega
                      dsimp only [minU]; simp only [h21, ↓reduceIte]; change ∑ Q ∈ (td.sideBlocks false).filter (v ∈ ·), td.uCount v false Q = 2
                      rw [hsing_f, Finset.sum_singleton, huvA2]
                    · have h12 : td.s1 v ≠ 2 := by change td.s1 v = 1 at hminA; omega
                      dsimp only [minU]; simp only [h12, ↓reduceIte]; change ∑ Q ∈ (td.sideBlocks true).filter (v ∈ ·), td.uCount v true Q = 2
                      rw [hsing_f, Finset.sum_singleton, huvA2]
                  apply hcv1; dsimp only [cFin]
                  simp only [eq_true hunb, ↓reduceIte]
                  simp only [hs3, eq_false hnot30, hm2, huvA2, ↓reduceIte, Nat.reduceEqDiff]; norm_num
                have hopp1 : ((td.oppBlocks side).filter (v ∈ ·)).card = 1 := by
                  cases side <;> (simp only [sideBlocks, oppBlocks, Bool.false_eq_true, ↓reduceIte] at hmaj ⊢; unfold sTot s1 s2 at hs3; omega)
                have hBonly : (td.oppBlocks side).filter (v ∈ ·) = {B} := by
                  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hopp1
                  have : B ∈ ({Q} : Finset (Finset V)) := hQ ▸ Finset.mem_filter.mpr ⟨hB, hvB⟩
                  rw [Finset.mem_singleton] at this; subst this; exact hQ
                have hminEq : td.uCount v (!side) B = minU v := by
                  cases side
                  · have h12 : td.s1 v ≠ 2 := by change td.s1 v = 1 at hopp1; omega
                    dsimp only [minU]; simp only [h12, ↓reduceIte]
                    change td.uCount v true B = ∑ Q ∈ (td.oppBlocks false).filter (v ∈ ·), td.uCount v true Q
                    rw [hBonly, Finset.sum_singleton]
                  · have h21 : td.s1 v = 2 := hmaj
                    dsimp only [minU]; simp only [h21, ↓reduceIte]
                    change td.uCount v false B = ∑ Q ∈ (td.oppBlocks true).filter (v ∈ ·), td.uCount v false Q
                    rw [hBonly, Finset.sum_singleton]
                have hm_le1 : minU v ≤ 1 := by
                  by_contra hge2; apply hcv1; dsimp only [cFin]
                  have hne0 : minU v ≠ 0 := by omega
                  have hne1 : minU v ≠ 1 := by omega
                  simp only [eq_true hunb, ↓reduceIte]
                  simp only [hs3, eq_false hnot30, eq_false hne0, eq_false hne1, huvA2, ↓reduceIte, Nat.reduceEqDiff]; norm_num
                exact ⟨hs3, hmaj, hopp1, hminEq, hm_le1⟩
            rcases hforced with ⟨hs3, hmaj, hopp1, hminEq, hm_le1⟩
            have hcvA_half : (1 / 2 : ℚ) ≤ cFin v side A :=
              hcFin_half v (td.sideBlocks_sub_X hA hvA) (by omega) side A hA hvA (Or.inr (Or.inr ⟨by omega, by omega⟩))
            -- There is a second block `A' ≠ A` in `sideBlocks side` containing `v`!
            obtain ⟨A', hA'f, hA'neA⟩ := Finset.exists_mem_ne (by omega : 1 < ((td.sideBlocks side).filter (v ∈ ·)).card) A
            rcases Finset.mem_filter.mp hA'f with ⟨hA'side, hvA'⟩
            have hA'opp : A' ∈ td.oppBlocks (!side) := by cases side <;> simpa [sideBlocks, oppBlocks] using hA'side
            -- `A'` cannot contain any other vertex of `A ∩ B` (edge-disjoint from `A`!), so `B ∩ A' ⊆ {v} ∪ (B \ A)`!
            have hBA'_disj : ∀ x ∈ A ∩ B, x ≠ v → x ∉ A' := fun x hx hxv hxA' =>
              Finset.disjoint_left.mp (td.sideBlocks_edge_disj hA'side hA hA'neA)
                (pair_mem_cliqueEdges_iff.mpr ⟨hvA', hxA', hxv.symm⟩)
                (pair_mem_cliqueEdges_iff.mpr ⟨hvA, (Finset.mem_inter.mp hx).1, hxv.symm⟩)
            -- Count matched edges of `B` at `v`: `5 - minU v = (|B ∩ A| - 1) + (|B ∩ A'| - 1) = 3 + (|B ∩ A'| - 1)`!
            have hBA'_card : (B ∩ A').card = 3 - minU v := by
              have hmB := td.matched_deg_eq_sum hB_side hvB
              have hpair_opp : (td.oppBlocks (!side)).filter (v ∈ ·) = {A, A'} := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hneither; push Not at hneither
                  have hsub : ({Q, A, A'} : Finset (Finset V)) ⊆ (td.oppBlocks (!side)).filter (v ∈ ·) := fun R hR => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
                    rcases hR with rfl | rfl | rfl
                    · exact hQ
                    · exact Finset.mem_filter.mpr ⟨hA_opp, hvA⟩
                    · exact Finset.mem_filter.mpr ⟨hA'opp, hvA'⟩
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp [hneither.1, hneither.2]), Finset.card_pair hA'neA.symm] at hle
                  have h2 : ((td.oppBlocks (!side)).filter (v ∈ ·)).card = 2 := by
                    cases side <;> simpa [sideBlocks, oppBlocks] using hmaj
                  omega
                · rw [Finset.card_pair hA'neA.symm]
                  have h2 : ((td.oppBlocks (!side)).filter (v ∈ ·)).card = 2 := by
                    cases side <;> simpa [sideBlocks, oppBlocks] using hmaj
                  omega
              have hle_tot : (td.oppBlocks (!side)).filter (fun Q => v ∈ Q ∧ 2 ≤ (B ∩ Q).card) ⊆ {A, A'} := fun Q hQ =>
                hpair_opp ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2.1⟩
              have hsum_eq : ∑ Q ∈ (td.oppBlocks (!side)).filter (fun Q => v ∈ Q ∧ 2 ≤ (B ∩ Q).card), ((B ∩ Q).card - 1) =
                  ((B ∩ A).card - 1) + ((B ∩ A').card - 1) := by
                rw [← Finset.sum_pair (f := fun Q => (B ∩ Q).card - 1) hA'neA.symm]
                refine Finset.sum_subset hle_tot fun Q hQ hnot => ?_
                simp only [Finset.mem_filter, not_and] at hnot
                have hQf := Finset.mem_filter.mp (hpair_opp.symm ▸ hQ)
                have hlt2 : (B ∩ Q).card < 2 := by
                  by_contra hge2; exact hnot hQf.1 hQf.2 (by omega)
                omega
              rw [hsum_eq, hBA4, hminEq, hd5] at hmB
              have h1v : 1 ≤ (B ∩ A').card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvB, hvA'⟩⟩
              omega
            -- Every vertex in `(B ∩ A').erase v` lies in `B \ A` AND is a nonsingleton (in both `B` and `A'`)!
            have hBA'_out : (B ∩ A').erase v ⊆ (B \ A) \ td.singletons := by
              intro w hw
              rcases Finset.mem_erase.mp hw with ⟨hwv, hwBA'⟩
              rcases Finset.mem_inter.mp hwBA' with ⟨hwB, hwA'⟩
              have hwnA : w ∉ A := fun hwA => hBA'_disj w (Finset.mem_inter.mpr ⟨hwA, hwB⟩) hwv hwA'
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwB, hwnA⟩, fun hwS => ?_⟩
              have hc := (Finset.mem_filter.mp hwS).2
              have h1 : 1 ≤ ((td.sideBlocks (!side)).filter (w ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hwB⟩⟩
              have h2 : 1 ≤ ((td.oppBlocks (!side)).filter (w ∈ ·)).card := Finset.card_pos.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'opp, hwA'⟩⟩
              cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
            have hBA'_er_card : ((B ∩ A').erase v).card = 2 - minU v := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hvB, hvA'⟩), hBA'_card]; omega
            have houtB2 : (B \ A).card = 2 := by have := Finset.card_sdiff_add_card_inter B A; omega
            have hvB_ns : v ∈ B \ td.singletons := Finset.mem_sdiff.mpr ⟨hvB, hnoCoreSing v hvAB⟩
            by_cases hm0 : minU v = 0
            · -- `m0 = 0`: `(B ∩ A').erase v = B \ A` (2 nonsingletons `y₁ ≠ y₂`, so `a_B = 0`!),
              -- and `v, y₁, y₂` EACH get `≥ 1/2` on `B`, giving `val B ≥ 3/2`, hence `val A + val B ≥ 2`!
              have hBns_out : ((B \ A) \ td.singletons).card = 2 := by
                have hle := Finset.card_le_card hBA'_out
                have hle2 : ((B \ A) \ td.singletons).card ≤ (B \ A).card := Finset.card_le_card Finset.sdiff_subset
                omega
              have haB0 : (B ∩ td.singletons).card = 0 := by
                have hsub : B ∩ td.singletons ⊆ (B \ A) ∩ td.singletons := fun x hx =>
                  Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxA =>
                    hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩,
                    (Finset.mem_inter.mp hx).2⟩
                have hsp := Finset.card_sdiff_add_card_inter (B \ A) td.singletons
                have := Finset.card_le_card hsub; omega
              obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp hBns_out
              have hy1 : y₁ ∈ (B \ A) \ td.singletons := hpair ▸ by simp
              have hy2 : y₂ ∈ (B \ A) \ td.singletons := hpair ▸ by simp
              have hvy1 : v ≠ y₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).2 (h ▸ hvA)
              have hvy2 : v ≠ y₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy2).1).2 (h ▸ hvA)
              have hcvB : (1 / 2 : ℚ) ≤ cFin v (!side) B := by
                have hunb : td.s1 v ≠ td.s2 v ∧ 2 ≤ td.sTot v := by unfold sTot at hs3; omega
                dsimp only [cFin]; simp only [eq_true hunb, ↓reduceIte]; split_ifs <;> norm_num
              have hcy1 : (1 / 2 : ℚ) ≤ cFin y₁ (!side) B := by
                rcases Finset.mem_sdiff.mp hy1 with ⟨hy1o, hy1ns⟩
                rcases Finset.mem_sdiff.mp hy1o with ⟨hy1B, hy1nA⟩
                exact hcFin_half y₁ (td.sideBlocks_sub_X hB_side hy1B) (hns_s2 hB_side y₁ (Finset.mem_sdiff.mpr ⟨hy1B, hy1ns⟩))
                  (!side) B hB_side hy1B (Or.inl (hBA4 ▸ td.inter_le_hCount_add_uCount hB_side hA_opp hy1B hy1nA))
              have hcy2 : (1 / 2 : ℚ) ≤ cFin y₂ (!side) B := by
                rcases Finset.mem_sdiff.mp hy2 with ⟨hy2o, hy2ns⟩
                rcases Finset.mem_sdiff.mp hy2o with ⟨hy2B, hy2nA⟩
                exact hcFin_half y₂ (td.sideBlocks_sub_X hB_side hy2B) (hns_s2 hB_side y₂ (Finset.mem_sdiff.mpr ⟨hy2B, hy2ns⟩))
                  (!side) B hB_side hy2B (Or.inl (hBA4 ▸ td.inter_le_hCount_add_uCount hB_side hA_opp hy2B hy2nA))
              have hsub : ({v, y₁, y₂} : Finset V) ⊆ B \ td.singletons := fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact hvB_ns
                · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).1, (Finset.mem_sdiff.mp hy1).2⟩
                · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy2).1).1, (Finset.mem_sdiff.mp hy2).2⟩
              have hvalB_32 : (3 / 2 : ℚ) ≤ val (!side) B := by
                dsimp only [val]; rw [hblock_split hB_side, haB0]
                simp only [markCountOfCard, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero, add_zero]
                have h3eq : (∑ w ∈ ({v, y₁, y₂} : Finset V), cFin w (!side) B) =
                    cFin v (!side) B + cFin y₁ (!side) B + cFin y₂ (!side) B := by
                  rw [Finset.sum_insert (by simp [hvy1, hvy2]), Finset.sum_pair (f := fun w => cFin w (!side) B) hne12]; ring
                calc (3 / 2 : ℚ) ≤ cFin v (!side) B + cFin y₁ (!side) B + cFin y₂ (!side) B := by linarith
                  _ = ∑ w ∈ ({v, y₁, y₂} : Finset V), cFin w (!side) B := h3eq.symm
                  _ ≤ ∑ w ∈ B \ td.singletons, cFin w (!side) B := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegB w hw
              linarith
            · -- `m0 = 1`: `v` is the MINORITY incidence of `B` with `minU v = 1`, so `cFin v (!side) B = 1`!
              have hm1 : minU v = 1 := by omega
              have hcvB1 : cFin v (!side) B = 1 := by
                have hunb : td.s1 v ≠ td.s2 v ∧ 2 ≤ td.sTot v := by unfold sTot at hs3; omega
                have hnot30 : ¬ (td.s1 v = 0 ∨ td.s2 v = 0) := by omega
                dsimp only [cFin]
                simp only [eq_true hunb, ↓reduceIte]
                simp only [hs3, eq_false hnot30, hm1, ↓reduceIte, Nat.reduceEqDiff]
                cases side
                · have h1 : td.s1 v = 1 := hopp1; simp [h1]
                · have h2 : td.s2 v = 1 := hopp1; simp [h2]
              -- And `a_B ≤ 1` (since `(B ∩ A').erase v` has size 1 inside `(B \ A) \ singletons`)!
              have haB_le1 : (B ∩ td.singletons).card ≤ 1 := by
                have hsub : B ∩ td.singletons ⊆ (B \ A) ∩ td.singletons := fun x hx =>
                  Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hxA =>
                    hnoCoreSing x (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩,
                    (Finset.mem_inter.mp hx).2⟩
                have hsp := Finset.card_sdiff_add_card_inter (B \ A) td.singletons
                have hle1 : 1 ≤ ((B \ A) \ td.singletons).card := by
                  have := Finset.card_le_card hBA'_out; omega
                have := Finset.card_le_card hsub; omega
              by_cases haB0 : (B ∩ td.singletons).card = 0
              · -- `a_B = 0`: `v` gives `1`, and `y ∈ B \ A` gives `≥ 1/2`, total `≥ 3/2`!
                obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((B ∩ A').erase v).card)
                have hy_out := hBA'_out hy
                rcases Finset.mem_sdiff.mp hy_out with ⟨hyBA, hyns⟩
                rcases Finset.mem_sdiff.mp hyBA with ⟨hyB, hynA⟩
                have hvy : v ≠ y := fun h => hynA (h ▸ hvA)
                have hcy : (1 / 2 : ℚ) ≤ cFin y (!side) B :=
                  hcFin_half y (td.sideBlocks_sub_X hB_side hyB) (hns_s2 hB_side y (Finset.mem_sdiff.mpr ⟨hyB, hyns⟩))
                    (!side) B hB_side hyB (Or.inl (hBA4 ▸ td.inter_le_hCount_add_uCount hB_side hA_opp hyB hynA))
                have hsub : ({v, y} : Finset V) ⊆ B \ td.singletons := fun w hw => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact hvB_ns
                  · exact Finset.mem_sdiff.mpr ⟨hyB, hyns⟩
                have hvalB_32 : (3 / 2 : ℚ) ≤ val (!side) B := by
                  dsimp only [val]; rw [hblock_split hB_side, haB0]
                  simp only [markCountOfCard, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero, add_zero]
                  calc (3 / 2 : ℚ) ≤ cFin v (!side) B + cFin y (!side) B := by linarith
                    _ = ∑ w ∈ ({v, y} : Finset V), cFin w (!side) B := (Finset.sum_pair (f := fun w => cFin w (!side) B) hvy).symm
                    _ ≤ ∑ w ∈ B \ td.singletons, cFin w (!side) B := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegB w hw
                linarith
              · -- `a_B = 1`: `y ∈ (B ∩ A').erase v` has NO matched edges into `(A ∩ B).erase v` (those 3 have `sTot = 2`)
                -- AND no matched edge to the singleton `zs ∈ B \ A`, so `u(y, B) ≥ 4 ⇒ cFin y ≥ 1`!
                have haB1 : (B ∩ td.singletons).card = 1 := by omega
                obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((B ∩ A').erase v).card)
                have hy_out := hBA'_out hy
                rcases Finset.mem_sdiff.mp hy_out with ⟨hyBA, hyns⟩
                rcases Finset.mem_sdiff.mp hyBA with ⟨hyB, hynA⟩
                obtain ⟨zs, hzs⟩ := Finset.card_eq_one.mp haB1
                have hzs_mem : zs ∈ B ∩ td.singletons := by rw [hzs]; simp
                have hzsB := (Finset.mem_inter.mp hzs_mem).1
                have hzsS := (Finset.mem_inter.mp hzs_mem).2
                have hyzs : y ≠ zs := fun h => hyns (h ▸ hzsS)
                have hvy : v ≠ y := fun h => hynA (h ▸ hvA)
                have huy4 : 4 ≤ td.uCount y (!side) B := by
                  -- The 4 vertices `insert zs ((A ∩ B).erase v)` all give unmatched edges `{y, w}`!
                  let W := insert zs ((A ∩ B).erase v)
                  have hzsNotCore : zs ∉ (A ∩ B).erase v := fun h =>
                    hnoCoreSing zs (Finset.mem_of_mem_erase h) hzsS
                  have hW4 : W.card = 4 := by
                    rw [Finset.card_insert_of_notMem hzsNotCore, Finset.card_erase_of_mem hvAB, h4]
                  have hsub : W.image (fun w => ({y, w} : Finset V)) ⊆
                      (cliqueEdges B).filter (fun e => y ∈ e ∧ e ∉ td.oppEdges (!side)) := by
                    intro e he
                    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
                    rcases Finset.mem_insert.mp hw with hEq | hw_er
                    · rw [hEq]
                      refine Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hyB, hzsB, hyzs⟩, by simp, ?_⟩
                      intro hopp; rcases Finset.mem_biUnion.mp hopp with ⟨Q, hQo, heQ⟩
                      have hzsQ : zs ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp : zs ∈ ({y, zs} : Finset V))
                      have hc := (Finset.mem_filter.mp hzsS).2
                      have h1 : 1 ≤ ((td.sideBlocks (!side)).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hzsB⟩⟩
                      have h2 : 1 ≤ ((td.oppBlocks (!side)).filter (zs ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQo, hzsQ⟩⟩
                      cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega)
                    · rcases Finset.mem_erase.mp hw_er with ⟨hwv, hwAB⟩
                      have hwA := (Finset.mem_inter.mp hwAB).1
                      have hwB := (Finset.mem_inter.mp hwAB).2
                      have hyw : y ≠ w := fun h => hynA (h ▸ hwA)
                      refine Finset.mem_filter.mpr ⟨pair_mem_cliqueEdges_iff.mpr ⟨hyB, hwB, hyw⟩, by simp, ?_⟩
                      intro hopp; rcases Finset.mem_biUnion.mp hopp with ⟨Q, hQo, heQ⟩
                      have hwQ : w ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp : w ∈ ({y, w} : Finset V))
                      have hyQ : y ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp : y ∈ ({y, w} : Finset V))
                      have hQneA : Q ≠ A := fun h => hynA (h ▸ hyQ)
                      -- Since `w ∈ A ∩ B` and `w ≠ v`, `w ∉ tSet`, so `sTot w ≤ 2`!
                      have hws2 : td.sTot w ≤ 2 := by
                        by_contra hgt2
                        have : w ∈ tSet := Finset.mem_filter.mpr ⟨hwAB, by omega⟩
                        rw [hv, Finset.mem_singleton] at this; exact hwv this
                      have h2opp : 2 ≤ ((td.oppBlocks (!side)).filter (w ∈ ·)).card := by
                        have hsub2 : ({Q, A} : Finset (Finset V)) ⊆ (td.oppBlocks (!side)).filter (w ∈ ·) := fun R hR => by
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
                          rcases hR with rfl | rfl
                          · exact Finset.mem_filter.mpr ⟨hQo, hwQ⟩
                          · exact Finset.mem_filter.mpr ⟨hA_opp, hwA⟩
                        exact (Finset.card_pair hQneA).symm ▸ Finset.card_le_card hsub2
                      have h1side : 1 ≤ ((td.sideBlocks (!side)).filter (w ∈ ·)).card :=
                        Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_side, hwB⟩⟩
                      cases side <;> (simp only [sideBlocks, oppBlocks, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h2opp h1side; unfold sTot s1 s2 at hws2; omega)
                  have hinj : Set.InjOn (fun w => ({y, w} : Finset V)) ↑W := fun w₁ h1 w₂ h2 heq => by
                    have hyne1 : y ≠ w₁ := by
                      rcases Finset.mem_insert.mp h1 with rfl | h1'
                      · exact hyzs
                      · exact fun h => hynA (h ▸ (Finset.mem_inter.mp (Finset.mem_of_mem_erase h1')).1)
                    have hmem : w₁ ∈ ({y, w₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                    exact hmem.resolve_left (Ne.symm hyne1)
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injOn hinj, hW4] at hc; exact hc
                have hcy1 := hcFin_u4 y (td.sideBlocks_sub_X hB_side hyB) (hns_s2 hB_side y (Finset.mem_sdiff.mpr ⟨hyB, hyns⟩))
                  (!side) B hB_side hyB huy4
                have hsub : ({v, y} : Finset V) ⊆ B \ td.singletons := fun w hw => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact hvB_ns
                  · exact Finset.mem_sdiff.mpr ⟨hyB, hyns⟩
                have hvalB_32 : (3 / 2 : ℚ) ≤ val (!side) B := by
                  dsimp only [val]; rw [hblock_split hB_side, haB1]
                  simp only [markCountOfCard, le_refl, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_sub]
                  have hsum2 : (2 : ℚ) ≤ ∑ w ∈ B \ td.singletons, cFin w (!side) B :=
                    calc (2 : ℚ) ≤ cFin v (!side) B + cFin y (!side) B := by linarith
                      _ = ∑ w ∈ ({v, y} : Finset V), cFin w (!side) B := (Finset.sum_pair (f := fun w => cFin w (!side) B) hvy).symm
                      _ ≤ ∑ w ∈ B \ td.singletons, cFin w (!side) B := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnonnegB w hw
                  linarith
                linarith
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpProd, h4⟩
    rcases Finset.mem_product.mp hpProd with ⟨hA, hB⟩
    have hle2 := td.excPairsQ6_sing_le_two hq6 hp
    by_cases ha1 : (p.1 ∩ td.singletons).card = 2
    · have h := hsym true p.1 p.2 hA hB h4 ha1
      simp only [Bool.not_true] at h
      simp only [excPairsQ6, demandQ6, Finset.mem_filter, hp, true_and]
      split_ifs at h ⊢ <;> norm_num at h ⊢ <;> linarith
    · by_cases ha2 : (p.2 ∩ td.singletons).card = 2
      · have h := hsym false p.2 p.1 hB hA (by rw [Finset.inter_comm]; exact h4) ha2
        simp only [Bool.not_false, Finset.inter_comm p.2 p.1, add_comm (p.2 ∩ td.singletons).card] at h
        simp only [excPairsQ6, demandQ6, Finset.mem_filter, hp, true_and]
        split_ifs at h ⊢ <;> norm_num at h ⊢ <;> linarith
      · -- Both `a₁ ≤ 1` and `a₂ ≤ 1`: each block gets `≥ 1` individually!
        have h1 := hval_4_le1 (side := true) hA hB h4 (by omega)
        have h2 := hval_4_le1 (side := false) hB hA (by rw [Finset.inter_comm]; exact h4) (by omega)
        have hbon0 : (0 : ℚ) ≤ if p ∈ td.excPairsQ6 then (td.demandQ6 p : ℚ) else 0 := by split_ifs <;> positivity
        linarith
  -- Step 3: Partition `td.resBlocks` into `4`-intersection pairs + unmatched single blocks, and sum!
  let matchedR1 : Finset (Finset V) := td.fourInterPairs.image Prod.fst
  let matchedR2 : Finset (Finset V) := td.fourInterPairs.image Prod.snd
  let matchedRes : Finset (Bool × Finset V) :=
    matchedR1.image (fun A => (true, A)) ∪ matchedR2.image (fun B => (false, B))
  have hmatched_sub : matchedRes ⊆ td.resBlocks := by
    intro q0 hq0
    rcases Finset.mem_union.mp hq0 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    · rcases Finset.mem_image.mp h2 with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
  have hd_m : Disjoint (matchedR1.image (fun A => (true, A))) (matchedR2.image (fun B => (false, B))) := by
    rw [Finset.disjoint_left]; intro q0 h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hinj1 : Set.InjOn (Prod.fst : Finset V × Finset V → Finset V) (td.fourInterPairs : Set _) := fun p₁ h1 p₂ h2 heq => by
    rw [Finset.mem_coe] at h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hp1, h41⟩; rcases Finset.mem_product.mp hp1 with ⟨hA1, hB1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hp2, h42⟩; rcases Finset.mem_product.mp hp2 with ⟨hA2, hB2⟩
    have hBeq := td.fourInter_unique_right hq6 hA1 hB1 hB2 h41 (heq ▸ h42)
    exact Prod.ext heq hBeq
  have hinj2 : Set.InjOn (Prod.snd : Finset V × Finset V → Finset V) (td.fourInterPairs : Set _) := fun p₁ h1 p₂ h2 heq => by
    rw [Finset.mem_coe] at h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hp1, h41⟩; rcases Finset.mem_product.mp hp1 with ⟨hA1, hB1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hp2, h42⟩; rcases Finset.mem_product.mp hp2 with ⟨hA2, hB2⟩
    have hAeq := td.fourInter_unique_left hq6 hA1 hA2 hB1 h41 (heq ▸ h42)
    exact Prod.ext hAeq heq
  have hsum_matched : (2 * td.fourInterPairs.card : ℚ) ≤
      (∑ q0 ∈ matchedRes, val q0.1 q0.2) + ∑ p ∈ td.excPairsQ6, (td.demandQ6 p : ℚ) := by
    have h1 := Finset.sum_le_sum hval_pair
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hEq1 : (∑ p ∈ td.fourInterPairs, val true p.1) = ∑ q0 ∈ matchedR1.image (fun A => (true, A)), val q0.1 q0.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.sum_image (fun p₁ h1 p₂ h2 h => hinj1 h1 h2 h)]
    have hEq2 : (∑ p ∈ td.fourInterPairs, val false p.2) = ∑ q0 ∈ matchedR2.image (fun B => (false, B)), val q0.1 q0.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.sum_image (fun p₁ h1 p₂ h2 h => hinj2 h1 h2 h)]
    have hEqD : (∑ p ∈ td.fourInterPairs, if p ∈ td.excPairsQ6 then (td.demandQ6 p : ℚ) else 0) =
        ∑ p ∈ td.excPairsQ6, (td.demandQ6 p : ℚ) := by
      rw [← Finset.sum_filter]
      congr 1; ext p; simp [excPairsQ6]
    rw [hEq1, hEq2, hEqD, ← Finset.sum_union hd_m] at h1
    exact h1
  have hsum_unmatched : ((td.resBlocks \ matchedRes).card : ℚ) ≤ ∑ q0 ∈ td.resBlocks \ matchedRes, val q0.1 q0.2 := by
    calc ((td.resBlocks \ matchedRes).card : ℚ) = ∑ _q0 ∈ td.resBlocks \ matchedRes, (1 : ℚ) := by simp
      _ ≤ ∑ q0 ∈ td.resBlocks \ matchedRes, val q0.1 q0.2 := Finset.sum_le_sum fun q0 hq0 => by
          rcases Finset.mem_sdiff.mp hq0 with ⟨hqRes, hqNotM⟩
          have hqSide := td.mem_resBlocks_iff.mp hqRes
          refine hval_no4 hqSide fun B hB => ?_
          have hle4 := td.residual_inter_le hqSide hB
          by_contra hgt3
          have h4 : (q0.2 ∩ B).card = 4 := by omega
          rcases q0 with ⟨side, A⟩
          cases side
          · have hp : (B, A) ∈ td.fourInterPairs := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hB, hqSide⟩, by rw [Finset.inter_comm]; exact h4⟩
            exact hqNotM (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨(B, A), hp, rfl⟩)))
          · have hp : (A, B) ∈ td.fourInterPairs := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hqSide, hB⟩, h4⟩
            exact hqNotM (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨(A, B), hp, rfl⟩)))
  have hmatched_card : matchedRes.card = 2 * td.fourInterPairs.card := by
    rw [Finset.card_union_of_disjoint hd_m,
      Finset.card_image_of_injective matchedR1 (fun _ _ h => by injection h),
      Finset.card_image_of_injective matchedR2 (fun _ _ h => by injection h),
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]; ring
  have htot_ge : (2 * td.b : ℚ) ≤ (∑ q0 ∈ td.resBlocks, val q0.1 q0.2) + ∑ p ∈ td.excPairsQ6, (td.demandQ6 p : ℚ) := by
    have hsplit_sum := Finset.sum_sdiff hmatched_sub (f := fun q0 => val q0.1 q0.2)
    have hsplit_card := Finset.card_sdiff_add_card_eq_card hmatched_sub
    rw [hmatched_card, td.resBlocks_card] at hsplit_card
    have hcardq : ((td.resBlocks \ matchedRes).card : ℚ) + 2 * (td.fourInterPairs.card : ℚ) = 2 * (td.b : ℚ) := by
      exact_mod_cast hsplit_card
    linarith
  -- Step 4: Compare `∑ val` with `∑ cInit + H` via `hswap` and `hvertex_le`!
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
      12 * (td.b : ℚ) - 4 * (td.X.card : ℚ) + 2 * (td.P : ℚ) := by
    have hle : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) ≤
        ∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2 := by
      rw [hswap cFin, hswap cInit]; exact Finset.sum_le_sum hvertex_le
    have hinit : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
        12 * (td.b : ℚ) - 4 * (td.X.card : ℚ) + 2 * (td.P : ℚ) := by
      have h1 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
          (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) -
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) +
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ) / 2) := by
        simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1]
      have hterm1 : (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) = 12 * (td.b : ℚ) := by
        calc ∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)
            = ∑ _p ∈ td.resBlocks, (6 : ℚ) := Finset.sum_congr rfl fun p hp => by
                rw [Finset.sum_const, td.sideBlocks_card_q (td.mem_resBlocks_iff.mp hp), hq6, nsmul_eq_mul, mul_one]; norm_num
          _ = (td.resBlocks.card : ℚ) * 6 := by simp
          _ = 12 * (td.b : ℚ) := by rw [td.resBlocks_card]; push_cast; ring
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
          exact_mod_cast td.sum_all_uCount_eq_four_P
        rw [hcast]; ring
      rw [hterm1, hterm2, hterm3]
    linarith
  have hsum_val : (∑ q0 ∈ td.resBlocks, val q0.1 q0.2) =
      (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) + ((td.M1Q6.card : ℚ) + (td.M2Q6.card : ℚ)) := by
    dsimp only [val]
    rw [Finset.sum_add_distrib]
    congr 1
    have hM := td.M1Q6_add_M2Q6_card hq6
    exact_mod_cast hM.symm
  have hQ : (4 : ℚ) * (td.X.card : ℚ) ≤
      10 * (td.b : ℚ) + 2 * (td.P : ℚ) + (td.M1Q6.card : ℚ) + (td.M2Q6.card : ℚ) +
      ∑ p ∈ td.excPairsQ6, (td.demandQ6 p : ℚ) := by linarith
  exact_mod_cast hQ

end ResidualQ6Defs

end DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

end
