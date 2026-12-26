module

public import DKPAbsorberBarrier.ResidualQ6
public import Mathlib.Tactic

/-!
# Block-Graph Cuts and Sharp Closed-Trade Lower Bound at `q = 6` (Part B)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the second half of Section 4.4 (Paper Eq. 13) and closes the complete `q = 6` theorem:
1. Labeling of residual blocks, fixed twins, path terminals, and trail groups by `Option (Finset V × Finset V)`
   (`some p` for exceptional pair `p ∈ excPairsQ6`, `none` for label `0`).
2. **Cut Lemma (`cutNonExcl_ge_demand`):** Every proper exceptional label `p ∈ excPairsQ6` has at least
   `demandQ6 p` non-excluded crossing edges, all realized inside label-`0` trail groups; and at most one
   exceptional pair can own the entire trade (losing at most `2` units of demand).
3. **Per-Group Local Budget (`group_budget_q6`):** Every trail group `g ∈ td.trailGroups` satisfies
   `4 + H(g) + ∑_{p ∈ excPairsQ6} cut_g(p) ≤ 2 * k(g) + 2 * F(g)`.
4. **Block-Cut Bound (`block_cuts_six`, Paper Eq. 13):**
   `4 * |V(E) \ X| + 2 * P + |M₁| + |M₂| + ∑ p ∈ excPairsQ6, demandQ6 p ≤ 2 * L + 2`.
5. **Sharp `q = 6` Trade Bounds (`closed_kq_trade_mixed_six`, `closed_kq_trade_sharp_bound_six`):**
   `6 * |V(E)| ≤ |E| + 3` for `b > 0`, and `6 * |V(E)| ≤ |E| + 12` for ALL simple edge-connected
   closed `K_6`-trades!
-/

@[expose] public section

namespace DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

open Finset TradeTrailsAndRank

section BlockCutsQ6Defs

variable {V : Type*} [DecidableEq V]
variable {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (td : TradeData q E T₁ T₂)

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun a => ¬ p a)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun a => ¬ p a) = s := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma card_filter_option_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (lbl : α → Option (Finset V × Finset V))
    (hmem : ∀ a ∈ S, ∀ p, lbl a = some p → p ∈ td.excPairsQ6) :
    (S.filter (fun a => lbl a = none)).card +
      ∑ p ∈ td.excPairsQ6, (S.filter (fun a => lbl a = some p)).card = S.card := by
  have hdisj : Set.PairwiseDisjoint (↑td.excPairsQ6 : Set _) (fun p => S.filter (fun a => lbl a = some p)) := by
    intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; injection this with heq; exact hne heq
  rw [← Finset.card_biUnion hdisj]
  have hd0 : Disjoint (S.filter (fun a => lbl a = none)) (td.excPairsQ6.biUnion (fun p => S.filter (fun a => lbl a = some p))) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hp⟩
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hp).2; cases this
  rw [← Finset.card_union_of_disjoint hd0]
  congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, _, ha, _⟩) <;> exact ha
  · intro ha
    cases hl : lbl a with
    | none => exact Or.inl ⟨ha, rfl⟩
    | some p => exact Or.inr ⟨p, hmem a ha p hl, ha, rfl⟩

lemma twinPairs_fst_inj {t₁ t₂ : Finset V × Finset V} (h1 : t₁ ∈ td.twinPairs) (h2 : t₂ ∈ td.twinPairs)
    (heq : t₁.1 = t₂.1) : t₁ = t₂ := by
  rcases t₁ with ⟨A₁, B₁⟩; rcases t₂ with ⟨A₂, B₂⟩
  dsimp only at heq; subst heq
  exact Prod.ext rfl (td.twin_partner_unique_left h1 h2)

lemma twinPairs_snd_inj {t₁ t₂ : Finset V × Finset V} (h1 : t₁ ∈ td.twinPairs) (h2 : t₂ ∈ td.twinPairs)
    (heq : t₁.2 = t₂.2) : t₁ = t₂ := by
  rcases t₁ with ⟨A₁, B₁⟩; rcases t₂ with ⟨A₂, B₂⟩
  dsimp only at heq; subst heq
  exact Prod.ext (td.twin_partner_unique_right h1 h2) rfl

lemma t1_eq_insert_apexPos {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    t.1 = insert (td.apexPos t) (body t) := (td.apexPos_spec ht).2.2.2

lemma t2_eq_insert_apexNeg {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    t.2 = insert (td.apexNeg t) (body t) := (td.apexNeg_spec ht).2.2.2

lemma apexPos_notMem_body {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    td.apexPos t ∉ body t := (td.apexPos_spec ht).2.2.1

lemma apexNeg_notMem_body {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    td.apexNeg t ∉ body t := (td.apexNeg_spec ht).2.2.1

lemma inEdge_mem_t1 {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.inEdge s ∈ cliqueEdges s.1.1 := td.inEdge_mem_pos hs

lemma outEdge_mem_t2 {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.outEdge s ∈ cliqueEdges s.1.2 := td.outEdge_mem_neg hs

abbrev trailStep (s₁ s₂ : (Finset V × Finset V) × V) : Prop := td.slotStep s₁ s₂

lemma cycleTrail_in_eq_out {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.cycleTrails) :
    τ.image td.inEdge = τ.image td.outEdge :=
  (td.cycleTrail_start_end_empty hτ).1

lemma mem_freeTwins_iff {t : Finset V × Finset V} :
    t ∈ td.freeTwins ↔ t ∈ td.twinPairs ∧ td.isFree t := by
  unfold freeTwins; simp

lemma mem_fixedTwins_iff {t : Finset V × Finset V} :
    t ∈ td.fixedTwins ↔ t ∈ td.twinPairs ∧ td.isFixed t := by
  unfold fixedTwins; simp

lemma mem_compTrails_iff {t : Finset V × Finset V} {τ : Finset ((Finset V × Finset V) × V)} :
    τ ∈ td.compTrails t ↔ τ ∈ td.freeTrails ∧ Relation.ReflTransGen td.ftAdj (Sum.inl t) (Sum.inr τ) := by
  unfold compTrails; simp

lemma compTrails_eq_of_reach {t₁ t₂ : Finset V × Finset V}
    (hr : Relation.ReflTransGen td.ftAdj (Sum.inl t₁) (Sum.inl t₂)) :
    td.compTrails t₁ = td.compTrails t₂ := by
  ext τ; simp only [td.mem_compTrails_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (td.ftReach_symm hr).trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hr.trans h2⟩⟩

lemma startEdge_inj {τ₁ τ₂ : Finset ((Finset V × Finset V) × V)} (h1 : τ₁ ∈ td.pathTrails) (h2 : τ₂ ∈ td.pathTrails)
    (heq : td.startEdge τ₁ = td.startEdge τ₂) : τ₁ = τ₂ :=
  td.startEdge_bij.injOn h1 h2 heq

lemma endEdge_inj {τ₁ τ₂ : Finset ((Finset V × Finset V) × V)} (h1 : τ₁ ∈ td.pathTrails) (h2 : τ₂ ∈ td.pathTrails)
    (heq : td.endEdge τ₁ = td.endEdge τ₂) : τ₁ = τ₂ :=
  td.endEdge_bij.injOn h1 h2 heq

lemma startEdge_surj {e : Finset V} (he : e ∈ td.Estart) :
    ∃ τ ∈ td.pathTrails, td.startEdge τ = e :=
  td.startEdge_bij.surjOn he

lemma endEdge_surj {e : Finset V} (he : e ∈ td.Eend) :
    ∃ τ ∈ td.pathTrails, td.endEdge τ = e :=
  td.endEdge_bij.surjOn he

/-- Optional shared point of an exceptional pair: `none` if full (`demandQ6 = 2`), `some y` if partial (`demandQ6 = 1`). -/
noncomputable def sharedPtOpt (p : Finset V × Finset V) : Option V :=
  if h : (labelSetQ6 p \ td.privSetQ6 p).Nonempty then some (Classical.choose h) else none

lemma sharedPtOpt_of_full (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hfull : td.demandQ6 p = 2) : td.sharedPtOpt p = none := by
  have hc := td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp
  rw [hfull] at hc
  have hempty : labelSetQ6 p \ td.privSetQ6 p = ∅ := Finset.card_eq_zero.mp hc
  have hnot : ¬ (labelSetQ6 p \ td.privSetQ6 p).Nonempty := by rw [hempty]; exact Finset.not_nonempty_empty
  simp [sharedPtOpt, hnot]

lemma sharedPtOpt_of_partial (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hpart : td.demandQ6 p = 1) :
    ∃ y, td.sharedPtOpt p = some y ∧ labelSetQ6 p \ td.privSetQ6 p = {y} := by
  have hc := td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp
  rw [hpart] at hc
  have hne : (labelSetQ6 p \ td.privSetQ6 p).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Classical.choose hne, by simp [sharedPtOpt, hne], ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have hmem : Classical.choose hne ∈ ({z} : Finset V) := hz ▸ Classical.choose_spec hne
  rw [Finset.mem_singleton] at hmem; subst hmem; exact hz

lemma labelSet_eq_privSet_of_full (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hfull : td.demandQ6 p = 2) : td.privSetQ6 p = labelSetQ6 p := by
  have hc := td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp
  rw [hfull] at hc
  have hsub1 : labelSetQ6 p ⊆ td.privSetQ6 p := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)
  have hsub2 : td.privSetQ6 p ⊆ labelSetQ6 p :=
    Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_left) Finset.inter_subset_left
  exact Finset.Subset.antisymm hsub2 hsub1

lemma excPairs_mem_res {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    p.1 ∈ td.R₁ ∧ p.2 ∈ td.R₂ ∧ (p.1 ∩ p.2).card = 4 := by
  rcases Finset.mem_filter.mp hp with ⟨hp4, _, _⟩
  rcases Finset.mem_filter.mp hp4 with ⟨hpProd, h4⟩
  rcases Finset.mem_product.mp hpProd with ⟨hA, hB⟩
  exact ⟨hA, hB, h4⟩

/-- Two distinct exceptional pairs meet in at most ONE vertex (their common shared point, if both partial)! -/
lemma excPairs_labelSet_inter_le_one (hq6 : q = 6) {p₁ p₂ : Finset V × Finset V}
    (hp₁ : p₁ ∈ td.excPairsQ6) (hp₂ : p₂ ∈ td.excPairsQ6) (hne : p₁ ≠ p₂) :
    (labelSetQ6 p₁ ∩ labelSetQ6 p₂).card ≤ 1 := by
  have hsub : labelSetQ6 p₁ ∩ labelSetQ6 p₂ ⊆ labelSetQ6 p₁ \ td.privSetQ6 p₁ := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    refine Finset.mem_sdiff.mpr ⟨hx1, fun hxpriv => ?_⟩
    have h1 := td.excPairs_mem_res hp₁
    have h2 := td.excPairs_mem_res hp₂
    rcases Finset.mem_union.mp hx2 with hx2A | hx2B
    · have honly := td.mem_privSetQ6_only_pair hp₁ hxpriv (side := true) h2.1 hx2A
      rcases honly with ⟨_, hAeq⟩ | ⟨habs, _⟩
      · have hBeq := td.fourInter_unique_right hq6 h1.1 h1.2.1 h2.2.1 h1.2.2 (hAeq ▸ h2.2.2)
        exact hne (Prod.ext hAeq.symm hBeq)
      · cases habs
    · have honly := td.mem_privSetQ6_only_pair hp₁ hxpriv (side := false) h2.2.1 hx2B
      rcases honly with ⟨habs, _⟩ | ⟨_, hBeq⟩
      · cases habs
      · have hAeq := td.fourInter_unique_left hq6 h1.1 h2.1 h1.2.1 h1.2.2 (hBeq ▸ h2.2.2)
        exact hne (Prod.ext hAeq hBeq.symm)
  have hc := td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp₁
  have hd : 1 ≤ td.demandQ6 p₁ := by dsimp only [demandQ6]; split_ifs <;> omega
  exact (Finset.card_le_card hsub).trans (by omega)

/-- Label of a residual block `(side, Q)`: `some p` if `Q` belongs to exceptional pair `p`, else `none`. -/
noncomputable def resLabel (side : Bool) (Q : Finset V) : Option (Finset V × Finset V) :=
  if h : ∃ p ∈ td.excPairsQ6, (side = true ∧ Q = p.1) ∨ (side = false ∧ Q = p.2) then
    some (Classical.choose h)
  else none

lemma resLabel_eq_some_iff (hq6 : q = 6) {side : Bool} {Q : Finset V} {p : Finset V × Finset V} :
    td.resLabel side Q = some p ↔
      p ∈ td.excPairsQ6 ∧ ((side = true ∧ Q = p.1) ∨ (side = false ∧ Q = p.2)) := by
  constructor
  · intro h
    dsimp only [resLabel] at h
    split_ifs at h with hex
    · injection h with heq; subst heq; exact Classical.choose_spec hex
  · rintro ⟨hp, hQ⟩
    have hex : ∃ p' ∈ td.excPairsQ6, (side = true ∧ Q = p'.1) ∨ (side = false ∧ Q = p'.2) := ⟨p, hp, hQ⟩
    dsimp only [resLabel]; simp only [hex, ↓reduceDIte]; congr 1
    have hsp := Classical.choose_spec hex
    set p' := Classical.choose hex
    have h1 := td.excPairs_mem_res hp
    have h2 := td.excPairs_mem_res hsp.1
    rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hsp.2 with ⟨_, hA⟩ | ⟨habs, _⟩
      · have hB := td.fourInter_unique_right hq6 h1.1 h1.2.1 h2.2.1 h1.2.2 (hA ▸ h2.2.2)
        exact Prod.ext hA.symm hB.symm
      · cases habs
    · rcases hsp.2 with ⟨habs, _⟩ | ⟨_, hB⟩
      · cases habs
      · have hA := td.fourInter_unique_left hq6 h1.1 h2.1 h1.2.1 h1.2.2 (hB ▸ h2.2.2)
        exact Prod.ext hA.symm hB.symm

/-- Label of a twin pair `t`: `some p` if BOTH apices of `t` lie in `labelSetQ6 p`, else `none`. -/
noncomputable def twinLabel (t : Finset V × Finset V) : Option (Finset V × Finset V) :=
  if h : ∃ p ∈ td.excPairsQ6, td.apexPos t ∈ labelSetQ6 p ∧ td.apexNeg t ∈ labelSetQ6 p then
    some (Classical.choose h)
  else none

lemma twinLabel_eq_some_iff (hq6 : q = 6) {t : Finset V × Finset V} (ht : t ∈ td.twinPairs)
    {p : Finset V × Finset V} :
    td.twinLabel t = some p ↔
      p ∈ td.excPairsQ6 ∧ td.apexPos t ∈ labelSetQ6 p ∧ td.apexNeg t ∈ labelSetQ6 p := by
  constructor
  · intro h
    dsimp only [twinLabel] at h
    split_ifs at h with hex
    · injection h with heq; subst heq; exact Classical.choose_spec hex
  · rintro ⟨hp, hpos, hneg⟩
    have hex : ∃ p' ∈ td.excPairsQ6, td.apexPos t ∈ labelSetQ6 p' ∧ td.apexNeg t ∈ labelSetQ6 p' :=
      ⟨p, hp, hpos, hneg⟩
    dsimp only [twinLabel]; simp only [hex, ↓reduceDIte]; congr 1
    have hsp := Classical.choose_spec hex
    set p' := Classical.choose hex
    by_contra hne
    have hle1 := td.excPairs_labelSet_inter_le_one hq6 hsp.1 hp hne
    have hsub : ({td.apexPos t, td.apexNeg t} : Finset V) ⊆ labelSetQ6 p' ∩ labelSetQ6 p := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hsp.2.1, hpos⟩
      · exact Finset.mem_inter.mpr ⟨hsp.2.2, hneg⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (td.apexPos_ne_apexNeg ht)] at hc; omega

/-- Unique residual block in `R₂` (resp. `R₁`) owning `startEdge τ` (resp. `endEdge τ`) of a path trail `τ`. -/
noncomputable def startBlock (τ : Finset ((Finset V × Finset V) × V)) : Finset V :=
  if h : ∃ B ∈ td.R₂, td.startEdge τ ∈ cliqueEdges B then Classical.choose h else ∅

noncomputable def endBlock (τ : Finset ((Finset V × Finset V) × V)) : Finset V :=
  if h : ∃ A ∈ td.R₁, td.endEdge τ ∈ cliqueEdges A then Classical.choose h else ∅

lemma startBlock_spec {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.pathTrails) :
    td.startBlock τ ∈ td.R₂ ∧ td.startEdge τ ∈ cliqueEdges (td.startBlock τ) ∧
    ∀ B ∈ td.R₂, td.startEdge τ ∈ cliqueEdges B → B = td.startBlock τ := by
  have hex : ∃ B ∈ td.R₂, td.startEdge τ ∈ cliqueEdges B :=
    Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hτ).2).1
  have hsp := Classical.choose_spec hex
  have hsb : td.startBlock τ = Classical.choose hex := by simp [startBlock, hex]
  refine ⟨hsb ▸ hsp.1, hsb ▸ hsp.2, fun B hB heB => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (td.sideBlocks_edge_disj (side := false) hB (hsb ▸ hsp.1) hne) heB (hsb ▸ hsp.2)

lemma endBlock_spec {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.pathTrails) :
    td.endBlock τ ∈ td.R₁ ∧ td.endEdge τ ∈ cliqueEdges (td.endBlock τ) ∧
    ∀ A ∈ td.R₁, td.endEdge τ ∈ cliqueEdges A → A = td.endBlock τ := by
  have hex : ∃ A ∈ td.R₁, td.endEdge τ ∈ cliqueEdges A :=
    Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hτ).2).1
  have hsp := Classical.choose_spec hex
  have heb : td.endBlock τ = Classical.choose hex := by simp [endBlock, hex]
  refine ⟨heb ▸ hsp.1, heb ▸ hsp.2, fun A hA heA => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (td.sideBlocks_edge_disj (side := true) hA (heb ▸ hsp.1) hne) heA (heb ▸ hsp.2)

noncomputable def startLabel (τ : Finset ((Finset V × Finset V) × V)) : Option (Finset V × Finset V) :=
  td.resLabel false (td.startBlock τ)

noncomputable def endLabel (τ : Finset ((Finset V × Finset V) × V)) : Option (Finset V × Finset V) :=
  td.resLabel true (td.endBlock τ)

/-- Label of a trail group `g`: `some p` if ALL its path terminals AND fixed slots have label `some p`, else `none`. -/
noncomputable def groupLabel (g : Finset (Finset ((Finset V × Finset V) × V))) : Option (Finset V × Finset V) :=
  if h : ∃ p ∈ td.excPairsQ6,
      (∀ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p ∧ td.endLabel τ = some p) ∧
      (∀ s ∈ g.biUnion id ∩ td.fixedSlots, td.twinLabel s.1 = some p) then
    some (Classical.choose h)
  else none

/-- Every trail group `g ∈ td.trailGroups` (when `0 < td.b`) has at least one path trail OR fixed slot! -/
lemma group_paths_or_fixed_nonempty (hb : 0 < td.b)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups) :
    (g ∩ td.pathTrails).Nonempty ∨ (g.biUnion id ∩ td.fixedSlots).Nonempty := by
  classical
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hP0, hF0⟩
  rcases Finset.mem_union.mp hg with hfree | hfix
  · rcases Finset.mem_image.mp hfree with ⟨t₀, ht₀, rfl⟩
    have hNoFixed : ∀ τ ∈ td.compTrails t₀, ∀ s ∈ τ, s ∈ td.freeSlots := by
      intro τ hτ s hs
      by_contra hnf
      have hss := td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hs
      have hfixs : s ∈ td.fixedSlots := Finset.mem_filter.mpr ⟨hss, fun hf => hnf (Finset.mem_filter.mpr ⟨hss, hf⟩)⟩
      exact Finset.notMem_empty s (hF0 ▸ Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ, hτ, hs⟩, hfixs⟩)
    have hNoPath : Disjoint (td.compTrails t₀) td.pathTrails := Finset.disjoint_iff_inter_eq_empty.mpr hP0
    have hb0 := (td.free_comp_isolated_eq_all ht₀ hNoPath hNoFixed).1
    omega
  · rcases Finset.mem_image.mp hfix with ⟨τ, hτfix, rfl⟩
    have hτt := (Finset.mem_filter.mp hτfix).1
    obtain ⟨s₀, hs₀⟩ := td.trails_nonempty hτt
    have hss := td.trails_sub_slots hτt hs₀
    have hfixs : s₀ ∈ td.fixedSlots := Finset.mem_filter.mpr ⟨hss, fun hf =>
      (Finset.mem_filter.mp hτfix).2 ⟨s₀, Finset.mem_inter.mpr ⟨hs₀, Finset.mem_filter.mpr ⟨hss, hf⟩⟩⟩⟩
    exact Finset.notMem_empty s₀ (hF0 ▸ Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ, Finset.mem_singleton_self τ, hs₀⟩, hfixs⟩)

lemma groupLabel_eq_some_iff (hb : 0 < td.b)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    {p : Finset V × Finset V} :
    td.groupLabel g = some p ↔
      p ∈ td.excPairsQ6 ∧
      (∀ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p ∧ td.endLabel τ = some p) ∧
      (∀ s ∈ g.biUnion id ∩ td.fixedSlots, td.twinLabel s.1 = some p) := by
  constructor
  · intro h
    dsimp only [groupLabel] at h
    split_ifs at h with hex
    · injection h with heq; subst heq; exact Classical.choose_spec hex
  · rintro ⟨hp, hP, hF⟩
    have hex : ∃ p' ∈ td.excPairsQ6,
        (∀ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p' ∧ td.endLabel τ = some p') ∧
        (∀ s ∈ g.biUnion id ∩ td.fixedSlots, td.twinLabel s.1 = some p') := ⟨p, hp, hP, hF⟩
    dsimp only [groupLabel]; simp only [hex, ↓reduceDIte]; congr 1
    have hsp := Classical.choose_spec hex
    rcases td.group_paths_or_fixed_nonempty hb hg with ⟨τ, hτ⟩ | ⟨s, hs⟩
    · have h1 := (hsp.2.1 τ hτ).1; have h2 := (hP τ hτ).1; rw [h1] at h2; injection h2
    · have h1 := hsp.2.2 s hs; have h2 := hF s hs; rw [h1] at h2; injection h2

/-! ### Cliques of Label `p` and the Cut Lemma (Paper Line 538) -/

/-- Twin belongs to label `p`: either fixed with `twinLabel = some p`, or free in a `groupLabel = some p` component. -/
noncomputable def twinOfLabel (p : Finset V × Finset V) : Finset (Finset V × Finset V) :=
  td.twinPairs.filter (fun t =>
    (t ∈ td.fixedTwins ∧ td.twinLabel t = some p) ∨
    (t ∈ td.freeTwins ∧ td.groupLabel (td.compTrails t) = some p))

noncomputable def T1OfLabel (p : Finset V × Finset V) : Finset (Finset V) :=
  insert p.1 ((td.twinOfLabel p).image Prod.fst)

noncomputable def T2OfLabel (p : Finset V × Finset V) : Finset (Finset V) :=
  insert p.2 ((td.twinOfLabel p).image Prod.snd)

noncomputable def cutPos (p : Finset V × Finset V) : Finset (Finset V) :=
  (td.T1OfLabel p).biUnion cliqueEdges \ (td.T2OfLabel p).biUnion cliqueEdges

noncomputable def cutNeg (p : Finset V × Finset V) : Finset (Finset V) :=
  (td.T2OfLabel p).biUnion cliqueEdges \ (td.T1OfLabel p).biUnion cliqueEdges

noncomputable def cutAll (p : Finset V × Finset V) : Finset (Finset V) :=
  td.cutPos p ∪ td.cutNeg p

/-- Excluded crossing edges for label `p`: its own marked edges (`markEdgesQ6 p.1 ∪ markEdgesQ6 p.2`)
and (if partial) edges incident to its shared point. -/
noncomputable def isExclEdge (p : Finset V × Finset V) (e : Finset V) : Prop :=
  e ∈ td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2 ∨ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ e

noncomputable def cutNonExcl (p : Finset V × Finset V) : Finset (Finset V) :=
  @Finset.filter _ (fun e => ¬ td.isExclEdge p e) (fun _ => Classical.propDecidable _) (td.cutAll p)

lemma mem_cutNonExcl_iff {p : Finset V × Finset V} {e : Finset V} :
    e ∈ td.cutNonExcl p ↔ e ∈ td.cutAll p ∧ ¬ td.isExclEdge p e := by
  unfold cutNonExcl; simp

lemma T1OfLabel_sub_T1 {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    td.T1OfLabel p ⊆ T₁ := by
  intro Q hQ
  rcases Finset.mem_insert.mp hQ with rfl | himg
  · exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).1
  · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1

lemma T2OfLabel_sub_T2 {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    td.T2OfLabel p ⊆ T₂ := by
  intro Q hQ
  rcases Finset.mem_insert.mp hQ with rfl | himg
  · exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).2.1).1
  · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2

lemma T1OfLabel_card_eq_T2OfLabel_card {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    (td.T1OfLabel p).card = (td.T2OfLabel p).card := by
  have hp1_not : p.1 ∉ (td.twinOfLabel p).image Prod.fst := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
    have h1 := (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2
    exact h1 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
  have hp2_not : p.2 ∉ (td.twinOfLabel p).image Prod.snd := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
    have h2 := (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).2.1).2
    exact h2 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
  have hinj1 : Set.InjOn (Prod.fst : Finset V × Finset V → Finset V) (td.twinOfLabel p : Set _) :=
    fun t₁ h1 t₂ h2 heq => td.twinPairs_fst_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
  have hinj2 : Set.InjOn (Prod.snd : Finset V × Finset V → Finset V) (td.twinOfLabel p : Set _) :=
    fun t₁ h1 t₂ h2 heq => td.twinPairs_snd_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
  rw [T1OfLabel, T2OfLabel, Finset.card_insert_of_notMem hp1_not, Finset.card_insert_of_notMem hp2_not,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]

/-- If `T1OfLabel p ≠ T₁`, then `cutAll p` is nonempty (by edge-connectedness of `(T₁, T₂)`). -/
lemma cutAll_nonempty_of_proper {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hprop : td.T1OfLabel p ≠ T₁) : (td.cutAll p).Nonempty := by
  let S : Finset (Finset V) := td.T1OfLabel p ∪ td.T2OfLabel p
  have hA_in : p.1 ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hA_T : p.1 ∈ T₁ ∪ T₂ := Finset.mem_union_left _ (td.T1OfLabel_sub_T1 hp (Finset.mem_insert_self _ _))
  obtain ⟨Q₀, hQ₀T1, hQ₀not⟩ : ∃ Q₀ ∈ T₁, Q₀ ∉ td.T1OfLabel p := by
    by_contra hall; push Not at hall
    exact hprop (Finset.Subset.antisymm (td.T1OfLabel_sub_T1 hp) hall)
  have hQ₀notS : Q₀ ∉ S := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hQ₀not h1
    · exact Finset.disjoint_left.mp td.hdisj hQ₀T1 (td.T2OfLabel_sub_T2 hp h2)
  have hreach := td.hconn p.1 hA_T Q₀ (Finset.mem_union_left _ hQ₀T1)
  -- Walk along `hreach` to find an edge crossing from `S` to `(T₁ ∪ T₂) \ S`!
  have hstep : ∀ {X Y : Finset V}, Relation.ReflTransGen (cliqueAdj T₁ T₂) X Y →
      X ∈ S → Y ∉ S → ∃ X' Y', X' ∈ S ∧ Y' ∉ S ∧ cliqueAdj T₁ T₂ X' Y' := by
    intro X Y hr
    induction hr with
    | refl => intro h1 h2; exact absurd h1 h2
    | @tail b c _ hbc ih =>
      intro hXS hcnotS
      by_cases hbS : b ∈ S
      · exact ⟨b, c, hbS, hcnotS, hbc⟩
      · exact ih hXS hbS
  obtain ⟨X', Y', hX'S, hY'notS, hX'T, hY'T, hnotDisj⟩ := hstep hreach hA_in hQ₀notS
  obtain ⟨e, heX', heY'⟩ := Finset.not_disjoint_iff.mp hnotDisj
  rcases Finset.mem_union.mp hX'S with hX'1 | hX'2
  · have hX'T1 := td.T1OfLabel_sub_T1 hp hX'1
    have hY'T2 : Y' ∈ T₂ := by
      rcases Finset.mem_union.mp hY'T with hY'1 | hY'2
      · exfalso
        have hne : X' ≠ Y' := fun h => hY'notS (h ▸ hX'S)
        exact Finset.disjoint_left.mp (td.hT₁.2.2 X' hX'T1 Y' hY'1 hne) heX' heY'
      · exact hY'2
    refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨X', hX'1, heX'⟩, ?_⟩)⟩
    intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨Z, hZ2, heZ⟩
    have hZeq : Z = Y' := by
      by_contra hne
      exact Finset.disjoint_left.mp (td.hT₂.2.2 Z (td.T2OfLabel_sub_T2 hp hZ2) Y' hY'T2 hne) heZ heY'
    exact hY'notS (Finset.mem_union_right _ (hZeq ▸ hZ2))
  · have hX'T2 := td.T2OfLabel_sub_T2 hp hX'2
    have hY'T1 : Y' ∈ T₁ := by
      rcases Finset.mem_union.mp hY'T with hY'1 | hY'2
      · exact hY'1
      · exfalso
        have hne : X' ≠ Y' := fun h => hY'notS (h ▸ hX'S)
        exact Finset.disjoint_left.mp (td.hT₂.2.2 X' hX'T2 Y' hY'2 hne) heX' heY'
    refine ⟨e, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨X', hX'2, heX'⟩, ?_⟩)⟩
    intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨Z, hZ1, heZ⟩
    have hZeq : Z = Y' := by
      by_contra hne
      exact Finset.disjoint_left.mp (td.hT₁.2.2 Z (td.T1OfLabel_sub_T1 hp hZ1) Y' hY'T1 hne) heZ heY'
    exact hY'notS (Finset.mem_union_left _ (hZeq ▸ hZ1))

/-- Degree of `x` in `cutPos p` equals degree of `x` in `cutNeg p` modulo `5` at `q = 6`! -/
lemma cut_deg_mod5 (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) (x : V) :
    (((td.cutPos p).filter (x ∈ ·)).card : ZMod 5) = (((td.cutNeg p).filter (x ∈ ·)).card : ZMod 5) := by
  let E1 := (td.T1OfLabel p).biUnion cliqueEdges
  let E2 := (td.T2OfLabel p).biUnion cliqueEdges
  have hdeg_div5 : ∀ (B : Finset (Finset V)), B ⊆ T₁ ∨ B ⊆ T₂ →
      5 ∣ ((B.biUnion cliqueEdges).filter (x ∈ ·)).card := by
    intro B hB
    have hdisj : Set.PairwiseDisjoint (↑B : Set (Finset V)) (fun Q => (cliqueEdges Q).filter (x ∈ ·)) := by
      intro Q₁ h1 Q₂ h2 hne
      rw [Finset.mem_coe] at h1 h2; dsimp only [Function.onFun]
      rcases hB with hB1 | hB2
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (td.hT₁.2.2 Q₁ (hB1 h1) Q₂ (hB1 h2) hne)
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (td.hT₂.2.2 Q₁ (hB2 h1) Q₂ (hB2 h2) hne)
    have hfeq : (B.biUnion cliqueEdges).filter (x ∈ ·) = B.biUnion (fun Q => (cliqueEdges Q).filter (x ∈ ·)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
    rw [hfeq, Finset.card_biUnion hdisj]
    refine Finset.dvd_sum fun Q hQ => ?_
    by_cases hxQ : x ∈ Q
    · have hQ6 : Q.card = 6 := by
        rcases hB with hB1 | hB2
        · rw [td.hT₁.1 Q (hB1 hQ), hq6]
        · rw [td.hT₂.1 Q (hB2 hQ), hq6]
      have h5 : ((cliqueEdges Q).filter (x ∈ ·)).card = 5 := by
        have himg : (Q.erase x).image (fun y => ({x, y} : Finset V)) = (cliqueEdges Q).filter (x ∈ ·) := by
          ext e; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, mem_cliqueEdges_iff]
          constructor
          · rintro ⟨y, ⟨hyx, hyQ⟩, rfl⟩
            exact ⟨⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
              Finset.card_pair (Ne.symm hyx)⟩, by simp⟩
          · rintro ⟨⟨heQ, he2⟩, hxe⟩
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe, he2])
            have hy_er : y ∈ e.erase x := by rw [hy]; simp
            rcases Finset.mem_erase.mp hy_er with ⟨hyx, hye⟩
            refine ⟨y, ⟨hyx, heQ hye⟩, ?_⟩
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl); exact hxe; exact hye
            · intro hze; by_cases hzx : z = x; exact Or.inl hzx
              have : z ∈ e.erase x := Finset.mem_erase.mpr ⟨hzx, hze⟩
              rw [hy, Finset.mem_singleton] at this; exact Or.inr this
        rw [← himg, Finset.card_image_of_injOn, Finset.card_erase_of_mem hxQ, hQ6]
        intro y₁ h1 y₂ h2 heq
        have hy1 := (Finset.mem_erase.mp h1).1
        have hmem : y₁ ∈ ({x, y₂} : Finset V) := by dsimp only at heq; rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hy1
      rw [h5]
    · have hempty : (cliqueEdges Q).filter (x ∈ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        exact hxQ ((mem_cliqueEdges_iff.mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2)
      rw [hempty]; simp
  have h1 := hdeg_div5 (td.T1OfLabel p) (Or.inl (td.T1OfLabel_sub_T1 hp))
  have h2 := hdeg_div5 (td.T2OfLabel p) (Or.inr (td.T2OfLabel_sub_T2 hp))
  have hs1 : ((td.cutPos p).filter (x ∈ ·)).card + ((E1 ∩ E2).filter (x ∈ ·)).card = (E1.filter (x ∈ ·)).card := by
    have hd : Disjoint ((td.cutPos p).filter (x ∈ ·)) ((E1 ∩ E2).filter (x ∈ ·)) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp he2).1).2
    have hu : (td.cutPos p).filter (x ∈ ·) ∪ (E1 ∩ E2).filter (x ∈ ·) = E1.filter (x ∈ ·) := by
      ext e; simp only [cutPos, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hs2 : ((td.cutNeg p).filter (x ∈ ·)).card + ((E1 ∩ E2).filter (x ∈ ·)).card = (E2.filter (x ∈ ·)).card := by
    have hd : Disjoint ((td.cutNeg p).filter (x ∈ ·)) ((E1 ∩ E2).filter (x ∈ ·)) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp he2).1).1
    have hu : (td.cutNeg p).filter (x ∈ ·) ∪ (E1 ∩ E2).filter (x ∈ ·) = E2.filter (x ∈ ·) := by
      ext e; simp only [cutNeg, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hz1 : ((E1.filter (x ∈ ·)).card : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have hz2 : ((E2.filter (x ∈ ·)).card : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  have hc1 : (((td.cutPos p).filter (x ∈ ·)).card : ZMod 5) + (((E1 ∩ E2).filter (x ∈ ·)).card : ZMod 5) = 0 := by
    rw [← Nat.cast_add, hs1, hz1]
  have hc2 : (((td.cutNeg p).filter (x ∈ ·)).card : ZMod 5) + (((E1 ∩ E2).filter (x ∈ ·)).card : ZMod 5) = 0 := by
    rw [← Nat.cast_add, hs2, hz2]
  exact add_right_cancel (hc1.trans hc2.symm)

lemma cutAll_card2 {p : Finset V × Finset V} (_hp : p ∈ td.excPairsQ6) {e : Finset V} (he : e ∈ td.cutAll p) :
    e.card = 2 := by
  rcases Finset.mem_union.mp he with h1 | h2
  · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h1).1 with ⟨_, _, hcl⟩
    exact (mem_cliqueEdges_iff.mp hcl).2
  · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1 with ⟨_, _, hcl⟩
    exact (mem_cliqueEdges_iff.mp hcl).2

lemma cutPos_disj_cutNeg (p : Finset V × Finset V) : Disjoint (td.cutPos p) (td.cutNeg p) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-- Any nonempty cut `cutAll p` at `q = 6` has at least `4` edges! -/
lemma cutAll_card_ge_four (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hne : (td.cutAll p).Nonempty) : 4 ≤ (td.cutAll p).card := by
  by_contra hlt4
  -- Since `|cutAll p| ≤ 3`, at every vertex `x`, `degPos x + degNeg x ≤ 3 < 5` and `degPos x ≡ degNeg x (mod 5)`,
  -- hence `degPos x = degNeg x` everywhere!
  have hdeg_eq : ∀ x : V, ((td.cutPos p).filter (x ∈ ·)).card = ((td.cutNeg p).filter (x ∈ ·)).card := by
    intro x
    have hdisj := Disjoint.mono (Finset.filter_subset (x ∈ ·) (td.cutPos p))
      (Finset.filter_subset (x ∈ ·) (td.cutNeg p)) (td.cutPos_disj_cutNeg p)
    have hsub : (td.cutPos p).filter (x ∈ ·) ∪ (td.cutNeg p).filter (x ∈ ·) ⊆ td.cutAll p :=
      Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_left)
        ((Finset.filter_subset _ _).trans Finset.subset_union_right)
    have hle3 : ((td.cutPos p).filter (x ∈ ·)).card + ((td.cutNeg p).filter (x ∈ ·)).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_card hsub).trans (by omega)
    have hmod := td.cut_deg_mod5 hq6 hp x
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  -- Sum over `V_cut := (cutAll p).biUnion id` to get `2 * |cutPos| = 2 * |cutNeg|`!
  let Vc := (td.cutAll p).biUnion id
  have hsum_side : ∀ (S : Finset (Finset V)), S ⊆ td.cutAll p →
      (∑ x ∈ Vc, (S.filter (x ∈ ·)).card) = 2 * S.card := by
    intro S hS
    calc ∑ x ∈ Vc, (S.filter (x ∈ ·)).card
        = ∑ x ∈ Vc, ∑ e ∈ S, if x ∈ e then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      _ = ∑ e ∈ S, ∑ x ∈ Vc, if x ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ S, 2 := Finset.sum_congr rfl fun e he => by
          rw [← Finset.card_filter]
          have hfeq : Vc.filter (· ∈ e) = e := by
            ext x; simp only [Finset.mem_filter, Vc, Finset.mem_biUnion, id_eq]
            exact ⟨fun h => h.2, fun h => ⟨⟨e, hS he, h⟩, h⟩⟩
          rw [hfeq, td.cutAll_card2 hp (hS he)]
      _ = 2 * S.card := by simp [mul_comm]
  have hcard_eq : (td.cutPos p).card = (td.cutNeg p).card := by
    have h1 := hsum_side (td.cutPos p) Finset.subset_union_left
    have h2 := hsum_side (td.cutNeg p) Finset.subset_union_right
    have h3 : ∑ x ∈ Vc, ((td.cutPos p).filter (x ∈ ·)).card = ∑ x ∈ Vc, ((td.cutNeg p).filter (x ∈ ·)).card :=
      Finset.sum_congr rfl fun x _ => hdeg_eq x
    omega
  have htot : (td.cutAll p).card = (td.cutPos p).card + (td.cutNeg p).card :=
    Finset.card_union_of_disjoint (td.cutPos_disj_cutNeg p)
  have hpos1 : (td.cutPos p).card = 1 := by have := Finset.card_pos.mpr hne; omega
  have hneg1 : (td.cutNeg p).card = 1 := by omega
  obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hpos1
  obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp hneg1
  have he12 : e₁ = e₂ := by
    ext x
    have h1 : x ∈ e₁ ↔ 1 ≤ ((td.cutPos p).filter (x ∈ ·)).card := by
      rw [he₁, Finset.filter_singleton]; by_cases hx : x ∈ e₁ <;> simp [hx]
    have h2 : x ∈ e₂ ↔ 1 ≤ ((td.cutNeg p).filter (x ∈ ·)).card := by
      rw [he₂, Finset.filter_singleton]; by_cases hx : x ∈ e₂ <;> simp [hx]
    rw [h1, h2, hdeg_eq x]
  exact Finset.disjoint_left.mp (td.cutPos_disj_cutNeg p) (he₁ ▸ Finset.mem_singleton_self e₁)
    (he₂ ▸ he12 ▸ Finset.mem_singleton_self e₁)

/-- For any nonempty cut `cutAll p` and any vertex `y`, at least `2` edges of `cutAll p` avoid `y`! -/
lemma cutAll_avoid_pt_ge_two (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hne : (td.cutAll p).Nonempty) (y : V) :
    2 ≤ ((td.cutAll p).filter (y ∉ ·)).card := by
  by_contra hlt2
  have h4 := td.cutAll_card_ge_four hq6 hp hne
  -- Every `u ≠ y` has at most 1 edge to `y` and at most 1 edge avoiding `y`, so `deg_{cutAll}(u) ≤ 2`!
  have hdeg_le2 : ∀ u : V, u ≠ y → ((td.cutAll p).filter (u ∈ ·)).card ≤ 2 := by
    intro u huy
    have hsub : (td.cutAll p).filter (u ∈ ·) ⊆ insert ({u, y} : Finset V) ((td.cutAll p).filter (y ∉ ·)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hue⟩
      by_cases hye : y ∈ e
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        have he2 := td.cutAll_card2 hp heC
        have hsub2 : ({u, y} : Finset V) ⊆ e := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair huy, he2])).symm
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heC, hye⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  -- Therefore for every `u ≠ y`, `degPos u = degNeg u`, so `deg_{cutAll}(u)` is EVEN (`0` or `2`)!
  -- In particular, if `u ≠ y` is incident to ANY edge `{y, u} ∈ cutAll p`, then `u` MUST ALSO belong to an edge avoiding `y`!
  have hinc_star : ∀ e ∈ (td.cutAll p).filter (y ∈ ·),
      ∃ u ∈ e, u ≠ y ∧ ∃ e' ∈ (td.cutAll p).filter (y ∉ ·), u ∈ e' := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hye⟩
    have he2 := td.cutAll_card2 hp heC
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hye, he2])
    have hu_er : u ∈ e.erase y := by rw [hu]; simp
    rcases Finset.mem_erase.mp hu_er with ⟨huy, hue⟩
    have hd2 := hdeg_le2 u huy
    have hdisj := Disjoint.mono (Finset.filter_subset (u ∈ ·) (td.cutPos p))
      (Finset.filter_subset (u ∈ ·) (td.cutNeg p)) (td.cutPos_disj_cutNeg p)
    have hu_eq : (td.cutPos p).filter (u ∈ ·) ∪ (td.cutNeg p).filter (u ∈ ·) = (td.cutAll p).filter (u ∈ ·) := by
      ext f; simp only [cutAll, Finset.mem_union, Finset.mem_filter]; tauto
    have hsum2 : ((td.cutPos p).filter (u ∈ ·)).card + ((td.cutNeg p).filter (u ∈ ·)).card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, hu_eq]; exact hd2
    have hmod := congrArg ZMod.val (td.cut_deg_mod5 hq6 hp u)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hge1 : 1 ≤ ((td.cutAll p).filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hue⟩⟩
    have hge2 : 2 ≤ ((td.cutAll p).filter (u ∈ ·)).card := by
      rw [← hu_eq, Finset.card_union_of_disjoint hdisj] at hge1 ⊢; omega
    obtain ⟨e', he'f, he'ne⟩ := Finset.exists_mem_ne (by omega : 1 < ((td.cutAll p).filter (u ∈ ·)).card) e
    rcases Finset.mem_filter.mp he'f with ⟨he'C, hue'⟩
    have hyn : y ∉ e' := fun hye' => by
      have hsub1 : ({u, y} : Finset V) ⊆ e := fun w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have hsub2 : ({u, y} : Finset V) ⊆ e' := fun w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have h1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair huy, he2])
      have h2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair huy, td.cutAll_card2 hp he'C])
      exact he'ne (h2.symm.trans h1)
    exact ⟨u, hue, huy, e', Finset.mem_filter.mpr ⟨he'C, hyn⟩, hue'⟩
  -- Count `|(cutAll p).filter (y ∈ ·)| ≤ 2`: if `≤ 1` edge avoids `y`, it has at most 2 endpoints `u`, giving at most 2 edges `{y, u}`!
  have hstar_le2 : ((td.cutAll p).filter (y ∈ ·)).card ≤ 2 := by
    by_cases h0 : ((td.cutAll p).filter (y ∉ ·)).card = 0
    · have hempty : (td.cutAll p).filter (y ∈ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨_, _, _, e', he', _⟩ := hinc_star e he
        exact Finset.notMem_empty e' ((Finset.card_eq_zero.mp h0) ▸ he')
      rw [hempty]; simp
    · have h1 : ((td.cutAll p).filter (y ∉ ·)).card = 1 := by omega
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have he₀C : e₀ ∈ td.cutAll p := (Finset.mem_filter.mp (he₀ ▸ Finset.mem_singleton_self e₀)).1
      have hsub : (td.cutAll p).filter (y ∈ ·) ⊆ e₀.image (fun u => ({y, u} : Finset V)) := by
        intro e he
        obtain ⟨u, hue, huy, e', he', hue'⟩ := hinc_star e he
        have he'eq : e' = e₀ := Finset.mem_singleton.mp (he₀ ▸ he')
        refine Finset.mem_image.mpr ⟨u, he'eq ▸ hue', ?_⟩
        have hsub2 : ({y, u} : Finset V) ⊆ e := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (Finset.mem_filter.mp he).2
          · exact hue
        exact Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair (Ne.symm huy), td.cutAll_card2 hp (Finset.mem_filter.mp he).1])
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [td.cutAll_card2 hp he₀C]))
  have hsplit := card_filter_add_card_filter_not (td.cutAll p) (y ∈ ·)
  omega

/-- **Cut Lower Bound:** Every proper exceptional label `p ∈ excPairsQ6` (`T1OfLabel p ≠ T₁`)
has at least `demandQ6 p` non-excluded crossing edges! -/
lemma cutNonExcl_ge_demand (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hprop : td.T1OfLabel p ≠ T₁) : td.demandQ6 p ≤ (td.cutNonExcl p).card := by
  have hne := td.cutAll_nonempty_of_proper hp hprop
  have hres := td.excPairs_mem_res hp
  have hle2 := td.excPairsQ6_sing_le_two hq6 (Finset.mem_filter.mp hp).1
  have hm1_card : (td.markEdgesQ6 p.1).card = markCountOfCard (p.1 ∩ td.singletons).card :=
    (td.markEdgesQ6_spec hq6 (side := true) hres.1).2.1
  have hm2_card : (td.markEdgesQ6 p.2).card = markCountOfCard (p.2 ∩ td.singletons).card :=
    (td.markEdgesQ6_spec hq6 (side := false) hres.2.1).2.1
  by_cases hfull : td.demandQ6 p = 2
  · -- Full pair: `sharedPtOpt p = none`, `|markEdges p.1 ∪ markEdges p.2| ≤ 2`, `|cutAll| ≥ 4` ⇒ `|cutNonExcl| ≥ 2`!
    have hnone := td.sharedPtOpt_of_full hq6 hp hfull
    have hm_le2 : (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2).card ≤ 2 := by
      have hu := Finset.card_union_le (td.markEdgesQ6 p.1) (td.markEdgesQ6 p.2)
      have h1 : markCountOfCard (p.1 ∩ td.singletons).card ≤ 1 := by dsimp only [markCountOfCard]; split_ifs <;> omega
      have h2 : markCountOfCard (p.2 ∩ td.singletons).card ≤ 1 := by dsimp only [markCountOfCard]; split_ifs <;> omega
      omega
    have hsub : td.cutAll p \ (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2) ⊆ td.cutNonExcl p := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heC, heNotM⟩
      refine td.mem_cutNonExcl_iff.mpr ⟨heC, ?_⟩
      rintro (hM | ⟨y, hy, _⟩)
      · exact heNotM hM
      · rw [hnone] at hy; cases hy
    have h4 := td.cutAll_card_ge_four hq6 hp hne
    have hsd := Finset.card_sdiff_add_card_inter (td.cutAll p) (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2)
    have hint : (td.cutAll p ∩ (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hm_le2
    have := Finset.card_le_card hsub; omega
  · -- Partial pair (`demand = 1`): `sharedPtOpt p = some y`, `|markEdges p.1 ∪ markEdges p.2| ≤ 1`,
    -- `|(cutAll p).filter (y ∉ ·)| ≥ 2` ⇒ `|cutNonExcl| ≥ 1`!
    have hpart : td.demandQ6 p = 1 := by dsimp only [demandQ6] at hfull ⊢; split_ifs at hfull ⊢ <;> omega
    obtain ⟨y, hyOpt, _⟩ := td.sharedPtOpt_of_partial hq6 hp hpart
    have hsum3 : (p.1 ∩ td.singletons).card + (p.2 ∩ td.singletons).card = 3 := by
      have h3 := (Finset.mem_filter.mp hp).2.2
      dsimp only [demandQ6] at hfull; split_ifs at hfull with h4s
      · omega
      · omega
    have hm_le1 : (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2).card ≤ 1 := by
      have hu := Finset.card_union_le (td.markEdgesQ6 p.1) (td.markEdgesQ6 p.2)
      have h12 : markCountOfCard (p.1 ∩ td.singletons).card + markCountOfCard (p.2 ∩ td.singletons).card ≤ 1 := by
        dsimp only [markCountOfCard]; split_ifs <;> omega
      omega
    have hsub : (td.cutAll p).filter (y ∉ ·) \ (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2) ⊆ td.cutNonExcl p := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heF, heNotM⟩
      rcases Finset.mem_filter.mp heF with ⟨heC, hyn⟩
      refine td.mem_cutNonExcl_iff.mpr ⟨heC, ?_⟩
      rintro (hM | ⟨y', hy', hy'e⟩)
      · exact heNotM hM
      · rw [hyOpt] at hy'; injection hy' with heq; exact hyn (heq ▸ hy'e)
    have h2 := td.cutAll_avoid_pt_ge_two hq6 hp hne y
    have hsd := Finset.card_sdiff_add_card_inter ((td.cutAll p).filter (y ∉ ·)) (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2)
    have hint : (((td.cutAll p).filter (y ∉ ·)) ∩ (td.markEdgesQ6 p.1 ∪ td.markEdgesQ6 p.2)).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hm_le1
    have := Finset.card_le_card hsub; omega

/-- At most ONE exceptional pair `p` can satisfy `T1OfLabel p = T₁`; hence total demand exceeds
the capped non-excluded cut sum by at most `2`! -/
lemma sum_demand_le_two_add_capped_cuts (hq6 : q = 6) :
    (∑ p ∈ td.excPairsQ6, td.demandQ6 p) ≤
      2 + ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.cutNonExcl p).card := by
  by_cases hex : ∃ p₀ ∈ td.excPairsQ6, td.T1OfLabel p₀ = T₁
  · obtain ⟨p₀, hp₀, hfullT1⟩ := hex
    -- `T1OfLabel p₀ = T₁` implies `R₁ = {p₀.1}`, hence `excPairsQ6 = {p₀}`!
    have hexc_eq : td.excPairsQ6 = {p₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp₀, fun p hp => ?_⟩
      have hA_in : p.1 ∈ td.T1OfLabel p₀ := hfullT1.symm ▸ (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).1
      rcases Finset.mem_insert.mp hA_in with hAeq | himg
      · have h1 := td.excPairs_mem_res hp
        have h0 := td.excPairs_mem_res hp₀
        have hBeq := td.fourInter_unique_right hq6 h0.1 h0.2.1 h1.2.1 h0.2.2 (hAeq ▸ h1.2.2)
        exact Prod.ext hAeq hBeq.symm
      · rcases Finset.mem_image.mp himg with ⟨t, ht, hEq⟩
        exact absurd (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
          (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2
    rw [hexc_eq, Finset.sum_singleton, Finset.sum_singleton]
    have hdle2 : td.demandQ6 p₀ ≤ 2 := by dsimp only [demandQ6]; split_ifs <;> omega
    omega
  · push Not at hex
    calc ∑ p ∈ td.excPairsQ6, td.demandQ6 p
        = ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.cutNonExcl p).card :=
          Finset.sum_congr rfl fun p hp => (min_eq_left (td.cutNonExcl_ge_demand hq6 hp (hex p hp))).symm
      _ ≤ 2 + ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.cutNonExcl p).card := Nat.le_add_left _ _

/-! ### Realizing Non-Excluded Crossings Inside Label-`0` Trail Groups -/

/-- Trail edges owned by a trail group `g`: all `inEdge s` and `outEdge s` for `s ∈ g.biUnion id`. -/
noncomputable def groupTrailEdges (g : Finset (Finset ((Finset V × Finset V) × V))) : Finset (Finset V) :=
  (g.biUnion id).biUnion (fun s => {td.inEdge s, td.outEdge s})

/-- Per-group counts for a label `lbl : Option (Finset V × Finset V)`. -/
noncomputable def jPosLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = lbl)).card

noncomputable def jNegLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = lbl)).card

noncomputable def hPosLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = lbl ∧ td.endEdge τ ∈ td.M1Q6)).card

noncomputable def hNegLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = lbl ∧ td.startEdge τ ∈ td.M2Q6)).card

noncomputable def fLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = lbl)).card

noncomputable def uPosP (g : Finset (Finset ((Finset V × Finset V) × V))) (p : Finset V × Finset V) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)).card

noncomputable def uNegP (g : Finset (Finset ((Finset V × Finset V) × V))) (p : Finset V × Finset V) : ℕ :=
  ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)).card

noncomputable def jLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  td.jPosLbl g lbl + td.jNegLbl g lbl

noncomputable def hLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  td.hPosLbl g lbl + td.hNegLbl g lbl

noncomputable def uP (g : Finset (Finset ((Finset V × Finset V) × V))) (p : Finset V × Finset V) : ℕ :=
  td.uPosP g p + td.uNegP g p

/-- Budget `B_lbl(g) = j_lbl - h_lbl + 2 * f_lbl`. -/
noncomputable def BLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) : ℕ :=
  td.jLbl g lbl - td.hLbl g lbl + 2 * td.fLbl g lbl

lemma hPosLbl_le_jPosLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) :
    td.hPosLbl g lbl ≤ td.jPosLbl g lbl :=
  Finset.card_le_card fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩

lemma hNegLbl_le_jNegLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) :
    td.hNegLbl g lbl ≤ td.jNegLbl g lbl :=
  Finset.card_le_card fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩

lemma hLbl_le_jLbl (g : Finset (Finset ((Finset V × Finset V) × V))) (lbl : Option (Finset V × Finset V)) :
    td.hLbl g lbl ≤ td.jLbl g lbl :=
  add_le_add (td.hPosLbl_le_jPosLbl g lbl) (td.hNegLbl_le_jNegLbl g lbl)

/-- A marked edge of `p` cannot contain `sharedPtOpt p` (marked edges connect singletons, while `sharedPtOpt p` is nonsingleton)! -/
lemma hP_add_uP_le_jP (hq6 : q = 6) (g : Finset (Finset ((Finset V × Finset V) × V)))
    {p : Finset V × Finset V} (_hp : p ∈ td.excPairsQ6) :
    td.hLbl g (some p) + td.uP g p ≤ td.jLbl g (some p) := by
  have hnotSing : ∀ y, td.sharedPtOpt p = some y → y ∉ td.singletons := by
    intro y hy hyS
    have hmem : y ∈ labelSetQ6 p \ td.privSetQ6 p := by
      dsimp only [sharedPtOpt] at hy
      split_ifs at hy with hne
      · injection hy with heq; subst heq; exact Classical.choose_spec hne
    rcases Finset.mem_sdiff.mp hmem with ⟨hyL, hyNotP⟩
    exact hyNotP (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyL, hyS⟩))
  have hpos : td.hPosLbl g (some p) + td.uPosP g p ≤ td.jPosLbl g (some p) := by
    have hd : Disjoint
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6))
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, heM⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, y, hy, hye⟩
      rcases Finset.mem_biUnion.mp heM with ⟨A, hA, heA⟩
      have hsub := (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hA).1 heA)).1
      exact hnotSing y hy (Finset.mem_inter.mp (hsub hye)).2
    have hu : ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) ∪
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) ⊆
        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) :=
      Finset.union_subset (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
    rw [hPosLbl, uPosP, ← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card hu
  have hneg : td.hNegLbl g (some p) + td.uNegP g p ≤ td.jNegLbl g (some p) := by
    have hd : Disjoint
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6))
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, heM⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, y, hy, hye⟩
      rcases Finset.mem_biUnion.mp heM with ⟨B, hB, heB⟩
      have hsub := (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hB).1 heB)).1
      exact hnotSing y hy (Finset.mem_inter.mp (hsub hye)).2
    have hu : ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)) ∪
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)) ⊆
        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) :=
      Finset.union_subset (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
    rw [hNegLbl, uNegP, ← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card hu
  dsimp only [hLbl, uP, jLbl]; omega

/-- Every edge `e ∈ cutNonExcl p` belongs to `groupTrailEdges g` for some label-`0` group `g ∈ td.trailGroups`! -/
lemma cutNonExcl_sub_biUnion_zero_groups (hq6 : q = 6) (hb : 0 < td.b)
    {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    td.cutNonExcl p ⊆ (td.trailGroups.filter (fun g => td.groupLabel g = none)).biUnion td.groupTrailEdges := by
  intro e he
  have heAll : e ∈ td.cutAll p := (td.mem_cutNonExcl_iff.mp he).1
  -- Show `e ∈ E` is covered by unique `Q₁ ∈ T₁` and `Q₂ ∈ T₂`, exactly ONE of which is in `T1OfLabel p` / `T2OfLabel p`!
  have heE : e ∈ E := by
    rcases Finset.mem_union.mp heAll with h1 | h2
    · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h1).1 with ⟨Q, hQ, heQ⟩
      rw [← td.hT₁.2.1]; exact Finset.mem_biUnion.mpr ⟨Q, td.T1OfLabel_sub_T1 hp hQ, heQ⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1 with ⟨Q, hQ, heQ⟩
      rw [← td.hT₂.2.1]; exact Finset.mem_biUnion.mpr ⟨Q, td.T2OfLabel_sub_T2 hp hQ, heQ⟩
  have heT1_mem : e ∈ T₁.biUnion cliqueEdges := by rw [td.hT₁.2.1]; exact heE
  have heT2_mem : e ∈ T₂.biUnion cliqueEdges := by rw [td.hT₂.2.1]; exact heE
  rcases Finset.mem_biUnion.mp heT1_mem with ⟨Q₁, hQ₁, heQ₁⟩
  rcases Finset.mem_biUnion.mp heT2_mem with ⟨Q₂, hQ₂, heQ₂⟩
  have hQ1_uniq : ∀ Q' ∈ T₁, e ∈ cliqueEdges Q' → Q' = Q₁ := fun Q' hQ' heQ' => by
    by_contra hne; exact Finset.disjoint_left.mp (td.hT₁.2.2 Q' hQ' Q₁ hQ₁ hne) heQ' heQ₁
  have hQ2_uniq : ∀ Q' ∈ T₂, e ∈ cliqueEdges Q' → Q' = Q₂ := fun Q' hQ' heQ' => by
    by_contra hne; exact Finset.disjoint_left.mp (td.hT₂.2.2 Q' hQ' Q₂ hQ₂ hne) heQ' heQ₂
  have hdiff : (Q₁ ∈ td.T1OfLabel p ∧ Q₂ ∉ td.T2OfLabel p) ∨ (Q₁ ∉ td.T1OfLabel p ∧ Q₂ ∈ td.T2OfLabel p) := by
    rcases Finset.mem_union.mp heAll with h1 | h2
    · rcases Finset.mem_sdiff.mp h1 with ⟨hin, hout⟩
      rcases Finset.mem_biUnion.mp hin with ⟨Q', hQ', heQ'⟩
      have hEq := hQ1_uniq Q' (td.T1OfLabel_sub_T1 hp hQ') heQ'
      exact Or.inl ⟨hEq ▸ hQ', fun h2 => hout (Finset.mem_biUnion.mpr ⟨Q₂, h2, heQ₂⟩)⟩
    · rcases Finset.mem_sdiff.mp h2 with ⟨hin, hout⟩
      rcases Finset.mem_biUnion.mp hin with ⟨Q', hQ', heQ'⟩
      have hEq := hQ2_uniq Q' (td.T2OfLabel_sub_T2 hp hQ') heQ'
      exact Or.inr ⟨fun h1 => hout (Finset.mem_biUnion.mpr ⟨Q₁, h1, heQ₁⟩), hEq ▸ hQ'⟩
  -- `e` cannot be a body edge of any twin (both `t.1, t.2` have the same membership in `T1OfLabel/T2OfLabel`),
  -- nor a directly matched residual edge (every residual block meeting `p.1` or `p.2` in an edge IS `p.2` or `p.1`!)!
  -- Hence `e` MUST be an `inEdge s` or `outEdge s` for some slot `s ∈ td.slots`!
  have hex_slot : ∃ s ∈ td.slots, e = td.inEdge s ∨ e = td.outEdge s := by
    by_cases hQ1R : Q₁ ∈ td.R₁
    · by_cases hQ2R : Q₂ ∈ td.R₂
      · -- Both residual! Impossible since `Q₁ ∈ T1OfLabel p ↔ Q₁ = p.1` and `Q₂ ∈ T2OfLabel p ↔ Q₂ = p.2`,
        -- and `e ∈ cliqueEdges p.1 ∩ cliqueEdges Q₂` forces `Q₂ = p.2` (since `|p.1 ∩ Q₂| ≤ 1` for `Q₂ ≠ p.2`)!
        exfalso
        have h1_iff : Q₁ ∈ td.T1OfLabel p ↔ Q₁ = p.1 := by
          simp only [T1OfLabel, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨t, ht, rfl⟩); rfl
            exact absurd (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1) (Finset.mem_sdiff.mp hQ1R).2
          · rintro rfl; exact Or.inl rfl
        have h2_iff : Q₂ ∈ td.T2OfLabel p ↔ Q₂ = p.2 := by
          simp only [T2OfLabel, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨t, ht, rfl⟩); rfl
            exact absurd (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1) (Finset.mem_sdiff.mp hQ2R).2
          · rintro rfl; exact Or.inl rfl
        have h2e := (mem_cliqueEdges_iff.mp heQ₁).2
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2e
        have hu1 : u ∈ Q₁ := (mem_cliqueEdges_iff.mp heQ₁).1 (by simp)
        have hv1 : v ∈ Q₁ := (mem_cliqueEdges_iff.mp heQ₁).1 (by simp)
        have hu2 : u ∈ Q₂ := (mem_cliqueEdges_iff.mp heQ₂).1 (by simp)
        have hv2 : v ∈ Q₂ := (mem_cliqueEdges_iff.mp heQ₂).1 (by simp)
        -- At least one of `u, v` is in `privSetQ6 p` (since `|labelSet p \ privSet p| ≤ 1`)!
        rcases hdiff with ⟨h1in, h2out⟩ | ⟨h1out, h2in⟩
        · have hQ1eq : Q₁ = p.1 := h1_iff.mp h1in; subst hQ1eq
          have hQ2ne : Q₂ ≠ p.2 := fun h => h2out (h2_iff.mpr h)
          have hpriv : u ∈ td.privSetQ6 p ∨ v ∈ td.privSetQ6 p := by
            by_contra hneither; push Not at hneither
            have hsub : ({u, v} : Finset V) ⊆ labelSetQ6 p \ td.privSetQ6 p := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu1, hneither.1⟩
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv1, hneither.2⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair huv, td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp] at hc
            have hd1 : 1 ≤ td.demandQ6 p := by dsimp only [demandQ6]; split_ifs <;> omega
            omega
          rcases hpriv with hup | hvp
          · rcases td.mem_privSetQ6_only_pair hp hup (side := false) hQ2R hu2 with ⟨habs, _⟩ | ⟨_, hEq⟩
            · cases habs
            · exact hQ2ne hEq
          · rcases td.mem_privSetQ6_only_pair hp hvp (side := false) hQ2R hv2 with ⟨habs, _⟩ | ⟨_, hEq⟩
            · cases habs
            · exact hQ2ne hEq
        · have hQ2eq : Q₂ = p.2 := h2_iff.mp h2in; subst hQ2eq
          have hQ1ne : Q₁ ≠ p.1 := fun h => h1out (h1_iff.mpr h)
          have hpriv : u ∈ td.privSetQ6 p ∨ v ∈ td.privSetQ6 p := by
            by_contra hneither; push Not at hneither
            have hsub : ({u, v} : Finset V) ⊆ labelSetQ6 p \ td.privSetQ6 p := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu2, hneither.1⟩
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv2, hneither.2⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair huv, td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hp] at hc
            have hd1 : 1 ≤ td.demandQ6 p := by dsimp only [demandQ6]; split_ifs <;> omega
            omega
          rcases hpriv with hup | hvp
          · rcases td.mem_privSetQ6_only_pair hp hup (side := true) hQ1R hu1 with ⟨_, hEq⟩ | ⟨habs, _⟩
            · exact hQ1ne hEq
            · cases habs
          · rcases td.mem_privSetQ6_only_pair hp hvp (side := true) hQ1R hv1 with ⟨_, hEq⟩ | ⟨habs, _⟩
            · exact hQ1ne hEq
            · cases habs
      · -- `Q₂ ∉ R₂`, so `Q₂ = t.2` for some twin `t ∈ twinPairs`!
        have hQ2t : Q₂ ∈ td.twinPairs.image Prod.snd := by
          by_contra hnot; exact hQ2R (Finset.mem_sdiff.mpr ⟨hQ₂, hnot⟩)
        rcases Finset.mem_image.mp hQ2t with ⟨t, ht, rfl⟩
        -- `e ∈ cliqueEdges t.2` and `e ∉ cliqueEdges (body t)` (else `e ∈ cliqueEdges t.1`, forcing `Q₁ = t.1 ∉ R₁`)!
        have he_out : td.apexNeg t ∈ e := by
          by_contra hnot
          have hsub : e ⊆ body t := fun x hx => by
            have hx2 := (mem_cliqueEdges_iff.mp heQ₂).1 hx
            have hne : x ≠ td.apexNeg t := fun h => hnot (h ▸ hx)
            have h1 := td.t2_eq_insert_apexNeg ht
            rw [h1, Finset.mem_insert] at hx2; exact hx2.resolve_left hne
          have heT1 : e ∈ cliqueEdges t.1 := mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heQ₂).2⟩
          have hEq := hQ1_uniq t.1 (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1 heT1
          exact (Finset.mem_sdiff.mp hQ1R).2 (hEq ▸ Finset.mem_image_of_mem _ ht)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he_out, (mem_cliqueEdges_iff.mp heQ₂).2])
        have hw_er : w ∈ e.erase (td.apexNeg t) := by rw [hw]; simp
        rcases Finset.mem_erase.mp hw_er with ⟨hwne, hwe⟩
        have hwb : w ∈ body t := by
          have hw2 := (mem_cliqueEdges_iff.mp heQ₂).1 hwe
          rw [td.t2_eq_insert_apexNeg ht, Finset.mem_insert] at hw2; exact hw2.resolve_left hwne
        have heq : e = td.outEdge (t, w) := by
          ext z; simp only [outEdge, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz; by_cases hza : z = td.apexNeg t; exact Or.inl hza
            have : z ∈ e.erase (td.apexNeg t) := Finset.mem_erase.mpr ⟨hza, hz⟩
            rw [hw, Finset.mem_singleton] at this; exact Or.inr this
          · rintro (rfl | rfl); exact he_out; exact hwe
        exact ⟨(t, w), td.mem_slots_iff.mpr ⟨ht, hwb⟩, Or.inr heq⟩
    · -- `Q₁ ∉ R₁`, so `Q₁ = t.1` for some twin `t ∈ twinPairs`!
      have hQ1t : Q₁ ∈ td.twinPairs.image Prod.fst := by
        by_contra hnot; exact hQ1R (Finset.mem_sdiff.mpr ⟨hQ₁, hnot⟩)
      rcases Finset.mem_image.mp hQ1t with ⟨t, ht, rfl⟩
      have he_in : td.apexPos t ∈ e := by
        by_contra hnot
        have hsub : e ⊆ body t := fun x hx => by
          have hx1 := (mem_cliqueEdges_iff.mp heQ₁).1 hx
          have hne : x ≠ td.apexPos t := fun h => hnot (h ▸ hx)
          have h1 := td.t1_eq_insert_apexPos ht
          rw [h1, Finset.mem_insert] at hx1; exact hx1.resolve_left hne
        have heT2 : e ∈ cliqueEdges t.2 := mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heQ₁).2⟩
        have hEq := hQ2_uniq t.2 (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2 heT2
        subst hEq
        -- Both `t.1` and `t.2` have the SAME membership in `T1OfLabel p` / `T2OfLabel p`! Contradicts `hdiff`!
        have hiff : t.1 ∈ td.T1OfLabel p ↔ t.2 ∈ td.T2OfLabel p := by
          simp only [T1OfLabel, T2OfLabel, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (hEq1 | ⟨t', ht', hEq1⟩)
            · exact absurd (hEq1 ▸ Finset.mem_image_of_mem _ ht) (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2
            · have htt' := td.twinPairs_fst_inj (Finset.mem_filter.mp ht').1 ht hEq1
              exact Or.inr ⟨t', ht', by rw [htt']⟩
          · rintro (hEq2 | ⟨t', ht', hEq2⟩)
            · exact absurd (hEq2 ▸ Finset.mem_image_of_mem _ ht) (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).2.1).2
            · have htt' := td.twinPairs_snd_inj (Finset.mem_filter.mp ht').1 ht hEq2
              exact Or.inr ⟨t', ht', by rw [htt']⟩
        tauto
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he_in, (mem_cliqueEdges_iff.mp heQ₁).2])
      have hw_er : w ∈ e.erase (td.apexPos t) := by rw [hw]; simp
      rcases Finset.mem_erase.mp hw_er with ⟨hwne, hwe⟩
      have hwb : w ∈ body t := by
        have hw1 := (mem_cliqueEdges_iff.mp heQ₁).1 hwe
        rw [td.t1_eq_insert_apexPos ht, Finset.mem_insert] at hw1; exact hw1.resolve_left hwne
      have heq : e = td.inEdge (t, w) := by
        ext z; simp only [inEdge, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; by_cases hza : z = td.apexPos t; exact Or.inl hza
          have : z ∈ e.erase (td.apexPos t) := Finset.mem_erase.mpr ⟨hza, hz⟩
          rw [hw, Finset.mem_singleton] at this; exact Or.inr this
        · rintro (rfl | rfl); exact he_in; exact hwe
      exact ⟨(t, w), td.mem_slots_iff.mpr ⟨ht, hwb⟩, Or.inl heq⟩
  obtain ⟨s, hs, hse⟩ := hex_slot
  have hsτ : s ∈ td.trailOf s := td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩
  have hτt : td.trailOf s ∈ td.trails := Finset.mem_image_of_mem _ hs
  rw [← td.trailGroups_biUnion_eq_trails] at hτt
  rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
  have he_g : e ∈ td.groupTrailEdges g :=
    Finset.mem_biUnion.mpr ⟨s, Finset.mem_biUnion.mpr ⟨td.trailOf s, hτg, hsτ⟩, by rcases hse with rfl | rfl <;> simp⟩
  -- Show `groupLabel g = none`: if `groupLabel g = some p'`, then BOTH `Q₁` and `Q₂` have label `some p'`, contradicting `hdiff`!
  have hg_none : td.groupLabel g = none := by
    by_contra hne
    obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp hne
    have hsp := (td.groupLabel_eq_some_iff hb hg).mp hp'
    -- Every slot `s' ∈ g.biUnion id` has twin `s'.1 ∈ twinOfLabel p'`!
    have hslot_lbl : ∀ s' ∈ g.biUnion id, s'.1 ∈ td.twinOfLabel p' := by
      intro s' hs'
      rcases Finset.mem_biUnion.mp hs' with ⟨τ', hτ'g, hs'τ'⟩
      have hss' := td.trails_sub_slots (td.trailGroups_sub_trails hg hτ'g) hs'τ'
      have htp' := (td.mem_slots_iff.mp hss').1
      refine Finset.mem_filter.mpr ⟨htp', ?_⟩
      by_cases htf : s'.1 ∈ td.freeTwins
      · refine Or.inr ⟨htf, ?_⟩
        -- Since `s' ∈ g.biUnion id` is a free slot, `g` MUST be `td.compTrails s'.1`!
        have hg_eq : td.compTrails s'.1 = g := by
          rcases Finset.mem_union.mp hg with hfree | hfix
          · rcases Finset.mem_image.mp hfree with ⟨t₀, _, rfl⟩
            have hsf' : s' ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hss', htf⟩
            have hmem := td.mem_compTrails_iff.mp hτ'g
            have hτ'eq : td.trailOf s' = τ' := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem.1).1 with ⟨s₀, hs₀, rfl⟩
              exact (td.trailOf_eq_iff hss' hs₀).mpr (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs'τ').2)
            exact (td.compTrails_eq_of_reach (hmem.2.tail ⟨s', hsf', Or.inr ⟨congrArg Sum.inr hτ'eq.symm, rfl⟩⟩)).symm
          · rcases Finset.mem_image.mp hfix with ⟨τ₀, hτ₀fix, rfl⟩
            rw [Finset.mem_singleton] at hτ'g; subst hτ'g
            exact absurd ⟨s', Finset.mem_inter.mpr ⟨hs'τ', Finset.mem_filter.mpr ⟨hss', htf⟩⟩⟩ (Finset.mem_filter.mp hτ₀fix).2
        rw [hg_eq]; exact hp'
      · have hfixt : s'.1 ∈ td.fixedTwins := td.mem_fixedTwins_iff.mpr ⟨htp', by
          by_contra hnf; exact htf (td.mem_freeTwins_iff.mpr ⟨htp', hnf⟩)⟩
        exact Or.inl ⟨hfixt, hsp.2.2 s' (Finset.mem_inter.mpr ⟨hs', Finset.mem_filter.mpr ⟨hss', htf⟩⟩)⟩
    -- Now check BOTH `Q₁` and `Q₂` for `e = inEdge s` or `e = outEdge s`!
    -- Both sides of `e` belong to label `p'`, so `(Q₁ ∈ T1OfLabel p ↔ p' = p) ↔ (Q₂ ∈ T2OfLabel p ↔ p' = p)`!
    have hQ1_eq_p' : Q₁ ∈ td.T1OfLabel p' := by
      rcases hse with rfl | rfl
      · have h1 := hQ1_uniq s.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 (td.inEdge_mem_t1 hs)
        exact h1 ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hslot_lbl s (Finset.mem_biUnion.mpr ⟨td.trailOf s, hτg, hsτ⟩)))
      · by_cases hnext : ∃ s' ∈ td.slots, td.outEdge s = td.inEdge s'
        · obtain ⟨s', hs', heq'⟩ := hnext
          have hst : td.trailStep s s' := ⟨hs, hs', heq'⟩
          have hs'τ : s' ∈ td.trailOf s := td.mem_trailOf_iff.mpr ⟨hs', Relation.EqvGen.rel _ _ hst⟩
          have h1 := hQ1_uniq s'.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs').1).1).1 (heq' ▸ td.inEdge_mem_t1 hs')
          exact h1 ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hslot_lbl s' (Finset.mem_biUnion.mpr ⟨td.trailOf s, hτg, hs'τ⟩)))
        · -- `outEdge s` is `endEdge (trailOf s)`!
          have hend_mem : td.outEdge s ∈ td.Eend := by
            by_contra hnot
            have heT1 : td.outEdge s ∈ E := td.outEdge_mem_E hs
            have heT1' : td.outEdge s ∈ T₁.biUnion cliqueEdges := by rw [td.hT₁.2.1]; exact heT1
            rcases Finset.mem_biUnion.mp heT1' with ⟨A, hAT1, heA⟩
            by_cases hAR1 : A ∈ td.R₁
            · apply hnot; refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hAR1, heA⟩, ?_⟩
              intro hneg; rcases Finset.mem_biUnion.mp hneg with ⟨B, hBR2, heB⟩
              have hEq := hQ2_uniq B (Finset.mem_sdiff.mp hBR2).1 heB
              have hEq2 := hQ2_uniq s.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 (td.outEdge_mem_t2 hs)
              exact (Finset.mem_sdiff.mp hBR2).2 ((hEq.trans hEq2.symm) ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1)
            · have hAt : A ∈ td.twinPairs.image Prod.fst := by by_contra hn; exact hAR1 (Finset.mem_sdiff.mpr ⟨hAT1, hn⟩)
              rcases Finset.mem_image.mp hAt with ⟨t', ht', rfl⟩
              have hap : td.apexPos t' ∈ td.outEdge s := by
                by_contra hnotp
                have hsub : td.outEdge s ⊆ body t' := fun x hx => by
                  have hx1 := (mem_cliqueEdges_iff.mp heA).1 hx
                  rw [td.t1_eq_insert_apexPos ht', Finset.mem_insert] at hx1
                  exact hx1.resolve_left (fun h => hnotp (h ▸ hx))
                have hEq := hQ2_uniq t'.2 (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).2
                  (mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heA).2⟩)
                have hEq2 := hQ2_uniq s.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 (td.outEdge_mem_t2 hs)
                have htt' := td.twinPairs_snd_inj ht' (td.mem_slots_iff.mp hs).1 (hEq.trans hEq2.symm)
                subst htt'
                exact td.apexNeg_notMem_body (td.mem_slots_iff.mp hs).1 (hsub (by simp [outEdge]))
              obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hap, (mem_cliqueEdges_iff.mp heA).2])
              have hw'_er : w' ∈ (td.outEdge s).erase (td.apexPos t') := by rw [hw']; simp
              rcases Finset.mem_erase.mp hw'_er with ⟨hw'ne, hw'e⟩
              have hw'b : w' ∈ body t' := by
                have hw1 := (mem_cliqueEdges_iff.mp heA).1 hw'e
                rw [td.t1_eq_insert_apexPos ht', Finset.mem_insert] at hw1; exact hw1.resolve_left hw'ne
              have heq' : td.outEdge s = td.inEdge (t', w') := by
                ext z; simp only [inEdge, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz; by_cases hza : z = td.apexPos t'; exact Or.inl hza
                  have : z ∈ (td.outEdge s).erase (td.apexPos t') := Finset.mem_erase.mpr ⟨hza, hz⟩
                  rw [hw', Finset.mem_singleton] at this; exact Or.inr this
                · rintro (rfl | rfl); exact hap; exact hw'e
              exact hnext ⟨(t', w'), td.mem_slots_iff.mpr ⟨ht', hw'b⟩, heq'⟩
          have hp_tr : td.trailOf s ∈ td.pathTrails := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, ?_⟩
            have hnot_in : td.outEdge s ∉ (td.trailOf s).image td.inEdge := fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨s', hs', heq'⟩
              exact hnext ⟨s', td.trails_sub_slots (Finset.mem_image_of_mem _ hs) hs', heq'.symm⟩
            -- `outEdge s ∈ Eend` means `trailOf s` is a path trail (not a cycle)!
            by_contra hnotP
            have hcyc : td.trailOf s ∈ td.cycleTrails := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, hnotP⟩
            have heq_io := td.cycleTrail_in_eq_out hcyc
            exact hnot_in (heq_io ▸ Finset.mem_image_of_mem _ hsτ)
          have hend_eq : td.endEdge (td.trailOf s) = td.outEdge s := by
            have hmem : td.outEdge s ∈ (td.trailOf s).image td.outEdge ∩ td.Eend :=
              Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hend_mem⟩
            rw [(td.endEdge_spec hp_tr).1, Finset.mem_singleton] at hmem; exact hmem.symm
          have hlbl := (hsp.2.1 (td.trailOf s) (Finset.mem_inter.mpr ⟨hτg, hp_tr⟩)).2
          have hblock := (td.resLabel_eq_some_iff hq6).mp hlbl
          have hAeq : td.endBlock (td.trailOf s) = p'.1 := by rcases hblock.2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
          have hQ1eq := hQ1_uniq (td.endBlock (td.trailOf s)) (Finset.mem_sdiff.mp (td.endBlock_spec hp_tr).1).1 (hend_eq ▸ (td.endBlock_spec hp_tr).2.1)
          rw [← hQ1eq, hAeq]; exact Finset.mem_insert_self _ _
    have hQ2_eq_p' : Q₂ ∈ td.T2OfLabel p' := by
      rcases hse with rfl | rfl
      · by_cases hprev : ∃ s' ∈ td.slots, td.outEdge s' = td.inEdge s
        · obtain ⟨s', hs', heq'⟩ := hprev
          have hst : td.trailStep s' s := ⟨hs', hs, heq'⟩
          have hs'τ : s' ∈ td.trailOf s := td.mem_trailOf_iff.mpr ⟨hs', Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hst)⟩
          have h2 := hQ2_uniq s'.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs').1).1).2 (heq' ▸ td.outEdge_mem_t2 hs')
          exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hslot_lbl s' (Finset.mem_biUnion.mpr ⟨td.trailOf s, hτg, hs'τ⟩)))
        · have hst_mem : td.inEdge s ∈ td.Estart := by
            by_contra hnot
            have heT2 : td.inEdge s ∈ E := td.inEdge_mem_E hs
            have heT2' : td.inEdge s ∈ T₂.biUnion cliqueEdges := by rw [td.hT₂.2.1]; exact heT2
            rcases Finset.mem_biUnion.mp heT2' with ⟨B, hBT2, heB⟩
            by_cases hBR2 : B ∈ td.R₂
            · apply hnot; refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBR2, heB⟩, ?_⟩
              intro hpos; rcases Finset.mem_biUnion.mp hpos with ⟨A, hAR1, heA⟩
              have hEq := hQ1_uniq A (Finset.mem_sdiff.mp hAR1).1 heA
              have hEq2 := hQ1_uniq s.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 (td.inEdge_mem_t1 hs)
              exact (Finset.mem_sdiff.mp hAR1).2 ((hEq.trans hEq2.symm) ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1)
            · have hBt : B ∈ td.twinPairs.image Prod.snd := by by_contra hn; exact hBR2 (Finset.mem_sdiff.mpr ⟨hBT2, hn⟩)
              rcases Finset.mem_image.mp hBt with ⟨t', ht', rfl⟩
              have han : td.apexNeg t' ∈ td.inEdge s := by
                by_contra hnotn
                have hsub : td.inEdge s ⊆ body t' := fun x hx => by
                  have hx2 := (mem_cliqueEdges_iff.mp heB).1 hx
                  rw [td.t2_eq_insert_apexNeg ht', Finset.mem_insert] at hx2
                  exact hx2.resolve_left (fun h => hnotn (h ▸ hx))
                have hEq := hQ1_uniq t'.1 (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).1
                  (mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heB).2⟩)
                have hEq2 := hQ1_uniq s.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 (td.inEdge_mem_t1 hs)
                have htt' := td.twinPairs_fst_inj ht' (td.mem_slots_iff.mp hs).1 (hEq.trans hEq2.symm)
                subst htt'
                exact td.apexPos_notMem_body (td.mem_slots_iff.mp hs).1 (hsub (by simp [inEdge]))
              obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem han, (mem_cliqueEdges_iff.mp heB).2])
              have hw'_er : w' ∈ (td.inEdge s).erase (td.apexNeg t') := by rw [hw']; simp
              rcases Finset.mem_erase.mp hw'_er with ⟨hw'ne, hw'e⟩
              have hw'b : w' ∈ body t' := by
                have hw2 := (mem_cliqueEdges_iff.mp heB).1 hw'e
                rw [td.t2_eq_insert_apexNeg ht', Finset.mem_insert] at hw2; exact hw2.resolve_left hw'ne
              have heq' : td.outEdge (t', w') = td.inEdge s := by
                ext z; simp only [outEdge, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl); exact han; exact hw'e
                · intro hz; by_cases hza : z = td.apexNeg t'; exact Or.inl hza
                  have : z ∈ (td.inEdge s).erase (td.apexNeg t') := Finset.mem_erase.mpr ⟨hza, hz⟩
                  rw [hw', Finset.mem_singleton] at this; exact Or.inr this
              exact hprev ⟨(t', w'), td.mem_slots_iff.mpr ⟨ht', hw'b⟩, heq'⟩
          have hp_tr : td.trailOf s ∈ td.pathTrails := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, ?_⟩
            exact ⟨td.inEdge s, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hst_mem⟩⟩
          have hst_eq : td.startEdge (td.trailOf s) = td.inEdge s := by
            have hmem : td.inEdge s ∈ (td.trailOf s).image td.inEdge ∩ td.Estart :=
              Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hst_mem⟩
            rw [(td.startEdge_spec hp_tr).1, Finset.mem_singleton] at hmem; exact hmem.symm
          have hlbl := (hsp.2.1 (td.trailOf s) (Finset.mem_inter.mpr ⟨hτg, hp_tr⟩)).1
          have hblock := (td.resLabel_eq_some_iff hq6).mp hlbl
          have hBeq : td.startBlock (td.trailOf s) = p'.2 := by rcases hblock.2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
          have hQ2eq := hQ2_uniq (td.startBlock (td.trailOf s)) (Finset.mem_sdiff.mp (td.startBlock_spec hp_tr).1).1 (hst_eq ▸ (td.startBlock_spec hp_tr).2.1)
          rw [← hQ2eq, hBeq]; exact Finset.mem_insert_self _ _
      · have h2 := hQ2_uniq s.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 (td.outEdge_mem_t2 hs)
        exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hslot_lbl s (Finset.mem_biUnion.mpr ⟨td.trailOf s, hτg, hsτ⟩)))
    -- Distinct labels `p' ≠ p` have disjoint `T1OfLabel` and `T2OfLabel`!
    by_cases hpp' : p' = p
    · subst hpp'; rcases hdiff with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 hQ2_eq_p'; exact h1 hQ1_eq_p'
    · have hdisj1 : Disjoint (td.T1OfLabel p') (td.T1OfLabel p) := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_insert.mp h1 with rfl | hm1
        · rcases Finset.mem_insert.mp h2 with hAeq | hm2
          · have hr1 := td.excPairs_mem_res hsp.1; have hr2 := td.excPairs_mem_res hp
            have hBeq := td.fourInter_unique_right hq6 hr1.1 hr1.2.1 hr2.2.1 hr1.2.2 (hAeq ▸ hr2.2.2)
            exact hpp' (Prod.ext hAeq hBeq)
          · rcases Finset.mem_image.mp hm2 with ⟨t, ht, hEq⟩
            exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hsp.1).1).2 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
        · rcases Finset.mem_image.mp hm1 with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_insert.mp h2 with hEq | hm2
          · exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht₁).1)
          · rcases Finset.mem_image.mp hm2 with ⟨t₂, ht₂, hEq⟩
            have htt := td.twinPairs_fst_inj (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₁).1 hEq
            subst htt
            rcases (Finset.mem_filter.mp ht₁).2 with ⟨hf1, hl1⟩ | ⟨hfr1, hl1⟩
            · rcases (Finset.mem_filter.mp ht₂).2 with ⟨_, hl2⟩ | ⟨hfr2, _⟩
              · rw [hl1] at hl2; injection hl2 with heq; exact hpp' heq
              · exact (td.mem_freeTwins_iff.mp hfr2).2 (td.mem_fixedTwins_iff.mp hf1).2
            · rcases (Finset.mem_filter.mp ht₂).2 with ⟨hf2, _⟩ | ⟨_, hl2⟩
              · exact (td.mem_freeTwins_iff.mp hfr1).2 (td.mem_fixedTwins_iff.mp hf2).2
              · rw [hl1] at hl2; injection hl2 with heq; exact hpp' heq
      have hdisj2 : Disjoint (td.T2OfLabel p') (td.T2OfLabel p) := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_insert.mp h1 with rfl | hm1
        · rcases Finset.mem_insert.mp h2 with hBeq | hm2
          · have hr1 := td.excPairs_mem_res hsp.1; have hr2 := td.excPairs_mem_res hp
            have hAeq := td.fourInter_unique_left hq6 hr1.1 hr2.1 hr1.2.1 hr1.2.2 (hBeq ▸ hr2.2.2)
            exact hpp' (Prod.ext hAeq hBeq)
          · rcases Finset.mem_image.mp hm2 with ⟨t, ht, hEq⟩
            exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hsp.1).2.1).2 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
        · rcases Finset.mem_image.mp hm1 with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_insert.mp h2 with hEq | hm2
          · exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).2.1).2 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht₁).1)
          · rcases Finset.mem_image.mp hm2 with ⟨t₂, ht₂, hEq⟩
            have htt := td.twinPairs_snd_inj (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₁).1 hEq
            subst htt
            rcases (Finset.mem_filter.mp ht₁).2 with ⟨hf1, hl1⟩ | ⟨hfr1, hl1⟩
            · rcases (Finset.mem_filter.mp ht₂).2 with ⟨_, hl2⟩ | ⟨hfr2, _⟩
              · rw [hl1] at hl2; injection hl2 with heq; exact hpp' heq
              · exact (td.mem_freeTwins_iff.mp hfr2).2 (td.mem_fixedTwins_iff.mp hf1).2
            · rcases (Finset.mem_filter.mp ht₂).2 with ⟨hf2, _⟩ | ⟨_, hl2⟩
              · exact (td.mem_freeTwins_iff.mp hfr1).2 (td.mem_fixedTwins_iff.mp hf2).2
              · rw [hl1] at hl2; injection hl2 with heq; exact hpp' heq
      rcases hdiff with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisj1 hQ1_eq_p' h1
      · exact Finset.disjoint_left.mp hdisj2 hQ2_eq_p' h2
  exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hg_none⟩, he_g⟩

set_option maxHeartbeats 600000 in
/-- Inside any label-`0` group `g`, the number of non-excluded crossings of `p` in `groupTrailEdges g`
is at most `B_p(g) - u_p(g)`! -/
lemma cutNonExcl_inter_group_le (hq6 : q = 6)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    (hg0 : td.groupLabel g = none) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) :
    (td.cutNonExcl p ∩ td.groupTrailEdges g).card ≤ td.BLbl g (some p) - td.uP g p := by
  -- Cover `cutNonExcl p ∩ groupTrailEdges g` by 4 sets:
  -- 1. `endEdge τ` for `τ ∈ g ∩ pathTrails` with `endLabel = some p`, not marked, no sharedPt (`card = jPosP - hPosP - uPosP`)
  -- 2. `startEdge τ` for `τ ∈ g ∩ pathTrails` with `startLabel = some p`, not marked, no sharedPt (`card = jNegP - hNegP - uNegP`)
  -- 3. `inEdge s` for `s ∈ g.biUnion id ∩ fixedSlots` with `twinLabel s.1 = some p` (`card ≤ f_p`)
  -- 4. `outEdge s` for `s ∈ g.biUnion id ∩ fixedSlots` with `twinLabel s.1 = some p` (`card ≤ f_p`)
  let S1 := ((g ∩ td.pathTrails).filter (fun τ =>
    td.endLabel τ = some p ∧ td.endEdge τ ∉ td.M1Q6 ∧ ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)).image td.endEdge
  let S2 := ((g ∩ td.pathTrails).filter (fun τ =>
    td.startLabel τ = some p ∧ td.startEdge τ ∉ td.M2Q6 ∧ ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)).image td.startEdge
  let Fset := (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = some p)
  let S3 := Fset.image td.inEdge
  let S4 := Fset.image td.outEdge
  have hcov : td.cutNonExcl p ∩ td.groupTrailEdges g ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨heNE, heG⟩
    rcases td.mem_cutNonExcl_iff.mp heNE with ⟨heAll, heNotExcl⟩
    rcases Finset.mem_biUnion.mp heG with ⟨s, hsG, hse⟩
    rcases Finset.mem_biUnion.mp hsG with ⟨τ, hτg, hsτ⟩
    have hτt := td.trailGroups_sub_trails hg hτg
    have hs := td.trails_sub_slots hτt hsτ
    -- Helper: if `e ∈ cliqueEdges Q` for `Q ∈ T1OfLabel p` (resp. `T2OfLabel p`), check where `Q` comes from!
    have hslot_fix : ∀ s' ∈ g.biUnion id, s'.1 ∈ td.twinOfLabel p → s' ∈ Fset := by
      intro s' hs' htl
      rcases Finset.mem_biUnion.mp hs' with ⟨τ', hτ'g, hs'τ'⟩
      have hss' := td.trails_sub_slots (td.trailGroups_sub_trails hg hτ'g) hs'τ'
      rcases (Finset.mem_filter.mp htl).2 with ⟨hfixt, htlbl⟩ | ⟨hfr, hgl⟩
      · have hnotfr : s'.1 ∉ td.freeTwins := fun h => (td.mem_freeTwins_iff.mp h).2 (td.mem_fixedTwins_iff.mp hfixt).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hs', Finset.mem_filter.mpr ⟨hss', hnotfr⟩⟩, htlbl⟩
      · exfalso
        have hg_eq : td.compTrails s'.1 = g := by
          rcases Finset.mem_union.mp hg with hfree | hfix
          · rcases Finset.mem_image.mp hfree with ⟨t₀, _, rfl⟩
            have hsf' : s' ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hss', hfr⟩
            have hmem := td.mem_compTrails_iff.mp hτ'g
            have hτ'eq : td.trailOf s' = τ' := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem.1).1 with ⟨s₀, hs₀, rfl⟩
              exact (td.trailOf_eq_iff hss' hs₀).mpr (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs'τ').2)
            exact (td.compTrails_eq_of_reach (hmem.2.tail
              ⟨s', hsf', Or.inr ⟨congrArg Sum.inr hτ'eq.symm, rfl⟩⟩)).symm
          · rcases Finset.mem_image.mp hfix with ⟨τ₀, hτ₀fix, rfl⟩
            rw [Finset.mem_singleton] at hτ'g; subst hτ'g
            exact absurd ⟨s', Finset.mem_inter.mpr ⟨hs'τ', Finset.mem_filter.mpr ⟨hss', hfr⟩⟩⟩ (Finset.mem_filter.mp hτ₀fix).2
        rw [hg_eq, hg0] at hgl; cases hgl
    -- Unique cliques `Q₁ ∈ T₁, Q₂ ∈ T₂` containing `e`:
    have heE : e ∈ E := by
      rcases Finset.mem_union.mp heAll with h1 | h2
      · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h1).1 with ⟨Q, hQ, heQ⟩
        exact td.hT₁.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, td.T1OfLabel_sub_T1 hp hQ, heQ⟩
      · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1 with ⟨Q, hQ, heQ⟩
        exact td.hT₂.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, td.T2OfLabel_sub_T2 hp hQ, heQ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hse
    rcases hse with rfl | rfl
    · -- `e = inEdge s`: `T₁`-side is `s.1.1`!
      rcases Finset.mem_union.mp heAll with hPos | hNeg
      · -- `inEdge s ∈ cutPos p`, so `s.1.1 ∈ T1OfLabel p`, hence `s ∈ Fset`, hence `e ∈ S3`!
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hPos).1 with ⟨Q, hQ, heQ⟩
        have hQeq : Q = s.1.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (td.hT₁.2.2 Q (td.T1OfLabel_sub_T1 hp hQ) s.1.1
            (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 hne) heQ (td.inEdge_mem_t1 hs)
        have hs_lbl : s.1 ∈ td.twinOfLabel p := by
          rw [hQeq] at hQ
          rcases Finset.mem_insert.mp hQ with hEq | himg
          · exact absurd (hEq ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1) (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2
          · rcases Finset.mem_image.mp himg with ⟨t', ht', hEq⟩
            exact (td.twinPairs_fst_inj (Finset.mem_filter.mp ht').1 (td.mem_slots_iff.mp hs).1 hEq) ▸ ht'
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hslot_fix s hsG hs_lbl)))
      · -- `inEdge s ∈ cutNeg p`, so `Q₂ ∈ T2OfLabel p`! Either `Q₂ = p.2` (`e ∈ S2`) or `Q₂ = s'.1.2` (`e = outEdge s' ∈ S4`)!
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hNeg).1 with ⟨Q₂, hQ₂, heQ₂⟩
        rcases Finset.mem_insert.mp hQ₂ with rfl | himg
        · -- `Q₂ = p.2 ∈ R₂`, so `inEdge s ∈ Estart` and `τ ∈ pathTrails` with `startEdge τ = inEdge s`!
          have hst_mem : td.inEdge s ∈ td.Estart := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.2, (td.excPairs_mem_res hp).2.1, heQ₂⟩, ?_⟩
            intro hpos; rcases Finset.mem_biUnion.mp hpos with ⟨A, hAR1, heA⟩
            have hEq : A = s.1.1 := by
              by_contra hne
              exact Finset.disjoint_left.mp (td.hT₁.2.2 A (Finset.mem_sdiff.mp hAR1).1 s.1.1
                (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 hne) heA (td.inEdge_mem_t1 hs)
            exact (Finset.mem_sdiff.mp hAR1).2 (hEq ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1)
          have hτp : τ ∈ td.pathTrails := Finset.mem_filter.mpr ⟨hτt, ⟨td.inEdge s, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hst_mem⟩⟩⟩
          have hsteq : td.startEdge τ = td.inEdge s := by
            have hm : td.inEdge s ∈ τ.image td.inEdge ∩ td.Estart := Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hst_mem⟩
            rw [(td.startEdge_spec hτp).1, Finset.mem_singleton] at hm; exact hm.symm
          have hsb : td.startBlock τ = p.2 := ((td.startBlock_spec hτp).2.2 p.2 (td.excPairs_mem_res hp).2.1 (hsteq.symm ▸ heQ₂)).symm
          have hsl : td.startLabel τ = some p := (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inr ⟨rfl, hsb⟩⟩
          have hnotM2 : td.startEdge τ ∉ td.M2Q6 := fun hM2 => by
            rcases Finset.mem_biUnion.mp hM2 with ⟨B, hB, heB⟩
            have hBeq : B = p.2 := by
              have hcl := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
              have heclB : td.startEdge τ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hcl).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hcl).2⟩
              exact ((td.startBlock_spec hτp).2.2 B hB heclB).trans hsb
            exact heNotExcl (Or.inl (Finset.mem_union_right _ (hsteq ▸ hBeq ▸ heB)))
          have hnotSh : ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ := fun h => heNotExcl (Or.inr (hsteq ▸ h))
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hτg, hτp⟩, hsl, hnotM2, hnotSh⟩, hsteq⟩)))
        · -- `Q₂ = t'.2` for `t' ∈ twinOfLabel p`: find `w' ∈ body t'` with `outEdge (t', w') = inEdge s`!
          rcases Finset.mem_image.mp himg with ⟨t', ht', rfl⟩
          have ht'p := (Finset.mem_filter.mp ht').1
          have han : td.apexNeg t' ∈ td.inEdge s := by
            by_contra hnotn
            have hsub : td.inEdge s ⊆ body t' := fun x hx => by
              have hx2 := (mem_cliqueEdges_iff.mp heQ₂).1 hx
              rw [td.t2_eq_insert_apexNeg ht'p, Finset.mem_insert] at hx2
              exact hx2.resolve_left (fun h => hnotn (h ▸ hx))
            have hEq : t'.1 = s.1.1 := by
              by_contra hne
              exact Finset.disjoint_left.mp (td.hT₁.2.2 t'.1 (Finset.mem_product.mp (Finset.mem_filter.mp ht'p).1).1
                s.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).1 hne)
                (mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heQ₂).2⟩) (td.inEdge_mem_t1 hs)
            have htt' := td.twinPairs_fst_inj ht'p (td.mem_slots_iff.mp hs).1 hEq
            subst htt'; exact td.apexPos_notMem_body ht'p (hsub (by simp [inEdge]))
          obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem han, (mem_cliqueEdges_iff.mp heQ₂).2])
          have hw'_er : w' ∈ (td.inEdge s).erase (td.apexNeg t') := by rw [hw']; simp
          rcases Finset.mem_erase.mp hw'_er with ⟨hw'ne, hw'e⟩
          have hw'b : w' ∈ body t' := by
            have hw2 := (mem_cliqueEdges_iff.mp heQ₂).1 hw'e
            rw [td.t2_eq_insert_apexNeg ht'p, Finset.mem_insert] at hw2; exact hw2.resolve_left hw'ne
          have heq' : td.outEdge (t', w') = td.inEdge s := by
            ext z; simp only [outEdge, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl); exact han; exact hw'e
            · intro hz; by_cases hza : z = td.apexNeg t'; exact Or.inl hza
              have : z ∈ (td.inEdge s).erase (td.apexNeg t') := Finset.mem_erase.mpr ⟨hza, hz⟩
              rw [hw', Finset.mem_singleton] at this; exact Or.inr this
          have hs' : (t', w') ∈ td.slots := td.mem_slots_iff.mpr ⟨ht'p, hw'b⟩
          have hs'τ : (t', w') ∈ τ := by
            rcases Finset.mem_image.mp hτt with ⟨s₀, hs₀, rfl⟩
            exact td.mem_trailOf_iff.mpr ⟨hs', Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hsτ).2
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hs', hs, heq'⟩))⟩
          have hs'G : (t', w') ∈ g.biUnion id := Finset.mem_biUnion.mpr ⟨τ, hτg, hs'τ⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t', w'), hslot_fix (t', w') hs'G ht', heq'⟩)
    · -- `e = outEdge s`: `T₂`-side is `s.1.2`!
      rcases Finset.mem_union.mp heAll with hPos | hNeg
      · -- `outEdge s ∈ cutPos p`, so `Q₁ ∈ T1OfLabel p`! Either `Q₁ = p.1` (`e ∈ S1`) or `Q₁ = s'.1.1` (`e = inEdge s' ∈ S3`)!
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hPos).1 with ⟨Q₁, hQ₁, heQ₁⟩
        rcases Finset.mem_insert.mp hQ₁ with rfl | himg
        · have hend_mem : td.outEdge s ∈ td.Eend := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p.1, (td.excPairs_mem_res hp).1, heQ₁⟩, ?_⟩
            intro hneg; rcases Finset.mem_biUnion.mp hneg with ⟨B, hBR2, heB⟩
            have hEq : B = s.1.2 := by
              by_contra hne
              exact Finset.disjoint_left.mp (td.hT₂.2.2 B (Finset.mem_sdiff.mp hBR2).1 s.1.2
                (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 hne) heB (td.outEdge_mem_t2 hs)
            exact (Finset.mem_sdiff.mp hBR2).2 (hEq ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1)
          have hτp : τ ∈ td.pathTrails := by
            refine Finset.mem_filter.mpr ⟨hτt, ?_⟩
            by_contra hnotP
            have hcyc : τ ∈ td.cycleTrails := Finset.mem_filter.mpr ⟨hτt, hnotP⟩
            have hmem_in : td.outEdge s ∈ τ.image td.inEdge := (td.cycleTrail_in_eq_out hcyc) ▸ Finset.mem_image_of_mem _ hsτ
            rcases Finset.mem_image.mp hmem_in with ⟨s', hs'τ', heq'⟩
            have hs' := td.trails_sub_slots hτt hs'τ'
            have hEq : s'.1.1 = p.1 := by
              by_contra hne
              exact Finset.disjoint_left.mp (td.hT₁.2.2 s'.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs').1).1).1
                p.1 (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).1 hne) (heq' ▸ td.inEdge_mem_t1 hs') heQ₁
            exact (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).1).2 (hEq ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs').1)
          have hendeq : td.endEdge τ = td.outEdge s := by
            have hm : td.outEdge s ∈ τ.image td.outEdge ∩ td.Eend := Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hsτ, hend_mem⟩
            rw [(td.endEdge_spec hτp).1, Finset.mem_singleton] at hm; exact hm.symm
          have heb : td.endBlock τ = p.1 := ((td.endBlock_spec hτp).2.2 p.1 (td.excPairs_mem_res hp).1 (hendeq.symm ▸ heQ₁)).symm
          have hel : td.endLabel τ = some p := (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inl ⟨rfl, heb⟩⟩
          have hnotM1 : td.endEdge τ ∉ td.M1Q6 := fun hM1 => by
            rcases Finset.mem_biUnion.mp hM1 with ⟨A, hA, heA⟩
            have hAeq : A = p.1 := by
              have hcl := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
              have heclA : td.endEdge τ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hcl).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hcl).2⟩
              exact ((td.endBlock_spec hτp).2.2 A hA heclA).trans heb
            exact heNotExcl (Or.inl (Finset.mem_union_left _ (hendeq ▸ hAeq ▸ heA)))
          have hnotSh : ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ := fun h => heNotExcl (Or.inr (hendeq ▸ h))
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hτg, hτp⟩, hel, hnotM1, hnotSh⟩, hendeq⟩)))
        · rcases Finset.mem_image.mp himg with ⟨t', ht', rfl⟩
          have ht'p := (Finset.mem_filter.mp ht').1
          have hap : td.apexPos t' ∈ td.outEdge s := by
            by_contra hnotp
            have hsub : td.outEdge s ⊆ body t' := fun x hx => by
              have hx1 := (mem_cliqueEdges_iff.mp heQ₁).1 hx
              rw [td.t1_eq_insert_apexPos ht'p, Finset.mem_insert] at hx1
              exact hx1.resolve_left (fun h => hnotp (h ▸ hx))
            have hEq : t'.2 = s.1.2 := by
              by_contra hne
              exact Finset.disjoint_left.mp (td.hT₂.2.2 t'.2 (Finset.mem_product.mp (Finset.mem_filter.mp ht'p).1).2
                s.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 hne)
                (mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heQ₁).2⟩) (td.outEdge_mem_t2 hs)
            have htt' := td.twinPairs_snd_inj ht'p (td.mem_slots_iff.mp hs).1 hEq
            subst htt'; exact td.apexNeg_notMem_body ht'p (hsub (by simp [outEdge]))
          obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hap, (mem_cliqueEdges_iff.mp heQ₁).2])
          have hw'_er : w' ∈ (td.outEdge s).erase (td.apexPos t') := by rw [hw']; simp
          rcases Finset.mem_erase.mp hw'_er with ⟨hw'ne, hw'e⟩
          have hw'b : w' ∈ body t' := by
            have hw1 := (mem_cliqueEdges_iff.mp heQ₁).1 hw'e
            rw [td.t1_eq_insert_apexPos ht'p, Finset.mem_insert] at hw1; exact hw1.resolve_left hw'ne
          have heq' : td.inEdge (t', w') = td.outEdge s := by
            ext z; simp only [inEdge, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl); exact hap; exact hw'e
            · intro hz; by_cases hza : z = td.apexPos t'; exact Or.inl hza
              have : z ∈ (td.outEdge s).erase (td.apexPos t') := Finset.mem_erase.mpr ⟨hza, hz⟩
              rw [hw', Finset.mem_singleton] at this; exact Or.inr this
          have hs' : (t', w') ∈ td.slots := td.mem_slots_iff.mpr ⟨ht'p, hw'b⟩
          have hs'τ : (t', w') ∈ τ := by
            rcases Finset.mem_image.mp hτt with ⟨s₀, hs₀, rfl⟩
            exact td.mem_trailOf_iff.mpr ⟨hs', Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hsτ).2
              (Relation.EqvGen.rel _ _ ⟨hs, hs', heq'.symm⟩)⟩
          have hs'G : (t', w') ∈ g.biUnion id := Finset.mem_biUnion.mpr ⟨τ, hτg, hs'τ⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t', w'), hslot_fix (t', w') hs'G ht', heq'⟩))
      · -- `outEdge s ∈ cutNeg p`, so `s.1.2 ∈ T2OfLabel p`, hence `s ∈ Fset`, hence `e ∈ S4`!
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hNeg).1 with ⟨Q, hQ, heQ⟩
        have hQeq : Q = s.1.2 := by
          by_contra hne
          exact Finset.disjoint_left.mp (td.hT₂.2.2 Q (td.T2OfLabel_sub_T2 hp hQ) s.1.2
            (Finset.mem_product.mp (Finset.mem_filter.mp (td.mem_slots_iff.mp hs).1).1).2 hne) heQ (td.outEdge_mem_t2 hs)
        have hs_lbl : s.1 ∈ td.twinOfLabel p := by
          rw [hQeq] at hQ
          rcases Finset.mem_insert.mp hQ with hEq | himg
          · exact absurd (hEq ▸ Finset.mem_image_of_mem _ (td.mem_slots_iff.mp hs).1) (Finset.mem_sdiff.mp (td.excPairs_mem_res hp).2.1).2
          · rcases Finset.mem_image.mp himg with ⟨t', ht', hEq⟩
            exact (td.twinPairs_snd_inj (Finset.mem_filter.mp ht').1 (td.mem_slots_iff.mp hs).1 hEq) ▸ ht'
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hslot_fix s hsG hs_lbl))
  -- Now bound `|(S1 ∪ S2 ∪ S3 ∪ S4)| ≤ |S1| + |S2| + |S3| + |S4| ≤ BLbl g (some p) - uP g p`!
  have hS1 : S1.card ≤ td.jPosLbl g (some p) - td.hPosLbl g (some p) - td.uPosP g p := by
    refine Finset.card_image_le.trans ?_
    have hdisj : Disjoint
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6))
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, heM⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, y, hy, hye⟩
      rcases Finset.mem_biUnion.mp heM with ⟨A, hA, heA⟩
      have hsub := (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hA).1 heA)).1
      have hmem : y ∈ labelSetQ6 p \ td.privSetQ6 p := by
        dsimp only [sharedPtOpt] at hy; split_ifs at hy with hne
        · injection hy with heq; subst heq; exact Classical.choose_spec hne
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, (Finset.mem_inter.mp (hsub hye)).2⟩))
    have hsub : (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∉ td.M1Q6 ∧ ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ) =
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p)) \
        (((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) ∪
         ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ))) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, fun h => h.elim (fun ha => h3 ha.2.2) (fun hb => h4 hb.2.2)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun ha => h3 (Or.inl ⟨h1, h2, ha⟩), fun hb => h3 (Or.inr ⟨h1, h2, hb⟩)⟩
    have hUsub : ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) ∪
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) ⊆
        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) :=
      Finset.union_subset (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
    have hpos_le : td.hPosLbl g (some p) + td.uPosP g p ≤ td.jPosLbl g (some p) := by
      have hle := Finset.card_le_card hUsub
      rw [Finset.card_union_of_disjoint hdisj] at hle; exact hle
    rw [hsub, Finset.card_sdiff_of_subset hUsub, Finset.card_union_of_disjoint hdisj]
    dsimp only [jPosLbl, hPosLbl, uPosP] at hpos_le ⊢; omega
  have hS1_sum : S1.card + td.hPosLbl g (some p) + td.uPosP g p ≤ td.jPosLbl g (some p) := by
    have hdisj : Disjoint
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6))
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, heM⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, y, hy, hye⟩
      rcases Finset.mem_biUnion.mp heM with ⟨A, hA, heA⟩
      have hsub := (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hA).1 heA)).1
      have hmem : y ∈ labelSetQ6 p \ td.privSetQ6 p := by
        dsimp only [sharedPtOpt] at hy; split_ifs at hy with hne
        · injection hy with heq; subst heq; exact Classical.choose_spec hne
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, (Finset.mem_inter.mp (hsub hye)).2⟩))
    have hUsub : ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) ∪
        ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.endEdge τ)) ⊆
        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) :=
      Finset.union_subset (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
    have hle := Finset.card_le_card hUsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    change td.hPosLbl g (some p) + td.uPosP g p ≤ td.jPosLbl g (some p) at hle
    omega
  have hS2 : S2.card + td.hNegLbl g (some p) + td.uNegP g p ≤ td.jNegLbl g (some p) := by
    have hdisj : Disjoint
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6))
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, heM⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, y, hy, hye⟩
      rcases Finset.mem_biUnion.mp heM with ⟨B, hB, heB⟩
      have hsub := (mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hB).1 heB)).1
      have hmem : y ∈ labelSetQ6 p \ td.privSetQ6 p := by
        dsimp only [sharedPtOpt] at hy; split_ifs at hy with hne
        · injection hy with heq; subst heq; exact Classical.choose_spec hne
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, (Finset.mem_inter.mp (hsub hye)).2⟩))
    have hsub : (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∉ td.M2Q6 ∧ ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ) =
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p)) \
        (((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)) ∪
         ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ))) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, fun h => h.elim (fun ha => h3 ha.2.2) (fun hb => h4 hb.2.2)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun ha => h3 (Or.inl ⟨h1, h2, ha⟩), fun hb => h3 (Or.inr ⟨h1, h2, hb⟩)⟩
    have hUsub : ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)) ∪
        ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)) ⊆
        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) :=
      Finset.union_subset (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
    have hcard : S2.card ≤ ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∉ td.M2Q6 ∧ ¬ ∃ y, td.sharedPtOpt p = some y ∧ y ∈ td.startEdge τ)).card :=
      Finset.card_image_le
    have hle := Finset.card_le_card hUsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    rw [hsub, Finset.card_sdiff_of_subset hUsub, Finset.card_union_of_disjoint hdisj] at hcard
    change td.hNegLbl g (some p) + td.uNegP g p ≤ td.jNegLbl g (some p) at hle
    change S2.card ≤ td.jNegLbl g (some p) - (td.hNegLbl g (some p) + td.uNegP g p) at hcard
    omega
  have hS3 : S3.card ≤ td.fLbl g (some p) := Finset.card_image_le
  have hS4 : S4.card ≤ td.fLbl g (some p) := Finset.card_image_le
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
  dsimp only [BLbl, jLbl, hLbl, uP]
  omega

/-- Global capped cut bound summed over all label-`0` groups:
  `∑ p ∈ excPairsQ6, min (demandQ6 p) |cutNonExcl p| ≤ ∑_{g label 0} ∑ p ∈ excPairsQ6, min (demandQ6 p) (B_p(g) - u_p(g))`! -/
lemma sum_capped_cuts_le_zero_groups (hq6 : q = 6) (hb : 0 < td.b) :
    (∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.cutNonExcl p).card) ≤
      ∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none),
        ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  have hcov := td.cutNonExcl_sub_biUnion_zero_groups hq6 hb hp
  have hcard : (td.cutNonExcl p).card ≤
      ∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none), (td.cutNonExcl p ∩ td.groupTrailEdges g).card := by
    have heq : td.cutNonExcl p = (td.trailGroups.filter (fun g => td.groupLabel g = none)).biUnion
        (fun g => td.cutNonExcl p ∩ td.groupTrailEdges g) := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro he; rcases Finset.mem_biUnion.mp (hcov he) with ⟨g, hg, heg⟩; exact ⟨g, hg, he, heg⟩
      · rintro ⟨_, _, he, _⟩; exact he
    conv_lhs => rw [heq]
    exact Finset.card_biUnion_le
  -- Subadditivity of `min D (∑ a_g) ≤ ∑ min D a_g`!
  have hmin_sub : ∀ (S : Finset (Finset (Finset ((Finset V × Finset V) × V)))) (a : _ → ℕ) (D : ℕ),
      min D (∑ g ∈ S, a g) ≤ ∑ g ∈ S, min D (a g) := by
    intro S a D
    induction S using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      omega
  calc min (td.demandQ6 p) (td.cutNonExcl p).card
      ≤ min (td.demandQ6 p) (∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none),
          (td.cutNonExcl p ∩ td.groupTrailEdges g).card) := min_le_min_left _ hcard
    _ ≤ ∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none),
          min (td.demandQ6 p) (td.cutNonExcl p ∩ td.groupTrailEdges g).card := hmin_sub _ _ _
    _ ≤ ∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none),
          min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) :=
        Finset.sum_le_sum fun g hg => min_le_min_left _
          (td.cutNonExcl_inter_group_le hq6 (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2 hp)

/-! ### Per-Group Local Budget at `q = 6` (`d = 5`, Paper Lines 542–572) -/

/-- Helper: `group_mod_d_eq` specialized to `q = 6` (`ZMod 5`). -/
lemma group_mod5_eq (hq6 : q = 6) {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    (x : V) :
    (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ZMod 5) -
    (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5) =
    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) := by
  have hd5 : td.d = 5 := by dsimp [TradeData.d]; omega
  have h := td.group_mod_d_eq hg x
  -- Transport along `hd5 : td.d = 5`!
  have hcast : ∀ (n : ℕ) (a b c d : ℕ), n = 5 →
      ((a : ZMod n) - (b : ZMod n) = (c : ZMod n) - (d : ZMod n)) →
      ((a : ZMod 5) - (b : ZMod 5) = (c : ZMod 5) - (d : ZMod 5)) := by
    rintro n a b c d rfl h'; exact h'
  apply hcast td.d _ _ _ _ hd5
  simp only [Finset.sum_sub_distrib, Finset.sum_boole] at h
  exact h

/-- Sum of `B_lbl(g)` over `none` and all `p ∈ excPairsQ6` equals `2 * k(g) - H(g) + 2 * F(g)`! -/
lemma sum_BLbl_eq (hq6 : q = 6) {g : Finset (Finset ((Finset V × Finset V) × V))} :
    td.BLbl g none + (∑ p ∈ td.excPairsQ6, td.BLbl g (some p)) +
      (td.hLbl g none + ∑ p ∈ td.excPairsQ6, td.hLbl g (some p)) =
      2 * (g ∩ td.pathTrails).card + 2 * (g.biUnion id ∩ td.fixedSlots).card := by
  have hjPos : td.jPosLbl g none + ∑ p ∈ td.excPairsQ6, td.jPosLbl g (some p) = (g ∩ td.pathTrails).card :=
    td.card_filter_option_sum (g ∩ td.pathTrails) td.endLabel fun _ _ p hp => ((td.resLabel_eq_some_iff hq6).mp hp).1
  have hjNeg : td.jNegLbl g none + ∑ p ∈ td.excPairsQ6, td.jNegLbl g (some p) = (g ∩ td.pathTrails).card :=
    td.card_filter_option_sum (g ∩ td.pathTrails) td.startLabel fun _ _ p hp => ((td.resLabel_eq_some_iff hq6).mp hp).1
  have hfAll : td.fLbl g none + ∑ p ∈ td.excPairsQ6, td.fLbl g (some p) = (g.biUnion id ∩ td.fixedSlots).card :=
    td.card_filter_option_sum (g.biUnion id ∩ td.fixedSlots) (fun s => td.twinLabel s.1) fun s hs p hp =>
      ((td.twinLabel_eq_some_iff hq6 (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1).1).mp hp).1
  have hsumB : (∑ p ∈ td.excPairsQ6, td.BLbl g (some p)) + (∑ p ∈ td.excPairsQ6, td.hLbl g (some p)) =
      (∑ p ∈ td.excPairsQ6, td.jLbl g (some p)) + 2 * (∑ p ∈ td.excPairsQ6, td.fLbl g (some p)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hle := td.hLbl_le_jLbl g (some p)
    dsimp only [BLbl]; omega
  have hB0 : td.BLbl g none + td.hLbl g none = td.jLbl g none + 2 * td.fLbl g none := by
    have hle := td.hLbl_le_jLbl g none
    dsimp only [BLbl]; omega
  have hjSum : (∑ p ∈ td.excPairsQ6, td.jLbl g (some p)) =
      (∑ p ∈ td.excPairsQ6, td.jPosLbl g (some p)) + (∑ p ∈ td.excPairsQ6, td.jNegLbl g (some p)) :=
    Finset.sum_add_distrib
  dsimp only [jLbl] at hB0
  omega

/-- Helper: sum of `hLbl g` over ALL labels equals marked terminals in `g`! -/
lemma sum_hLbl_eq_marked (hq6 : q = 6) (g : Finset (Finset ((Finset V × Finset V) × V))) :
    td.hLbl g none + (∑ p ∈ td.excPairsQ6, td.hLbl g (some p)) =
      ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)).card +
      ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)).card := by
  have hpart : ∀ (S : Finset (Finset ((Finset V × Finset V) × V))) (lbl : _ → Option (Finset V × Finset V)),
      (∀ τ ∈ S, ∀ p, lbl τ = some p → p ∈ td.excPairsQ6) →
      (S.filter (fun τ => lbl τ = none)).card + ∑ p ∈ td.excPairsQ6, (S.filter (fun τ => lbl τ = some p)).card = S.card := by
    intro S lbl hmem
    have hdisj : Set.PairwiseDisjoint (↑td.excPairsQ6 : Set _) (fun p => S.filter (fun τ => lbl τ = some p)) := by
      intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; injection this with heq; exact hne heq
    rw [← Finset.card_biUnion hdisj]
    have hd0 : Disjoint (S.filter (fun τ => lbl τ = none)) (td.excPairsQ6.biUnion (fun p => S.filter (fun τ => lbl τ = some p))) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hp⟩
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hp).2; cases this
    rw [← Finset.card_union_of_disjoint hd0]
    congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (⟨ha, _⟩ | ⟨_, _, ha, _⟩) <;> exact ha
    · intro ha
      cases hl : lbl a with
      | none => exact Or.inl ⟨ha, rfl⟩
      | some p => exact Or.inr ⟨p, hmem a ha p hl, ha, rfl⟩
  have h1 := hpart ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)) td.endLabel
    fun _ _ p hp => ((td.resLabel_eq_some_iff hq6).mp hp).1
  have h2 := hpart ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)) td.startLabel
    fun _ _ p hp => ((td.resLabel_eq_some_iff hq6).mp hp).1
  have hf1 : ∀ lbl, ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)).filter (fun τ => td.endLabel τ = lbl) =
      (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = lbl ∧ td.endEdge τ ∈ td.M1Q6) := by
    intro lbl; ext τ; simp only [Finset.mem_filter]; tauto
  have hf2 : ∀ lbl, ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)).filter (fun τ => td.startLabel τ = lbl) =
      (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = lbl ∧ td.startEdge τ ∈ td.M2Q6) := by
    intro lbl; ext τ; simp only [Finset.mem_filter]; tauto
  simp only [hf1] at h1; simp only [hf2] at h2
  have hsum : (∑ p ∈ td.excPairsQ6, td.hLbl g (some p)) =
      (∑ p ∈ td.excPairsQ6, td.hPosLbl g (some p)) + (∑ p ∈ td.excPairsQ6, td.hNegLbl g (some p)) :=
    Finset.sum_add_distrib
  dsimp only [hLbl, hPosLbl, hNegLbl] at hsum ⊢; omega

/-- Helper: if `x` is a singleton of residual block `A ∈ R₁` (resp. `B ∈ R₂`), then NO `startEdge` (resp. `endEdge`)
contains `x`, and EVERY `endEdge` (resp. `startEdge`) containing `x` has `endBlock = A` (resp. `startBlock = B`)! -/
lemma singleton_terminal_sides {side : Bool} {Q : Finset V} (hQ : Q ∈ td.sideBlocks side)
    {x : V} (hxQ : x ∈ Q) (hxS : x ∈ td.singletons) :
    (side = true → (∀ τ ∈ td.pathTrails, x ∉ td.startEdge τ) ∧
      (∀ τ ∈ td.pathTrails, x ∈ td.endEdge τ → td.endBlock τ = Q)) ∧
    (side = false → (∀ τ ∈ td.pathTrails, x ∉ td.endEdge τ) ∧
      (∀ τ ∈ td.pathTrails, x ∈ td.startEdge τ → td.startBlock τ = Q)) := by
  have hc := (Finset.mem_filter.mp hxS).2
  constructor
  · rintro rfl
    refine ⟨fun τ hτ hxst => ?_, fun τ hτ hxend => ?_⟩
    · have hB := (td.startBlock_spec hτ).1
      have hxB := (mem_cliqueEdges_iff.mp (td.startBlock_spec hτ).2.1).1 hxst
      have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
      have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨td.startBlock τ, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
      omega
    · have hA := (td.endBlock_spec hτ).1
      have hxA := (mem_cliqueEdges_iff.mp (td.endBlock_spec hτ).2.1).1 hxend
      by_contra hne
      have hsub : ({td.endBlock τ, Q} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun R hR => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hA, hxA⟩
        · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega
  · rintro rfl
    refine ⟨fun τ hτ hxend => ?_, fun τ hτ hxst => ?_⟩
    · have hA := (td.endBlock_spec hτ).1
      have hxA := (mem_cliqueEdges_iff.mp (td.endBlock_spec hτ).2.1).1 hxend
      have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨td.endBlock τ, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
      omega
    · have hB := (td.startBlock_spec hτ).1
      have hxB := (mem_cliqueEdges_iff.mp (td.startBlock_spec hτ).2.1).1 hxst
      by_contra hne
      have hsub : ({td.startBlock τ, Q} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun R hR => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hB, hxB⟩
        · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega

/-- Helper: If `hLbl g none ≥ 1`, then `4 ≤ BLbl g none`! (Paper line 564: Label 0 check.) -/
lemma B0_ge_four_of_h0_pos (hq6 : q = 6)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    (hh0 : 1 ≤ td.hLbl g none) : 4 ≤ td.BLbl g none := by
  by_cases hf2 : 2 ≤ td.fLbl g none
  · dsimp only [BLbl]; omega
  · -- Extract a marked label-`0` terminal `e = {x₁, x₂}` (either in `M1Q6` or `M2Q6`), belonging to a label-`0` block `Q`!
    -- Both `x₁ ≠ x₂` are singletons of `Q`, NOT in `labelSetQ6 p` for ANY `p ∈ excPairsQ6`!
    -- Helper symmetric on side:
    have hside_case : ∀ (side : Bool) (Q : Finset V) (e₀ : Finset V),
        Q ∈ td.sideBlocks side → td.resLabel side Q = none → e₀ ∈ td.markEdgesQ6 Q →
        (∃ τ ∈ g ∩ td.pathTrails, (if side then td.endEdge τ else td.startEdge τ) = e₀) →
        4 ≤ td.BLbl g none := by
      intro side Q e₀ hQ hQ0 he₀M hexτ
      have hspec := td.markEdgesQ6_spec hq6 hQ
      have hcl := mem_cliqueEdges_iff.mp (hspec.1 he₀M)
      obtain ⟨x₁, x₂, hne12, rfl⟩ := Finset.card_eq_two.mp hcl.2
      have hx1Q := (Finset.mem_inter.mp (hcl.1 (by simp : x₁ ∈ ({x₁, x₂} : Finset V)))).1
      have hx1S := (Finset.mem_inter.mp (hcl.1 (by simp : x₁ ∈ ({x₁, x₂} : Finset V)))).2
      have hx2Q := (Finset.mem_inter.mp (hcl.1 (by simp : x₂ ∈ ({x₁, x₂} : Finset V)))).1
      have hx2S := (Finset.mem_inter.mp (hcl.1 (by simp : x₂ ∈ ({x₁, x₂} : Finset V)))).2
      -- Neither `x₁` nor `x₂` belongs to `labelSetQ6 p` for any `p ∈ excPairsQ6` (since `Q` has label `none` and `x₁, x₂` are singletons!)
      have hnotExc : ∀ x, x ∈ Q → x ∈ td.singletons → ∀ p ∈ td.excPairsQ6, x ∉ labelSetQ6 p := by
        intro x hxQ hxS p hp hxL
        have hres := td.excPairs_mem_res hp
        have hc := (Finset.mem_filter.mp hxS).2
        rcases Finset.mem_union.mp hxL with hxA | hxB
        · cases side
          · have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hres.1, hxA⟩⟩
            have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
            omega
          · have hEq : Q = p.1 := by
              by_contra hne
              have hsub : ({Q, p.1} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun R hR => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hR; rcases hR with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
                · exact Finset.mem_filter.mpr ⟨hres.1, hxA⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
            have hsome : td.resLabel true Q = some p := (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inl ⟨rfl, hEq⟩⟩
            rw [hQ0] at hsome; cases hsome
        · cases side
          · have hEq : Q = p.2 := by
              by_contra hne
              have hsub : ({Q, p.2} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun R hR => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hR; rcases hR with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hQ, hxQ⟩
                · exact Finset.mem_filter.mpr ⟨hres.2.1, hxB⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
            have hsome : td.resLabel false Q = some p := (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inr ⟨rfl, hEq⟩⟩
            rw [hQ0] at hsome; cases hsome
          · have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hxQ⟩⟩
            have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hres.2.1, hxB⟩⟩
            omega
      -- For `x ∈ {x₁, x₂}`, count `deg_g(x)` (trails in `g ∩ pathTrails` whose `side`-edge hits `x`) and `unmarked_g(x)`!
      let termEdge (τ : Finset ((Finset V × Finset V) × V)) := if side then td.endEdge τ else td.startEdge τ
      let termM := if side then td.M1Q6 else td.M2Q6
      let termLbl (τ : Finset ((Finset V × Finset V) × V)) := if side then td.endLabel τ else td.startLabel τ
      -- Every `τ ∈ g ∩ pathTrails` with `x ∈ termEdge τ` (for `x ∈ {x₁, x₂}`) has `termLbl τ = none`, AND at most 2 have `termEdge τ ∈ termM`!
      have hterm_props : ∀ x, x ∈ Q → x ∈ td.singletons →
          (∀ τ ∈ g ∩ td.pathTrails, x ∈ termEdge τ → termLbl τ = none) ∧
          (((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∈ termM)).card ≤ 2) ∧
          (∀ s ∈ g.biUnion id ∩ td.fixedSlots, td.apexPos s.1 = x ∨ td.apexNeg s.1 = x → td.twinLabel s.1 = none) := by
        intro x hxQ hxS
        have hss := td.singleton_terminal_sides hQ hxQ hxS
        refine ⟨fun τ hτ hxe => ?_, ?_, fun s hs hap => ?_⟩
        · have hτp := (Finset.mem_inter.mp hτ).2
          cases side
          · simp only [termEdge, termLbl, Bool.false_eq_true, ↓reduceIte] at hxe ⊢
            rw [startLabel, (hss.2 rfl).2 τ hτp hxe, hQ0]
          · simp only [termEdge, termLbl, ↓reduceIte] at hxe ⊢
            rw [endLabel, (hss.1 rfl).2 τ hτp hxe, hQ0]
        · -- Map `τ` injectively to `termEdge τ ∈ (markEdgesQ6 Q).filter (x ∈ ·)` (card ≤ 2)!
          have hinj : Set.InjOn termEdge ↑((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∈ termM)) := by
            intro τ₁ h1 τ₂ h2 heq
            rw [Finset.mem_coe] at h1 h2
            have hp1 := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
            have hp2 := (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
            cases side
            · exact td.startEdge_inj hp1 hp2 heq
            · exact td.endEdge_inj hp1 hp2 heq
          have himg : ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∈ termM)).image termEdge ⊆
              (td.markEdgesQ6 Q).filter (x ∈ ·) := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨τ, hτ, rfl⟩
            rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe, heM⟩
            have hτp := (Finset.mem_inter.mp hτg).2
            refine Finset.mem_filter.mpr ⟨?_, hxe⟩
            cases side
            · simp only [termEdge, termM, Bool.false_eq_true, ↓reduceIte] at hxe heM ⊢
              rcases Finset.mem_biUnion.mp heM with ⟨B, hB, heB⟩
              have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
              have heclB : td.startEdge τ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
              have hBeq := ((td.startBlock_spec hτp).2.2 B hB heclB).trans ((hss.2 rfl).2 τ hτp hxe)
              exact hBeq ▸ heB
            · simp only [termEdge, termM, ↓reduceIte] at hxe heM ⊢
              rcases Finset.mem_biUnion.mp heM with ⟨A, hA, heA⟩
              have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
              have heclA : td.endEdge τ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
              have hAeq := ((td.endBlock_spec hτp).2.2 A hA heclA).trans ((hss.1 rfl).2 τ hτp hxe)
              exact hAeq ▸ heA
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans (hspec.2.2 x)
        · by_contra hne
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
          have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1).1
          have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hp
          rcases hap with h1 | h2
          · exact hnotExc x hxQ hxS p hsp.1 (h1 ▸ hsp.2.1)
          · exact hnotExc x hxQ hxS p hsp.1 (h2 ▸ hsp.2.2)
      -- Now split `f0 = 0` vs `f0 = 1`!
      have hdeg_pos : ∀ x, x = x₁ ∨ x = x₂ → 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).card := by
        intro x hx; rcases hexτ with ⟨τ, hτ, heq⟩
        exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, by rw [show termEdge τ = {x₁, x₂} from heq]; rcases hx with rfl | rfl <;> simp⟩⟩
      -- Every unmarked terminal at `x ∈ {x₁, x₂}` contributes to `jLbl g none - hLbl g none`!
      have hunm_sub : ∀ x, x ∈ Q → x ∈ td.singletons →
          ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∉ termM)).card ≤
            td.jLbl g none - td.hLbl g none := by
        intro x hxQ hxS
        have htp := hterm_props x hxQ hxS
        cases side
        · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ ∧ td.startEdge τ ∉ td.M2Q6) ⊆
              ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none)) \
              ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none ∧ td.startEdge τ ∈ td.M2Q6)) := by
            intro τ hτ; rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe, hnotM⟩
            have hl0 := htp.1 τ hτg hxe
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, hl0⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
          have hcard := Finset.card_le_card hsub
          have hUsub : (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none ∧ td.startEdge τ ∈ td.M2Q6) ⊆
              (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none) :=
            fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
          rw [Finset.card_sdiff_of_subset hUsub] at hcard
          change _ ≤ td.jNegLbl g none - td.hNegLbl g none at hcard
          have hp1 := td.hPosLbl_le_jPosLbl g none; have hn1 := td.hNegLbl_le_jNegLbl g none
          dsimp only [termEdge, termM, jLbl, hLbl]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ ∧ td.endEdge τ ∉ td.M1Q6) ⊆
              ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none)) \
              ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none ∧ td.endEdge τ ∈ td.M1Q6)) := by
            intro τ hτ; rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe, hnotM⟩
            have hl0 := htp.1 τ hτg hxe
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, hl0⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
          have hcard := Finset.card_le_card hsub
          have hUsub : (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none ∧ td.endEdge τ ∈ td.M1Q6) ⊆
              (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none) :=
            fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
          rw [Finset.card_sdiff_of_subset hUsub] at hcard
          change _ ≤ td.jPosLbl g none - td.hPosLbl g none at hcard
          have hp1 := td.hPosLbl_le_jPosLbl g none; have hn1 := td.hNegLbl_le_jNegLbl g none
          dsimp only [termEdge, termM, jLbl, hLbl]; simp only [↓reduceIte]; omega
      by_cases hf0 : td.fLbl g none = 0
      · -- `f0 = 0`: BOTH `x₁` and `x₂` have `deg_g ≥ 5`, hence `≥ 3` unmarked terminals EACH, and they are DISJOINT
        -- (the only edge containing both `x₁` and `x₂` is `{x₁, x₂} ∈ termM`!), giving `j0 - h0 ≥ 6 ≥ 4`!
        have hdeg5 : ∀ x, x ∈ Q → x ∈ td.singletons → (x = x₁ ∨ x = x₂) →
            5 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).card := by
          intro x hxQ hxS hxeq
          have hmod := td.group_mod5_eq hq6 hg x
          have htp := hterm_props x hxQ hxS
          have hss := td.singleton_terminal_sides hQ hxQ hxS
          have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
            have h0 := htp.2.2 s (Finset.mem_filter.mp hs).1 (Or.inl (Finset.mem_filter.mp hs).2)
            exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hf0) ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, h0⟩)
          have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
            have h0 := htp.2.2 s (Finset.mem_filter.mp hs).1 (Or.inr (Finset.mem_filter.mp hs).2)
            exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hf0) ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, h0⟩)
          rw [hfp0, hfn0] at hmod
          have hdiv : 5 ∣ ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).card := by
            cases side
            · have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
              rw [hend0] at hmod; simp only [Nat.cast_zero, sub_zero] at hmod
              exact (ZMod.natCast_eq_zero_iff _ _).mp hmod
            · have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
              rw [hst0] at hmod; simp only [Nat.cast_zero, zero_sub, sub_self, neg_eq_zero] at hmod
              exact (ZMod.natCast_eq_zero_iff _ _).mp hmod
          have hpos := hdeg_pos x hxeq
          rcases hdiv with ⟨k, hk⟩; omega
        have hd5_1 := hdeg5 x₁ hx1Q hx1S (Or.inl rfl)
        have hd5_2 := hdeg5 x₂ hx2Q hx2S (Or.inr rfl)
        let U1 := (g ∩ td.pathTrails).filter (fun τ => x₁ ∈ termEdge τ ∧ termEdge τ ∉ termM)
        let U2 := (g ∩ td.pathTrails).filter (fun τ => x₂ ∈ termEdge τ ∧ termEdge τ ∉ termM)
        have hU1_ge3 : 3 ≤ U1.card := by
          have hsp := card_filter_add_card_filter_not
            ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ termEdge τ)) (fun τ => termEdge τ ∈ termM)
          have hm2 := (hterm_props x₁ hx1Q hx1S).2.1
          have hfe1 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ termEdge τ)).filter (fun τ => termEdge τ ∈ termM) =
              (g ∩ td.pathTrails).filter (fun τ => x₁ ∈ termEdge τ ∧ termEdge τ ∈ termM) := by ext τ; simp [and_assoc]
          have hfe2 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ termEdge τ)).filter (fun τ => termEdge τ ∉ termM) = U1 := by
            ext τ; simp [U1, and_assoc]
          rw [hfe1, hfe2] at hsp; omega
        have hU2_ge3 : 3 ≤ U2.card := by
          have hsp := card_filter_add_card_filter_not
            ((g ∩ td.pathTrails).filter (fun τ => x₂ ∈ termEdge τ)) (fun τ => termEdge τ ∈ termM)
          have hm2 := (hterm_props x₂ hx2Q hx2S).2.1
          have hfe1 : ((g ∩ td.pathTrails).filter (fun τ => x₂ ∈ termEdge τ)).filter (fun τ => termEdge τ ∈ termM) =
              (g ∩ td.pathTrails).filter (fun τ => x₂ ∈ termEdge τ ∧ termEdge τ ∈ termM) := by ext τ; simp [and_assoc]
          have hfe2 : ((g ∩ td.pathTrails).filter (fun τ => x₂ ∈ termEdge τ)).filter (fun τ => termEdge τ ∉ termM) = U2 := by
            ext τ; simp [U2, and_assoc]
          rw [hfe1, hfe2] at hsp; omega
        have hdisj12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro τ h1 h2
          rcases Finset.mem_filter.mp h1 with ⟨hτg, hx1e, hnotM⟩
          rcases Finset.mem_filter.mp h2 with ⟨_, hx2e, _⟩
          have hτp := (Finset.mem_inter.mp hτg).2
          have he2 : (termEdge τ).card = 2 := by
            cases side
            · exact (mem_cliqueEdges_iff.mp (td.startBlock_spec hτp).2.1).2
            · exact (mem_cliqueEdges_iff.mp (td.endBlock_spec hτp).2.1).2
          have hsub : ({x₁, x₂} : Finset V) ⊆ termEdge τ := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
          have heq : termEdge τ = {x₁, x₂} := (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, he2])).symm
          have hinM : {x₁, x₂} ∈ termM := by
            cases side
            · exact Finset.mem_biUnion.mpr ⟨Q, hQ, he₀M⟩
            · exact Finset.mem_biUnion.mpr ⟨Q, hQ, he₀M⟩
          exact hnotM (heq ▸ hinM)
        -- `U1 ∪ U2` embeds into unmarked label-0 terminals of `side`, giving `6 ≤ j0 - h0`!
        have hU12_le : (U1 ∪ U2).card ≤ td.jLbl g none - td.hLbl g none := by
          have htp1 := (hterm_props x₁ hx1Q hx1S).1
          have htp2 := (hterm_props x₂ hx2Q hx2S).1
          cases side
          · have hsub : U1 ∪ U2 ⊆ ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none)) \
                ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none ∧ td.startEdge τ ∈ td.M2Q6)) := by
              intro τ hτ; rcases Finset.mem_union.mp hτ with h1 | h2
              · rcases Finset.mem_filter.mp h1 with ⟨hτg, hxe, hnotM⟩
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, htp1 τ hτg hxe⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
              · rcases Finset.mem_filter.mp h2 with ⟨hτg, hxe, hnotM⟩
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, htp2 τ hτg hxe⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
            have hUsub : (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none ∧ td.startEdge τ ∈ td.M2Q6) ⊆
                (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none) :=
              fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
            have hcard := Finset.card_le_card hsub; rw [Finset.card_sdiff_of_subset hUsub] at hcard
            have hp1 := td.hPosLbl_le_jPosLbl g none; have hn1 := td.hNegLbl_le_jNegLbl g none
            dsimp only [jLbl, hLbl, jNegLbl, hNegLbl] at hp1 hn1 hcard ⊢; omega
          · have hsub : U1 ∪ U2 ⊆ ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none)) \
                ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none ∧ td.endEdge τ ∈ td.M1Q6)) := by
              intro τ hτ; rcases Finset.mem_union.mp hτ with h1 | h2
              · rcases Finset.mem_filter.mp h1 with ⟨hτg, hxe, hnotM⟩
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, htp1 τ hτg hxe⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
              · rcases Finset.mem_filter.mp h2 with ⟨hτg, hxe, hnotM⟩
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hτg, htp2 τ hτg hxe⟩, fun h => hnotM (Finset.mem_filter.mp h).2.2⟩
            have hUsub : (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none ∧ td.endEdge τ ∈ td.M1Q6) ⊆
                (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none) :=
              fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
            have hcard := Finset.card_le_card hsub; rw [Finset.card_sdiff_of_subset hUsub] at hcard
            have hp1 := td.hPosLbl_le_jPosLbl g none; have hn1 := td.hNegLbl_le_jNegLbl g none
            dsimp only [jLbl, hLbl, jPosLbl, hPosLbl] at hp1 hn1 hcard ⊢; omega
        rw [Finset.card_union_of_disjoint hdisj12] at hU12_le
        dsimp only [BLbl]; omega
      · -- `f0 = 1`: unique label-`0` fixed slot `s₀`! At least ONE of `x₁, x₂` has `deg_g ≥ 4`, giving `≥ 2` unmarked terminals!
        have hf1 : td.fLbl g none = 1 := by omega
        obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hf1
        have hdeg4 : ∃ x ∈ ({x₁, x₂} : Finset V), x ∈ Q ∧ x ∈ td.singletons ∧
            4 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).card := by
          -- Pick `x ∈ {x₁, x₂}` avoiding the single "canceling" apex (`apexNeg s₀.1` if `side = true`, `apexPos s₀.1` if `side = false`)!
          let bad := if side then td.apexNeg s₀.1 else td.apexPos s₀.1
          have hex_good : ∃ x ∈ ({x₁, x₂} : Finset V), x ≠ bad ∧ x ∈ Q ∧ x ∈ td.singletons := by
            by_cases h1 : x₁ = bad
            · exact ⟨x₂, by simp, fun h2 => hne12 (h1.trans h2.symm), hx2Q, hx2S⟩
            · exact ⟨x₁, by simp, h1, hx1Q, hx1S⟩
          obtain ⟨x, hx12, hnbad, hxQ, hxS⟩ := hex_good
          refine ⟨x, hx12, hxQ, hxS, ?_⟩
          have hmod := td.group_mod5_eq hq6 hg x
          have htp := hterm_props x hxQ hxS
          have hss := td.singleton_terminal_sides hQ hxQ hxS
          have hfp_sub : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₀} := fun s hs =>
            hs₀ ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, htp.2.2 s (Finset.mem_filter.mp hs).1 (Or.inl (Finset.mem_filter.mp hs).2)⟩
          have hfn_sub : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₀} := fun s hs =>
            hs₀ ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, htp.2.2 s (Finset.mem_filter.mp hs).1 (Or.inr (Finset.mem_filter.mp hs).2)⟩
          have hfp_le1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card ≤ 1 :=
            (Finset.card_le_card hfp_sub).trans (by simp)
          have hfn_le1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card ≤ 1 :=
            (Finset.card_le_card hfn_sub).trans (by simp)
          have hpos := hdeg_pos x (by simpa using hx12)
          cases side
          · -- `side = false`: `bad = apexPos s₀.1`, so `hfp = 0`, `hfn ≤ 1`, `LHS = +deg`, so `deg ≡ 0` or `-1 (mod 5)` ⇒ `deg ≥ 4`!
            have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
              have hseq : s = s₀ := Finset.mem_singleton.mp (hfp_sub hs)
              exact hnbad ((Finset.mem_filter.mp hs).2.symm.trans (by simp [bad, hseq]))
            have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
              exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
            rw [hfp0, hend0] at hmod; simp only [Nat.cast_zero, sub_zero, zero_sub] at hmod
            by_contra hlt4
            have hval := congrArg ZMod.val hmod
            have hdeg_lt4 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card < 4 := by simpa [termEdge] using hlt4
            have hdeg_pos' : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card := by simpa [termEdge] using hpos
            interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card
            · simp only [Nat.cast_zero, neg_zero, ZMod.val_zero, ZMod.val_natCast] at hval
              rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
            · simp only [Nat.cast_one, ZMod.val_natCast] at hval
              rw [Nat.mod_eq_of_lt (by omega)] at hval
              have hneg1 : (-1 : ZMod 5).val = 4 := by decide
              rw [hneg1] at hval; omega
          · -- `side = true`: `bad = apexNeg s₀.1`, so `hfn = 0`, `hfp ≤ 1`, `LHS = -deg`, so `-deg ≡ 0` or `+1 (mod 5)` ⇒ `deg ≥ 4`!
            have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
              have hseq : s = s₀ := Finset.mem_singleton.mp (hfn_sub hs)
              exact hnbad ((Finset.mem_filter.mp hs).2.symm.trans (by simp [bad, hseq]))
            have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
              exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
            rw [hfn0, hst0] at hmod; simp only [Nat.cast_zero, sub_zero, zero_sub] at hmod
            by_contra hlt4
            have hdeg_lt4 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card < 4 := by simpa [termEdge] using hlt4
            have hdeg_pos' : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card := by simpa [termEdge] using hpos
            have hmod' : (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5) =
                -(((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) := by
              rw [← neg_neg (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5), hmod]
            have hval := congrArg ZMod.val hmod'
            interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card
            · simp only [Nat.cast_zero, neg_zero, ZMod.val_zero, ZMod.val_natCast] at hval
              rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
            · simp only [Nat.cast_one, ZMod.val_natCast] at hval
              rw [Nat.mod_eq_of_lt (by omega)] at hval
              have hneg1 : (-1 : ZMod 5).val = 4 := by decide
              rw [hneg1] at hval; omega
        obtain ⟨x, _, hxQ, hxS, hd4⟩ := hdeg4
        have hsp := card_filter_add_card_filter_not
          ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)) (fun τ => termEdge τ ∈ termM)
        have hm2 := (hterm_props x hxQ hxS).2.1
        have hfe1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).filter (fun τ => termEdge τ ∈ termM) =
            (g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∈ termM) := by ext τ; simp [and_assoc]
        have hfe2 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ)).filter (fun τ => termEdge τ ∉ termM) =
            (g ∩ td.pathTrails).filter (fun τ => x ∈ termEdge τ ∧ termEdge τ ∉ termM) := by ext τ; simp [and_assoc]
        rw [hfe1, hfe2] at hsp
        have hunm2 := hunm_sub x hxQ hxS
        dsimp only [BLbl]; omega
    -- Extract a marked label-0 terminal on side `true` or `false`:
    by_cases hp1 : 1 ≤ td.hPosLbl g none
    · obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hp1
      rcases Finset.mem_filter.mp hτ with ⟨hτg, hl0, heM1⟩
      rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
      have hτp := (Finset.mem_inter.mp hτg).2
      have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
      have heclA : td.endEdge τ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
        ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
      have hAeq : td.endBlock τ = A := ((td.endBlock_spec hτp).2.2 A hA heclA).symm
      exact hside_case true A (td.endEdge τ) hA (hAeq ▸ hl0) heA ⟨τ, hτg, rfl⟩
    · have hn1 : 1 ≤ td.hNegLbl g none := by dsimp only [hLbl] at hh0; omega
      obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hn1
      rcases Finset.mem_filter.mp hτ with ⟨hτg, hl0, heM2⟩
      rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
      have hτp := (Finset.mem_inter.mp hτg).2
      have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
      have heclB : td.startEdge τ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
        ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
      have hBeq : td.startBlock τ = B := ((td.startBlock_spec hτp).2.2 B hB heclB).symm
      exact hside_case false B (td.startEdge τ) hB (hBeq ▸ hl0) heB ⟨τ, hτg, rfl⟩

/-- Helper: Any terminal edge containing a private vertex `x ∈ privSetQ6 p` MUST have label `some p`,
and any fixed slot with an apex `x ∈ privSetQ6 p` MUST have label `some p` or `none`! -/
lemma privSet_terminal_and_fixed_label (hq6 : q = 6) {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    {x : V} (hx : x ∈ td.privSetQ6 p) :
    (∀ τ ∈ td.pathTrails, x ∈ td.startEdge τ → td.startLabel τ = some p) ∧
    (∀ τ ∈ td.pathTrails, x ∈ td.endEdge τ → td.endLabel τ = some p) ∧
    (∀ s ∈ td.fixedSlots, (td.apexPos s.1 = x ∨ td.apexNeg s.1 = x) →
      td.twinLabel s.1 = some p ∨ td.twinLabel s.1 = none) := by
  refine ⟨fun τ hτ hxe => ?_, fun τ hτ hxe => ?_, fun s hs hap => ?_⟩
  · have hsb := td.startBlock_spec hτ
    have hxB := (mem_cliqueEdges_iff.mp hsb.2.1).1 hxe
    rcases td.mem_privSetQ6_only_pair hp hx (side := false) hsb.1 hxB with ⟨habs, _⟩ | ⟨_, hEq⟩
    · cases habs
    · exact (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inr ⟨rfl, hEq⟩⟩
  · have heb := td.endBlock_spec hτ
    have hxA := (mem_cliqueEdges_iff.mp heb.2.1).1 hxe
    rcases td.mem_privSetQ6_only_pair hp hx (side := true) heb.1 hxA with ⟨_, hEq⟩ | ⟨habs, _⟩
    · exact (td.resLabel_eq_some_iff hq6).mpr ⟨hp, Or.inl ⟨rfl, hEq⟩⟩
    · cases habs
  · by_cases hnone : td.twinLabel s.1 = none
    · exact Or.inr hnone
    · obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp hnone
      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp hs).1).1
      have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hp'
      have hxL' : x ∈ labelSetQ6 p' := by rcases hap with h1 | h2; exact h1 ▸ hsp.2.1; exact h2 ▸ hsp.2.2
      have hres' := td.excPairs_mem_res hsp.1
      have hres := td.excPairs_mem_res hp
      have hpp' : p' = p := by
        rcases Finset.mem_union.mp hxL' with hxA' | hxB'
        · rcases td.mem_privSetQ6_only_pair hp hx (side := true) hres'.1 hxA' with ⟨_, hAeq⟩ | ⟨habs, _⟩
          · exact Prod.ext hAeq (td.fourInter_unique_right hq6 hres.1 hres.2.1 hres'.2.1 hres.2.2 (hAeq ▸ hres'.2.2)).symm
          · cases habs
        · rcases td.mem_privSetQ6_only_pair hp hx (side := false) hres'.2.1 hxB' with ⟨habs, _⟩ | ⟨_, hBeq⟩
          · cases habs
          · exact Prod.ext (td.fourInter_unique_left hq6 hres.1 hres'.1 hres.2.1 hres.2.2 (hBeq ▸ hres'.2.2)).symm hBeq
      exact Or.inl (hpp' ▸ hp')

/-- Helper: At `q = 6`, for any full pair `p` (`demandQ6 p = 2`) and any group `g`,
summing `group_mod5_eq` over `labelSetQ6 p` relates `2 * (jNegP - jPosP)` to label-`0` fixed slots touching `labelSetQ6 p`! -/
lemma full_label_sum_mod5 (hq6 : q = 6) {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6) (hfull : td.demandQ6 p = 2) :
    (2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)) =
      ∑ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        ((if td.apexPos s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0) -
         (if td.apexNeg s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0)) := by
  have hpriv := td.labelSet_eq_privSet_of_full hq6 hp hfull
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ labelSetQ6 p) => td.group_mod5_eq hq6 hg x
  -- Rewrite LHS: `∑ x ∈ L, (#start hitting x - #end hitting x) = 2 * jNegP - 2 * jPosP`!
  have hL : (∑ x ∈ labelSetQ6 p,
      ((((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ZMod 5) -
       (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5))) =
      (2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)) := by
    rw [Finset.sum_sub_distrib]
    have hst : (∑ x ∈ labelSetQ6 p, (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ZMod 5)) =
        2 * (td.jNegLbl g (some p) : ZMod 5) := by
      have hnat : (∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card) =
          2 * td.jNegLbl g (some p) := by
        calc ∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card
            = ∑ x ∈ labelSetQ6 p, ∑ τ ∈ g ∩ td.pathTrails, if x ∈ td.startEdge τ then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
          _ = ∑ τ ∈ g ∩ td.pathTrails, ∑ x ∈ labelSetQ6 p, if x ∈ td.startEdge τ then 1 else 0 := Finset.sum_comm
          _ = ∑ τ ∈ g ∩ td.pathTrails, if td.startLabel τ = some p then 2 else 0 :=
              Finset.sum_congr rfl fun τ hτ => by
                have hτp := (Finset.mem_inter.mp hτ).2
                rw [← Finset.card_filter]
                by_cases hlbl : td.startLabel τ = some p
                · simp only [hlbl, ↓reduceIte]
                  have hBeq : td.startBlock τ = p.2 := by
                    rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                  have hsub : td.startEdge τ ⊆ labelSetQ6 p :=
                    (mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτp).2.1)).1.trans Finset.subset_union_right
                  have hfeq : (labelSetQ6 p).filter (· ∈ td.startEdge τ) = td.startEdge τ := by
                    ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
                  rw [hfeq, (mem_cliqueEdges_iff.mp (td.startBlock_spec hτp).2.1).2]
                · simp only [hlbl, ↓reduceIte]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
                  rcases Finset.mem_filter.mp hx with ⟨hxL, hxe⟩
                  exact hlbl ((td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)).1 τ hτp hxe)
          _ = 2 * td.jNegLbl g (some p) := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
      have hcz := congrArg (Nat.cast (R := ZMod 5)) hnat
      push_cast at hcz; exact hcz
    have hend : (∑ x ∈ labelSetQ6 p, (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5)) =
        2 * (td.jPosLbl g (some p) : ZMod 5) := by
      have hnat : (∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card) =
          2 * td.jPosLbl g (some p) := by
        calc ∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card
            = ∑ x ∈ labelSetQ6 p, ∑ τ ∈ g ∩ td.pathTrails, if x ∈ td.endEdge τ then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
          _ = ∑ τ ∈ g ∩ td.pathTrails, ∑ x ∈ labelSetQ6 p, if x ∈ td.endEdge τ then 1 else 0 := Finset.sum_comm
          _ = ∑ τ ∈ g ∩ td.pathTrails, if td.endLabel τ = some p then 2 else 0 :=
              Finset.sum_congr rfl fun τ hτ => by
                have hτp := (Finset.mem_inter.mp hτ).2
                rw [← Finset.card_filter]
                by_cases hlbl : td.endLabel τ = some p
                · simp only [hlbl, ↓reduceIte]
                  have hAeq : td.endBlock τ = p.1 := by
                    rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                  have hsub : td.endEdge τ ⊆ labelSetQ6 p :=
                    (mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτp).2.1)).1.trans Finset.subset_union_left
                  have hfeq : (labelSetQ6 p).filter (· ∈ td.endEdge τ) = td.endEdge τ := by
                    ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
                  rw [hfeq, (mem_cliqueEdges_iff.mp (td.endBlock_spec hτp).2.1).2]
                · simp only [hlbl, ↓reduceIte]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
                  rcases Finset.mem_filter.mp hx with ⟨hxL, hxe⟩
                  exact hlbl ((td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)).2.1 τ hτp hxe)
          _ = 2 * td.jPosLbl g (some p) := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
      have hcz := congrArg (Nat.cast (R := ZMod 5)) hnat
      push_cast at hcz; exact hcz
    rw [hst, hend]; ring
  -- Rewrite RHS: swap sum over `x ∈ labelSetQ6 p` and `s ∈ g.biUnion id ∩ fixedSlots`; every `twinLabel ≠ none` cancels to `0`!
  have hR : (∑ x ∈ labelSetQ6 p,
      ((((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
       (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5))) =
      ∑ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        ((if td.apexPos s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0) -
         (if td.apexNeg s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0)) := by
    have h1 : ∀ x, (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
        (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) =
        ∑ s ∈ g.biUnion id ∩ td.fixedSlots, ((if td.apexPos s.1 = x then (1 : ZMod 5) else 0) -
          (if td.apexNeg s.1 = x then 1 else 0)) := fun x => by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ s ∈ g.biUnion id ∩ td.fixedSlots,
        (∑ x ∈ labelSetQ6 p, ((if td.apexPos s.1 = x then (1 : ZMod 5) else 0) -
          (if td.apexNeg s.1 = x then 1 else 0))) =
        (if td.apexPos s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0) -
        (if td.apexNeg s.1 ∈ labelSetQ6 p then 1 else 0) := fun s _ => by
      rw [Finset.sum_sub_distrib]; simp
    rw [Finset.sum_congr rfl h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases hl0 : td.twinLabel s.1 = none
    · simp [hl0]
    · simp only [hl0, ↓reduceIte]
      have hs_fix := (Finset.mem_inter.mp hs).2
      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp hs_fix).1).1
      by_cases hlp : td.twinLabel s.1 = some p
      · have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hlp
        simp [hsp.2.1, hsp.2.2]
      · have hnp : td.apexPos s.1 ∉ labelSetQ6 p := fun hm =>
          (td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hm)).2.2 s hs_fix (Or.inl rfl) |>
            fun h => h.elim hlp hl0
        have hnn : td.apexNeg s.1 ∉ labelSetQ6 p := fun hm =>
          (td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hm)).2.2 s hs_fix (Or.inr rfl) |>
            fun h => h.elim hlp hl0
        simp [hnp, hnn]
  rw [← hL, ← hR]; exact hsum

/-- Active label `p ∈ excPairsQ6` in group `g`: `j_p + f_p > 0`.
Retained units: `ret_p(g) = BLbl g (some p) - min (demandQ6 p) (BLbl g (some p) - uP g p)`. -/
noncomputable def retP (g : Finset (Finset ((Finset V × Finset V) × V))) (p : Finset V × Finset V) : ℕ :=
  td.BLbl g (some p) - min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p)

set_option maxHeartbeats 800000 in
/-- **Table 1 of Paper (§4.4):** Minimum retained units `retP g p` for every active `p ∈ excPairsQ6`
in a trail group `g` with `f_0 ≤ 1`:
- Untouched (or full): `retP g p ≥ 2` (in fact `BLbl g (some p) ≥ demandQ6 p + 2`)!
- Touched partial (`f_0 = 1`): `retP g p ≥ 1`! -/
lemma active_label_retP_bounds (hq6 : q = 6)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    (hf0_le1 : td.fLbl g none ≤ 1)
    {p : Finset V × Finset V} (hp : p ∈ td.excPairsQ6)
    (hact : 0 < td.jLbl g (some p) + td.fLbl g (some p)) :
    1 ≤ td.retP g p ∧
    ((∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        td.apexPos s.1 ∉ td.privSetQ6 p ∧ td.apexNeg s.1 ∉ td.privSetQ6 p) → 2 ≤ td.retP g p) ∧
    (td.demandQ6 p = 2 → 2 ≤ td.retP g p) := by
  have hres := td.excPairs_mem_res hp
  have hle2 := td.excPairsQ6_sing_le_two hq6 (Finset.mem_filter.mp hp).1
  -- Bounds on `hPosP ≤ 1`, `hNegP ≤ 1`, and `hP ≤ demandQ6 p`!
  have hhPos_le : td.hPosLbl g (some p) ≤ markCountOfCard (p.1 ∩ td.singletons).card := by
    have hinj : Set.InjOn td.endEdge ↑((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) :=
      fun τ₁ h1 τ₂ h2 heq => td.endEdge_inj (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2 heq
    have himg : ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)).image td.endEdge ⊆
        td.markEdgesQ6 p.1 := by
      intro e he; rcases Finset.mem_image.mp he with ⟨τ, hτ, rfl⟩
      rcases Finset.mem_filter.mp hτ with ⟨hτg, hlbl, heM1⟩
      have hτp := (Finset.mem_inter.mp hτg).2
      have hAeq : td.endBlock τ = p.1 := by
        rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
      rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
      have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
      have heclA : td.endEdge τ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
        ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
      exact (((td.endBlock_spec hτp).2.2 A hA heclA).trans hAeq) ▸ heA
    rw [hPosLbl, ← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by rw [(td.markEdgesQ6_spec hq6 (side := true) hres.1).2.1])
  have hhNeg_le : td.hNegLbl g (some p) ≤ markCountOfCard (p.2 ∩ td.singletons).card := by
    have hinj : Set.InjOn td.startEdge ↑((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)) :=
      fun τ₁ h1 τ₂ h2 heq => td.startEdge_inj (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2 heq
    have himg : ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)).image td.startEdge ⊆
        td.markEdgesQ6 p.2 := by
      intro e he; rcases Finset.mem_image.mp he with ⟨τ, hτ, rfl⟩
      rcases Finset.mem_filter.mp hτ with ⟨hτg, hlbl, heM2⟩
      have hτp := (Finset.mem_inter.mp hτg).2
      have hBeq : td.startBlock τ = p.2 := by
        rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
      rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
      have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
      have heclB : td.startEdge τ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
        ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
      exact (((td.startBlock_spec hτp).2.2 B hB heclB).trans hBeq) ▸ heB
    rw [hNegLbl, ← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by rw [(td.markEdgesQ6_spec hq6 (side := false) hres.2.1).2.1])
  have hhPos_le1 : td.hPosLbl g (some p) ≤ 1 := by
    have : markCountOfCard (p.1 ∩ td.singletons).card ≤ 1 := by dsimp only [markCountOfCard]; split_ifs <;> omega
    omega
  have hhNeg_le1 : td.hNegLbl g (some p) ≤ 1 := by
    have : markCountOfCard (p.2 ∩ td.singletons).card ≤ 1 := by dsimp only [markCountOfCard]; split_ifs <;> omega
    omega
  have hh_le_D : td.hLbl g (some p) ≤ td.demandQ6 p := by
    have h3 := (Finset.mem_filter.mp hp).2.2
    dsimp only [hLbl, demandQ6, markCountOfCard] at hhPos_le hhNeg_le ⊢
    split_ifs at hhPos_le hhNeg_le ⊢ <;> omega
  have hhu := td.hP_add_uP_le_jP hq6 g hp
  -- Helper: for any `x ∈ privSetQ6 p`, if `x` is NOT hit by any label-`0` fixed slot, and `fLbl g (some p) = 0`,
  -- then `deg_start(x) ≡ deg_end(x) (mod 5)`! And if `x ∈ singletons` of `p.1` (resp. `p.2`), then `5 ∣ deg_end(x)` (resp. `5 ∣ deg_start(x)`)!
  have hpriv_rhs0 : ∀ x ∈ td.privSetQ6 p,
      (∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        td.apexPos s.1 ≠ x ∧ td.apexNeg s.1 ≠ x) →
      td.fLbl g (some p) = 0 →
      (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ZMod 5) =
      (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod 5) := by
    intro x hx hno0 hfp0
    have hmod := td.group_mod5_eq hq6 hg x
    have hpt := td.privSet_terminal_and_fixed_label hq6 hp hx
    have h1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
      rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
      · exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hfp0) ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
      · exact (hno0 s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).1 hap
    have h2 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
      rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
      · exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hfp0) ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
      · exact (hno0 s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).2 hap
    rw [h1, h2] at hmod; simp only [Nat.cast_zero, sub_self] at hmod
    exact sub_eq_zero.mp hmod
  -- Helper: if `τ ∈ g ∩ pathTrails` has `endLabel τ = some p` (resp. `startLabel τ = some p`) and `x ∈ endEdge τ` is a singleton
  -- with `x` NOT hit by any label-`0` fixed slot and `f_p = 0`, then `5 ≤ jPosLbl g (some p)` (resp. `5 ≤ jNegLbl g (some p)`)!
  have hsing_forces5 : ∀ (side : Bool) (x : V),
      x ∈ td.privSetQ6 p → x ∈ td.singletons →
      (side = true → x ∈ p.1) → (side = false → x ∈ p.2) →
      (∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        td.apexPos s.1 ≠ x ∧ td.apexNeg s.1 ≠ x) →
      td.fLbl g (some p) = 0 →
      (∃ τ ∈ g ∩ td.pathTrails, x ∈ if side then td.endEdge τ else td.startEdge τ) →
      5 ≤ if side then td.jPosLbl g (some p) else td.jNegLbl g (some p) := by
    intro side x hxpriv hxS hx1 hx2 hno0 hfp0 ⟨τ₀, hτ₀, hxτ₀⟩
    have hmod := hpriv_rhs0 x hxpriv hno0 hfp0
    have hpt := td.privSet_terminal_and_fixed_label hq6 hp hxpriv
    cases side
    · have hss := td.singleton_terminal_sides (side := false) hres.2.1 (hx2 rfl) hxS
      have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
        exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
      rw [hend0, Nat.cast_zero] at hmod
      have hdiv : 5 ∣ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card := (ZMod.natCast_eq_zero_iff _ _).mp hmod
      have hpos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card :=
        Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀, hxτ₀⟩⟩
      have h5 : 5 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card := by rcases hdiv with ⟨k, hk⟩; omega
      have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
          (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
      exact h5.trans (Finset.card_le_card hsub)
    · have hss := td.singleton_terminal_sides (side := true) hres.1 (hx1 rfl) hxS
      have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
        exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
      rw [hst0, Nat.cast_zero] at hmod
      have hdiv : 5 ∣ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card := (ZMod.natCast_eq_zero_iff _ _).mp hmod.symm
      have hpos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card :=
        Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀, hxτ₀⟩⟩
      have h5 : 5 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card := by rcases hdiv with ⟨k, hk⟩; omega
      have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
          (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
      exact h5.trans (Finset.card_le_card hsub)
  -- Split FULL (`demand = 2`) vs PARTIAL (`demand = 1`)!
  by_cases hfull : td.demandQ6 p = 2
  · -- **FULL LABEL (`demandQ6 p = 2`)**: prove `4 ≤ BLbl g (some p)` ALWAYS (untouched OR touched), so `retP ≥ 2`!
    have hB4 : 4 ≤ td.BLbl g (some p) := by
      have hpriv := td.labelSet_eq_privSet_of_full hq6 hp hfull
      -- Every terminal of `p.1` (resp. `p.2`) has an endpoint in `p.1 ∩ singletons` (resp. `p.2 ∩ singletons`),
      -- because `p.1 \ p.2 = p.1 ∩ singletons` and `e ∉ Eneg` (resp. `Epos`) means `e ⊈ p.1 ∩ p.2`!
      have hsum4 : (p.1 ∩ td.singletons).card + (p.2 ∩ td.singletons).card = 4 := by
        dsimp only [demandQ6] at hfull; split_ifs at hfull with h4; exact h4; omega
      have ha1 : (p.1 ∩ td.singletons).card = 2 := by omega
      have ha2 : (p.2 ∩ td.singletons).card = 2 := by omega
      have hnoCoreSing : ∀ x ∈ p.1 ∩ p.2, x ∉ td.singletons := by
        intro x hx hxS; have hc := (Finset.mem_filter.mp hxS).2
        have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hres.1, (Finset.mem_inter.mp hx).1⟩⟩
        have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hres.2.1, (Finset.mem_inter.mp hx).2⟩⟩
        omega
      have hS1_eq : p.1 ∩ td.singletons = p.1 \ p.2 := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hx2 =>
          hnoCoreSing x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx2⟩) (Finset.mem_inter.mp hx).2⟩) ?_
        have hA6 : p.1.card = 6 := by rw [td.sideBlocks_card_q (side := true) hres.1, hq6]
        have := Finset.card_sdiff_add_card_inter p.1 p.2; omega
      have hS2_eq : p.2 ∩ td.singletons = p.2 \ p.1 := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hx1 =>
          hnoCoreSing x (Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hx).1⟩) (Finset.mem_inter.mp hx).2⟩) ?_
        have hB6 : p.2.card = 6 := by rw [td.sideBlocks_card_q (side := false) hres.2.1, hq6]
        have := Finset.card_sdiff_add_card_inter p.2 p.1; rw [Finset.inter_comm] at this; omega
      have hend_hits_sing : ∀ τ ∈ g ∩ td.pathTrails, td.endLabel τ = some p → ∃ s ∈ td.endEdge τ, s ∈ p.1 ∩ td.singletons := by
        intro τ hτ hlbl
        have hτp := (Finset.mem_inter.mp hτ).2
        have hAeq : td.endBlock τ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
        have hcl := mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτp).2.1)
        by_contra hno; push Not at hno
        have hsub : td.endEdge τ ⊆ p.2 := fun x hx => by
          by_contra hxn2
          exact hno x hx (hS1_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hcl.1 hx, hxn2⟩)
        exact (Finset.mem_sdiff.mp (td.endEdge_spec hτp).2).2 (Finset.mem_biUnion.mpr ⟨p.2, hres.2.1, mem_cliqueEdges_iff.mpr ⟨hsub, hcl.2⟩⟩)
      have hst_hits_sing : ∀ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p → ∃ s ∈ td.startEdge τ, s ∈ p.2 ∩ td.singletons := by
        intro τ hτ hlbl
        have hτp := (Finset.mem_inter.mp hτ).2
        have hBeq : td.startBlock τ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
        have hcl := mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτp).2.1)
        by_contra hno; push Not at hno
        have hsub : td.startEdge τ ⊆ p.1 := fun x hx => by
          by_contra hxn1
          exact hno x hx (hS2_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hcl.1 hx, hxn1⟩)
        exact (Finset.mem_sdiff.mp (td.startEdge_spec hτp).2).2 (Finset.mem_biUnion.mpr ⟨p.1, hres.1, mem_cliqueEdges_iff.mpr ⟨hsub, hcl.2⟩⟩)
      -- Check if `p` is untouched or touched by a label-`0` fixed slot!
      by_cases hfp2 : 2 ≤ td.fLbl g (some p)
      · dsimp only [BLbl]; omega
      · by_cases hunt : ∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
            td.apexPos s.1 ∉ labelSetQ6 p ∧ td.apexNeg s.1 ∉ labelSetQ6 p
        · -- Untouched full label! `full_label_sum_mod5` gives `jNeg ≡ jPos (mod 5)`!
          have hmod_sum := td.full_label_sum_mod5 hq6 hg hp hfull
          have hr0 : (∑ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
              ((if td.apexPos s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0) -
               (if td.apexNeg s.1 ∈ labelSetQ6 p then (1 : ZMod 5) else 0))) = 0 :=
            Finset.sum_eq_zero fun s hs => by simp [(hunt s hs).1, (hunt s hs).2]
          rw [hr0] at hmod_sum
          have hj_mod5 : (td.jNegLbl g (some p) : ZMod 5) = (td.jPosLbl g (some p) : ZMod 5) :=
            sub_eq_zero.mp (calc
              (td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)
                  = (3 * 2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)) := by
                    rw [show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
              _ = 3 * ((2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5))) := by ring
              _ = 3 * 0 := by rw [hmod_sum]
              _ = 0 := by ring)
          by_cases hfp0 : td.fLbl g (some p) = 0
          · -- `f_p = 0`: active implies `j_p > 0`, so some terminal hits a singleton ⇒ `jPos ≥ 5` or `jNeg ≥ 5`!
            have hjp_pos : 0 < td.jPosLbl g (some p) + td.jNegLbl g (some p) := by dsimp only [jLbl] at hact; omega
            have hj5 : 5 ≤ td.jPosLbl g (some p) ∨ 5 ≤ td.jNegLbl g (some p) := by
              by_cases hp1 : 0 < td.jPosLbl g (some p)
              · obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hp1
                obtain ⟨s, hse, hsS⟩ := hend_hits_sing τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2
                exact Or.inl (hsing_forces5 true s (hpriv.symm ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hsS).1)
                  (Finset.mem_inter.mp hsS).2 (fun _ => (Finset.mem_inter.mp hsS).1) (fun h => by cases h)
                  (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hsS).1),
                    fun h => (hunt s0 hs0).2 (h ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hsS).1)⟩) hfp0 ⟨τ, (Finset.mem_filter.mp hτ).1, hse⟩)
              · have hn1 : 0 < td.jNegLbl g (some p) := by omega
                obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hn1
                obtain ⟨s, hse, hsS⟩ := hst_hits_sing τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2
                exact Or.inr (hsing_forces5 false s (hpriv.symm ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hsS).1)
                  (Finset.mem_inter.mp hsS).2 (fun h => by cases h) (fun _ => (Finset.mem_inter.mp hsS).1)
                  (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hsS).1),
                    fun h => (hunt s0 hs0).2 (h ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hsS).1)⟩) hfp0 ⟨τ, (Finset.mem_filter.mp hτ).1, hse⟩)
            by_cases hj6 : 6 ≤ td.jLbl g (some p)
            · dsimp only [BLbl]; omega
            · -- `j_p = 5`, so either `(5, 0)` or `(0, 5)`, hence `h_p ≤ 1` and `B_p ≥ 4`!
              have h1 := td.hPosLbl_le_jPosLbl g (some p); have h2 := td.hNegLbl_le_jNegLbl g (some p)
              dsimp only [BLbl, jLbl, hLbl] at hj6 ⊢; omega
          · -- `f_p = 1`: need `j_p - h_p ≥ 2`!
            have hfp1 : td.fLbl g (some p) = 1 := by omega
            obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hfp1
            have hs₁_mem : s₁ ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = some p) := by rw [hs₁]; simp
            have hs₁_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs₁_mem).1).2).1).1
            have hs₁_ap := (td.twinLabel_eq_some_iff hq6 hs₁_tp).mp (Finset.mem_filter.mp hs₁_mem).2
            by_cases hj4 : 4 ≤ td.jLbl g (some p)
            · dsimp only [BLbl]; omega
            · -- `j_p ≤ 3` and `jNeg ≡ jPos (mod 5)` forces `(0, 0)` or `(1, 1)`!
              have hcases : (td.jPosLbl g (some p) = 0 ∧ td.jNegLbl g (some p) = 0) ∨
                  (td.jPosLbl g (some p) = 1 ∧ td.jNegLbl g (some p) = 1) := by
                have hlt4 : td.jPosLbl g (some p) + td.jNegLbl g (some p) ≤ 3 := by dsimp only [jLbl] at hj4; omega
                have hval := congrArg ZMod.val hj_mod5
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
                omega
              rcases hcases with ⟨h0p, h0n⟩ | ⟨h1p, h1n⟩
              · -- `(0, 0)`: at `x = apexPos s₁.1 ∈ labelSetQ6 p`, `LHS = 0`, `RHS = 1` in `ZMod 5`, IMPOSSIBLE!
                exfalso
                have hxL := hs₁_ap.2.1
                have hmod := td.group_mod5_eq hq6 hg (td.apexPos s₁.1)
                have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                have hst0 : ((g ∩ td.pathTrails).filter (fun τ => td.apexPos s₁.1 ∈ td.startEdge τ)).card = 0 := by
                  have hsub : (g ∩ td.pathTrails).filter (fun τ => td.apexPos s₁.1 ∈ td.startEdge τ) ⊆
                      (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                  have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                have hend0 : ((g ∩ td.pathTrails).filter (fun τ => td.apexPos s₁.1 ∈ td.endEdge τ)).card = 0 := by
                  have hsub : (g ∩ td.pathTrails).filter (fun τ => td.apexPos s₁.1 ∈ td.endEdge τ) ⊆
                      (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                  have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                have hfp_eq1 : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = td.apexPos s₁.1) = {s₁} := by
                  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₁_mem).1, rfl⟩, fun s hs => ?_⟩
                  rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                  rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
                  · exact Finset.mem_singleton.mp (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                  · exact absurd (hap ▸ hxL) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).1
                have hfn_eq0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = td.apexPos s₁.1)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                  rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                  rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
                  · have hseq : s = s₁ := Finset.mem_singleton.mp (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                    exact td.apexPos_ne_apexNeg hs₁_tp (hseq ▸ hap).symm
                  · exact absurd (hap ▸ hxL) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).2
                rw [hst0, hend0, hfp_eq1, Finset.card_singleton, hfn_eq0] at hmod
                norm_num at hmod; exact absurd hmod (by decide)
              · -- `(1, 1)`: if `h_p = 0`, `B_p = 2 + 2 = 4`! If `h_p ≥ 1`, a marked edge has TWO distinct singletons
                -- of the SAME sign (so RHS must be `-1` at BOTH, or `+1` at BOTH), impossible with only 1 fixed slot `s₁`!
                by_cases hh0 : td.hLbl g (some p) = 0
                · dsimp only [BLbl, jLbl]; omega
                · exfalso
                  have hcontra_mark : ∀ (x₁ x₂ : V), x₁ ≠ x₂ →
                      (x₁ ∈ labelSetQ6 p ∧ x₂ ∈ labelSetQ6 p) →
                      (∀ x ∈ ({x₁, x₂} : Finset V),
                        (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
                        (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) = (1 : ZMod 5)) ∨
                      (∀ x ∈ ({x₁, x₂} : Finset V),
                        (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
                        (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) = (-1 : ZMod 5)) →
                      False := by
                    intro x₁ x₂ hne12 hxL hboth
                    have hsub_s1 : ∀ x ∈ ({x₁, x₂} : Finset V),
                        (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₁} ∧
                        (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₁} := by
                      intro x hx
                      have hxmem : x ∈ labelSetQ6 p := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hxL.1; exact hxL.2
                      have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxmem)
                      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
                      · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                        rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
                        · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
                        · exact absurd (hap ▸ hxmem) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).1
                      · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                        rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
                        · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
                        · exact absurd (hap ▸ hxmem) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).2
                    rcases hboth with hplus | hminus
                    · have h1 := hplus x₁ (by simp); have h2 := hplus x₂ (by simp)
                      have hap1 : td.apexPos s₁.1 = x₁ := by
                        by_contra hne
                        have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₁)).card = 0 := by
                          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                          exact hne ((Finset.mem_singleton.mp ((hsub_s1 x₁ (by simp)).1 hs)) ▸ (Finset.mem_filter.mp hs).2)
                        have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₁)).card ≤ 1 :=
                          (Finset.card_le_card (hsub_s1 x₁ (by simp)).2).trans (by simp)
                        rw [h0] at h1; interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₁)).card <;>
                          (norm_num at h1; exact absurd h1 (by decide))
                      have hap2 : td.apexPos s₁.1 = x₂ := by
                        by_contra hne
                        have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₂)).card = 0 := by
                          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                          exact hne ((Finset.mem_singleton.mp ((hsub_s1 x₂ (by simp)).1 hs)) ▸ (Finset.mem_filter.mp hs).2)
                        have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₂)).card ≤ 1 :=
                          (Finset.card_le_card (hsub_s1 x₂ (by simp)).2).trans (by simp)
                        rw [h0] at h2; interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₂)).card <;>
                          (norm_num at h2; exact absurd h2 (by decide))
                      exact hne12 (hap1.symm.trans hap2)
                    · have h1 := hminus x₁ (by simp); have h2 := hminus x₂ (by simp)
                      have han1 : td.apexNeg s₁.1 = x₁ := by
                        by_contra hne
                        have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₁)).card = 0 := by
                          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                          exact hne ((Finset.mem_singleton.mp ((hsub_s1 x₁ (by simp)).2 hs)) ▸ (Finset.mem_filter.mp hs).2)
                        have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₁)).card ≤ 1 :=
                          (Finset.card_le_card (hsub_s1 x₁ (by simp)).1).trans (by simp)
                        rw [h0] at h1; interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₁)).card <;>
                          (norm_num at h1; exact absurd h1 (by decide))
                      have han2 : td.apexNeg s₁.1 = x₂ := by
                        by_contra hne
                        have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₂)).card = 0 := by
                          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                          exact hne ((Finset.mem_singleton.mp ((hsub_s1 x₂ (by simp)).2 hs)) ▸ (Finset.mem_filter.mp hs).2)
                        have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₂)).card ≤ 1 :=
                          (Finset.card_le_card (hsub_s1 x₂ (by simp)).1).trans (by simp)
                        rw [h0] at h2; interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₂)).card <;>
                          (norm_num at h2; exact absurd h2 (by decide))
                      exact hne12 (han1.symm.trans han2)
                  by_cases hhp1 : 1 ≤ td.hPosLbl g (some p)
                  · obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhp1
                    rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM1⟩
                    rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
                    have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                    have hAeq : A = p.1 := by
                      have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
                      have heclA : td.endEdge τ₀ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
                        ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
                      have hA1 : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                      exact ((td.endBlock_spec hτ₀p).2.2 A hA heclA).trans hA1
                    subst hAeq
                    have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hres.1).1 heA)
                    obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
                    have hx1 : x₁ ∈ p.1 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                    have hx2 : x₂ ∈ p.1 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                    apply hcontra_mark x₁ x₂ hne12 ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx1).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx2).1⟩
                    refine Or.inr fun x hx => ?_
                    have hxS : x ∈ p.1 ∩ td.singletons := hcl.1 (hpair ▸ hx)
                    have hss := td.singleton_terminal_sides (side := true) hres.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
                    have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                      exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
                    have hend1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 1 := by
                      have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                          (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (td.privSet_terminal_and_fixed_label hq6 hp
                          (hpriv.symm ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hxS).1)).2.1 τ
                          (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                      have hle := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at hle
                      have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card :=
                        Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hpair ▸ hx⟩⟩
                      omega
                    have hmod := td.group_mod5_eq hq6 hg x
                    rw [hst0, hend1] at hmod; simpa using hmod.symm
                  · have hhn1 : 1 ≤ td.hNegLbl g (some p) := by dsimp only [hLbl] at hh0; omega
                    obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhn1
                    rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM2⟩
                    rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
                    have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                    have hBeq : B = p.2 := by
                      have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
                      have heclB : td.startEdge τ₀ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
                        ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
                      have hB1 : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                      exact ((td.startBlock_spec hτ₀p).2.2 B hB heclB).trans hB1
                    subst hBeq
                    have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hres.2.1).1 heB)
                    obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
                    have hx1 : x₁ ∈ p.2 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                    have hx2 : x₂ ∈ p.2 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                    apply hcontra_mark x₁ x₂ hne12 ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx1).1, Finset.mem_union_right _ (Finset.mem_inter.mp hx2).1⟩
                    refine Or.inl fun x hx => ?_
                    have hxS : x ∈ p.2 ∩ td.singletons := hcl.1 (hpair ▸ hx)
                    have hss := td.singleton_terminal_sides (side := false) hres.2.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
                    have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                      exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
                    have hst1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 1 := by
                      have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                          (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (td.privSet_terminal_and_fixed_label hq6 hp
                          (hpriv.symm ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hxS).1)).1 τ
                          (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                      have hle := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at hle
                      have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card :=
                        Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hpair ▸ hx⟩⟩
                      omega
                    have hmod := td.group_mod5_eq hq6 hg x
                    rw [hend0, hst1] at hmod; simpa using hmod.symm
        · -- **Touched full label (`f0 = 1`)**: unique label-`0` fixed slot `s₀` has EXACTLY ONE apex in `labelSetQ6 p`!
          push Not at hunt
          obtain ⟨s₀, hs₀mem, hs₀hit⟩ := hunt
          have hf0_eq1 : td.fLbl g none = 1 := by
            have h1 : 1 ≤ td.fLbl g none := Finset.card_pos.mpr ⟨s₀, hs₀mem⟩; omega
          have hs₀_eq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none) = {s₀} := by
            obtain ⟨s', hs'⟩ := Finset.card_eq_one.mp hf0_eq1
            have : s₀ ∈ ({s'} : Finset _) := hs' ▸ hs₀mem; rw [Finset.mem_singleton] at this; subst this; exact hs'
          have hs₀_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs₀mem).1).2).1).1
          -- Not BOTH apices of `s₀` lie in `labelSetQ6 p` (else `twinLabel s₀.1 = some p ≠ none`)!
          have hnot_both : ¬ (td.apexPos s₀.1 ∈ labelSetQ6 p ∧ td.apexNeg s₀.1 ∈ labelSetQ6 p) := fun hboth => by
            have hsome := (td.twinLabel_eq_some_iff hq6 hs₀_tp).mpr ⟨hp, hboth.1, hboth.2⟩
            rw [(Finset.mem_filter.mp hs₀mem).2] at hsome; cases hsome
          have hmod_sum := td.full_label_sum_mod5 hq6 hg hp hfull
          rw [hs₀_eq, Finset.sum_singleton] at hmod_sum
          -- Hence `2 * (jNeg - jPos) = ±1 (mod 5)`, so `jNeg - jPos ≡ ±2 (mod 5)`!
          have hpm : (2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)) = 1 ∨
              (2 : ZMod 5) * ((td.jNegLbl g (some p) : ZMod 5) - (td.jPosLbl g (some p) : ZMod 5)) = -1 := by
            by_cases hp1 : td.apexPos s₀.1 ∈ labelSetQ6 p
            · have hn1 : td.apexNeg s₀.1 ∉ labelSetQ6 p := fun hn => hnot_both ⟨hp1, hn⟩
              simp [hp1, hn1] at hmod_sum; exact Or.inl hmod_sum
            · have hn1 : td.apexNeg s₀.1 ∈ labelSetQ6 p := by tauto
              simp [hp1, hn1] at hmod_sum; exact Or.inr hmod_sum
          by_cases hfp1 : td.fLbl g (some p) = 1
          · -- `f_p = 1`: need `j_p - h_p ≥ 2`!
            by_cases hj4 : 4 ≤ td.jLbl g (some p)
            · dsimp only [BLbl]; omega
            · -- `j_p ≤ 3` with `2*(jNeg - jPos) = ±1 (mod 5)` forces `(jNeg, jPos) ∈ {(2,0),(0,2),(3,0),(0,3)}`!
              have hsame : (td.jNegLbl g (some p) = 0 ∧ td.jPosLbl g (some p) = 3) ∨
                  (td.jNegLbl g (some p) = 3 ∧ td.jPosLbl g (some p) = 0) ∨
                  (td.jNegLbl g (some p) = 0 ∧ td.jPosLbl g (some p) = 2) ∨
                  (td.jNegLbl g (some p) = 2 ∧ td.jPosLbl g (some p) = 0) := by
                have hlt4 : td.jPosLbl g (some p) + td.jNegLbl g (some p) ≤ 3 := by dsimp only [jLbl] at hj4; omega
                have hjn_le : td.jNegLbl g (some p) ≤ 3 := by omega
                have hjp_le : td.jPosLbl g (some p) ≤ 3 := by omega
                interval_cases hjn : td.jNegLbl g (some p) <;> interval_cases hjp : td.jPosLbl g (some p) <;>
                  first | omega | (revert hpm; decide)
              rcases hsame with ⟨h0n, h3p⟩ | ⟨h3n, h0p⟩ | ⟨h0n, h2p⟩ | ⟨h2n, h0p⟩
              · have := td.hNegLbl_le_jNegLbl g (some p); dsimp only [BLbl, jLbl, hLbl]; omega
              · have := td.hPosLbl_le_jPosLbl g (some p); dsimp only [BLbl, jLbl, hLbl]; omega
              · -- `(0, 2)` with `f_p = 1` and `s₀` touching `labelSetQ6 p`: IMPOSSIBLE by integer degree count!
                -- Every `x ∈ labelSetQ6 p` has `deg_end(x) ≤ 2`, `nPos(x) ≤ 2`, so `deg_end(x) + nPos(x) ≤ 4 < 5`!
                -- Thus `nNeg(x) = nPos(x) + deg_end(x)` as NATURALS, summing to `∑ nNeg ≥ ∑ deg_end = 4 > 2`!
                exfalso
                obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hfp1
                have hsubF : ∀ x ∈ labelSetQ6 p,
                    (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₀, s₁} ∧
                    (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₀, s₁} := by
                  intro x hxL
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
                  · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
                    · exact Finset.mem_insert_of_mem (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_filter.mpr ⟨hsF, hl0⟩)))
                  · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
                    · exact Finset.mem_insert_of_mem (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_filter.mpr ⟨hsF, hl0⟩)))
                have hdeg_le_nNeg : ∀ x ∈ labelSetQ6 p,
                    ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card ≤
                    ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card := by
                  intro x hxL
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                  have hend_le2 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card ≤ 2 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                  have hfp_le2 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card ≤ 2 :=
                    (Finset.card_le_card (hsubF x hxL).1).trans Finset.card_le_two
                  have hfn_le2 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card ≤ 2 :=
                    (Finset.card_le_card (hsubF x hxL).2).trans Finset.card_le_two
                  have hmod := td.group_mod5_eq hq6 hg x
                  rw [hst0] at hmod
                  have hmod' : ((((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5)) =
                      ((((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card +
                        ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ℕ) : ZMod 5) := by
                    push_cast; linear_combination hmod
                  have hval := congrArg ZMod.val hmod'
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
                  omega
                have hsumL : (∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card) = 4 := by
                  calc ∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card
                      = ∑ x ∈ labelSetQ6 p, ∑ τ ∈ g ∩ td.pathTrails, if x ∈ td.endEdge τ then 1 else 0 :=
                        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
                    _ = ∑ τ ∈ g ∩ td.pathTrails, ∑ x ∈ labelSetQ6 p, if x ∈ td.endEdge τ then 1 else 0 := Finset.sum_comm
                    _ = ∑ τ ∈ g ∩ td.pathTrails, if td.endLabel τ = some p then 2 else 0 :=
                        Finset.sum_congr rfl fun τ hτ => by
                          have hτp := (Finset.mem_inter.mp hτ).2; rw [← Finset.card_filter]
                          by_cases hlbl : td.endLabel τ = some p
                          · simp only [hlbl, ↓reduceIte]
                            have hAeq : td.endBlock τ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                            have hsub : td.endEdge τ ⊆ labelSetQ6 p := (mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτp).2.1)).1.trans Finset.subset_union_left
                            have hfeq : (labelSetQ6 p).filter (· ∈ td.endEdge τ) = td.endEdge τ := by
                              ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
                            rw [hfeq, (mem_cliqueEdges_iff.mp (td.endBlock_spec hτp).2.1).2]
                          · simp only [hlbl, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
                            exact hlbl ((td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ (Finset.mem_filter.mp hx).1)).2.1 τ hτp (Finset.mem_filter.mp hx).2)
                    _ = 2 * td.jPosLbl g (some p) := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
                    _ = 4 := by omega
                have hsumR : (∑ x ∈ labelSetQ6 p, ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card) ≤ 2 := by
                  calc ∑ x ∈ labelSetQ6 p, ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card
                      ≤ ∑ x ∈ labelSetQ6 p, (({s₀, s₁} : Finset _).filter (fun s => td.apexNeg s.1 = x)).card :=
                        Finset.sum_le_sum fun x hx => Finset.card_le_card fun s hs =>
                          Finset.mem_filter.mpr ⟨(hsubF x hx).2 hs, (Finset.mem_filter.mp hs).2⟩
                    _ = ∑ x ∈ labelSetQ6 p, ∑ s ∈ ({s₀, s₁} : Finset _), if td.apexNeg s.1 = x then 1 else 0 :=
                        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
                    _ = ∑ s ∈ ({s₀, s₁} : Finset _), ∑ x ∈ labelSetQ6 p, if td.apexNeg s.1 = x then 1 else 0 := Finset.sum_comm
                    _ ≤ ∑ _s ∈ ({s₀, s₁} : Finset _), 1 := Finset.sum_le_sum fun s _ => by simp; split_ifs <;> omega
                    _ ≤ 2 := by simp; exact Finset.card_le_two
                have hle := Finset.sum_le_sum hdeg_le_nNeg; omega
              · -- `(2, 0)` with `f_p = 1`: symmetric integer degree count `4 ≤ 2`!
                exfalso
                obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hfp1
                have hsubF : ∀ x ∈ labelSetQ6 p,
                    (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₀, s₁} ∧
                    (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₀, s₁} := by
                  intro x hxL
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
                  · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
                    · exact Finset.mem_insert_of_mem (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_filter.mpr ⟨hsF, hl0⟩)))
                  · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
                    · exact Finset.mem_insert_of_mem (hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩)
                    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_filter.mpr ⟨hsF, hl0⟩)))
                have hdeg_le_nPos : ∀ x ∈ labelSetQ6 p,
                    ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card ≤
                    ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card := by
                  intro x hxL
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                  have hst_le2 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card ≤ 2 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                  have hfp_le2 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card ≤ 2 :=
                    (Finset.card_le_card (hsubF x hxL).1).trans Finset.card_le_two
                  have hfn_le2 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card ≤ 2 :=
                    (Finset.card_le_card (hsubF x hxL).2).trans Finset.card_le_two
                  have hmod := td.group_mod5_eq hq6 hg x
                  rw [hend0] at hmod
                  have hmod' : ((((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5)) =
                      ((((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card +
                        ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ℕ) : ZMod 5) := by
                    push_cast; linear_combination -hmod
                  have hval := congrArg ZMod.val hmod'
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
                  omega
                have hsumL : (∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card) = 4 := by
                  calc ∑ x ∈ labelSetQ6 p, ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card
                      = ∑ x ∈ labelSetQ6 p, ∑ τ ∈ g ∩ td.pathTrails, if x ∈ td.startEdge τ then 1 else 0 :=
                        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
                    _ = ∑ τ ∈ g ∩ td.pathTrails, ∑ x ∈ labelSetQ6 p, if x ∈ td.startEdge τ then 1 else 0 := Finset.sum_comm
                    _ = ∑ τ ∈ g ∩ td.pathTrails, if td.startLabel τ = some p then 2 else 0 :=
                        Finset.sum_congr rfl fun τ hτ => by
                          have hτp := (Finset.mem_inter.mp hτ).2; rw [← Finset.card_filter]
                          by_cases hlbl : td.startLabel τ = some p
                          · simp only [hlbl, ↓reduceIte]
                            have hBeq : td.startBlock τ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                            have hsub : td.startEdge τ ⊆ labelSetQ6 p := (mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτp).2.1)).1.trans Finset.subset_union_right
                            have hfeq : (labelSetQ6 p).filter (· ∈ td.startEdge τ) = td.startEdge τ := by
                              ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
                            rw [hfeq, (mem_cliqueEdges_iff.mp (td.startBlock_spec hτp).2.1).2]
                          · simp only [hlbl, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
                            exact hlbl ((td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ (Finset.mem_filter.mp hx).1)).1 τ hτp (Finset.mem_filter.mp hx).2)
                    _ = 2 * td.jNegLbl g (some p) := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
                    _ = 4 := by omega
                have hsumR : (∑ x ∈ labelSetQ6 p, ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card) ≤ 2 := by
                  calc ∑ x ∈ labelSetQ6 p, ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card
                      ≤ ∑ x ∈ labelSetQ6 p, (({s₀, s₁} : Finset _).filter (fun s => td.apexPos s.1 = x)).card :=
                        Finset.sum_le_sum fun x hx => Finset.card_le_card fun s hs =>
                          Finset.mem_filter.mpr ⟨(hsubF x hx).1 hs, (Finset.mem_filter.mp hs).2⟩
                    _ = ∑ x ∈ labelSetQ6 p, ∑ s ∈ ({s₀, s₁} : Finset _), if td.apexPos s.1 = x then 1 else 0 :=
                        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
                    _ = ∑ s ∈ ({s₀, s₁} : Finset _), ∑ x ∈ labelSetQ6 p, if td.apexPos s.1 = x then 1 else 0 := Finset.sum_comm
                    _ ≤ ∑ _s ∈ ({s₀, s₁} : Finset _), 1 := Finset.sum_le_sum fun s _ => by simp; split_ifs <;> omega
                    _ ≤ 2 := by simp; exact Finset.card_le_two
                have hle := Finset.sum_le_sum hdeg_le_nPos; omega
          · -- `f_p = 0`: only the SINGLE touched apex `w` of `s₀` has nonzero RHS in `labelSetQ6 p`!
            have hfp0 : td.fLbl g (some p) = 0 := by omega
            by_cases hj6 : 6 ≤ td.jLbl g (some p)
            · dsimp only [BLbl]; omega
            · exfalso
              -- Let `w` be the unique apex of `s₀` inside `labelSetQ6 p`!
              let w := if td.apexPos s₀.1 ∈ labelSetQ6 p then td.apexPos s₀.1 else td.apexNeg s₀.1
              have hno0_ne : ∀ x ∈ labelSetQ6 p, x ≠ w →
                  ∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
                    td.apexPos s.1 ≠ x ∧ td.apexNeg s.1 ≠ x := by
                intro x hxL hxw s hs
                have hseq : s = s₀ := Finset.mem_singleton.mp (hs₀_eq ▸ hs); rcases hseq.symm with rfl
                by_cases h1 : td.apexPos s₀.1 ∈ labelSetQ6 p
                · have h2 : td.apexNeg s₀.1 ∉ labelSetQ6 p := fun hn => hnot_both ⟨h1, hn⟩
                  have hw : w = td.apexPos s₀.1 := by simp [w, h1]
                  exact ⟨fun heq => hxw (heq.symm.trans hw.symm), fun heq => h2 (heq ▸ hxL)⟩
                · have h2 : td.apexNeg s₀.1 ∈ labelSetQ6 p := by tauto
                  have hw : w = td.apexNeg s₀.1 := by simp [w, h1]
                  exact ⟨fun heq => h1 (heq ▸ hxL), fun heq => hxw (heq.symm.trans hw.symm)⟩
              -- First check if both `jPos > 0` and `jNeg > 0`: `w` avoids one of the two disjoint singleton pairs!
              by_cases hboth_pos : 0 < td.jPosLbl g (some p) ∧ 0 < td.jNegLbl g (some p)
              · by_cases hw1 : w ∉ p.1 ∩ td.singletons
                · obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hboth_pos.1
                  obtain ⟨s, hse, hsS⟩ := hend_hits_sing τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2
                  have hsw : s ≠ w := fun h => hw1 (h ▸ hsS)
                  have h5 := hsing_forces5 true s (hpriv.symm ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hsS).1)
                    (Finset.mem_inter.mp hsS).2 (fun _ => (Finset.mem_inter.mp hsS).1) (fun h => by cases h)
                    (hno0_ne s (Finset.mem_union_left _ (Finset.mem_inter.mp hsS).1) hsw) hfp0 ⟨τ, (Finset.mem_filter.mp hτ).1, hse⟩
                  simp only [↓reduceIte] at h5; dsimp only [jLbl] at hj6; omega
                · push Not at hw1
                  have hw2 : w ∉ p.2 ∩ td.singletons := fun hw2 =>
                    hnoCoreSing w (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩) (Finset.mem_inter.mp hw1).2
                  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hboth_pos.2
                  obtain ⟨s, hse, hsS⟩ := hst_hits_sing τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2
                  have hsw : s ≠ w := fun h => hw2 (h ▸ hsS)
                  have h5 := hsing_forces5 false s (hpriv.symm ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hsS).1)
                    (Finset.mem_inter.mp hsS).2 (fun h => by cases h) (fun _ => (Finset.mem_inter.mp hsS).1)
                    (hno0_ne s (Finset.mem_union_right _ (Finset.mem_inter.mp hsS).1) hsw) hfp0 ⟨τ, (Finset.mem_filter.mp hτ).1, hse⟩
                  simp only [Bool.false_eq_true, ↓reduceIte] at h5; dsimp only [jLbl] at hj6; omega
              · -- One side is `0`; by `hpm` the other side is in `{2, 3, 4}` (so `1 ≤ deg ≤ 4`), pick an endpoint `x ≠ w`!
                have hone0 : td.jNegLbl g (some p) = 0 ∨ td.jPosLbl g (some p) = 0 := by omega
                rcases hone0 with h0n | h0p
                · have hjp_le4 : td.jPosLbl g (some p) ≤ 4 := by
                    have hle5 : td.jPosLbl g (some p) ≤ 5 := by dsimp only [jLbl] at hj6; omega
                    by_contra h5; have heq5 : td.jPosLbl g (some p) = 5 := by omega
                    rw [h0n, heq5] at hpm; revert hpm; decide
                  have hjp_pos : 0 < td.jPosLbl g (some p) := by
                    by_contra h0; have heq0 : td.jPosLbl g (some p) = 0 := by omega
                    rw [h0n, heq0] at hpm; revert hpm; decide
                  obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hjp_pos
                  rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl⟩
                  have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                  have hAeq : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                  have hcl := mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτ₀p).2.1)
                  obtain ⟨x, hx⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                  rcases hx with ⟨hxe, hxw⟩
                  have hxL : x ∈ labelSetQ6 p := Finset.mem_union_left _ (hcl.1 hxe)
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  have hmod := hpriv_rhs0 x (hpriv.symm ▸ hxL) (hno0_ne x hxL hxw) hfp0
                  have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                  have hend_pos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card :=
                    Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hxe⟩⟩
                  have hend_le4 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card ≤ 4 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                  rw [hst0, Nat.cast_zero] at hmod
                  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hmod.symm
                  rcases hdiv with ⟨k, hk⟩; omega
                · have hjn_le4 : td.jNegLbl g (some p) ≤ 4 := by
                    have hle5 : td.jNegLbl g (some p) ≤ 5 := by dsimp only [jLbl] at hj6; omega
                    by_contra h5; have heq5 : td.jNegLbl g (some p) = 5 := by omega
                    rw [h0p, heq5] at hpm; revert hpm; decide
                  have hjn_pos : 0 < td.jNegLbl g (some p) := by
                    by_contra h0; have heq0 : td.jNegLbl g (some p) = 0 := by omega
                    rw [h0p, heq0] at hpm; revert hpm; decide
                  obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hjn_pos
                  rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl⟩
                  have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                  have hBeq : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                  have hcl := mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτ₀p).2.1)
                  obtain ⟨x, hx⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                  rcases hx with ⟨hxe, hxw⟩
                  have hxL : x ∈ labelSetQ6 p := Finset.mem_union_right _ (hcl.1 hxe)
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp (hpriv.symm ▸ hxL)
                  have hmod := hpriv_rhs0 x (hpriv.symm ▸ hxL) (hno0_ne x hxL hxw) hfp0
                  have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                  have hst_pos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card :=
                    Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hxe⟩⟩
                  have hst_le4 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card ≤ 4 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                  rw [hend0, Nat.cast_zero] at hmod
                  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hmod
                  rcases hdiv with ⟨k, hk⟩; omega
    have hret2 : 2 ≤ td.retP g p := by dsimp only [retP]; omega
    exact ⟨by omega, fun _ => hret2, fun _ => hret2⟩
  · -- **PARTIAL LABEL (`demandQ6 p = 1`)**!
    have hpart : td.demandQ6 p = 1 := by dsimp only [demandQ6] at hfull ⊢; split_ifs at hfull ⊢ <;> omega
    obtain ⟨y, hyOpt, hyEq⟩ := td.sharedPtOpt_of_partial hq6 hp hpart
    have hyNotCore : y ∉ p.1 ∩ p.2 := fun hyC => by
      have hm : y ∈ labelSetQ6 p \ td.privSetQ6 p := hyEq ▸ Finset.mem_singleton_self y
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ hyC)
    have hyNotSing : y ∉ td.singletons := fun hyS => by
      have hm : y ∈ labelSetQ6 p \ td.privSetQ6 p := hyEq ▸ Finset.mem_singleton_self y
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hm).1, hyS⟩))
    have hmem_priv_of_ne_y : ∀ x ∈ labelSetQ6 p, x ≠ y → x ∈ td.privSetQ6 p := fun x hxL hxy => by
      by_contra hnp
      have : x ∈ ({y} : Finset V) := hyEq ▸ Finset.mem_sdiff.mpr ⟨hxL, hnp⟩
      exact hxy (Finset.mem_singleton.mp this)
    -- Every terminal of `p` avoiding singletons MUST be `{y, x}` with `x ∈ p.1 ∩ p.2`, on `y`'s unique side!
    have hnoSing_only_y : ∀ {side : Bool} {τ : Finset ((Finset V × Finset V) × V)},
        τ ∈ g ∩ td.pathTrails → (if side then td.endLabel τ else td.startLabel τ) = some p →
        (∀ s ∈ (if side then td.endEdge τ else td.startEdge τ), s ∉ td.singletons) →
        y ∈ (if side then td.endEdge τ else td.startEdge τ) ∧
        (if side then y ∈ p.1 else y ∈ p.2) ∧
        ∃ x ∈ p.1 ∩ p.2, (if side then td.endEdge τ else td.startEdge τ) = {y, x} := by
      intro side τ hτ hlbl hnoS
      have hτp := (Finset.mem_inter.mp hτ).2
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlbl hnoS ⊢
        have hBeq : td.startBlock τ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
        have hcl := mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτp).2.1)
        have hnotSub : ¬ td.startEdge τ ⊆ p.1 := fun hsub =>
          (Finset.mem_sdiff.mp (td.startEdge_spec hτp).2).2 (Finset.mem_biUnion.mpr ⟨p.1, hres.1, mem_cliqueEdges_iff.mpr ⟨hsub, hcl.2⟩⟩)
        obtain ⟨z, hze, hzn1⟩ := Finset.not_subset.mp hnotSub
        have hzB : z ∈ p.2 := hcl.1 hze
        have hzy : z = y := by
          by_contra hne
          have hzp := hmem_priv_of_ne_y z (Finset.mem_union_right _ hzB) hne
          rcases Finset.mem_union.mp hzp with hzC | hzS
          · exact hzn1 (Finset.mem_inter.mp hzC).1
          · exact hnoS z hze (Finset.mem_inter.mp hzS).2
        subst hzy
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hze, hcl.2])
        have hx_er : x ∈ (td.startEdge τ).erase z := by rw [hx]; simp
        rcases Finset.mem_erase.mp hx_er with ⟨hxz, hxe⟩
        have hxB : x ∈ p.2 := hcl.1 hxe
        have hxCore : x ∈ p.1 ∩ p.2 := by
          rcases Finset.mem_union.mp (hmem_priv_of_ne_y x (Finset.mem_union_right _ hxB) hxz) with hxC | hxS
          · exact hxC
          · exact absurd (Finset.mem_inter.mp hxS).2 (hnoS x hxe)
        have heq : td.startEdge τ = {z, x} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw; by_cases hwz : w = z; exact Or.inl hwz
            have : w ∈ (td.startEdge τ).erase z := Finset.mem_erase.mpr ⟨hwz, hw⟩
            rw [hx, Finset.mem_singleton] at this; exact Or.inr this
          · rintro (rfl | rfl); exact hze; exact hxe
        exact ⟨hze, hzB, x, hxCore, heq⟩
      · simp only [↓reduceIte] at hlbl hnoS ⊢
        have hAeq : td.endBlock τ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
        have hcl := mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτp).2.1)
        have hnotSub : ¬ td.endEdge τ ⊆ p.2 := fun hsub =>
          (Finset.mem_sdiff.mp (td.endEdge_spec hτp).2).2 (Finset.mem_biUnion.mpr ⟨p.2, hres.2.1, mem_cliqueEdges_iff.mpr ⟨hsub, hcl.2⟩⟩)
        obtain ⟨z, hze, hzn2⟩ := Finset.not_subset.mp hnotSub
        have hzA : z ∈ p.1 := hcl.1 hze
        have hzy : z = y := by
          by_contra hne
          have hzp := hmem_priv_of_ne_y z (Finset.mem_union_left _ hzA) hne
          rcases Finset.mem_union.mp hzp with hzC | hzS
          · exact hzn2 (Finset.mem_inter.mp hzC).2
          · exact hnoS z hze (Finset.mem_inter.mp hzS).2
        subst hzy
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hze, hcl.2])
        have hx_er : x ∈ (td.endEdge τ).erase z := by rw [hx]; simp
        rcases Finset.mem_erase.mp hx_er with ⟨hxz, hxe⟩
        have hxA : x ∈ p.1 := hcl.1 hxe
        have hxCore : x ∈ p.1 ∩ p.2 := by
          rcases Finset.mem_union.mp (hmem_priv_of_ne_y x (Finset.mem_union_left _ hxA) hxz) with hxC | hxS
          · exact hxC
          · exact absurd (Finset.mem_inter.mp hxS).2 (hnoS x hxe)
        have heq : td.endEdge τ = {z, x} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw; by_cases hwz : w = z; exact Or.inl hwz
            have : w ∈ (td.endEdge τ).erase z := Finset.mem_erase.mpr ⟨hwz, hw⟩
            rw [hx, Finset.mem_singleton] at this; exact Or.inr this
          · rintro (rfl | rfl); exact hze; exact hxe
        exact ⟨hze, hzA, x, hxCore, heq⟩
    -- First prove untouched ⇒ `2 ≤ retP g p` (i.e. `3 ≤ BLbl g (some p)`)!
    have hunt_ge2 : (∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
        td.apexPos s.1 ∉ td.privSetQ6 p ∧ td.apexNeg s.1 ∉ td.privSetQ6 p) → 2 ≤ td.retP g p := by
      intro hunt
      suffices hB3 : 3 ≤ td.BLbl g (some p) by dsimp only [retP]; omega
      by_cases hfp2 : 2 ≤ td.fLbl g (some p)
      · dsimp only [BLbl]; omega
      · by_cases hfp1 : td.fLbl g (some p) = 1
        · -- `f_p = 1`: need `1 ≤ j_p - h_p`!
          by_contra hlt3
          have hj_eq_h : td.jLbl g (some p) = td.hLbl g (some p) := by
            have := td.hLbl_le_jLbl g (some p); dsimp only [BLbl] at hlt3; omega
          obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hfp1
          have hs₁_mem : s₁ ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = some p) := by rw [hs₁]; simp
          have hs₁_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs₁_mem).1).2).1).1
          have hs₁_ap := (td.twinLabel_eq_some_iff hq6 hs₁_tp).mp (Finset.mem_filter.mp hs₁_mem).2
          by_cases hh0 : td.hLbl g (some p) = 0
          · -- `j_p = 0, f_p = 1`: pick `x ∈ {apexPos s₁.1, apexNeg s₁.1}` with `x ≠ y`, so `x ∈ privSetQ6 p`, `LHS = 0 ≠ ±1 = RHS`!
            have hjp0 : td.jPosLbl g (some p) = 0 ∧ td.jNegLbl g (some p) = 0 := by dsimp only [jLbl] at hj_eq_h; omega
            have hex_priv : ∃ x, x ∈ td.privSetQ6 p ∧ (td.apexPos s₁.1 = x ∨ td.apexNeg s₁.1 = x) := by
              by_cases h1 : td.apexPos s₁.1 = y
              · exact ⟨td.apexNeg s₁.1, hmem_priv_of_ne_y _ hs₁_ap.2.2 (fun h2 => td.apexPos_ne_apexNeg hs₁_tp (h1.trans h2.symm)), Or.inr rfl⟩
              · exact ⟨td.apexPos s₁.1, hmem_priv_of_ne_y _ hs₁_ap.2.1 h1, Or.inl rfl⟩
            obtain ⟨x, hxpriv, hap⟩ := hex_priv
            have hpt := td.privSet_terminal_and_fixed_label hq6 hp hxpriv
            have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
              have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                  (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
              have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
            have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
              have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                  (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
              have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
            have hmod := td.group_mod5_eq hq6 hg x
            rw [hst0, hend0] at hmod
            have hsub_pos : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₁} := fun s hs => by
              rcases Finset.mem_filter.mp hs with ⟨hsF, hEq⟩
              rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hEq) with hlp | hl0
              · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
              · exact absurd (hEq ▸ hxpriv) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).1
            have hsub_neg : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₁} := fun s hs => by
              rcases Finset.mem_filter.mp hs with ⟨hsF, hEq⟩
              rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hEq) with hlp | hl0
              · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
              · exact absurd (hEq ▸ hxpriv) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).2
            rcases hap with h1 | h2
            · have hfpeq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) = {s₁} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₁_mem).1, h1⟩,
                  fun s hs => Finset.mem_singleton.mp (hsub_pos hs)⟩
              have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                have hseq := Finset.mem_singleton.mp (hsub_neg hs)
                exact td.apexPos_ne_apexNeg hs₁_tp (h1.trans (hseq ▸ (Finset.mem_filter.mp hs).2).symm)
              rw [hfpeq, Finset.card_singleton, hfn0] at hmod; revert hmod; decide
            · have hfneq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) = {s₁} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₁_mem).1, h2⟩,
                  fun s hs => Finset.mem_singleton.mp (hsub_neg hs)⟩
              have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                have hseq := Finset.mem_singleton.mp (hsub_pos hs)
                exact td.apexPos_ne_apexNeg hs₁_tp ((hseq ▸ (Finset.mem_filter.mp hs).2).trans h2.symm)
              rw [hfneq, Finset.card_singleton, hfp0] at hmod; revert hmod; decide
          · -- `j_p = h_p = 1, f_p = 1`: unique marked edge `{x₁, x₂}` of two distinct singletons in `privSetQ6 p`,
            -- giving same-sign `±1` at BOTH `x₁` and `x₂`, impossible for single slot `s₁`!
            have hh1 : td.hLbl g (some p) = 1 := by omega
            have hmarked_two : ∃ (x₁ x₂ : V), x₁ ≠ x₂ ∧ x₁ ∈ td.privSetQ6 p ∧ x₂ ∈ td.privSetQ6 p ∧
                ((∀ x ∈ ({x₁, x₂} : Finset V),
                    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
                    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) = (1 : ZMod 5)) ∨
                 (∀ x ∈ ({x₁, x₂} : Finset V),
                    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card : ZMod 5) -
                    (((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card : ZMod 5) = (-1 : ZMod 5))) := by
              by_cases hhp1 : 1 ≤ td.hPosLbl g (some p)
              · have hjp1 : td.jPosLbl g (some p) = 1 := by have := td.hPosLbl_le_jPosLbl g (some p); dsimp only [jLbl, hLbl] at hj_eq_h hh1; omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhp1
                rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM1⟩
                rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hAeq : A = p.1 := by
                  have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
                  have heclA : td.endEdge τ₀ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
                    ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
                  have hA1 : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                  exact ((td.endBlock_spec hτ₀p).2.2 A hA heclA).trans hA1
                subst hAeq
                have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hres.1).1 heA)
                obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
                have hx1 : x₁ ∈ p.1 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                have hx2 : x₂ ∈ p.1 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                refine ⟨x₁, x₂, hne12,
                  Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx1).2⟩),
                  Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx2).1, (Finset.mem_inter.mp hx2).2⟩),
                  Or.inr fun x hx => ?_⟩
                have hxS : x ∈ p.1 ∩ td.singletons := hcl.1 (hpair ▸ hx)
                have hss := td.singleton_terminal_sides (side := true) hres.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
                have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                  exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
                have hend1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 1 := by
                  have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                      (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (td.privSet_terminal_and_fixed_label hq6 hp
                      (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hxS).1, (Finset.mem_inter.mp hxS).2⟩))).2.1 τ
                      (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                  have hle := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at hle
                  have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card :=
                    Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hpair ▸ hx⟩⟩
                  omega
                have hmod := td.group_mod5_eq hq6 hg x; rw [hst0, hend1] at hmod; simpa using hmod.symm
              · have hhn1 : 1 ≤ td.hNegLbl g (some p) := by dsimp only [hLbl] at hh1; omega
                have hjn1 : td.jNegLbl g (some p) = 1 := by have := td.hNegLbl_le_jNegLbl g (some p); dsimp only [jLbl, hLbl] at hj_eq_h hh1; omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhn1
                rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM2⟩
                rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hBeq : B = p.2 := by
                  have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
                  have heclB : td.startEdge τ₀ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
                    ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
                  have hB1 : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                  exact ((td.startBlock_spec hτ₀p).2.2 B hB heclB).trans hB1
                subst hBeq
                have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hres.2.1).1 heB)
                obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
                have hx1 : x₁ ∈ p.2 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                have hx2 : x₂ ∈ p.2 ∩ td.singletons := hcl.1 (by rw [hpair]; simp)
                refine ⟨x₁, x₂, hne12,
                  Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx1).2⟩),
                  Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx2).1, (Finset.mem_inter.mp hx2).2⟩),
                  Or.inl fun x hx => ?_⟩
                have hxS : x ∈ p.2 ∩ td.singletons := hcl.1 (hpair ▸ hx)
                have hss := td.singleton_terminal_sides (side := false) hres.2.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
                have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                  exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
                have hst1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 1 := by
                  have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                      (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (td.privSet_terminal_and_fixed_label hq6 hp
                      (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hxS).1, (Finset.mem_inter.mp hxS).2⟩))).1 τ
                      (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                  have hle := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at hle
                  have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card :=
                    Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hpair ▸ hx⟩⟩
                  omega
                have hmod := td.group_mod5_eq hq6 hg x; rw [hend0, hst1] at hmod; simpa using hmod.symm
            obtain ⟨x₁, x₂, hne12, hx1p, hx2p, hboth⟩ := hmarked_two
            have hsub_s1 : ∀ x ∈ ({x₁, x₂} : Finset V),
                (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x) ⊆ {s₁} ∧
                (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x) ⊆ {s₁} := by
              intro x hx
              have hxp : x ∈ td.privSetQ6 p := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have hpt := td.privSet_terminal_and_fixed_label hq6 hp hxp
              refine ⟨fun s hs => ?_, fun s hs => ?_⟩
              · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inl hap) with hlp | hl0
                · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
                · exact absurd (hap ▸ hxp) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).1
              · rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                rcases hpt.2.2 s (Finset.mem_inter.mp hsF).2 (Or.inr hap) with hlp | hl0
                · exact hs₁ ▸ Finset.mem_filter.mpr ⟨hsF, hlp⟩
                · exact absurd (hap ▸ hxp) (hunt s (Finset.mem_filter.mpr ⟨hsF, hl0⟩)).2
            rcases hboth with hplus | hminus
            · have hap : ∀ x ∈ ({x₁, x₂} : Finset V), td.apexPos s₁.1 = x := fun x hx => by
                by_contra hne
                have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                  exact hne ((Finset.mem_singleton.mp ((hsub_s1 x hx).1 hs)) ▸ (Finset.mem_filter.mp hs).2)
                have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card ≤ 1 :=
                  (Finset.card_le_card (hsub_s1 x hx).2).trans (by simp)
                have h1 := hplus x hx; rw [h0] at h1
                interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card <;>
                  (norm_num at h1; exact absurd h1 (by decide))
              exact hne12 ((hap x₁ (by simp)).symm.trans (hap x₂ (by simp)))
            · have han : ∀ x ∈ ({x₁, x₂} : Finset V), td.apexNeg s₁.1 = x := fun x hx => by
                by_contra hne
                have h0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                  exact hne ((Finset.mem_singleton.mp ((hsub_s1 x hx).2 hs)) ▸ (Finset.mem_filter.mp hs).2)
                have hle1 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card ≤ 1 :=
                  (Finset.card_le_card (hsub_s1 x hx).1).trans (by simp)
                have h1 := hminus x hx; rw [h0] at h1
                interval_cases ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card <;>
                  (norm_num at h1; exact absurd h1 (by decide))
              exact hne12 ((han x₁ (by simp)).symm.trans (han x₂ (by simp)))
        · -- `f_p = 0`: active implies `j_p ≥ 1`! Either some terminal hits a singleton (forcing `j_p ≥ 5 ⇒ B_p ≥ 4`),
          -- or ALL terminals are `{y, x}` (`x ∈ p.1 ∩ p.2`) on `y`'s unique side, giving `±1 = 0 (mod 5)` at `x`!
          have hfp0 : td.fLbl g (some p) = 0 := by omega
          by_cases hexS : (∃ τ ∈ g ∩ td.pathTrails, td.endLabel τ = some p ∧ ∃ s ∈ td.endEdge τ, s ∈ td.singletons) ∨
              (∃ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p ∧ ∃ s ∈ td.startEdge τ, s ∈ td.singletons)
          · rcases hexS with ⟨τ, hτ, hlbl, s, hse, hsS⟩ | ⟨τ, hτ, hlbl, s, hse, hsS⟩
            · have hAeq : td.endBlock τ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
              have hsA : s ∈ p.1 := (mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec (Finset.mem_inter.mp hτ).2).2.1)).1 hse
              have hsp : s ∈ td.privSetQ6 p := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hsA, hsS⟩)
              have h5 := hsing_forces5 true s hsp hsS (fun _ => hsA) (fun h => by cases h)
                (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ hsp), fun h => (hunt s0 hs0).2 (h ▸ hsp)⟩) hfp0 ⟨τ, hτ, hse⟩
              simp only [↓reduceIte] at h5; dsimp only [BLbl, jLbl]; omega
            · have hBeq : td.startBlock τ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
              have hsB : s ∈ p.2 := (mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec (Finset.mem_inter.mp hτ).2).2.1)).1 hse
              have hsp : s ∈ td.privSetQ6 p := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hsB, hsS⟩)
              have h5 := hsing_forces5 false s hsp hsS (fun h => by cases h) (fun _ => hsB)
                (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ hsp), fun h => (hunt s0 hs0).2 (h ▸ hsp)⟩) hfp0 ⟨τ, hτ, hse⟩
              simp only [Bool.false_eq_true, ↓reduceIte] at h5; dsimp only [BLbl, jLbl]; omega
          · exfalso; push Not at hexS
            -- Pick ANY active terminal `τ₀` of label `p`: it must be `{y, x}` (`x ∈ p.1 ∩ p.2`), and NO opposite terminal hits `x`!
            have hjp_pos : 0 < td.jPosLbl g (some p) + td.jNegLbl g (some p) := by dsimp only [jLbl] at hact; omega
            by_cases hp1 : 0 < td.jPosLbl g (some p)
            · obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hp1
              rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl⟩
              obtain ⟨_, hy1, x, hxCore, heq⟩ := hnoSing_only_y (side := true) hτ₀g hlbl (hexS.1 τ₀ hτ₀g hlbl)
              simp only [↓reduceIte] at heq
              have hyn2 : y ∉ p.2 := fun hy2 => hyNotCore (Finset.mem_inter.mpr ⟨hy1, hy2⟩)
              have hxp : x ∈ td.privSetQ6 p := Finset.mem_union_left _ hxCore
              have hpt := td.privSet_terminal_and_fixed_label hq6 hp hxp
              have hmod := hpriv_rhs0 x hxp (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ hxp), fun h => (hunt s0 hs0).2 (h ▸ hxp)⟩) hfp0
              have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe⟩
                have hl := hpt.1 τ (Finset.mem_inter.mp hτg).2 hxe
                exact hyn2 (hnoSing_only_y (side := false) hτg hl (hexS.2 τ hτg hl)).2.1
              have hend1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 1 := by
                refine Finset.card_eq_one.mpr ⟨τ₀, Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨Finset.mem_filter.mpr ⟨hτ₀g, by rw [heq]; simp⟩, fun τ hτ => ?_⟩⟩
                rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe⟩
                have hl := hpt.2.1 τ (Finset.mem_inter.mp hτg).2 hxe
                obtain ⟨_, _, x', hx'Core, heq'⟩ := hnoSing_only_y (side := true) hτg hl (hexS.1 τ hτg hl)
                simp only [↓reduceIte] at heq'
                have hx'eq : x' = x := by
                  rw [heq'] at hxe; simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
                  exact (hxe.resolve_left (fun h => hyNotCore (h ▸ hxCore))).symm
                exact td.endEdge_inj (Finset.mem_inter.mp hτg).2 (Finset.mem_inter.mp hτ₀g).2 (heq'.trans (hx'eq ▸ heq.symm))
              rw [hst0, hend1] at hmod; norm_num at hmod; exact absurd hmod (by decide)
            · have hn1 : 0 < td.jNegLbl g (some p) := by omega
              obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hn1
              rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl⟩
              obtain ⟨_, hy2, x, hxCore, heq⟩ := hnoSing_only_y (side := false) hτ₀g hlbl (hexS.2 τ₀ hτ₀g hlbl)
              simp only [Bool.false_eq_true, ↓reduceIte] at heq
              have hyn1 : y ∉ p.1 := fun hy1 => hyNotCore (Finset.mem_inter.mpr ⟨hy1, hy2⟩)
              have hxp : x ∈ td.privSetQ6 p := Finset.mem_union_left _ hxCore
              have hpt := td.privSet_terminal_and_fixed_label hq6 hp hxp
              have hmod := hpriv_rhs0 x hxp (fun s0 hs0 => ⟨fun h => (hunt s0 hs0).1 (h ▸ hxp), fun h => (hunt s0 hs0).2 (h ▸ hxp)⟩) hfp0
              have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe⟩
                have hl := hpt.2.1 τ (Finset.mem_inter.mp hτg).2 hxe
                exact hyn1 (hnoSing_only_y (side := true) hτg hl (hexS.1 τ hτg hl)).2.1
              have hst1 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 1 := by
                refine Finset.card_eq_one.mpr ⟨τ₀, Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨Finset.mem_filter.mpr ⟨hτ₀g, by rw [heq]; simp⟩, fun τ hτ => ?_⟩⟩
                rcases Finset.mem_filter.mp hτ with ⟨hτg, hxe⟩
                have hl := hpt.1 τ (Finset.mem_inter.mp hτg).2 hxe
                obtain ⟨_, _, x', hx'Core, heq'⟩ := hnoSing_only_y (side := false) hτg hl (hexS.2 τ hτg hl)
                simp only [Bool.false_eq_true, ↓reduceIte] at heq'
                have hx'eq : x' = x := by
                  rw [heq'] at hxe; simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
                  exact (hxe.resolve_left (fun h => hyNotCore (h ▸ hxCore))).symm
                exact td.startEdge_inj (Finset.mem_inter.mp hτg).2 (Finset.mem_inter.mp hτ₀g).2 (heq'.trans (hx'eq ▸ heq.symm))
              rw [hend0, hst1] at hmod; norm_num at hmod; exact absurd hmod (by decide)
    -- Now prove `1 ≤ retP g p` even when touched (`f0 = 1`)!
    have hret1 : 1 ≤ td.retP g p := by
      by_cases hunt : ∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
          td.apexPos s.1 ∉ td.privSetQ6 p ∧ td.apexNeg s.1 ∉ td.privSetQ6 p
      · exact (by omega : 1 ≤ 2).trans (hunt_ge2 hunt)
      · push Not at hunt
        obtain ⟨s₀, hs₀mem, hs₀hit⟩ := hunt
        have hf0_eq1 : td.fLbl g none = 1 := by
          have h1 : 1 ≤ td.fLbl g none := Finset.card_pos.mpr ⟨s₀, hs₀mem⟩; omega
        have hs₀_eq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none) = {s₀} := by
          obtain ⟨s', hs'⟩ := Finset.card_eq_one.mp hf0_eq1
          have : s₀ ∈ ({s'} : Finset _) := hs' ▸ hs₀mem; rw [Finset.mem_singleton] at this; subst this; exact hs'
        have hs₀_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs₀mem).1).2).1).1
        have hnot_both : ¬ (td.apexPos s₀.1 ∈ labelSetQ6 p ∧ td.apexNeg s₀.1 ∈ labelSetQ6 p) := fun hboth => by
          have hsome := (td.twinLabel_eq_some_iff hq6 hs₀_tp).mpr ⟨hp, hboth.1, hboth.2⟩
          rw [(Finset.mem_filter.mp hs₀mem).2] at hsome; cases hsome
        have hpriv_sub : td.privSetQ6 p ⊆ labelSetQ6 p :=
          Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_left) Finset.inter_subset_left
        let w := if td.apexPos s₀.1 ∈ td.privSetQ6 p then td.apexPos s₀.1 else td.apexNeg s₀.1
        have hno0_ne : ∀ x ∈ td.privSetQ6 p, x ≠ w →
            ∀ s ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none),
              td.apexPos s.1 ≠ x ∧ td.apexNeg s.1 ≠ x := by
          intro x hxp hxw s hs
          have hseq : s = s₀ := Finset.mem_singleton.mp (hs₀_eq ▸ hs); rcases hseq.symm with rfl
          by_cases h1 : td.apexPos s₀.1 ∈ td.privSetQ6 p
          · have h2 : td.apexNeg s₀.1 ∉ labelSetQ6 p := fun hn => hnot_both ⟨hpriv_sub h1, hn⟩
            have hw : w = td.apexPos s₀.1 := by simp [w, h1]
            exact ⟨fun heq => hxw (heq.symm.trans hw.symm), fun heq => h2 (heq ▸ hpriv_sub hxp)⟩
          · have h2 : td.apexNeg s₀.1 ∈ td.privSetQ6 p := by tauto
            have h1' : td.apexPos s₀.1 ∉ labelSetQ6 p := fun hp' => hnot_both ⟨hp', hpriv_sub h2⟩
            have hw : w = td.apexNeg s₀.1 := by simp [w, h1]
            exact ⟨fun heq => h1' (heq ▸ hpriv_sub hxp), fun heq => hxw (heq.symm.trans hw.symm)⟩
        by_cases hfp1 : 1 ≤ td.fLbl g (some p)
        · dsimp only [retP, BLbl]; omega
        · have hfp0 : td.fLbl g (some p) = 0 := by omega
          by_cases hB2 : 2 ≤ td.BLbl g (some p)
          · dsimp only [retP]; omega
          · -- `f_p = 0` and `j_p - h_p ≤ 1` (with `j_p ≥ 1`, `h_p ≤ 1`)!
            -- First rule out `h_p = 1` (so `j_p ≤ 2`): marked edge `{x₁, x₂}` has `x ∈ {x₁, x₂}, x ≠ w`, giving `1 ≤ deg ≤ 2 < 5`, impossible!
            have hh0 : td.hLbl g (some p) = 0 := by
              by_contra hne0
              have hh1 : td.hLbl g (some p) = 1 := by omega
              have hjle2 : td.jLbl g (some p) ≤ 2 := by dsimp only [BLbl] at hB2; omega
              by_cases hhp1 : 1 ≤ td.hPosLbl g (some p)
              · obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhp1
                rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM1⟩
                rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hAeq : A = p.1 := by
                  have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
                  have heclA : td.endEdge τ₀ ∈ cliqueEdges A := mem_cliqueEdges_iff.mpr
                    ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩
                  have hA1 : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                  exact ((td.endBlock_spec hτ₀p).2.2 A hA heclA).trans hA1
                subst hAeq
                have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hres.1).1 heA)
                obtain ⟨x, hx⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                rcases hx with ⟨hxe, hxw⟩
                have hxS := hcl.1 hxe
                have hxp : x ∈ td.privSetQ6 p := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hxS).1, (Finset.mem_inter.mp hxS).2⟩)
                have h5 := hsing_forces5 true x hxp (Finset.mem_inter.mp hxS).2 (fun _ => (Finset.mem_inter.mp hxS).1) (fun h => by cases h)
                  (hno0_ne x hxp hxw) hfp0 ⟨τ₀, hτ₀g, hxe⟩
                simp only [↓reduceIte] at h5; dsimp only [jLbl] at hjle2; omega
              · have hhn1 : 1 ≤ td.hNegLbl g (some p) := by dsimp only [hLbl] at hh1; omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhn1
                rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM2⟩
                rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hBeq : B = p.2 := by
                  have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
                  have heclB : td.startEdge τ₀ ∈ cliqueEdges B := mem_cliqueEdges_iff.mpr
                    ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩
                  have hB1 : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                  exact ((td.startBlock_spec hτ₀p).2.2 B hB heclB).trans hB1
                subst hBeq
                have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hres.2.1).1 heB)
                obtain ⟨x, hx⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                rcases hx with ⟨hxe, hxw⟩
                have hxS := hcl.1 hxe
                have hxp : x ∈ td.privSetQ6 p := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hxS).1, (Finset.mem_inter.mp hxS).2⟩)
                have h5 := hsing_forces5 false x hxp (Finset.mem_inter.mp hxS).2 (fun h => by cases h) (fun _ => (Finset.mem_inter.mp hxS).1)
                  (hno0_ne x hxp hxw) hfp0 ⟨τ₀, hτ₀g, hxe⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at h5; dsimp only [jLbl] at hjle2; omega
            -- Now `h_p = 0, f_p = 0, j_p = 1`: unique terminal `e₀` MUST contain `y` (its endpoint `≠ w` cannot be in `privSetQ6 p`), so `uP = 1`!
            have hj1 : td.jLbl g (some p) = 1 := by dsimp only [BLbl] at hB2; omega
            have hu1 : 1 ≤ td.uP g p := by
              by_cases hp1 : td.jPosLbl g (some p) = 1
              · have h0n : td.jNegLbl g (some p) = 0 := by dsimp only [jLbl] at hj1; omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hp1
                have hτ₀m : τ₀ ∈ (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := by rw [hτ₀]; simp
                rcases Finset.mem_filter.mp hτ₀m with ⟨hτ₀g, hlbl⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hAeq : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                have hcl := mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec hτ₀p).2.1)
                obtain ⟨z, hze, hzw⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                have hzy : z = y := by
                  by_contra hne
                  have hzp := hmem_priv_of_ne_y z (Finset.mem_union_left _ (hcl.1 hze)) hne
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp hzp
                  have hmod := hpriv_rhs0 z hzp (hno0_ne z hzp hzw) hfp0
                  have hst0 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at this; omega
                  have hend1 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ)).card = 1 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have hle := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at hle
                    have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ)).card :=
                      Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hze⟩⟩
                    omega
                  rw [hst0, hend1] at hmod; revert hmod; decide
                have hupos : 1 ≤ td.uPosP g p := Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hlbl, y, hyOpt, hzy ▸ hze⟩⟩
                dsimp only [uP]; omega
              · have hn1 : td.jNegLbl g (some p) = 1 := by dsimp only [jLbl] at hj1; omega
                have h0p : td.jPosLbl g (some p) = 0 := by dsimp only [jLbl] at hj1; omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hn1
                have hτ₀m : τ₀ ∈ (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := by rw [hτ₀]; simp
                rcases Finset.mem_filter.mp hτ₀m with ⟨hτ₀g, hlbl⟩
                have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                have hBeq : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                have hcl := mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec hτ₀p).2.1)
                obtain ⟨z, hze, hzw⟩ := Finset.exists_mem_ne (by rw [hcl.2]; omega) w
                have hzy : z = y := by
                  by_contra hne
                  have hzp := hmem_priv_of_ne_y z (Finset.mem_union_right _ (hcl.1 hze)) hne
                  have hpt := td.privSet_terminal_and_fixed_label hq6 hp hzp
                  have hmod := hpriv_rhs0 z hzp (hno0_ne z hzp hzw) hfp0
                  have hend0 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ)).card = 0 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.2.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g (some p) at this; omega
                  have hst1 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ)).card = 1 := by
                    have hsub : (g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, hpt.1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2⟩
                    have hle := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g (some p) at hle
                    have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ)).card :=
                      Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hze⟩⟩
                    omega
                  rw [hend0, hst1] at hmod; revert hmod; decide
                have huneg : 1 ≤ td.uNegP g p := Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hlbl, y, hyOpt, hzy ▸ hze⟩⟩
                dsimp only [uP]; omega
            dsimp only [retP, BLbl]; omega
    exact ⟨hret1, hunt_ge2, fun h => by omega⟩

/-- **Complete Per-Group Local Budget at `q = 6` (`d = 5`, Paper Eq. 13):**
For EVERY trail group `g ∈ td.trailGroups`:
  `4 + H(g) + (if groupLabel g = none then ∑ p ∈ excPairsQ6, min (demandQ6 p) (B_p(g) - u_p(g)) else 0) ≤ 2 * k(g) + 2 * F(g)`! -/
theorem group_budget_q6 (hq6 : q = 6) (hb : 0 < td.b)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups) :
    4 + (td.hLbl g none + ∑ p ∈ td.excPairsQ6, td.hLbl g (some p)) +
      (if td.groupLabel g = none then
        ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) else 0) ≤
      2 * (g ∩ td.pathTrails).card + 2 * (g.biUnion id ∩ td.fixedSlots).card := by
  have hsumB := td.sum_BLbl_eq hq6 (g := g)
  -- Equivalently, we need `4 ≤ BLbl g none + ∑ p ∈ excPairsQ6, (if groupLabel g = none then retP g p else BLbl g (some p))`!
  suffices h4 : 4 ≤ td.BLbl g none +
      ∑ p ∈ td.excPairsQ6, if td.groupLabel g = none then td.retP g p else td.BLbl g (some p) by
    by_cases hg0 : td.groupLabel g = none
    · simp only [hg0, ↓reduceIte] at h4 ⊢
      have hsplit : (∑ p ∈ td.excPairsQ6, td.retP g p) +
          (∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p)) =
          ∑ p ∈ td.excPairsQ6, td.BLbl g (some p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hle : min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) ≤ td.BLbl g (some p) :=
          (min_le_right _ _).trans (Nat.sub_le _ _)
        dsimp only [retP]; omega
      omega
    · simp only [hg0, ↓reduceIte] at h4 ⊢; omega
  -- Case 1: `groupLabel g = some p` (a single exceptional pair `p` owns the ENTIRE group `g`!)
  by_cases hg0 : td.groupLabel g = none
  · simp only [hg0, ↓reduceIte]
    -- Case 1a: `f_0 ≥ 2` or `h_0 ≥ 1` ⇒ `BLbl g none ≥ 4`!
    by_cases hf2 : 2 ≤ td.fLbl g none
    · have : 4 ≤ td.BLbl g none := by dsimp only [BLbl]; omega
      omega
    · by_cases hh0 : 1 ≤ td.hLbl g none
      · have := td.B0_ge_four_of_h0_pos hq6 hg hh0; omega
      · have hh0_eq : td.hLbl g none = 0 := by omega
        let Act := td.excPairsQ6.filter (fun p => 0 < td.jLbl g (some p) + td.fLbl g (some p))
        have hAct_sum : ∑ p ∈ Act, td.retP g p ≤ ∑ p ∈ td.excPairsQ6, td.retP g p :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        by_cases hf0 : td.fLbl g none = 0
        · -- **`f_0 = 0`**: every `p ∈ Act` is untouched, so `retP g p ≥ 2`!
          have hret2 : ∀ p ∈ Act, 2 ≤ td.retP g p := fun p hp =>
            (td.active_label_retP_bounds hq6 hg (by omega) (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).2.1
              fun s hs => absurd hs ((Finset.card_eq_zero.mp hf0) ▸ Finset.notMem_empty s)
          by_cases hA2 : 2 ≤ Act.card
          · have h4 : 4 ≤ ∑ p ∈ Act, td.retP g p :=
              calc 4 ≤ 2 * Act.card := by omega
                _ = ∑ _p ∈ Act, 2 := by simp [mul_comm]
                _ ≤ ∑ p ∈ Act, td.retP g p := Finset.sum_le_sum hret2
            omega
          · by_cases hA1 : Act.card = 1
            · -- `Act = {p}`, `f_0 = 0, h_0 = 0`: since `groupLabel g = none`, `j_0 ≥ 1`, and `j_0 = 1` is impossible!
              obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hA1
              have hp_mem : p ∈ Act := by rw [hpEq]; simp
              have hpExc := (Finset.mem_filter.mp hp_mem).1
              have hret_p : 2 ≤ td.retP g p := hret2 p hp_mem
              have hret_ge2 : 2 ≤ ∑ p' ∈ td.excPairsQ6, td.retP g p' := by
                have := hAct_sum; rw [hpEq, Finset.sum_singleton] at this; omega
              -- Show `j_0 ≠ 0` (else `groupLabel g = some p`, contradicting `hg0`!):
              have hj0_ne0 : td.jLbl g none ≠ 0 := by
                intro hj0
                have hP : ∀ τ ∈ g ∩ td.pathTrails, td.startLabel τ = some p ∧ td.endLabel τ = some p := by
                  intro τ hτ
                  constructor
                  · cases hl : td.startLabel τ with
                    | none =>
                      have : 1 ≤ td.jNegLbl g none := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                      dsimp only [jLbl] at hj0; omega
                    | some p' =>
                      have hp'Exc := ((td.resLabel_eq_some_iff hq6).mp hl).1
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hp'Exc, by
                        have : 1 ≤ td.jNegLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rw [hp'Act]
                  · cases hl : td.endLabel τ with
                    | none =>
                      have : 1 ≤ td.jPosLbl g none := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                      dsimp only [jLbl] at hj0; omega
                    | some p' =>
                      have hp'Exc := ((td.resLabel_eq_some_iff hq6).mp hl).1
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hp'Exc, by
                        have : 1 ≤ td.jPosLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rw [hp'Act]
                have hF : ∀ s ∈ g.biUnion id ∩ td.fixedSlots, td.twinLabel s.1 = some p := by
                  intro s hs
                  cases hl : td.twinLabel s.1 with
                  | none =>
                    have : 1 ≤ td.fLbl g none := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hl⟩⟩
                    omega
                  | some p' =>
                    have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1).1
                    have hp'Exc := ((td.twinLabel_eq_some_iff hq6 htp).mp hl).1
                    have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hp'Exc, by
                      have : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hl⟩⟩
                      omega⟩
                    rw [hpEq, Finset.mem_singleton] at hp'Act; rw [hp'Act]
                have hsome := (td.groupLabel_eq_some_iff hb hg).mpr ⟨hpExc, hP, hF⟩
                rw [hg0] at hsome; cases hsome
              -- Show `j_0 ≠ 1`: the single label-`0` terminal `e₀` has an endpoint `x ∉ labelSetQ6 p`, giving `±1 = 0 (mod 5)`!
              have hj0_ge2 : 2 ≤ td.jLbl g none := by
                by_contra hlt2
                have hj0_1 : td.jLbl g none = 1 := by omega
                -- Extract unique label-0 terminal `e₀` and an endpoint `x ∈ e₀` with `x ∉ labelSetQ6 p`!
                have hcontra_x : ∀ (x : V), x ∉ labelSetQ6 p →
                    (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 1 ∧
                     ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0) ∨
                    (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 ∧
                     ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 1) → False := by
                  intro x hxnL hdeg
                  have hmod := td.group_mod5_eq hq6 hg x
                  -- No fixed slot in `g` touches `x` (all fixed slots of `g` have label `some p`, so both apices ∈ `labelSetQ6 p`!)
                  have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                    rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    cases hl : td.twinLabel s.1 with
                    | none =>
                      exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hf0) ▸ Finset.mem_filter.mpr ⟨hsF, hl⟩)
                    | some p' =>
                      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hsF).2).1).1
                      have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsF, hl⟩⟩; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; subst hp'Act
                      exact hxnL (hap ▸ hsp.2.1)
                  have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                    rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    cases hl : td.twinLabel s.1 with
                    | none =>
                      exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hf0) ▸ Finset.mem_filter.mpr ⟨hsF, hl⟩)
                    | some p' =>
                      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hsF).2).1).1
                      have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsF, hl⟩⟩; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; subst hp'Act
                      exact hxnL (hap ▸ hsp.2.2)
                  rw [hfp0, hfn0] at hmod
                  rcases hdeg with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> (rw [h1, h0] at hmod; revert hmod; decide)
                have hnotL_of_lbl0 : ∀ {side : Bool} {Q : Finset V} {e : Finset V},
                    Q ∈ td.sideBlocks side → td.resLabel side Q = none → e ∈ cliqueEdges Q →
                    ∃ x ∈ e, x ∉ labelSetQ6 p := by
                  intro side Q e hQ hQ0 heQ
                  have hcl := mem_cliqueEdges_iff.mp heQ
                  by_contra hall; push Not at hall
                  -- Both endpoints of `e` lie in `labelSetQ6 p`, and since `Q` has label `none`, neither lies in `privSetQ6 p`!
                  have hsub : e ⊆ labelSetQ6 p \ td.privSetQ6 p := fun x hx => by
                    refine Finset.mem_sdiff.mpr ⟨hall x hx, fun hxp => ?_⟩
                    rcases td.mem_privSetQ6_only_pair hpExc hxp hQ (hcl.1 hx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · have hsome := (td.resLabel_eq_some_iff hq6).mpr ⟨hpExc, Or.inl ⟨rfl, rfl⟩⟩; rw [hQ0] at hsome; cases hsome
                    · have hsome := (td.resLabel_eq_some_iff hq6).mpr ⟨hpExc, Or.inr ⟨rfl, rfl⟩⟩; rw [hQ0] at hsome; cases hsome
                  have hc := Finset.card_le_card hsub
                  rw [hcl.2, td.excPairsQ6_labelSet_sdiff_privSet_card hq6 hpExc] at hc
                  have hd1 : 1 ≤ td.demandQ6 p := by dsimp only [demandQ6]; split_ifs <;> omega
                  omega
                -- Any terminal hitting `x ∉ labelSetQ6 p` MUST have label `none`!
                have hnotL_lbl0 : ∀ x, x ∉ labelSetQ6 p →
                    (∀ τ ∈ g ∩ td.pathTrails, x ∈ td.startEdge τ → td.startLabel τ = none) ∧
                    (∀ τ ∈ g ∩ td.pathTrails, x ∈ td.endEdge τ → td.endLabel τ = none) := by
                  intro x hxnL
                  refine ⟨fun τ hτ hxe => ?_, fun τ hτ hxe => ?_⟩
                  · cases hl : td.startLabel τ with
                    | none => rfl
                    | some p' =>
                      have hsp := (td.resLabel_eq_some_iff hq6).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.jNegLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rcases hp'Act.symm with rfl
                      have hBeq : td.startBlock τ = p.2 := by rcases hsp.2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                      exact absurd (Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec (Finset.mem_inter.mp hτ).2).2.1)).1 hxe)) hxnL
                  · cases hl : td.endLabel τ with
                    | none => rfl
                    | some p' =>
                      have hsp := (td.resLabel_eq_some_iff hq6).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.jPosLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rcases hp'Act.symm with rfl
                      have hAeq : td.endBlock τ = p.1 := by rcases hsp.2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                      exact absurd (Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec (Finset.mem_inter.mp hτ).2).2.1)).1 hxe)) hxnL
                by_cases hp1 : td.jPosLbl g none = 1
                · have h0n : td.jNegLbl g none = 0 := by dsimp only [jLbl] at hj0_1; omega
                  obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hp1
                  have hτ₀m : τ₀ ∈ (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none) := by rw [hτ₀]; simp
                  rcases Finset.mem_filter.mp hτ₀m with ⟨hτ₀g, hlbl⟩
                  have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                  obtain ⟨x, hxe, hxnL⟩ := hnotL_of_lbl0 (td.endBlock_spec hτ₀p).1 hlbl (td.endBlock_spec hτ₀p).2.1
                  apply hcontra_x x hxnL; refine Or.inr ⟨?_, ?_⟩
                  · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (hnotL_lbl0 x hxnL).1 τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g none at this; omega
                  · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (hnotL_lbl0 x hxnL).2 τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2⟩
                    have hle := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g none at hle
                    have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card :=
                      Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hxe⟩⟩
                    omega
                · have hn1 : td.jNegLbl g none = 1 := by dsimp only [jLbl] at hj0_1; omega
                  have h0p : td.jPosLbl g none = 0 := by dsimp only [jLbl] at hj0_1; omega
                  obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hn1
                  have hτ₀m : τ₀ ∈ (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none) := by rw [hτ₀]; simp
                  rcases Finset.mem_filter.mp hτ₀m with ⟨hτ₀g, hlbl⟩
                  have hτ₀p := (Finset.mem_inter.mp hτ₀g).2
                  obtain ⟨x, hxe, hxnL⟩ := hnotL_of_lbl0 (td.startBlock_spec hτ₀p).1 hlbl (td.startBlock_spec hτ₀p).2.1
                  apply hcontra_x x hxnL; refine Or.inl ⟨?_, ?_⟩
                  · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = none) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (hnotL_lbl0 x hxnL).1 τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2⟩
                    have hle := Finset.card_le_card hsub; change _ ≤ td.jNegLbl g none at hle
                    have hge : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card :=
                      Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, hxe⟩⟩
                    omega
                  · have hsub : (g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ) ⊆
                        (g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = none) := fun τ hτ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, (hnotL_lbl0 x hxnL).2 τ (Finset.mem_filter.mp hτ).1 (Finset.mem_filter.mp hτ).2⟩
                    have := Finset.card_le_card hsub; change _ ≤ td.jPosLbl g none at this; omega
              have hB0_2 : 2 ≤ td.BLbl g none := by dsimp only [BLbl]; omega
              omega
            · -- `Act = ∅, f_0 = 0, h_0 = 0`: ALL fixed slots are `0` (`F = 0`), so `k ≥ 1`, and `k = 1` is impossible (`startEdge ≠ endEdge`)!
              have hA0 : Act = ∅ := Finset.card_eq_zero.mp (by omega)
              have hF0 : (g.biUnion id ∩ td.fixedSlots).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                cases hl : td.twinLabel s.1 with
                | none => exact Finset.notMem_empty s ((Finset.card_eq_zero.mp hf0) ▸ Finset.mem_filter.mpr ⟨hs, hl⟩)
                | some p' =>
                  have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1).1
                  have hp'Exc := ((td.twinLabel_eq_some_iff hq6 htp).mp hl).1
                  have hpos : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hl⟩⟩
                  exact Finset.notMem_empty p' (hA0 ▸ Finset.mem_filter.mpr ⟨hp'Exc, by omega⟩)
              have hk_pos : 1 ≤ (g ∩ td.pathTrails).card := by
                rcases td.group_paths_or_fixed_nonempty hb hg with hP | hF
                · exact Finset.card_pos.mpr hP
                · exfalso; have := Finset.card_pos.mpr hF; omega
              have hk_ge2 : 2 ≤ (g ∩ td.pathTrails).card := by
                by_contra hlt2
                have hk1 : (g ∩ td.pathTrails).card = 1 := by omega
                obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hk1
                have hτ₀p : τ₀ ∈ td.pathTrails := (Finset.mem_inter.mp (hτ₀ ▸ Finset.mem_singleton_self τ₀)).2
                have hne : td.startEdge τ₀ ≠ td.endEdge τ₀ := fun heq =>
                  (Finset.mem_sdiff.mp (td.startEdge_spec hτ₀p).2).2 (heq ▸ (Finset.mem_sdiff.mp (td.endEdge_spec hτ₀p).2).1)
                have hcard_st : (td.startEdge τ₀).card = 2 := (mem_cliqueEdges_iff.mp (td.startBlock_spec hτ₀p).2.1).2
                have hcard_end : (td.endEdge τ₀).card = 2 := (mem_cliqueEdges_iff.mp (td.endBlock_spec hτ₀p).2.1).2
                obtain ⟨x, hxst, hxne⟩ : ∃ x ∈ td.startEdge τ₀, x ∉ td.endEdge τ₀ := by
                  by_contra hall; push Not at hall
                  exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
                have hmod := td.group_mod5_eq hq6 hg x
                have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 :=
                  Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
                have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 :=
                  Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
                rw [hτ₀, hfp0, hfn0] at hmod
                simp only [Finset.filter_singleton, hxst, hxne, ↓reduceIte, Finset.card_singleton, Finset.card_empty,
                  Nat.cast_one, Nat.cast_zero, sub_zero] at hmod
                exact absurd hmod (by decide)
              have hj0_eq : td.jLbl g none = 2 * (g ∩ td.pathTrails).card := by
                have hsumB_all := td.sum_BLbl_eq hq6 (g := g)
                have hzeroP : ∀ p ∈ td.excPairsQ6, td.BLbl g (some p) = 0 ∧ td.hLbl g (some p) = 0 := by
                  intro p hp
                  have hnotA : p ∉ Act := hA0 ▸ Finset.notMem_empty p
                  have h0 : td.jLbl g (some p) + td.fLbl g (some p) = 0 := by
                    simp only [Act, Finset.mem_filter, hp, true_and] at hnotA; omega
                  have hle := td.hLbl_le_jLbl g (some p); dsimp only [BLbl]; omega
                have hs1 : ∑ p ∈ td.excPairsQ6, td.BLbl g (some p) = 0 := Finset.sum_eq_zero fun p hp => (hzeroP p hp).1
                have hs2 : ∑ p ∈ td.excPairsQ6, td.hLbl g (some p) = 0 := Finset.sum_eq_zero fun p hp => (hzeroP p hp).2
                rw [hs1, hs2, hF0] at hsumB_all; dsimp only [BLbl] at hsumB_all; omega
              have hB4 : 4 ≤ td.BLbl g none := by dsimp only [BLbl]; omega
              omega
        · -- **`f_0 = 1, h_0 = 0`**: `BLbl g none = j_0 + 2 ≥ 2`, need `j_0 + ∑_{p ∈ Act} retP g p ≥ 2`!
          have hf1 : td.fLbl g none = 1 := by omega
          have hB0_eq : td.BLbl g none = td.jLbl g none + 2 := by dsimp only [BLbl]; omega
          have hret1 : ∀ p ∈ Act, 1 ≤ td.retP g p := fun p hp =>
            (td.active_label_retP_bounds hq6 hg (by omega) (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1
          by_cases hA2 : 2 ≤ Act.card
          · have h2 : 2 ≤ ∑ p ∈ Act, td.retP g p :=
              calc 2 ≤ Act.card := hA2
                _ = ∑ _p ∈ Act, 1 := by simp
                _ ≤ ∑ p ∈ Act, td.retP g p := Finset.sum_le_sum hret1
            omega
          · by_cases hA1 : Act.card = 1
            · obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hA1
              have hp_mem : p ∈ Act := by rw [hpEq]; simp
              have hpExc := (Finset.mem_filter.mp hp_mem).1
              have hret_p1 : 1 ≤ td.retP g p := hret1 p hp_mem
              have hret_ge1 : 1 ≤ ∑ p' ∈ td.excPairsQ6, td.retP g p' := by
                have := hAct_sum; rw [hpEq, Finset.sum_singleton] at this; omega
              by_cases hj0_pos : 1 ≤ td.jLbl g none
              · omega
              · -- `j_0 = 0, Act = {p}, f_0 = 1`: if `retP g p ≥ 2` done; else `p` is touched partial,
                -- so the sole label-0 fixed slot `s₀` has its OTHER apex `z ∉ labelSetQ6 p`, giving `0 = ±1 (mod 5)`!
                have hj0 : td.jLbl g none = 0 := by omega
                by_cases hret_p2 : 2 ≤ td.retP g p
                · have := hAct_sum; rw [hpEq, Finset.sum_singleton] at this; omega
                · exfalso
                  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hf1
                  have hs₀m : s₀ ∈ (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none) := by rw [hs₀]; simp
                  have hs₀_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hs₀m).1).2).1).1
                  have hnot_both : ¬ (td.apexPos s₀.1 ∈ labelSetQ6 p ∧ td.apexNeg s₀.1 ∈ labelSetQ6 p) := fun hboth => by
                    have hsome := (td.twinLabel_eq_some_iff hq6 hs₀_tp).mpr ⟨hpExc, hboth.1, hboth.2⟩
                    rw [(Finset.mem_filter.mp hs₀m).2] at hsome; cases hsome
                  have hex_out : ∃ z, z ∉ labelSetQ6 p ∧ (td.apexPos s₀.1 = z ∨ td.apexNeg s₀.1 = z) := by
                    by_cases h1 : td.apexPos s₀.1 ∈ labelSetQ6 p
                    · exact ⟨td.apexNeg s₀.1, fun h2 => hnot_both ⟨h1, h2⟩, Or.inr rfl⟩
                    · exact ⟨td.apexPos s₀.1, h1, Or.inl rfl⟩
                  obtain ⟨z, hznL, hapz⟩ := hex_out
                  have hmod := td.group_mod5_eq hq6 hg z
                  -- No path terminal in `g` touches `z` (all path terminals have label `some p` since `j_0 = 0, Act = {p}`!)
                  have hst0 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.startEdge τ)).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                    rcases Finset.mem_filter.mp hτ with ⟨hτg, hze⟩
                    cases hl : td.startLabel τ with
                    | none =>
                      have : 1 ≤ td.jNegLbl g none := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτg, hl⟩⟩
                      dsimp only [jLbl] at hj0; omega
                    | some p' =>
                      have hsp := (td.resLabel_eq_some_iff hq6).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.jNegLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτg, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rcases hp'Act.symm with rfl
                      have hBeq : td.startBlock τ = p.2 := by rcases hsp.2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
                      exact hznL (Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp (hBeq ▸ (td.startBlock_spec (Finset.mem_inter.mp hτg).2).2.1)).1 hze))
                  have hend0 : ((g ∩ td.pathTrails).filter (fun τ => z ∈ td.endEdge τ)).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                    rcases Finset.mem_filter.mp hτ with ⟨hτg, hze⟩
                    cases hl : td.endLabel τ with
                    | none =>
                      have : 1 ≤ td.jPosLbl g none := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτg, hl⟩⟩
                      dsimp only [jLbl] at hj0; omega
                    | some p' =>
                      have hsp := (td.resLabel_eq_some_iff hq6).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.jPosLbl g (some p') := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτg, hl⟩⟩
                        dsimp only [jLbl]; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; rcases hp'Act.symm with rfl
                      have hAeq : td.endBlock τ = p.1 := by rcases hsp.2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
                      exact hznL (Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp (hAeq ▸ (td.endBlock_spec (Finset.mem_inter.mp hτg).2).2.1)).1 hze))
                  -- Only `s₀` can be a fixed slot in `g` touching `z`!
                  have hsub_pos : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = z) ⊆ {s₀} := fun s hs => by
                    rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    cases hl : td.twinLabel s.1 with
                    | none => exact hs₀ ▸ Finset.mem_filter.mpr ⟨hsF, hl⟩
                    | some p' =>
                      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hsF).2).1).1
                      have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsF, hl⟩⟩; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; subst hp'Act; exact absurd (hap ▸ hsp.2.1) hznL
                  have hsub_neg : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = z) ⊆ {s₀} := fun s hs => by
                    rcases Finset.mem_filter.mp hs with ⟨hsF, hap⟩
                    cases hl : td.twinLabel s.1 with
                    | none => exact hs₀ ▸ Finset.mem_filter.mpr ⟨hsF, hl⟩
                    | some p' =>
                      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hsF).2).1).1
                      have hsp := (td.twinLabel_eq_some_iff hq6 htp).mp hl
                      have hp'Act : p' ∈ Act := Finset.mem_filter.mpr ⟨hsp.1, by
                        have : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsF, hl⟩⟩; omega⟩
                      rw [hpEq, Finset.mem_singleton] at hp'Act; subst hp'Act; exact absurd (hap ▸ hsp.2.2) hznL
                  rw [hst0, hend0] at hmod
                  rcases hapz with h1 | h2
                  · have hpeq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = z) = {s₀} :=
                      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₀m).1, h1⟩,
                        fun s hs => Finset.mem_singleton.mp (hsub_pos hs)⟩
                    have hn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = z)).card = 0 := by
                      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                      exact td.apexPos_ne_apexNeg hs₀_tp (h1.trans ((Finset.mem_singleton.mp (hsub_neg hs)) ▸ (Finset.mem_filter.mp hs).2).symm)
                    rw [hpeq, Finset.card_singleton, hn0] at hmod; revert hmod; decide
                  · have hneq : (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = z) = {s₀} :=
                      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₀m).1, h2⟩,
                        fun s hs => Finset.mem_singleton.mp (hsub_neg hs)⟩
                    have hp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = z)).card = 0 := by
                      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
                      exact td.apexPos_ne_apexNeg hs₀_tp (((Finset.mem_singleton.mp (hsub_pos hs)) ▸ (Finset.mem_filter.mp hs).2).trans h2.symm)
                    rw [hneq, Finset.card_singleton, hp0] at hmod; revert hmod; decide
            · -- `Act = ∅, f_0 = 1, h_0 = 0`: `F = 1`, so `k ≥ 1` (else at `apexPos s₀.1`, `0 = 1 (mod 5)`!), hence `j_0 = 2*k ≥ 2`, `B_0 ≥ 4`!
              have hA0 : Act = ∅ := Finset.card_eq_zero.mp (by omega)
              have hF1 : (g.biUnion id ∩ td.fixedSlots).card = 1 := by
                have hF_eq : g.biUnion id ∩ td.fixedSlots = (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = none) := by
                  ext s; simp only [Finset.mem_filter]
                  refine ⟨fun hs => ⟨hs, ?_⟩, fun h => h.1⟩
                  cases hl : td.twinLabel s.1 with
                  | none => rfl
                  | some p' =>
                    have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1).1
                    have hp'Exc := ((td.twinLabel_eq_some_iff hq6 htp).mp hl).1
                    have hpos : 1 ≤ td.fLbl g (some p') := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hl⟩⟩
                    exact absurd (Finset.mem_filter.mpr ⟨hp'Exc, by omega⟩) (hA0 ▸ Finset.notMem_empty p')
                rw [hF_eq]; exact hf1
              have hk_pos : 1 ≤ (g ∩ td.pathTrails).card := by
                by_contra hk0
                have hPempty : g ∩ td.pathTrails = ∅ := Finset.card_eq_zero.mp (by omega)
                obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hF1
                have hs₀_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)).2).1).1
                have hmod := td.group_mod5_eq hq6 hg (td.apexPos s₀.1)
                rw [hPempty, hs₀] at hmod
                simp only [Finset.filter_empty, Finset.filter_singleton, Ne.symm (td.apexPos_ne_apexNeg hs₀_tp),
                  ↓reduceIte, Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, sub_zero] at hmod
                exact absurd hmod (by decide)
              have hzeroP : ∀ p ∈ td.excPairsQ6, td.BLbl g (some p) = 0 ∧ td.hLbl g (some p) = 0 := by
                intro p hp
                have hnotA : p ∉ Act := hA0 ▸ Finset.notMem_empty p
                have h0 : td.jLbl g (some p) + td.fLbl g (some p) = 0 := by
                  simp only [Act, Finset.mem_filter, hp, true_and] at hnotA; omega
                have hle := td.hLbl_le_jLbl g (some p); dsimp only [BLbl]; omega
              have hs1 : ∑ p ∈ td.excPairsQ6, td.BLbl g (some p) = 0 := Finset.sum_eq_zero fun p hp => (hzeroP p hp).1
              have hs2 : ∑ p ∈ td.excPairsQ6, td.hLbl g (some p) = 0 := Finset.sum_eq_zero fun p hp => (hzeroP p hp).2
              rw [hs1, hs2, hF1] at hsumB; dsimp only [BLbl] at hsumB; omega
  · -- **Case 2: `groupLabel g = some p` (`p` owns the ENTIRE group `g`!)**: prove `4 ≤ BLbl g (some p)`!
    simp only [hg0, ↓reduceIte]
    obtain ⟨p, hp_gl⟩ := Option.ne_none_iff_exists'.mp hg0
    have hsp := (td.groupLabel_eq_some_iff hb hg).mp hp_gl
    have hfp0_none : td.fLbl g none = 0 := by
      rw [fLbl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro s hs
      have h1 := hsp.2.2 s (Finset.mem_filter.mp hs).1; rw [(Finset.mem_filter.mp hs).2] at h1; cases h1
    have hact_p : 0 < td.jLbl g (some p) + td.fLbl g (some p) := by
      rcases td.group_paths_or_fixed_nonempty hb hg with ⟨τ, hτ⟩ | ⟨s, hs⟩
      · have : 1 ≤ td.jNegLbl g (some p) := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, (hsp.2.1 τ hτ).1⟩⟩
        dsimp only [jLbl]; omega
      · have : 1 ≤ td.fLbl g (some p) := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hsp.2.2 s hs⟩⟩; omega
    have hB_ge4 : 4 ≤ td.BLbl g (some p) := by
      have hret := td.active_label_retP_bounds hq6 hg (by omega) hsp.1 hact_p
      have hret2 : 2 ≤ td.retP g p := hret.2.1 fun s hs => absurd hs ((Finset.card_eq_zero.mp hfp0_none) ▸ Finset.notMem_empty s)
      by_cases hfull : td.demandQ6 p = 2
      · -- Full label: `2 ≤ BLbl - min 2 (BLbl - uP)` and `uP = 0` (since `sharedPtOpt = none`), so `BLbl ≥ 4`!
        have hu0 : td.uP g p = 0 := by
          have hnone := td.sharedPtOpt_of_full hq6 hsp.1 hfull
          have h1 : td.uPosP g p = 0 := by rw [uPosP, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ; rcases (Finset.mem_filter.mp hτ).2.2 with ⟨y, hy, _⟩; rw [hnone] at hy; cases hy
          have h2 : td.uNegP g p = 0 := by rw [uNegP, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ; rcases (Finset.mem_filter.mp hτ).2.2 with ⟨y, hy, _⟩; rw [hnone] at hy; cases hy
          dsimp only [uP]; omega
        dsimp only [retP] at hret2; omega
      · -- Partial label owning the ENTIRE group: `jPos = jNeg = k` (so `j_p = 2*k` is EVEN!), `B_p = 2*(k + f_p) - h_p`!
        have hpart : td.demandQ6 p = 1 := by dsimp only [demandQ6] at hfull ⊢; split_ifs at hfull ⊢ <;> omega
        have hjPos_eq : td.jPosLbl g (some p) = (g ∩ td.pathTrails).card := by
          dsimp only [jPosLbl]; congr 1; ext τ; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hτ; exact (hsp.2.1 τ hτ).2
        have hjNeg_eq : td.jNegLbl g (some p) = (g ∩ td.pathTrails).card := by
          dsimp only [jNegLbl]; congr 1; ext τ; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hτ; exact (hsp.2.1 τ hτ).1
        have hres := td.excPairs_mem_res hsp.1
        have hle2 := td.excPairsQ6_sing_le_two hq6 (Finset.mem_filter.mp hsp.1).1
        have hh_le1 : td.hLbl g (some p) ≤ 1 := by
          have h3 := (Finset.mem_filter.mp hsp.1).2.2
          have h1 : td.hPosLbl g (some p) ≤ markCountOfCard (p.1 ∩ td.singletons).card := by
            have hinj : Set.InjOn td.endEdge ↑((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)) :=
              fun τ₁ h1 τ₂ h2 heq => td.endEdge_inj (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
                (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2 heq
            have himg : ((g ∩ td.pathTrails).filter (fun τ => td.endLabel τ = some p ∧ td.endEdge τ ∈ td.M1Q6)).image td.endEdge ⊆ td.markEdgesQ6 p.1 := by
              intro e he; rcases Finset.mem_image.mp he with ⟨τ, hτ, rfl⟩
              rcases Finset.mem_filter.mp hτ with ⟨hτg, hlbl, heM1⟩
              have hAeq : td.endBlock τ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
              rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
              have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
              exact (((td.endBlock_spec (Finset.mem_inter.mp hτg).2).2.2 A hA (mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩)).trans hAeq) ▸ heA
            rw [hPosLbl, ← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card himg).trans (by rw [(td.markEdgesQ6_spec hq6 (side := true) hres.1).2.1])
          have h2 : td.hNegLbl g (some p) ≤ markCountOfCard (p.2 ∩ td.singletons).card := by
            have hinj : Set.InjOn td.startEdge ↑((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)) :=
              fun τ₁ h1 τ₂ h2 heq => td.startEdge_inj (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
                (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2 heq
            have himg : ((g ∩ td.pathTrails).filter (fun τ => td.startLabel τ = some p ∧ td.startEdge τ ∈ td.M2Q6)).image td.startEdge ⊆ td.markEdgesQ6 p.2 := by
              intro e he; rcases Finset.mem_image.mp he with ⟨τ, hτ, rfl⟩
              rcases Finset.mem_filter.mp hτ with ⟨hτg, hlbl, heM2⟩
              have hBeq : td.startBlock τ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
              rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
              have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
              exact (((td.startBlock_spec (Finset.mem_inter.mp hτg).2).2.2 B hB (mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩)).trans hBeq) ▸ heB
            rw [hNegLbl, ← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card himg).trans (by rw [(td.markEdgesQ6_spec hq6 (side := false) hres.2.1).2.1])
          dsimp only [hLbl, demandQ6, markCountOfCard] at hfull h1 h2 ⊢; split_ifs at hfull h1 h2 ⊢ <;> omega
        have hF_eq : g.biUnion id ∩ td.fixedSlots = (g.biUnion id ∩ td.fixedSlots).filter (fun s => td.twinLabel s.1 = some p) := by
          ext s; simp only [Finset.mem_filter]; exact ⟨fun hs => ⟨hs, hsp.2.2 s hs⟩, fun h => h.1⟩
        have hB3 : 3 ≤ td.BLbl g (some p) := by
          -- Even if `uP > 0`, check `k + f_p ≥ 2` directly!
          by_contra hlt3
          -- `BLbl = 2 * k - h_p + 2 * f_p ≤ 2` with `h_p ≤ 1` and `k + f_p ≥ 1` forces `k + f_p = 1`!
          have hkf1 : (g ∩ td.pathTrails).card + td.fLbl g (some p) = 1 := by
            dsimp only [BLbl, jLbl] at hlt3 hact_p; omega
          by_cases hk1 : (g ∩ td.pathTrails).card = 1
          · -- `k = 1, F = 0`: impossible (`startEdge ≠ endEdge`!)
            have hF0 : (g.biUnion id ∩ td.fixedSlots).card = 0 := by rw [hF_eq]; change td.fLbl g (some p) = 0; omega
            obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hk1
            have hτ₀p : τ₀ ∈ td.pathTrails := (Finset.mem_inter.mp (hτ₀ ▸ Finset.mem_singleton_self τ₀)).2
            have hne : td.startEdge τ₀ ≠ td.endEdge τ₀ := fun heq =>
              (Finset.mem_sdiff.mp (td.startEdge_spec hτ₀p).2).2 (heq ▸ (Finset.mem_sdiff.mp (td.endEdge_spec hτ₀p).2).1)
            have hc1 : (td.startEdge τ₀).card = 2 := (mem_cliqueEdges_iff.mp (td.startBlock_spec hτ₀p).2.1).2
            have hc2 : (td.endEdge τ₀).card = 2 := (mem_cliqueEdges_iff.mp (td.endBlock_spec hτ₀p).2.1).2
            obtain ⟨x, hxst, hxne⟩ : ∃ x ∈ td.startEdge τ₀, x ∉ td.endEdge τ₀ := by
              by_contra hall; push Not at hall; exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
            have hmod := td.group_mod5_eq hq6 hg x
            have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x)).card = 0 :=
              Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
            have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x)).card = 0 :=
              Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
            rw [hτ₀, hfp0, hfn0] at hmod
            simp only [Finset.filter_singleton, hxst, hxne, ↓reduceIte, Finset.card_singleton, Finset.card_empty,
              Nat.cast_one, Nat.cast_zero, sub_zero] at hmod
            exact absurd hmod (by decide)
          · -- `k = 0, F = 1`: impossible (`0 = 1 (mod 5)` at `apexPos s₀.1`!)
            have hk0 : g ∩ td.pathTrails = ∅ := Finset.card_eq_zero.mp (by omega)
            have hF1 : (g.biUnion id ∩ td.fixedSlots).card = 1 := by rw [hF_eq]; change td.fLbl g (some p) = 1; omega
            obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hF1
            have hs₀_tp := (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)).2).1).1
            have hmod := td.group_mod5_eq hq6 hg (td.apexPos s₀.1)
            rw [hk0, hs₀] at hmod
            simp only [Finset.filter_empty, Finset.filter_singleton, Ne.symm (td.apexPos_ne_apexNeg hs₀_tp),
              ↓reduceIte, Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, sub_zero] at hmod
            exact absurd hmod (by decide)
        -- Now `3 ≤ BLbl = 2*(k + f_p) - h_p` with `h_p ≤ 1`! Rule out `BLbl = 3` (`h_p = 1, k + f_p = 2`)!
        by_contra hlt4
        have hB_eq3 : td.BLbl g (some p) = 3 := by omega
        have hh1 : td.hLbl g (some p) = 1 := by dsimp only [BLbl, jLbl] at hB_eq3; omega
        have hkf2 : (g ∩ td.pathTrails).card + td.fLbl g (some p) = 2 := by dsimp only [BLbl, jLbl] at hB_eq3; omega
        -- Either `k = 2, F = 0` (marked singleton forces `k ≥ 5`!) or `k = 1, F = 1` (single slot can't balance two singletons of the same sign!)
        -- Note `k = 0` is impossible since `h_p = 1 ≤ j_p = 2*k`!
        have hk_pos : 1 ≤ (g ∩ td.pathTrails).card := by have := td.hLbl_le_jLbl g (some p); dsimp only [jLbl] at this; omega
        -- Extract the marked edge `{x₁, x₂}` of two distinct singletons!
        have hmark_sing : ∃ (side : Bool) (x₁ x₂ : V) (τ₀ : Finset ((Finset V × Finset V) × V)),
            x₁ ≠ x₂ ∧ τ₀ ∈ g ∩ td.pathTrails ∧
            (if side then td.endEdge τ₀ else td.startEdge τ₀) = {x₁, x₂} ∧
            x₁ ∈ (if side then p.1 else p.2) ∩ td.singletons ∧
            x₂ ∈ (if side then p.1 else p.2) ∩ td.singletons := by
          by_cases hhp1 : 1 ≤ td.hPosLbl g (some p)
          · obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhp1
            rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM1⟩
            rcases Finset.mem_biUnion.mp heM1 with ⟨A, hA, heA⟩
            have hAeq : A = p.1 := by
              have hclA := (td.markEdgesQ6_spec hq6 (side := true) hA).1 heA
              have hA1 : td.endBlock τ₀ = p.1 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨_, h⟩ | ⟨habs, _⟩; exact h; cases habs
              exact ((td.endBlock_spec (Finset.mem_inter.mp hτ₀g).2).2.2 A hA (mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclA).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclA).2⟩)).trans hA1
            subst hAeq
            have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := true) hres.1).1 heA)
            obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
            exact ⟨true, x₁, x₂, τ₀, hne12, hτ₀g, hpair, hcl.1 (by rw [hpair]; simp), hcl.1 (by rw [hpair]; simp)⟩
          · have hhn1 : 1 ≤ td.hNegLbl g (some p) := by dsimp only [hLbl] at hh1; omega
            obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hhn1
            rcases Finset.mem_filter.mp hτ₀ with ⟨hτ₀g, hlbl, heM2⟩
            rcases Finset.mem_biUnion.mp heM2 with ⟨B, hB, heB⟩
            have hBeq : B = p.2 := by
              have hclB := (td.markEdgesQ6_spec hq6 (side := false) hB).1 heB
              have hB1 : td.startBlock τ₀ = p.2 := by rcases ((td.resLabel_eq_some_iff hq6).mp hlbl).2 with ⟨habs, _⟩ | ⟨_, h⟩; cases habs; exact h
              exact ((td.startBlock_spec (Finset.mem_inter.mp hτ₀g).2).2.2 B hB (mem_cliqueEdges_iff.mpr
                ⟨(mem_cliqueEdges_iff.mp hclB).1.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp hclB).2⟩)).trans hB1
            subst hBeq
            have hcl := mem_cliqueEdges_iff.mp ((td.markEdgesQ6_spec hq6 (side := false) hres.2.1).1 heB)
            obtain ⟨x₁, x₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcl.2
            exact ⟨false, x₁, x₂, τ₀, hne12, hτ₀g, hpair, hcl.1 (by rw [hpair]; simp), hcl.1 (by rw [hpair]; simp)⟩
        obtain ⟨side, x₁, x₂, τ₀, hne12, hτ₀g, hpair, hx1S, hx2S⟩ := hmark_sing
        by_cases hk2 : (g ∩ td.pathTrails).card = 2
        · -- `k = 2, F = 0`: at singleton `x₁`, `1 ≤ deg ≤ 2 < 5` and `deg ≡ 0 (mod 5)`, IMPOSSIBLE!
          have hF0 : (g.biUnion id ∩ td.fixedSlots).card = 0 := by rw [hF_eq]; change td.fLbl g (some p) = 0; omega
          have hmod := td.group_mod5_eq hq6 hg x₁
          have hfp0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexPos s.1 = x₁)).card = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
          have hfn0 : ((g.biUnion id ∩ td.fixedSlots).filter (fun s => td.apexNeg s.1 = x₁)).card = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
          rw [hfp0, hfn0] at hmod
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpair hx1S
            have hss := td.singleton_terminal_sides (side := false) hres.2.1 (Finset.mem_inter.mp hx1S).1 (Finset.mem_inter.mp hx1S).2
            have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.endEdge τ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
              exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
            have hst_pos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.startEdge τ)).card :=
              Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, by rw [hpair]; simp⟩⟩
            have hst_le2 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.startEdge τ)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
            rw [hend0] at hmod; simp only [Nat.cast_zero, sub_zero, sub_self] at hmod
            have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hmod; rcases hdiv with ⟨c, hc⟩; omega
          · simp only [↓reduceIte] at hpair hx1S
            have hss := td.singleton_terminal_sides (side := true) hres.1 (Finset.mem_inter.mp hx1S).1 (Finset.mem_inter.mp hx1S).2
            have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.startEdge τ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
              exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
            have hend_pos : 1 ≤ ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.endEdge τ)).card :=
              Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀g, by rw [hpair]; simp⟩⟩
            have hend_le2 : ((g ∩ td.pathTrails).filter (fun τ => x₁ ∈ td.endEdge τ)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
            rw [hst0] at hmod; simp only [Nat.cast_zero, zero_sub, sub_self, neg_eq_zero] at hmod
            have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hmod; rcases hdiv with ⟨c, hc⟩; omega
        · -- `k = 1, F = 1`: single slot `s₁` must match same-sign `±1` at BOTH `x₁ ≠ x₂`, IMPOSSIBLE!
          have hk1 : (g ∩ td.pathTrails).card = 1 := by omega
          have hF1 : (g.biUnion id ∩ td.fixedSlots).card = 1 := by rw [hF_eq]; change td.fLbl g (some p) = 1; omega
          obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hF1
          have hgP_eq : g ∩ td.pathTrails = {τ₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hτ₀g, fun τ hτ => by
            obtain ⟨τ', hτ'⟩ := Finset.card_eq_one.mp hk1
            have h1 := Finset.mem_singleton.mp (hτ' ▸ hτ); have h2 := Finset.mem_singleton.mp (hτ' ▸ hτ₀g); exact h1.trans h2.symm⟩
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpair hx1S hx2S
            have hap : ∀ x ∈ ({x₁, x₂} : Finset V), x ∈ p.2 ∩ td.singletons → td.apexPos s₁.1 = x := fun x hx hxS => by
              have hss := td.singleton_terminal_sides (side := false) hres.2.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
              have hmod := td.group_mod5_eq hq6 hg x
              have hend0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                exact (hss.2 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
              rw [hend0, hgP_eq, hs₁] at hmod
              simp only [Finset.filter_singleton, hpair, hx, ↓reduceIte, Finset.card_singleton, Nat.cast_one, Nat.cast_zero, sub_zero] at hmod
              by_contra hne; simp only [hne, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_sub] at hmod
              split_ifs at hmod <;> (simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero] at hmod; exact absurd hmod (by decide))
            exact hne12 ((hap x₁ (by simp) hx1S).symm.trans (hap x₂ (by simp) hx2S))
          · simp only [↓reduceIte] at hpair hx1S hx2S
            have han : ∀ x ∈ ({x₁, x₂} : Finset V), x ∈ p.1 ∩ td.singletons → td.apexNeg s₁.1 = x := fun x hx hxS => by
              have hss := td.singleton_terminal_sides (side := true) hres.1 (Finset.mem_inter.mp hxS).1 (Finset.mem_inter.mp hxS).2
              have hmod := td.group_mod5_eq hq6 hg x
              have hst0 : ((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro τ hτ
                exact (hss.1 rfl).1 τ (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2
              rw [hst0, hgP_eq, hs₁] at hmod
              simp only [Finset.filter_singleton, hpair, hx, ↓reduceIte, Finset.card_singleton, Nat.cast_one, Nat.cast_zero, zero_sub] at hmod
              by_contra hne; simp only [hne, ↓reduceIte, Finset.card_empty, Nat.cast_zero, sub_zero] at hmod
              split_ifs at hmod <;> (simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero] at hmod; exact absurd hmod (by decide))
            exact hne12 ((han x₁ (by simp) hx1S).symm.trans (han x₂ (by simp) hx2S))
    have hle := Finset.single_le_sum (f := fun p' => td.BLbl g (some p')) (fun _ _ => Nat.zero_le _) hsp.1
    omega

/-- **Section 4.4 Block-Cut Bound at `q = 6` (`d = 5`, `b > 0`, Paper Eq. 13):**
  `4 * |V(E) \ X| + 2 * P + |M₁| + |M₂| + ∑ p ∈ excPairsQ6, demandQ6 p ≤ 2 * L + 2`! -/
theorem block_cuts_six (hq6 : q = 6) (hb : 0 < td.b) :
    4 * (vertsOf E \ td.X).card + 2 * td.P + td.M1Q6.card + td.M2Q6.card +
      (∑ p ∈ td.excPairsQ6, td.demandQ6 p) ≤ 2 * td.L + 2 := by
  -- For EVERY group `g ∈ td.trailGroups`:
  -- 1. `group_rank_surplus`: `2 * |V(g) \ X| + 2 * k(g) + F(g) ≤ L(g) + 2` ⇒ `4 * |V(g)\X| + 2 * k(g) + (2*k(g) + 2*F(g)) ≤ 2 * L(g) + 4`
  -- 2. `group_budget_q6`: `4 + H(g) + cut_g ≤ 2 * k(g) + 2 * F(g)`
  -- Combining gives `4 * |V(g) \ X| + 2 * k(g) + H(g) + cut_g ≤ 2 * L(g)`!
  have hper_g : ∀ g ∈ td.trailGroups,
      4 * (g.biUnion td.trailVerts \ td.X).card + 2 * (g ∩ td.pathTrails).card +
      (((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)).card +
       ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)).card) +
      (if td.groupLabel g = none then
        ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) else 0) ≤
      2 * (g.biUnion id).card := by
    intro g hg
    have hr := td.group_rank_surplus hb hg
    have hb_g := td.group_budget_q6 hq6 hb hg
    rw [td.sum_hLbl_eq_marked hq6 g] at hb_g
    omega
  have hsum := Finset.sum_le_sum hper_g
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- Identify the sums of `M1Q6` and `M2Q6` across all trail groups!
  have hM1_sum : ∑ g ∈ td.trailGroups, ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)).card = td.M1Q6.card := by
    have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _) (fun g => (g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)) :=
      fun g₁ h1 g₂ h2 hne => Disjoint.mono ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left) (td.trailGroups_pairwise_disjoint h1 h2 hne)
    rw [← Finset.card_biUnion hdisj]
    have hEq : td.trailGroups.biUnion (fun g => (g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ td.M1Q6)) =
        td.pathTrails.filter (fun τ => td.endEdge τ ∈ td.M1Q6) := by
      ext τ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, ⟨_, hp⟩, hm⟩; exact ⟨hp, hm⟩
      · rintro ⟨hp, hm⟩
        have hτt := (Finset.mem_filter.mp hp).1
        rw [← td.trailGroups_biUnion_eq_trails] at hτt
        rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
        exact ⟨g, hg, ⟨hτg, hp⟩, hm⟩
    rw [hEq]
    have hinj : Set.InjOn td.endEdge ↑(td.pathTrails.filter (fun τ => td.endEdge τ ∈ td.M1Q6)) :=
      fun τ₁ h1 τ₂ h2 heq => td.endEdge_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    rw [← Finset.card_image_of_injOn hinj]
    congr 1; ext e; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, hm⟩, rfl⟩; exact hm
    · intro hm
      obtain ⟨τ, hτp, hEq⟩ := td.endEdge_surj (td.M1Q6_sub_Eend hq6 hm)
      exact ⟨τ, ⟨hτp, hEq ▸ hm⟩, hEq⟩
  have hM2_sum : ∑ g ∈ td.trailGroups, ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)).card = td.M2Q6.card := by
    have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _) (fun g => (g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)) :=
      fun g₁ h1 g₂ h2 hne => Disjoint.mono ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left) (td.trailGroups_pairwise_disjoint h1 h2 hne)
    rw [← Finset.card_biUnion hdisj]
    have hEq : td.trailGroups.biUnion (fun g => (g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ td.M2Q6)) =
        td.pathTrails.filter (fun τ => td.startEdge τ ∈ td.M2Q6) := by
      ext τ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, ⟨_, hp⟩, hm⟩; exact ⟨hp, hm⟩
      · rintro ⟨hp, hm⟩
        have hτt := (Finset.mem_filter.mp hp).1
        rw [← td.trailGroups_biUnion_eq_trails] at hτt
        rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
        exact ⟨g, hg, ⟨hτg, hp⟩, hm⟩
    rw [hEq]
    have hinj : Set.InjOn td.startEdge ↑(td.pathTrails.filter (fun τ => td.startEdge τ ∈ td.M2Q6)) :=
      fun τ₁ h1 τ₂ h2 heq => td.startEdge_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    rw [← Finset.card_image_of_injOn hinj]
    congr 1; ext e; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, hm⟩, rfl⟩; exact hm
    · intro hm
      obtain ⟨τ, hτp, hEq⟩ := td.startEdge_surj (td.M2Q6_sub_Estart hq6 hm)
      exact ⟨τ, ⟨hτp, hEq ▸ hm⟩, hEq⟩
  have hcut_sum : (∑ g ∈ td.trailGroups, if td.groupLabel g = none then
      ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) else 0) =
      ∑ g ∈ td.trailGroups.filter (fun g => td.groupLabel g = none),
        ∑ p ∈ td.excPairsQ6, min (td.demandQ6 p) (td.BLbl g (some p) - td.uP g p) :=
    (Finset.sum_filter _ _).symm
  rw [hM1_sum, hM2_sum, hcut_sum, td.sum_groups_paths_eq_P, td.sum_groups_slots_eq_L] at hsum
  have hV := td.verts_sdiff_X_card_le_sum_groups
  have hD1 := td.sum_demand_le_two_add_capped_cuts hq6
  have hD2 := td.sum_capped_cuts_le_zero_groups hq6 hb
  omega

/-- **Mixed Closed-Trade Bound at `q = 6` (`b > 0`):** `6 * |V(E)| ≤ |E| + 3` (sharp $+9$ stability gap)! -/
theorem closed_kq_trade_mixed_six (hq6 : q = 6) (hb : 0 < td.b) :
    6 * (vertsOf E).card ≤ E.card + 3 := by
  have hR := td.residual_discharging_six hq6 hb
  have hB := td.block_cuts_six hq6 hb
  have hXsub : td.X ⊆ vertsOf E := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact mem_vertsOf_of_mem_clique td.hT₁ (by omega) (Finset.mem_sdiff.mp h1).1 hxA
    · exact mem_vertsOf_of_mem_clique td.hT₂ (by omega) (Finset.mem_sdiff.mp h2).1 hxA
  have hVsplit : (vertsOf E \ td.X).card + td.X.card = (vertsOf E).card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hcomb : 2 * (vertsOf E).card ≤ td.L + 5 * td.b + 1 := by omega
  have he := td.two_mul_edge_card
  have hd5 : td.d = 5 := by dsimp [TradeData.d]; omega
  have he6 : 2 * E.card = 6 * (td.L + 5 * td.b) := by
    rw [he, hd5]; exact congrArg (· * (td.L + 5 * td.b)) hq6
  omega

end BlockCutsQ6Defs

end DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

namespace DKPAbsorberBarrier.BlockCutsQ6

open Finset TradeTrailsAndRank

/-- **Complete Sharp Closed-Trade Lower Bound at `q = 6`:**
Every simple edge-connected closed `K_6`-trade satisfies `6 * |V(E)| ≤ |E| + 12`! -/
theorem closed_kq_trade_sharp_bound_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade 6 T₁ T₂) (hT₁ : IsKqDecomp 6 E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    6 * (vertsOf E).card ≤ E.card + 12 := by
  rcases hTrade with ⟨hne, hdisj, E', hT₁', hT₂'⟩
  have hEeq : E' = E := by rw [← hT₁'.2.1, hT₁.2.1]
  rcases hEeq.symm with rfl
  let td : TradeData 6 E T₁ T₂ := ⟨by omega, hT₁, hT₂', hdisj, hconn, hne⟩
  by_cases hb : td.b = 0
  · exact td.pure_twin_paired_edge_bound hb
  · exact (td.closed_kq_trade_mixed_six rfl (by omega)).trans (by omega)

end DKPAbsorberBarrier.BlockCutsQ6

end
