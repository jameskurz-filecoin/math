module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

/-!
# Universal $K_q$-Absorber & Closed $K_q$-Trade Density Barrier and Exact Grid Trade Tightness

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module proves end-to-end over finite graphs:
1. The **Local Degree-Forcing Lemma** for degree-$2(q-1)$ vertices in active $K_q$-trades.
2. The **Universal $K_q$-Trade & $K_q$-Absorber Lower Bound** via 1-step discharging:
   `((q - 1)^2 + 2) * E₁.card ≥ q * (q - 1)^2 * U.card`, i.e.
   `e(A') / |U| ≥ q(q - 1)^2 / ((q - 1)^2 + 2) = q - 2q / ((q - 1)^2 + 2)`
   for every $q \ge 3$, every nonempty $K_q$-free $L$, and every $K_q$-absorber $A$ of $L$
   (and for every simple closed $K_q$-trade $G$), strictly beating DKP Corollary 11.2 ($q - 1$)
   for every $q \ge 4$.
3. Explicit construction of the **$(q - 1) \times (q - 1)$ Grid Trade** for every $q \ge 3$,
   proving exact tightness `e(G) / |V(G)| = q(q - 1)^2 / ((q - 1)^2 + 2)` for closed $K_q$-trades.
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

section LocalDegreeForcing

variable {V : Type*} [DecidableEq V]

/-- Helper: given a vertex `v` in `E₁` where `T₁` decomposes `E₁`, `T₂` decomposes `E₂`
with `E₁ ⊆ E₂`, `Disjoint T₁ T₂`, and `v` has `2` incident cliques in `T₁` and `2` in `T₂`
covering the exact same incident edges, we get the exact `(s, q - 1 - s)` neighborhood partition
and degree-forcing on BOTH sides (`S(v)` forces `t ≥ q - s`, complement forces `t ≥ 1 + s`). -/
theorem local_degree_forcing_full {q : ℕ} (hq : 3 ≤ q)
    {E₁ E₂ T₁ T₂ : Finset (Finset V)} {U : Finset V}
    (hT₁ : IsKqDecomp q E₁ T₁) (hT₂ : IsKqDecomp q E₂ T₂) (hdisjT : Disjoint T₁ T₂)
    (hU_inc : ∀ u ∈ U, E₁.filter (fun e => u ∈ e) = E₂.filter (fun e => u ∈ e))
    {v : V} (hvU : v ∈ U) (ht1 : (incCliques T₁ v).card = 2) :
    ∃ (Q₁ Q₂ R₁ R₂ : Finset V) (s : ℕ),
      incCliques T₁ v = {Q₁, Q₂} ∧ Q₁ ≠ Q₂ ∧
      incCliques T₂ v = {R₁, R₂} ∧ R₁ ≠ R₂ ∧
      1 ≤ s ∧ 2 * s ≤ q - 1 ∧
      ((Q₁.erase v) ∩ (R₁.erase v)).card = s ∧
      ((Q₂.erase v) ∩ (R₂.erase v)).card = s ∧
      ((Q₁.erase v) ∩ (R₂.erase v)).card = q - 1 - s ∧
      ((Q₂.erase v) ∩ (R₁.erase v)).card = q - 1 - s ∧
      Disjoint (Q₁.erase v) (Q₂.erase v) ∧
      Disjoint (R₁.erase v) (R₂.erase v) ∧
      (Q₁.erase v) ∪ (Q₂.erase v) = (R₁.erase v) ∪ (R₂.erase v) ∧
      (∀ u ∈ ((Q₁.erase v) ∩ (R₁.erase v)) ∪ ((Q₂.erase v) ∩ (R₂.erase v)),
        ({v, u} : Finset V) ∈ E₁ ∧ (u ∈ U → q - s ≤ (incCliques T₁ u).card)) ∧
      (∀ u ∈ ((Q₁.erase v) ∩ (R₂.erase v)) ∪ ((Q₂.erase v) ∩ (R₁.erase v)),
        ({v, u} : Finset V) ∈ E₁ ∧ (u ∈ U → 1 + s ≤ (incCliques T₁ u).card)) := by
  have hdegEq : degOf E₁ v = degOf E₂ v := congrArg Finset.card (hU_inc v hvU)
  rw [degOf_eq_mul_incCliques hT₁ v, degOf_eq_mul_incCliques hT₂ v] at hdegEq
  have ht2 : (incCliques T₂ v).card = 2 := by
    have hq1 : 0 < q - 1 := by omega
    have := Nat.eq_of_mul_eq_mul_left hq1 hdegEq
    omega
  obtain ⟨Q₁, Q₂, hQne, hQset⟩ := Finset.card_eq_two.mp ht1
  obtain ⟨R₁', R₂', hRne', hRset'⟩ := Finset.card_eq_two.mp ht2
  have hQ₁mem : Q₁ ∈ T₁ ∧ v ∈ Q₁ := Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)
  have hQ₂mem : Q₂ ∈ T₁ ∧ v ∈ Q₂ := Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)
  have hR₁'mem : R₁' ∈ T₂ ∧ v ∈ R₁' := Finset.mem_filter.mp (show R₁' ∈ incCliques T₂ v by rw [hRset']; simp)
  have hR₂'mem : R₂' ∈ T₂ ∧ v ∈ R₂' := Finset.mem_filter.mp (show R₂' ∈ incCliques T₂ v by rw [hRset']; simp)
  -- Helper: neighbors of v in E₁ are exactly A₁ ∪ A₂, and in E₂ are B₁ ∪ B₂
  have hnbrs : ∀ (B : Finset (Finset V)) (E : Finset (Finset V)) (X₁ X₂ : Finset V),
      IsKqDecomp q E B → incCliques B v = {X₁, X₂} →
      (∀ u, ({v, u} : Finset V) ∈ E ↔ u ∈ X₁.erase v ∪ X₂.erase v) := by
    intro B E X₁ X₂ hB hset u
    constructor
    · intro hvu
      rw [← hB.2.1, Finset.mem_biUnion] at hvu
      rcases hvu with ⟨Q, hQB, hvuQ⟩
      obtain ⟨hvQ, huQ, hne⟩ := pair_mem_cliqueEdges_iff.mp hvuQ
      have hQinc : Q ∈ incCliques B v := Finset.mem_filter.mpr ⟨hQB, hvQ⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hQinc
      rcases hQinc with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm, huQ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne.symm, huQ⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨hne, huX⟩ := Finset.mem_erase.mp h1
        have hX₁ : X₁ ∈ B ∧ v ∈ X₁ := Finset.mem_filter.mp (show X₁ ∈ incCliques B v by rw [hset]; simp)
        rw [← hB.2.1, Finset.mem_biUnion]
        exact ⟨X₁, hX₁.1, pair_mem_cliqueEdges_iff.mpr ⟨hX₁.2, huX, hne.symm⟩⟩
      · obtain ⟨hne, huX⟩ := Finset.mem_erase.mp h2
        have hX₂ : X₂ ∈ B ∧ v ∈ X₂ := Finset.mem_filter.mp (show X₂ ∈ incCliques B v by rw [hset]; simp)
        rw [← hB.2.1, Finset.mem_biUnion]
        exact ⟨X₂, hX₂.1, pair_mem_cliqueEdges_iff.mpr ⟨hX₂.2, huX, hne.symm⟩⟩
  have hUnionEq : Q₁.erase v ∪ Q₂.erase v = R₁'.erase v ∪ R₂'.erase v := by
    ext u
    rw [← hnbrs T₁ E₁ Q₁ Q₂ hT₁ hQset u, ← hnbrs T₂ E₂ R₁' R₂' hT₂ hRset' u]
    have h := Finset.ext_iff.mp (hU_inc v hvU) {v, u}
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, true_or, and_true] at h
    exact h
  have hDisjA : Disjoint (Q₁.erase v) (Q₂.erase v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨huv, huQ₁⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, huQ₂⟩ := Finset.mem_erase.mp hu2
    have he₁ : ({v, u} : Finset V) ∈ cliqueEdges Q₁ :=
      pair_mem_cliqueEdges_iff.mpr ⟨hQ₁mem.2, huQ₁, huv.symm⟩
    have he₂ : ({v, u} : Finset V) ∈ cliqueEdges Q₂ :=
      pair_mem_cliqueEdges_iff.mpr ⟨hQ₂mem.2, huQ₂, huv.symm⟩
    exact Finset.disjoint_left.mp (hT₁.2.2 Q₁ hQ₁mem.1 Q₂ hQ₂mem.1 hQne) he₁ he₂
  have hDisjB' : Disjoint (R₁'.erase v) (R₂'.erase v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨huv, huR₁⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, huR₂⟩ := Finset.mem_erase.mp hu2
    have he₁ : ({v, u} : Finset V) ∈ cliqueEdges R₁' :=
      pair_mem_cliqueEdges_iff.mpr ⟨hR₁'mem.2, huR₁, huv.symm⟩
    have he₂ : ({v, u} : Finset V) ∈ cliqueEdges R₂' :=
      pair_mem_cliqueEdges_iff.mpr ⟨hR₂'mem.2, huR₂, huv.symm⟩
    exact Finset.disjoint_left.mp (hT₂.2.2 R₁' hR₁'mem.1 R₂' hR₂'mem.1 hRne') he₁ he₂
  -- Core forcing helper for ANY choice of R₁, R₂ with {R₁, R₂} = incCliques T₂ v
  have hcore : ∀ (R₁ R₂ : Finset V),
      incCliques T₂ v = {R₁, R₂} → R₁ ≠ R₂ →
      ((Q₁.erase v) ∩ (R₁.erase v)).card ≤ ((Q₁.erase v) ∩ (R₂.erase v)).card →
      let s := ((Q₁.erase v) ∩ (R₁.erase v)).card
      1 ≤ s ∧ 2 * s ≤ q - 1 ∧
      ((Q₁.erase v) ∩ (R₁.erase v)).card = s ∧
      ((Q₂.erase v) ∩ (R₂.erase v)).card = s ∧
      ((Q₁.erase v) ∩ (R₂.erase v)).card = q - 1 - s ∧
      ((Q₂.erase v) ∩ (R₁.erase v)).card = q - 1 - s ∧
      Disjoint (R₁.erase v) (R₂.erase v) ∧
      (Q₁.erase v) ∪ (Q₂.erase v) = (R₁.erase v) ∪ (R₂.erase v) ∧
      (∀ u ∈ ((Q₁.erase v) ∩ (R₁.erase v)) ∪ ((Q₂.erase v) ∩ (R₂.erase v)),
        ({v, u} : Finset V) ∈ E₁ ∧ (u ∈ U → q - s ≤ (incCliques T₁ u).card)) ∧
      (∀ u ∈ ((Q₁.erase v) ∩ (R₂.erase v)) ∪ ((Q₂.erase v) ∩ (R₁.erase v)),
        ({v, u} : Finset V) ∈ E₁ ∧ (u ∈ U → 1 + s ≤ (incCliques T₁ u).card)) := by
    intro R₁ R₂ hRset hRne hle
    have hR₁mem : R₁ ∈ T₂ ∧ v ∈ R₁ := Finset.mem_filter.mp (show R₁ ∈ incCliques T₂ v by rw [hRset]; simp)
    have hR₂mem : R₂ ∈ T₂ ∧ v ∈ R₂ := Finset.mem_filter.mp (show R₂ ∈ incCliques T₂ v by rw [hRset]; simp)
    have hUeq : Q₁.erase v ∪ Q₂.erase v = R₁.erase v ∪ R₂.erase v := by
      ext u
      rw [← hnbrs T₁ E₁ Q₁ Q₂ hT₁ hQset u, ← hnbrs T₂ E₂ R₁ R₂ hT₂ hRset u]
      have h := Finset.ext_iff.mp (hU_inc v hvU) {v, u}
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, true_or, and_true] at h
      exact h
    have hDisjB : Disjoint (R₁.erase v) (R₂.erase v) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨huv, huR₁⟩ := Finset.mem_erase.mp hu1
      obtain ⟨_, huR₂⟩ := Finset.mem_erase.mp hu2
      have he₁ : ({v, u} : Finset V) ∈ cliqueEdges R₁ :=
        pair_mem_cliqueEdges_iff.mpr ⟨hR₁mem.2, huR₁, huv.symm⟩
      have he₂ : ({v, u} : Finset V) ∈ cliqueEdges R₂ :=
        pair_mem_cliqueEdges_iff.mpr ⟨hR₂mem.2, huR₂, huv.symm⟩
      exact Finset.disjoint_left.mp (hT₂.2.2 R₁ hR₁mem.1 R₂ hR₂mem.1 hRne) he₁ he₂
    set A₁ := Q₁.erase v
    set A₂ := Q₂.erase v
    set B₁ := R₁.erase v
    set B₂ := R₂.erase v
    have hA₁card : A₁.card = q - 1 := by rw [Finset.card_erase_of_mem hQ₁mem.2, hT₁.1 Q₁ hQ₁mem.1]
    have hA₂card : A₂.card = q - 1 := by rw [Finset.card_erase_of_mem hQ₂mem.2, hT₁.1 Q₂ hQ₂mem.1]
    have hB₁card : B₁.card = q - 1 := by rw [Finset.card_erase_of_mem hR₁mem.2, hT₂.1 R₁ hR₁mem.1]
    have hB₂card : B₂.card = q - 1 := by rw [Finset.card_erase_of_mem hR₂mem.2, hT₂.1 R₂ hR₂mem.1]
    have hA₁split : A₁ = (A₁ ∩ B₁) ∪ (A₁ ∩ B₂) := by
      rw [← Finset.inter_union_distrib_left, ← hUeq, Finset.inter_eq_left.mpr Finset.subset_union_left]
    have hA₂split : A₂ = (A₂ ∩ B₁) ∪ (A₂ ∩ B₂) := by
      rw [← Finset.inter_union_distrib_left, ← hUeq, Finset.inter_eq_left.mpr Finset.subset_union_right]
    have hB₁split : B₁ = (A₁ ∩ B₁) ∪ (A₂ ∩ B₁) := by
      rw [← Finset.union_inter_distrib_right, hUeq, Finset.inter_eq_right.mpr Finset.subset_union_left]
    have hB₂split : B₂ = (A₁ ∩ B₂) ∪ (A₂ ∩ B₂) := by
      rw [← Finset.union_inter_distrib_right, hUeq, Finset.inter_eq_right.mpr Finset.subset_union_right]
    have hcA₁ : (A₁ ∩ B₁).card + (A₁ ∩ B₂).card = q - 1 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjB),
        ← hA₁split, hA₁card]
    have hcA₂ : (A₂ ∩ B₁).card + (A₂ ∩ B₂).card = q - 1 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjB),
        ← hA₂split, hA₂card]
    have hcB₁ : (A₁ ∩ B₁).card + (A₂ ∩ B₁).card = q - 1 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisjA),
        ← hB₁split, hB₁card]
    have hcB₂ : (A₁ ∩ B₂).card + (A₂ ∩ B₂).card = q - 1 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisjA),
        ← hB₂split, hB₂card]
    set s := (A₁ ∩ B₁).card
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : (A₁ ∩ B₁).card = 0 := by omega
      have hA₁B₂ : (A₁ ∩ B₂).card = q - 1 := by omega
      have hA₁subB₂ : A₁ ⊆ B₂ := by
        have heq : A₁ ∩ B₂ = A₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← heq]; exact Finset.inter_subset_right
      have hA₁eqB₂ : A₁ = B₂ := Finset.eq_of_subset_of_card_le hA₁subB₂ (by omega)
      have hQ₁eqR₂ : Q₁ = R₂ := by
        rw [← Finset.insert_erase hQ₁mem.2, ← Finset.insert_erase hR₂mem.2]
        exact congrArg (insert v) hA₁eqB₂
      exact Finset.disjoint_left.mp hdisjT hQ₁mem.1 (hQ₁eqR₂ ▸ hR₂mem.1)
    -- Generic degree-forcing helper: if u ∈ A_i ∩ B_j, then t(u) ≥ 1 + (A_{3-i} ∩ B_j).card
    have hforce : ∀ (Qa Qb Rb : Finset V),
        Qa ∈ T₁ → v ∈ Qa → Qb ∈ T₁ → v ∈ Qb → Qa ≠ Qb →
        Rb ∈ T₂ → v ∈ Rb →
        Disjoint (Qa.erase v) (Qb.erase v) →
        ∀ u ∈ (Qa.erase v) ∩ (Rb.erase v),
          u ∈ U → 1 + ((Qb.erase v) ∩ (Rb.erase v)).card ≤ (incCliques T₁ u).card := by
      intro Qa Qb Rb hQaT₁ hvQa hQbT₁ hvQb hQab hRbT₂ hvRb hDisjQ u hu huU
      rw [Finset.mem_inter] at hu
      have huQa : u ∈ Qa := (Finset.mem_erase.mp hu.1).2
      have huRb : u ∈ Rb := (Finset.mem_erase.mp hu.2).2
      have huNotQb : u ∉ Qb := by
        intro hmem
        have : u ∈ Qb.erase v := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu.1).1, hmem⟩
        exact Finset.disjoint_left.mp hDisjQ hu.1 this
      -- For every w ∈ (Qb.erase v) ∩ (Rb.erase v), {u, w} ∈ E₁, so pick unique Q ∈ T₁ covering {u, w}
      have hex : ∀ w ∈ (Qb.erase v) ∩ (Rb.erase v),
          ∃ Q ∈ incCliques T₁ u, Q ≠ Qa ∧ w ∈ Q := by
        intro w hw
        rw [Finset.mem_inter] at hw
        have hwQb : w ∈ Qb := (Finset.mem_erase.mp hw.1).2
        have hwRb : w ∈ Rb := (Finset.mem_erase.mp hw.2).2
        have huw : u ≠ w := fun h => huNotQb (h ▸ hwQb)
        have he₂ : ({u, w} : Finset V) ∈ E₂.filter (fun e => u ∈ e) := by
          refine Finset.mem_filter.mpr ⟨?_, by simp⟩
          rw [← hT₂.2.1, Finset.mem_biUnion]
          exact ⟨Rb, hRbT₂, pair_mem_cliqueEdges_iff.mpr ⟨huRb, hwRb, huw⟩⟩
        rw [← hU_inc u huU, Finset.mem_filter] at he₂
        have he₁ := he₂.1
        rw [← hT₁.2.1, Finset.mem_biUnion] at he₁
        rcases he₁ with ⟨Q, hQT₁, heQ⟩
        obtain ⟨huQ, hwQ, _⟩ := pair_mem_cliqueEdges_iff.mp heQ
        have hQneQa : Q ≠ Qa := by
          intro heq
          subst heq
          have : w ∈ Q.erase v := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw.1).1, hwQ⟩
          exact Finset.disjoint_left.mp hDisjQ this hw.1
        exact ⟨Q, Finset.mem_filter.mpr ⟨hQT₁, huQ⟩, hQneQa, hwQ⟩
      classical
      let f : V → Finset V := fun w =>
        if h : w ∈ (Qb.erase v) ∩ (Rb.erase v) then Classical.choose (hex w h) else ∅
      have hf_spec : ∀ w (hw : w ∈ (Qb.erase v) ∩ (Rb.erase v)),
          f w ∈ incCliques T₁ u ∧ f w ≠ Qa ∧ w ∈ f w := by
        intro w hw
        simp only [f, hw, ↓reduceDIte]
        exact Classical.choose_spec (hex w hw)
      have hf_inj : Set.InjOn f ↑((Qb.erase v) ∩ (Rb.erase v)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe] at hw₁ hw₂
        by_contra hne
        have h1 := hf_spec w₁ hw₁
        have h2 := hf_spec w₂ hw₂
        have hQT₁ : f w₁ ∈ T₁ := (Finset.mem_filter.mp h1.1).1
        have hw₁Q : w₁ ∈ f w₁ := h1.2.2
        have hw₂Q : w₂ ∈ f w₁ := heq ▸ h2.2.2
        have hw₁Qb : w₁ ∈ Qb := (Finset.mem_erase.mp (Finset.mem_inter.mp hw₁).1).2
        have hw₂Qb : w₂ ∈ Qb := (Finset.mem_erase.mp (Finset.mem_inter.mp hw₂).1).2
        have heQ : ({w₁, w₂} : Finset V) ∈ cliqueEdges (f w₁) :=
          pair_mem_cliqueEdges_iff.mpr ⟨hw₁Q, hw₂Q, hne⟩
        have heQb : ({w₁, w₂} : Finset V) ∈ cliqueEdges Qb :=
          pair_mem_cliqueEdges_iff.mpr ⟨hw₁Qb, hw₂Qb, hne⟩
        have hQeqQb : f w₁ = Qb := by
          by_contra hQneQb
          exact Finset.disjoint_left.mp (hT₁.2.2 (f w₁) hQT₁ Qb hQbT₁ hQneQb) heQ heQb
        exact huNotQb (hQeqQb ▸ (Finset.mem_filter.mp h1.1).2)
      have hQa_not_img : Qa ∉ ((Qb.erase v) ∩ (Rb.erase v)).image f := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hw, heq⟩
        exact (hf_spec w hw).2.1 heq
      have hsub : insert Qa (((Qb.erase v) ∩ (Rb.erase v)).image f) ⊆ incCliques T₁ u := by
        intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | himg
        · exact Finset.mem_filter.mpr ⟨hQaT₁, huQa⟩
        · rcases Finset.mem_image.mp himg with ⟨w, hw, rfl⟩
          exact (hf_spec w hw).1
      calc 1 + ((Qb.erase v) ∩ (Rb.erase v)).card
          = 1 + (((Qb.erase v) ∩ (Rb.erase v)).image f).card := by
              rw [Finset.card_image_of_injOn hf_inj]
        _ = (insert Qa (((Qb.erase v) ∩ (Rb.erase v)).image f)).card := by
              rw [Finset.card_insert_of_notMem hQa_not_img]; omega
        _ ≤ (incCliques T₁ u).card := Finset.card_le_card hsub
    refine ⟨hs_pos, by omega, rfl, by omega, by omega, by omega, hDisjB, hUeq, ?_, ?_⟩
    · intro u hu
      have hvu : ({v, u} : Finset V) ∈ E₁ := by
        rw [hnbrs T₁ E₁ Q₁ Q₂ hT₁ hQset u]
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
      refine ⟨hvu, fun huU => ?_⟩
      rcases Finset.mem_union.mp hu with h | h
      · have := hforce Q₁ Q₂ R₁ hQ₁mem.1 hQ₁mem.2 hQ₂mem.1 hQ₂mem.2 hQne hR₁mem.1 hR₁mem.2 hDisjA u h huU
        change 1 + (A₂ ∩ B₁).card ≤ (incCliques T₁ u).card at this
        omega
      · have := hforce Q₂ Q₁ R₂ hQ₂mem.1 hQ₂mem.2 hQ₁mem.1 hQ₁mem.2 hQne.symm hR₂mem.1 hR₂mem.2 hDisjA.symm u h huU
        change 1 + (A₁ ∩ B₂).card ≤ (incCliques T₁ u).card at this
        omega
    · intro u hu
      have hvu : ({v, u} : Finset V) ∈ E₁ := by
        rw [hnbrs T₁ E₁ Q₁ Q₂ hT₁ hQset u]
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
      refine ⟨hvu, fun huU => ?_⟩
      rcases Finset.mem_union.mp hu with h | h
      · have := hforce Q₁ Q₂ R₂ hQ₁mem.1 hQ₁mem.2 hQ₂mem.1 hQ₂mem.2 hQne hR₂mem.1 hR₂mem.2 hDisjA u h huU
        change 1 + (A₂ ∩ B₂).card ≤ (incCliques T₁ u).card at this
        omega
      · have := hforce Q₂ Q₁ R₁ hQ₂mem.1 hQ₂mem.2 hQ₁mem.1 hQ₁mem.2 hQne.symm hR₁mem.1 hR₁mem.2 hDisjA.symm u h huU
        change 1 + (A₁ ∩ B₁).card ≤ (incCliques T₁ u).card at this
        omega
  by_cases hle : ((Q₁.erase v) ∩ (R₁'.erase v)).card ≤ ((Q₁.erase v) ∩ (R₂'.erase v)).card
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcore R₁' R₂' hRset' hRne' hle
    exact ⟨Q₁, Q₂, R₁', R₂', _, hQset, hQne, hRset', hRne', h1, h2, h3, h4, h5, h6, hDisjA, h7, h8, h9, h10⟩
  · have hle' : ((Q₁.erase v) ∩ (R₂'.erase v)).card ≤ ((Q₁.erase v) ∩ (R₁'.erase v)).card := by omega
    have hRset'' : incCliques T₂ v = {R₂', R₁'} := by rw [hRset', Finset.pair_comm]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcore R₂' R₁' hRset'' hRne'.symm hle'
    exact ⟨Q₁, Q₂, R₂', R₁', _, hQset, hQne, hRset'', hRne'.symm, h1, h2, h3, h4, h5, h6, hDisjA, h7, h8, h9, h10⟩

/-- Compact form of the **Local Degree-Forcing Lemma**: every `v ∈ U` with `t(v) = 2` admits
`1 ≤ s`, `2 * s ≤ q - 1`, and a `2 * s`-element subset `S ⊆ N_{E₁}(v)` such that every
`u ∈ S ∩ U` has `t(u) ≥ q - s`. -/
theorem local_degree_forcing {q : ℕ} (hq : 3 ≤ q)
    {E₁ E₂ T₁ T₂ : Finset (Finset V)} {U : Finset V}
    (hT₁ : IsKqDecomp q E₁ T₁) (hT₂ : IsKqDecomp q E₂ T₂) (hdisjT : Disjoint T₁ T₂)
    (hU_inc : ∀ u ∈ U, E₁.filter (fun e => u ∈ e) = E₂.filter (fun e => u ∈ e))
    {v : V} (hvU : v ∈ U) (ht1 : (incCliques T₁ v).card = 2) :
    ∃ (s : ℕ) (S : Finset V),
      1 ≤ s ∧ 2 * s ≤ q - 1 ∧ S.card = 2 * s ∧
      (∀ u ∈ S, ({v, u} : Finset V) ∈ E₁) ∧
      (∀ u ∈ S, u ∈ U → q - s ≤ (incCliques T₁ u).card) := by
  obtain ⟨Q₁, Q₂, R₁, R₂, s, _, _, _, _, hs1, hs2, h11, h22, _, _, hDisjA, _, _, hS, _⟩ :=
    local_degree_forcing_full hq hT₁ hT₂ hdisjT hU_inc hvU ht1
  refine ⟨s, ((Q₁.erase v) ∩ (R₁.erase v)) ∪ ((Q₂.erase v) ∩ (R₂.erase v)), hs1, hs2, ?_,
    fun u hu => (hS u hu).1, fun u hu => (hS u hu).2⟩
  rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisjA),
    h11, h22]
  ring

end LocalDegreeForcing

section UniversalDischarging

variable {V : Type*} [DecidableEq V]

/-- **Universal 1-Step Discharging Theorem (Unified for Absorbers and Closed Trades):**
Let `q ≥ 3`, let `T₁, T₂` be disjoint `K_q`-decompositions of `E₁` and `E₂`, and let `U ⊆ vertsOf E₁`
satisfy: every edge of `E₂` at `U` lies in `E₁`, and every edge of `E₁` touches `U`. Then
`((q - 1)^2 + 2) * E₁.card ≥ q * (q - 1)^2 * U.card`. -/
theorem universal_discharging_nat {q : ℕ} (hq : 3 ≤ q)
    {E₁ E₂ T₁ T₂ : Finset (Finset V)} {U : Finset V}
    (hT₁ : IsKqDecomp q E₁ T₁) (hT₂ : IsKqDecomp q E₂ T₂) (hdisjT : Disjoint T₁ T₂)
    (hUsub : U ⊆ vertsOf E₁)
    (hU_inc : ∀ u ∈ U, E₁.filter (fun e => u ∈ e) = E₂.filter (fun e => u ∈ e)) :
    q * (q - 1) ^ 2 * U.card ≤ ((q - 1) ^ 2 + 2) * E₁.card := by
  classical
  have hsimple₁ : IsSimpleEdgeSet E₁ := isSimpleEdgeSet_of_decomp hT₁
  -- Every vertex u ∈ U has t(u) ≥ 2
  have ht_ge2 : ∀ u ∈ U, 2 ≤ (incCliques T₁ u).card := fun u hu =>
    (incCliques_eq_and_ge_two (by omega) hT₁ hT₂ hdisjT (hU_inc u hu)
      (degOf_pos_of_mem_vertsOf (hUsub hu))).2
  -- Set discharging parameter α ∈ ℚ
  let qQ : ℚ := (q : ℚ)
  have hqQ : (3 : ℚ) ≤ qQ := by dsimp only [qQ]; exact_mod_cast hq
  let D : ℚ := (qQ - 1) ^ 2 + 2
  have hDpos : (0 : ℚ) < D := by dsimp only [D]; positivity
  let α : ℚ := (qQ - 1) * (qQ - 3) / (2 * D)
  have hα_nonneg : 0 ≤ α := by
    dsimp only [α]
    apply div_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · linarith
  have hα_lt_half : α < 1 / 2 := by
    dsimp only [α, D]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  let target : ℚ := qQ * (qQ - 1) ^ 2 / D
  -- For each v ∈ U with t(v) = 2, choose s(v) and S(v) from local_degree_forcing
  let U2 := U.filter (fun v => (incCliques T₁ v).card = 2)
  let sOf (v : V) : ℕ :=
    if h : v ∈ U2 then
      Classical.choose (local_degree_forcing hq hT₁ hT₂ hdisjT hU_inc
        (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    else 1
  let SOf (v : V) : Finset V :=
    if h : v ∈ U2 then
      Classical.choose (Classical.choose_spec (local_degree_forcing hq hT₁ hT₂ hdisjT hU_inc
        (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2))
    else ∅
  have hS_spec : ∀ v (hv : v ∈ U2),
      1 ≤ sOf v ∧ 2 * sOf v ≤ q - 1 ∧ (SOf v).card = 2 * sOf v ∧
      (∀ u ∈ SOf v, ({v, u} : Finset V) ∈ E₁) ∧
      (∀ u ∈ SOf v, u ∈ U → q - sOf v ≤ (incCliques T₁ u).card) := by
    intro v hv
    simp only [sOf, SOf, hv, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec
      (local_degree_forcing hq hT₁ hT₂ hdisjT hU_inc
        (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2))
  -- Charge flow from u to v: if v ∈ U2 and u ∈ SOf v, u sends α / sOf v to v
  let flow (u v : V) : ℚ :=
    if v ∈ U2 ∧ u ∈ SOf v then α / (sOf v : ℚ) else 0
  let W := vertsOf E₁
  let ch0 (x : V) : ℚ := (degOf E₁ x : ℚ) / 2
  let chF (x : V) : ℚ := ch0 x + (∑ y ∈ W, flow y x) - (∑ y ∈ W, flow x y)
  -- Total charge conservation: ∑_{x ∈ W} chF x = E₁.card
  have hsum_ch0 : ∑ x ∈ W, ch0 x = (E₁.card : ℚ) := by
    have hhs := handshaking_simple hsimple₁ (Finset.Subset.refl W)
    have hhsQ : (∑ x ∈ W, (degOf E₁ x : ℚ)) = 2 * (E₁.card : ℚ) := by exact_mod_cast hhs
    calc ∑ x ∈ W, ch0 x
        = (∑ x ∈ W, (degOf E₁ x : ℚ)) / 2 := by
            simp only [ch0, Finset.sum_div]
      _ = (E₁.card : ℚ) := by rw [hhsQ]; ring
  have hsum_chF : ∑ x ∈ W, chF x = (E₁.card : ℚ) := by
    have hcancel : (∑ x ∈ W, ∑ y ∈ W, flow y x) = ∑ x ∈ W, ∑ y ∈ W, flow x y := Finset.sum_comm
    calc ∑ x ∈ W, chF x
        = (∑ x ∈ W, ch0 x) + (∑ x ∈ W, ∑ y ∈ W, flow y x) - (∑ x ∈ W, ∑ y ∈ W, flow x y) := by
            simp only [chF, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (E₁.card : ℚ) := by rw [hsum_ch0, hcancel]; ring
  -- Helper: number of y ∈ W with {x, y} ∈ E₁ equals degOf E₁ x
  have hnbr_card : ∀ x : V, (W.filter (fun y => ({x, y} : Finset V) ∈ E₁)).card = degOf E₁ x := by
    intro x
    unfold degOf
    have hbij : (W.filter (fun y => ({x, y} : Finset V) ∈ E₁)).image (fun y => ({x, y} : Finset V)) =
        E₁.filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hxy⟩, rfl⟩
        exact ⟨hxy, by simp⟩
      · rintro ⟨he, hxe⟩
        obtain ⟨a, b, _hab, rfl⟩ := edge_eq_pair (hsimple₁ e he)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact ⟨b, ⟨mem_vertsOf_iff.mpr ⟨{x, b}, he, by simp⟩, he⟩, rfl⟩
        · exact ⟨a, ⟨mem_vertsOf_iff.mpr ⟨{a, x}, he, by simp⟩, by rwa [Finset.pair_comm]⟩,
            Finset.pair_comm x a⟩
    rw [← hbij, Finset.card_image_of_injOn]
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    dsimp only at heq
    have hne₁ : x ≠ y₁ := by
      intro h; subst h; have := hsimple₁ _ hy₁.2; simp at this
    have hmem : y₁ ∈ ({x, y₂} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hne₁.symm
  -- Outgoing flow upper bound: if every receiver y ∈ U2 with x ∈ SOf y satisfies flow x y ≤ c (c ≥ 0),
  -- then ∑ y ∈ W, flow x y ≤ c * degOf E₁ x.
  have hout_bound : ∀ (x : V) (c : ℚ), 0 ≤ c →
      (∀ y ∈ W, y ∈ U2 → x ∈ SOf y → flow x y ≤ c) →
      ∑ y ∈ W, flow x y ≤ c * (degOf E₁ x : ℚ) := by
    intro x c hc hbound
    have hle : ∑ y ∈ W, flow x y ≤ ∑ y ∈ W.filter (fun y => ({x, y} : Finset V) ∈ E₁), c := by
      calc ∑ y ∈ W, flow x y
          ≤ ∑ y ∈ W, (if ({x, y} : Finset V) ∈ E₁ then c else 0) := by
            refine Finset.sum_le_sum fun y hy => ?_
            by_cases hcond : y ∈ U2 ∧ x ∈ SOf y
            · have hxy : ({x, y} : Finset V) ∈ E₁ := by
                rw [Finset.pair_comm]
                exact (hS_spec y hcond.1).2.2.2.1 x hcond.2
              simp only [hxy, ↓reduceIte]
              exact hbound y hy hcond.1 hcond.2
            · simp only [flow, hcond, ↓reduceIte]
              split_ifs <;> linarith
        _ = ∑ y ∈ W.filter (fun y => ({x, y} : Finset V) ∈ E₁), c := by
            rw [Finset.sum_filter]
    calc ∑ y ∈ W, flow x y
        ≤ ∑ _y ∈ W.filter (fun y => ({x, y} : Finset V) ∈ E₁), c := hle
      _ = ((W.filter (fun y => ({x, y} : Finset V) ∈ E₁)).card : ℚ) * c := by simp
      _ = c * (degOf E₁ x : ℚ) := by rw [hnbr_card x]; ring
  -- Non-negativity of chF on W \ U
  have hchF_nonneg_outside : ∀ x ∈ W \ U, 0 ≤ chF x := by
    intro x hx
    have hin_nonneg : 0 ≤ ∑ y ∈ W, flow y x := by
      refine Finset.sum_nonneg fun y _ => ?_
      dsimp only [flow]
      split_ifs with h
      · exact div_nonneg hα_nonneg (by exact_mod_cast (Nat.zero_le _))
      · rfl
    have hout : ∑ y ∈ W, flow x y ≤ α * (degOf E₁ x : ℚ) := by
      refine hout_bound x α hα_nonneg fun y _ hyU2 hxS => ?_
      simp only [flow, hyU2, hxS, and_self, ↓reduceIte]
      have hs1 : (1 : ℚ) ≤ (sOf y : ℚ) := by exact_mod_cast (hS_spec y hyU2).1
      exact div_le_self hα_nonneg hs1
    dsimp only [chF, ch0]
    have hdeg_nonneg : (0 : ℚ) ≤ (degOf E₁ x : ℚ) := Nat.cast_nonneg _
    nlinarith
  -- Lower bound chF u ≥ target for EVERY u ∈ U!
  have hchF_U : ∀ u ∈ U, target ≤ chF u := by
    intro u hu
    have htu_ge2 : 2 ≤ (incCliques T₁ u).card := ht_ge2 u hu
    have hdeg_u : (degOf E₁ u : ℚ) = (qQ - 1) * ((incCliques T₁ u).card : ℚ) := by
      have hd := degOf_eq_mul_incCliques hT₁ u
      have hq1 : ((q - 1 : ℕ) : ℚ) = qQ - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      calc (degOf E₁ u : ℚ) = ((q - 1 : ℕ) : ℚ) * ((incCliques T₁ u).card : ℚ) := by exact_mod_cast hd
        _ = (qQ - 1) * ((incCliques T₁ u).card : ℚ) := by rw [hq1]
    by_cases ht2 : (incCliques T₁ u).card = 2
    · -- Case 1: t(u) = 2 (u ∈ U2)
      have huU2 : u ∈ U2 := Finset.mem_filter.mpr ⟨hu, ht2⟩
      obtain ⟨hs1, _, hScard, hSedge, _⟩ := hS_spec u huU2
      have hSsubW : SOf u ⊆ W := fun y hy => mem_vertsOf_iff.mpr ⟨{u, y}, hSedge y hy, by simp⟩
      have hin : ∑ y ∈ W, flow y u = 2 * α := by
        have hsum : ∑ y ∈ W, flow y u = ∑ y ∈ SOf u, (α / (sOf u : ℚ)) := by
          rw [← Finset.sum_subset hSsubW]
          · refine Finset.sum_congr rfl fun y hy => ?_
            simp only [flow, huU2, hy, and_self, ↓reduceIte]
          · intro y _ hynot
            simp only [flow, hynot, and_false, ↓reduceIte]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hScard]
        have hspos : (sOf u : ℚ) ≠ 0 := by exact_mod_cast (by omega : sOf u ≠ 0)
        push_cast
        field_simp [hspos]
      have hout : ∑ y ∈ W, flow u y = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp only [flow]
        split_ifs with h
        · obtain ⟨hyU2, huSy⟩ := h
          by_cases hq3 : q = 3
          · subst hq3; simp [α, qQ]
          · have hq4 : 4 ≤ q := by omega
            have hforce := (hS_spec y hyU2).2.2.2.2 u huSy hu
            have hs2 := (hS_spec y hyU2).2.1
            omega
        · rfl
      dsimp only [chF, ch0]
      rw [hdeg_u, ht2, hin, hout]
      dsimp only [α, target, D]
      have hDne : (qQ - 1) ^ 2 + 2 ≠ 0 := ne_of_gt hDpos
      push_cast
      field_simp [hDne]
      ring_nf
      exact le_refl _
    · -- Case 2: t(u) ≥ 3
      have htu_ge3 : 3 ≤ (incCliques T₁ u).card := by omega
      have hin_nonneg : 0 ≤ ∑ y ∈ W, flow y u := by
        refine Finset.sum_nonneg fun y _ => ?_
        dsimp only [flow]
        split_ifs with h
        · exact div_nonneg hα_nonneg (Nat.cast_nonneg _)
        · rfl
      by_cases ht_hi : q - 1 ≤ (incCliques T₁ u).card
      · -- Subcase 2a: t(u) ≥ q - 1
        have hout : ∑ y ∈ W, flow u y ≤ α * (degOf E₁ u : ℚ) := by
          refine hout_bound u α hα_nonneg fun y _ hyU2 huSy => ?_
          simp only [flow, hyU2, huSy, and_self, ↓reduceIte]
          have hs1 : (1 : ℚ) ≤ (sOf y : ℚ) := by exact_mod_cast (hS_spec y hyU2).1
          exact div_le_self hα_nonneg hs1
        have htuQ : qQ - 1 ≤ ((incCliques T₁ u).card : ℚ) := by
          have : ((q - 1 : ℕ) : ℚ) ≤ ((incCliques T₁ u).card : ℚ) := by exact_mod_cast ht_hi
          rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
        have hcoef_nonneg : 0 ≤ (1 / 2 - α) * (qQ - 1) := by
          exact mul_nonneg (by linarith) (by linarith)
        have hbase : (1 / 2 - α) * (qQ - 1) * (qQ - 1) = target := by
          dsimp only [α, target, D]
          have hDne : (qQ - 1) ^ 2 + 2 ≠ 0 := ne_of_gt hDpos
          field_simp [hDne]
          ring
        dsimp only [chF, ch0]
        rw [hdeg_u] at hout ⊢
        have hstep : (1 / 2 - α) * (qQ - 1) * (qQ - 1) ≤
            (1 / 2 - α) * (qQ - 1) * ((incCliques T₁ u).card : ℚ) :=
          mul_le_mul_of_nonneg_left htuQ hcoef_nonneg
        linarith
      · -- Subcase 2b: 3 ≤ t(u) ≤ q - 2 (hence q ≥ 5 and q - t(u) ≥ 2)
        have htu_le : (incCliques T₁ u).card ≤ q - 2 := by omega
        have hq5 : 5 ≤ q := by omega
        set t := (incCliques T₁ u).card
        have hqt_ge2 : 2 ≤ q - t := by omega
        have hqt_pos : (0 : ℚ) < (qQ - (t : ℚ)) := by
          have : (t : ℚ) + 2 ≤ qQ := by dsimp only [qQ]; exact_mod_cast (by omega : t + 2 ≤ q)
          linarith
        have hout : ∑ y ∈ W, flow u y ≤ (α / (qQ - (t : ℚ))) * (degOf E₁ u : ℚ) := by
          refine hout_bound u (α / (qQ - (t : ℚ))) (div_nonneg hα_nonneg hqt_pos.le)
            fun y _ hyU2 huSy => ?_
          simp only [flow, hyU2, huSy, and_self, ↓reduceIte]
          have hforce := (hS_spec y hyU2).2.2.2.2 u huSy hu
          have hs_ge : qQ - (t : ℚ) ≤ (sOf y : ℚ) := by
            have hnat : q ≤ t + sOf y := by omega
            have hcast : qQ ≤ (t : ℚ) + (sOf y : ℚ) := by dsimp only [qQ]; exact_mod_cast hnat
            linarith
          exact div_le_div_of_nonneg_left hα_nonneg hqt_pos hs_ge
        -- Verify (qQ - 1) * t * (1/2 - α / (qQ - t)) ≥ target
        have htQ3 : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast htu_ge3
        have hqQ5 : (5 : ℚ) ≤ qQ := by dsimp only [qQ]; exact_mod_cast hq5
        have hqtQ2 : (2 : ℚ) ≤ qQ - (t : ℚ) := by
          have : (t : ℚ) + 2 ≤ qQ := by dsimp only [qQ]; exact_mod_cast (by omega : t + 2 ≤ q)
          linarith
        have hmain : target ≤ (qQ - 1) * (t : ℚ) * (1 / 2 - α / (qQ - (t : ℚ))) := by
          dsimp only [target, α, D]
          have hDne : (qQ - 1) ^ 2 + 2 ≠ 0 := ne_of_gt hDpos
          have hqtne : qQ - (t : ℚ) ≠ 0 := ne_of_gt hqt_pos
          rw [← sub_nonneg]
          have hnum : (qQ - 1) * (t : ℚ) * (1 / 2 - (qQ - 1) * (qQ - 3) / (2 * ((qQ - 1) ^ 2 + 2)) / (qQ - (t : ℚ))) -
              qQ * (qQ - 1) ^ 2 / ((qQ - 1) ^ 2 + 2) =
              (qQ - 1) * ((t : ℚ) * ((qQ - 1) ^ 2 + 2) * (qQ - (t : ℚ)) -
                (t : ℚ) * (qQ - 1) * (qQ - 3) -
                2 * qQ * (qQ - 1) * (qQ - (t : ℚ))) / (2 * ((qQ - 1) ^ 2 + 2) * (qQ - (t : ℚ))) := by
            field_simp [hDne, hqtne]
          rw [hnum]
          apply div_nonneg _ (by positivity)
          apply mul_nonneg (by linarith)
          set a : ℚ := (t : ℚ) - 3
          set b : ℚ := qQ - (t : ℚ) - 2
          have ha : 0 ≤ a := by linarith
          have hb : 0 ≤ b := by linarith
          have ht_eq : (t : ℚ) = a + 3 := by linarith
          have hq_eq : qQ = a + b + 5 := by linarith
          rw [ht_eq, hq_eq]
          have hpoly : (a + 3) * ((a + b + 5 - 1) ^ 2 + 2) * (a + b + 5 - (a + 3)) -
              (a + 3) * (a + b + 5 - 1) * (a + b + 5 - 3) -
              2 * (a + b + 5) * (a + b + 5 - 1) * (a + b + 5 - (a + 3)) =
              a ^ 3 * b + a ^ 3 + 2 * a ^ 2 * b ^ 2 + 11 * a ^ 2 * b + 9 * a ^ 2 +
              a * b ^ 3 + 11 * a * b ^ 2 + 32 * a * b + 22 * a +
              b ^ 3 + 5 * b ^ 2 + 8 * b + 4 := by ring
          rw [hpoly]
          positivity
        dsimp only [chF, ch0]
        rw [hdeg_u] at hout ⊢
        linarith
  -- Sum over W = U ∪ (W \ U)
  have hQ_ineq : (U.card : ℚ) * target ≤ (E₁.card : ℚ) := by
    calc (U.card : ℚ) * target
        = ∑ _u ∈ U, target := by simp
      _ ≤ ∑ u ∈ U, chF u := Finset.sum_le_sum fun u hu => hchF_U u hu
      _ ≤ ∑ x ∈ W, chF x := by
          have hsplit : W = U ∪ (W \ U) := (Finset.union_sdiff_of_subset hUsub).symm
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
          have hrest : 0 ≤ ∑ x ∈ W \ U, chF x := Finset.sum_nonneg hchF_nonneg_outside
          linarith
      _ = (E₁.card : ℚ) := hsum_chF
  -- Clear denominator D > 0 and cast back to ℕ
  have hQ_mul : qQ * (qQ - 1) ^ 2 * (U.card : ℚ) ≤ ((qQ - 1) ^ 2 + 2) * (E₁.card : ℚ) := by
    dsimp only [target, D] at hQ_ineq
    have hmul : (U.card : ℚ) * (qQ * (qQ - 1) ^ 2 / ((qQ - 1) ^ 2 + 2)) =
        qQ * (qQ - 1) ^ 2 * (U.card : ℚ) / ((qQ - 1) ^ 2 + 2) := by ring
    rw [hmul] at hQ_ineq
    have := (div_le_iff₀ hDpos).mp hQ_ineq
    linarith
  have hq1 : ((q - 1 : ℕ) : ℚ) = qQ - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hcast : ((q * (q - 1) ^ 2 * U.card : ℕ) : ℚ) ≤
      ((((q - 1) ^ 2 + 2) * E₁.card : ℕ) : ℚ) := by
    push_cast
    rw [hq1]
    exact hQ_mul
  exact_mod_cast hcast

/-- **Universal Closed $K_q$-Trade Density Bound (End-to-End):**
For every `q ≥ 3` and every simple closed `K_q`-trade `(T₁, T₂)` on edge set `E`,
`((q - 1)^2 + 2) * E.card ≥ q * (q - 1)^2 * (vertsOf E).card`. -/
theorem closedTrade_universal_density_bound {q : ℕ} (hq : 3 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂) :
    q * (q - 1) ^ 2 * (vertsOf E).card ≤ ((q - 1) ^ 2 + 2) * E.card :=
  universal_discharging_nat hq hT₁ hT₂ hdisjT (Finset.Subset.refl _) (fun _ _ => rfl)

/-- **Theorem 2 (Universal $K_q$-Absorber Density Barrier, End-to-End):**
For every `q ≥ 3`, every nonempty `K_q`-free graph `E_L`, and every `K_q`-absorber
`(E_A, B₁, B₂)` of `(E_L, V_L)`, the active subgraph `E₁ = E(B₁ \ B₂) ⊆ E_A` satisfies
`U = vertsOf E₁ \ V_L` nonempty and
`((q - 1)^2 + 2) * E₁.card ≥ q * (q - 1)^2 * U.card`, hence
`(E₁.card : ℝ) / (U.card : ℝ) ≥ q - 2 * q / ((q - 1)^2 + 2)`. -/
theorem universal_kq_absorber_barrier {q : ℕ} (hq : 3 ≤ q)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L) :
    ∃ E₁ : Finset (Finset V),
      E₁ ⊆ E_A ∧
      (vertsOf E₁ \ V_L).Nonempty ∧
      q * (q - 1) ^ 2 * (vertsOf E₁ \ V_L).card ≤ ((q - 1) ^ 2 + 2) * E₁.card ∧
      (q : ℝ) - (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2 + 2) ≤
        (E₁.card : ℝ) / ((vertsOf E₁ \ V_L).card : ℝ) := by
  have hAct := active_trade_of_absorber hAbs
  rcases hAct with ⟨hdisjT, hE₁sub, _, hT₁, hT₂⟩
  set E₁ := (B₁ \ B₂).biUnion cliqueEdges
  set U := vertsOf E₁ \ V_L
  have hUne : U.Nonempty := active_new_verts_nonempty (by omega) hAbs hLne hLfree
  have hU_inc : ∀ u ∈ U, E₁.filter (fun e => u ∈ e) = (E₁ ∪ E_L).filter (fun e => u ∈ e) := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, hue⟩; exact ⟨Or.inl he, hue⟩
    · rintro ⟨he | heL, hue⟩
      · exact ⟨he, hue⟩
      · exact absurd (hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e, heL, hue⟩)) hu.2
  have hnat := universal_discharging_nat hq hT₁ hT₂ hdisjT Finset.sdiff_subset hU_inc
  refine ⟨E₁, hE₁sub, hUne, hnat, ?_⟩
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hUne
  have hDpos : (0 : ℝ) < (((q : ℝ) - 1) ^ 2 + 2) := by positivity
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hreal : (q : ℝ) * ((q : ℝ) - 1) ^ 2 * (U.card : ℝ) ≤
      (((q : ℝ) - 1) ^ 2 + 2) * (E₁.card : ℝ) := by
    have hcast : ((q * (q - 1) ^ 2 * U.card : ℕ) : ℝ) ≤
        ((((q - 1) ^ 2 + 2) * E₁.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rwa [hq1] at hcast
  rw [le_div_iff₀ hUpos]
  have hid : ((q : ℝ) - 2 * (q : ℝ) / (((q : ℝ) - 1) ^ 2 + 2)) * (U.card : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) ^ 2 * (U.card : ℝ) / (((q : ℝ) - 1) ^ 2 + 2) := by
    field_simp [ne_of_gt hDpos]
    ring
  rw [hid, div_le_iff₀ hDpos]
  linarith

/-- For every `q ≥ 4`, the universal lower bound strictly exceeds DKP Corollary 11.2 (`q - 1`). -/
theorem universal_bound_strictly_beats_dkp {q : ℕ} (hq : 4 ≤ q) :
    ((q : ℝ) - 1) < (q : ℝ) - (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2 + 2) := by
  have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hDpos : (0 : ℝ) < ((q : ℝ) - 1) ^ 2 + 2 := by positivity
  have : 2 * (q : ℝ) < ((q : ℝ) - 1) ^ 2 + 2 := by nlinarith
  have hdiv : 2 * (q : ℝ) / (((q : ℝ) - 1) ^ 2 + 2) < 1 := (div_lt_one hDpos).mpr this
  linarith

end UniversalDischarging

section GridTradeTightness

/-- Vertex type of the `(q - 1) × (q - 1)` Grid Trade: two apices `Sum.inl 0, Sum.inl 1`
and `(q - 1)^2` grid vertices `Sum.inr (i, j)`. -/
abbrev GridVert (q : ℕ) := Fin 2 ⊕ (Fin (q - 1) × Fin (q - 1))

def gridRow (q : ℕ) (i : Fin (q - 1)) : Finset (GridVert q) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => Sum.inr (i, j))

def gridCol (q : ℕ) (j : Fin (q - 1)) : Finset (GridVert q) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => Sum.inr (i, j))

def gridTradeT1 (q : ℕ) : Finset (Finset (GridVert q)) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl 0) (gridRow q i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl 1) (gridCol q j))

def gridTradeT2 (q : ℕ) : Finset (Finset (GridVert q)) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl 1) (gridRow q i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl 0) (gridCol q j))

/-- **Exact Tightness of the Universal Bound on Closed $K_q$-Trades (All $q \ge 3$):**
The `(q - 1) × (q - 1)` Grid Trade is an edge-connected simple closed `K_q`-trade on
`(q - 1)^2 + 2` vertices and `q * (q - 1)^2` edges, achieving exact equality
`((q - 1)^2 + 2) * e = q * (q - 1)^2 * v` (and `e + 2 * q = q * v`). -/
theorem gridTrade_tightness {q : ℕ} (hq : 3 ≤ q) :
    ∃ E : Finset (Finset (GridVert q)),
      IsClosedKqTrade q (gridTradeT1 q) (gridTradeT2 q) ∧
      IsKqDecomp q E (gridTradeT1 q) ∧
      IsKqDecomp q E (gridTradeT2 q) ∧
      (vertsOf E).card = (q - 1) ^ 2 + 2 ∧
      E.card = q * (q - 1) ^ 2 ∧
      ((q - 1) ^ 2 + 2) * E.card = q * (q - 1) ^ 2 * (vertsOf E).card := by
  have hm_pos : 0 < q - 1 := by omega
  have hm_ge2 : 2 ≤ q - 1 := by omega
  let i0 : Fin (q - 1) := ⟨0, hm_pos⟩
  let i1 : Fin (q - 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have h' := congrArg Fin.val h; simp [i0, i1] at h'
  have hrow_card : ∀ i, (gridRow q i).card = q - 1 := by
    intro i
    rw [gridRow, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2),
      Finset.card_univ, Fintype.card_fin]
  have hcol_card : ∀ j, (gridCol q j).card = q - 1 := by
    intro j
    rw [gridCol, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1),
      Finset.card_univ, Fintype.card_fin]
  have hinl_not_row : ∀ a i, Sum.inl a ∉ gridRow q i := by
    intro a i h
    rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
    cases heq
  have hinl_not_col : ∀ a j, Sum.inl a ∉ gridCol q j := by
    intro a j h
    rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
    cases heq
  have hrow_inter_col : ∀ i j, gridRow q i ∩ gridCol q j = {Sum.inr (i, j)} := by
    intro i j
    ext x
    simp only [Finset.mem_inter, gridRow, gridCol, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j', rfl⟩, ⟨i', hi'⟩⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hi')
      rfl
    · rintro rfl
      exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  have hrow_disj : ∀ {i₁ i₂}, i₁ ≠ i₂ → Disjoint (gridRow q i₁) (gridRow q i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
    exact hne (Prod.mk.inj (Sum.inr.inj heq)).1.symm
  have hcol_disj : ∀ {j₁ j₂}, j₁ ≠ j₂ → Disjoint (gridCol q j₁) (gridCol q j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i₂, _, heq⟩
    exact hne (Prod.mk.inj (Sum.inr.inj heq)).2.symm
  -- Helper: check clique-edge disjointness when intersection has size ≤ 1
  have hdisj_of_inter : ∀ A B : Finset (GridVert q), (A ∩ B).card ≤ 1 →
      Disjoint (cliqueEdges A) (cliqueEdges B) := by
    intro A B hle
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨hsubA, hcard⟩ := mem_cliqueEdges_iff.mp heA
    obtain ⟨hsubB, _⟩ := mem_cliqueEdges_iff.mp heB
    have hsub : e ⊆ A ∩ B := Finset.subset_inter hsubA hsubB
    have := Finset.card_le_card hsub
    omega
  -- Helper: generic decomposition check for (a, b) with a ≠ b
  have hdecomp : ∀ (a b : Fin 2), a ≠ b →
      let T := (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl a) (gridRow q i)) ∪
               (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl b) (gridCol q j))
      IsKqDecomp q (T.biUnion cliqueEdges) T ∧ T.card = 2 * (q - 1) := by
    intro a b hab T
    refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
    · intro Q hQ
      rcases Finset.mem_union.mp hQ with h | h <;> rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
      · rw [Finset.card_insert_of_notMem (hinl_not_row a k), hrow_card]; omega
      · rw [Finset.card_insert_of_notMem (hinl_not_col b k), hcol_card]; omega
    · intro Q₁ h₁ Q₂ h₂ hne
      apply hdisj_of_inter
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp h₂ with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
        have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
        have hinter : insert (Sum.inl a) (gridRow q i₁) ∩ insert (Sum.inl a) (gridRow q i₂) = {Sum.inl a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx1 | hx1, hx2 | hx2⟩
            · exact hx1
            · exact hx1
            · exact hx2
            · exact absurd hx2 (Finset.disjoint_left.mp (hrow_disj hi) hx1)
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hinter]; simp
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        have hinter : insert (Sum.inl a) (gridRow q i) ∩ insert (Sum.inl b) (gridCol q j) = {Sum.inr (i, j)} := by
          rw [← hrow_inter_col i j]
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx1, h | hx2⟩
            · exact absurd (Sum.inl.inj h) hab
            · exact absurd hx2 (hinl_not_col a j)
            · exact absurd (h ▸ hx1) (hinl_not_row b i)
            · exact ⟨hx1, hx2⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨Or.inr hx1, Or.inr hx2⟩
        rw [hinter]; simp
      · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
        have hinter : insert (Sum.inl b) (gridCol q j) ∩ insert (Sum.inl a) (gridRow q i) = {Sum.inr (i, j)} := by
          rw [Finset.inter_comm, ← hrow_inter_col i j]
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx1, h | hx2⟩
            · exact absurd (Sum.inl.inj h) hab
            · exact absurd hx2 (hinl_not_col a j)
            · exact absurd (h ▸ hx1) (hinl_not_row b i)
            · exact ⟨hx1, hx2⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨Or.inr hx1, Or.inr hx2⟩
        rw [hinter]; simp
      · rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
        have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
        have hinter : insert (Sum.inl b) (gridCol q j₁) ∩ insert (Sum.inl b) (gridCol q j₂) = {Sum.inl b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx1 | hx1, hx2 | hx2⟩
            · exact hx1
            · exact hx1
            · exact hx2
            · exact absurd hx2 (Finset.disjoint_left.mp (hcol_disj hj) hx1)
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hinter]; simp
    · -- T.card = 2 * (q - 1)
      have hd : Disjoint
          ((Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl a) (gridRow q i)))
          ((Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl b) (gridCol q j))) := by
        rw [Finset.disjoint_left]
        intro Q h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
        have : Sum.inl a ∈ insert (Sum.inl b) (gridCol q j) := heq ▸ by simp
        rcases Finset.mem_insert.mp this with h | h
        · exact hab (Sum.inl.inj h)
        · exact hinl_not_col a j h
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective, Finset.card_image_of_injective,
        Finset.card_univ, Fintype.card_fin]
      · omega
      · intro j₁ j₂ heq
        dsimp only at heq
        have : Sum.inr (i0, j₁) ∈ insert (Sum.inl b) (gridCol q j₂) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i0))
        rcases Finset.mem_insert.mp this with h | h
        · cases h
        · rcases Finset.mem_image.mp h with ⟨_, _, h2⟩
          exact (Prod.mk.inj (Sum.inr.inj h2)).2.symm
      · intro i₁ i₂ heq
        dsimp only at heq
        have : Sum.inr (i₁, i0) ∈ insert (Sum.inl a) (gridRow q i₂) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i0))
        rcases Finset.mem_insert.mp this with h | h
        · cases h
        · rcases Finset.mem_image.mp h with ⟨_, _, h2⟩
          exact (Prod.mk.inj (Sum.inr.inj h2)).1.symm
  obtain ⟨hD1, hT1card⟩ := hdecomp 0 1 (by decide)
  obtain ⟨hD2, _⟩ := hdecomp 1 0 (by decide)
  -- Show T1 and T2 cover the EXACT SAME edge set E!
  have hEeq : (gridTradeT1 q).biUnion cliqueEdges = (gridTradeT2 q).biUnion cliqueEdges := by
    ext e
    simp only [gridTradeT1, gridTradeT2, Finset.union_biUnion, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, he⟩ | ⟨_, ⟨j, rfl⟩, he⟩)
      · obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp he
        obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard
        have hu := hsub (Finset.mem_insert_self u {v})
        have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases Finset.mem_insert.mp hu with rfl | huR <;> rcases Finset.mem_insert.mp hv with h | hvR
        · exact absurd h.symm huv
        · rcases Finset.mem_image.mp hvR with ⟨j, _, rfl⟩
          right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), huv⟩⟩
        · subst h
          rcases Finset.mem_image.mp huR with ⟨j, _, rfl⟩
          right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.mem_insert_self _ _, huv⟩⟩
        · left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem huR, Finset.mem_insert_of_mem hvR, huv⟩⟩
      · obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp he
        obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard
        have hu := hsub (Finset.mem_insert_self u {v})
        have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases Finset.mem_insert.mp hu with rfl | huC <;> rcases Finset.mem_insert.mp hv with h | hvC
        · exact absurd h.symm huv
        · rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
          left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), huv⟩⟩
        · subst h
          rcases Finset.mem_image.mp huC with ⟨i, _, rfl⟩
          left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Finset.mem_insert_self _ _, huv⟩⟩
        · right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_of_mem hvC, huv⟩⟩
    · rintro (⟨_, ⟨i, rfl⟩, he⟩ | ⟨_, ⟨j, rfl⟩, he⟩)
      · obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp he
        obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard
        have hu := hsub (Finset.mem_insert_self u {v})
        have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases Finset.mem_insert.mp hu with rfl | huR <;> rcases Finset.mem_insert.mp hv with h | hvR
        · exact absurd h.symm huv
        · rcases Finset.mem_image.mp hvR with ⟨j, _, rfl⟩
          right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), huv⟩⟩
        · subst h
          rcases Finset.mem_image.mp huR with ⟨j, _, rfl⟩
          right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.mem_insert_self _ _, huv⟩⟩
        · left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem huR, Finset.mem_insert_of_mem hvR, huv⟩⟩
      · obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp he
        obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard
        have hu := hsub (Finset.mem_insert_self u {v})
        have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases Finset.mem_insert.mp hu with rfl | huC <;> rcases Finset.mem_insert.mp hv with h | hvC
        · exact absurd h.symm huv
        · rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
          left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), huv⟩⟩
        · subst h
          rcases Finset.mem_image.mp huC with ⟨i, _, rfl⟩
          left
          exact ⟨_, ⟨i, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Finset.mem_insert_self _ _, huv⟩⟩
        · right
          exact ⟨_, ⟨j, rfl⟩, pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_of_mem hvC, huv⟩⟩
  -- Show Disjoint T1 T2
  have hdisjT : Disjoint (gridTradeT1 q) (gridTradeT2 q) := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
    rcases Finset.mem_union.mp h2 with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, _, heq⟩
      have : Sum.inl 0 ∈ insert (Sum.inl 1) (gridRow q i₂) := heq ▸ by simp
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact hinl_not_row 0 i₂ h
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
      -- Pick j' ≠ j: Sum.inr (i, j') is in row i, not in col j!
      obtain ⟨j', hj'⟩ : ∃ j' : Fin (q - 1), j' ≠ j := by
        by_cases h0 : j = i0
        · exact ⟨i1, fun h => hi01 (h.trans h0).symm⟩
        · exact ⟨i0, Ne.symm h0⟩
      have h : Sum.inr (i, j') ∈ insert (Sum.inl 0) (gridCol q j) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
      rcases Finset.mem_insert.mp h with h' | h'
      · cases h'
      · rcases Finset.mem_image.mp h' with ⟨_, _, h2⟩
        exact hj' (Prod.mk.inj (Sum.inr.inj h2)).2.symm
    · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i, _, heq⟩
      obtain ⟨i', hi'⟩ : ∃ i' : Fin (q - 1), i' ≠ i := by
        by_cases h0 : i = i0
        · exact ⟨i1, fun h => hi01 (h.trans h0).symm⟩
        · exact ⟨i0, Ne.symm h0⟩
      have h : Sum.inr (i', j) ∈ insert (Sum.inl 1) (gridRow q i) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i'))
      rcases Finset.mem_insert.mp h with h' | h'
      · cases h'
      · rcases Finset.mem_image.mp h' with ⟨_, _, h2⟩
        exact hi' (Prod.mk.inj (Sum.inr.inj h2)).1.symm
    · rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
      have : Sum.inl 1 ∈ insert (Sum.inl 0) (gridCol q j₂) := heq ▸ by simp
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact hinl_not_col 1 j₂ h
  set E := (gridTradeT1 q).biUnion cliqueEdges
  have hD2' : IsKqDecomp q E (gridTradeT2 q) := hEeq ▸ hD2
  have hT1ne : (gridTradeT1 q).Nonempty :=
    ⟨insert (Sum.inl 0) (gridRow q i0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))⟩
  -- Every vertex of GridVert q lies in vertsOf E
  have hverts : vertsOf E = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    cases x with
    | inl a =>
      fin_cases a
      · exact mem_vertsOf_of_mem_clique hD1 (by omega)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))) (by simp)
      · exact mem_vertsOf_of_mem_clique hD1 (by omega)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))) (by simp)
    | inr p =>
      exact mem_vertsOf_of_mem_clique hD1 (by omega)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p.1)))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)))
  have hVcard : (vertsOf E).card = (q - 1) ^ 2 + 2 := by
    rw [hverts, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have hD1' : IsKqDecomp q E (gridTradeT1 q) := hD1
  have hT1card' : (gridTradeT1 q).card = 2 * (q - 1) := hT1card
  have hEcard : E.card = q * (q - 1) ^ 2 := by
    rw [card_edges_of_decomp hD1', hT1card']
    have h2c : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    calc 2 * (q - 1) * q.choose 2
        = (q - 1) * (2 * q.choose 2) := by ring
      _ = (q - 1) * (q * (q - 1)) := by rw [h2c]
      _ = q * (q - 1) ^ 2 := by ring
  refine ⟨E, ⟨hT1ne, hdisjT, E, hD1, hD2'⟩, hD1, hD2', hVcard, hEcard, ?_⟩
  rw [hVcard, hEcard]
  ring

end GridTradeTightness

end DKPAbsorberBarrier
