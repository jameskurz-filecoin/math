module

public import DKPAbsorberBarrier.DAbsEndToEnd
public import DKPAbsorberBarrier.InitialAbsorber
public import DKPAbsorberBarrier.UpperBase
public import DKPAbsorberBarrier.CylinderQ3
public import DKPAbsorberBarrier.AntiCliqueGe4

/-!
# Complete End-to-End Upper Bound `d_abs(K_q) ≤ q` for All `q ≥ 3`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Unifies:
1. `InitialAbsorber.exists_initial_kq_absorber` (DKP Theorem 1.2),
2. `UpperBase.exists_nabla_nat` (anti-edge subdivision `∇_q`),
3. `CylinderQ3.exists_anticlique_absorber_q3` (`q = 3`, density `3 + 1/k`),
4. `AntiCliqueGe4.exists_anticlique_absorber_ge4` (`q ≥ 4`, density `q + 1/(2k) ≤ q + 1/k`),

via DKP Lemma 10.5 to prove that for EVERY `q ≥ 3` and EVERY `ε > 0`, `q + ε` is admissible
(`Admissible q ((q : ℝ) + ε)`), hence `dAbs q ≤ (q : ℝ)` for all `q ≥ 3`, and immediately
unconditional `dAbs 3 = 3`, `dAbs 4 = 4`, `dAbs 5 = 5`!
-/

@[expose] public section

namespace DKPAbsorberBarrier.UpperBoundAllQ

open Finset RankAndUpperBound UpperBase CylinderQ3 AntiCliqueGe4

/-! ### Part 1: Unified Anti-Clique Absorber for All `q ≥ 3` -/

/-- Anti-monotonicity of `HasRooted2Density` in the root set: shrinking the root set `R₁ ⊆ R₂`
can only enlarge `|V(H) \ R|`, preserving `HasRooted2Density`. -/
lemma hasRooted2Density_anti_root {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {R₁ R₂ : Finset V} {num den : ℕ}
    (hsub : R₁ ⊆ R₂) (h : HasRooted2Density E R₂ num den) :
    HasRooted2Density E R₁ num den := by
  refine ⟨fun H hH => ?_, h.2⟩
  calc den * H.card ≤ num * (vertsOf H \ R₂).card := h.1 H hH
    _ ≤ num * (vertsOf H \ R₁).card :=
      Nat.mul_le_mul_left num (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub))

/-- Unified anti-clique absorber for ALL `q ≥ 3` and EVERY `k ≥ 1`, achieving
`HasRooted2Density E_A V_S1 (q * k + 1) k` with fresh internal vertices disjoint from `used`. -/
theorem exists_anticlique_absorber_all_q {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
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
      HasRooted2Density E_A V_S1 (q * k + 1) k := by
  classical
  intro E_S1 V_S1
  by_cases hq4 : 4 ≤ q
  · obtain ⟨E_A, B₁, B₂, hAbs, hFresh, hDens⟩ :=
      exists_anticlique_absorber_ge4 hq4 (by omega : 2 ≤ k + 1) Q₀ W₁ used hQ₀card hW₁spec hW₁disj hUsed
    have hEq : k + 1 - 1 = k := by omega
    rw [hEq] at hDens
    refine ⟨E_A, B₁, B₂, hAbs, hFresh, hasRooted2Density_mono_rate (by omega : 0 < 2 * k) ?_ hDens⟩
    nlinarith
  · have hq3 : q = 3 := by omega
    subst hq3
    -- Extract the 3 vertices `a, b, c` of `Q₀` and the 3 singletons `wab, wbc, wca`!
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ₀card
    have heab : ({a, b} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hab⟩
    have hebc : ({b, c} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hbc⟩
    have heca : ({c, a} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hac.symm⟩
    have hcl_eq : cliqueEdges ({a, b, c} : Finset ℕ) = {{a, b}, {b, c}, {c, a}} := by
      ext e
      simp only [mem_cliqueEdges_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hsub, hcard⟩
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
        have hx := hsub (by simp : x ∈ ({x, y} : Finset ℕ))
        have hy := hsub (by simp : y ∈ ({x, y} : Finset ℕ))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; right; exact Finset.pair_comm _ _
        · left; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact mem_cliqueEdges_iff.mp heab
        · exact mem_cliqueEdges_iff.mp hebc
        · exact mem_cliqueEdges_iff.mp heca
    obtain ⟨wab, hwab⟩ := Finset.card_eq_one.mp (hW₁spec _ heab).1
    obtain ⟨wbc, hwbc⟩ := Finset.card_eq_one.mp (hW₁spec _ hebc).1
    obtain ⟨wca, hwca⟩ := Finset.card_eq_one.mp (hW₁spec _ heca).1
    have hab_ne_bc : ({a, b} : Finset ℕ) ≠ {b, c} := fun h => by
      have : a ∈ ({b, c} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hab_ne_ca : ({a, b} : Finset ℕ) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hbc_ne_ca : ({b, c} : Finset ℕ) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hdisj_ab_Q := (hW₁spec _ heab).2
    have hdisj_bc_Q := (hW₁spec _ hebc).2
    have hdisj_ca_Q := (hW₁spec _ heca).2
    have hdisj_ab_bc := hW₁disj _ heab _ hebc hab_ne_bc
    have hdisj_ab_ca := hW₁disj _ heab _ heca hab_ne_ca
    have hdisj_bc_ca := hW₁disj _ hebc _ heca hbc_ne_ca
    rw [hwab] at hdisj_ab_Q hdisj_ab_bc hdisj_ab_ca
    rw [hwbc] at hdisj_bc_Q hdisj_ab_bc hdisj_bc_ca
    rw [hwca] at hdisj_ca_Q hdisj_ab_ca hdisj_bc_ca
    have hDistinct : ([a, wab, b, wbc, c, wca] : List ℕ).Nodup := by
      simp only [Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj_ab_Q hdisj_bc_Q hdisj_ca_Q hdisj_ab_bc hdisj_ab_ca hdisj_bc_ca
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨Ne.symm hdisj_ab_Q.1, hab, Ne.symm hdisj_bc_Q.1, hac, Ne.symm hdisj_ca_Q.1⟩,
              ⟨hdisj_ab_Q.2.1, Ne.symm hdisj_ab_bc, hdisj_ab_Q.2.2, Ne.symm hdisj_ab_ca⟩,
              ⟨Ne.symm hdisj_bc_Q.2.1, hbc, Ne.symm hdisj_ca_Q.2.1⟩,
              ⟨hdisj_bc_Q.2.2, Ne.symm hdisj_bc_ca⟩,
              ⟨Ne.symm hdisj_ca_Q.2.2, not_false⟩⟩
    have hVS1_eq : V_S1 = {a, wab, b, wbc, c, wca} := by
      dsimp only [V_S1]
      rw [hcl_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, hwab, hwbc, hwca]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hES1_eq : E_S1 = {{a, wab}, {wab, b}, {b, wbc}, {wbc, c}, {c, wca}, {wca, a}} := by
      have htri : ∀ x y w : ℕ, x ≠ y → w ≠ x → w ≠ y →
          (cliqueEdges ({x, y} ∪ {w})).erase {x, y} = {{x, w}, {w, y}} := by
        intro x y w hxy hwx hwy
        ext f
        simp only [Finset.mem_erase, mem_cliqueEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hne, hsub, hcard⟩
          obtain ⟨p, q', hpq, rfl⟩ := edge_eq_pair hcard
          have hp := hsub (by simp : p ∈ ({p, q'} : Finset ℕ))
          have hq' := hsub (by simp : q' ∈ ({p, q'} : Finset ℕ))
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq'
          rcases hp with (rfl | rfl) | rfl <;> rcases hq' with (rfl | rfl) | rfl
          · exact absurd rfl hpq
          · exact absurd rfl hne
          · left; rfl
          · exact absurd (Finset.pair_comm _ _) hne
          · exact absurd rfl hpq
          · right; exact Finset.pair_comm _ _
          · left; exact Finset.pair_comm _ _
          · right; rfl
          · exact absurd rfl hpq
        · rintro (rfl | rfl)
          · refine ⟨fun h => hwx ?_, fun z hz => ?_, Finset.card_pair hwx.symm⟩
            · have : w ∈ ({x, y} : Finset ℕ) := h ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_right hwy
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp
          · refine ⟨fun h => hwy ?_, fun z hz => ?_, Finset.card_pair hwy⟩
            · have : w ∈ ({x, y} : Finset ℕ) := h ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_left hwx
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj_ab_Q hdisj_bc_Q hdisj_ca_Q
      have h1 := htri a b wab hab hdisj_ab_Q.1 hdisj_ab_Q.2.1
      have h2 := htri b c wbc hbc hdisj_bc_Q.2.1 hdisj_bc_Q.2.2
      have h3 := htri c a wca hac.symm hdisj_ca_Q.2.2 hdisj_ca_Q.1
      dsimp only [E_S1]
      rw [hcl_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, hwab, hwbc, hwca,
        h1, h2, h3]
      ext f; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rw [hVS1_eq, hES1_eq]
    have hUsed' : ({a, wab, b, wbc, c, wca} : Finset ℕ) ⊆ used := hVS1_eq ▸ hUsed
    exact exists_anticlique_absorber_q3 hk hDistinct used hUsed'

/-! ### Part 2: Batch-Attaching Fresh Anti-Clique Absorbers Over a `K_q`-Decomposition -/

/-- Given a finite family `B` of edge-disjoint `q`-cliques on `V₀`, together with pairwise disjoint
`(q - 2)`-sets `W e` (disjoint from `V₀`) for all `e ∈ B.biUnion cliqueEdges`, and a base graph
`E_base` with `HasRooted2Density E_base R (q * k + 1) k` whose vertices lie in `used` and cover
every `V_S1(Q)`, attach one fresh anti-clique absorber `A(Q)` for each `Q ∈ B` so that:
- `E_new` is disjoint from `E_base` and from all `∇_q Q`, with no edges inside `used`,
- `E_new` has a `K_q`-decomposition `B_off` (all absorbers OFF),
- `E_new ∪ B.biUnion (fun Q => ∇_q Q)` has a `K_q`-decomposition `B_on` (all absorbers ON),
- `E_base ∪ E_new` preserves `HasRooted2Density (E_base ∪ E_new) R (q * k + 1) k`! -/
lemma attach_anticlique_absorbers {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (B : Finset (Finset ℕ)) (V₀ : Finset ℕ) (W : Finset ℕ → Finset ℕ)
    (E_base : Finset (Finset ℕ)) (R used : Finset ℕ)
    (hSimBase : IsSimpleEdgeSet E_base)
    (hDensBase : HasRooted2Density E_base R (q * k + 1) k)
    (hB_card : ∀ Q ∈ B, Q.card = q ∧ Q ⊆ V₀)
    (hB_disj : ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂))
    (hW_spec : ∀ e ∈ B.biUnion cliqueEdges, (W e).card = q - 2 ∧ Disjoint (W e) V₀)
    (hW_disj : ∀ e₁ ∈ B.biUnion cliqueEdges, ∀ e₂ ∈ B.biUnion cliqueEdges, e₁ ≠ e₂ → Disjoint (W e₁) (W e₂))
    (hBase_used : R ∪ vertsOf E_base ⊆ used)
    (hVS1_in_base : ∀ Q ∈ B, Q ∪ (cliqueEdges Q).biUnion W ⊆ R ∪ vertsOf E_base) :
    let E_nabla : Finset (Finset ℕ) :=
      (B.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    ∃ (E_new B_off B_on : Finset (Finset ℕ)),
      IsSimpleEdgeSet E_new ∧
      Disjoint (vertsOf E_new \ (R ∪ vertsOf E_base)) used ∧
      (∀ f ∈ E_new, ¬ (f ⊆ used)) ∧
      Disjoint E_new E_base ∧
      Disjoint E_new E_nabla ∧
      IsKqDecomp q E_new B_off ∧
      IsKqDecomp q (E_new ∪ E_nabla) B_on ∧
      HasRooted2Density (E_base ∪ E_new) R (q * k + 1) k := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ∅, fun _ h => absurd h (by simp), by simp [vertsOf],
      fun _ h => absurd h (by simp), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, by simpa using hDensBase⟩
  | @insert Q₀ B' hQ₀ ih =>
    have hsubB : B' ⊆ insert Q₀ B' := Finset.subset_insert Q₀ B'
    have hsubE : B'.biUnion cliqueEdges ⊆ (insert Q₀ B').biUnion cliqueEdges :=
      Finset.biUnion_subset_biUnion_of_subset_left _ hsubB
    obtain ⟨E_prev, B_off', B_on', hSimPrev, hFreshPrev, hNoUsedPrev, hDisjBasePrev,
        hDisjNabPrev, hDecOff', hDecOn', hDensPrev⟩ :=
      ih (fun Q hQ => hB_card Q (hsubB hQ))
        (fun Q₁ h1 Q₂ h2 => hB_disj Q₁ (hsubB h1) Q₂ (hsubB h2))
        (fun e he => hW_spec e (hsubE he))
        (fun e₁ h1 e₂ h2 => hW_disj e₁ (hsubE h1) e₂ (hsubE h2))
        (fun Q hQ => hVS1_in_base Q (hsubB hQ))
    have hQ₀_mem : Q₀ ∈ insert Q₀ B' := Finset.mem_insert_self Q₀ B'
    have hQ₀_spec := hB_card Q₀ hQ₀_mem
    have hclQ₀_sub : cliqueEdges Q₀ ⊆ (insert Q₀ B').biUnion cliqueEdges :=
      Finset.subset_biUnion_of_mem cliqueEdges hQ₀_mem
    let E_S1 := (cliqueEdges Q₀).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    let V_S1 := Q₀ ∪ (cliqueEdges Q₀).biUnion W
    have hVS1_sub_used : V_S1 ⊆ used ∪ vertsOf E_prev :=
      (hVS1_in_base Q₀ hQ₀_mem).trans (hBase_used.trans Finset.subset_union_left)
    obtain ⟨E_Q, B₁Q, B₂Q, hAbsQ, hFreshQ, hDensQ⟩ :=
      exists_anticlique_absorber_all_q hq hk Q₀ W (used ∪ vertsOf E_prev) hQ₀_spec.1
        (fun e he => ⟨(hW_spec e (hclQ₀_sub he)).1, Disjoint.mono_right hQ₀_spec.2 (hW_spec e (hclQ₀_sub he)).2⟩)
        (fun e₁ h1 e₂ h2 => hW_disj e₁ (hclQ₀_sub h1) e₂ (hclQ₀_sub h2))
        hVS1_sub_used
    let E_new := E_prev ∪ E_Q
    have hNoUsedQ : ∀ f ∈ E_Q, ¬ (f ⊆ used ∪ vertsOf E_prev) := by
      intro f hf hsub
      obtain ⟨x, hxf, hxnot⟩ := Finset.not_subset.mp (hAbsQ.2.2.2.1 f hf)
      exact Finset.disjoint_left.mp hFreshQ
        (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hxf⟩, hxnot⟩) (hsub hxf)
    have hDisj_prev_Q : Disjoint E_prev E_Q := by
      rw [Finset.disjoint_right]; intro f hfQ hfP
      exact hNoUsedQ f hfQ fun x hx => Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨f, hfP, hx⟩)
    have hSimNew : IsSimpleEdgeSet E_new := fun f hf => by
      rcases Finset.mem_union.mp hf with h | h; exact hSimPrev f h; exact hAbsQ.2.1 f h
    have hFreshNew : Disjoint (vertsOf E_new \ (R ∪ vertsOf E_base)) used := by
      rw [vertsOf_union, Finset.union_sdiff_distrib, Finset.disjoint_union_left]
      refine ⟨hFreshPrev, ?_⟩
      rw [Finset.disjoint_left]; intro x hx hxU
      rcases Finset.mem_sdiff.mp hx with ⟨hxQ, hxnotRB⟩
      have hxnotS1 : x ∉ V_S1 := fun h => hxnotRB (hVS1_in_base Q₀ hQ₀_mem h)
      exact Finset.disjoint_left.mp hFreshQ (Finset.mem_sdiff.mpr ⟨hxQ, hxnotS1⟩) (Finset.mem_union_left _ hxU)
    have hNoUsedNew : ∀ f ∈ E_new, ¬ (f ⊆ used) := fun f hf hsub => by
      rcases Finset.mem_union.mp hf with h | h
      · exact hNoUsedPrev f h hsub
      · exact hNoUsedQ f h (hsub.trans Finset.subset_union_left)
    have hDisjBaseNew : Disjoint E_new E_base := by
      rw [Finset.disjoint_left]; intro f hfN hfB
      exact hNoUsedNew f hfN fun x hx => hBase_used (Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨f, hfB, hx⟩))
    let E_nab' := (B'.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    let E_nab := ((insert Q₀ B').biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    have hEnab_eq : E_nab = E_S1 ∪ E_nab' := by
      dsimp only [E_nab, E_S1, E_nab']
      rw [Finset.biUnion_insert, Finset.union_biUnion]
    have hEnab_verts : vertsOf E_nab ⊆ used := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨f, hf, hxf⟩
      rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
      rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
      have hxVS1 : x ∈ Q ∪ (cliqueEdges Q).biUnion W := by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfe)).1 hxf) with h1 | h2
        · exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp heQ).1 h1)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heQ, h2⟩)
      exact hBase_used (hVS1_in_base Q hQ hxVS1)
    have hDisjNabNew : Disjoint E_new E_nab := by
      rw [Finset.disjoint_left]; intro f hfN hfNab
      exact hNoUsedNew f hfN fun x hx => hEnab_verts (mem_vertsOf_iff.mpr ⟨f, hfNab, hx⟩)
    -- Disjointness between `E_S1` and `E_nab'` (since `Q₀ ∉ B'` and cliques in `B` are edge-disjoint):
    have hDisj_S1_nab' : Disjoint E_S1 E_nab' := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      rcases Finset.mem_biUnion.mp hf1 with ⟨e₁, he₁, hf1'⟩
      rcases Finset.mem_biUnion.mp hf2 with ⟨e₂, he₂, hf2'⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨Q₂, hQ₂, he₂Q⟩
      have hneQ : Q₀ ≠ Q₂ := fun h => hQ₀ (h ▸ hQ₂)
      have hne_e : e₁ ≠ e₂ := fun h =>
        Finset.disjoint_left.mp (hB_disj Q₀ hQ₀_mem Q₂ (hsubB hQ₂) hneQ) he₁ (h ▸ he₂Q)
      rcases Finset.mem_erase.mp hf1' with ⟨_, hcl1⟩
      rcases Finset.mem_erase.mp hf2' with ⟨_, hcl2⟩
      have he₁_in : e₁ ∈ (insert Q₀ B').biUnion cliqueEdges := hclQ₀_sub he₁
      have he₂_in : e₂ ∈ (insert Q₀ B').biUnion cliqueEdges := hsubE (Finset.mem_biUnion.mpr ⟨Q₂, hQ₂, he₂Q⟩)
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (hQ₀_spec.2 ((mem_cliqueEdges_iff.mp he₁).1 a)) (Finset.disjoint_left.mp (hW_spec e₂ he₂_in).2 b)
        · exact absurd ((hB_card Q₂ (hsubB hQ₂)).2 ((mem_cliqueEdges_iff.mp he₂Q).1 b))
            (Finset.disjoint_left.mp (hW_spec e₁ he₁_in).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ he₁_in e₂ he₂_in hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hcl1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [(mem_cliqueEdges_iff.mp he₁).2]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(mem_cliqueEdges_iff.mp he₂Q).2]; exact hle)
      exact hne_e (h1.symm.trans h2)
    have hDecOff : IsKqDecomp q E_new (B_off' ∪ B₁Q) :=
      isKqDecomp_union hDecOff' hAbsQ.2.2.2.2.2.1 hDisj_prev_Q
    have hDecOn : IsKqDecomp q (E_new ∪ E_nab) (B_on' ∪ B₂Q) := by
      have hEq : E_new ∪ E_nab = (E_prev ∪ E_nab') ∪ (E_Q ∪ E_S1) := by
        dsimp only [E_new]; rw [hEnab_eq]; ext f; simp only [Finset.mem_union]; tauto
      rw [hEq]
      refine isKqDecomp_union hDecOn' hAbsQ.2.2.2.2.2.2 ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨hDisj_prev_Q, ?_⟩, ⟨?_, hDisj_S1_nab'.symm⟩⟩
      · exact Disjoint.mono_right (by rw [hEnab_eq]; exact Finset.subset_union_left)
          (Disjoint.mono_left Finset.subset_union_left hDisjNabNew)
      · exact (Disjoint.mono_right (by rw [hEnab_eq]; exact Finset.subset_union_right)
          (Disjoint.mono_left Finset.subset_union_right hDisjNabNew)).symm
    -- Density preservation via `concatenation_preserves_density`:
    have hDensNew : HasRooted2Density (E_base ∪ E_new) R (q * k + 1) k := by
      have hSim_bp : IsSimpleEdgeSet (E_base ∪ E_prev) := fun f hf => by
        rcases Finset.mem_union.mp hf with h | h; exact hSimBase f h; exact hSimPrev f h
      have hdisjQ : Disjoint (vertsOf E_Q \ V_S1) (R ∪ vertsOf (E_base ∪ E_prev)) := by
        refine Disjoint.mono_right ?_ hFreshQ
        rw [vertsOf_union, ← Finset.union_assoc]
        exact Finset.union_subset_union_left hBase_used
      have hExt := hasRooted2Density_extend_root_disj hdisjQ hDensQ
      have hVS1_sub_bp : V_S1 ⊆ R ∪ vertsOf (E_base ∪ E_prev) := by
        rw [vertsOf_union, ← Finset.union_assoc]
        exact (hVS1_in_base Q₀ hQ₀_mem).trans Finset.subset_union_left
      rw [Finset.union_eq_right.mpr hVS1_sub_bp] at hExt
      have hCat := concatenation_preserves_density hSim_bp hDensPrev hExt
      rwa [Finset.union_assoc] at hCat
    exact ⟨E_new, B_off' ∪ B₁Q, B_on' ∪ B₂Q, hSimNew, hFreshNew, hNoUsedNew, hDisjBaseNew,
      hDisjNabNew, hDecOff, hDecOn, hDensNew⟩

/-! ### Part 3: DKP Lemma 10.5 — Arbitrarily Tight `K_q`-Absorber for Every `K_q`-Divisible Leave -/

/-- **DKP Lemma 10.5 (All `q ≥ 3`):**
For every `q ≥ 3`, every `k ≥ 1`, and every `K_q`-divisible simple graph `(E_L, V_L)` on `ℕ`,
there exists a `K_q`-absorber `(E_A, B₁, B₂)` for `(E_L, V_L)` with
`HasRooted2Density E_A V_L (q * k + 1) k`! -/
theorem exists_dense_kq_absorber {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ)
    (hSimple : IsSimpleEdgeSet E_L)
    (hSub : vertsOf E_L ⊆ V_L)
    (hEdgeDiv : q.choose 2 ∣ E_L.card)
    (hDegDiv : ∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) :
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧
      HasRooted2Density E_A V_L (q * k + 1) k := by
  classical
  -- Step 1: Initial `K_q`-absorber `(E_A0, B₁₀, B₂₀)` via DKP Theorem 1.2!
  obtain ⟨E_A0, B₁₀, B₂₀, hAbs0⟩ :=
    InitialAbsorber.exists_initial_kq_absorber hq hSimple hSub hEdgeDiv hDegDiv
  let V₀ : Finset ℕ := V_L ∪ vertsOf E_A0
  have hSim_all0 : IsSimpleEdgeSet (E_A0 ∪ E_L) := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hAbs0.2.1 f h; exact hSimple f h
  have hVerts_all0 : vertsOf (E_A0 ∪ E_L) ⊆ V₀ := by
    rw [vertsOf_union]
    exact Finset.union_subset Finset.subset_union_right (hSub.trans Finset.subset_union_left)
  -- Step 2: Apply `∇_q` to `E_A0 ∪ E_L` on root `V₀`!
  obtain ⟨E_N, W, hSimN, hW_spec, hW_disj, hEN_eq, hVN, hN_noV0, hDisj_N_0, _, hDensN_V0⟩ :=
    exists_nabla_nat hq (E_A0 ∪ E_L) V₀ V₀ hSim_all0 hVerts_all0 Subset.rfl
  have hDensN_VL : HasRooted2Density E_N V_L (q * k + 1) k :=
    hasRooted2Density_mono_rate Nat.one_pos (by nlinarith)
      (hasRooted2Density_anti_root Finset.subset_union_left hDensN_V0)
  -- Every clique `Q ∈ B₁₀ ∪ B₂₀` has `V_S1(Q) ⊆ vertsOf E_N`!
  have hVS1_in_EN : ∀ Q : Finset ℕ, Q.card = q → cliqueEdges Q ⊆ E_A0 ∪ E_L →
      Q ∪ (cliqueEdges Q).biUnion W ⊆ V_L ∪ vertsOf E_N := by
    intro Q hQc hclSub x hx
    refine Finset.mem_union_right _ ?_
    rcases Finset.mem_union.mp hx with hxQ | hxW
    · obtain ⟨y, hyQ, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) x
      have he : ({x, y} : Finset ℕ) ∈ cliqueEdges Q :=
        pair_mem_cliqueEdges_iff.mpr ⟨hxQ, hyQ, hxy.symm⟩
      have he0 : ({x, y} : Finset ℕ) ∈ E_A0 ∪ E_L := hclSub he
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(hW_spec _ he0).1]; omega : 0 < (W {x, y}).card)
      have hxV0 : x ∈ V₀ := hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, he0, by simp⟩)
      have hxw : x ≠ w := fun h => Finset.disjoint_left.mp (hW_spec _ he0).2 hw (h ▸ hxV0)
      have hf_in : ({x, w} : Finset ℕ) ∈ E_N := by
        rw [hEN_eq]
        refine Finset.mem_biUnion.mpr ⟨{x, y}, he0, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_right _ hw, hxw⟩⟩⟩
        intro hfeq
        have hwV0 : w ∈ V₀ := hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, he0, hfeq ▸ by simp⟩)
        exact Finset.disjoint_left.mp (hW_spec _ he0).2 hw hwV0
      exact mem_vertsOf_iff.mpr ⟨{x, w}, hf_in, by simp⟩
    · rcases Finset.mem_biUnion.mp hxW with ⟨e, heQ, hxWe⟩
      have he0 : e ∈ E_A0 ∪ E_L := hclSub heQ
      obtain ⟨u, _, _, heq⟩ := edge_eq_pair (hSim_all0 e he0)
      have huV0 : u ∈ V₀ := hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, heq ▸ by simp⟩)
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp (hW_spec e he0).2 hxWe (h ▸ huV0)
      have hf_in : ({u, x} : Finset ℕ) ∈ E_N := by
        rw [hEN_eq]
        refine Finset.mem_biUnion.mpr ⟨e, he0, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_union_left _ (heq ▸ by simp), Finset.mem_union_right _ hxWe, hux⟩⟩⟩
        intro hfeq
        exact Finset.disjoint_left.mp (hW_spec e he0).2 hxWe
          (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, hfeq ▸ by simp⟩))
      exact mem_vertsOf_iff.mpr ⟨{u, x}, hf_in, by simp⟩
  have hQ_sub_V0 : ∀ Q : Finset ℕ, Q.card = q → cliqueEdges Q ⊆ E_A0 ∪ E_L → Q ⊆ V₀ := by
    intro Q hQc hclSub x hx
    obtain ⟨y, hyQ, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) x
    exact hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, hclSub (pair_mem_cliqueEdges_iff.mpr ⟨hx, hyQ, hxy.symm⟩), by simp⟩)
  -- Step 3: Attach fresh anti-clique absorbers `E_1` over `B₁₀` (which decomposes `E_A0`),
  -- avoiding `used₁ := V₀ ∪ vertsOf E_N`!
  have hB10_biU : B₁₀.biUnion cliqueEdges = E_A0 := hAbs0.2.2.2.2.2.1.2.1
  have hB20_biU : B₂₀.biUnion cliqueEdges = E_A0 ∪ E_L := hAbs0.2.2.2.2.2.2.2.1
  have hB10_sub : B₁₀.biUnion cliqueEdges ⊆ E_A0 ∪ E_L := hB10_biU ▸ Finset.subset_union_left
  let used₁ : Finset ℕ := V₀ ∪ vertsOf E_N
  obtain ⟨E_1, B1_off, B1_on, hSim1, _, hNoUsed1, hDisj1_N, _, hDec1_off, hDec1_on, hDens_N1⟩ :=
    attach_anticlique_absorbers hq hk B₁₀ V₀ W E_N V_L used₁ hSimN hDensN_VL
      (fun Q hQ => ⟨hAbs0.2.2.2.2.2.1.1 Q hQ,
        hQ_sub_V0 Q (hAbs0.2.2.2.2.2.1.1 Q hQ) ((Finset.subset_biUnion_of_mem cliqueEdges hQ).trans hB10_sub)⟩)
      hAbs0.2.2.2.2.2.1.2.2
      (fun e he => hW_spec e (hB10_sub he))
      (fun e₁ h1 e₂ h2 => hW_disj e₁ (hB10_sub h1) e₂ (hB10_sub h2))
      (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
      (fun Q hQ => hVS1_in_EN Q (hAbs0.2.2.2.2.2.1.1 Q hQ)
        ((Finset.subset_biUnion_of_mem cliqueEdges hQ).trans hB10_sub))
  -- Step 4: Attach fresh anti-clique absorbers `E_2` over `B₂₀` (which decomposes `E_A0 ∪ E_L`),
  -- avoiding `used₂ := used₁ ∪ vertsOf E_1`!
  let used₂ : Finset ℕ := used₁ ∪ vertsOf E_1
  have hSim_N1 : IsSimpleEdgeSet (E_N ∪ E_1) := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hSimN f h; exact hSim1 f h
  obtain ⟨E_2, B2_off, B2_on, hSim2, _, hNoUsed2, hDisj2_N1, _, hDec2_off, hDec2_on, hDens_all⟩ :=
    attach_anticlique_absorbers hq hk B₂₀ V₀ W (E_N ∪ E_1) V_L used₂ hSim_N1 hDens_N1
      (fun Q hQ => ⟨hAbs0.2.2.2.2.2.2.1 Q hQ,
        hQ_sub_V0 Q (hAbs0.2.2.2.2.2.2.1 Q hQ) (hB20_biU ▸ Finset.subset_biUnion_of_mem cliqueEdges hQ)⟩)
      hAbs0.2.2.2.2.2.2.2.2
      (fun e he => hW_spec e (hB20_biU ▸ he))
      (fun e₁ h1 e₂ h2 => hW_disj e₁ (hB20_biU ▸ h1) e₂ (hB20_biU ▸ h2))
      (by rw [vertsOf_union]; exact Finset.union_subset
            (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
            (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))
      (fun Q hQ => by
        rw [vertsOf_union, ← Finset.union_assoc]
        exact (hVS1_in_EN Q (hAbs0.2.2.2.2.2.2.1 Q hQ)
          (hB20_biU ▸ Finset.subset_biUnion_of_mem cliqueEdges hQ)).trans Finset.subset_union_left)
  -- Assemble `E_A := (E_N ∪ E_1) ∪ E_2`!
  let E_A := (E_N ∪ E_1) ∪ E_2
  have hEA_sim : IsSimpleEdgeSet E_A := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hSim_N1 f h; exact hSim2 f h
  have hEA_noV0 : ∀ f ∈ E_A, ¬ (f ⊆ V₀) := fun f hf hsub => by
    rcases Finset.mem_union.mp hf with hN1 | h2
    · rcases Finset.mem_union.mp hN1 with hN | h1
      · exact hN_noV0 f hN hsub
      · exact hNoUsed1 f h1 (hsub.trans Finset.subset_union_left)
    · exact hNoUsed2 f h2 (hsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hEA_ind : ∀ f ∈ E_A, ¬ (f ⊆ V_L) := fun f hf hsub =>
    hEA_noV0 f hf (hsub.trans Finset.subset_union_left)
  have hEA_disj_L : Disjoint E_L E_A := by
    rw [Finset.disjoint_right]; intro f hfA hfL
    exact hEA_ind f hfA fun x hx => hSub (mem_vertsOf_iff.mpr ⟨f, hfL, hx⟩)
  -- **State 1 (OFF — decompose `E_A`)**: `B₂` ON (absorbs `E_N = ∇(B₂₀)`) + `B₁` OFF (decomposes `E_1`)!
  have hB₁_decomp : IsKqDecomp q E_A (B2_on ∪ B1_off) := by
    have hNab2_eq : (B₂₀.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e) = E_N := by
      rw [hB20_biU, ← hEN_eq]
    rw [hNab2_eq] at hDec2_on
    have hEq : E_A = (E_2 ∪ E_N) ∪ E_1 := by dsimp only [E_A]; ext f; simp only [Finset.mem_union]; tauto
    rw [hEq]
    refine isKqDecomp_union hDec2_on hDec1_off ?_
    rw [Finset.disjoint_union_left]
    exact ⟨Disjoint.mono_right Finset.subset_union_right hDisj2_N1, hDisj1_N.symm⟩
  -- **State 2 (ON — decompose `E_A ∪ E_L`)**:
  -- `(E_N_L ∪ E_L)` via `E_L.image (fun e => e ∪ W e)`, `(E_1 ∪ E_N_A0)` via `B1_on`, and `E_2` via `B2_off`!
  let E_N_A0 := E_A0.biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
  let E_N_L := E_L.biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
  have hEN_split : E_N = E_N_A0 ∪ E_N_L := by
    rw [hEN_eq, Finset.union_biUnion]
  have hDec_NL : IsKqDecomp q (E_N_L ∪ E_L) (E_L.image (fun e => e ∪ W e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩
      have he0 : e ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he
      have hd : Disjoint e (W e) := by
        rw [Finset.disjoint_right]; intro w hw hwe
        exact Finset.disjoint_left.mp (hW_spec e he0).2 hw
          (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, hwe⟩))
      rw [Finset.card_union_of_disjoint hd, hSimple e he, (hW_spec e he0).1]; omega
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_N_L, Finset.mem_erase]
      constructor
      · rintro ⟨Q, ⟨e, he, rfl⟩, hfQ⟩
        by_cases hfe : f = e
        · exact Or.inr (hfe ▸ he)
        · exact Or.inl ⟨e, he, hfe, hfQ⟩
      · rintro (⟨e, he, _, hfQ⟩ | hfL)
        · exact ⟨e ∪ W e, ⟨e, he, rfl⟩, hfQ⟩
        · exact ⟨f ∪ W f, ⟨f, hfL, rfl⟩, mem_cliqueEdges_iff.mpr ⟨Finset.subset_union_left, hSimple f hfL⟩⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨e₂, he₂, rfl⟩
      have hne_e : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      have h10 : e₁ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₁
      have h20 : e₂ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₂
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₁, h10, a⟩)) (Finset.disjoint_left.mp (hW_spec e₂ h20).2 b)
        · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₂, h20, b⟩)) (Finset.disjoint_left.mp (hW_spec e₁ h10).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ h10 e₂ h20 hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hf1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hSimple e₁ he₁]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hSimple e₂ he₂]; exact hle)
      exact hne_e (h1.symm.trans h2)
  have hDisj_NA0_NL : Disjoint E_N_A0 E_N_L := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨e₁, he₁, hf1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e₂, he₂, hf2⟩
    have hne_e : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hAbs0.2.2.2.2.1 (h ▸ he₂) he₁
    have h10 : e₁ ∈ E_A0 ∪ E_L := Finset.mem_union_left _ he₁
    have h20 : e₂ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₂
    rcases Finset.mem_erase.mp hf1 with ⟨_, hcl1⟩
    rcases Finset.mem_erase.mp hf2 with ⟨_, hcl2⟩
    have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
      rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl1).1 hx) with a | a <;>
      rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl2).1 hx) with b | b
      · exact Finset.mem_inter.mpr ⟨a, b⟩
      · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₁, h10, a⟩)) (Finset.disjoint_left.mp (hW_spec e₂ h20).2 b)
      · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₂, h20, b⟩)) (Finset.disjoint_left.mp (hW_spec e₁ h10).2 a)
      · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ h10 e₂ h20 hne_e) a)
    have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hcl1).2] at hle
    have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hAbs0.2.1 e₁ he₁]; exact hle)
    have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hSimple e₂ he₂]; exact hle)
    exact hne_e (h1.symm.trans h2)
  have hB₂_decomp : IsKqDecomp q (E_A ∪ E_L) ((E_L.image (fun e => e ∪ W e) ∪ B1_on) ∪ B2_off) := by
    rw [hB10_biU] at hDec1_on
    have hEq : E_A ∪ E_L = ((E_N_L ∪ E_L) ∪ (E_1 ∪ E_N_A0)) ∪ E_2 := by
      dsimp only [E_A]; rw [hEN_split]; ext f; simp only [Finset.mem_union]; tauto
    rw [hEq]
    have hd1 : Disjoint (E_N_L ∪ E_L) (E_1 ∪ E_N_A0) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨(Disjoint.mono_right (by rw [hEN_split]; exact Finset.subset_union_right) hDisj1_N).symm,
        hDisj_NA0_NL.symm⟩, ⟨?_, ?_⟩⟩
      · exact Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) hEA_disj_L
      · exact Disjoint.mono_right (by rw [hEN_split]; exact Finset.subset_union_left)
          (Disjoint.mono_left Finset.subset_union_right hDisj_N_0.symm)
    have hd2 : Disjoint ((E_N_L ∪ E_L) ∪ (E_1 ∪ E_N_A0)) E_2 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨Disjoint.mono_left ((by rw [hEN_split]; exact Finset.subset_union_right : E_N_L ⊆ E_N).trans
          Finset.subset_union_left) hDisj2_N1.symm,
        Disjoint.mono_right Finset.subset_union_right hEA_disj_L⟩,
        ⟨Disjoint.mono_left Finset.subset_union_right hDisj2_N1.symm,
         Disjoint.mono_left ((by rw [hEN_split]; exact Finset.subset_union_left : E_N_A0 ⊆ E_N).trans
          Finset.subset_union_left) hDisj2_N1.symm⟩⟩
    exact isKqDecomp_union (isKqDecomp_union hDec_NL hDec1_on hd1) hDec2_off hd2
  exact ⟨E_A, B2_on ∪ B1_off, (E_L.image (fun e => e ∪ W e) ∪ B1_on) ∪ B2_off,
    ⟨hSimple, hEA_sim, hSub, hEA_ind, hEA_disj_L, hB₁_decomp, hB₂_decomp⟩, hDens_all⟩

/-! ### Part 4: Admissibility for `q + ε` and `dAbs q ≤ q` for All `q ≥ 3` -/

/-- For every `q ≥ 3` and every `ε > 0`, `(q : ℝ) + ε` is admissible in the literal
Delcourt–Kelly–Postle Definition 1.10 sense! -/
theorem admissible_q_add_eps {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    Admissible q ((q : ℝ) + ε) := by
  classical
  -- Choose `k : ℕ` with `1 ≤ k` and `1 / k ≤ ε`, i.e., `((q * k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ q + ε`!
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / ε)
  let k : ℕ := k0 + 1
  have hk_pos : 0 < k := Nat.succ_pos k0
  have hk_ge1 : 1 ≤ k := hk_pos
  have hrate_le : ((q * k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (q : ℝ) + ε := by
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have h1_lt : (1 : ℝ) < (k : ℝ) * ε := by
      have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast Nat.le_succ k0)
      have := (div_lt_iff₀ hε).mp h1
      linarith
    rw [div_le_iff₀ hk_r]
    push_cast
    nlinarith
  refine ⟨by positivity, fun C₁ => ?_⟩
  -- Canonical finite family of all `K_q`-divisible simple graphs on subsets of `Finset.range C₁`:
  let Canon : Finset (Finset (Finset ℕ) × Finset ℕ) :=
    ((Finset.range C₁).powerset).biUnion fun V =>
      ((V.powersetCard 2).powerset.filter fun E =>
        q.choose 2 ∣ E.card ∧ ∀ v ∈ V, (q - 1) ∣ degOf E v).image (fun E => (E, V))
  have hCanon_spec : ∀ p ∈ Canon,
      IsSimpleEdgeSet p.1 ∧ vertsOf p.1 ⊆ p.2 ∧ (q.choose 2 ∣ p.1.card) ∧
      (∀ v ∈ p.2, (q - 1) ∣ degOf p.1 v) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨V, _, hpV⟩
    rcases Finset.mem_image.mp hpV with ⟨E, hE, rfl⟩
    simp only [Finset.mem_filter] at hE
    rcases hE with ⟨hEpow, hdiv1, hdiv2⟩
    have hEsub : E ⊆ V.powersetCard 2 := Finset.mem_powerset.mp hEpow
    refine ⟨fun e he => (Finset.mem_powersetCard.mp (hEsub he)).2, fun x hx => ?_, hdiv1, hdiv2⟩
    rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
    exact (Finset.mem_powersetCard.mp (hEsub he)).1 hxe
  -- Pick one dense absorber for each canonical leaf `p ∈ Canon` and take `C₂ := Canon.sup sizeOf`!
  let absOf (p : Finset (Finset ℕ) × Finset ℕ) :
      Finset (Finset ℕ) × Finset (Finset ℕ) × Finset (Finset ℕ) :=
    if hp : p ∈ Canon then
      let h := hCanon_spec p hp
      let hEx := exists_dense_kq_absorber hq hk_ge1 p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2
      (Classical.choose hEx,
       Classical.choose (Classical.choose_spec hEx),
       Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))
    else (∅, ∅, ∅)
  have habsOf_spec : ∀ p ∈ Canon,
      IsKqAbsorber q p.1 (absOf p).1 p.2 (absOf p).2.1 (absOf p).2.2 ∧
      HasRooted2Density (absOf p).1 p.2 (q * k + 1) k := by
    intro p hp
    simp only [absOf, hp, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_dense_kq_absorber hq hk_ge1 p.1 p.2 (hCanon_spec p hp).1 (hCanon_spec p hp).2.1
        (hCanon_spec p hp).2.2.1 (hCanon_spec p hp).2.2.2)))
  let C₂ : ℕ := Canon.sup (fun p => (p.2 ∪ vertsOf (absOf p).1).card)
  refine ⟨C₂, fun E_L V_L hVLcard hSimple hSub hEdgeDiv hDegDiv => ?_⟩
  -- Relabel `V_L` injectively into `Finset.range C₁` via `V_L.equivFin`!
  let eFin : V_L ≃ Fin V_L.card := V_L.equivFin
  let fwd (x : ℕ) : ℕ := if hx : x ∈ V_L then (eFin ⟨x, hx⟩).1 else C₁ + x
  have hfwd_inj : Function.Injective fwd := by
    intro x y hxy
    by_cases hx : x ∈ V_L <;> by_cases hy : y ∈ V_L
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eFin.injective (Fin.ext hxy))
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have := (eFin ⟨x, hx⟩).2; omega
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have := (eFin ⟨y, hy⟩).2; omega
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy; omega
  let V_c : Finset ℕ := V_L.image fwd
  let E_c : Finset (Finset ℕ) := mapEdges fwd E_L
  have hVc_sub : V_c ⊆ Finset.range C₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [fwd, hx, ↓reduceDIte, Finset.mem_range]
    exact lt_of_lt_of_le (eFin ⟨x, hx⟩).2 hVLcard
  have hEc_in_Canon : (E_c, V_c) ∈ Canon := by
    refine Finset.mem_biUnion.mpr ⟨V_c, Finset.mem_powerset.mpr hVc_sub, Finset.mem_image.mpr ⟨E_c, ?_, rfl⟩⟩
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_image_of_injective _ hfwd_inj, hSimple e₀ he₀]⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image_of_mem fwd (hSub (mem_vertsOf_iff.mpr ⟨e₀, he₀, hx⟩))
    · rwa [mapEdges_card fwd hfwd_inj]
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hdeg_eq : degOf E_c (fwd x) = degOf E_L x := by
        unfold degOf E_c mapEdges
        rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective hfwd_inj)]
        congr 1; ext e; simp [hfwd_inj.eq_iff]
      rw [hdeg_eq]; exact hDegDiv x hx
  -- Grab the canonical absorber `(E_Ac, B₁c, B₂c)` for `(E_c, V_c)` and pull it back to `(E_L, V_L)`!
  let E_Ac := (absOf (E_c, V_c)).1
  let B₁c := (absOf (E_c, V_c)).2.1
  let B₂c := (absOf (E_c, V_c)).2.2
  obtain ⟨hAbs_c, hDens_c⟩ := habsOf_spec (E_c, V_c) hEc_in_Canon
  have hC₂_le : (V_c ∪ vertsOf E_Ac).card ≤ C₂ :=
    Finset.le_sup (f := fun p => (p.2 ∪ vertsOf (absOf p).1).card) hEc_in_Canon
  -- Build a global injection `bwd : ℕ → ℕ` inverting `fwd` on `V_c` and shifting non-`V_c` above `V_L`!
  let M : ℕ := V_L.sup id + 1
  have hM : ∀ x ∈ V_L, x < M := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  let bwd (y : ℕ) : ℕ :=
    if hy : y < V_L.card then (eFin.symm ⟨y, hy⟩).1 else M + y
  have hbwd_inj : Function.Injective bwd := by
    intro y₁ y₂ heq
    by_cases h1 : y₁ < V_L.card <;> by_cases h2 : y₂ < V_L.card
    · simp only [bwd, h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val (eFin.symm.injective (Subtype.ext heq))
    · simp only [bwd, h1, h2, ↓reduceDIte] at heq
      have := hM _ (eFin.symm ⟨y₁, h1⟩).2; omega
    · simp only [bwd, h1, h2, ↓reduceDIte] at heq
      have := hM _ (eFin.symm ⟨y₂, h2⟩).2; omega
    · simp only [bwd, h1, h2, ↓reduceDIte] at heq; omega
  have hbwd_fwd : ∀ x ∈ V_L, bwd (fwd x) = x := by
    intro x hx
    simp only [fwd, hx, ↓reduceDIte, bwd, (eFin ⟨x, hx⟩).2, Fin.eta]
    exact congrArg Subtype.val (eFin.symm_apply_apply ⟨x, hx⟩)
  have hVc_img : V_c.image bwd = V_L := by
    ext x
    simp only [V_c, Finset.image_image, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hbwd_fwd a ha]
    · intro hx; exact ⟨x, hx, hbwd_fwd x hx⟩
  have hEc_img : mapEdges bwd E_c = E_L := by
    ext e
    simp only [E_c, mapEdges, Finset.image_image, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : e₀.image (bwd ∘ fwd) = e₀ :=
        (Finset.image_congr fun x hx => hbwd_fwd x (hSub (mem_vertsOf_iff.mpr ⟨e₀, he₀, hx⟩))).trans Finset.image_id
      rwa [heq]
    · intro he
      exact ⟨e, he, (Finset.image_congr fun x hx => hbwd_fwd x (hSub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩))).trans Finset.image_id⟩
  let E_A := mapEdges bwd E_Ac
  let V_A := (V_c ∪ vertsOf E_Ac).image bwd
  have hAbs_out : IsKqAbsorber q E_L E_A V_L (mapEdges bwd B₁c) (mapEdges bwd B₂c) := by
    have h := mapEdges_isKqAbsorber bwd hbwd_inj hAbs_c
    rwa [hEc_img, hVc_img] at h
  have hDens_out : HasRooted2Density E_A V_L (q * k + 1) k := by
    have h := mapEdges_hasRooted2Density bwd hbwd_inj hDens_c
    rwa [hVc_img] at h
  have hDensLe : DensLe E_A V_L ((q : ℝ) + ε) :=
    hasRooted2Density_to_densLe hk_pos hrate_le hDens_out
  refine ⟨E_A, V_A, mapEdges bwd B₁c, mapEdges bwd B₂c, ?_, ?_, ?_, hAbs_out, hDensLe⟩
  · rw [← hVc_img]; exact Finset.image_subset_image Finset.subset_union_left
  · rw [mapEdges_vertsOf]; exact Finset.image_subset_image Finset.subset_union_right
  · rw [Finset.card_image_of_injective _ hbwd_inj]; exact hC₂_le

/-- Nonemptiness of the admissible density set `{r | Admissible q r}` for EVERY `q ≥ 3`. -/
theorem exists_admissible_all_q {q : ℕ} (hq : 3 ≤ q) : ∃ r : ℝ, Admissible q r :=
  ⟨(q : ℝ) + 1, admissible_q_add_eps hq one_pos⟩

/-- **Complete End-to-End Upper Bound for ALL `q ≥ 3`:** `d_abs(K_q) ≤ q`! -/
theorem dAbs_le_all_q {q : ℕ} (hq : 3 ≤ q) : dAbs q ≤ (q : ℝ) := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (dAbs q - (q : ℝ)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hAdm : Admissible q ((q : ℝ) + ε) := admissible_q_add_eps hq hε
  have hBdd : BddBelow {r : ℝ | Admissible q r} := ⟨0, fun _ hr => hr.1.le⟩
  have hle : dAbs q ≤ (q : ℝ) + ε := csInf_le hBdd hAdm
  dsimp only [ε] at hle
  linarith

/-- Unconditional exact threshold `d_abs(K_3) = 3`! -/
theorem dAbs_eq_three : dAbs 3 = 3 :=
  le_antisymm (by simpa using dAbs_le_all_q (by omega : 3 ≤ 3))
    (dAbs_ge_three (exists_admissible_all_q (by omega : 3 ≤ 3)))

/-- Unconditional exact threshold `d_abs(K_4) = 4`! -/
theorem dAbs_eq_four : dAbs 4 = 4 :=
  le_antisymm (by simpa using dAbs_le_all_q (by omega : 3 ≤ 4))
    (dAbs_ge_four (exists_admissible_all_q (by omega : 3 ≤ 4)))

/-- Unconditional exact threshold `d_abs(K_5) = 5`! -/
theorem dAbs_eq_five : dAbs 5 = 5 :=
  le_antisymm (by simpa using dAbs_le_all_q (by omega : 3 ≤ 5))
    (dAbs_ge_five (exists_admissible_all_q (by omega : 3 ≤ 5)))

end DKPAbsorberBarrier.UpperBoundAllQ

end
