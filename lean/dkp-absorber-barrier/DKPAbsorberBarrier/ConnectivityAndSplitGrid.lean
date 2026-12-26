module

public import DKPAbsorberBarrier.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Sharp $4$-Vertex-Connectivity, Minimal Split-Grid Trades, and Disproof of Generic $q$-Rigidity for $q \ge 5$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module proves end-to-end over finite graphs and Euclidean spaces $\mathbb{R}^q$:
1. **Sharp $4$-Vertex-Connectivity (`closedTrade_four_connected`):** Every simple edge-connected
   closed $K_q$-trade ($q \ge 4$) has no vertex separator of cardinality $\le 3$.
2. **Explicit $2$-Node Split-Grid Trade (`splitGrid2_properties`):** For every $q \ge 4$, an
   explicit simple edge-connected (hence minimal) closed $K_q$-trade on $2(q - 1)^2 + 2$ vertices
   and $2q(q - 1)^2$ edges ($e - qv = -2q$) possessing an explicit $4$-vertex separator (proving
   sharpness $\kappa(G) = 4$ for every $q \ge 4$).
3. **Disproof of Generic $q$-Rigidity for ALL $q \ge 5$ (`four_separator_nontrivial_infinitesimal_flex`):**
   Every graph with a $4$-vertex separator $S$ admits a nonzero rotational hinge infinitesimal
   flex in $\mathbb{R}^q$ for every $q \ge 5$ fixing $S \cup V_2$ and non-trivially moving $V_1$
   (not induced by any global Euclidean infinitesimal isometry whenever $p(S \cup V_2)$ affinely
   spans $\mathbb{R}^q$ and $p(V_1)$ contains a point outside $\operatorname{aff}(p(S))$).
4. **Rigidity-Patching Deficit (`rigidity_patching_deficit_ge_six`):** For all $q \ge 6$,
   $\binom{q + 1}{2} > 4q - 4$, proving that patching $q$-rigidity bounds across $4$-separators
   loses at least $1$ edge per hinge.
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

section FourConnectivity

variable {V : Type*} [DecidableEq V]

/-- **Theorem (Sharp $4$-Vertex-Connectivity of Simple Edge-Connected Closed $K_q$-Trades):**
For every `q ≥ 4`, no simple edge-connected closed `K_q`-trade `(T₁, T₂)` on edge set `E`
admits a vertex separator `S` of size `|S| ≤ 3` splitting `vertsOf E \ S` into nonempty
disjoint sets `V₁, V₂` with no edge between `V₁` and `V₂`. -/
theorem closedTrade_four_connected {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (_hdisjT : Disjoint T₁ T₂) (hconn : IsEdgeConnected T₁ T₂)
    {S V₁ V₂ : Finset V}
    (hScard : S.card ≤ 3) (hV₁ne : V₁.Nonempty) (hV₂ne : V₂.Nonempty)
    (hDisjSV₁ : Disjoint S V₁) (hDisjSV₂ : Disjoint S V₂) (hDisjV₁₂ : Disjoint V₁ V₂)
    (hPart : vertsOf E = S ∪ V₁ ∪ V₂)
    (hNoCross : ∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e)) : False := by
  classical
  have hsimple : IsSimpleEdgeSet E := isSimpleEdgeSet_of_decomp hT₁
  -- Every clique Q ∈ T₁ ∪ T₂ is contained in V₁ ∪ S or in V₂ ∪ S, and CANNOT lie in S alone!
  have hQ_not_S : ∀ Q ∈ T₁ ∪ T₂, ¬ (Q ⊆ S) := by
    intro Q hQ hsub
    have hQcard : Q.card = q := by
      rcases Finset.mem_union.mp hQ with h | h
      · exact hT₁.1 Q h
      · exact hT₂.1 Q h
    have := Finset.card_le_card hsub
    omega
  have hQ_sub_verts : ∀ Q ∈ T₁ ∪ T₂, Q ⊆ vertsOf E := by
    intro Q hQ v hv
    rcases Finset.mem_union.mp hQ with h | h
    · exact mem_vertsOf_of_mem_clique hT₁ (by omega) h hv
    · exact mem_vertsOf_of_mem_clique hT₂ (by omega) h hv
  have hQ_side : ∀ Q ∈ T₁ ∪ T₂, Q ⊆ V₁ ∪ S ∨ Q ⊆ V₂ ∪ S := by
    intro Q hQ
    by_cases h1 : ∃ u ∈ V₁, u ∈ Q
    · left
      rcases h1 with ⟨u, huV₁, huQ⟩
      intro x hxQ
      have hxV : x ∈ S ∪ V₁ ∪ V₂ := hPart ▸ hQ_sub_verts Q hQ hxQ
      rcases Finset.mem_union.mp hxV with hSV₁ | hxV₂
      · rcases Finset.mem_union.mp hSV₁ with hxS | hxV₁
        · exact Finset.mem_union_right _ hxS
        · exact Finset.mem_union_left _ hxV₁
      · exfalso
        have hne : u ≠ x := fun h => Finset.disjoint_left.mp hDisjV₁₂ huV₁ (h ▸ hxV₂)
        have heE : ({u, x} : Finset V) ∈ E := by
          rcases Finset.mem_union.mp hQ with h | h
          · rw [← hT₁.2.1, Finset.mem_biUnion]
            exact ⟨Q, h, pair_mem_cliqueEdges_iff.mpr ⟨huQ, hxQ, hne⟩⟩
          · rw [← hT₂.2.1, Finset.mem_biUnion]
            exact ⟨Q, h, pair_mem_cliqueEdges_iff.mpr ⟨huQ, hxQ, hne⟩⟩
        exact hNoCross {u, x} heE u huV₁ x hxV₂ ⟨by simp, by simp⟩
    · right
      push Not at h1
      intro x hxQ
      have hxV : x ∈ S ∪ V₁ ∪ V₂ := hPart ▸ hQ_sub_verts Q hQ hxQ
      rcases Finset.mem_union.mp hxV with hSV₁ | hxV₂
      · rcases Finset.mem_union.mp hSV₁ with hxS | hxV₁
        · exact Finset.mem_union_right _ hxS
        · exact absurd hxQ (h1 x hxV₁)
      · exact Finset.mem_union_left _ hxV₂
  have hQ_not_both : ∀ Q ∈ T₁ ∪ T₂, ¬ (Q ⊆ V₁ ∪ S ∧ Q ⊆ V₂ ∪ S) := by
    intro Q hQ ⟨h1, h2⟩
    apply hQ_not_S Q hQ
    intro x hx
    have hx1 := h1 hx
    have hx2 := h2 hx
    rcases Finset.mem_union.mp hx1 with hxV₁ | hxS
    · rcases Finset.mem_union.mp hx2 with hxV₂ | hxS
      · exact absurd hxV₂ (Finset.disjoint_left.mp hDisjV₁₂ hxV₁)
      · exact hxS
    · exact hxS
  -- Define side-1 subsets of T₁ and T₂
  let T₁a := T₁.filter (fun Q => Q ⊆ V₁ ∪ S)
  let T₂a := T₂.filter (fun Q => Q ⊆ V₁ ∪ S)
  let E₁a := T₁a.biUnion cliqueEdges
  let E₂a := T₂a.biUnion cliqueEdges
  let L₁ := E₁a \ E₂a
  let L₂ := E₂a \ E₁a
  have hT₁a_decomp : IsKqDecomp q E₁a T₁a := by
    refine ⟨fun Q hQ => hT₁.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hne
    exact hT₁.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
  have hT₂a_decomp : IsKqDecomp q E₂a T₂a := by
    refine ⟨fun Q hQ => hT₂.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hne
    exact hT₂.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
  -- Every edge in L₁ or L₂ is contained in S!
  have hL₁_sub_S : ∀ e ∈ L₁, e ⊆ S := by
    intro e he
    obtain ⟨he1, heNot2⟩ := Finset.mem_sdiff.mp he
    rw [Finset.mem_biUnion] at he1
    rcases he1 with ⟨Q₁, hQ₁, heQ₁⟩
    have hQ₁T₁ := (Finset.mem_filter.mp hQ₁).1
    have hQ₁s1 := (Finset.mem_filter.mp hQ₁).2
    have heE : e ∈ E := by rw [← hT₁.2.1, Finset.mem_biUnion]; exact ⟨Q₁, hQ₁T₁, heQ₁⟩
    rw [← hT₂.2.1, Finset.mem_biUnion] at heE
    rcases heE with ⟨Q₂, hQ₂T₂, heQ₂⟩
    have hQ₂not1 : ¬ (Q₂ ⊆ V₁ ∪ S) := fun hs1 =>
      heNot2 (Finset.mem_biUnion.mpr ⟨Q₂, Finset.mem_filter.mpr ⟨hQ₂T₂, hs1⟩, heQ₂⟩)
    have hQ₂s2 : Q₂ ⊆ V₂ ∪ S :=
      (hQ_side Q₂ (Finset.mem_union_right _ hQ₂T₂)).resolve_left hQ₂not1
    intro x hxe
    have hx1 := hQ₁s1 ((mem_cliqueEdges_iff.mp heQ₁).1 hxe)
    have hx2 := hQ₂s2 ((mem_cliqueEdges_iff.mp heQ₂).1 hxe)
    rcases Finset.mem_union.mp hx1 with hxV₁ | hxS
    · rcases Finset.mem_union.mp hx2 with hxV₂ | hxS
      · exact absurd hxV₂ (Finset.disjoint_left.mp hDisjV₁₂ hxV₁)
      · exact hxS
    · exact hxS
  have hL₂_sub_S : ∀ e ∈ L₂, e ⊆ S := by
    intro e he
    obtain ⟨he2, heNot1⟩ := Finset.mem_sdiff.mp he
    rw [Finset.mem_biUnion] at he2
    rcases he2 with ⟨Q₂, hQ₂, heQ₂⟩
    have hQ₂T₂ := (Finset.mem_filter.mp hQ₂).1
    have hQ₂s1 := (Finset.mem_filter.mp hQ₂).2
    have heE : e ∈ E := by rw [← hT₂.2.1, Finset.mem_biUnion]; exact ⟨Q₂, hQ₂T₂, heQ₂⟩
    rw [← hT₁.2.1, Finset.mem_biUnion] at heE
    rcases heE with ⟨Q₁, hQ₁T₁, heQ₁⟩
    have hQ₁not1 : ¬ (Q₁ ⊆ V₁ ∪ S) := fun hs1 =>
      heNot1 (Finset.mem_biUnion.mpr ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁T₁, hs1⟩, heQ₁⟩)
    have hQ₁s2 : Q₁ ⊆ V₂ ∪ S :=
      (hQ_side Q₁ (Finset.mem_union_left _ hQ₁T₁)).resolve_left hQ₁not1
    intro x hxe
    have hx1 := hQ₂s1 ((mem_cliqueEdges_iff.mp heQ₂).1 hxe)
    have hx2 := hQ₁s2 ((mem_cliqueEdges_iff.mp heQ₁).1 hxe)
    rcases Finset.mem_union.mp hx1 with hxV₁ | hxS
    · rcases Finset.mem_union.mp hx2 with hxV₂ | hxS
      · exact absurd hxV₂ (Finset.disjoint_left.mp hDisjV₁₂ hxV₁)
      · exact hxS
    · exact hxS
  -- Show (L₁ ∪ L₂).Nonempty by edge-connectedness from a Side1 clique to a Side2 clique!
  obtain ⟨u₁, hu₁V₁⟩ := hV₁ne
  obtain ⟨u₂, hu₂V₂⟩ := hV₂ne
  have hu₁E : u₁ ∈ vertsOf E := hPart ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu₁V₁)
  have hu₂E : u₂ ∈ vertsOf E := hPart ▸ Finset.mem_union_right _ hu₂V₂
  obtain ⟨Q₁, hQ₁inc⟩ := Finset.card_pos.mp (incCliques_pos_of_mem_vertsOf hT₁ hu₁E)
  obtain ⟨Q₂, hQ₂inc⟩ := Finset.card_pos.mp (incCliques_pos_of_mem_vertsOf hT₁ hu₂E)
  obtain ⟨hQ₁T₁, hu₁Q₁⟩ := Finset.mem_filter.mp hQ₁inc
  obtain ⟨hQ₂T₁, hu₂Q₂⟩ := Finset.mem_filter.mp hQ₂inc
  have hQ₁_in_1 : Q₁ ⊆ V₁ ∪ S := by
    rcases hQ_side Q₁ (Finset.mem_union_left _ hQ₁T₁) with h | h
    · exact h
    · exfalso
      rcases Finset.mem_union.mp (h hu₁Q₁) with hu₁V₂ | hu₁S
      · exact Finset.disjoint_left.mp hDisjV₁₂ hu₁V₁ hu₁V₂
      · exact Finset.disjoint_left.mp hDisjSV₁ hu₁S hu₁V₁
  have hQ₂_not_1 : ¬ (Q₂ ⊆ V₁ ∪ S) := by
    intro h
    rcases Finset.mem_union.mp (h hu₂Q₂) with hu₂V₁ | hu₂S
    · exact Finset.disjoint_left.mp hDisjV₁₂ hu₂V₁ hu₂V₂
    · exact Finset.disjoint_left.mp hDisjSV₂ hu₂S hu₂V₂
  have hreach := hconn Q₁ (Finset.mem_union_left _ hQ₁T₁) Q₂ (Finset.mem_union_left _ hQ₂T₁)
  have hcross_adj : ∃ A B : Finset V, cliqueAdj T₁ T₂ A B ∧ (A ⊆ V₁ ∪ S) ∧ ¬ (B ⊆ V₁ ∪ S) := by
    have haux : ∀ {X Y}, Relation.ReflTransGen (cliqueAdj T₁ T₂) X Y →
        (X ⊆ V₁ ∪ S) → ¬ (Y ⊆ V₁ ∪ S) →
        ∃ A B, cliqueAdj T₁ T₂ A B ∧ (A ⊆ V₁ ∪ S) ∧ ¬ (B ⊆ V₁ ∪ S) := by
      intro X Y hr
      induction hr with
      | refl => intro h1 h2; exact absurd h1 h2
      | @tail Z W hrZ hadj ih =>
        intro hX hW
        by_cases hZ : Z ⊆ V₁ ∪ S
        · exact ⟨Z, W, hadj, hZ, hW⟩
        · exact ih hX hZ
    exact haux hreach hQ₁_in_1 hQ₂_not_1
  have hL_nonempty : (L₁ ∪ L₂).Nonempty := by
    rcases hcross_adj with ⟨A, B, hadj, hA1, hBnot1⟩
    obtain ⟨e, heA, heB⟩ := Finset.not_disjoint_iff.mp hadj.2.2
    have hAneB : A ≠ B := fun h => hBnot1 (h ▸ hA1)
    rcases Finset.mem_union.mp hadj.1 with hAT₁ | hAT₂ <;>
    rcases Finset.mem_union.mp hadj.2.1 with hBT₁ | hBT₂
    · exact absurd heB (Finset.disjoint_left.mp (hT₁.2.2 A hAT₁ B hBT₁ hAneB) heA)
    · refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hAT₁, hA1⟩, heA⟩
      · intro he2a
        rw [Finset.mem_biUnion] at he2a
        rcases he2a with ⟨B', hB', heB'⟩
        have hB'eq : B' = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hT₂.2.2 B' (Finset.mem_filter.mp hB').1 B hBT₂ hne) heB' heB
        exact hBnot1 (hB'eq ▸ (Finset.mem_filter.mp hB').2)
    · refine ⟨e, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hAT₂, hA1⟩, heA⟩
      · intro he1a
        rw [Finset.mem_biUnion] at he1a
        rcases he1a with ⟨B', hB', heB'⟩
        have hB'eq : B' = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hT₁.2.2 B' (Finset.mem_filter.mp hB').1 B hBT₁ hne) heB' heB
        exact hBnot1 (hB'eq ▸ (Finset.mem_filter.mp hB').2)
    · exact absurd heB (Finset.disjoint_left.mp (hT₂.2.2 A hAT₂ B hBT₂ hAneB) heA)
  -- For every v ∈ S, degOf L₁ v = degOf L₂ v!
  have hdeg_eq : ∀ v ∈ S, degOf L₁ v = degOf L₂ v := by
    intro v hv
    have hsplit1 : E₁a = (E₁a ∩ E₂a) ∪ L₁ := by
      ext e; simp only [L₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsplit2 : E₂a = (E₁a ∩ E₂a) ∪ L₂ := by
      ext e; simp only [L₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd1 : Disjoint (E₁a ∩ E₂a) L₁ := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint (E₁a ∩ E₂a) L₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have h1 : degOf E₁a v = degOf (E₁a ∩ E₂a) v + degOf L₁ v := by
      conv_lhs => rw [hsplit1]
      exact degOf_union_disjoint hd1 v
    have h2 : degOf E₂a v = degOf (E₁a ∩ E₂a) v + degOf L₂ v := by
      conv_lhs => rw [hsplit2]
      exact degOf_union_disjoint hd2 v
    rw [degOf_eq_mul_incCliques hT₁a_decomp v] at h1
    rw [degOf_eq_mul_incCliques hT₂a_decomp v] at h2
    -- Upper bound degOf L₁ v ≤ 2 and degOf L₂ v ≤ 2 (since edges lie inside S, |S| ≤ 3)
    have hle2 : ∀ (L : Finset (Finset V)), IsSimpleEdgeSet L → (∀ e ∈ L, e ⊆ S) → degOf L v ≤ 2 := by
      intro L hLs hLsub
      have hsub : L.filter (fun e => v ∈ e) ⊆ (S.erase v).image (fun u => ({v, u} : Finset V)) := by
        intro e he
        obtain ⟨heL, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hLs e heL)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hLsub _ heL (by simp)⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, hLsub _ heL (by simp)⟩,
            Finset.pair_comm v a⟩
      calc degOf L v ≤ ((S.erase v).image (fun u => ({v, u} : Finset V))).card := Finset.card_le_card hsub
        _ ≤ (S.erase v).card := Finset.card_image_le
        _ = S.card - 1 := Finset.card_erase_of_mem hv
        _ ≤ 2 := by omega
    have hL₁simple : IsSimpleEdgeSet L₁ := fun e he =>
      isSimpleEdgeSet_of_decomp hT₁a_decomp e (Finset.mem_sdiff.mp he).1
    have hL₂simple : IsSimpleEdgeSet L₂ := fun e he =>
      isSimpleEdgeSet_of_decomp hT₂a_decomp e (Finset.mem_sdiff.mp he).1
    have hbd1 : degOf L₁ v ≤ 2 := hle2 L₁ hL₁simple hL₁_sub_S
    have hbd2 : degOf L₂ v ≤ 2 := hle2 L₂ hL₂simple hL₂_sub_S
    -- Since q - 1 ≥ 3 and |deg L₁ v - deg L₂ v| ≤ 2 while (q - 1) ∣ (deg L₁ v - deg L₂ v), they are equal!
    have hdiff : ((degOf L₁ v : ℤ) - (degOf L₂ v : ℤ)) =
        ((q - 1 : ℕ) : ℤ) * (((incCliques T₁a v).card : ℤ) - ((incCliques T₂a v).card : ℤ)) := by
      have h1Z : ((q - 1 : ℕ) : ℤ) * ((incCliques T₁a v).card : ℤ) =
          (degOf (E₁a ∩ E₂a) v : ℤ) + (degOf L₁ v : ℤ) := by exact_mod_cast h1
      have h2Z : ((q - 1 : ℕ) : ℤ) * ((incCliques T₂a v).card : ℤ) =
          (degOf (E₁a ∩ E₂a) v : ℤ) + (degOf L₂ v : ℤ) := by exact_mod_cast h2
      linarith
    set d : ℤ := ((incCliques T₁a v).card : ℤ) - ((incCliques T₂a v).card : ℤ)
    have hq1Z : (3 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 3 ≤ q - 1)
    have hd0 : d = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : d ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ d := by omega
        nlinarith
    rw [hd0, mul_zero] at hdiff
    omega
  -- Now finish: two disjoint subgraphs L₁, L₂ of K_{|S|} (|S| ≤ 3) with identical degrees and L₁ ∪ L₂ ≠ ∅ is impossible!
  have hL₁simple : IsSimpleEdgeSet L₁ := fun e he =>
    isSimpleEdgeSet_of_decomp hT₁a_decomp e (Finset.mem_sdiff.mp he).1
  have hL₂simple : IsSimpleEdgeSet L₂ := fun e he =>
    isSimpleEdgeSet_of_decomp hT₂a_decomp e (Finset.mem_sdiff.mp he).1
  have hdisjL : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hL₁_verts : vertsOf L₁ ⊆ S := fun v hv => by
    rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩; exact hL₁_sub_S e he hve
  have hL₂_verts : vertsOf L₂ ⊆ S := fun v hv => by
    rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩; exact hL₂_sub_S e he hve
  have hcard_eq : L₁.card = L₂.card := by
    have h1 := handshaking_simple hL₁simple hL₁_verts
    have h2 := handshaking_simple hL₂simple hL₂_verts
    have hsum : ∑ v ∈ S, degOf L₁ v = ∑ v ∈ S, degOf L₂ v := Finset.sum_congr rfl hdeg_eq
    omega
  have hL₁ne : L₁.Nonempty := by
    rcases hL_nonempty with ⟨e, he⟩
    rcases Finset.mem_union.mp he with h1 | h2
    · exact ⟨e, h1⟩
    · exact Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr ⟨e, h2⟩)
  obtain ⟨e₁, he₁⟩ := hL₁ne
  obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hL₁simple e₁ he₁)
  have haS : a ∈ S := hL₁_sub_S {a, b} he₁ (by simp)
  have hbS : b ∈ S := hL₁_sub_S {a, b} he₁ (by simp)
  have hda2 : 0 < degOf L₂ a := by
    rw [← hdeg_eq a haS]
    exact Finset.card_pos.mpr ⟨{a, b}, Finset.mem_filter.mpr ⟨he₁, by simp⟩⟩
  obtain ⟨e₂, he₂f⟩ := Finset.card_pos.mp hda2
  obtain ⟨he₂, hae₂⟩ := Finset.mem_filter.mp he₂f
  obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (hL₂simple e₂ he₂)
  -- Extract the other endpoint c of e₂ (c ≠ a, c ≠ b, c ∈ S)
  obtain ⟨c, hcS, hca, hcb, hacL₂⟩ : ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧ ({a, c} : Finset V) ∈ L₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hae₂
    rcases hae₂ with rfl | rfl
    · refine ⟨y, hL₂_sub_S _ he₂ (by simp), hxy.symm, ?_, he₂⟩
      intro h; subst h; exact Finset.disjoint_left.mp hdisjL he₁ he₂
    · refine ⟨x, hL₂_sub_S _ he₂ (by simp), hxy, ?_, by rwa [Finset.pair_comm]⟩
      intro h; subst h; exact Finset.disjoint_left.mp hdisjL he₁ (by rwa [Finset.pair_comm])
  -- Since a, b, c ∈ S are pairwise distinct and |S| ≤ 3, S = {a, b, c}!
  have hS_eq : S = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · have h3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
        simp [hab, hca.symm]
      omega
  -- Now b has positive degree in L₁, hence in L₂, so {b, c} ∈ L₂!
  have hdb2 : 0 < degOf L₂ b := by
    rw [← hdeg_eq b hbS]
    exact Finset.card_pos.mpr ⟨{a, b}, Finset.mem_filter.mpr ⟨he₁, by simp⟩⟩
  obtain ⟨e₂', he₂'f⟩ := Finset.card_pos.mp hdb2
  obtain ⟨he₂', hbe₂'⟩ := Finset.mem_filter.mp he₂'f
  obtain ⟨u, w, huw, rfl⟩ := edge_eq_pair (hL₂simple e₂' he₂')
  have hbcL₂ : ({b, c} : Finset V) ∈ L₂ := by
    have hother : ∃ d ∈ S, d ≠ b ∧ ({b, d} : Finset V) ∈ L₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbe₂'
      rcases hbe₂' with rfl | rfl
      · exact ⟨w, hL₂_sub_S _ he₂' (by simp), huw.symm, he₂'⟩
      · exact ⟨u, hL₂_sub_S _ he₂' (by simp), huw, by rwa [Finset.pair_comm]⟩
    rcases hother with ⟨d, hdS, hdb, hbdL₂⟩
    rw [hS_eq] at hdS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdS
    rcases hdS with rfl | rfl | rfl
    · exfalso; exact Finset.disjoint_left.mp hdisjL he₁ (by rwa [Finset.pair_comm])
    · exact absurd rfl hdb
    · exact hbdL₂
  -- Thus degOf L₂ c ≥ 2 (both {a, c} and {b, c} are in L₂), so degOf L₁ c ≥ 2!
  have hdc1 : 2 ≤ degOf L₁ c := by
    rw [hdeg_eq c hcS]
    have hsub : ({({a, c} : Finset V), {b, c}} : Finset (Finset V)) ⊆ L₂.filter (fun e => c ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hacL₂, by simp⟩
      · exact Finset.mem_filter.mpr ⟨hbcL₂, by simp⟩
    have hne_ac_bc : ({a, c} : Finset V) ≠ {b, c} := by
      intro heq
      have : a ∈ ({b, c} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hab rfl
      · exact hca rfl
    calc 2 = ({({a, c} : Finset V), {b, c}} : Finset (Finset V)).card := (Finset.card_pair hne_ac_bc).symm
      _ ≤ degOf L₂ c := Finset.card_le_card hsub
  -- Any edge of L₁ containing c must be {a, c} or {b, c}, both of which lie in L₂! Contradiction!
  obtain ⟨e₃, he₃f⟩ := Finset.card_pos.mp (by omega : 0 < degOf L₁ c)
  obtain ⟨he₃, hce₃⟩ := Finset.mem_filter.mp he₃f
  obtain ⟨u', w', huw', rfl⟩ := edge_eq_pair (hL₁simple e₃ he₃)
  have hother3 : ∃ d ∈ S, d ≠ c ∧ ({d, c} : Finset V) ∈ L₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hce₃
    rcases hce₃ with rfl | rfl
    · exact ⟨w', hL₁_sub_S _ he₃ (by simp), huw'.symm, by rwa [Finset.pair_comm]⟩
    · exact ⟨u', hL₁_sub_S _ he₃ (by simp), huw', he₃⟩
  rcases hother3 with ⟨d, hdS, hdc, hdcL₁⟩
  rw [hS_eq] at hdS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdS
  rcases hdS with rfl | rfl | rfl
  · exact Finset.disjoint_left.mp hdisjL hdcL₁ hacL₂
  · exact Finset.disjoint_left.mp hdisjL hdcL₁ hbcL₂
  · exact hdc rfl

end FourConnectivity

section SplitGrid2

/-- Vertex type of the explicit 2-node Split-Grid minimal trade for `q ≥ 4`:
- `Sum.inl (node, color)` are the 4 apices: `(0,0)=a₀, (0,1)=b₀, (1,0)=a₁, (1,1)=b₁`.
- `Sum.inr (side, cell)` are the internal grid vertices for `side ∈ Fin 2` and `cell ≠ (0, 0)`. -/
abbrev SplitCell (q : ℕ) := {p : Fin (q - 1) × Fin (q - 1) // p.1.1 ≠ 0 ∨ p.2.1 ≠ 0}
abbrev SplitVert (q : ℕ) := (Fin 2 × Fin 2) ⊕ (Fin 2 × SplitCell q)

def splitRow (q : ℕ) (side : Fin 2) (i : Fin (q - 1)) : Finset (SplitVert q) :=
  (Finset.univ : Finset (Fin (q - 1))).image fun j =>
    if h : i.1 ≠ 0 ∨ j.1 ≠ 0 then
      Sum.inr (side, ⟨(i, j), h⟩)
    else
      Sum.inl (1 - side, 0)

def splitCol (q : ℕ) (side : Fin 2) (j : Fin (q - 1)) : Finset (SplitVert q) :=
  (Finset.univ : Finset (Fin (q - 1))).image fun i =>
    if h : i.1 ≠ 0 ∨ j.1 ≠ 0 then
      Sum.inr (side, ⟨(i, j), h⟩)
    else
      Sum.inl (1 - side, 1)

def splitGrid2T1 (q : ℕ) : Finset (Finset (SplitVert q)) :=
  -- Side 0 (color 0): {a₀} ∪ row_i, {b₀} ∪ col_j
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, 0)) (splitRow q 0 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, 1)) (splitCol q 0 j)) ∪
  -- Side 1 (color 1): {b₁} ∪ row_i, {a₁} ∪ col_j
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, 1)) (splitRow q 1 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, 0)) (splitCol q 1 j))

def splitGrid2T2 (q : ℕ) : Finset (Finset (SplitVert q)) :=
  -- Side 0 (swapped): {b₀} ∪ row_i, {a₀} ∪ col_j
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, 1)) (splitRow q 0 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, 0)) (splitCol q 0 j)) ∪
  -- Side 1 (swapped): {a₁} ∪ row_i, {b₁} ∪ col_j
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, 0)) (splitRow q 1 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, 1)) (splitCol q 1 j))

/-- **Explicit 2-Node Split-Grid Minimal Closed $K_q$-Trade (All $q \ge 4$):**
For every `q ≥ 4`, `(splitGrid2T1 q, splitGrid2T2 q)` is a simple, edge-connected (minimal)
closed `K_q`-trade on `2 * (q - 1)^2 + 2` vertices and `2 * q * (q - 1)^2` edges (`e - qv = -2q`),
with an explicit `4`-vertex separator `S` (the four apices) splitting `vertsOf E \ S` into
two nonempty disjoint sets `V₁, V₂` with zero edges between them (proving sharpness `κ(G) = 4`). -/
theorem splitGrid2_properties {q : ℕ} (hq : 4 ≤ q) :
    ∃ E : Finset (Finset (SplitVert q)),
      IsClosedKqTrade q (splitGrid2T1 q) (splitGrid2T2 q) ∧
      IsKqDecomp q E (splitGrid2T1 q) ∧
      IsEdgeConnected (splitGrid2T1 q) (splitGrid2T2 q) ∧
      (vertsOf E).card = 2 * (q - 1) ^ 2 + 2 ∧
      E.card = 2 * q * (q - 1) ^ 2 ∧
      ∃ S V₁ V₂ : Finset (SplitVert q),
        S.card = 4 ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
        Disjoint S V₁ ∧ Disjoint S V₂ ∧ Disjoint V₁ V₂ ∧
        vertsOf E = S ∪ V₁ ∪ V₂ ∧
        (∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e)) := by
  have hm_ge3 : 3 ≤ q - 1 := by omega
  let i0 : Fin (q - 1) := ⟨0, by omega⟩
  let i1 : Fin (q - 1) := ⟨1, by omega⟩
  let i2 : Fin (q - 1) := ⟨2, by omega⟩
  have h1s : ∀ s : Fin 2, 1 - s ≠ s := by intro s; fin_cases s <;> decide
  have h1s_invol : ∀ s : Fin 2, 1 - (1 - s) = s := by intro s; fin_cases s <;> decide
  -- Cardinality of splitRow and splitCol is q - 1
  have hrow_card : ∀ s i, (splitRow q s i).card = q - 1 := by
    intro s i
    rw [splitRow, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro j₁ j₂ h
    dsimp only at h
    by_cases h1 : i.1 ≠ 0 ∨ j₁.1 ≠ 0 <;> by_cases h2 : i.1 ≠ 0 ∨ j₂.1 ≠ 0
    · simp only [h1, h2, ↓reduceDIte] at h
      exact (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).2
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · push Not at h1 h2; apply Fin.ext; omega
  have hcol_card : ∀ s j, (splitCol q s j).card = q - 1 := by
    intro s j
    rw [splitCol, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i₁ i₂ h
    dsimp only at h
    by_cases h1 : i₁.1 ≠ 0 ∨ j.1 ≠ 0 <;> by_cases h2 : i₂.1 ≠ 0 ∨ j.1 ≠ 0
    · simp only [h1, h2, ↓reduceDIte] at h
      exact (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).1
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · push Not at h1 h2; apply Fin.ext; omega
  have hapex_not_row : ∀ s c i, Sum.inl (s, c) ∉ splitRow q s i := by
    intro s c i h
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
    by_cases h1 : i.1 ≠ 0 ∨ j.1 ≠ 0
    · simp only [h1, ↓reduceDIte] at hj; cases hj
    · simp only [h1, ↓reduceDIte] at hj; exact h1s s (Prod.mk.inj (Sum.inl.inj hj)).1
  have hapex_not_col : ∀ s c j, Sum.inl (s, c) ∉ splitCol q s j := by
    intro s c j h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    by_cases h1 : i.1 ≠ 0 ∨ j.1 ≠ 0
    · simp only [h1, ↓reduceDIte] at hi; cases hi
    · simp only [h1, ↓reduceDIte] at hi; exact h1s s (Prod.mk.inj (Sum.inl.inj hi)).1
  -- All cliques in T1 and T2 have size q
  have hcard_row : ∀ s c i, (insert (Sum.inl (s, c)) (splitRow q s i)).card = q := by
    intro s c i; rw [Finset.card_insert_of_notMem (hapex_not_row s c i), hrow_card]; omega
  have hcard_col : ∀ s c j, (insert (Sum.inl (s, c)) (splitCol q s j)).card = q := by
    intro s c j; rw [Finset.card_insert_of_notMem (hapex_not_col s c j), hcol_card]; omega
  -- Helper: classify elements of splitRow and splitCol
  have hmem_row : ∀ s i x, x ∈ splitRow q s i ↔
      (∃ j : Fin (q - 1), ∃ h : i.1 ≠ 0 ∨ j.1 ≠ 0, x = Sum.inr (s, ⟨(i, j), h⟩)) ∨
      (i.1 = 0 ∧ x = Sum.inl (1 - s, 0)) := by
    intro s i x
    simp only [splitRow, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases h : i.1 ≠ 0 ∨ j.1 ≠ 0
      · left; exact ⟨j, h, by simp only [h, ↓reduceDIte]⟩
      · right
        have hi0 : i.1 = 0 := by push Not at h; exact h.1
        exact ⟨hi0, by simp only [h, ↓reduceDIte]⟩
    · rintro (⟨j, h, rfl⟩ | ⟨hi0, rfl⟩)
      · exact ⟨j, by simp only [h, ↓reduceDIte]⟩
      · refine ⟨i0, ?_⟩
        have hn : ¬ (i.1 ≠ 0 ∨ i0.1 ≠ 0) := by simp [hi0, i0]
        simp only [hn, ↓reduceDIte]
  have hmem_col : ∀ s j x, x ∈ splitCol q s j ↔
      (∃ i : Fin (q - 1), ∃ h : i.1 ≠ 0 ∨ j.1 ≠ 0, x = Sum.inr (s, ⟨(i, j), h⟩)) ∨
      (j.1 = 0 ∧ x = Sum.inl (1 - s, 1)) := by
    intro s j x
    simp only [splitCol, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i.1 ≠ 0 ∨ j.1 ≠ 0
      · left; exact ⟨i, h, by simp only [h, ↓reduceDIte]⟩
      · right
        have hj0 : j.1 = 0 := by push Not at h; exact h.2
        exact ⟨hj0, by simp only [h, ↓reduceDIte]⟩
    · rintro (⟨i, h, rfl⟩ | ⟨hj0, rfl⟩)
      · exact ⟨i, by simp only [h, ↓reduceDIte]⟩
      · refine ⟨i0, ?_⟩
        have hn : ¬ (i0.1 ≠ 0 ∨ j.1 ≠ 0) := by simp [hj0, i0]
        simp only [hn, ↓reduceDIte]
  -- Helper: check clique-edge disjointness from |A ∩ B| ≤ 1
  have hdisj_of_inter : ∀ A B : Finset (SplitVert q), (A ∩ B).card ≤ 1 →
      Disjoint (cliqueEdges A) (cliqueEdges B) := by
    intro A B hle
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨hsubA, hcard⟩ := mem_cliqueEdges_iff.mp heA
    obtain ⟨hsubB, _⟩ := mem_cliqueEdges_iff.mp heB
    have := Finset.card_le_card (Finset.subset_inter hsubA hsubB)
    omega
  -- Helper: check pairwise intersection ≤ 1 for a family with colors (c0, c1) on side 0 and (d0, d1) on side 1
  -- Specifically: for T1: side 0 has (0, 1) and side 1 has (1, 0).
  -- For T2: side 0 has (1, 0) and side 1 has (0, 1).
  have hdecomp_gen : ∀ (c0 : Fin 2),
      let c1 := 1 - c0
      let T :=
        (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, c0)) (splitRow q 0 i)) ∪
        (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, c1)) (splitCol q 0 j)) ∪
        (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, c1)) (splitRow q 1 i)) ∪
        (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, c0)) (splitCol q 1 j))
      IsKqDecomp q (T.biUnion cliqueEdges) T ∧ T.card = 4 * (q - 1) := by
    intro c0 c1 T
    have hc01 : c0 ≠ c1 := by fin_cases c0 <;> decide
    -- Helper: two same-side rows intersect only at their apex
    have hrr_same : ∀ s c (i₁ i₂ : Fin (q - 1)), i₁ ≠ i₂ →
        (insert (Sum.inl (s, c)) (splitRow q s i₁) ∩ insert (Sum.inl (s, c)) (splitRow q s i₂)).card ≤ 1 := by
      intro s c i₁ i₂ hne
      have hsub : insert (Sum.inl (s, c)) (splitRow q s i₁) ∩ insert (Sum.inl (s, c)) (splitRow q s i₂) ⊆
          {Sum.inl (s, c)} := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hx
        rw [Finset.mem_singleton]
        rcases hx.1 with rfl | h1
        · rfl
        · rcases hx.2 with rfl | h2
          · rfl
          · exfalso
            rw [hmem_row] at h1 h2
            rcases h1 with ⟨j₁, _, rfl⟩ | ⟨hi₁0, rfl⟩ <;> rcases h2 with ⟨j₂, _, h⟩ | ⟨hi₂0, h⟩
            · exact hne (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).1
            · cases h
            · cases h
            · exact hne (Fin.ext (hi₁0.trans hi₂0.symm))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcc_same : ∀ s c (j₁ j₂ : Fin (q - 1)), j₁ ≠ j₂ →
        (insert (Sum.inl (s, c)) (splitCol q s j₁) ∩ insert (Sum.inl (s, c)) (splitCol q s j₂)).card ≤ 1 := by
      intro s c j₁ j₂ hne
      have hsub : insert (Sum.inl (s, c)) (splitCol q s j₁) ∩ insert (Sum.inl (s, c)) (splitCol q s j₂) ⊆
          {Sum.inl (s, c)} := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hx
        rw [Finset.mem_singleton]
        rcases hx.1 with rfl | h1
        · rfl
        · rcases hx.2 with rfl | h2
          · rfl
          · exfalso
            rw [hmem_col] at h1 h2
            rcases h1 with ⟨i₁, _, rfl⟩ | ⟨hj₁0, rfl⟩ <;> rcases h2 with ⟨i₂, _, h⟩ | ⟨hj₂0, h⟩
            · exact hne (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).2
            · cases h
            · cases h
            · exact hne (Fin.ext (hj₁0.trans hj₂0.symm))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hrc_same : ∀ s ca cb (i j : Fin (q - 1)), ca ≠ cb →
        (insert (Sum.inl (s, ca)) (splitRow q s i) ∩ insert (Sum.inl (s, cb)) (splitCol q s j)).card ≤ 1 := by
      intro s ca cb i j hcab
      by_cases h : i.1 ≠ 0 ∨ j.1 ≠ 0
      · have hsub : insert (Sum.inl (s, ca)) (splitRow q s i) ∩ insert (Sum.inl (s, cb)) (splitCol q s j) ⊆
            {Sum.inr (s, ⟨(i, j), h⟩)} := by
          intro x hx
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hx
          rw [Finset.mem_singleton]
          rcases hx.1 with rfl | h1
          · rcases hx.2 with h2 | h2
            · exact absurd (Prod.mk.inj (Sum.inl.inj h2)).2 hcab
            · exact absurd h2 (hapex_not_col s ca j)
          · rcases hx.2 with h2 | h2
            · exact absurd (h2 ▸ h1) (hapex_not_row s cb i)
            · rw [hmem_row] at h1; rw [hmem_col] at h2
              rcases h1 with ⟨j', h', rfl⟩ | ⟨hi0, rfl⟩ <;> rcases h2 with ⟨i', h'', heq⟩ | ⟨hj0, heq⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj heq)).2)
                rfl
              · cases heq
              · cases heq
              · exact absurd (Prod.mk.inj (Sum.inl.inj heq)).2 (by decide)
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : insert (Sum.inl (s, ca)) (splitRow q s i) ∩ insert (Sum.inl (s, cb)) (splitCol q s j) = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | h1) (h2 | h2)
          · exact hcab (Prod.mk.inj (Sum.inl.inj h2)).2
          · exact hapex_not_col s ca j h2
          · exact hapex_not_row s cb i (h2 ▸ h1)
          · rw [hmem_row] at h1; rw [hmem_col] at h2
            rcases h1 with ⟨j', h', rfl⟩ | ⟨hi0, rfl⟩ <;> rcases h2 with ⟨i', h'', heq⟩ | ⟨hj0, heq⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj heq)).2)
              exact h h'
            · cases heq
            · cases heq
            · exact absurd (Prod.mk.inj (Sum.inl.inj heq)).2 (by decide)
        rw [hsub]; simp
    -- Cross-side intersections: can only share apices in Fin 2 × Fin 2!
    -- Notice: side 0 row i has apices ⊆ {(0, c0), (1, 0)}; side 1 row i' has apices ⊆ {(1, c1), (0, 0)}.
    -- side 0 col j has apices ⊆ {(0, c1), (1, 1)}; side 1 col j' has apices ⊆ {(1, c0), (0, 1)}.
    -- Wait: check ALL 4 cross-side pairs when c0 ∈ {0, 1} (c1 = 1 - c0):
    -- (0-row, 1-row): {(0,c0),(1,0)} ∩ {(1,c1),(0,0)}: if c0=0 then c1=1 so intersection ⊆ {(0,0)} (size ≤ 1)!
    --   if c0=1 then c1=0 so intersection ⊆ {(1,0)} (size ≤ 1)!
    -- (0-row, 1-col): {(0,c0),(1,0)} ∩ {(1,c0),(0,1)}: if c0=0 then ⊆ {(1,0)}; if c0=1 then ⊆ {(0,1)}! (size ≤ 1!)
    -- (0-col, 1-row): {(0,c1),(1,1)} ∩ {(1,c1),(0,0)}: if c0=0 (c1=1) then ⊆ {(1,1)}; if c0=1 (c1=0) then ⊆ {(0,0)}! (size ≤ 1!)
    -- (0-col, 1-col): {(0,c1),(1,1)} ∩ {(1,c0),(0,1)}: if c0=0 (c1=1) then ⊆ {(0,1)}; if c0=1 (c1=0) then ⊆ {(1,1)}! (size ≤ 1!)
    -- EVERY SINGLE CROSS-SIDE PAIR HAS INTERSECTION SIZE ≤ 1!!
    have hcross_sub : ∀ (A B : Finset (SplitVert q)) (sA sB : Fin 2) (pA pB : Finset (Fin 2 × Fin 2)),
        sA ≠ sB →
        (∀ x ∈ A, (∃ a ∈ pA, x = Sum.inl a) ∨ ∃ c, x = Sum.inr (sA, c)) →
        (∀ x ∈ B, (∃ b ∈ pB, x = Sum.inl b) ∨ ∃ c, x = Sum.inr (sB, c)) →
        (pA ∩ pB).card ≤ 1 →
        (A ∩ B).card ≤ 1 := by
      intro A B sA sB pA pB hsAB hA hB hpcard
      have hsub : A ∩ B ⊆ (pA ∩ pB).image Sum.inl := by
        intro x hx
        rw [Finset.mem_inter] at hx
        rcases hA x hx.1 with ⟨a, ha, rfl⟩ | ⟨cA, rfl⟩ <;>
        rcases hB _ hx.2 with ⟨b, hb, heq⟩ | ⟨cB, heq⟩
        · have hab : a = b := Sum.inl.inj heq
          exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩, rfl⟩
        · cases heq
        · cases heq
        · exact absurd (Prod.mk.inj (Sum.inr.inj heq)).1 hsAB
      calc (A ∩ B).card ≤ ((pA ∩ pB).image Sum.inl).card := Finset.card_le_card hsub
        _ ≤ (pA ∩ pB).card := Finset.card_image_le
        _ ≤ 1 := hpcard
    have hrow_shape : ∀ s c i, ∀ x ∈ insert (Sum.inl (s, c)) (splitRow q s i),
        (∃ a ∈ ({(s, c), (1 - s, 0)} : Finset (Fin 2 × Fin 2)), x = Sum.inl a) ∨
        ∃ cell, x = Sum.inr (s, cell) := by
      intro s c i x hx
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · left; exact ⟨(s, c), by simp, rfl⟩
      · rw [hmem_row] at hxR
        rcases hxR with ⟨j, h, rfl⟩ | ⟨_, rfl⟩
        · right; exact ⟨⟨(i, j), h⟩, rfl⟩
        · left; exact ⟨(1 - s, 0), by simp, rfl⟩
    have hcol_shape : ∀ s c j, ∀ x ∈ insert (Sum.inl (s, c)) (splitCol q s j),
        (∃ a ∈ ({(s, c), (1 - s, 1)} : Finset (Fin 2 × Fin 2)), x = Sum.inl a) ∨
        ∃ cell, x = Sum.inr (s, cell) := by
      intro s c j x hx
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · left; exact ⟨(s, c), by simp, rfl⟩
      · rw [hmem_col] at hxC
        rcases hxC with ⟨i, h, rfl⟩ | ⟨_, rfl⟩
        · right; exact ⟨⟨(i, j), h⟩, rfl⟩
        · left; exact ⟨(1 - s, 1), by simp, rfl⟩
    -- Prove IsKqDecomp
    refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
    · intro Q hQ
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hQ
      rcases hQ with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exact hcard_row 0 c0 i
      · exact hcard_col 0 c1 j
      · exact hcard_row 1 c1 i
      · exact hcard_col 1 c0 j
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      apply hdisj_of_inter
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hQ₁ hQ₂
      rcases hQ₁ with ((⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) | ⟨i₁, rfl⟩) | ⟨j₁, rfl⟩ <;>
      rcases hQ₂ with ((⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) | ⟨i₂, rfl⟩) | ⟨j₂, rfl⟩
      · exact hrr_same 0 c0 i₁ i₂ (fun h => hne (by rw [h]))
      · exact hrc_same 0 c0 c1 i₁ j₂ hc01
      · exact hcross_sub _ _ 0 1 _ _ (by decide) (hrow_shape 0 c0 i₁) (hrow_shape 1 c1 i₂)
          (by fin_cases c0 <;> decide)
      · exact hcross_sub _ _ 0 1 _ _ (by decide) (hrow_shape 0 c0 i₁) (hcol_shape 1 c0 j₂)
          (by fin_cases c0 <;> decide)
      · rw [Finset.inter_comm]; exact hrc_same 0 c0 c1 i₂ j₁ hc01
      · exact hcc_same 0 c1 j₁ j₂ (fun h => hne (by rw [h]))
      · exact hcross_sub _ _ 0 1 _ _ (by decide) (hcol_shape 0 c1 j₁) (hrow_shape 1 c1 i₂)
          (by fin_cases c0 <;> decide)
      · exact hcross_sub _ _ 0 1 _ _ (by decide) (hcol_shape 0 c1 j₁) (hcol_shape 1 c0 j₂)
          (by fin_cases c0 <;> decide)
      · exact hcross_sub _ _ 1 0 _ _ (by decide) (hrow_shape 1 c1 i₁) (hrow_shape 0 c0 i₂)
          (by fin_cases c0 <;> decide)
      · exact hcross_sub _ _ 1 0 _ _ (by decide) (hrow_shape 1 c1 i₁) (hcol_shape 0 c1 j₂)
          (by fin_cases c0 <;> decide)
      · exact hrr_same 1 c1 i₁ i₂ (fun h => hne (by rw [h]))
      · exact hrc_same 1 c1 c0 i₁ j₂ hc01.symm
      · exact hcross_sub _ _ 1 0 _ _ (by decide) (hcol_shape 1 c0 j₁) (hrow_shape 0 c0 i₂)
          (by fin_cases c0 <;> decide)
      · exact hcross_sub _ _ 1 0 _ _ (by decide) (hcol_shape 1 c0 j₁) (hcol_shape 0 c1 j₂)
          (by fin_cases c0 <;> decide)
      · rw [Finset.inter_comm]; exact hrc_same 1 c1 c0 i₂ j₁ hc01.symm
      · exact hcc_same 1 c0 j₁ j₂ (fun h => hne (by rw [h]))
    · -- T.card = 4 * (q - 1): all 4 sets are pairwise disjoint and each has size q - 1!
      have hhas_cell_row : ∀ s c i, ∃ j : Fin (q - 1), ∃ h : i.1 ≠ 0 ∨ j.1 ≠ 0,
          Sum.inr (s, ⟨(i, j), h⟩) ∈ insert (Sum.inl (s, c)) (splitRow q s i) := fun s c i =>
        ⟨i1, Or.inr (by simp [i1]), Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨i1, Or.inr (by simp [i1]), rfl⟩))⟩
      have hhas_cell_col : ∀ s c j, ∃ i : Fin (q - 1), ∃ h : i.1 ≠ 0 ∨ j.1 ≠ 0,
          Sum.inr (s, ⟨(i, j), h⟩) ∈ insert (Sum.inl (s, c)) (splitCol q s j) := fun s c j =>
        ⟨i1, Or.inl (by simp [i1]), Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i1, Or.inl (by simp [i1]), rfl⟩))⟩
      have hinj_row : ∀ s c, Function.Injective (fun i : Fin (q - 1) => insert (Sum.inl (s, c)) (splitRow q s i)) := by
        intro s c i₁ i₂ heq
        dsimp only at heq
        obtain ⟨j, h, hmem⟩ := hhas_cell_row s c i₁
        rw [heq] at hmem
        rcases Finset.mem_insert.mp hmem with h' | h'
        · cases h'
        · rw [hmem_row] at h'
          rcases h' with ⟨j', _, h''⟩ | ⟨_, h''⟩
          · exact (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h'')).2)).1
          · cases h''
      have hinj_col : ∀ s c, Function.Injective (fun j : Fin (q - 1) => insert (Sum.inl (s, c)) (splitCol q s j)) := by
        intro s c j₁ j₂ heq
        dsimp only at heq
        obtain ⟨i, h, hmem⟩ := hhas_cell_col s c j₁
        rw [heq] at hmem
        rcases Finset.mem_insert.mp hmem with h' | h'
        · cases h'
        · rw [hmem_col] at h'
          rcases h' with ⟨i', _, h''⟩ | ⟨_, h''⟩
          · exact (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h'')).2)).2
          · cases h''
      have hne_rc : ∀ s ca cb i j, ca ≠ cb →
          insert (Sum.inl (s, ca)) (splitRow q s i) ≠ insert (Sum.inl (s, cb)) (splitCol q s j) := by
        intro s ca cb i j hcab heq
        have : Sum.inl (s, ca) ∈ insert (Sum.inl (s, cb)) (splitCol q s j) := heq ▸ by simp
        rcases Finset.mem_insert.mp this with h | h
        · exact hcab (Prod.mk.inj (Sum.inl.inj h)).2
        · exact hapex_not_col s ca j h
      have hne_side : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ A B : Finset (SplitVert q),
          (∃ cell, Sum.inr (s₁, cell) ∈ A) → (∀ cell, Sum.inr (s₁, cell) ∉ B) → A ≠ B := by
        intro _ _ _ A B ⟨c, hc⟩ hB heq; exact hB c (heq ▸ hc)
      have hnot_other_row : ∀ s₁ s₂ c i, s₁ ≠ s₂ → ∀ cell, Sum.inr (s₁, cell) ∉ insert (Sum.inl (s₂, c)) (splitRow q s₂ i) := by
        intro s₁ s₂ c i hne cell hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · cases h
        · rw [hmem_row] at h
          rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
          · exact hne (Prod.mk.inj (Sum.inr.inj h')).1
          · cases h'
      have hnot_other_col : ∀ s₁ s₂ c j, s₁ ≠ s₂ → ∀ cell, Sum.inr (s₁, cell) ∉ insert (Sum.inl (s₂, c)) (splitCol q s₂ j) := by
        intro s₁ s₂ c j hne cell hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · cases h
        · rw [hmem_col] at h
          rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
          · exact hne (Prod.mk.inj (Sum.inr.inj h')).1
          · cases h'
      set A0 := (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, c0)) (splitRow q 0 i))
      set B0 := (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, c1)) (splitCol q 0 j))
      set A1 := (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, c1)) (splitRow q 1 i))
      set B1 := (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, c0)) (splitCol q 1 j))
      have hd1 : Disjoint A0 B0 := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
        exact hne_rc 0 c0 c1 i j hc01 heq.symm
      have hd2 : Disjoint (A0 ∪ B0) A1 := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_image.mp h2 with ⟨i', _, rfl⟩
        rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨k, _, heq⟩
        · obtain ⟨j, hj, hmem⟩ := hhas_cell_row 0 c0 k
          exact hnot_other_row 0 1 c1 i' (by decide) _ (heq ▸ hmem)
        · obtain ⟨i, hi, hmem⟩ := hhas_cell_col 0 c1 k
          exact hnot_other_row 0 1 c1 i' (by decide) _ (heq ▸ hmem)
      have hd3 : Disjoint (A0 ∪ B0 ∪ A1) B1 := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_image.mp h2 with ⟨j', _, rfl⟩
        rcases Finset.mem_union.mp h1 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h | h <;> rcases Finset.mem_image.mp h with ⟨k, _, heq⟩
          · obtain ⟨j, hj, hmem⟩ := hhas_cell_row 0 c0 k
            exact hnot_other_col 0 1 c0 j' (by decide) _ (heq ▸ hmem)
          · obtain ⟨i, hi, hmem⟩ := hhas_cell_col 0 c1 k
            exact hnot_other_col 0 1 c0 j' (by decide) _ (heq ▸ hmem)
        · rcases Finset.mem_image.mp h3 with ⟨i', _, heq⟩
          exact hne_rc 1 c1 c0 i' j' hc01.symm heq
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ (hinj_row 0 c0),
        Finset.card_image_of_injective _ (hinj_col 0 c1),
        Finset.card_image_of_injective _ (hinj_row 1 c1),
        Finset.card_image_of_injective _ (hinj_col 1 c0),
        Finset.card_univ, Fintype.card_fin]
      ring
  obtain ⟨hD1, hT1card⟩ := hdecomp_gen 0
  obtain ⟨hD2, _⟩ := hdecomp_gen 1
  -- Show T1 and T2 cover the EXACT SAME edge set E!
  -- Every edge inside a side-s row or col is either:
  --  (a) within splitRow/splitCol (stays in same row/col with opposite apex!),
  --  (b) apex (s, c) to internal cell (s, (i, j)) (moves from row i to col j or vice versa!),
  --  (c) apex (s, c) to cross-apex (1 - s, 0 or 1): forms the C_4 {(0,0)(1,0), (0,1)(1,1), (0,0)(1,1), (0,1)(1,0)}!
  have hEeq : (splitGrid2T1 q).biUnion cliqueEdges = (splitGrid2T2 q).biUnion cliqueEdges := by
    -- Helper: any edge of T(c0) is an edge of T(1 - c0)!
    have hsub : ∀ (c0 : Fin 2),
        let c1 := 1 - c0
        let T (a b : Fin 2) :=
          (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, a)) (splitRow q 0 i)) ∪
          (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, b)) (splitCol q 0 j)) ∪
          (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, b)) (splitRow q 1 i)) ∪
          (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, a)) (splitCol q 1 j))
        (T c0 c1).biUnion cliqueEdges ⊆ (T c1 c0).biUnion cliqueEdges := by
      intro c0 c1 T e he
      rw [Finset.mem_biUnion] at he ⊢
      rcases he with ⟨Q, hQT, heQ⟩
      obtain ⟨hsubQ, hcard⟩ := mem_cliqueEdges_iff.mp heQ
      obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard
      have huQ : u ∈ Q := hsubQ (by simp)
      have hvQ : v ∈ Q := hsubQ (by simp)
      -- Helper to close row/col membership goals cleanly
      have hcase_row : ∀ (s : Fin 2) (ca cb : Fin 2) (i : Fin (q - 1)),
          (insert (Sum.inl (s, cb)) (splitRow q s i) ∈ T c1 c0) →
          (∀ j, insert (Sum.inl (s, ca)) (splitCol q s j) ∈ T c1 c0) →
          u ∈ insert (Sum.inl (s, ca)) (splitRow q s i) →
          v ∈ insert (Sum.inl (s, ca)) (splitRow q s i) →
          (u = Sum.inl (s, ca) → v = Sum.inl (1 - s, 0) →
            ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q') →
          (v = Sum.inl (s, ca) → u = Sum.inl (1 - s, 0) →
            ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q') →
          ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q' := by
        intro s ca cb i hRmem hCmem hu hv hcross1 hcross2
        rcases Finset.mem_insert.mp hu with rfl | huR <;> rcases Finset.mem_insert.mp hv with h | hvR
        · exact absurd h.symm huv
        · rw [hmem_row] at hvR
          rcases hvR with ⟨j, hj, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨insert (Sum.inl (s, ca)) (splitCol q s j), hCmem j,
              pair_mem_cliqueEdges_iff.mpr ⟨by simp,
                Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i, hj, rfl⟩)), huv⟩⟩
          · exact hcross1 rfl rfl
        · subst h
          rw [hmem_row] at huR
          rcases huR with ⟨j, hj, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨insert (Sum.inl (s, ca)) (splitCol q s j), hCmem j,
              pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i, hj, rfl⟩)),
                by simp, huv⟩⟩
          · exact hcross2 rfl rfl
        · exact ⟨insert (Sum.inl (s, cb)) (splitRow q s i), hRmem,
            pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem huR, Finset.mem_insert_of_mem hvR, huv⟩⟩
      have hcase_col : ∀ (s : Fin 2) (ca cb : Fin 2) (j : Fin (q - 1)),
          (insert (Sum.inl (s, cb)) (splitCol q s j) ∈ T c1 c0) →
          (∀ i, insert (Sum.inl (s, ca)) (splitRow q s i) ∈ T c1 c0) →
          u ∈ insert (Sum.inl (s, ca)) (splitCol q s j) →
          v ∈ insert (Sum.inl (s, ca)) (splitCol q s j) →
          (u = Sum.inl (s, ca) → v = Sum.inl (1 - s, 1) →
            ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q') →
          (v = Sum.inl (s, ca) → u = Sum.inl (1 - s, 1) →
            ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q') →
          ∃ Q' ∈ T c1 c0, ({u, v} : Finset (SplitVert q)) ∈ cliqueEdges Q' := by
        intro s ca cb j hCmem hRmem hu hv hcross1 hcross2
        rcases Finset.mem_insert.mp hu with rfl | huC <;> rcases Finset.mem_insert.mp hv with h | hvC
        · exact absurd h.symm huv
        · rw [hmem_col] at hvC
          rcases hvC with ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨insert (Sum.inl (s, ca)) (splitRow q s i), hRmem i,
              pair_mem_cliqueEdges_iff.mpr ⟨by simp,
                Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨j, hi, rfl⟩)), huv⟩⟩
          · exact hcross1 rfl rfl
        · subst h
          rw [hmem_col] at huC
          rcases huC with ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨insert (Sum.inl (s, ca)) (splitRow q s i), hRmem i,
              pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨j, hi, rfl⟩)),
                by simp, huv⟩⟩
          · exact hcross2 rfl rfl
        · exact ⟨insert (Sum.inl (s, cb)) (splitCol q s j), hCmem,
            pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_of_mem hvC, huv⟩⟩
      -- Helper for the 4 C_4 apex edges: every {(0, a), (1, b)} lies in T c1 c0!
      have hc4_mem : ∀ (a b : Fin 2),
          ∃ Q' ∈ T c1 c0, ({Sum.inl (0, a), Sum.inl (1, b)} : Finset (SplitVert q)) ∈ cliqueEdges Q' := by
        intro a b
        -- Check the 4 cases explicitly by fin_cases c0, a, b!
        have hr0 : insert (Sum.inl (0, c1)) (splitRow q 0 i0) ∈ T c1 c0 ∧
            ∀ x, (x = Sum.inl (0, c1) ∨ x = Sum.inl (1, 0) → x ∈ insert (Sum.inl (0, c1)) (splitRow q 0 i0)) := by
          refine ⟨by simp [T], ?_⟩
          rintro x (rfl | rfl)
          · simp
          · exact Finset.mem_insert_of_mem ((hmem_row 0 i0 _).mpr (Or.inr ⟨rfl, rfl⟩))
        have hc0' : insert (Sum.inl (0, c0)) (splitCol q 0 i0) ∈ T c1 c0 ∧
            ∀ x, (x = Sum.inl (0, c0) ∨ x = Sum.inl (1, 1) → x ∈ insert (Sum.inl (0, c0)) (splitCol q 0 i0)) := by
          refine ⟨by simp [T], ?_⟩
          rintro x (rfl | rfl)
          · simp
          · exact Finset.mem_insert_of_mem ((hmem_col 0 i0 _).mpr (Or.inr ⟨rfl, rfl⟩))
        have hr1 : insert (Sum.inl (1, c0)) (splitRow q 1 i0) ∈ T c1 c0 ∧
            ∀ x, (x = Sum.inl (1, c0) ∨ x = Sum.inl (0, 0) → x ∈ insert (Sum.inl (1, c0)) (splitRow q 1 i0)) := by
          refine ⟨by simp [T], ?_⟩
          rintro x (rfl | rfl)
          · simp
          · exact Finset.mem_insert_of_mem ((hmem_row 1 i0 _).mpr (Or.inr ⟨rfl, rfl⟩))
        have hc1' : insert (Sum.inl (1, c1)) (splitCol q 1 i0) ∈ T c1 c0 ∧
            ∀ x, (x = Sum.inl (1, c1) ∨ x = Sum.inl (0, 1) → x ∈ insert (Sum.inl (1, c1)) (splitCol q 1 i0)) := by
          refine ⟨by simp [T], ?_⟩
          rintro x (rfl | rfl)
          · simp
          · exact Finset.mem_insert_of_mem ((hmem_col 1 i0 _).mpr (Or.inr ⟨rfl, rfl⟩))
        fin_cases c0 <;> fin_cases a <;> fin_cases b
        · exact ⟨_, hr1.1, pair_mem_cliqueEdges_iff.mpr ⟨hr1.2 _ (Or.inr rfl), hr1.2 _ (Or.inl rfl), by simp⟩⟩
        · exact ⟨_, hc0'.1, pair_mem_cliqueEdges_iff.mpr ⟨hc0'.2 _ (Or.inl rfl), hc0'.2 _ (Or.inr rfl), by simp⟩⟩
        · exact ⟨_, hr0.1, pair_mem_cliqueEdges_iff.mpr ⟨hr0.2 _ (Or.inl rfl), hr0.2 _ (Or.inr rfl), by simp⟩⟩
        · exact ⟨_, hc1'.1, pair_mem_cliqueEdges_iff.mpr ⟨hc1'.2 _ (Or.inr rfl), hc1'.2 _ (Or.inl rfl), by simp⟩⟩
        · exact ⟨_, hr0.1, pair_mem_cliqueEdges_iff.mpr ⟨hr0.2 _ (Or.inl rfl), hr0.2 _ (Or.inr rfl), by simp⟩⟩
        · exact ⟨_, hr1.1, pair_mem_cliqueEdges_iff.mpr ⟨hr1.2 _ (Or.inr rfl), hr1.2 _ (Or.inl rfl), by simp⟩⟩
        · exact ⟨_, hc1'.1, pair_mem_cliqueEdges_iff.mpr ⟨hc1'.2 _ (Or.inr rfl), hc1'.2 _ (Or.inl rfl), by simp⟩⟩
        · exact ⟨_, hc0'.1, pair_mem_cliqueEdges_iff.mpr ⟨hc0'.2 _ (Or.inl rfl), hc0'.2 _ (Or.inr rfl), by simp⟩⟩
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hQT
      rcases hQT with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exact hcase_row 0 c0 c1 i (by simp [T]) (fun j => by simp [T]) huQ hvQ
          (fun hu hv => by subst hu hv; exact hc4_mem c0 0)
          (fun hv hu => by subst hu hv; rw [Finset.pair_comm]; exact hc4_mem c0 0)
      · exact hcase_col 0 c1 c0 j (by simp [T]) (fun i => by simp [T]) huQ hvQ
          (fun hu hv => by subst hu hv; exact hc4_mem c1 1)
          (fun hv hu => by subst hu hv; rw [Finset.pair_comm]; exact hc4_mem c1 1)
      · exact hcase_row 1 c1 c0 i (by simp [T]) (fun j => by simp [T]) huQ hvQ
          (fun hu hv => by subst hu hv; rw [Finset.pair_comm]; exact hc4_mem 0 c1)
          (fun hv hu => by subst hu hv; exact hc4_mem 0 c1)
      · exact hcase_col 1 c0 c1 j (by simp [T]) (fun i => by simp [T]) huQ hvQ
          (fun hu hv => by subst hu hv; rw [Finset.pair_comm]; exact hc4_mem 1 c0)
          (fun hv hu => by subst hu hv; exact hc4_mem 1 c0)
    exact Finset.Subset.antisymm (hsub 0) (hsub 1)
  -- Show Disjoint (splitGrid2T1 q) (splitGrid2T2 q)
  have hdisjT : Disjoint (splitGrid2T1 q) (splitGrid2T2 q) := by
    -- Every clique Q in T1 has a UNIQUE apex on its own side:
    -- Side-0 rows have (0,0), Side-0 cols have (0,1), Side-1 rows have (1,1), Side-1 cols have (1,0).
    -- In T2, Side-0 rows have (0,1), Side-0 cols have (0,0), Side-1 rows have (1,0), Side-1 cols have (1,1)!
    -- Moreover, no row equals any col because q - 1 ≥ 3 gives ≥ 2 internal cells with same row vs same col!
    rw [Finset.disjoint_left]
    intro Q h1 h2
    have hrow_ne_row : ∀ s (i₁ i₂ : Fin (q - 1)) ca cb, ca ≠ cb →
        insert (Sum.inl (s, ca)) (splitRow q s i₁) ≠ insert (Sum.inl (s, cb)) (splitRow q s i₂) := by
      intro s i₁ i₂ ca cb hne heq
      have : Sum.inl (s, ca) ∈ insert (Sum.inl (s, cb)) (splitRow q s i₂) := heq ▸ by simp
      rcases Finset.mem_insert.mp this with h | h
      · exact hne (Prod.mk.inj (Sum.inl.inj h)).2
      · exact hapex_not_row s ca i₂ h
    have hcol_ne_col : ∀ s (j₁ j₂ : Fin (q - 1)) ca cb, ca ≠ cb →
        insert (Sum.inl (s, ca)) (splitCol q s j₁) ≠ insert (Sum.inl (s, cb)) (splitCol q s j₂) := by
      intro s j₁ j₂ ca cb hne heq
      have : Sum.inl (s, ca) ∈ insert (Sum.inl (s, cb)) (splitCol q s j₂) := heq ▸ by simp
      rcases Finset.mem_insert.mp this with h | h
      · exact hne (Prod.mk.inj (Sum.inl.inj h)).2
      · exact hapex_not_col s ca j₂ h
    have hrow_ne_col_same : ∀ s ca cb i j,
        insert (Sum.inl (s, ca)) (splitRow q s i) ≠ insert (Sum.inl (s, cb)) (splitCol q s j) := by
      intro s ca cb i j heq
      -- Since q - 1 ≥ 3, pick j' ≠ j with j' ≠ 0 (either i1 or i2!)
      obtain ⟨j', hj'0, hj'ne⟩ : ∃ j' : Fin (q - 1), j'.1 ≠ 0 ∧ j' ≠ j := by
        by_cases h : j = i1
        · exact ⟨i2, by simp [i2], by intro he; rw [h] at he; have hv := congrArg Fin.val he; simp [i1, i2] at hv⟩
        · exact ⟨i1, by simp [i1], Ne.symm h⟩
      have hmem : Sum.inr (s, ⟨(i, j'), Or.inr hj'0⟩) ∈ insert (Sum.inl (s, cb)) (splitCol q s j) :=
        heq ▸ Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨j', Or.inr hj'0, rfl⟩))
      rcases Finset.mem_insert.mp hmem with h | h
      · cases h
      · rw [hmem_col] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact hj'ne (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h')).2)).2
        · cases h'
    have hdiff_side_rr : ∀ s₁ s₂ ca cb i₁ i₂, s₁ ≠ s₂ →
        insert (Sum.inl (s₁, ca)) (splitRow q s₁ i₁) ≠ insert (Sum.inl (s₂, cb)) (splitRow q s₂ i₂) := by
      intro s₁ s₂ ca cb i₁ i₂ hne heq
      have hmem : Sum.inr (s₁, ⟨(i₁, i1), Or.inr (by simp [i1])⟩) ∈ insert (Sum.inl (s₂, cb)) (splitRow q s₂ i₂) :=
        heq ▸ Finset.mem_insert_of_mem ((hmem_row s₁ i₁ _).mpr (Or.inl ⟨i1, Or.inr (by simp [i1]), rfl⟩))
      rcases Finset.mem_insert.mp hmem with h | h
      · cases h
      · rw [hmem_row] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact hne (Prod.mk.inj (Sum.inr.inj h')).1
        · cases h'
    have hdiff_side_rc : ∀ s₁ s₂ ca cb i₁ j₂, s₁ ≠ s₂ →
        insert (Sum.inl (s₁, ca)) (splitRow q s₁ i₁) ≠ insert (Sum.inl (s₂, cb)) (splitCol q s₂ j₂) := by
      intro s₁ s₂ ca cb i₁ j₂ hne heq
      have hmem : Sum.inr (s₁, ⟨(i₁, i1), Or.inr (by simp [i1])⟩) ∈ insert (Sum.inl (s₂, cb)) (splitCol q s₂ j₂) :=
        heq ▸ Finset.mem_insert_of_mem ((hmem_row s₁ i₁ _).mpr (Or.inl ⟨i1, Or.inr (by simp [i1]), rfl⟩))
      rcases Finset.mem_insert.mp hmem with h | h
      · cases h
      · rw [hmem_col] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact hne (Prod.mk.inj (Sum.inr.inj h')).1
        · cases h'
    have hdiff_side_cc : ∀ s₁ s₂ ca cb j₁ j₂, s₁ ≠ s₂ →
        insert (Sum.inl (s₁, ca)) (splitCol q s₁ j₁) ≠ insert (Sum.inl (s₂, cb)) (splitCol q s₂ j₂) := by
      intro s₁ s₂ ca cb j₁ j₂ hne heq
      have hmem : Sum.inr (s₁, ⟨(i1, j₁), Or.inl (by simp [i1])⟩) ∈ insert (Sum.inl (s₂, cb)) (splitCol q s₂ j₂) :=
        heq ▸ Finset.mem_insert_of_mem ((hmem_col s₁ j₁ _).mpr (Or.inl ⟨i1, Or.inl (by simp [i1]), rfl⟩))
      rcases Finset.mem_insert.mp hmem with h | h
      · cases h
      · rw [hmem_col] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact hne (Prod.mk.inj (Sum.inr.inj h')).1
        · cases h'
    simp only [splitGrid2T1, splitGrid2T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) | ⟨i₁, rfl⟩) | ⟨j₁, rfl⟩ <;>
    rcases h2 with ((⟨i₂, h⟩ | ⟨j₂, h⟩) | ⟨i₂, h⟩) | ⟨j₂, h⟩
    · exact hrow_ne_row 0 i₁ i₂ 0 1 (by decide) h.symm
    · exact hrow_ne_col_same 0 0 0 i₁ j₂ h.symm
    · exact hdiff_side_rr 0 1 0 0 i₁ i₂ (by decide) h.symm
    · exact hdiff_side_rc 0 1 0 1 i₁ j₂ (by decide) h.symm
    · exact hrow_ne_col_same 0 1 1 i₂ j₁ h
    · exact hcol_ne_col 0 j₁ j₂ 1 0 (by decide) h.symm
    · exact hdiff_side_rc 1 0 0 1 i₂ j₁ (by decide) h
    · exact hdiff_side_cc 0 1 1 1 j₁ j₂ (by decide) h.symm
    · exact hdiff_side_rr 1 0 1 1 i₁ i₂ (by decide) h.symm
    · exact hdiff_side_rc 1 0 1 0 i₁ j₂ (by decide) h.symm
    · exact hrow_ne_row 1 i₁ i₂ 1 0 (by decide) h.symm
    · exact hrow_ne_col_same 1 1 1 i₁ j₂ h.symm
    · exact hdiff_side_rc 0 1 1 0 i₂ j₁ (by decide) h
    · exact hdiff_side_cc 1 0 0 0 j₁ j₂ (by decide) h.symm
    · exact hrow_ne_col_same 1 0 0 i₂ j₁ h
    · exact hcol_ne_col 1 j₁ j₂ 0 1 (by decide) h.symm
  -- Edge-connectedness of (splitGrid2T1 q, splitGrid2T2 q)!
  -- Base clique Q₀ = insert (0, 0) (splitRow q 0 i0) ∈ T1.
  -- Notice:
  --  1. Every side-0 row_i (with apex (0,0) or (0,1)) shares an edge with row_i (opposite apex) via cells (i, i1) and (i, i2)!
  --  2. Every side-0 col_j (with apex (0,0) or (0,1)) shares edge {(0,0),(0,(i,j))} or {(0,1),(0,(i,j))} with side-0 row_i for any i ≠ 0 (say i = i1)!
  --  3. Side-0 row_0 (apex (0,0)) shares the hinge edge {(0,0), (1,0)} with side-1 row_0 (apex (1,0) in T2)!
  --  4. Symmetrically all side-1 rows and cols connect to side-1 row_0 (apex (1,0))!
  have hconn : IsEdgeConnected (splitGrid2T1 q) (splitGrid2T2 q) := by
    set U := splitGrid2T1 q ∪ splitGrid2T2 q
    have hmemU_row : ∀ s c i, insert (Sum.inl (s, c)) (splitRow q s i) ∈ U := by
      intro s c i
      fin_cases s <;> fin_cases c
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hmemU_col : ∀ s c j, insert (Sum.inl (s, c)) (splitCol q s j) ∈ U := by
      intro s c j
      fin_cases s <;> fin_cases c
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hadj_of_two : ∀ A B, A ∈ U → B ∈ U → ∀ x y : SplitVert q, x ≠ y →
        x ∈ A → y ∈ A → x ∈ B → y ∈ B → cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q) A B := by
      intro A B hA hB x y hxy hxA hyA hxB hyB
      exact ⟨hA, hB, Finset.not_disjoint_iff.mpr
        ⟨{x, y}, pair_mem_cliqueEdges_iff.mpr ⟨hxA, hyA, hxy⟩, pair_mem_cliqueEdges_iff.mpr ⟨hxB, hyB, hxy⟩⟩⟩
    -- Within side s: row(s, 0, i) ~ row(s, 1, i) (share (i, i1) and (i, i2))
    have hrr : ∀ s i, cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)
        (insert (Sum.inl (s, 0)) (splitRow q s i)) (insert (Sum.inl (s, 1)) (splitRow q s i)) := by
      intro s i
      have hne : (Sum.inr (s, ⟨(i, i1), Or.inr (by simp [i1])⟩) : SplitVert q) ≠
          Sum.inr (s, ⟨(i, i2), Or.inr (by simp [i2])⟩) := by
        intro h
        have hv := congrArg Fin.val (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).2
        simp [i1, i2] at hv
      exact hadj_of_two _ _ (hmemU_row s 0 i) (hmemU_row s 1 i) _ _ hne
        (Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨i1, Or.inr (by simp [i1]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨i2, Or.inr (by simp [i2]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨i1, Or.inr (by simp [i1]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨i2, Or.inr (by simp [i2]), rfl⟩)))
    -- Within side s: col(s, 0, j) ~ col(s, 1, j) (share (i1, j) and (i2, j))
    have hcc : ∀ s j, cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)
        (insert (Sum.inl (s, 0)) (splitCol q s j)) (insert (Sum.inl (s, 1)) (splitCol q s j)) := by
      intro s j
      have hne : (Sum.inr (s, ⟨(i1, j), Or.inl (by simp [i1])⟩) : SplitVert q) ≠
          Sum.inr (s, ⟨(i2, j), Or.inl (by simp [i2])⟩) := by
        intro h
        have hv := congrArg Fin.val (Prod.mk.inj (Subtype.ext_iff.mp (Prod.mk.inj (Sum.inr.inj h)).2)).1
        simp [i1, i2] at hv
      exact hadj_of_two _ _ (hmemU_col s 0 j) (hmemU_col s 1 j) _ _ hne
        (Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i1, Or.inl (by simp [i1]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i2, Or.inl (by simp [i2]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i1, Or.inl (by simp [i1]), rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i2, Or.inl (by simp [i2]), rfl⟩)))
    -- Within side s: row(s, 0, i) ~ col(s, 0, j) whenever i ≠ 0 ∨ j ≠ 0 (share apex (s, 0) and cell (i, j)!)
    have hrc : ∀ s i j (h : i.1 ≠ 0 ∨ j.1 ≠ 0), cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)
        (insert (Sum.inl (s, 0)) (splitRow q s i)) (insert (Sum.inl (s, 0)) (splitCol q s j)) := by
      intro s i j h
      exact hadj_of_two _ _ (hmemU_row s 0 i) (hmemU_col s 0 j)
        (Sum.inl (s, 0)) (Sum.inr (s, ⟨(i, j), h⟩)) (by intro h'; cases h')
        (by simp) (Finset.mem_insert_of_mem ((hmem_row s i _).mpr (Or.inl ⟨j, h, rfl⟩)))
        (by simp) (Finset.mem_insert_of_mem ((hmem_col s j _).mpr (Or.inl ⟨i, h, rfl⟩)))
    -- Bridge between side 0 and side 1: row(0, 0, i0) ~ row(1, 0, i0) (share {(0, 0), (1, 0)}!)
    have hbridge : cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)
        (insert (Sum.inl (0, 0)) (splitRow q 0 i0)) (insert (Sum.inl (1, 0)) (splitRow q 1 i0)) :=
      hadj_of_two _ _ (hmemU_row 0 0 i0) (hmemU_row 1 0 i0)
        (Sum.inl (0, 0)) (Sum.inl (1, 0)) (by simp)
        (by simp) (Finset.mem_insert_of_mem ((hmem_row 0 i0 _).mpr (Or.inr ⟨rfl, rfl⟩)))
        (Finset.mem_insert_of_mem ((hmem_row 1 i0 _).mpr (Or.inr ⟨rfl, rfl⟩))) (by simp)
    -- Every clique on side s reaches row(s, 0, i0) via col(s, 0, i1)!
    have hside_reach : ∀ s Q,
        (∃ c i, Q = insert (Sum.inl (s, c)) (splitRow q s i)) ∨
        (∃ c j, Q = insert (Sum.inl (s, c)) (splitCol q s j)) →
        Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q))
          (insert (Sum.inl (s, 0)) (splitRow q s i0)) Q := by
      intro s Q hQ
      have hr0_c1 := Relation.ReflTransGen.single (hrc s i0 i1 (Or.inr (by simp [i1])))
      rcases hQ with ⟨c, i, rfl⟩ | ⟨c, j, rfl⟩
      · have hri0 : Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q))
            (insert (Sum.inl (s, 0)) (splitRow q s i0)) (insert (Sum.inl (s, 0)) (splitRow q s i)) :=
          hr0_c1.tail (cliqueAdj_symm (hrc s i i1 (Or.inr (by simp [i1]))))
        fin_cases c
        · exact hri0
        · exact hri0.tail (hrr s i)
      · have hcj0 : Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q))
            (insert (Sum.inl (s, 0)) (splitRow q s i0)) (insert (Sum.inl (s, 0)) (splitCol q s j)) :=
          (hr0_c1.tail (cliqueAdj_symm (hrc s i1 i1 (Or.inl (by simp [i1]))))).tail
            (hrc s i1 j (Or.inl (by simp [i1])))
        fin_cases c
        · exact hcj0
        · exact hcj0.tail (hcc s j)
    have hfrom0 : ∀ Q ∈ U, Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q))
        (insert (Sum.inl (0, 0)) (splitRow q 0 i0)) Q := by
      intro Q hQ
      simp only [U, splitGrid2T1, splitGrid2T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hQ
      rcases hQ with ((((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
                      (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩))
      · exact hside_reach 0 _ (Or.inl ⟨0, i, rfl⟩)
      · exact hside_reach 0 _ (Or.inr ⟨1, j, rfl⟩)
      · exact (Relation.ReflTransGen.single hbridge).trans (hside_reach 1 _ (Or.inl ⟨1, i, rfl⟩))
      · exact (Relation.ReflTransGen.single hbridge).trans (hside_reach 1 _ (Or.inr ⟨0, j, rfl⟩))
      · exact hside_reach 0 _ (Or.inl ⟨1, i, rfl⟩)
      · exact hside_reach 0 _ (Or.inr ⟨0, j, rfl⟩)
      · exact (Relation.ReflTransGen.single hbridge).trans (hside_reach 1 _ (Or.inl ⟨0, i, rfl⟩))
      · exact (Relation.ReflTransGen.single hbridge).trans (hside_reach 1 _ (Or.inr ⟨1, j, rfl⟩))
    have hsymm : ∀ {A B}, Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)) A B →
        Relation.ReflTransGen (cliqueAdj (splitGrid2T1 q) (splitGrid2T2 q)) B A := by
      intro A B h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih => exact Relation.ReflTransGen.head (cliqueAdj_symm hadj) ih
    intro Q₁ hQ₁ Q₂ hQ₂
    exact (hsymm (hfrom0 Q₁ hQ₁)).trans (hfrom0 Q₂ hQ₂)
  -- Vertex & edge counts + explicit 4-vertex separator S!
  set E := (splitGrid2T1 q).biUnion cliqueEdges
  have hD1' : IsKqDecomp q E (splitGrid2T1 q) := hD1
  have hT1card' : (splitGrid2T1 q).card = 4 * (q - 1) := hT1card
  have hD2' : IsKqDecomp q E (splitGrid2T2 q) := hEeq ▸ hD2
  have hT1ne : (splitGrid2T1 q).Nonempty :=
    ⟨insert (Sum.inl (0, 0)) (splitRow q 0 i0),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i0))))⟩
  have hverts : vertsOf E = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    cases x with
    | inl p =>
      rcases p with ⟨s, c⟩
      fin_cases s <;> fin_cases c
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (0, 0)) (splitRow q 0 i0))
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i0))))) (by simp)
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (0, 1)) (splitCol q 0 i0))
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i0))))) (by simp)
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (1, 0)) (splitCol q 1 i0))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))) (by simp)
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (1, 1)) (splitRow q 1 i0))
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i0)))) (by simp)
    | inr sc =>
      rcases sc with ⟨s, ⟨⟨i, j⟩, h⟩⟩
      fin_cases s
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (0, 0)) (splitRow q 0 i))
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
          (Finset.mem_insert_of_mem ((hmem_row 0 i _).mpr (Or.inl ⟨j, h, rfl⟩)))
      · exact mem_vertsOf_of_mem_clique hD1' (by omega)
          (Q := insert (Sum.inl (1, 1)) (splitRow q 1 i))
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
          (Finset.mem_insert_of_mem ((hmem_row 1 i _).mpr (Or.inl ⟨j, h, rfl⟩)))
  have hcell_card : Fintype.card (SplitCell q) = (q - 1) ^ 2 - 1 := by
    have htot : Fintype.card (Fin (q - 1) × Fin (q - 1)) = (q - 1) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; ring
    have heq : Finset.univ.filter (fun p : Fin (q - 1) × Fin (q - 1) => p.1.1 ≠ 0 ∨ p.2.1 ≠ 0) =
        (Finset.univ : Finset (Fin (q - 1) × Fin (q - 1))).erase (i0, i0) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Prod.mk.injEq, not_and_or, Fin.ext_iff, i0, and_true]
    rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
  have hVcard : (vertsOf E).card = 2 * (q - 1) ^ 2 + 2 := by
    rw [hverts, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, hcell_card]
    have : 1 ≤ (q - 1) ^ 2 := by nlinarith
    omega
  have hEcard : E.card = 2 * q * (q - 1) ^ 2 := by
    rw [card_edges_of_decomp hD1', hT1card']
    have h2c : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    calc 4 * (q - 1) * q.choose 2
        = 2 * (q - 1) * (2 * q.choose 2) := by ring
      _ = 2 * (q - 1) * (q * (q - 1)) := by rw [h2c]
      _ = 2 * q * (q - 1) ^ 2 := by ring
  -- Explicit 4-vertex separator S = all 4 apices!
  let S : Finset (SplitVert q) := Finset.univ.image Sum.inl
  let V₁ : Finset (SplitVert q) := (Finset.univ : Finset (SplitCell q)).image (fun c => Sum.inr (0, c))
  let V₂ : Finset (SplitVert q) := (Finset.univ : Finset (SplitCell q)).image (fun c => Sum.inr (1, c))
  refine ⟨E, ⟨hT1ne, hdisjT, E, hD1, hD2'⟩, hD1, hconn, hVcard, hEcard, S, V₁, V₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  · exact ⟨Sum.inr (0, ⟨(i1, i1), Or.inl (by simp [i1])⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · exact ⟨Sum.inr (1, ⟨(i1, i1), Or.inl (by simp [i1])⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  · rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  · rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact absurd (Prod.mk.inj (Sum.inr.inj h)).1 (by decide)
  · rw [hverts]; ext x
    simp only [Finset.mem_univ, Finset.mem_union, S, V₁, V₂, Finset.mem_image, true_and, true_iff]
    cases x with
    | inl p => exact Or.inl (Or.inl ⟨p, rfl⟩)
    | inr sc =>
      rcases sc with ⟨s, c⟩
      fin_cases s
      · exact Or.inl (Or.inr ⟨c, rfl⟩)
      · exact Or.inr ⟨c, rfl⟩
  · intro e he u huV₁ v hvV₂ ⟨hue, hve⟩
    rcases Finset.mem_image.mp huV₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hvV₂ with ⟨c₂, _, rfl⟩
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨Q, hQ, heQ⟩
    have huQ : Sum.inr (0, c₁) ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 hue
    have hvQ : Sum.inr (1, c₂) ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 hve
    simp only [splitGrid2T1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hQ
    rcases hQ with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rcases Finset.mem_insert.mp hvQ with h | h
      · cases h
      · rw [hmem_row] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact absurd (Prod.mk.inj (Sum.inr.inj h')).1 (by decide)
        · cases h'
    · rcases Finset.mem_insert.mp hvQ with h | h
      · cases h
      · rw [hmem_col] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact absurd (Prod.mk.inj (Sum.inr.inj h')).1 (by decide)
        · cases h'
    · rcases Finset.mem_insert.mp huQ with h | h
      · cases h
      · rw [hmem_row] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact absurd (Prod.mk.inj (Sum.inr.inj h')).1 (by decide)
        · cases h'
    · rcases Finset.mem_insert.mp huQ with h | h
      · cases h
      · rw [hmem_col] at h
        rcases h with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact absurd (Prod.mk.inj (Sum.inr.inj h')).1 (by decide)
        · cases h'

end SplitGrid2

section NonRigidityInRq

variable {V : Type*} [DecidableEq V]

/-- An infinitesimal motion of a bar-and-joint framework `(E, p)` in `ℝ^q`. -/
def IsInfinitesimalMotion {q : ℕ} (E : Finset (Finset V)) (p vel : V → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, inner ℝ (p x - p y) (vel x - vel y) = 0

/-- An infinitesimal motion is trivial (a global infinitesimal Euclidean isometry) if there exists
a skew-symmetric linear endomorphism `Ω` (`⟨z, Ω z⟩ = 0`) and translation `b` such that
`vel x = Ω (p x) + b` on `vertsOf E`. -/
def IsTrivialInfinitesimalMotion {q : ℕ} (E : Finset (Finset V))
    (p vel : V → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∃ (Ω : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (b : EuclideanSpace ℝ (Fin q)),
    (∀ z, inner ℝ z (Ω z) = 0) ∧
    (∀ x ∈ vertsOf E, vel x = Ω (p x) + b)

/-- **Disproof of Generic $q$-Rigidity for ALL $q \ge 5$ (End-to-End Linear Algebra over $\mathbb{R}^q$):**
Let `q ≥ 5` and let `E` be any graph with a `4`-vertex separator `S` splitting `vertsOf E \ S` into
`V₁ ⊔ V₂` with no edges between `V₁` and `V₂`. For ANY embedding `p : V → ℝ^q` such that:
1. `p(S ∪ V₂)` affinely spans `ℝ^q` (every generic configuration with `|S ∪ V₂| ≥ q + 1`), and
2. some `u₁ ∈ V₁` lies outside the affine span of `p(S)` (generic!),
there exists a **non-trivial infinitesimal flex** `vel` of `(E, p)` (fixing `S ∪ V₂` and rotating
`V₁` around the `≤ 3`-dimensional affine hinge `aff(p(S))` inside its `≥ 2`-dimensional orthogonal
complement)! -/
theorem four_separator_nontrivial_infinitesimal_flex {q : ℕ} (hq : 5 ≤ q)
    {E : Finset (Finset V)} {S V₁ V₂ : Finset V}
    (hScard : S.card ≤ 4) (_hSne : S.Nonempty)
    (hDisjSV₁ : Disjoint S V₁) (_hDisjSV₂ : Disjoint S V₂) (hDisjV₁₂ : Disjoint V₁ V₂)
    (hPart : vertsOf E = S ∪ V₁ ∪ V₂)
    (hNoCross : ∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e))
    (p : V → EuclideanSpace ℝ (Fin q))
    -- Generic non-degeneracy: p(S ∪ V₂) affinely spans ℝ^q and some u₁ ∈ V₁ lies outside aff(p(S))
    (s₀ : V) (hs₀ : s₀ ∈ S)
    (hSpan2 : Submodule.span ℝ ((S ∪ V₂).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q))) = ⊤)
    (u₁ : V) (hu₁V₁ : u₁ ∈ V₁)
    (hu₁_out : p u₁ - p s₀ ∉ Submodule.span ℝ ((S.erase s₀).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q)))) :
    ∃ vel : V → EuclideanSpace ℝ (Fin q),
      IsInfinitesimalMotion E p vel ∧ ¬ IsTrivialInfinitesimalMotion E p vel := by
  classical
  -- Let W = span {p s - p s₀ : s ∈ S \ {s₀}} (dim ≤ 3)
  let genS : Finset (EuclideanSpace ℝ (Fin q)) := (S.erase s₀).image (fun x => p x - p s₀)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := Submodule.span ℝ (genS : Set (EuclideanSpace ℝ (Fin q)))
  have hW_dim : Module.finrank ℝ W ≤ 3 := by
    calc Module.finrank ℝ W ≤ genS.card := finrank_span_finset_le_card genS
      _ ≤ (S.erase s₀).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem hs₀
      _ ≤ 3 := by omega
  have hTotal_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) = q :=
    finrank_euclideanSpace_fin
  have hOrth_add := Submodule.finrank_add_finrank_orthogonal W
  have hOrth_dim : 2 ≤ Module.finrank ℝ Wᗮ := by omega
  -- Decompose z₁ := p u₁ - p s₀ = w + e₁ with w ∈ W, e₁ ∈ Wᗮ, and e₁ ≠ 0 (since z₁ ∉ W)!
  set z₁ : EuclideanSpace ℝ (Fin q) := p u₁ - p s₀
  let e₁ : EuclideanSpace ℝ (Fin q) := z₁ - (W.starProjection z₁ : EuclideanSpace ℝ (Fin q))
  have he₁_orth : e₁ ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal z₁
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hzW : z₁ ∈ W := by
      have : z₁ = (W.starProjection z₁ : EuclideanSpace ℝ (Fin q)) := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.starProjection_apply_mem W z₁
    exact hu₁_out hzW
  -- Since finrank ℝ Wᗮ ≥ 2, Wᗮ is strictly larger than ℝ ∙ e₁, so pick e₂ ∈ Wᗮ orthogonal to e₁ with e₂ ≠ 0!
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := W ⊔ (ℝ ∙ e₁)
  have hW₁_dim : Module.finrank ℝ W₁ ≤ 4 := by
    have hle := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ e₁)
    have hline : Module.finrank ℝ (ℝ ∙ e₁) ≤ 1 := (finrank_span_singleton (K := ℝ) he₁_ne).le
    dsimp only [W₁]
    omega
  have hW₁_orth_pos : 0 < Module.finrank ℝ W₁ᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal W₁
    omega
  have hW₁_orth_ne_bot : W₁ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hW₁_orth_pos
    omega
  obtain ⟨e₂, he₂W₁, he₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁_orth_ne_bot
  have he₂_orthW : e₂ ∈ Wᗮ := by
    intro w hw
    exact he₂W₁ w (Submodule.mem_sup_left hw)
  have he₂_orth_e₁ : inner ℝ e₁ e₂ = 0 :=
    he₂W₁ e₁ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₁))
  -- Define rank-2 skew-symmetric operator Ω(z) = ⟨e₁, z⟩ • e₂ - ⟨e₂, z⟩ • e₁
  let Ω (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
    (inner ℝ e₁ z) • e₂ - (inner ℝ e₂ z) • e₁
  have hΩ_skew : ∀ z, inner ℝ z (Ω z) = 0 := by
    intro z
    dsimp only [Ω]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm z e₂, real_inner_comm z e₁]
    ring
  have hΩ_sub : ∀ a b, Ω (a - b) = Ω a - Ω b := by
    intro a b
    dsimp only [Ω]
    rw [inner_sub_right, inner_sub_right, sub_smul, sub_smul]
    abel
  have hΩ_zero_W : ∀ w ∈ W, Ω w = 0 := by
    intro w hw
    dsimp only [Ω]
    have h1 : inner ℝ e₁ w = 0 := by rw [real_inner_comm]; exact he₁_orth w hw
    have h2 : inner ℝ e₂ w = 0 := by rw [real_inner_comm]; exact he₂_orthW w hw
    rw [h1, h2, zero_smul, zero_smul, sub_zero]
  have hΩ_S : ∀ s ∈ S, Ω (p s - p s₀) = 0 := by
    intro s hs
    by_cases hss₀ : s = s₀
    · subst hss₀; simp [Ω]
    · apply hΩ_zero_W
      exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hss₀, hs⟩, rfl⟩))
  -- Check Ω(z₁) ≠ 0!
  have hΩ_z₁_ne : Ω z₁ ≠ 0 := by
    have hw : z₁ - e₁ ∈ W := by
      dsimp only [e₁]; rw [sub_sub_cancel]; exact Submodule.starProjection_apply_mem W z₁
    have h1 : inner ℝ e₁ z₁ = inner ℝ e₁ e₁ := by
      have h0 : inner ℝ e₁ (z₁ - e₁) = 0 := by rw [real_inner_comm]; exact he₁_orth _ hw
      rw [inner_sub_right] at h0; linarith
    have h2 : inner ℝ e₂ z₁ = 0 := by
      have h0 : inner ℝ e₂ (z₁ - e₁) = 0 := by rw [real_inner_comm]; exact he₂_orthW _ hw
      have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₂_orth_e₁
      rw [inner_sub_right, h21] at h0
      linarith
    have hval : Ω z₁ = (inner ℝ e₁ e₁) • e₂ := by
      dsimp only [Ω]; rw [h1, h2, zero_smul, sub_zero]
    rw [hval]
    have hpos : inner ℝ e₁ e₁ ≠ 0 := inner_self_ne_zero.mpr he₁_ne
    exact smul_ne_zero hpos he₂_ne
  -- Define hinge flex velocity vel
  let vel (x : V) : EuclideanSpace ℝ (Fin q) :=
    if x ∈ V₁ then Ω (p x - p s₀) else 0
  refine ⟨vel, ?_, ?_⟩
  · -- Prove IsInfinitesimalMotion E p vel
    intro e he x hxe y hye
    have hxV : x ∈ S ∪ V₁ ∪ V₂ := hPart ▸ mem_vertsOf_iff.mpr ⟨e, he, hxe⟩
    have hyV : y ∈ S ∪ V₁ ∪ V₂ := hPart ▸ mem_vertsOf_iff.mpr ⟨e, he, hye⟩
    by_cases hx1 : x ∈ V₁
    · by_cases hy1 : y ∈ V₁
      · simp only [vel, hx1, hy1, ↓reduceIte, ← hΩ_sub]
        have : (p x - p s₀) - (p y - p s₀) = p x - p y := by abel
        rw [this]; exact hΩ_skew (p x - p y)
      · have hyS : y ∈ S := by
          rcases Finset.mem_union.mp hyV with hSV₁ | hyV₂
          · exact (Finset.mem_union.mp hSV₁).resolve_right hy1
          · exact absurd ⟨hxe, hye⟩ (hNoCross e he x hx1 y hyV₂)
        simp only [vel, hx1, hy1, ↓reduceIte, sub_zero]
        have : Ω (p x - p s₀) = Ω (p x - p y) := by
          have hsub : p x - p y = (p x - p s₀) - (p y - p s₀) := by abel
          rw [hsub, hΩ_sub (p x - p s₀) (p y - p s₀), hΩ_S y hyS, sub_zero]
        rw [this]; exact hΩ_skew (p x - p y)
    · by_cases hy1 : y ∈ V₁
      · have hxS : x ∈ S := by
          rcases Finset.mem_union.mp hxV with hSV₁ | hxV₂
          · exact (Finset.mem_union.mp hSV₁).resolve_right hx1
          · exact absurd ⟨hye, hxe⟩ (hNoCross e he y hy1 x hxV₂)
        simp only [vel, hx1, hy1, ↓reduceIte, zero_sub, inner_neg_right]
        have : Ω (p y - p s₀) = Ω (p y - p x) := by
          have hsub : p y - p x = (p y - p s₀) - (p x - p s₀) := by abel
          rw [hsub, hΩ_sub (p y - p s₀) (p x - p s₀), hΩ_S x hxS, sub_zero]
        rw [this, show p x - p y = -(p y - p x) by abel, inner_neg_left, hΩ_skew (p y - p x), neg_zero, neg_zero]
      · simp only [vel, hx1, hy1, ↓reduceIte, sub_self, inner_zero_right]
  · -- Prove ¬ IsTrivialInfinitesimalMotion E p vel
    rintro ⟨A, b, _, htriv⟩
    have hzero_SV₂ : ∀ x ∈ S ∪ V₂, vel x = 0 := by
      intro x hx
      have hxnot1 : x ∉ V₁ := by
        rcases Finset.mem_union.mp hx with hxS | hxV₂
        · exact Finset.disjoint_left.mp hDisjSV₁ hxS
        · exact Finset.disjoint_right.mp hDisjV₁₂ hxV₂
      simp [vel, hxnot1]
    have hs₀V : s₀ ∈ vertsOf E := hPart ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hs₀)
    have hb_eq : A (p s₀) + b = 0 := by
      rw [← htriv s₀ hs₀V, hzero_SV₂ s₀ (Finset.mem_union_left _ hs₀)]
    -- Thus A vanishes on every generator p x - p s₀ (x ∈ S ∪ V₂)!
    have hA_gen : ∀ z ∈ ((S ∪ V₂).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q))),
        A z = 0 := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩
      have hxV : x ∈ vertsOf E := by
        rw [hPart]
        rcases Finset.mem_union.mp hx with hxS | hxV₂
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxS)
        · exact Finset.mem_union_right _ hxV₂
      have hAx : A (p x) + b = 0 := by rw [← htriv x hxV, hzero_SV₂ x hx]
      rw [map_sub]
      have : A (p x) - A (p s₀) = (A (p x) + b) - (A (p s₀) + b) := by abel
      rw [this, hAx, hb_eq, sub_zero]
    -- Since these generators span ⊤, A = 0 on all of ℝ^q!
    have hA_zero : ∀ z, A z = 0 := by
      intro z
      have hz : z ∈ Submodule.span ℝ ((S ∪ V₂).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q))) := by
        rw [hSpan2]; trivial
      exact Submodule.span_induction hA_gen (map_zero A)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hz
    have hu₁V : u₁ ∈ vertsOf E := hPart ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu₁V₁)
    have hval1 : vel u₁ = Ω z₁ := by simp [vel, hu₁V₁, z₁]
    have hval2 : vel u₁ = 0 := by
      rw [htriv u₁ hu₁V, hA_zero (p u₁), zero_add]
      have := hb_eq
      rw [hA_zero (p s₀), zero_add] at this
      exact this
    exact hΩ_z₁_ne (hval1.symm.trans hval2)

/-- **Rigidity-Patching Deficit for $q \ge 6$:**
Gluing two $q$-rigid pieces ($e_i \ge q v_i - \binom{q+1}{2}$) along a $4$-vertex $C_4$ separator
loses $\binom{q+1}{2} - (4q - 4) > 0$ edges per hinge for every $q \ge 6$. -/
theorem rigidity_patching_deficit_ge_six {q : ℕ} (hq : 6 ≤ q) :
    4 * q - 4 < (q + 1).choose 2 := by
  have h2c : 2 * (q + 1).choose 2 = (q + 1) * q := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 1)).two_dvd
  have hmul : 2 * (4 * q - 4) < (q + 1) * q := by
    have : 4 ≤ 4 * q := by omega
    zify [this]
    nlinarith
  omega

end NonRigidityInRq

end DKPAbsorberBarrier
