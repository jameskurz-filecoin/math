module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-!
# Foundations for $K_q$-Absorbers, Closed $K_q$-Trades, and the Doubling Reduction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module establishes the finite graph-theoretic foundations used throughout the formalization:
- Simple edge sets represented as `2`-element subsets (`Finset (Finset V)`),
- $K_q$-decompositions (`IsKqDecomp`), $K_q$-absorbers (`IsKqAbsorber`, matching DKP Def. 1.7),
  and closed $K_q$-trades (`IsClosedKqTrade`),
- Active trade extraction, degree/clique-count identities, and the exact equivalence between
  minimality and edge-connectedness for simple closed $K_q$-trades,
- Explicit connected $(q - 1)$-regular bipartite $K_q$-free $K_q$-divisible leaves on $2mq$
  vertices for all $q \ge 3$ and $m \ge 1$,
- The end-to-end Doubling Reduction theorem reducing $d_{\mathrm{abs}}(K_q) \ge q$ to a linear
  edge bound $e(G) \ge q|V(G)| - C_q$ on edge-connected simple closed $K_q$-trades.
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

section BasicDefs

variable {V : Type*} [DecidableEq V]

/-- The edge set of a clique `Q`, represented as `2`-element subsets of `Q`. -/
def cliqueEdges (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard 2

/-- A finite edge set represents a simple graph iff every edge has cardinality `2`. -/
def IsSimpleEdgeSet (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2

/-- The vertex support of an edge set `E` (all vertices incident to at least one edge of `E`). -/
def vertsOf (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

/-- `B` is a `K_q`-decomposition of `E` if every `Q ∈ B` has size `q`, the clique edge sets
cover `E`, and distinct cliques in `B` are edge-disjoint. -/
def IsKqDecomp (q : ℕ) (E B : Finset (Finset V)) : Prop :=
  (∀ Q ∈ B, Q.card = q) ∧
  B.biUnion cliqueEdges = E ∧
  ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

/-- `E_L` is `K_q`-free if no `q`-subset of vertices has all its edges in `E_L`. -/
def IsKqFree (q : ℕ) (E_L : Finset (Finset V)) : Prop :=
  ∀ Q : Finset V, Q.card = q → ¬ (cliqueEdges Q ⊆ E_L)

/-- Delcourt–Kelly–Postle Definition 1.7: `(E_A, B₁, B₂)` is a `K_q`-absorber for `(E_L, V_L)` if
`E_L` and `E_A` are disjoint simple edge sets, `vertsOf E_L ⊆ V_L`, `V_L` is independent in `E_A`,
`B₁` is a `K_q`-decomposition of `E_A`, and `B₂` is a `K_q`-decomposition of `E_A ∪ E_L`. -/
def IsKqAbsorber (q : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset V)) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ (e ⊆ V_L)) ∧
  Disjoint E_L E_A ∧
  IsKqDecomp q E_A B₁ ∧
  IsKqDecomp q (E_A ∪ E_L) B₂

/-- A simple closed `K_q`-trade consists of two disjoint nonempty `K_q`-decompositions of the
same simple edge set. -/
def IsClosedKqTrade (q : ℕ) (T₁ T₂ : Finset (Finset V)) : Prop :=
  T₁.Nonempty ∧
  Disjoint T₁ T₂ ∧
  ∃ E : Finset (Finset V), IsKqDecomp q E T₁ ∧ IsKqDecomp q E T₂

/-- Clique-edge adjacency in `T₁ ∪ T₂`: two cliques are adjacent when they share an edge. -/
def cliqueAdj (T₁ T₂ : Finset (Finset V)) (Q₁ Q₂ : Finset V) : Prop :=
  Q₁ ∈ T₁ ∪ T₂ ∧ Q₂ ∈ T₁ ∪ T₂ ∧ ¬ Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

/-- A trade `(T₁, T₂)` is edge-connected if its clique-edge adjacency graph on `T₁ ∪ T₂`
is connected. -/
def IsEdgeConnected (T₁ T₂ : Finset (Finset V)) : Prop :=
  ∀ Q₁ ∈ T₁ ∪ T₂, ∀ Q₂ ∈ T₁ ∪ T₂, Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₁ Q₂

/-- Cliques of `B` containing vertex `v`. -/
def incCliques (B : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  B.filter (fun Q => v ∈ Q)

/-- Degree of vertex `v` in edge set `E`. -/
def degOf (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

/-- Vertex adjacency in edge set `E`. -/
def edgeAdj (E : Finset (Finset V)) (u v : V) : Prop :=
  ({u, v} : Finset V) ∈ E

/-- `E` is vertex-connected on `V_L` if all vertices of `V_L` are reachable via `edgeAdj E`. -/
def IsGraphConnectedOn (E : Finset (Finset V)) (V_L : Finset V) : Prop :=
  ∀ u ∈ V_L, ∀ v ∈ V_L, Relation.ReflTransGen (edgeAdj E) u v

end BasicDefs

section BasicLemmas

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
lemma mem_cliqueEdges_iff {Q e : Finset V} :
    e ∈ cliqueEdges Q ↔ e ⊆ Q ∧ e.card = 2 :=
  Finset.mem_powersetCard

lemma pair_mem_cliqueEdges_iff {Q : Finset V} {u v : V} :
    ({u, v} : Finset V) ∈ cliqueEdges Q ↔ u ∈ Q ∧ v ∈ Q ∧ u ≠ v := by
  rw [mem_cliqueEdges_iff]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hu : u ∈ Q := hsub (by simp)
    have hv : v ∈ Q := hsub (by simp)
    have hne : u ≠ v := by
      intro h
      subst h
      simp at hcard
    exact ⟨hu, hv, hne⟩
  · rintro ⟨hu, hv, hne⟩
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

omit [DecidableEq V] in
lemma card_cliqueEdges (Q : Finset V) :
    (cliqueEdges Q).card = Q.card.choose 2 :=
  Finset.card_powersetCard 2 Q

omit [DecidableEq V] in
lemma isSimpleEdgeSet_cliqueEdges (Q : Finset V) :
    IsSimpleEdgeSet (cliqueEdges Q) := by
  intro e he
  exact (mem_cliqueEdges_iff.mp he).2

lemma isSimpleEdgeSet_of_decomp {q : ℕ} {E B : Finset (Finset V)} (hB : IsKqDecomp q E B) :
    IsSimpleEdgeSet E := by
  intro e he
  rw [← hB.2.1, Finset.mem_biUnion] at he
  rcases he with ⟨Q, _, heQ⟩
  exact (mem_cliqueEdges_iff.mp heQ).2

lemma edge_eq_pair {e : Finset V} (he : e.card = 2) :
    ∃ u v : V, u ≠ v ∧ e = {u, v} :=
  Finset.card_eq_two.mp he

lemma mem_vertsOf_iff {E : Finset (Finset V)} {v : V} :
    v ∈ vertsOf E ↔ ∃ e ∈ E, v ∈ e := by
  simp [vertsOf]

lemma vertsOf_subset_of_subset {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) :
    vertsOf E₁ ⊆ vertsOf E₂ := by
  intro v hv
  rw [mem_vertsOf_iff] at hv ⊢
  rcases hv with ⟨e, he, hve⟩
  exact ⟨e, h he, hve⟩

lemma vertsOf_union (E₁ E₂ : Finset (Finset V)) :
    vertsOf (E₁ ∪ E₂) = vertsOf E₁ ∪ vertsOf E₂ := by
  ext v
  simp [mem_vertsOf_iff, or_and_right, exists_or]

lemma card_edges_of_decomp {q : ℕ} {E B : Finset (Finset V)} (hB : IsKqDecomp q E B) :
    E.card = B.card * q.choose 2 := by
  rcases hB with ⟨hcard, hcov, hdisj⟩
  rw [← hcov, Finset.card_biUnion]
  · calc ∑ Q ∈ B, (cliqueEdges Q).card
        = ∑ Q ∈ B, q.choose 2 := Finset.sum_congr rfl fun Q hQ => by
            rw [card_cliqueEdges, hcard Q hQ]
      _ = B.card * q.choose 2 := by simp
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    exact hdisj Q₁ hQ₁ Q₂ hQ₂ hne

lemma unique_clique_of_mem_edges {q : ℕ} {E B : Finset (Finset V)}
    (hB : IsKqDecomp q E B) {e : Finset V} (he : e ∈ E) :
    ∃! Q, Q ∈ B ∧ e ∈ cliqueEdges Q := by
  rcases hB with ⟨_, hcov, hdisj⟩
  rw [← hcov, Finset.mem_biUnion] at he
  rcases he with ⟨Q, hQ, heQ⟩
  refine ⟨Q, ⟨hQ, heQ⟩, ?_⟩
  rintro Q' ⟨hQ', heQ'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj Q' hQ' Q hQ hne) heQ' heQ

lemma card_inter_le_one_of_decomp {q : ℕ} {E B : Finset (Finset V)}
    (hB : IsKqDecomp q E B) {Q₁ Q₂ : Finset V} (h₁ : Q₁ ∈ B) (h₂ : Q₂ ∈ B) (hne : Q₁ ≠ Q₂) :
    (Q₁ ∩ Q₂).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at hu hv
  have he₁ : ({u, v} : Finset V) ∈ cliqueEdges Q₁ := pair_mem_cliqueEdges_iff.mpr ⟨hu.1, hv.1, huv⟩
  have he₂ : ({u, v} : Finset V) ∈ cliqueEdges Q₂ := pair_mem_cliqueEdges_iff.mpr ⟨hu.2, hv.2, huv⟩
  exact Finset.disjoint_left.mp (hB.2.2 Q₁ h₁ Q₂ h₂ hne) he₁ he₂

lemma cliqueEdges_filter_mem_card {Q : Finset V} {v : V} (hv : v ∈ Q) :
    ((cliqueEdges Q).filter (fun e => v ∈ e)).card = Q.card - 1 := by
  have hbij : (cliqueEdges Q).filter (fun e => v ∈ e) =
      (Q.erase v).image (fun u => ({v, u} : Finset V)) := by
    ext e
    simp only [Finset.mem_filter, mem_cliqueEdges_iff, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hve⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, ⟨hab.symm, hsub (by simp)⟩, rfl⟩
      · exact ⟨a, ⟨hab, hsub (by simp)⟩, Finset.pair_comm v a⟩
    · rintro ⟨u, ⟨huv, huQ⟩, rfl⟩
      refine ⟨⟨?_, Finset.card_pair huv.symm⟩, by simp⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact huQ
  rw [hbij, Finset.card_image_of_injOn]
  · exact Finset.card_erase_of_mem hv
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_erase] at hu₁ hu₂
    dsimp only at heq
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | h
    · exact absurd rfl hu₁.1
    · exact h

lemma degOf_eq_mul_incCliques {q : ℕ} {E B : Finset (Finset V)}
    (hB : IsKqDecomp q E B) (v : V) :
    degOf E v = (q - 1) * (incCliques B v).card := by
  rcases hB with ⟨hcard, hcov, hdisj⟩
  unfold degOf incCliques
  have hpart : E.filter (fun e => v ∈ e) =
      (B.filter (fun Q => v ∈ Q)).biUnion (fun Q => (cliqueEdges Q).filter (fun e => v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hve⟩
      rw [← hcov, Finset.mem_biUnion] at he
      rcases he with ⟨Q, hQ, heQ⟩
      have hvQ : v ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 hve
      exact ⟨Q, ⟨hQ, hvQ⟩, ⟨heQ, hve⟩⟩
    · rintro ⟨Q, ⟨hQ, _⟩, ⟨heQ, hve⟩⟩
      refine ⟨?_, hve⟩
      rw [← hcov, Finset.mem_biUnion]
      exact ⟨Q, hQ, heQ⟩
  rw [hpart, Finset.card_biUnion]
  · calc ∑ Q ∈ B.filter (fun Q => v ∈ Q), ((cliqueEdges Q).filter (fun e => v ∈ e)).card
        = ∑ Q ∈ B.filter (fun Q => v ∈ Q), (q - 1) := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            rw [Finset.mem_filter] at hQ
            rw [cliqueEdges_filter_mem_card hQ.2, hcard Q hQ.1]
      _ = (B.filter (fun Q => v ∈ Q)).card * (q - 1) := by simp
      _ = (q - 1) * (B.filter (fun Q => v ∈ Q)).card := Nat.mul_comm _ _
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hdisj Q₁ hQ₁.1 Q₂ hQ₂.1 hne)

lemma degOf_union_disjoint {E₁ E₂ : Finset (Finset V)} (hdisj : Disjoint E₁ E₂) (v : V) :
    degOf (E₁ ∪ E₂) v = degOf E₁ v + degOf E₂ v := by
  unfold degOf
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj

lemma handshaking_simple {E : Finset (Finset V)} {S : Finset V}
    (hsimple : IsSimpleEdgeSet E) (hsub : vertsOf E ⊆ S) :
    ∑ v ∈ S, degOf E v = 2 * E.card := by
  unfold degOf
  have hswap : ∑ v ∈ S, (E.filter (fun e => v ∈ e)).card =
      ∑ e ∈ E, (S.filter (fun v => v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ e ∈ E, (S.filter (fun v => v ∈ e)).card
      = ∑ e ∈ E, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hfe : S.filter (fun v => v ∈ e) = e := by
            ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hve
            exact hsub (mem_vertsOf_iff.mpr ⟨e, he, hve⟩)
          rw [hfe, hsimple e he]
    _ = E.card * 2 := by simp
    _ = 2 * E.card := Nat.mul_comm _ _

lemma degOf_eq_zero_of_not_mem_vertsOf {E : Finset (Finset V)} {v : V} (hv : v ∉ vertsOf E) :
    degOf E v = 0 := by
  unfold degOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hve
  exact hv (mem_vertsOf_iff.mpr ⟨e, he, hve⟩)

lemma degOf_pos_of_mem_vertsOf {E : Finset (Finset V)} {v : V} (hv : v ∈ vertsOf E) :
    0 < degOf E v := by
  rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩⟩

lemma incCliques_pos_of_mem_vertsOf {q : ℕ} {E B : Finset (Finset V)}
    (hB : IsKqDecomp q E B) {v : V} (hv : v ∈ vertsOf E) :
    0 < (incCliques B v).card := by
  have hpos := degOf_pos_of_mem_vertsOf hv
  rw [degOf_eq_mul_incCliques hB v] at hpos
  exact Nat.pos_of_mul_pos_left hpos

lemma mem_vertsOf_of_mem_clique {q : ℕ} {E B : Finset (Finset V)}
    (hB : IsKqDecomp q E B) (hq : 2 ≤ q) {Q : Finset V} (hQ : Q ∈ B) {v : V} (hv : v ∈ Q) :
    v ∈ vertsOf E := by
  have hcard : 2 ≤ Q.card := by rw [hB.1 Q hQ]; exact hq
  obtain ⟨u, huQ, huv⟩ : ∃ u ∈ Q, u ≠ v := by
    have hpos : 0 < (Q.erase v).card := by
      rw [Finset.card_erase_of_mem hv]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
  have he : ({v, u} : Finset V) ∈ E := by
    rw [← hB.2.1, Finset.mem_biUnion]
    exact ⟨Q, hQ, pair_mem_cliqueEdges_iff.mpr ⟨hv, huQ, huv.symm⟩⟩
  exact mem_vertsOf_iff.mpr ⟨{v, u}, he, by simp⟩

/-- Active trade extraction from a `K_q`-absorber: deleting common cliques `B₁ ∩ B₂` yields
disjoint active decompositions `T₁ = B₁ \ B₂` of `E₁ ⊆ E_A` and `T₂ = B₂ \ B₁` of `E₁ ∪ E_L`. -/
theorem active_trade_of_absorber {q : ℕ} {E_L E_A : Finset (Finset V)} {V_L : Finset V}
    {B₁ B₂ : Finset (Finset V)} (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂) :
    let T₁ := B₁ \ B₂
    let T₂ := B₂ \ B₁
    let E₁ := T₁.biUnion cliqueEdges
    Disjoint T₁ T₂ ∧
    E₁ ⊆ E_A ∧
    Disjoint E_L E₁ ∧
    IsKqDecomp q E₁ T₁ ∧
    IsKqDecomp q (E₁ ∪ E_L) T₂ := by
  rcases hAbs with ⟨_, _, _, _, hdisjLA, hB₁, hB₂⟩
  intro T₁ T₂ E₁
  have hdisjT : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro Q h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have hE₁sub : E₁ ⊆ E_A := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨Q, hQ, heQ⟩
    rw [← hB₁.2.1, Finset.mem_biUnion]
    exact ⟨Q, (Finset.mem_sdiff.mp hQ).1, heQ⟩
  have hdisjLE₁ : Disjoint E_L E₁ := Disjoint.mono_right hE₁sub hdisjLA
  have hT₁ : IsKqDecomp q E₁ T₁ := by
    refine ⟨?_, rfl, ?_⟩
    · intro Q hQ
      exact hB₁.1 Q (Finset.mem_sdiff.mp hQ).1
    · intro Q₁ h₁ Q₂ h₂ hne
      exact hB₁.2.2 Q₁ (Finset.mem_sdiff.mp h₁).1 Q₂ (Finset.mem_sdiff.mp h₂).1 hne
  have hT₂ : IsKqDecomp q (E₁ ∪ E_L) T₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      exact hB₂.1 Q (Finset.mem_sdiff.mp hQ).1
    · ext e
      simp only [E₁, Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨Q, hQ, heQ⟩
        have hQB₂ : Q ∈ B₂ := (Finset.mem_sdiff.mp hQ).1
        have hQnotB₁ : Q ∉ B₁ := (Finset.mem_sdiff.mp hQ).2
        have heU : e ∈ E_A ∪ E_L := by
          rw [← hB₂.2.1, Finset.mem_biUnion]
          exact ⟨Q, hQB₂, heQ⟩
        rw [Finset.mem_union] at heU
        rcases heU with heA | heL
        · left
          rw [← hB₁.2.1, Finset.mem_biUnion] at heA
          rcases heA with ⟨Q₁, hQ₁B₁, heQ₁⟩
          refine ⟨Q₁, Finset.mem_sdiff.mpr ⟨hQ₁B₁, ?_⟩, heQ₁⟩
          intro hQ₁B₂
          have heq : Q₁ = Q := by
            by_contra hne
            exact Finset.disjoint_left.mp (hB₂.2.2 Q₁ hQ₁B₂ Q hQB₂ hne) heQ₁ heQ
          exact hQnotB₁ (heq ▸ hQ₁B₁)
        · exact Or.inr heL
      · rintro (⟨Q₁, hQ₁, heQ₁⟩ | heL)
        · have hQ₁B₁ : Q₁ ∈ B₁ := (Finset.mem_sdiff.mp hQ₁).1
          have hQ₁notB₂ : Q₁ ∉ B₂ := (Finset.mem_sdiff.mp hQ₁).2
          have heU : e ∈ E_A ∪ E_L := Finset.mem_union_left _ (by
            rw [← hB₁.2.1, Finset.mem_biUnion]
            exact ⟨Q₁, hQ₁B₁, heQ₁⟩)
          rw [← hB₂.2.1, Finset.mem_biUnion] at heU
          rcases heU with ⟨Q₂, hQ₂B₂, heQ₂⟩
          refine ⟨Q₂, Finset.mem_sdiff.mpr ⟨hQ₂B₂, ?_⟩, heQ₂⟩
          intro hQ₂B₁
          have heq : Q₂ = Q₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hB₁.2.2 Q₂ hQ₂B₁ Q₁ hQ₁B₁ hne) heQ₂ heQ₁
          exact hQ₁notB₂ (heq ▸ hQ₂B₂)
        · have heU : e ∈ E_A ∪ E_L := Finset.mem_union_right _ heL
          rw [← hB₂.2.1, Finset.mem_biUnion] at heU
          rcases heU with ⟨Q₂, hQ₂B₂, heQ₂⟩
          refine ⟨Q₂, Finset.mem_sdiff.mpr ⟨hQ₂B₂, ?_⟩, heQ₂⟩
          intro hQ₂B₁
          have heA : e ∈ E_A := by
            rw [← hB₁.2.1, Finset.mem_biUnion]
            exact ⟨Q₂, hQ₂B₁, heQ₂⟩
          exact Finset.disjoint_left.mp hdisjLA heL heA
    · intro Q₁ h₁ Q₂ h₂ hne
      exact hB₂.2.2 Q₁ (Finset.mem_sdiff.mp h₁).1 Q₂ (Finset.mem_sdiff.mp h₂).1 hne
  exact ⟨hdisjT, hE₁sub, hdisjLE₁, hT₁, hT₂⟩

/-- Every clique in `T₂` containing an edge of a `K_q`-free graph `L` must contain a vertex
outside `V_L`, so `vertsOf E₁ \ V_L` is nonempty whenever `E_L` is nonempty. -/
lemma active_new_verts_nonempty {q : ℕ} (_hq : 2 ≤ q) {E_L E_A : Finset (Finset V)} {V_L : Finset V}
    {B₁ B₂ : Finset (Finset V)} (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L) :
    (vertsOf ((B₁ \ B₂).biUnion cliqueEdges) \ V_L).Nonempty := by
  have hAct := active_trade_of_absorber hAbs
  rcases hAct with ⟨_, hE₁sub, _, hT₁, hT₂⟩
  rcases hLne with ⟨e₀, he₀L⟩
  have he₀U : e₀ ∈ (B₁ \ B₂).biUnion cliqueEdges ∪ E_L := Finset.mem_union_right _ he₀L
  rw [← hT₂.2.1, Finset.mem_biUnion] at he₀U
  rcases he₀U with ⟨Q, hQT₂, he₀Q⟩
  have hQcard : Q.card = q := hT₂.1 Q hQT₂
  have hnotSub : ¬ cliqueEdges Q ⊆ E_L := hLfree Q hQcard
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨e₁, he₁Q, he₁notL⟩
  have he₁U : e₁ ∈ (B₁ \ B₂).biUnion cliqueEdges ∪ E_L := by
    rw [← hT₂.2.1, Finset.mem_biUnion]
    exact ⟨Q, hQT₂, he₁Q⟩
  have he₁E₁ : e₁ ∈ (B₁ \ B₂).biUnion cliqueEdges := by
    rcases Finset.mem_union.mp he₁U with h | h
    · exact h
    · exact absurd h he₁notL
  have hnotVL : ¬ (e₁ ⊆ V_L) := hAbs.2.2.2.1 e₁ (hE₁sub he₁E₁)
  rw [Finset.not_subset] at hnotVL
  rcases hnotVL with ⟨w, hwe₁, hwnotVL⟩
  exact ⟨w, Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e₁, he₁E₁, hwe₁⟩, hwnotVL⟩⟩

/-- If two disjoint `K_q`-decompositions `T₁, T₂` agree on all edges incident to vertex `v`,
then `v` belongs to the same number of cliques in `T₁` and `T₂`, and if `v` has positive degree
then that count is at least `2`. -/
lemma incCliques_eq_and_ge_two {q : ℕ} (hq : 2 ≤ q) {E₁ E₂ T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E₁ T₁) (hT₂ : IsKqDecomp q E₂ T₂)
    (hdisjT : Disjoint T₁ T₂) {v : V}
    (hinc : E₁.filter (fun e => v ∈ e) = E₂.filter (fun e => v ∈ e))
    (hpos : 0 < degOf E₁ v) :
    (incCliques T₁ v).card = (incCliques T₂ v).card ∧ 2 ≤ (incCliques T₁ v).card := by
  have hdegEq : degOf E₁ v = degOf E₂ v := congrArg Finset.card hinc
  rw [degOf_eq_mul_incCliques hT₁ v, degOf_eq_mul_incCliques hT₂ v] at hdegEq
  have hq1 : 0 < q - 1 := by omega
  have hcntEq : (incCliques T₁ v).card = (incCliques T₂ v).card :=
    Nat.eq_of_mul_eq_mul_left hq1 hdegEq
  refine ⟨hcntEq, ?_⟩
  have hge1 : 1 ≤ (incCliques T₁ v).card := by
    rw [degOf_eq_mul_incCliques hT₁ v] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  by_contra hlt
  have heq1 : (incCliques T₁ v).card = 1 := by omega
  have heq1' : (incCliques T₂ v).card = 1 := by omega
  obtain ⟨Q₁, hQ₁⟩ := Finset.card_eq_one.mp heq1
  obtain ⟨Q₂, hQ₂⟩ := Finset.card_eq_one.mp heq1'
  have hQ₁mem : Q₁ ∈ incCliques T₁ v := by rw [hQ₁]; simp
  have hQ₂mem : Q₂ ∈ incCliques T₂ v := by rw [hQ₂]; simp
  rw [incCliques, Finset.mem_filter] at hQ₁mem hQ₂mem
  have hQeq : Q₁ = Q₂ := by
    ext u
    by_cases huv : u = v
    · subst huv
      exact ⟨fun _ => hQ₂mem.2, fun _ => hQ₁mem.2⟩
    · constructor
      · intro hu₁
        have he₁ : ({v, u} : Finset V) ∈ E₁.filter (fun e => v ∈ e) := by
          refine Finset.mem_filter.mpr ⟨?_, by simp⟩
          rw [← hT₁.2.1, Finset.mem_biUnion]
          exact ⟨Q₁, hQ₁mem.1, pair_mem_cliqueEdges_iff.mpr ⟨hQ₁mem.2, hu₁, Ne.symm huv⟩⟩
        rw [hinc, Finset.mem_filter] at he₁
        have he₂ := he₁.1
        rw [← hT₂.2.1, Finset.mem_biUnion] at he₂
        rcases he₂ with ⟨Q', hQ'T₂, heQ'⟩
        have hvQ' : v ∈ Q' := (pair_mem_cliqueEdges_iff.mp heQ').1
        have huQ' : u ∈ Q' := (pair_mem_cliqueEdges_iff.mp heQ').2.1
        have hQ'eq : Q' = Q₂ := by
          have : Q' ∈ incCliques T₂ v := Finset.mem_filter.mpr ⟨hQ'T₂, hvQ'⟩
          rw [hQ₂, Finset.mem_singleton] at this
          exact this
        exact hQ'eq ▸ huQ'
      · intro hu₂
        have he₂ : ({v, u} : Finset V) ∈ E₂.filter (fun e => v ∈ e) := by
          refine Finset.mem_filter.mpr ⟨?_, by simp⟩
          rw [← hT₂.2.1, Finset.mem_biUnion]
          exact ⟨Q₂, hQ₂mem.1, pair_mem_cliqueEdges_iff.mpr ⟨hQ₂mem.2, hu₂, Ne.symm huv⟩⟩
        rw [← hinc, Finset.mem_filter] at he₂
        have he₁ := he₂.1
        rw [← hT₁.2.1, Finset.mem_biUnion] at he₁
        rcases he₁ with ⟨Q', hQ'T₁, heQ'⟩
        have hvQ' : v ∈ Q' := (pair_mem_cliqueEdges_iff.mp heQ').1
        have huQ' : u ∈ Q' := (pair_mem_cliqueEdges_iff.mp heQ').2.1
        have hQ'eq : Q' = Q₁ := by
          have : Q' ∈ incCliques T₁ v := Finset.mem_filter.mpr ⟨hQ'T₁, hvQ'⟩
          rw [hQ₁, Finset.mem_singleton] at this
          exact this
        exact hQ'eq ▸ huQ'
  exact Finset.disjoint_left.mp hdisjT hQ₁mem.1 (hQeq ▸ hQ₂mem.1)

lemma absorber_new_vert_incCliques {q : ℕ} (hq : 2 ≤ q) {E_L E_A : Finset (Finset V)} {V_L : Finset V}
    {B₁ B₂ : Finset (Finset V)} (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    {v : V} (hv : v ∈ vertsOf ((B₁ \ B₂).biUnion cliqueEdges) \ V_L) :
    (incCliques (B₁ \ B₂) v).card = (incCliques (B₂ \ B₁) v).card ∧
      2 ≤ (incCliques (B₁ \ B₂) v).card := by
  have hAct := active_trade_of_absorber hAbs
  rcases hAct with ⟨hdisjT, _, _, hT₁, hT₂⟩
  rw [Finset.mem_sdiff] at hv
  have hinc : ((B₁ \ B₂).biUnion cliqueEdges).filter (fun e => v ∈ e) =
      (((B₁ \ B₂).biUnion cliqueEdges) ∪ E_L).filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, hve⟩; exact ⟨Or.inl he, hve⟩
    · rintro ⟨he | heL, hve⟩
      · exact ⟨he, hve⟩
      · exfalso
        exact hv.2 (hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e, heL, hve⟩))
  exact incCliques_eq_and_ge_two hq hT₁ hT₂ hdisjT hinc (degOf_pos_of_mem_vertsOf hv.1)

lemma closedTrade_incCliques_ge_two {q : ℕ} (hq : 2 ≤ q) {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂)
    {v : V} (hv : v ∈ vertsOf E) :
    (incCliques T₁ v).card = (incCliques T₂ v).card ∧ 2 ≤ (incCliques T₁ v).card :=
  incCliques_eq_and_ge_two hq hT₁ hT₂ hdisjT rfl (degOf_pos_of_mem_vertsOf hv)

lemma cliqueAdj_symm {T₁ T₂ : Finset (Finset V)} {Q₁ Q₂ : Finset V}
    (h : cliqueAdj T₁ T₂ Q₁ Q₂) : cliqueAdj T₁ T₂ Q₂ Q₁ :=
  ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩

/-- Equivalence of minimality and edge-connectedness for simple closed `K_q`-trades:
a simple closed `K_q`-trade `(T₁, T₂)` is edge-connected iff it contains no proper nonempty
closed subtrade `(T₁', T₂')` with `T₁' ⊆ T₁` and `T₂' ⊆ T₂`. -/
theorem closedTrade_minimal_iff_edgeConnected {q : ℕ} (hq : 2 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) :
    IsEdgeConnected T₁ T₂ ↔
      ¬ ∃ T₁' T₂' : Finset (Finset V),
        T₁' ⊆ T₁ ∧ T₂' ⊆ T₂ ∧ T₁'.Nonempty ∧ T₁' ⊂ T₁ ∧
        IsClosedKqTrade q T₁' T₂' := by
  have hT₂ne : T₂.Nonempty := by
    have hEcard := card_edges_of_decomp hT₁
    have hEcard2 := card_edges_of_decomp hT₂
    have hpos : 0 < q.choose 2 := Nat.choose_pos hq
    have : T₁.card = T₂.card := Nat.eq_of_mul_eq_mul_right hpos (hEcard.symm.trans hEcard2)
    exact Finset.card_pos.mp (this ▸ Finset.card_pos.mpr hne)
  constructor
  · rintro hconn ⟨T₁', T₂', hsub₁, hsub₂, hne', hssub₁, _, _, E', hT₁', hT₂'⟩
    have hstep : ∀ {Q₁ Q₂}, cliqueAdj T₁ T₂ Q₁ Q₂ →
        (Q₁ ∈ T₁' ∪ T₂' ↔ Q₂ ∈ T₁' ∪ T₂') := by
      intro Q₁ Q₂ hadj
      obtain ⟨e, he₁, he₂⟩ := Finset.not_disjoint_iff.mp hadj.2.2
      have hQ₁in : Q₁ ∈ T₁' ∪ T₂' ↔ e ∈ E' := by
        constructor
        · intro hQ₁'
          rcases Finset.mem_union.mp hQ₁' with h1 | h2
          · rw [← hT₁'.2.1, Finset.mem_biUnion]; exact ⟨Q₁, h1, he₁⟩
          · rw [← hT₂'.2.1, Finset.mem_biUnion]; exact ⟨Q₁, h2, he₁⟩
        · intro heE'
          rcases Finset.mem_union.mp hadj.1 with h1 | h2
          · rw [← hT₁'.2.1, Finset.mem_biUnion] at heE'
            rcases heE' with ⟨R, hR, heR⟩
            have heq : R = Q₁ := by
              by_contra hneR
              exact Finset.disjoint_left.mp (hT₁.2.2 R (hsub₁ hR) Q₁ h1 hneR) heR he₁
            exact Finset.mem_union_left _ (heq ▸ hR)
          · rw [← hT₂'.2.1, Finset.mem_biUnion] at heE'
            rcases heE' with ⟨R, hR, heR⟩
            have heq : R = Q₁ := by
              by_contra hneR
              exact Finset.disjoint_left.mp (hT₂.2.2 R (hsub₂ hR) Q₁ h2 hneR) heR he₁
            exact Finset.mem_union_right _ (heq ▸ hR)
      have hQ₂in : Q₂ ∈ T₁' ∪ T₂' ↔ e ∈ E' := by
        constructor
        · intro hQ₂'
          rcases Finset.mem_union.mp hQ₂' with h1 | h2
          · rw [← hT₁'.2.1, Finset.mem_biUnion]; exact ⟨Q₂, h1, he₂⟩
          · rw [← hT₂'.2.1, Finset.mem_biUnion]; exact ⟨Q₂, h2, he₂⟩
        · intro heE'
          rcases Finset.mem_union.mp hadj.2.1 with h1 | h2
          · rw [← hT₁'.2.1, Finset.mem_biUnion] at heE'
            rcases heE' with ⟨R, hR, heR⟩
            have heq : R = Q₂ := by
              by_contra hneR
              exact Finset.disjoint_left.mp (hT₁.2.2 R (hsub₁ hR) Q₂ h1 hneR) heR he₂
            exact Finset.mem_union_left _ (heq ▸ hR)
          · rw [← hT₂'.2.1, Finset.mem_biUnion] at heE'
            rcases heE' with ⟨R, hR, heR⟩
            have heq : R = Q₂ := by
              by_contra hneR
              exact Finset.disjoint_left.mp (hT₂.2.2 R (hsub₂ hR) Q₂ h2 hneR) heR he₂
            exact Finset.mem_union_right _ (heq ▸ hR)
      exact hQ₁in.trans hQ₂in.symm
    obtain ⟨Q₀, hQ₀⟩ := hne'
    obtain ⟨Q₁, hQ₁T₁, hQ₁not⟩ := Finset.exists_of_ssubset hssub₁
    have hreach := hconn Q₀ (Finset.mem_union_left _ (hsub₁ hQ₀))
      Q₁ (Finset.mem_union_left _ hQ₁T₁)
    have hmem : Q₁ ∈ T₁' ∪ T₂' := by
      have : ∀ {A B}, Relation.ReflTransGen (cliqueAdj T₁ T₂) A B →
          A ∈ T₁' ∪ T₂' → B ∈ T₁' ∪ T₂' := by
        intro A B hr hA
        induction hr with
        | refl => exact hA
        | tail _ hadj ih => exact (hstep hadj).mp ih
      exact this hreach (Finset.mem_union_left _ hQ₀)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hQ₁not h1
    · exact Finset.disjoint_left.mp hdisjT hQ₁T₁ (hsub₂ h2)
  · intro hmin
    by_contra hnotconn
    unfold IsEdgeConnected at hnotconn
    push Not at hnotconn
    rcases hnotconn with ⟨Q₀, hQ₀, Q₁, hQ₁, hnotreach⟩
    classical
    let C : Finset (Finset V) :=
      (T₁ ∪ T₂).filter (fun Q => Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₀ Q)
    let T₁' := T₁.filter (fun Q => Q ∈ C)
    let T₂' := T₂.filter (fun Q => Q ∈ C)
    have hC_closed : ∀ {A B}, A ∈ C → cliqueAdj T₁ T₂ A B → B ∈ C := by
      intro A B hA hadj
      rw [Finset.mem_filter] at hA ⊢
      exact ⟨hadj.2.1, Relation.ReflTransGen.tail hA.2 hadj⟩
    have hEeq : T₁'.biUnion cliqueEdges = T₂'.biUnion cliqueEdges := by
      ext e
      simp only [Finset.mem_biUnion, T₁', T₂', Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨hAT₁, hAC⟩, heA⟩
        have heE : e ∈ E := by rw [← hT₁.2.1, Finset.mem_biUnion]; exact ⟨A, hAT₁, heA⟩
        rw [← hT₂.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨B, hBT₂, heB⟩
        have hadj : cliqueAdj T₁ T₂ A B :=
          ⟨Finset.mem_union_left _ hAT₁, Finset.mem_union_right _ hBT₂,
           Finset.not_disjoint_iff.mpr ⟨e, heA, heB⟩⟩
        exact ⟨B, ⟨hBT₂, hC_closed hAC hadj⟩, heB⟩
      · rintro ⟨B, ⟨hBT₂, hBC⟩, heB⟩
        have heE : e ∈ E := by rw [← hT₂.2.1, Finset.mem_biUnion]; exact ⟨B, hBT₂, heB⟩
        rw [← hT₁.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨A, hAT₁, heA⟩
        have hadj : cliqueAdj T₁ T₂ B A :=
          ⟨Finset.mem_union_right _ hBT₂, Finset.mem_union_left _ hAT₁,
           Finset.not_disjoint_iff.mpr ⟨e, heB, heA⟩⟩
        exact ⟨A, ⟨hAT₁, hC_closed hBC hadj⟩, heA⟩
    have hQ₀C : Q₀ ∈ C := Finset.mem_filter.mpr ⟨hQ₀, Relation.ReflTransGen.refl⟩
    have hQ₁notC : Q₁ ∉ C := fun h => hnotreach (Finset.mem_filter.mp h).2
    have hT₁'ne : T₁'.Nonempty := by
      have hpos : 0 < (cliqueEdges Q₀).card := by
        rw [card_cliqueEdges]
        rcases Finset.mem_union.mp hQ₀ with h1 | h2
        · rw [hT₁.1 Q₀ h1]; exact Nat.choose_pos hq
        · rw [hT₂.1 Q₀ h2]; exact Nat.choose_pos hq
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_union.mp hQ₀ with h1 | h2
      · exact ⟨Q₀, Finset.mem_filter.mpr ⟨h1, hQ₀C⟩⟩
      · have he₂ : e ∈ T₂'.biUnion cliqueEdges :=
          Finset.mem_biUnion.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨h2, hQ₀C⟩, he⟩
        rw [← hEeq, Finset.mem_biUnion] at he₂
        rcases he₂ with ⟨A, hA, _⟩
        exact ⟨A, hA⟩
    have hT₁'ssub : T₁' ⊂ T₁ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      rcases Finset.mem_union.mp hQ₁ with h1 | h2
      · have : Q₁ ∈ T₁' := heq ▸ h1
        exact hQ₁notC (Finset.mem_filter.mp this).2
      · have hpos : 0 < (cliqueEdges Q₁).card := by
          rw [card_cliqueEdges, hT₂.1 Q₁ h2]; exact Nat.choose_pos hq
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        have heE : e ∈ E := by rw [← hT₂.2.1, Finset.mem_biUnion]; exact ⟨Q₁, h2, he⟩
        rw [← hT₁.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨A, hAT₁, heA⟩
        have hAC : A ∈ C := (Finset.mem_filter.mp (heq ▸ hAT₁)).2
        have hadj : cliqueAdj T₁ T₂ A Q₁ :=
          ⟨Finset.mem_union_left _ hAT₁, Finset.mem_union_right _ h2,
           Finset.not_disjoint_iff.mpr ⟨e, heA, he⟩⟩
        exact hQ₁notC (hC_closed hAC hadj)
    refine hmin ⟨T₁', T₂', Finset.filter_subset _ _, Finset.filter_subset _ _, hT₁'ne, hT₁'ssub, ?_⟩
    refine ⟨hT₁'ne, Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjT,
      T₁'.biUnion cliqueEdges, ?_, ?_⟩
    · refine ⟨fun Q hQ => hT₁.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
      intro A hA B hB hneAB
      exact hT₁.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hneAB
    · refine ⟨fun Q hQ => hT₂.1 Q (Finset.mem_filter.mp hQ).1, hEeq.symm, ?_⟩
      intro A hA B hB hneAB
      exact hT₂.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hneAB

end BasicLemmas

section BipartiteCirculant

/-- Explicit connected `(q - 1)`-regular bipartite `K_q`-free `K_q`-divisible graph `L(q, m)`
on `Fin (m * q) ⊕ Fin (m * q)` (`2 * m * q` vertices), with edges
`{inl i, inr (i + r mod (m * q))}` for `0 ≤ r < q - 1`. -/
def bipCircEdges (q m : ℕ) (hq : 3 ≤ q) (hm : 1 ≤ m) :
    Finset (Finset (Fin (m * q) ⊕ Fin (m * q))) :=
  have hN : 0 < m * q := Nat.mul_pos hm (by omega)
  (Finset.univ (α := Fin (m * q)) ×ˢ Finset.range (q - 1)).image fun p =>
    ({Sum.inl p.1, Sum.inr ⟨(p.1.1 + p.2) % (m * q), Nat.mod_lt _ hN⟩} :
      Finset (Fin (m * q) ⊕ Fin (m * q)))

lemma bipCircEdges_properties (q m : ℕ) (hq : 3 ≤ q) (hm : 1 ≤ m) :
    let E := bipCircEdges q m hq hm
    IsSimpleEdgeSet E ∧
    E.card = (q - 1) * (m * q) ∧
    (q.choose 2 ∣ E.card) ∧
    (∀ v : Fin (m * q) ⊕ Fin (m * q), degOf E v = q - 1) ∧
    IsKqFree q E ∧
    IsGraphConnectedOn E Finset.univ := by
  intro E
  have hN : 0 < m * q := Nat.mul_pos hm (by omega)
  have hq1_le_N : q - 1 ≤ m * q := by
    have : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm
    omega
  have hpair_ne : ∀ (a b : Fin (m * q)), (Sum.inl a : Fin (m * q) ⊕ Fin (m * q)) ≠ Sum.inr b :=
    fun _ _ h => by cases h
  have hpair_eq : ∀ {a₁ a₂ b₁ b₂ : Fin (m * q)},
      ({Sum.inl a₁, Sum.inr b₁} : Finset (Fin (m * q) ⊕ Fin (m * q))) =
      {Sum.inl a₂, Sum.inr b₂} ↔ a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂
    constructor
    · intro h
      have h1 : (Sum.inl a₁ : Fin (m * q) ⊕ Fin (m * q)) ∈
          ({Sum.inl a₂, Sum.inr b₂} : Finset (Fin (m * q) ⊕ Fin (m * q))) := by rw [← h]; simp
      have h2 : (Sum.inr b₁ : Fin (m * q) ⊕ Fin (m * q)) ∈
          ({Sum.inl a₂, Sum.inr b₂} : Finset (Fin (m * q) ⊕ Fin (m * q))) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  -- Injectivity of the edge parametrization
  have hinj : Set.InjOn (fun p : Fin (m * q) × ℕ =>
      ({Sum.inl p.1, Sum.inr ⟨(p.1.1 + p.2) % (m * q), Nat.mod_lt _ hN⟩} :
        Finset (Fin (m * q) ⊕ Fin (m * q))))
      ↑((Finset.univ : Finset (Fin (m * q))) ×ˢ Finset.range (q - 1)) := by
    rintro ⟨i₁, r₁⟩ h₁ ⟨i₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    obtain ⟨hi, hmod⟩ := hpair_eq.mp heq
    subst hi
    have hval : (i₁.1 + r₁) % (m * q) = (i₁.1 + r₂) % (m * q) := congrArg Fin.val hmod
    have hr : r₁ = r₂ := by
      have hlt₁ : r₁ < m * q := lt_of_lt_of_le h₁.2 hq1_le_N
      have hlt₂ : r₂ < m * q := lt_of_lt_of_le h₂.2 hq1_le_N
      have h1' : (i₁.1 + r₁) % (m * q) = (i₁.1 + r₂) % (m * q) := hval
      -- Cancel i₁ modulo m*q via Nat.ModEq
      have hme : i₁.1 + r₁ ≡ i₁.1 + r₂ [MOD (m * q)] := h1'
      have hme' : r₁ ≡ r₂ [MOD (m * q)] := Nat.ModEq.add_left_cancel' i₁.1 hme
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hme'
      exact hme'
    exact Prod.ext rfl hr
  have hsimple : IsSimpleEdgeSet E := by
    intro e he
    simp only [E, bipCircEdges, Finset.mem_image] at he
    rcases he with ⟨p, _, rfl⟩
    exact Finset.card_pair (hpair_ne _ _)
  have hcard : E.card = (q - 1) * (m * q) := by
    simp only [E, bipCircEdges]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_range, Nat.mul_comm]
  have hdiv : q.choose 2 ∣ E.card := by
    rw [hcard]
    refine ⟨2 * m, ?_⟩
    have h2c : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have : 2 * ((q - 1) * (m * q)) = 2 * (q.choose 2 * (2 * m)) := by
      calc 2 * ((q - 1) * (m * q))
          = (q * (q - 1)) * (2 * m) := by ring
        _ = (2 * q.choose 2) * (2 * m) := by rw [← h2c]
        _ = 2 * (q.choose 2 * (2 * m)) := by ring
    omega
  have hdeg : ∀ v : Fin (m * q) ⊕ Fin (m * q), degOf E v = q - 1 := by
    intro v
    cases v with
    | inl i =>
      unfold degOf
      have hfilt : E.filter (fun e => Sum.inl i ∈ e) =
          (Finset.range (q - 1)).image (fun r =>
            ({Sum.inl i, Sum.inr ⟨(i.1 + r) % (m * q), Nat.mod_lt _ hN⟩} :
              Finset (Fin (m * q) ⊕ Fin (m * q)))) := by
        ext e
        simp only [E, bipCircEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨j, r⟩, hr, rfl⟩, hi⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
            or_false] at hi
          subst hi
          exact ⟨r, hr, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨⟨⟨i, r⟩, hr, rfl⟩, by simp⟩
      rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ heq
      have h := hinj (x₁ := (i, r₁)) (x₂ := (i, r₂))
        (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ i, hr₁⟩))
        (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ i, hr₂⟩)) heq
      exact congrArg Prod.snd h
    | inr j =>
      unfold degOf
      have hfilt : E.filter (fun e => Sum.inr j ∈ e) =
          (Finset.range (q - 1)).image (fun r =>
            ({Sum.inl ⟨(j.1 + m * q - r) % (m * q), Nat.mod_lt _ hN⟩, Sum.inr j} :
              Finset (Fin (m * q) ⊕ Fin (m * q)))) := by
        ext e
        simp only [E, bipCircEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨i, r⟩, hr, rfl⟩, hj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
            false_or] at hj
          refine ⟨r, hr, ?_⟩
          rw [hpair_eq]
          refine ⟨?_, hj⟩
          apply Fin.ext
          have hjval : j.1 = (i.1 + r) % (m * q) := congrArg Fin.val hj
          have hle : r ≤ j.1 + m * q := by omega
          have hme1 : j.1 + m * q ≡ i.1 + r [MOD (m * q)] := by
            rw [Nat.ModEq, Nat.add_mod_right, hjval, Nat.mod_mod]
          have hme2 : (j.1 + m * q - r) + r ≡ i.1 + r [MOD (m * q)] := by
            rwa [Nat.sub_add_cancel hle]
          have hme3 : j.1 + m * q - r ≡ i.1 [MOD (m * q)] :=
            Nat.ModEq.add_right_cancel' r hme2
          rw [Nat.ModEq, Nat.mod_eq_of_lt i.2] at hme3
          exact hme3
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨⟨⟨(j.1 + m * q - r) % (m * q), Nat.mod_lt _ hN⟩, r⟩, hr, ?_⟩, by simp⟩
          rw [hpair_eq]
          refine ⟨rfl, ?_⟩
          apply Fin.ext
          have hle : r ≤ j.1 + m * q := by omega
          have hme : ((j.1 + m * q - r) % (m * q) + r) % (m * q) =
              ((j.1 + m * q - r) + r) % (m * q) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp only
          rw [hme, Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have h1 : (j.1 + m * q - r₁) % (m * q) = (j.1 + m * q - r₂) % (m * q) :=
        congrArg Fin.val (hpair_eq.mp heq).1
      have hle₁ : r₁ ≤ j.1 + m * q := by omega
      have hle₂ : r₂ ≤ j.1 + m * q := by omega
      have hme : (j.1 + m * q - r₁) + (r₁ + r₂) ≡ (j.1 + m * q - r₂) + (r₁ + r₂) [MOD (m * q)] :=
        Nat.ModEq.add_right (r₁ + r₂) h1
      have hleft : (j.1 + m * q - r₁) + (r₁ + r₂) = (j.1 + m * q) + r₂ := by omega
      have hright : (j.1 + m * q - r₂) + (r₁ + r₂) = (j.1 + m * q) + r₁ := by omega
      rw [hleft, hright] at hme
      have hme' : r₂ ≡ r₁ [MOD (m * q)] := Nat.ModEq.add_left_cancel' (j.1 + m * q) hme
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le hr₂ hq1_le_N),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hr₁ hq1_le_N)] at hme'
      exact hme'.symm
  have hfree : IsKqFree q E := by
    intro Q hQ hsub
    -- Since E is bipartite, no 3 vertices can form a triangle (q >= 3)
    have hge3 : 3 ≤ Q.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (Q.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbQ : b ∈ Q := (Finset.mem_erase.mp hb).2
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < ((Q.erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcQ : c ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hbip : ∀ u v, ({u, v} : Finset _) ∈ E → (u.isLeft ≠ v.isLeft) := by
      intro u v huv
      have hcard2 : ({u, v} : Finset _).card = 2 := hsimple _ huv
      have hne : u ≠ v := by
        intro h; subst h; simp at hcard2
      simp only [E, bipCircEdges, Finset.mem_image] at huv
      rcases huv with ⟨p, _, hp⟩
      have hu : u ∈ ({Sum.inl p.1, Sum.inr ⟨(p.1.1 + p.2) % (m * q), Nat.mod_lt _ hN⟩} : Finset _) := by
        rw [hp]; simp
      have hv : v ∈ ({Sum.inl p.1, Sum.inr ⟨(p.1.1 + p.2) % (m * q), Nat.mod_lt _ hN⟩} : Finset _) := by
        rw [hp]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · simp
      · simp
      · exact absurd rfl hne
    have habE := hsub (pair_mem_cliqueEdges_iff.mpr ⟨ha, hbQ, hba.symm⟩)
    have hbcE := hsub (pair_mem_cliqueEdges_iff.mpr ⟨hbQ, hcQ, hcb.symm⟩)
    have hacE := hsub (pair_mem_cliqueEdges_iff.mpr ⟨ha, hcQ, hca.symm⟩)
    have h1' := hbip a b habE
    have h2' := hbip b c hbcE
    have h3' := hbip a c hacE
    cases haL : a.isLeft <;> cases hbL : b.isLeft <;> cases hcL : c.isLeft <;> simp_all
  have hconn : IsGraphConnectedOn E Finset.univ := by
    -- Every inl i is adjacent to inr i (r=0) and inr (i+1 mod N) (r=1), since q >= 3 => 1 < q - 1!
    have hadj0 : ∀ i : Fin (m * q), edgeAdj E (Sum.inl i) (Sum.inr i) := by
      intro i
      unfold edgeAdj
      simp only [E, bipCircEdges, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨⟨i, 0⟩, by omega, ?_⟩
      rw [hpair_eq]
      exact ⟨rfl, Fin.ext (by simp [Nat.mod_eq_of_lt i.2])⟩
    have hadj1 : ∀ i : Fin (m * q),
        edgeAdj E (Sum.inl i) (Sum.inr ⟨(i.1 + 1) % (m * q), Nat.mod_lt _ hN⟩) := by
      intro i
      unfold edgeAdj
      simp only [E, bipCircEdges, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨⟨i, 1⟩, by omega, rfl⟩
    have hsymm : ∀ u v, edgeAdj E u v → edgeAdj E v u := by
      intro u v h
      unfold edgeAdj at h ⊢
      rwa [Finset.pair_comm]
    -- Reachability from inl 0 to any inl ⟨k, hk⟩ by induction on k
    have hreachL : ∀ k (hk : k < m * q),
        Relation.ReflTransGen (edgeAdj E) (Sum.inl ⟨0, hN⟩) (Sum.inl ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have hk' : k < m * q := by omega
        have hstep1 := hadj1 ⟨k, hk'⟩
        have hmod : (k + 1) % (m * q) = k + 1 := Nat.mod_eq_of_lt hk
        have hstep1' : edgeAdj E (Sum.inl ⟨k, hk'⟩) (Sum.inr ⟨k + 1, hk⟩) := by
          convert hstep1 using 2
          exact Fin.ext hmod.symm
        have hstep2 := hsymm _ _ (hadj0 ⟨k + 1, hk⟩)
        exact (ih hk').tail hstep1' |>.tail hstep2
    have hreachAll : ∀ v : Fin (m * q) ⊕ Fin (m * q),
        Relation.ReflTransGen (edgeAdj E) (Sum.inl ⟨0, hN⟩) v := by
      intro v
      cases v with
      | inl i => exact hreachL i.1 i.2
      | inr j => exact (hreachL j.1 j.2).tail (hadj0 j)
    have hsymmRT : ∀ {u v}, Relation.ReflTransGen (edgeAdj E) u v →
        Relation.ReflTransGen (edgeAdj E) v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih
    intro u _ v _
    exact (hsymmRT (hreachAll u)).trans (hreachAll v)
  exact ⟨hsimple, hcard, hdiv, hdeg, hfree, hconn⟩

end BipartiteCirculant

section DoublingReduction

variable {V : Type*} [DecidableEq V]

/-- **Doubling Reduction Theorem:**
Suppose every edge-connected simple closed `K_q`-trade on `Fin 2 × V` satisfies `e + C_q ≥ q * v`.
Then for any connected `(q - 1)`-regular `K_q`-free graph `E_L` on `V_L` (`E_L.Nonempty`) and any
`K_q`-absorber `(E_A, B₁, B₂)` of `(E_L, V_L)`, there exists an active subgraph `E_H ⊆ E_A` with
nonempty `U = vertsOf E_H \ V_L` such that
`2 * E_H.card + E_L.card + C_q ≥ q * (2 * U.card + V_L.card)`,
and hence `4 * E_H.card + 2 * C_q ≥ 4 * q * U.card + (q + 1) * V_L.card`. -/
theorem doubling_reduction {q C_q : ℕ} (hq : 3 ≤ q)
    (hBound : ∀ (D₁ D₂ E_G : Finset (Finset (Fin 2 × V))),
      IsClosedKqTrade q D₁ D₂ →
      IsKqDecomp q E_G D₁ →
      IsEdgeConnected D₁ D₂ →
      q * (vertsOf E_G).card ≤ E_G.card + C_q)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = q - 1)
    (hLconn : IsGraphConnectedOn E_L V_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      4 * q * (vertsOf E_H \ V_L).card + (q + 1) * V_L.card ≤ 4 * E_H.card + 2 * C_q := by
  classical
  have hAct := active_trade_of_absorber hAbs
  rcases hAct with ⟨hdisjT, hE₁sub, hdisjLE₁, hT₁, hT₂⟩
  set T₁ := B₁ \ B₂
  set T₂ := B₂ \ B₁
  set E₁ := T₁.biUnion cliqueEdges
  -- Pick a starting clique Q₀ ∈ T₂ covering some edge e₀ ∈ E_L
  obtain ⟨e₀, he₀L⟩ := hLne
  have he₀U : e₀ ∈ E₁ ∪ E_L := Finset.mem_union_right _ he₀L
  rw [← hT₂.2.1, Finset.mem_biUnion] at he₀U
  obtain ⟨Q₀, hQ₀T₂, he₀Q₀⟩ := he₀U
  -- Connected component comp of Q₀ in the clique-edge graph of (T₁, T₂)
  let comp : Finset (Finset V) :=
    (T₁ ∪ T₂).filter (fun Q => Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₀ Q)
  let S₁ := T₁.filter (fun Q => Q ∈ comp)
  let S₂ := T₂.filter (fun Q => Q ∈ comp)
  let E_H := S₁.biUnion cliqueEdges
  let E_2c := S₂.biUnion cliqueEdges
  let L_c := E_L.filter (fun e => e ∈ E_2c)
  have hcomp_closed : ∀ {A B}, A ∈ comp → cliqueAdj T₁ T₂ A B → B ∈ comp := by
    intro A B hA hadj
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hadj.2.1, Relation.ReflTransGen.tail hA.2 hadj⟩
  have hS₁decomp : IsKqDecomp q E_H S₁ := by
    refine ⟨fun Q hQ => hT₁.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hneAB
    exact hT₁.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hneAB
  have hS₂decomp : IsKqDecomp q E_2c S₂ := by
    refine ⟨fun Q hQ => hT₂.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hneAB
    exact hT₂.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hneAB
  have hE_H_sub_E₁ : E_H ⊆ E₁ := by
    intro e he
    rw [Finset.mem_biUnion] at he ⊢
    rcases he with ⟨Q, hQ, heQ⟩
    exact ⟨Q, (Finset.mem_filter.mp hQ).1, heQ⟩
  have hE_H_sub_EA : E_H ⊆ E_A := hE_H_sub_E₁.trans hE₁sub
  have hdisj_EH_L : Disjoint E_H E_L := Disjoint.mono_left hE_H_sub_E₁ hdisjLE₁.symm
  -- E_2c = E_H ∪ L_c
  have hE2c_eq : E_2c = E_H ∪ L_c := by
    ext e
    simp only [Finset.mem_union, L_c, Finset.mem_filter]
    constructor
    · intro he2
      have heU : e ∈ E₁ ∪ E_L := by
        rw [Finset.mem_biUnion] at he2
        rcases he2 with ⟨Q, hQ, heQ⟩
        rw [← hT₂.2.1, Finset.mem_biUnion]
        exact ⟨Q, (Finset.mem_filter.mp hQ).1, heQ⟩
      rcases Finset.mem_union.mp heU with he₁ | heL
      · left
        rw [Finset.mem_biUnion] at he2
        rcases he2 with ⟨B, hBS₂, heB⟩
        rw [← hT₁.2.1, Finset.mem_biUnion] at he₁
        rcases he₁ with ⟨A, hAT₁, heA⟩
        have hadj : cliqueAdj T₁ T₂ B A :=
          ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hBS₂).1,
           Finset.mem_union_left _ hAT₁,
           Finset.not_disjoint_iff.mpr ⟨e, heB, heA⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨A, Finset.mem_filter.mpr ⟨hAT₁, hcomp_closed (Finset.mem_filter.mp hBS₂).2 hadj⟩, heA⟩
      · exact Or.inr ⟨heL, he2⟩
    · rintro (heH | ⟨_, he2⟩)
      · rw [Finset.mem_biUnion] at heH
        rcases heH with ⟨A, hAS₁, heA⟩
        have heU : e ∈ E₁ ∪ E_L := Finset.mem_union_left _ (by
          rw [← hT₁.2.1, Finset.mem_biUnion]
          exact ⟨A, (Finset.mem_filter.mp hAS₁).1, heA⟩)
        rw [← hT₂.2.1, Finset.mem_biUnion] at heU
        rcases heU with ⟨B, hBT₂, heB⟩
        have hadj : cliqueAdj T₁ T₂ A B :=
          ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hAS₁).1,
           Finset.mem_union_right _ hBT₂,
           Finset.not_disjoint_iff.mpr ⟨e, heA, heB⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨B, Finset.mem_filter.mpr ⟨hBT₂, hcomp_closed (Finset.mem_filter.mp hAS₁).2 hadj⟩, heB⟩
      · exact he2
  -- Show L_c = E_L using (q - 1)-regularity and connectedness of E_L on V_L!
  have hQ₀c : Q₀ ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hQ₀T₂, Relation.ReflTransGen.refl⟩
  have he₀Lc : e₀ ∈ L_c := Finset.mem_filter.mpr ⟨he₀L,
    Finset.mem_biUnion.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀T₂, hQ₀c⟩, he₀Q₀⟩⟩
  have hdegLc_dichot : ∀ v ∈ V_L, degOf L_c v = 0 ∨ degOf L_c v = q - 1 := by
    intro v hv
    have hdisjHLc : Disjoint E_H L_c := Disjoint.mono_right (Finset.filter_subset _ _) hdisj_EH_L
    have hdeg_add : degOf E_2c v = degOf E_H v + degOf L_c v := by
      rw [hE2c_eq, degOf_union_disjoint hdisjHLc v]
    have hdiv : q - 1 ∣ degOf L_c v := by
      rw [degOf_eq_mul_incCliques hS₂decomp v, degOf_eq_mul_incCliques hS₁decomp v] at hdeg_add
      refine ⟨(incCliques S₂ v).card - (incCliques S₁ v).card, ?_⟩
      have hle : (incCliques S₁ v).card ≤ (incCliques S₂ v).card := by
        have : (q - 1) * (incCliques S₁ v).card ≤ (q - 1) * (incCliques S₂ v).card := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      rw [Nat.mul_sub_left_distrib]
      omega
    have hle : degOf L_c v ≤ q - 1 := by
      calc degOf L_c v ≤ degOf E_L v :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ = q - 1 := hLreg v hv
    rcases hdiv with ⟨k, hk⟩
    rcases k with _ | k
    · left; omega
    · right
      have hq1pos : 1 ≤ q - 1 := by omega
      have : k = 0 := by nlinarith
      subst this; omega
  have hLc_eq : L_c = E_L := by
    -- Pick a vertex v₀ ∈ e₀ (so v₀ ∈ V_L and degOf L_c v₀ > 0)
    obtain ⟨v₀, hv₀e₀⟩ := Finset.card_pos.mp (by rw [hAbs.1 e₀ he₀L]; omega : 0 < e₀.card)
    have hv₀VL : v₀ ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e₀, he₀L, hv₀e₀⟩)
    have hv₀deg : degOf L_c v₀ = q - 1 := by
      have hpos : 0 < degOf L_c v₀ := Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀Lc, hv₀e₀⟩⟩
      rcases hdegLc_dichot v₀ hv₀VL with h0 | hq1
      · omega
      · exact hq1
    have hall : ∀ v ∈ V_L, degOf L_c v = q - 1 := by
      intro v hv
      have hreach := hLconn v₀ hv₀VL v hv
      induction hreach with
      | refl => exact hv₀deg
      | @tail a b _ hab ih =>
        have haVL : a ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨{a, b}, hab, by simp⟩)
        have hbVL : b ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨{a, b}, hab, by simp⟩)
        have hda : degOf L_c a = q - 1 := ih haVL
        -- Since L_c ⊆ E_L and degOf L_c a = degOf E_L a, EVERY edge of E_L at a lies in L_c!
        have hfilt_eq : L_c.filter (fun e => a ∈ e) = E_L.filter (fun e => a ∈ e) := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          · change degOf E_L a ≤ degOf L_c a
            rw [hLreg a haVL, hda]
        have habLc : ({a, b} : Finset V) ∈ L_c := by
          have : ({a, b} : Finset V) ∈ E_L.filter (fun e => a ∈ e) :=
            Finset.mem_filter.mpr ⟨hab, by simp⟩
          rw [← hfilt_eq, Finset.mem_filter] at this
          exact this.1
        have hposb : 0 < degOf L_c b :=
          Finset.card_pos.mpr ⟨{a, b}, Finset.mem_filter.mpr ⟨habLc, by simp⟩⟩
        rcases hdegLc_dichot b hbVL with h0 | hq1
        · omega
        · exact hq1
    -- Since every vertex in V_L has degOf L_c v = degOf E_L v and L_c ⊆ E_L, L_c = E_L!
    ext e
    constructor
    · intro he; exact (Finset.mem_filter.mp he).1
    · intro he
      obtain ⟨a, hae⟩ := Finset.card_pos.mp (by rw [hAbs.1 e he]; omega : 0 < e.card)
      have haVL : a ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e, he, hae⟩)
      have hfilt_eq : L_c.filter (fun f => a ∈ f) = E_L.filter (fun f => a ∈ f) := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        · change degOf E_L a ≤ degOf L_c a
          rw [hLreg a haVL, hall a haVL]
      have : e ∈ L_c.filter (fun f => a ∈ f) := by
        rw [hfilt_eq]
        exact Finset.mem_filter.mpr ⟨he, hae⟩
      exact (Finset.mem_filter.mp this).1
  rw [hLc_eq] at hE2c_eq
  -- U = vertsOf E_H \ V_L is nonempty!
  have hUne : (vertsOf E_H \ V_L).Nonempty := by
    have hnotSub : ¬ cliqueEdges Q₀ ⊆ E_L := hLfree Q₀ (hT₂.1 Q₀ hQ₀T₂)
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨e₁, he₁Q₀, he₁notL⟩
    have he₁E2 : e₁ ∈ E_2c :=
      Finset.mem_biUnion.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀T₂, hQ₀c⟩, he₁Q₀⟩
    rw [hE2c_eq, Finset.mem_union] at he₁E2
    have he₁EH : e₁ ∈ E_H := he₁E2.resolve_right he₁notL
    have hnotVL : ¬ (e₁ ⊆ V_L) := hAbs.2.2.2.1 e₁ (hE_H_sub_EA he₁EH)
    rw [Finset.not_subset] at hnotVL
    rcases hnotVL with ⟨w, hwe₁, hwnotVL⟩
    exact ⟨w, Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e₁, he₁EH, hwe₁⟩, hwnotVL⟩⟩
  -- Now construct the doubled graph G on Fin 2 × V:
  -- copy (k : Fin 2) maps v ∈ V_L to (0, v) and v ∉ V_L to (k, v).
  let emb (k : Fin 2) (v : V) : Fin 2 × V := if v ∈ V_L then (0, v) else (k, v)
  have hemb_inj : ∀ k, Function.Injective (emb k) := by
    intro k u v h
    simp only [emb] at h
    split_ifs at h with hu hv hv
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd h
  let liftSet (k : Fin 2) (S : Finset V) : Finset (Fin 2 × V) := S.image (emb k)
  have hlift_card : ∀ k S, (liftSet k S).card = S.card :=
    fun k S => Finset.card_image_of_injective S (hemb_inj k)
  have hlift_cliqueEdges : ∀ k (Q : Finset V),
      cliqueEdges (liftSet k Q) = (cliqueEdges Q).image (liftSet k) := by
    intro k Q
    ext f
    simp only [cliqueEdges, Finset.mem_powersetCard, Finset.mem_image, liftSet]
    constructor
    · rintro ⟨hfsub, hfcard⟩
      refine ⟨Q.filter (fun v => emb k v ∈ f), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · have himg : (Q.filter (fun v => emb k v ∈ f)).image (emb k) = f := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨v, ⟨_, hvf⟩, rfl⟩; exact hvf
          · intro hxf
            have hxQ := hfsub hxf
            rw [Finset.mem_image] at hxQ
            rcases hxQ with ⟨v, hvQ, rfl⟩
            exact ⟨v, ⟨hvQ, hxf⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ (hemb_inj k), himg, hfcard]
      · ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hvf⟩, rfl⟩; exact hvf
        · intro hxf
          have hxQ := hfsub hxf
          rw [Finset.mem_image] at hxQ
          rcases hxQ with ⟨v, hvQ, rfl⟩
          exact ⟨v, ⟨hvQ, hxf⟩, rfl⟩
    · rintro ⟨e, ⟨hesub, hecard⟩, rfl⟩
      exact ⟨Finset.image_subset_image hesub, by rw [Finset.card_image_of_injective _ (hemb_inj k), hecard]⟩
  have hlift_edge_eq_L : ∀ e ∈ E_L, liftSet 1 e = liftSet 0 e := by
    intro e he
    ext x
    simp only [liftSet, Finset.mem_image, emb]
    constructor <;> rintro ⟨v, hve, rfl⟩ <;>
      exact ⟨v, hve, by have hvL := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e, he, hve⟩); simp [hvL]⟩
  have hlift_edge_disj_01 : ∀ e₁ ∈ E_H, ∀ e₂ ∈ E_H, liftSet 0 e₁ ≠ liftSet 1 e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hnotVL : ¬ (e₂ ⊆ V_L) := hAbs.2.2.2.1 e₂ (hE_H_sub_EA he₂)
    rw [Finset.not_subset] at hnotVL
    rcases hnotVL with ⟨w, hwe₂, hwnotVL⟩
    have hwmem : (1, w) ∈ liftSet 1 e₂ := by
      refine Finset.mem_image.mpr ⟨w, hwe₂, ?_⟩
      simp [emb, hwnotVL]
    rw [← heq] at hwmem
    rcases Finset.mem_image.mp hwmem with ⟨u, _, hu⟩
    simp only [emb] at hu
    split_ifs at hu <;> simp at hu
  have hlift_edge_disj_EL : ∀ k, ∀ e₁ ∈ E_H, ∀ e₂ ∈ E_L, liftSet k e₁ ≠ liftSet 0 e₂ := by
    intro k e₁ he₁ e₂ he₂ heq
    have hnotVL : ¬ (e₁ ⊆ V_L) := hAbs.2.2.2.1 e₁ (hE_H_sub_EA he₁)
    rw [Finset.not_subset] at hnotVL
    rcases hnotVL with ⟨w, hwe₁, hwnotVL⟩
    have hwmem : emb k w ∈ liftSet 0 e₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ hwe₁
    rcases Finset.mem_image.mp hwmem with ⟨u, hue₂, hu⟩
    have huVL : u ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e₂, he₂, hue₂⟩)
    simp only [emb, huVL, hwnotVL, ↓reduceIte] at hu
    have hwu : u = w := congrArg Prod.snd hu
    exact hwnotVL (hwu ▸ huVL)
  -- Define doubled decompositions D₁, D₂ and edge set E_G
  let D₁ := S₁.image (liftSet 0) ∪ S₂.image (liftSet 1)
  let D₂ := S₂.image (liftSet 0) ∪ S₁.image (liftSet 1)
  let E_G0 := E_H.image (liftSet 0)
  let E_G1 := E_H.image (liftSet 1)
  let E_GL := E_L.image (liftSet 0)
  let E_G := E_G0 ∪ E_G1 ∪ E_GL
  -- Prove D₁, D₂ are disjoint K_q-decompositions of E_G
  have hlift_inj_set : ∀ k, Function.Injective (liftSet k) := by
    intro k A B h
    ext v
    have : emb k v ∈ liftSet k A ↔ emb k v ∈ liftSet k B := by rw [h]
    simpa only [liftSet, Finset.mem_image, (hemb_inj k).eq_iff, exists_eq_right] using this
  have hS_not_sub_VL : ∀ Q ∈ S₁ ∪ S₂, ¬ (Q ⊆ V_L) := by
    intro Q hQ hsub
    rcases Finset.mem_union.mp hQ with h1 | h2
    · have hpos : 0 < (cliqueEdges Q).card := by
        rw [card_cliqueEdges, hS₁decomp.1 Q h1]; exact Nat.choose_pos (by omega)
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      have heEH : e ∈ E_H := Finset.mem_biUnion.mpr ⟨Q, h1, he⟩
      exact hAbs.2.2.2.1 e (hE_H_sub_EA heEH) ((mem_cliqueEdges_iff.mp he).1.trans hsub)
    · have hnotSub : ¬ cliqueEdges Q ⊆ E_L := hLfree Q (hS₂decomp.1 Q h2)
      rw [Finset.not_subset] at hnotSub
      rcases hnotSub with ⟨e, he, henotL⟩
      have heE2 : e ∈ E_2c := Finset.mem_biUnion.mpr ⟨Q, h2, he⟩
      rw [hE2c_eq, Finset.mem_union] at heE2
      have heEH : e ∈ E_H := heE2.resolve_right henotL
      exact hAbs.2.2.2.1 e (hE_H_sub_EA heEH) ((mem_cliqueEdges_iff.mp he).1.trans hsub)
  have hlift_Q_disj_01 : ∀ Q₁ ∈ S₁ ∪ S₂, ∀ Q₂ ∈ S₁ ∪ S₂, liftSet 0 Q₁ ≠ liftSet 1 Q₂ := by
    intro Q₁ _ Q₂ hQ₂ heq
    have hnotVL := hS_not_sub_VL Q₂ hQ₂
    rw [Finset.not_subset] at hnotVL
    rcases hnotVL with ⟨w, hwQ₂, hwnotVL⟩
    have hwmem : (1, w) ∈ liftSet 0 Q₁ := by
      rw [heq]; exact Finset.mem_image.mpr ⟨w, hwQ₂, by simp [emb, hwnotVL]⟩
    rcases Finset.mem_image.mp hwmem with ⟨u, _, hu⟩
    simp only [emb] at hu
    split_ifs at hu <;> simp at hu
  have hdisjD : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    rcases Finset.mem_union.mp hX₁ with h1 | h2 <;>
    rcases Finset.mem_union.mp hX₂ with h3 | h4
    · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨B, hB, heq⟩
      have hAB := hlift_inj_set 0 heq
      subst hAB
      exact Finset.disjoint_left.mp hdisjT (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1
    · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨B, hB, heq⟩
      exact hlift_Q_disj_01 A (Finset.mem_union_left _ hA) B (Finset.mem_union_left _ hB) heq.symm
    · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨B, hB, heq⟩
      exact hlift_Q_disj_01 B (Finset.mem_union_right _ hB) A (Finset.mem_union_right _ hA) heq
    · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨B, hB, heq⟩
      have hAB := hlift_inj_set 1 heq
      subst hAB
      exact Finset.disjoint_left.mp hdisjT (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hA).1
  have hS₁_biUnion : ∀ k, (S₁.image (liftSet k)).biUnion cliqueEdges = E_H.image (liftSet k) := by
    intro k
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, hf⟩
      rw [hlift_cliqueEdges, Finset.mem_image] at hf
      rcases hf with ⟨e, heQ, rfl⟩
      exact ⟨e, Finset.mem_biUnion.mpr ⟨Q, hQ, heQ⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨Q, hQ, heQ⟩
      exact ⟨liftSet k Q, ⟨Q, hQ, rfl⟩, by rw [hlift_cliqueEdges]; exact Finset.mem_image_of_mem _ heQ⟩
  have hS₂_biUnion : ∀ k, (S₂.image (liftSet k)).biUnion cliqueEdges =
      E_H.image (liftSet k) ∪ E_GL := by
    intro k
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_GL]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, hf⟩
      rw [hlift_cliqueEdges, Finset.mem_image] at hf
      rcases hf with ⟨e, heQ, rfl⟩
      have he2 : e ∈ E_2c := Finset.mem_biUnion.mpr ⟨Q, hQ, heQ⟩
      rw [hE2c_eq, Finset.mem_union] at he2
      rcases he2 with heH | heL
      · exact Or.inl ⟨e, heH, rfl⟩
      · right
        refine ⟨e, heL, ?_⟩
        fin_cases k
        · rfl
        · exact (hlift_edge_eq_L e heL).symm
    · rintro (⟨e, heH, rfl⟩ | ⟨e, heL, rfl⟩)
      · have he2 : e ∈ E_2c := by rw [hE2c_eq]; exact Finset.mem_union_left _ heH
        rw [Finset.mem_biUnion] at he2
        rcases he2 with ⟨Q, hQ, heQ⟩
        exact ⟨liftSet k Q, ⟨Q, hQ, rfl⟩, by rw [hlift_cliqueEdges]; exact Finset.mem_image_of_mem _ heQ⟩
      · have he2 : e ∈ E_2c := by rw [hE2c_eq]; exact Finset.mem_union_right _ heL
        rw [Finset.mem_biUnion] at he2
        rcases he2 with ⟨Q, hQ, heQ⟩
        refine ⟨liftSet k Q, ⟨Q, hQ, rfl⟩, ?_⟩
        rw [hlift_cliqueEdges]
        fin_cases k
        · exact Finset.mem_image_of_mem _ heQ
        · exact Finset.mem_image.mpr ⟨e, heQ, hlift_edge_eq_L e heL⟩
  have hD₁decomp : IsKqDecomp q E_G D₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_union.mp hX with h | h <;>
        rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩
      · rw [hlift_card, hS₁decomp.1 Q hQ]
      · rw [hlift_card, hS₂decomp.1 Q hQ]
    · dsimp only [D₁]
      rw [Finset.union_biUnion, hS₁_biUnion 0, hS₂_biUnion 1]
      ext f; simp only [E_G, E_G0, E_G1, E_GL, Finset.mem_union]; tauto
    · intro X₁ hX₁ X₂ hX₂ hneX
      rcases Finset.mem_union.mp hX₁ with h1 | h2 <;>
      rcases Finset.mem_union.mp hX₂ with h3 | h4
      · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun h => hneX (congrArg _ h)
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have := hlift_inj_set 0 heq
        subst this
        exact Finset.disjoint_left.mp (hS₁decomp.2.2 A hA B hB hAB) he₁ he₂
      · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h4 with ⟨B, hB, rfl⟩
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have he₁H : e₁ ∈ E_H := Finset.mem_biUnion.mpr ⟨A, hA, he₁⟩
        have he₂2 : e₂ ∈ E_2c := Finset.mem_biUnion.mpr ⟨B, hB, he₂⟩
        rw [hE2c_eq, Finset.mem_union] at he₂2
        rcases he₂2 with he₂H | he₂L
        · exact hlift_edge_disj_01 e₁ he₁H e₂ he₂H heq.symm
        · exact hlift_edge_disj_EL 0 e₁ he₁H e₂ he₂L ((hlift_edge_eq_L e₂ he₂L).symm.trans heq).symm
      · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨B, hB, rfl⟩
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have he₂H : e₂ ∈ E_H := Finset.mem_biUnion.mpr ⟨B, hB, he₂⟩
        have he₁2 : e₁ ∈ E_2c := Finset.mem_biUnion.mpr ⟨A, hA, he₁⟩
        rw [hE2c_eq, Finset.mem_union] at he₁2
        rcases he₁2 with he₁H | he₁L
        · exact hlift_edge_disj_01 e₂ he₂H e₁ he₁H heq
        · exact hlift_edge_disj_EL 0 e₂ he₂H e₁ he₁L ((hlift_edge_eq_L e₁ he₁L).symm.trans heq.symm).symm
      · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h4 with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun h => hneX (congrArg _ h)
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have := hlift_inj_set 1 heq
        subst this
        exact Finset.disjoint_left.mp (hS₂decomp.2.2 A hA B hB hAB) he₁ he₂
  have hD₂decomp : IsKqDecomp q E_G D₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_union.mp hX with h | h <;>
        rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩
      · rw [hlift_card, hS₂decomp.1 Q hQ]
      · rw [hlift_card, hS₁decomp.1 Q hQ]
    · dsimp only [D₂]
      rw [Finset.union_biUnion, hS₂_biUnion 0, hS₁_biUnion 1]
      ext f; simp only [E_G, E_G0, E_G1, E_GL, Finset.mem_union]; tauto
    · intro X₁ hX₁ X₂ hX₂ hneX
      rcases Finset.mem_union.mp hX₁ with h1 | h2 <;>
      rcases Finset.mem_union.mp hX₂ with h3 | h4
      · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun h => hneX (congrArg _ h)
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have := hlift_inj_set 0 heq
        subst this
        exact Finset.disjoint_left.mp (hS₂decomp.2.2 A hA B hB hAB) he₁ he₂
      · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h4 with ⟨B, hB, rfl⟩
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have he₂H : e₂ ∈ E_H := Finset.mem_biUnion.mpr ⟨B, hB, he₂⟩
        have he₁2 : e₁ ∈ E_2c := Finset.mem_biUnion.mpr ⟨A, hA, he₁⟩
        rw [hE2c_eq, Finset.mem_union] at he₁2
        rcases he₁2 with he₁H | he₁L
        · exact hlift_edge_disj_01 e₁ he₁H e₂ he₂H heq.symm
        · exact hlift_edge_disj_EL 1 e₂ he₂H e₁ he₁L heq
      · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨B, hB, rfl⟩
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have he₁H : e₁ ∈ E_H := Finset.mem_biUnion.mpr ⟨A, hA, he₁⟩
        have he₂2 : e₂ ∈ E_2c := Finset.mem_biUnion.mpr ⟨B, hB, he₂⟩
        rw [hE2c_eq, Finset.mem_union] at he₂2
        rcases he₂2 with he₂H | he₂L
        · exact hlift_edge_disj_01 e₂ he₂H e₁ he₁H heq
        · exact hlift_edge_disj_EL 1 e₁ he₁H e₂ he₂L heq.symm
      · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp h4 with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun h => hneX (congrArg _ h)
        rw [hlift_cliqueEdges, hlift_cliqueEdges, Finset.disjoint_left]
        rintro _ hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨e₂, he₂, heq⟩
        have := hlift_inj_set 1 heq
        subst this
        exact Finset.disjoint_left.mp (hS₁decomp.2.2 A hA B hB hAB) he₁ he₂
  have hD₁ne : D₁.Nonempty :=
    ⟨liftSet 1 Q₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hQ₀T₂, hQ₀c⟩))⟩
  have hTrade : IsClosedKqTrade q D₁ D₂ := ⟨hD₁ne, hdisjD, E_G, hD₁decomp, hD₂decomp⟩
  -- Prove edge-connectedness of (D₁, D₂): both copies of comp are connected and linked at e₀!
  have hD_conn : IsEdgeConnected D₁ D₂ := by
    have hD_union : D₁ ∪ D₂ = comp.image (liftSet 0) ∪ comp.image (liftSet 1) := by
      ext X
      simp only [D₁, D₂, S₁, S₂, comp, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ((⟨Q, ⟨h1, hc⟩, rfl⟩ | ⟨Q, ⟨h2, hc⟩, rfl⟩) | (⟨Q, ⟨h2, hc⟩, rfl⟩ | ⟨Q, ⟨h1, hc⟩, rfl⟩))
        · exact Or.inl ⟨Q, hc, rfl⟩
        · exact Or.inr ⟨Q, hc, rfl⟩
        · exact Or.inl ⟨Q, hc, rfl⟩
        · exact Or.inr ⟨Q, hc, rfl⟩
      · rintro (⟨Q, hc, rfl⟩ | ⟨Q, hc, rfl⟩)
        · rcases hc.1 with h1 | h2
          · exact Or.inl (Or.inl ⟨Q, ⟨h1, hc⟩, rfl⟩)
          · exact Or.inr (Or.inl ⟨Q, ⟨h2, hc⟩, rfl⟩)
        · rcases hc.1 with h1 | h2
          · exact Or.inr (Or.inr ⟨Q, ⟨h1, hc⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨Q, ⟨h2, hc⟩, rfl⟩)
    have hlift_reach : ∀ k Q, Q ∈ comp →
        Relation.ReflTransGen (cliqueAdj D₁ D₂) (liftSet k Q₀) (liftSet k Q) := by
      intro k Q hQ
      have hr := (Finset.mem_filter.mp hQ).2
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail A B hrA hadj ih =>
        have hAc : A ∈ comp := Finset.mem_filter.mpr ⟨hadj.1, hrA⟩
        have hBc : B ∈ comp := Finset.mem_filter.mpr ⟨hadj.2.1, Relation.ReflTransGen.tail hrA hadj⟩
        refine (ih hAc).tail ?_
        refine ⟨?_, ?_, ?_⟩
        · rw [hD_union]; fin_cases k
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hAc)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hAc)
        · rw [hD_union]; fin_cases k
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hBc)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hBc)
        · obtain ⟨e, heA, heB⟩ := Finset.not_disjoint_iff.mp hadj.2.2
          rw [hlift_cliqueEdges, hlift_cliqueEdges]
          exact Finset.not_disjoint_iff.mpr
            ⟨liftSet k e, Finset.mem_image_of_mem _ heA, Finset.mem_image_of_mem _ heB⟩
    have hbridge : cliqueAdj D₁ D₂ (liftSet 0 Q₀) (liftSet 1 Q₀) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hD_union]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ₀c)
      · rw [hD_union]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ₀c)
      · rw [hlift_cliqueEdges, hlift_cliqueEdges]
        exact Finset.not_disjoint_iff.mpr
          ⟨liftSet 0 e₀, Finset.mem_image_of_mem _ he₀Q₀,
           Finset.mem_image.mpr ⟨e₀, he₀Q₀, hlift_edge_eq_L e₀ he₀L⟩⟩
    have hfrom0 : ∀ X ∈ D₁ ∪ D₂,
        Relation.ReflTransGen (cliqueAdj D₁ D₂) (liftSet 0 Q₀) X := by
      intro X hX
      rw [hD_union, Finset.mem_union] at hX
      rcases hX with h | h <;> rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩
      · exact hlift_reach 0 Q hQ
      · exact (Relation.ReflTransGen.single hbridge).trans (hlift_reach 1 Q hQ)
    have hsymm : ∀ {A B}, Relation.ReflTransGen (cliqueAdj D₁ D₂) A B →
        Relation.ReflTransGen (cliqueAdj D₁ D₂) B A := by
      intro A B h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih => exact Relation.ReflTransGen.head (cliqueAdj_symm hadj) ih
    intro X₁ hX₁ X₂ hX₂
    exact (hsymm (hfrom0 X₁ hX₁)).trans (hfrom0 X₂ hX₂)
  -- Now count E_G.card and (vertsOf E_G).card!
  have hdisj_G0_G1 : Disjoint E_G0 E_G1 := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    rcases Finset.mem_image.mp hf0 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hf1 with ⟨e₂, he₂, heq⟩
    exact hlift_edge_disj_01 e₁ he₁ e₂ he₂ heq.symm
  have hdisj_G01_GL : Disjoint (E_G0 ∪ E_G1) E_GL := by
    rw [Finset.disjoint_left]
    intro f hf01 hfL
    rcases Finset.mem_image.mp hfL with ⟨e₂, he₂, rfl⟩
    rcases Finset.mem_union.mp hf01 with hf0 | hf1
    · rcases Finset.mem_image.mp hf0 with ⟨e₁, he₁, heq⟩
      exact hlift_edge_disj_EL 0 e₁ he₁ e₂ he₂ heq
    · rcases Finset.mem_image.mp hf1 with ⟨e₁, he₁, heq⟩
      exact hlift_edge_disj_EL 1 e₁ he₁ e₂ he₂ heq
  have hEG_card : E_G.card = 2 * E_H.card + E_L.card := by
    dsimp only [E_G]
    rw [Finset.card_union_of_disjoint hdisj_G01_GL, Finset.card_union_of_disjoint hdisj_G0_G1,
      Finset.card_image_of_injective _ (hlift_inj_set 0),
      Finset.card_image_of_injective _ (hlift_inj_set 1),
      Finset.card_image_of_injective _ (hlift_inj_set 0)]
    ring
  have hverts_VL : vertsOf E_L = V_L := by
    refine Finset.Subset.antisymm hAbs.2.2.1 ?_
    intro v hv
    have hpos : 0 < degOf E_L v := by rw [hLreg v hv]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at he
    exact mem_vertsOf_iff.mpr ⟨e, he.1, he.2⟩
  let U := vertsOf E_H \ V_L
  have hverts_EG : vertsOf E_G =
      U.image (fun v => ((0 : Fin 2), v)) ∪
      U.image (fun v => ((1 : Fin 2), v)) ∪
      V_L.image (fun v => ((0 : Fin 2), v)) := by
    ext ⟨k, v⟩
    simp only [E_G, vertsOf_union, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, U,
      Finset.mem_sdiff]
    constructor
    · rintro ((h0 | h1) | hL)
      · rcases mem_vertsOf_iff.mp h0 with ⟨f, hf, hkv⟩
        rcases Finset.mem_image.mp hf with ⟨e, heH, rfl⟩
        rcases Finset.mem_image.mp hkv with ⟨u, hue, hu⟩
        have hvEH : u ∈ vertsOf E_H := mem_vertsOf_iff.mpr ⟨e, heH, hue⟩
        by_cases huVL : u ∈ V_L
        · simp only [emb, huVL, ↓reduceIte, Prod.mk.injEq] at hu
          exact Or.inr ⟨u, huVL, hu.1, hu.2⟩
        · simp only [emb, huVL, ↓reduceIte, Prod.mk.injEq] at hu
          exact Or.inl (Or.inl ⟨u, ⟨hvEH, huVL⟩, hu.1, hu.2⟩)
      · rcases mem_vertsOf_iff.mp h1 with ⟨f, hf, hkv⟩
        rcases Finset.mem_image.mp hf with ⟨e, heH, rfl⟩
        rcases Finset.mem_image.mp hkv with ⟨u, hue, hu⟩
        have hvEH : u ∈ vertsOf E_H := mem_vertsOf_iff.mpr ⟨e, heH, hue⟩
        by_cases huVL : u ∈ V_L
        · simp only [emb, huVL, ↓reduceIte, Prod.mk.injEq] at hu
          exact Or.inr ⟨u, huVL, hu.1, hu.2⟩
        · simp only [emb, huVL, ↓reduceIte, Prod.mk.injEq] at hu
          exact Or.inl (Or.inr ⟨u, ⟨hvEH, huVL⟩, hu.1, hu.2⟩)
      · rcases mem_vertsOf_iff.mp hL with ⟨f, hf, hkv⟩
        rcases Finset.mem_image.mp hf with ⟨e, heL, rfl⟩
        rcases Finset.mem_image.mp hkv with ⟨u, hue, hu⟩
        have huVL : u ∈ V_L := hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨e, heL, hue⟩)
        simp only [emb, huVL, ↓reduceIte, Prod.mk.injEq] at hu
        exact Or.inr ⟨u, huVL, hu.1, hu.2⟩
    · rintro ((⟨u, ⟨huEH, hunotVL⟩, rfl, rfl⟩ | ⟨u, ⟨huEH, hunotVL⟩, rfl, rfl⟩) | ⟨u, huVL, rfl, rfl⟩)
      · rcases mem_vertsOf_iff.mp huEH with ⟨e, heH, hue⟩
        left; left
        exact mem_vertsOf_iff.mpr ⟨liftSet 0 e, Finset.mem_image_of_mem _ heH,
          Finset.mem_image.mpr ⟨u, hue, by simp [emb]⟩⟩
      · rcases mem_vertsOf_iff.mp huEH with ⟨e, heH, hue⟩
        left; right
        exact mem_vertsOf_iff.mpr ⟨liftSet 1 e, Finset.mem_image_of_mem _ heH,
          Finset.mem_image.mpr ⟨u, hue, by simp [emb, hunotVL]⟩⟩
      · rw [← hverts_VL] at huVL
        rcases mem_vertsOf_iff.mp huVL with ⟨e, heL, hue⟩
        right
        exact mem_vertsOf_iff.mpr ⟨liftSet 0 e, Finset.mem_image_of_mem _ heL,
          Finset.mem_image.mpr ⟨u, hue, by simp [emb]⟩⟩
  have hVG_card : (vertsOf E_G).card = 2 * U.card + V_L.card := by
    rw [hverts_EG]
    have hd1 : Disjoint (U.image (fun v => ((0 : Fin 2), v))) (U.image (fun v => ((1 : Fin 2), v))) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨_, _, h⟩
      simp at h
    have hd2 : Disjoint (U.image (fun v => ((0 : Fin 2), v)) ∪ U.image (fun v => ((1 : Fin 2), v)))
        (V_L.image (fun v => ((0 : Fin 2), v))) := by
      rw [Finset.disjoint_left]
      intro x hxU hxL
      rcases Finset.mem_image.mp hxL with ⟨w, hwL, rfl⟩
      rcases Finset.mem_union.mp hxU with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨u, huU, h⟩
        have : u = w := congrArg Prod.snd h
        exact (Finset.mem_sdiff.mp huU).2 (this ▸ hwL)
      · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
        simp at h
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    ring
  -- Apply the closed-trade bound to (D₁, D₂, E_G)!
  have hmain := hBound D₁ D₂ E_G hTrade hD₁decomp hD_conn
  rw [hVG_card, hEG_card] at hmain
  -- Handshaking on L: 2 * E_L.card = (q - 1) * V_L.card
  have hEL_hand : 2 * E_L.card = (q - 1) * V_L.card := by
    have hhs := handshaking_simple hAbs.1 hAbs.2.2.1
    rw [← hhs]
    calc ∑ v ∈ V_L, degOf E_L v
        = ∑ _v ∈ V_L, (q - 1) := Finset.sum_congr rfl fun v hv => hLreg v hv
      _ = V_L.card * (q - 1) := by simp
      _ = (q - 1) * V_L.card := Nat.mul_comm _ _
  refine ⟨E_H, hE_H_sub_EA, hUne, ?_⟩
  have h2main : 2 * (q * (2 * U.card + V_L.card)) ≤ 2 * (2 * E_H.card + E_L.card + C_q) :=
    Nat.mul_le_mul_left 2 hmain
  have hq1 : 1 ≤ q := by omega
  change 4 * q * U.card + (q + 1) * V_L.card ≤ 4 * E_H.card + 2 * C_q
  zify [hq1] at h2main hEL_hand ⊢
  linarith

end DoublingReduction

end DKPAbsorberBarrier
