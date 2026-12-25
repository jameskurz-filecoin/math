module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Exact Block Factorization of Simple Graphs `G(n, D)` (`DegSeqVizing.BlockFactorization`)

Formalizes **Proposition 2.1** of Paper 12 (Section 2.1): for any finite vertex type `V`,
vertex partition `cls : V → Fin k`, degree sequence `D : V → ℕ`, and class-degree matrix
`c : V → Fin k → ℕ` consistent with `D` (`∀ v, ∑ j, c v j = D v`), the restriction map

  `H ↦ ((H[V_i])_{i : Fin k}, (H[V_i, V_j])_{i < j})`

is an exact bijection (`Equiv`) from `{H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c}`
onto the product of simple graphs on each block `V_i` with degrees `(c_{v, i})_{v ∈ V_i}` and
simple bipartite graphs on each pair `(V_i, V_j)` (`i < j`) with degrees `(c_{v, j})_{v ∈ V_i}`
and `(c_{w, i})_{w ∈ V_j}`.

Consequences proved directly from this bijection:
1. `blockFactorizationEquiv`: exact `Equiv` between simple graphs with prescribed `(D, c)` and
   the product of independent block and bipartite pieces.
2. `card_simpleGraphs_with_classDeg`: exact `Fintype.card` product identity
   `card {H // degreeSeq H = D ∧ classDegMatrix H cls = c}
     = (∏ i, card_block i) * (∏ i < j, card_bipartite i j)`.
3. `prob_classDeg_eq_prod_div`: exact uniform probability factorization `P_D(c) = (∏ g_i · ∏ b_{ij}) / g(D)`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset
open scoped Classical

section BlockFactorization

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Vertex degree of `v` in a finite `SimpleGraph V`. -/
noncomputable def degreeSeq (H : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => H.Adj v w)).card

/-- Class-degree matrix `c_{v, j} = |N_H(v) ∩ V_j|` for partition `cls : V → Fin k`. -/
noncomputable def classDegMatrix (H : SimpleGraph V) (cls : V → Fin k) (v : V) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun w => cls w = j ∧ H.Adj v w)).card

/-- Exact partition sum identity: `degreeSeq H v = ∑ j : Fin k, classDegMatrix H cls v j`. -/
theorem degreeSeq_eq_sum_classDeg (H : SimpleGraph V) (cls : V → Fin k) (v : V) :
    degreeSeq H v = ∑ j : Fin k, classDegMatrix H cls v j := by
  unfold degreeSeq classDegMatrix
  have hbi : (Finset.univ.filter (fun w => H.Adj v w)) =
      Finset.univ.biUnion (fun j : Fin k => Finset.univ.filter (fun w => cls w = j ∧ H.Adj v w)) := by
    ext w
    simp
  rw [hbi, Finset.card_biUnion]
  intro i _ j _ hij
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [mem_filter, mem_univ, true_and] at hwi hwj
  exact hij (hwi.1.symm.trans hwj.1)

/-- The `i`-th vertex block `V_i = {v : V // cls v = i}`. -/
abbrev BlockV (cls : V → Fin k) (i : Fin k) : Type _ :=
  {v : V // cls v = i}

/-- Simple graphs on block `V_i` with prescribed degree sequence `v ↦ c v.1 i`. -/
abbrev BlockGraphs (cls : V → Fin k) (c : V → Fin k → ℕ) (i : Fin k) : Type _ :=
  {G : SimpleGraph (BlockV cls i) //
    ∀ v : BlockV cls i, (Finset.univ.filter (fun w : BlockV cls i => G.Adj v w)).card = c v.1 i}

/-- Ordered pairs `(i, j)` of distinct classes with `i < j`. -/
abbrev ClassPair (k : ℕ) : Type :=
  {p : Fin k × Fin k // p.1 < p.2}

/-- Simple bipartite graphs between `V_i` and `V_j` with prescribed left degrees `a ↦ c a.1 j`
and right degrees `b ↦ c b.1 i`. -/
abbrev BipartiteGraphs (cls : V → Fin k) (c : V → Fin k → ℕ) (i j : Fin k) : Type _ :=
  {R : BlockV cls i → BlockV cls j → Prop //
    (∀ a : BlockV cls i, (Finset.univ.filter (fun b : BlockV cls j => R a b)).card = c a.1 j) ∧
    (∀ b : BlockV cls j, (Finset.univ.filter (fun a : BlockV cls i => R a b)).card = c b.1 i)}

/-- Induced simple graph on block `V_i`. -/
def inducedBlock (H : SimpleGraph V) (cls : V → Fin k) (i : Fin k) :
    SimpleGraph (BlockV cls i) where
  Adj u v := H.Adj u.1 v.1
  symm := ⟨fun _ _ h => (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h => H.ne_of_adj h rfl⟩

/-- Induced bipartite adjacency between `V_i` and `V_j`. -/
def inducedBipartite (H : SimpleGraph V) (cls : V → Fin k) (i j : Fin k) :
    BlockV cls i → BlockV cls j → Prop :=
  fun a b => H.Adj a.1 b.1

omit [DecidableEq V] in
lemma card_filter_blockV_eq (H : SimpleGraph V) (cls : V → Fin k) (v : V) (j : Fin k) :
    (Finset.univ.filter (fun w : BlockV cls j => H.Adj v w.1)).card =
      classDegMatrix H cls v j := by
  unfold classDegMatrix
  refine Finset.card_bij (fun (w : BlockV cls j) _ => w.1) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact ⟨⟨w, hw.1⟩, by simp [hw.2], rfl⟩

/-- Reassemble a `SimpleGraph V` from block graphs on each `V_i` and bipartite graphs on each
ordered pair `i < j`. -/
def assembleGraph (cls : V → Fin k)
    (blocks : ∀ i : Fin k, SimpleGraph (BlockV cls i))
    (bips : ∀ p : ClassPair k, BlockV cls p.1.1 → BlockV cls p.1.2 → Prop) :
    SimpleGraph V where
  Adj u v :=
    if h : cls u = cls v then
      (blocks (cls u)).Adj ⟨u, rfl⟩ ⟨v, h.symm⟩
    else if hlt : cls u < cls v then
      bips ⟨(cls u, cls v), hlt⟩ ⟨u, rfl⟩ ⟨v, rfl⟩
    else
      bips ⟨(cls v, cls u), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩ ⟨v, rfl⟩ ⟨u, rfl⟩
  symm := ⟨by
    intro u v huv
    by_cases h : cls u = cls v
    · have h' : cls v = cls u := h.symm
      rw [dite_eq_left h] at huv
      rw [dite_eq_left h']
      have hsymm : ∀ (i j : Fin k) (hij : i = j) (a b : V) (ha : cls a = i) (hb : cls b = j),
          (blocks i).Adj ⟨a, ha⟩ ⟨b, hb.trans hij.symm⟩ →
          (blocks j).Adj ⟨b, hb⟩ ⟨a, ha.trans hij⟩ := by
        rintro i _ rfl a b ha hb hrel
        exact ((blocks i).adj_comm _ _).mp hrel
      exact hsymm (cls u) (cls v) h u v rfl rfl huv
    · have h' : cls v ≠ cls u := Ne.symm h
      by_cases hlt : cls u < cls v
      · have hgt : ¬ cls v < cls u := not_lt.mpr (le_of_lt hlt)
        rw [dite_eq_right h, dite_eq_left hlt] at huv
        rw [dite_eq_right h', dite_eq_right hgt]
        exact huv
      · have hlt' : cls v < cls u := lt_of_le_of_ne (not_lt.mp hlt) h'
        rw [dite_eq_right h, dite_eq_right hlt] at huv
        rw [dite_eq_right h', dite_eq_left hlt']
        exact huv⟩
  loopless := ⟨by
    intro u hu
    rw [dite_eq_left rfl] at hu
    exact (blocks (cls u)).ne_of_adj hu rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma assembleGraph_adj_same (cls : V → Fin k)
    (blocks : ∀ i : Fin k, SimpleGraph (BlockV cls i))
    (bips : ∀ p : ClassPair k, BlockV cls p.1.1 → BlockV cls p.1.2 → Prop)
    {i : Fin k} (u v : BlockV cls i) :
    (assembleGraph cls blocks bips).Adj u.1 v.1 ↔ (blocks i).Adj u v := by
  rcases u with ⟨u, rfl⟩
  rcases v with ⟨v, hv⟩
  change (if h : cls u = cls v then (blocks (cls u)).Adj ⟨u, rfl⟩ ⟨v, h.symm⟩ else _) ↔ _
  rw [dite_eq_left hv.symm]

omit [Fintype V] [DecidableEq V] in
lemma assembleGraph_adj_lt (cls : V → Fin k)
    (blocks : ∀ i : Fin k, SimpleGraph (BlockV cls i))
    (bips : ∀ p : ClassPair k, BlockV cls p.1.1 → BlockV cls p.1.2 → Prop)
    {i j : Fin k} (hij : i < j) (u : BlockV cls i) (v : BlockV cls j) :
    (assembleGraph cls blocks bips).Adj u.1 v.1 ↔ bips ⟨(i, j), hij⟩ u v := by
  rcases u with ⟨u, rfl⟩
  rcases v with ⟨v, rfl⟩
  have hne : cls u ≠ cls v := ne_of_lt hij
  change (if h : cls u = cls v then _ else if hlt : cls u < cls v then
    bips ⟨(cls u, cls v), hlt⟩ ⟨u, rfl⟩ ⟨v, rfl⟩ else _) ↔ _
  rw [dite_eq_right hne, dite_eq_left hij]

omit [Fintype V] [DecidableEq V] in
lemma assembleGraph_adj_gt (cls : V → Fin k)
    (blocks : ∀ i : Fin k, SimpleGraph (BlockV cls i))
    (bips : ∀ p : ClassPair k, BlockV cls p.1.1 → BlockV cls p.1.2 → Prop)
    {i j : Fin k} (hji : j < i) (u : BlockV cls i) (v : BlockV cls j) :
    (assembleGraph cls blocks bips).Adj u.1 v.1 ↔ bips ⟨(j, i), hji⟩ v u := by
  rcases u with ⟨u, rfl⟩
  rcases v with ⟨v, rfl⟩
  have hne : cls u ≠ cls v := ne_of_gt hji
  have hnlt : ¬ cls u < cls v := not_lt.mpr (le_of_lt hji)
  change (if h : cls u = cls v then _ else if hlt : cls u < cls v then _ else
    bips ⟨(cls v, cls u), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩ ⟨v, rfl⟩ ⟨u, rfl⟩) ↔ _
  rw [dite_eq_right hne, dite_eq_right hnlt]

/-- **Proposition 1(a) (Exact Block Factorization Bijection):**
For any partition `cls : V → Fin k` and consistent `(D, c)` (`∀ v, ∑ j, c v j = D v`),
simple graphs with degree sequence `D` and class-degree matrix `c` are in canonical bijection
with the product of simple graphs on each block `V_i` and simple bipartite graphs on each
ordered pair `V_i, V_j` (`i < j`). -/
noncomputable def blockFactorizationEquiv (cls : V → Fin k) (D : V → ℕ) (c : V → Fin k → ℕ)
    (hcons : ∀ v : V, ∑ j : Fin k, c v j = D v) :
    {H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c} ≃
      (∀ i : Fin k, BlockGraphs cls c i) ×
      (∀ p : ClassPair k, BipartiteGraphs cls c p.1.1 p.1.2) where
  toFun := fun ⟨H, _, hHc⟩ =>
    (fun i =>
      ⟨inducedBlock H cls i, fun v => by
        have h := card_filter_blockV_eq H cls v.1 i
        have hc := congrFun (congrFun hHc v.1) i
        rw [hc] at h
        refine (congrArg Finset.card ?_).trans h
        ext w; rfl⟩,
     fun p =>
      ⟨inducedBipartite H cls p.1.1 p.1.2,
        ⟨fun a => by
          have h := card_filter_blockV_eq H cls a.1 p.1.2
          have hc := congrFun (congrFun hHc a.1) p.1.2
          rw [hc] at h
          refine (congrArg Finset.card ?_).trans h
          ext b; rfl,
         fun b => by
          have h := card_filter_blockV_eq H cls b.1 p.1.1
          have hc := congrFun (congrFun hHc b.1) p.1.1
          rw [hc] at h
          refine (congrArg Finset.card ?_).trans h
          ext a; simp [inducedBipartite, H.adj_comm]⟩⟩)
  invFun := fun ⟨blocks, bips⟩ =>
    let H := assembleGraph cls (fun i => (blocks i).1) (fun p => (bips p).1)
    have hHc : classDegMatrix H cls = c := by
      funext v j
      rw [← card_filter_blockV_eq H cls v j]
      by_cases h : cls v = j
      · subst h
        have heq : (Finset.univ.filter (fun w : BlockV cls (cls v) => H.Adj v w.1)) =
            (Finset.univ.filter (fun w : BlockV cls (cls v) => (blocks (cls v)).1.Adj ⟨v, rfl⟩ w)) := by
          ext w
          simp only [mem_filter, mem_univ, true_and, H]
          exact assembleGraph_adj_same cls (fun i => (blocks i).1) (fun p => (bips p).1) ⟨v, rfl⟩ w
        rw [heq]
        exact (blocks (cls v)).2 ⟨v, rfl⟩
      · by_cases hlt : cls v < j
        · have heq : (Finset.univ.filter (fun w : BlockV cls j => H.Adj v w.1)) =
              (Finset.univ.filter (fun w : BlockV cls j => (bips ⟨(cls v, j), hlt⟩).1 ⟨v, rfl⟩ w)) := by
            ext w
            simp only [mem_filter, mem_univ, true_and, H]
            exact assembleGraph_adj_lt cls (fun i => (blocks i).1) (fun p => (bips p).1) hlt ⟨v, rfl⟩ w
          rw [heq]
          exact (bips ⟨(cls v, j), hlt⟩).2.1 ⟨v, rfl⟩
        · have hgt : j < cls v := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)
          have heq : (Finset.univ.filter (fun w : BlockV cls j => H.Adj v w.1)) =
              (Finset.univ.filter (fun w : BlockV cls j => (bips ⟨(j, cls v), hgt⟩).1 w ⟨v, rfl⟩)) := by
            ext w
            simp only [mem_filter, mem_univ, true_and, H]
            exact assembleGraph_adj_gt cls (fun i => (blocks i).1) (fun p => (bips p).1) hgt ⟨v, rfl⟩ w
          rw [heq]
          exact (bips ⟨(j, cls v), hgt⟩).2.2 ⟨v, rfl⟩
    have hHD : degreeSeq H = D := by
      funext v
      rw [degreeSeq_eq_sum_classDeg H cls v, hHc]
      exact hcons v
    ⟨H, hHD, hHc⟩
  left_inv := by
    rintro ⟨H, hHD, hHc⟩
    apply Subtype.ext
    ext u v
    by_cases h : cls u = cls v
    · have h1 := assembleGraph_adj_same cls
        (fun i => inducedBlock H cls i) (fun p => inducedBipartite H cls p.1.1 p.1.2)
        (i := cls u) ⟨u, rfl⟩ ⟨v, h.symm⟩
      simpa [inducedBlock] using h1
    · by_cases hlt : cls u < cls v
      · have h1 := assembleGraph_adj_lt cls
          (fun i => inducedBlock H cls i) (fun p => inducedBipartite H cls p.1.1 p.1.2)
          hlt ⟨u, rfl⟩ ⟨v, rfl⟩
        simpa [inducedBipartite] using h1
      · have hgt : cls v < cls u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)
        have h1 := assembleGraph_adj_gt cls
          (fun i => inducedBlock H cls i) (fun p => inducedBipartite H cls p.1.1 p.1.2)
          hgt ⟨u, rfl⟩ ⟨v, rfl⟩
        simpa [inducedBipartite, H.adj_comm] using h1
  right_inv := by
    rintro ⟨blocks, bips⟩
    apply Prod.ext
    · funext i
      apply Subtype.ext
      ext u v
      exact assembleGraph_adj_same cls (fun i => (blocks i).1) (fun p => (bips p).1) u v
    · funext p
      apply Subtype.ext
      funext a b
      exact propext (assembleGraph_adj_lt cls (fun i => (blocks i).1) (fun p => (bips p).1) p.2 a b)

/-- **Proposition 1(b) (Exact Cardinality Product Identity):**
The number of simple graphs on `V` with degree sequence `D` and class-degree matrix `c`
equals the exact product of the simple-graph counts on each block `V_i` and the simple
bipartite-graph counts on each ordered pair `(V_i, V_j)` (`i < j`). -/
theorem card_simpleGraphs_with_classDeg (cls : V → Fin k) (D : V → ℕ) (c : V → Fin k → ℕ)
    (hcons : ∀ v : V, ∑ j : Fin k, c v j = D v) :
    Fintype.card {H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c} =
      (∏ i : Fin k, Fintype.card (BlockGraphs cls c i)) *
      (∏ p : ClassPair k, Fintype.card (BipartiteGraphs cls c p.1.1 p.1.2)) := by
  rw [Fintype.card_congr (blockFactorizationEquiv cls D c hcons),
    Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]

/-- Exact uniform probability factorization `P_D(c) = (∏ g_i · ∏ b_{ij}) / g(D)` in `G(n, D)`. -/
theorem prob_classDeg_eq_prod_div (cls : V → Fin k) (D : V → ℕ) (c : V → Fin k → ℕ)
    (hcons : ∀ v : V, ∑ j : Fin k, c v j = D v) :
    ((Fintype.card {H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c} : ℝ) /
      (Fintype.card {H : SimpleGraph V // degreeSeq H = D} : ℝ)) =
      ((∏ i : Fin k, (Fintype.card (BlockGraphs cls c i) : ℝ)) *
       (∏ p : ClassPair k, (Fintype.card (BipartiteGraphs cls c p.1.1 p.1.2) : ℝ))) /
      (Fintype.card {H : SimpleGraph V // degreeSeq H = D} : ℝ) := by
  congr 1
  rw [card_simpleGraphs_with_classDeg cls D c hcons]
  push_cast
  rfl

end BlockFactorization

end DegSeqVizing
