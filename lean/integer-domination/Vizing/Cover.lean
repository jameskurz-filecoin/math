module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section

/-!
Adapted from the neighboring vizing-conjecture Lean project.

# Layer 1: Closed neighborhoods, dominating sets, packings, and covering lemmas

We work over finite vertex types `[Fintype V] [DecidableEq V]` with a `SimpleGraph V`.
Everything is formulated in terms of `Finset` cardinalities so denominators are only
introduced in the final normalization layer.
-/

namespace Vizing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed neighborhood of a vertex `v` in `G` (decidable). -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

lemma mem_closedNbhd {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbhd]

lemma self_mem_closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNbhd G v := by
  simp [closedNbhd]

lemma mem_closedNbhd_comm {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ v ∈ closedNbhd G u := by
  simp only [mem_closedNbhd, eq_comm, G.adj_comm]

/-- Closed neighborhood of a subset `S ⊆ V`. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

lemma mem_closedNbhdSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ closedNbhdSet G S ↔ ∃ v ∈ S, u ∈ closedNbhd G v := by
  simp [closedNbhdSet]

lemma subset_closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    S ⊆ closedNbhdSet G S := by
  intro v hv
  exact mem_closedNbhdSet.mpr ⟨v, hv, self_mem_closedNbhd G v⟩

/-- `S` covers (dominates) a target subset `U ⊆ V` using centers anywhere in `V`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) : Prop :=
  U ⊆ closedNbhdSet G S

/-- `S` is a dominating set of `G`. -/
def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  Covers G S Finset.univ

/-- Every subset is covered by itself (hence a covering set always exists). -/
lemma covers_self (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Covers G U U :=
  subset_closedNbhdSet G U

/-- `P` is a packing in `G`: distinct elements have disjoint closed neighborhoods. -/
def IsPacking (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (closedNbhd G u) (closedNbhd G v)

/-- Minimum covering number `γ_G(U)` of a target set `U`. -/
noncomputable def gammaSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}

/-- Domination number `γ(G) = γ_G(V)`. -/
noncomputable def gamma (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  gammaSet G Finset.univ

lemma gammaSet_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {S U : Finset V}
    (h : Covers G S U) : gammaSet G U ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

lemma exists_min_cover (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ S : Finset V, Covers G S U ∧ S.card = gammaSet G U := by
  have hne : {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}.Nonempty :=
    ⟨U.card, U, covers_self G U, rfl⟩
  exact Nat.sInf_mem hne

end Vizing
