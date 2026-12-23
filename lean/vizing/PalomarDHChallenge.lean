module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Vizing's Conjecture for Distance-Hereditary Graphs

Comparator Challenge for James Kurz, *Vizing's Conjecture for Distance-Hereditary
Graphs* (Zenodo `10.5281/zenodo.25581302`, Hexagon `hexagon:2612.06756v1`).
Imports only Mathlib and states `IsDistanceHereditary.good` and
`vizing_distanceHereditary`.

**Formalization boundary:** `IsDistanceHereditary H` formalizes the
Bandelt–Mulder (1986) constructive characterization via isolated vertices,
disjoint unions, pendant vertices, true twins, and false twins; the classical
equivalence with the isometric-induced-subgraph definition is cited from
Bandelt and Mulder (1986) and is not formalized in Lean.
-/

@[expose] public section
namespace PalomarDH
open Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

/-- Closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$ of a vertex subset `S`. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

/-- `S` dominates (covers) a target vertex subset `U` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) : Prop :=
  U ⊆ closedNbhdSet G S

/-- Minimum size of a vertex set dominating a target subset `U` in `G`. -/
noncomputable def gammaSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}

/-- Classical domination number $\gamma(G)$ of a finite simple graph `G`. -/
noncomputable def gamma (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  gammaSet G Finset.univ

/-- `D` satisfies target `S` in `H` if `D` meets `S` or dominates all of `S`. -/
def Sat (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Prop :=
  (D ∩ S).Nonempty ∨ S ⊆ closedNbhdSet H D

instance (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Decidable (Sat H D S) := by
  unfold Sat; infer_instance

/-- `n` centers inside `A` suffice to dominate the target subset `X` in `H`. -/
def Cov (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (n : ℕ) (X : Finset W) : Prop :=
  ∃ D ⊆ A, D.card ≤ n ∧ X ⊆ closedNbhdSet H D

/-- Integral fair family `F` of nonempty subsets of `X` for centers in `A`:
no subset `D ⊆ A` satisfies more than `|D|` members of `F` (which implies
pairwise disjointness of `F` via singleton center sets `D = {x}`). -/
def FairIn (H : SimpleGraph W) [DecidableRel H.Adj] (A X : Finset W) (F : Finset (Finset W)) :
    Prop :=
  (∀ S ∈ F, S.Nonempty ∧ S ⊆ X) ∧ ∀ D ⊆ A, (F.filter (Sat H D)).card ≤ D.card

/-- Hereditary integral fair reception on `A`: every target subset `X ⊆ A` admits
an optimal integral fair family `F` matched by a cover inside `A` of size `|F|`. -/
def Good (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) : Prop :=
  ∀ X ⊆ A, ∃ F, FairIn H A X F ∧ Cov H A F.card X

/-- Constructive Bandelt–Mulder pruning sequence for induced vertex subsets of `H`:
`extend False` attaches a pendant vertex `w` to `v ∈ A`; `extend True` attaches a
true twin (`H.Adj v w`) or false twin (`¬ H.Adj v w`) of `v ∈ A`. -/
inductive Sequence (H : SimpleGraph W) : Finset W → Prop
  | empty : Sequence H ∅
  | start (x : W) : Sequence H {x}
  | disj {A B : Finset W} : Sequence H A → Sequence H B → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y) → Sequence H (A ∪ B)
  | extend {A : Finset W} {v w : W} (k : Prop) : Sequence H A → v ∈ A → w ∉ A →
      (¬ k → H.Adj v w) → (∀ y ∈ A, y ≠ v → (H.Adj w y ↔ k ∧ H.Adj v y)) →
      Sequence H (insert w A)

/-- Bandelt–Mulder (1986) constructive characterization of finite distance-hereditary
graphs. Equivalence with the isometric-induced-subgraph definition is cited from
Bandelt and Mulder (1986) and is not formalized in Lean. -/
def IsDistanceHereditary (H : SimpleGraph W) : Prop :=
  Sequence H Finset.univ

/-- Hereditary integral fair reception for every finite distance-hereditary graph `H`. -/
theorem IsDistanceHereditary.good {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsDistanceHereditary H) : Good H Finset.univ := by sorry

/-- Vizing's conjecture for distance-hereditary graphs:
$\gamma(G)\gamma(H) \le \gamma(G \square H)$ for every finite `G` and distance-hereditary `H`. -/
theorem vizing_distanceHereditary (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : IsDistanceHereditary H) :
    gamma G * gamma H ≤ gamma (G □ H) := by sorry

end PalomarDH
