module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
import Vizing.DistanceHereditary

/-!
Comparator Solution module proving `PalomarDH.IsDistanceHereditary.good` and
`PalomarDH.vizing_distanceHereditary` from `Vizing.DistanceHereditary` without
`sorry` or non-standard axioms.
-/

@[expose] public section

namespace PalomarDH

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$ of a vertex `v`. -/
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

/-- A center set `D` satisfies a target set `S` in `H` if `D` meets `S` or dominates all of `S`. -/
def Sat (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Prop :=
  (D ∩ S).Nonempty ∨ S ⊆ closedNbhdSet H D

instance (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Decidable (Sat H D S) := by
  unfold Sat; infer_instance

/-- `n` centers inside `A` suffice to dominate the target subset `X` in `H`. -/
def Cov (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (n : ℕ) (X : Finset W) : Prop :=
  ∃ D ⊆ A, D.card ≤ n ∧ X ⊆ closedNbhdSet H D

/-- `F` is an integral fair family of nonempty target subsets of `X` for centers in `A`:
no subset `D ⊆ A` satisfies more than `|D|` members of `F`. Note that pairwise
disjointness of the members of `F` follows immediately by taking `D = {x}` for any
common vertex `x`. -/
def FairIn (H : SimpleGraph W) [DecidableRel H.Adj] (A X : Finset W) (F : Finset (Finset W)) :
    Prop :=
  (∀ S ∈ F, S.Nonempty ∧ S ⊆ X) ∧ ∀ D ⊆ A, (F.filter (Sat H D)).card ≤ D.card

/-- Hereditary integral fair reception on `A`: every target subset `X ⊆ A` admits an
integral fair family `F` of size equal to a valid cover of `X` inside `A` (hence
optimal, since `FairIn` implies `F.card ≤ D.card` for every cover `D ⊆ A` of `X`). -/
def Good (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) : Prop :=
  ∀ X ⊆ A, ∃ F, FairIn H A X F ∧ Cov H A F.card X

/-- Constructive Bandelt–Mulder pruning sequence for induced vertex subsets of `H`.
In `extend k`: `k = False` attaches a pendant vertex `w` to `v ∈ A` (`H.Adj v w` and
no other neighbors in `A`); `k = True` attaches a true twin (`H.Adj v w`) or false
twin (`¬ H.Adj v w`) of `v ∈ A` (identical adjacency to all `y ∈ A \ {v}`). -/
inductive Sequence (H : SimpleGraph W) : Finset W → Prop
  | empty : Sequence H ∅
  | start (x : W) : Sequence H {x}
  | disj {A B : Finset W} : Sequence H A → Sequence H B → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y) → Sequence H (A ∪ B)
  | extend {A : Finset W} {v w : W} (k : Prop) : Sequence H A → v ∈ A → w ∉ A →
      (¬ k → H.Adj v w) → (∀ y ∈ A, y ≠ v → (H.Adj w y ↔ k ∧ H.Adj v y)) →
      Sequence H (insert w A)

/-- Constructive Bandelt–Mulder (1986) characterization of finite distance-hereditary
graphs: `H` can be built on `Finset.univ` from isolated vertices by disjoint union,
pendant attachment, true-twin duplication, and false-twin duplication.
The equivalence with the isometric-induced-subgraph definition of distance-hereditary
graphs is cited from Bandelt and Mulder (1986) and is not formalized in Lean. -/
def IsDistanceHereditary (H : SimpleGraph W) : Prop :=
  Sequence H Finset.univ

private lemma Sequence.toVizing {H : SimpleGraph W} {A : Finset W}
    (s : Sequence H A) : Vizing.FairCert.DH.Sequence H A := by
  induction s with
  | empty => exact .empty
  | start x => exact .start x
  | disj _ _ d sep iha ihb => exact .disj iha ihb d sep
  | extend k _ hv hw edge ext ih => exact .extend k ih hv hw edge ext

/-- **Hereditary integral fair reception for distance-hereditary graphs.**
Every target subset `X` of a finite distance-hereditary graph `H` admits an optimal
integral fair family (strengthening Brešar–Rall fair reception to arbitrary targets). -/
theorem IsDistanceHereditary.good {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsDistanceHereditary H) : Good H Finset.univ := by
  have hg : Vizing.FairCert.Good H Finset.univ :=
    Vizing.IsDistanceHereditary.good h.toVizing
  intro X hX
  obtain ⟨F, ⟨hF1, hF2⟩, hCov⟩ := hg X hX
  refine ⟨F, ⟨hF1, fun D hD => ?_⟩, hCov⟩
  have hfilt : F.filter (Sat H D) = F.filter (Vizing.FairCert.Sat H D) := by
    ext S
    simp only [mem_filter]
    rfl
  rw [hfilt]
  exact hF2 D hD

/-- **Vizing's conjecture for distance-hereditary graphs.**
For every finite simple graph `G` and every finite distance-hereditary graph `H`,
$\gamma(G)\gamma(H) \le \gamma(G \square H)$ with exact constant $1$. -/
theorem vizing_distanceHereditary (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : IsDistanceHereditary H) :
    gamma G * gamma H ≤ gamma (G □ H) :=
  Vizing.vizing_distanceHereditary G H h.toVizing

end PalomarDH
