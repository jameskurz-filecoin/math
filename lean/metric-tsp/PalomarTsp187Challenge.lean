module

public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Degree-Cut Half-Integral TSP (187/128), Cubic Line Graphs (7/6, 17/15), and 39-Vertex Tour-Cost Certificate

Comparator Challenge for James Kurz, *Half-Integral Metric TSP on Degree-Cut Graphs and Line Graphs:
Formalized Integrality Gaps, Universal 7/6 Bounds for 3-Connected Line Graphs, and Modular 4/3 Gluing*.
Imports only Mathlib and states:
- `degreeCut187`: $\mathrm{Gap} \le 187/128$ on all degree-cut $4$-regular multigraphs ($n \ge 5$),
- `Cubic.sevenSixths` and `Cubic.seventeenFifteenths`: $\mathrm{Gap} \le 7/6$ ($3$-EC) and $17/15$ (cyc-$5$-EC) on multigraph line graphs `C.line` of loopless cubic multigraphs under the common-endpoint corner convention (coinciding with ordinary line graphs for simple cubic base graphs),
- `Diamonds.metricPrices`: graph-level tour-cost certificate on the explicit $39$-vertex, $78$-edge weighted graph `Diamonds.graph`, proving scaled/shifted half-vector cost `327`, spanning Eulerian tour lower bound `≥ 391`, and `(7/6) * 327 < 391`. (The companion manuscript supplies the shortest-path positive metric on $K_{39}$, Held–Karp LP optimality, transfer of this tour bound to the complete metric TSP counterexample $\mathrm{OPT}/\mathrm{LP} \ge 391/327 > 7/6$, and the sharp $4/3$ supremum.)
-/

@[expose] public section
noncomputable section
namespace PalomarTsp187
open Finset Matrix

structure Law (α : Type) where
  support : Finset α
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a ∈ support, w a = 1

def Law.avg {α : Type} (p : Law α) (f : α → ℝ) := ∑ a ∈ p.support, p.w a * f a

structure Graph (V E : Type) where
  a : E → V
  b : E → V
  loopless : ∀ e, a e ≠ b e

abbrev Three := Fin 3
abbrev Six := Three ⊕ Three
abbrev left : Three → Six := Sum.inl
abbrev right : Three → Six := Sum.inr
abbrev block (K : Matrix Six Six ℝ) (i : Three → Six) := K.submatrix i i
def signed {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) := 1 - (2 : ℝ) • A

section GraphDefs
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def cost (c x : E → ℝ) := ∑ e, c e * x e
def half (_ : E) : ℝ := 1/2
def bit (M : Finset E) (e : E) : ℝ := if e ∈ M then 1 else 0
def Proper (S : Finset V) := S.Nonempty ∧ S ≠ univ

namespace Graph
variable (G : Graph V E)

def cut (S : Finset V) := univ.filter fun e => ¬(G.a e ∈ S ↔ G.b e ∈ S)
def inside (S : Finset V) := univ.filter fun e => G.a e ∈ S ∧ G.b e ∈ S
def starAt (v : V) := G.cut {v}
def deg (x : E → ℝ) (v : V) := ∑ e ∈ G.starAt v, x e
def Quartic := ∀ v, (G.starAt v).card = 4
def FourConnected := ∀ S, Proper S → 4 ≤ (G.cut S).card

structure DegreeCut : Prop where
  regular : G.Quartic
  connected : G.FourConnected
  large : ∀ S, Proper S → (∀ v, S ≠ {v}) → (∀ v, S ≠ {v}ᶜ) → 6 ≤ (G.cut S).card

def DegreeCutPoint (x : E → ℝ) := G.DegreeCut ∧ x = half

def Tour (H : E → ℕ) := ∀ S, Proper S →
  0 < ∑ e ∈ G.cut S, H e ∧ Even (∑ e ∈ G.cut S, H e)

def Tree (T : Finset E) := T.card + 1 = Fintype.card V ∧
  ∀ S, Proper S → (G.cut S ∩ T).Nonempty

abbrev Trees := {T // G.Tree T}

def JoinDominant (T : Finset E) (y : E → ℝ) :=
  (∀ e, 0 ≤ y e) ∧ ∀ S, Proper S → Odd (G.cut S ∩ T).card → 1 ≤ ∑ e ∈ G.cut S, y e

def Join (T : Finset E) (J : E → ℕ) := ∀ S, Proper S →
  Even ((G.cut S ∩ T).card + ∑ e ∈ G.cut S, J e)

def MatchingFeasible (x : E → ℝ) :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, G.deg x v ≤ 1) ∧
  ∀ S : Finset V, Odd S.card → 2 * (∑ e ∈ G.inside S, x e) ≤ (S.card : ℝ) - 1

def TreeFeasible (x : E → ℝ) :=
  (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = (Fintype.card V : ℝ) - 1 ∧
  ∀ S, Proper S → (∑ e ∈ G.inside S, x e) ≤ (S.card : ℝ) - 1

def paritySign (S T : Finset E) : ℝ := if Odd (S ∩ T).card then -1 else 1

def Transfer (x : E → ℝ) (P : Law G.Trees) :=
  ∀ (A B : Finset E) (s : ℝ), A.card = 3 → B.card = 3 → Disjoint A B →
  (∀ i ∈ A ∪ B, x i = s) →
  ∃ K : Matrix Six Six ℝ, K.PosSemidef ∧ (∀ i, K i i = s) ∧
    (1 - K).det = P.avg (fun t => if ((A ∪ B) ∩ t.val).Nonempty then 0 else 1) ∧
    P.avg (fun t => paritySign A t.val) = (signed (block K left)).det ∧
    P.avg (fun t => paritySign B t.val) = (signed (block K right)).det ∧
    P.avg (fun t => paritySign A t.val * paritySign B t.val) = (signed K).det

def Edmonds : Prop := ∀ x, G.MatchingFeasible x →
  ∃ p : Law (Finset E), (∀ M ∈ p.support, ∀ v, G.deg (bit M) v ≤ 1) ∧
    ∀ e, p.avg (fun M => bit M e) = x e

def Removable (M D : Finset E) := D ⊆ M ∧
  ∀ S, Proper S → ∃ e ∈ G.cut S, e ∉ D

def Cographic : Prop := ∀ (M : Finset E) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
  (∀ P : Finset (Finset V), 2 ≤ P.card → (∀ v, ∃! S ∈ P, v ∈ S) →
    (∀ S ∈ P, S.Nonempty ∧ G.cut S ⊆ M) →
    2 * ((P.card : ℝ) - 1) ≤ ∑ S ∈ P, (1 - φ) * (G.cut S).card) →
  ∃ p : Law {D // G.Removable M D}, ∀ e ∈ M, p.avg (fun D => bit D.val e) = φ

structure PolytopeFacts : Prop where
  edmonds : G.Edmonds
  tree : ∀ x, G.TreeFeasible x →
    ∃ P : Law G.Trees, (∀ e, P.avg (fun T => bit T.val e) = x e) ∧ G.Transfer x P
  join : ∀ (T : Finset E) (y c : E → ℝ), (∀ e, 0 ≤ c e) → G.JoinDominant T y →
    ∃ J : E → ℕ, G.Join T J ∧ cost c (fun e => ↑(J e)) ≤ cost c y

/-- Degree-cut half-integral Metric TSP integrality gap bound `187/128` for all `n ≥ 5`. -/
theorem degreeCut187 (I : G.PolytopeFacts) (n : 5 ≤ Fintype.card V)
    {x : E → ℝ} (hx : G.DegreeCutPoint x) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ cost c (fun e => ↑(H e)) ≤ 187 / 128 * cost c x := by sorry

structure Cubic (H : Graph V E) : Prop where
  three : ∀ v, (H.starAt v).card = 3
  conn : ∀ U, Proper U → 3 ≤ (H.cut U).card

def CyclicFive (H : Graph V E) := ∀ U, Proper U →
  U.card ≤ (H.inside U).card → Uᶜ.card ≤ (H.inside Uᶜ).card → 5 ≤ (H.cut U).card

abbrev Corner (H : Graph V E) := (v : V) × {e // e ∈ H.starAt v}

theorem Cubic.endpoints {H : Graph V E} (C : H.Cubic) (l : Corner H) :
    ∃ x y, x ≠ y ∧ (H.starAt l.1).erase l.2.val = {x, y} :=
  card_eq_two.mp ((card_erase_of_mem l.2.property).trans (congrArg (· - 1) (C.three l.1)))

def Cubic.line {H : Graph V E} (C : H.Cubic) : Graph E (Corner H) where
  a l := (C.endpoints l).choose
  b l := (C.endpoints l).choose_spec.choose
  loopless l := (C.endpoints l).choose_spec.choose_spec.1

/-- Weighted cubic line-graph half-integral TSP bound `7/6` (zero-doubling). -/
theorem Cubic.sevenSixths {H : Graph V E} (C : H.Cubic) (I : H.Edmonds) (K : H.Cographic)
    (c : Corner H → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Corner H → ℕ, C.line.Tour J ∧ (∀ e, J e ≤ 1) ∧
      cost c (fun e => ↑(J e)) ≤ 7 / 6 * cost c half := by sorry

/-- Weighted cyclically 5-edge-connected cubic line-graph bound `17/15` (zero-doubling). -/
theorem Cubic.seventeenFifteenths {H : Graph V E} (C : H.Cubic)
    (I : H.Edmonds) (K : H.Cographic) (h5 : H.CyclicFive)
    (c : Corner H → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Corner H → ℕ, C.line.Tour J ∧ (∀ e, J e ≤ 1) ∧
      cost c (fun e => ↑(J e)) ≤ 17 / 15 * cost c half := by sorry

end Graph
end GraphDefs

namespace Diamonds
abbrev V := Fin 3 × Fin 13
abbrev E := Fin 3 × Fin 26

def pairs : Fin 26 → Fin 13 × Fin 13 :=
  ![(0,1),(0,2),(1,2),(1,3),(1,5),(3,5),(2,4),(2,5),(4,5),(3,4),(3,6),(4,6),
    (6,7),(6,8),(7,8),(7,9),(7,11),(9,11),(8,10),(8,11),(10,11),(9,10),(9,12),(10,12),
    (0,0),(12,12)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem graph_loopless :
    ∀ e : E, (e.1, (pairs e.2).1) ≠ (if e.2.val < 24 then e.1 else e.1 + 1, (pairs e.2).2) :=
  of_decide_eq_true rfl

def graph : Graph V E where
  a e := (e.1, (pairs e.2).1)
  b e := (if e.2.val < 24 then e.1 else e.1 + 1, (pairs e.2).2)
  loopless := graph_loopless

def seg (i : Fin 3) : Fin 6 → Finset E :=
  ![{(i,24),(i+2,24)}, {(i,0),(i,1)}, {(i,10),(i,11)},
    {(i,12),(i,13)}, {(i,22),(i,23)}, {(i,25),(i+2,25)}]

def weights (e : E) : ℝ := ∑ i : Fin 3, ∑ j : Fin 6, bit (seg i j) e

/-- Graph-level tour-cost certificate on the explicit 39-vertex weighted diamond graph `Diamonds.graph`:
proves scaled/shifted half-vector cost `327`, spanning Eulerian tour lower bound `≥ 391`, and `(7/6) * 327 < 391`.
The shortest-path positive metric on $K_{39}$, Held–Karp LP optimality, and transfer to complete metric TSP
are established in the companion manuscript. -/
theorem metricPrices {H : E → ℕ} (h : graph.Tour H) :
    16 * cost weights half + 39 = 327 ∧
    391 ≤ 16 * cost weights (fun e => ↑(H e)) + 39 ∧
    (7 : ℝ) / 6 * 327 < 391 := by sorry

end Diamonds
end PalomarTsp187
