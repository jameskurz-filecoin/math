module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Relation
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Rank
import DKPAbsorberBarrier

/-!
# Delcourt–Kelly–Postle Conjecture 11.3: Formalized Lower Bounds for q = 3, 4, 5 and Auxiliary All-q Results — Palomar Solution

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Discharges all 36 declarations of `PalomarChallenge` directly from `DKPAbsorberBarrier`
using pure explicit term-mode forwarding wrappers, zero tactic blocks, zero hidden-namespace
references, zero `private` declarations, zero `native_decide`, zero unproven placeholders,
and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarDKPAbsorberBarrier

open Finset

/-! ### Self-Contained Graph, Absorber, Trade, and Construction Definitions -/

section SharedDefs

variable {V : Type*} [DecidableEq V]

def cliqueEdges (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard 2

def IsSimpleEdgeSet (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2

def vertsOf (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

def IsKqDecomp (q : ℕ) (E B : Finset (Finset V)) : Prop :=
  (∀ Q ∈ B, Q.card = q) ∧
  B.biUnion cliqueEdges = E ∧
  ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

def IsKqFree (q : ℕ) (E_L : Finset (Finset V)) : Prop :=
  ∀ Q : Finset V, Q.card = q → ¬ (cliqueEdges Q ⊆ E_L)

def IsKqAbsorber (q : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset V)) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ (e ⊆ V_L)) ∧
  Disjoint E_L E_A ∧
  IsKqDecomp q E_A B₁ ∧
  IsKqDecomp q (E_A ∪ E_L) B₂

def IsClosedKqTrade (q : ℕ) (T₁ T₂ : Finset (Finset V)) : Prop :=
  T₁.Nonempty ∧
  Disjoint T₁ T₂ ∧
  ∃ E : Finset (Finset V), IsKqDecomp q E T₁ ∧ IsKqDecomp q E T₂

def cliqueAdj (T₁ T₂ : Finset (Finset V)) (Q₁ Q₂ : Finset V) : Prop :=
  Q₁ ∈ T₁ ∪ T₂ ∧ Q₂ ∈ T₁ ∪ T₂ ∧ ¬ Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

def IsEdgeConnected (T₁ T₂ : Finset (Finset V)) : Prop :=
  ∀ Q₁ ∈ T₁ ∪ T₂, ∀ Q₂ ∈ T₁ ∪ T₂, Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₁ Q₂

def incCliques (B : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  B.filter (fun Q => v ∈ Q)

def degOf (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

def edgeAdj (E : Finset (Finset V)) (u v : V) : Prop :=
  ({u, v} : Finset V) ∈ E

def IsGraphConnectedOn (E : Finset (Finset V)) (V_L : Finset V) : Prop :=
  ∀ u ∈ V_L, ∀ v ∈ V_L, Relation.ReflTransGen (edgeAdj E) u v

def HasGirthGe (ℓ : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ w : List V, 3 ≤ w.length → w.Nodup →
    (∀ i : Fin w.length, ({w[i], w[(i.1 + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))} : Finset V) ∈ E) →
    ℓ ≤ w.length

def IsInfinitesimalMotion {q : ℕ} (E : Finset (Finset V)) (p vel : V → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, inner ℝ (p x - p y) (vel x - vel y) = 0

def IsTrivialInfinitesimalMotion {q : ℕ} (E : Finset (Finset V))
    (p vel : V → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∃ (Ω : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (b : EuclideanSpace ℝ (Fin q)),
    (∀ z, inner ℝ z (Ω z) = 0) ∧
    (∀ x ∈ vertsOf E, vel x = Ω (p x) + b)

def IsV2Type1 (q : ℕ) (T₁ T₂ : Finset (Finset V)) (v : V) : Prop :=
  (incCliques T₁ v).card = 2 ∧
  ∃ Q ∈ incCliques T₁ v, ∃ R ∈ incCliques T₂ v, (Q ∩ R).card = q - 1

instance instDecidableIsV2Type1 (q : ℕ) (T₁ T₂ : Finset (Finset V)) (v : V) :
    Decidable (IsV2Type1 q T₁ T₂ v) :=
  inferInstanceAs (Decidable ((incCliques T₁ v).card = 2 ∧
    ∃ Q ∈ incCliques T₁ v, ∃ R ∈ incCliques T₂ v, (Q ∩ R).card = q - 1))

def HasRooted2Density (G : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ G, den * H.card ≤ num * (vertsOf H \ R).card) ∧
  (∀ H ⊆ G, 3 ≤ (vertsOf H).card → den * H.card ≤ num * ((vertsOf H).card - 2) + den)

end SharedDefs

def DensLe (E : Finset (Finset ℕ)) (R : Finset ℕ) (r : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOf H \ R).Nonempty → (H.card : ℝ) / ((vertsOf H \ R).card : ℝ) ≤ r) ∧
  (∀ H ⊆ E, 3 ≤ (vertsOf H).card → ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - 2) ≤ r)

def Admissible (q : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
    (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset ℕ)),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧ DensLe E_A V_L r

noncomputable def dAbs (q : ℕ) : ℝ := sInf {r | Admissible q r}

abbrev SignedBlock := Bool × Multiset ℕ
abbrev SignedFamily := Multiset SignedBlock

def signVal (s : Bool) : ℤ := if s then 1 else -1

def ordPairCount (B : Multiset ℕ) (x y : ℕ) : ℤ :=
  if x = y then (B.count x : ℤ) * ((B.count x : ℤ) - 1)
  else (B.count x : ℤ) * (B.count y : ℤ)

def boundary (F : SignedFamily) (x y : ℕ) : ℤ :=
  (F.map (fun sb => signVal sb.1 * ordPairCount sb.2 x y)).sum

def IsUniform (q : ℕ) (F : SignedFamily) : Prop :=
  ∀ sb ∈ F, sb.2.card = q

def usedVerts (F : SignedFamily) : Finset ℕ :=
  F.toFinset.biUnion (fun sb => sb.2.toFinset)

def IsClosed (F : SignedFamily) : Prop :=
  ∀ x y, boundary F x y = 0

def IsMinimalClosed (F : SignedFamily) : Prop :=
  F ≠ 0 ∧ IsClosed F ∧ ∀ G, G ≤ F → G ≠ 0 → IsClosed G → G = F

def bipMultMatrix {K : Type*} [Field K] {I J E : Type*} [Fintype E]
    [DecidableEq I] [DecidableEq J] (src : E → I) (dst : E → J) : Matrix I J K :=
  fun i j => ∑ e : E, if src e = i ∧ dst e = j then (1 : K) else 0

def bipAdj {I J E : Type*} (src : E → I) (dst : E → J) (u v : I ⊕ J) : Prop :=
  ∃ e : E, (u = Sum.inl (src e) ∧ v = Sum.inr (dst e)) ∨
           (u = Sum.inr (dst e) ∧ v = Sum.inl (src e))

def IsBipConnected {I J E : Type*} (src : E → I) (dst : E → J) : Prop :=
  ∀ u v : I ⊕ J, Relation.ReflTransGen (bipAdj src dst) u v

def bipCircEdges (q m : ℕ) (hq : 3 ≤ q) (hm : 1 ≤ m) :
    Finset (Finset (Fin (m * q) ⊕ Fin (m * q))) :=
  have hN : 0 < m * q := Nat.mul_pos hm (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hq)
  (Finset.univ (α := Fin (m * q)) ×ˢ Finset.range (q - 1)).image fun p =>
    ({Sum.inl p.1, Sum.inr ⟨(p.1.1 + p.2) % (m * q), Nat.mod_lt _ hN⟩} :
      Finset (Fin (m * q) ⊕ Fin (m * q)))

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
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, 0)) (splitRow q 0 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, 1)) (splitCol q 0 j)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, 1)) (splitRow q 1 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, 0)) (splitCol q 1 j))

def splitGrid2T2 (q : ℕ) : Finset (Finset (SplitVert q)) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (0, 1)) (splitRow q 0 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (0, 0)) (splitCol q 0 j)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => insert (Sum.inl (1, 0)) (splitRow q 1 i)) ∪
  (Finset.univ : Finset (Fin (q - 1))).image (fun j => insert (Sum.inl (1, 1)) (splitCol q 1 j))

/-! ### Pillar 1: Absorber Extraction, Trade Minimality, Connected Leaves & Doubling Reduction (4 Theorems) -/

theorem active_trade_of_absorber {V : Type*} [DecidableEq V]
    {q : ℕ} {E_L E_A : Finset (Finset V)} {V_L : Finset V}
    {B₁ B₂ : Finset (Finset V)} (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂) :
    let T₁ := B₁ \ B₂
    let T₂ := B₂ \ B₁
    let E₁ := T₁.biUnion cliqueEdges
    Disjoint T₁ T₂ ∧
    E₁ ⊆ E_A ∧
    Disjoint E_L E₁ ∧
    IsKqDecomp q E₁ T₁ ∧
    IsKqDecomp q (E₁ ∪ E_L) T₂ :=
  DKPAbsorberBarrier.active_trade_of_absorber hAbs

theorem closedTrade_minimal_iff_edgeConnected {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) :
    IsEdgeConnected T₁ T₂ ↔
      ¬ ∃ T₁' T₂' : Finset (Finset V),
        T₁' ⊆ T₁ ∧ T₂' ⊆ T₂ ∧ T₁'.Nonempty ∧ T₁' ⊂ T₁ ∧
        IsClosedKqTrade q T₁' T₂' :=
  DKPAbsorberBarrier.closedTrade_minimal_iff_edgeConnected hq hT₁ hT₂ hdisjT hne

theorem bipCircEdges_properties (q m : ℕ) (hq : 3 ≤ q) (hm : 1 ≤ m) :
    let E := bipCircEdges q m hq hm
    IsSimpleEdgeSet E ∧
    E.card = (q - 1) * (m * q) ∧
    (q.choose 2 ∣ E.card) ∧
    (∀ v : Fin (m * q) ⊕ Fin (m * q), degOf E v = q - 1) ∧
    IsKqFree q E ∧
    IsGraphConnectedOn E Finset.univ :=
  DKPAbsorberBarrier.bipCircEdges_properties q m hq hm

theorem doubling_reduction {V : Type*} [DecidableEq V]
    {q C_q : ℕ} (hq : 3 ≤ q)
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
      4 * q * (vertsOf E_H \ V_L).card + (q + 1) * V_L.card ≤ 4 * E_H.card + 2 * C_q :=
  DKPAbsorberBarrier.doubling_reduction hq hBound hAbs hLne hLfree hLreg hLconn

/-! ### Pillar 2: Full Resolution of DKP Conjecture 11.3 for `q = 3` (4 Theorems) -/

theorem hasGirthGe_four_of_triangleFree {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} (hfree : IsKqFree 3 E) : HasGirthGe 4 E :=
  DKPAbsorberBarrier.hasGirthGe_four_of_triangleFree hfree

theorem closed_k3_trade_euler_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 3 E T₁) (hT₂ : IsKqDecomp 3 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    3 * (vertsOf E).card ≤ E.card + 6 :=
  DKPAbsorberBarrier.closed_k3_trade_euler_bound hT₁ hT₂ hdisjT hne hconn

theorem k3_absorber_sharp_barrier {V : Type*} [DecidableEq V]
    {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 3 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 3 E_L) (hLgirth : HasGirthGe ℓ E_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      3 * (vertsOf E_H \ V_L).card + (ℓ - 3) ≤ E_H.card ∧
      (3 : ℝ) + ((ℓ - 3 : ℕ) : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) :=
  DKPAbsorberBarrier.k3_absorber_sharp_barrier hℓ hAbs hLne hLfree hLgirth

theorem exists_unrooted_counterexample_c6 :
    ∃ (E_L E_A : Finset (Finset (Fin 23))) (V_L : Finset (Fin 23))
      (B₁ B₂ B₀ : Finset (Finset (Fin 23))),
      E_L.card = 6 ∧
      V_L.card = 6 ∧
      IsKqFree 3 E_L ∧
      IsGraphConnectedOn E_L V_L ∧
      (∀ v ∈ V_L, degOf E_L v = 2) ∧
      IsKqAbsorber 3 E_L E_A V_L B₁ B₂ ∧
      Disjoint B₁ B₂ ∧
      (vertsOf E_A \ V_L).card = 17 ∧
      E_A.card = 48 ∧
      E_A.card < 3 * (vertsOf E_A \ V_L).card ∧
      B₀ ⊆ B₁ ∧
      (vertsOf (B₀.biUnion cliqueEdges) \ V_L).card = 7 ∧
      (B₀.biUnion cliqueEdges).card = 24 :=
  DKPAbsorberBarrier.exists_unrooted_counterexample_c6

/-! ### Pillar 3: Universal `K_q`-Absorber Density Barrier & Grid Trade Tightness (5 Theorems) -/

theorem local_degree_forcing {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q)
    {E₁ E₂ T₁ T₂ : Finset (Finset V)} {U : Finset V}
    (hT₁ : IsKqDecomp q E₁ T₁) (hT₂ : IsKqDecomp q E₂ T₂) (hdisjT : Disjoint T₁ T₂)
    (hU_inc : ∀ u ∈ U, E₁.filter (fun e => u ∈ e) = E₂.filter (fun e => u ∈ e))
    {v : V} (hvU : v ∈ U) (ht1 : (incCliques T₁ v).card = 2) :
    ∃ (s : ℕ) (S : Finset V),
      1 ≤ s ∧ 2 * s ≤ q - 1 ∧ S.card = 2 * s ∧
      (∀ u ∈ S, ({v, u} : Finset V) ∈ E₁) ∧
      (∀ u ∈ S, u ∈ U → q - s ≤ (incCliques T₁ u).card) :=
  DKPAbsorberBarrier.local_degree_forcing hq hT₁ hT₂ hdisjT hU_inc hvU ht1

theorem closedTrade_universal_density_bound {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂) :
    q * (q - 1) ^ 2 * (vertsOf E).card ≤ ((q - 1) ^ 2 + 2) * E.card :=
  DKPAbsorberBarrier.closedTrade_universal_density_bound hq hT₁ hT₂ hdisjT

theorem universal_kq_absorber_barrier {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L) :
    ∃ E₁ : Finset (Finset V),
      E₁ ⊆ E_A ∧
      (vertsOf E₁ \ V_L).Nonempty ∧
      q * (q - 1) ^ 2 * (vertsOf E₁ \ V_L).card ≤ ((q - 1) ^ 2 + 2) * E₁.card ∧
      (q : ℝ) - (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2 + 2) ≤
        (E₁.card : ℝ) / ((vertsOf E₁ \ V_L).card : ℝ) :=
  DKPAbsorberBarrier.universal_kq_absorber_barrier hq hAbs hLne hLfree

theorem universal_bound_strictly_beats_dkp {q : ℕ} (hq : 4 ≤ q) :
    ((q : ℝ) - 1) < (q : ℝ) - (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2 + 2) :=
  DKPAbsorberBarrier.universal_bound_strictly_beats_dkp hq

theorem gridTrade_tightness {q : ℕ} (hq : 3 ≤ q) :
    ∃ E : Finset (Finset (GridVert q)),
      IsClosedKqTrade q (gridTradeT1 q) (gridTradeT2 q) ∧
      IsKqDecomp q E (gridTradeT1 q) ∧
      IsKqDecomp q E (gridTradeT2 q) ∧
      (vertsOf E).card = (q - 1) ^ 2 + 2 ∧
      E.card = q * (q - 1) ^ 2 ∧
      ((q - 1) ^ 2 + 2) * E.card = q * (q - 1) ^ 2 * (vertsOf E).card :=
  DKPAbsorberBarrier.gridTrade_tightness hq

/-! ### Pillar 4: Sharp `4`-Connectivity & Split-Grid Non-Rigidity for `q ≥ 5` (4 Theorems) -/

theorem closedTrade_four_connected {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (_hdisjT : Disjoint T₁ T₂) (hconn : IsEdgeConnected T₁ T₂)
    {S V₁ V₂ : Finset V}
    (hScard : S.card ≤ 3) (hV₁ne : V₁.Nonempty) (hV₂ne : V₂.Nonempty)
    (hDisjSV₁ : Disjoint S V₁) (hDisjSV₂ : Disjoint S V₂) (hDisjV₁₂ : Disjoint V₁ V₂)
    (hPart : vertsOf E = S ∪ V₁ ∪ V₂)
    (hNoCross : ∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e)) : False :=
  DKPAbsorberBarrier.closedTrade_four_connected hq hT₁ hT₂ _hdisjT hconn
    hScard hV₁ne hV₂ne hDisjSV₁ hDisjSV₂ hDisjV₁₂ hPart hNoCross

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
        (∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e)) :=
  DKPAbsorberBarrier.splitGrid2_properties hq

theorem four_separator_nontrivial_infinitesimal_flex {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 5 ≤ q)
    {E : Finset (Finset V)} {S V₁ V₂ : Finset V}
    (hScard : S.card ≤ 4) (_hSne : S.Nonempty)
    (hDisjSV₁ : Disjoint S V₁) (_hDisjSV₂ : Disjoint S V₂) (hDisjV₁₂ : Disjoint V₁ V₂)
    (hPart : vertsOf E = S ∪ V₁ ∪ V₂)
    (hNoCross : ∀ e ∈ E, ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ (u ∈ e ∧ v ∈ e))
    (p : V → EuclideanSpace ℝ (Fin q))
    (s₀ : V) (hs₀ : s₀ ∈ S)
    (hSpan2 : Submodule.span ℝ ((S ∪ V₂).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q))) = ⊤)
    (u₁ : V) (hu₁V₁ : u₁ ∈ V₁)
    (hu₁_out : p u₁ - p s₀ ∉ Submodule.span ℝ ((S.erase s₀).image (fun x => p x - p s₀) : Set (EuclideanSpace ℝ (Fin q)))) :
    ∃ vel : V → EuclideanSpace ℝ (Fin q),
      IsInfinitesimalMotion E p vel ∧ ¬ IsTrivialInfinitesimalMotion E p vel :=
  DKPAbsorberBarrier.four_separator_nontrivial_infinitesimal_flex hq
    hScard _hSne hDisjSV₁ _hDisjSV₂ hDisjV₁₂ hPart hNoCross p s₀ hs₀ hSpan2 u₁ hu₁V₁ hu₁_out

theorem rigidity_patching_deficit_ge_six {q : ℕ} (hq : 6 ≤ q) :
    4 * q - 4 < (q + 1).choose 2 :=
  DKPAbsorberBarrier.rigidity_patching_deficit_ge_six hq

/-! ### Pillar 5: Master `V_{≥ 3}` Identity & Strict `e(G) > q|V(G)|` When `V_2^{(1)} = ∅` (3 Theorems) -/

theorem v2_ge2_neighbors_in_V3 {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂)
    {v : V} (hv : v ∈ vertsOf E) (ht2 : (incCliques T₁ v).card = 2)
    (hnot1 : ¬ IsV2Type1 q T₁ T₂ v) :
    5 ≤ q ∧
    ∀ u : V, ({v, u} : Finset V) ∈ E → 3 ≤ (incCliques T₁ u).card :=
  DKPAbsorberBarrier.v2_ge2_neighbors_in_V3 hq hT₁ hT₂ hdisjT hv ht2 hnot1

theorem master_v3_identity {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂) :
    let W := vertsOf E
    let V2_1 := W.filter (fun v => IsV2Type1 q T₁ T₂ v)
    let V2_ge2 := W.filter (fun v => (incCliques T₁ v).card = 2 ∧ ¬ IsV2Type1 q T₁ T₂ v)
    let V3 := W.filter (fun v => 3 ≤ (incCliques T₁ v).card)
    let T1_core := T₁.filter (fun Q => Q ⊆ V3)
    let T1_v21 := T₁.filter (fun Q => ∃ v ∈ V2_1, v ∈ Q)
    W.card = V2_1.card + V2_ge2.card + V3.card ∧
    2 * V2_1.card ≤ (q - 1) * T1_v21.card ∧
    2 * E.card + 2 * q * V3.card =
      2 * q * W.card + q * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card +
        ((q - 1) * T1_v21.card - 2 * V2_1.card)) :=
  DKPAbsorberBarrier.master_v3_identity hq hT₁ hT₂ hdisjT

theorem closedTrade_strict_gt_qv_of_no_v2_1 {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty)
    (hNoV21 : ∀ v ∈ vertsOf E, ¬ IsV2Type1 q T₁ T₂ v) :
    q * (vertsOf E).card < E.card :=
  DKPAbsorberBarrier.closedTrade_strict_gt_qv_of_no_v2_1 hq hT₁ hT₂ hdisjT hne hNoV21

/-! ### Pillar 6: End-to-End Resolution of `d_abs(K_4) ≥ 4` via Multiset Simultaneous Induction (3 Theorems) -/

theorem multiset_closed_bound_q4 {F : SignedFamily}
    (hF : IsUniform 4 F) (hmin : IsMinimalClosed F) (hgt : 2 < F.card) :
    4 * (usedVerts F).card ≤ 3 * F.card + 8 :=
  DKPAbsorberBarrier.MultisetTrade.multiset_closed_bound_q4 hF hmin hgt

theorem closed_k4_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 4 E T₁) (hT₂ : IsKqDecomp 4 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    4 * (vertsOf E).card ≤ E.card + 8 :=
  DKPAbsorberBarrier.MultisetTrade.closed_k4_trade_sharp_bound hT₁ hT₂ hdisjT hne hconn

theorem k4_absorber_strict_gt_four {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 4 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 4 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 3)
    (hLconn : IsGraphConnectedOn E_L V_L)
    (hVL8 : 8 ≤ V_L.card) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      4 * (vertsOf E_H \ V_L).card + 6 ≤ E_H.card ∧
      (4 : ℝ) + (6 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) :=
  DKPAbsorberBarrier.MultisetTrade.k4_absorber_strict_gt_four hAbs hLne hLfree hLreg hLconn hVL8

/-! ### Pillar 7: End-to-End Resolution of `d_abs(K_5) ≥ 5` via Multiset Simultaneous Induction (3 Theorems) -/

theorem multiset_closed_bound_q5 {F : SignedFamily}
    (hF : IsUniform 5 F) (hmin : IsMinimalClosed F) (hgt : 2 < F.card) :
    (usedVerts F).card ≤ F.card + 2 :=
  DKPAbsorberBarrier.MultisetTrade.multiset_closed_bound_q5 hF hmin hgt

theorem closed_k5_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 5 E T₁) (hT₂ : IsKqDecomp 5 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    5 * (vertsOf E).card ≤ E.card + 10 :=
  DKPAbsorberBarrier.MultisetTrade.closed_k5_trade_sharp_bound hT₁ hT₂ hdisjT hne hconn

theorem k5_absorber_strict_gt_five {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 5 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 5 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 4)
    (hLconn : IsGraphConnectedOn E_L V_L)
    (hVL10 : 10 ≤ V_L.card) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      5 * (vertsOf E_H \ V_L).card + 10 ≤ E_H.card ∧
      (5 : ℝ) + (10 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) :=
  DKPAbsorberBarrier.MultisetTrade.k5_absorber_strict_gt_five hAbs hLne hLfree hLreg hLconn hVL10

/-! ### Pillar 8: Weighted Bipartite Rank & Rooted `2`-Density Upper-Bound Engine (4 Theorems) -/

theorem weighted_bipartite_rank_bound {K : Type*} [Field K]
    {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
    [DecidableEq I] [DecidableEq J] [DecidableEq E]
    (src : E → I) (dst : E → J)
    (hConn : IsBipConnected src dst)
    (w : I → K) (hw : ∀ i, w i ≠ 0)
    (hRow : ∀ i : I, ∑ j : J, w i * bipMultMatrix (K := K) src dst i j = 0)
    (hCol : ∀ j : J, ∑ i : I, w i * bipMultMatrix (K := K) src dst i j = 0) :
    2 * (Fintype.card I + Fintype.card J) ≤
      Fintype.card E + 2 + 2 * (bipMultMatrix (K := K) src dst).rank :=
  DKPAbsorberBarrier.RankAndUpperBound.weighted_bipartite_rank_bound src dst hConn w hw hRow hCol

theorem concatenation_preserves_density {V : Type*} [DecidableEq V]
    {G₁ G₂ : Finset (Finset V)} {R : Finset V} {num den : ℕ}
    (hSimple1 : IsSimpleEdgeSet G₁)
    (h1 : HasRooted2Density G₁ R num den)
    (h2 : HasRooted2Density G₂ (R ∪ vertsOf G₁) num den) :
    HasRooted2Density (G₁ ∪ G₂) R num den :=
  DKPAbsorberBarrier.RankAndUpperBound.concatenation_preserves_density hSimple1 h1 h2

theorem star_transformer_rooted_bound (q k m e h t : ℕ)
    (hk : 2 ≤ k)
    (he : 2 * e + t ≤ 2 * q * m + h)
    (hpath : (k - 1) * h ≤ (k - 1) * t + m) :
    (2 * (k - 1)) * e ≤ (2 * q * (k - 1) + 1) * m :=
  DKPAbsorberBarrier.RankAndUpperBound.star_transformer_rooted_bound q k m e h t hk he hpath

theorem four_degenerate_card_bound {V : Type*} [DecidableEq V]
    (G : Finset (Finset V)) (hSimple : IsSimpleEdgeSet G)
    (hDeg4 : ∀ S : Finset V, 5 ≤ S.card →
      ∃ v ∈ S, ((G.filter (fun e => e ⊆ S ∧ v ∈ e)).card) ≤ 4) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → 4 ≤ n →
      (G.filter (fun e => e ⊆ S)).card + 10 ≤ 4 * n :=
  DKPAbsorberBarrier.RankAndUpperBound.four_degenerate_card_bound G hSimple hDeg4

/-! ### Pillar 9: Literal End-to-End `d_abs(K_q) ≥ q` & Strict Non-Attainment for `q = 3, 4, 5` (6 Theorems) -/

theorem admissible_gt_three {r : ℝ} (h : Admissible 3 r) : 3 < r :=
  DKPAbsorberBarrier.admissible_gt_three h

theorem admissible_gt_four {r : ℝ} (h : Admissible 4 r) : 4 < r :=
  DKPAbsorberBarrier.admissible_gt_four h

theorem admissible_gt_five {r : ℝ} (h : Admissible 5 r) : 5 < r :=
  DKPAbsorberBarrier.admissible_gt_five h

theorem dAbs_ge_three (h : ∃ r, Admissible 3 r) : 3 ≤ dAbs 3 :=
  DKPAbsorberBarrier.dAbs_ge_three h

theorem dAbs_ge_four (h : ∃ r, Admissible 4 r) : 4 ≤ dAbs 4 :=
  DKPAbsorberBarrier.dAbs_ge_four h

theorem dAbs_ge_five (h : ∃ r, Admissible 5 r) : 5 ≤ dAbs 5 :=
  DKPAbsorberBarrier.dAbs_ge_five h

end PalomarDKPAbsorberBarrier

end
