module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Relation

/-!
# Complete Resolution of Delcourt–Kelly–Postle Conjecture 11.3 (`∀ q ≥ 3, d_abs(K_q) = q`) — Palomar Challenge

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Compact, Mathlib-only challenge statement defining finite simple graphs (`Finset (Finset V)`),
`K_q`-decompositions, `K_q`-divisibility, `K_q`-absorbers, closed `K_q`-trades, rooted `2`-density
(`DensLe`), admissibility (`Admissible`), and `dAbs q := sInf {r | Admissible q r}` matching
Delcourt–Kelly–Postle (`arXiv:2402.17857`, Definitions 1.7–1.10), together with 24 headline
theorems resolving Conjecture 11.3 unconditionally for every `q ≥ 3` (including the strict `q ≥ 8`
mixed-trade gap and explicit parametric sharpness witnesses at `q = 6, 7` and all `q ≥ 4`). Every
definition and theorem is discharged character-for-character verbatim in `PalomarSolution.lean` via
pure term-mode forwarding with zero `sorry`, zero `by`, zero `private`, zero `native_decide`, and
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarDKPAbsorberBarrier

open Finset

/-! ### Self-Contained Graph, Absorber, Trade, and Rooted Density Definitions -/

section SharedDefs

variable {V : Type*} [DecidableEq V]

def cliqueEdges (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard 2

def IsSimpleEdgeSet (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2

def vertsOf (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

def degOf (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

def IsKqDecomp (q : ℕ) (E B : Finset (Finset V)) : Prop :=
  (∀ Q ∈ B, Q.card = q) ∧
  B.biUnion cliqueEdges = E ∧
  ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

def IsKqFree (q : ℕ) (E_L : Finset (Finset V)) : Prop :=
  ∀ Q : Finset V, Q.card = q → ¬ (cliqueEdges Q ⊆ E_L)

def IsKqDivisible (q : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (q.choose 2 ∣ E_L.card) ∧
  (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v)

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

def edgeAdj (E : Finset (Finset V)) (u v : V) : Prop :=
  ({u, v} : Finset V) ∈ E

def IsGraphConnectedOn (E : Finset (Finset V)) (V_L : Finset V) : Prop :=
  ∀ u ∈ V_L, ∀ v ∈ V_L, Relation.ReflTransGen (edgeAdj E) u v

def HasRooted2Density (G : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ G, den * H.card ≤ num * (vertsOf H \ R).card) ∧
  (∀ H ⊆ G, 3 ≤ (vertsOf H).card → den * H.card ≤ num * ((vertsOf H).card - 2) + den)

def twinPairs (q : ℕ) (T₁ T₂ : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  (T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)

def residualCount (q : ℕ) (T₁ T₂ : Finset (Finset V)) : ℕ :=
  (T₁ \ (twinPairs q T₁ T₂).image Prod.fst).card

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

/-! ### Part 1: Unconditional All-`q` Resolution of DKP Conjecture 11.3 (5 Theorems) -/

theorem dAbs_eq_all_q (q : ℕ) (hq : 3 ≤ q) : dAbs q = (q : ℝ) := by
  sorry

theorem admissible_gt_all_q {q : ℕ} {r : ℝ} (hq : 3 ≤ q) (h : Admissible q r) : (q : ℝ) < r := by
  sorry

theorem dAbs_ge_all_q {q : ℕ} (hq : 3 ≤ q) : (q : ℝ) ≤ dAbs q := by
  sorry

theorem dAbs_le_all_q {q : ℕ} (hq : 3 ≤ q) : dAbs q ≤ (q : ℝ) := by
  sorry

theorem admissible_q_add_eps {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    Admissible q ((q : ℝ) + ε) := by
  sorry

/-! ### Part 2: Self-Contained Initial & Arbitrarily Tight `K_q`-Absorber Existence (2 Theorems) -/

theorem exists_initial_kq_absorber {q : ℕ} (hq : 3 ≤ q)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsKqDivisible q E_L V_L) :
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)), IsKqAbsorber q E_L E_A V_L B₁ B₂ := by
  sorry

theorem exists_dense_kq_absorber {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsKqDivisible q E_L V_L) :
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧
      HasRooted2Density E_A V_L (q * k + 1) k := by
  sorry

/-! ### Part 3: Sharp Closed-Trade Lower Bounds for `q = 3, 4, 5, 6, ≥ 7` and All `q ≥ 3` (6 Theorems) -/

theorem closed_kq_trade_sharp_bound_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 3 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  sorry

theorem closed_k3_trade_euler_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 3 E T₁) (hT₂ : IsKqDecomp 3 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    3 * (vertsOf E).card ≤ E.card + 6 := by
  sorry

theorem closed_k4_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 4 E T₁) (hT₂ : IsKqDecomp 4 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    4 * (vertsOf E).card ≤ E.card + 8 := by
  sorry

theorem closed_k5_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 5 E T₁) (hT₂ : IsKqDecomp 5 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    5 * (vertsOf E).card ≤ E.card + 10 := by
  sorry

theorem closed_kq_trade_sharp_bound_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade 6 T₁ T₂) (hT₁ : IsKqDecomp 6 E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    6 * (vertsOf E).card ≤ E.card + 12 := by
  sorry

theorem closed_kq_trade_sharp_bound_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade q T₁ T₂) (hT₁ : IsKqDecomp q E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  sorry

/-! ### Part 4: Sharp Mixed-Trade Stability Gap, Strict `q ≥ 8` Gap, Witnesses & Purity (10 Theorems) -/

theorem closed_kq_trade_mixed_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 6 E T₁) (hT₂ : IsKqDecomp 6 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount 6 T₁ T₂) :
    6 * (vertsOf E).card ≤ E.card + 3 := by
  sorry

theorem closed_kq_trade_mixed_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    q * (vertsOf E).card ≤ E.card := by
  sorry

theorem closed_kq_trade_mixed_strict_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    2 * q * (vertsOf E).card + q ≤ 2 * E.card := by
  sorry

theorem closed_kq_trade_mixed_odd_ge_nine {V : Type*} [DecidableEq V] {q : ℕ} (hq9 : 9 ≤ q)
    (hodd : q % 2 = 1) {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    q * (vertsOf E).card + q ≤ E.card := by
  sorry

theorem closed_kq_trade_pure_of_lt_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 6 E T₁) (hT₂ : IsKqDecomp 6 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card + 3 < 6 * (vertsOf E).card) :
    residualCount 6 T₁ T₂ = 0 := by
  sorry

theorem closed_kq_trade_pure_of_lt_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card < q * (vertsOf E).card) :
    residualCount q T₁ T₂ = 0 := by
  sorry

theorem closed_kq_trade_pure_of_lt_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : 2 * E.card < 2 * q * (vertsOf E).card + q) :
    residualCount q T₁ T₂ = 0 := by
  sorry

theorem mixed_trade_witness_family (q : ℕ) (hq : 4 ≤ q) :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade q T₁ T₂ ∧ IsKqDecomp q E T₁ ∧ IsKqDecomp q E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount q T₁ T₂ = 1 ∧
      (vertsOf E).card = q + 2 + 2 * (q - 1) ^ 2 ∧ E.card = (4 * q - 1) * q.choose 2 := by
  sorry

theorem mixed_trade_witness_six :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 6 T₁ T₂ ∧ IsKqDecomp 6 E T₁ ∧ IsKqDecomp 6 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount 6 T₁ T₂ = 1 ∧
      (vertsOf E).card = 58 ∧ E.card = 345 := by
  sorry

theorem mixed_trade_witness_seven :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 7 T₁ T₂ ∧ IsKqDecomp 7 E T₁ ∧ IsKqDecomp 7 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount 7 T₁ T₂ = 1 ∧
      (vertsOf E).card = 81 ∧ E.card = 567 := by
  sorry

/-! ### Part 5: Doubling Reduction (1 Theorem) -/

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
      4 * q * (vertsOf E_H \ V_L).card + (q + 1) * V_L.card ≤ 4 * E_H.card + 2 * C_q := by
  sorry

end PalomarDKPAbsorberBarrier

end
