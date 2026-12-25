module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Flagship Paper 12 (`DegSeqVizing`) — Palomar Challenge

Standalone Mathlib-only Challenge stating 38 machine-checked Lean 4.37.0 theorems across all
five structural, algebraic, analytic, Fourier/CLT, unimodal/asymptotic, and enumeration-domain
layers of Paper 12 (*The Sharp `G(n, m)` Domination Concentration Threshold at `m = n^{5/4}`
and Exact Vizing's Conjecture Down to `n^{-4/5 + ε}`*):

- **Layer 1 (`BlockFactorization` & `WalshAndTrees` — Propositions 2.1–2.3):** exact `SimpleGraph`
  block-and-bipartite cardinality/probability factorization, Walsh star-level (`K_{1,r}`) and
  `2K₂` annihilation in `L²(G(n,p))`, general same-degree `P₄` Walsh difference formula with
  explicit `C₆` vs `2C₃` witnesses on `Fin 6`, regular-graph `injP4 + injC3 = |V| d (d - 1)²`,
  and exact regular-graph tree homomorphism count `Fintype.card (T →g G) = |V| d^{|W| - 1}`.
- **Layer 2 (`HeteroSimplicity` — Lemma 1-H, Lemma 10-H Step 1 & `Γ₁`, Lemma F):** exact
  irregular block-reduction identities, exact 4-class finite-sum cancellation with zero
  heterogeneity error, leading heterogeneous overlap coefficient `Γ₁ = -(1/2) a θ̂ σ²`,
  and affine reference profile `p_lin` with `d²/dx² Ā^{lin} ≡ 0`.
- **Layer 3 (`StratifiedUnequal` — `Lemma 7-H`):** exact unequal-block Hessian
  bounds, global exponent inequality, and complete unequal-block stratified-sample concavity
  over `Real.log` and `Finset`.
- **Layer 4 (`BivariateCLT` — `Lemma C`):** exact finite Fourier inversion on `[-π, π]` via
  `intervalIntegral`, moment orthogonalization, exact `Bin(m, p)` moments through order 4 and
  `v₂ = 2 σ⁴ (1 - 1 / m)`, and Steps 4–5 characteristic-function domination and triangle bounds.
- **Layer 5 (`TheoremE0`, `AsymptoticReductions`, `EnumHypotheses` — `Lemma A'`, `Theorems 1.1–1.3`,
  Enumeration Domains):** exact discrete unimodal interval-gap bound `L_int / G_gap + 3 β₀ L_int`,
  exact finite Paley–Zygmund/Chebyshev bound, `Filter.atTop` reductions for Theorems 1.3, 1.2(b),
  and 1.1 (invoking standalone machine-checked `Theorem E₀`), and complete asymptotic domain
  verification of `MW91 Thm 5.2`, `GMW06 Thm 1.3` (all cut pieces including `I–O` and higher terms),
  and `LW23 Prop 1.1(i)` on `n^{-4/5 + ε} ≤ p ≤ (ln n)^3 n^{-3/4}`.

All 38 theorems are proved in `PalomarSolution` with zero `sorry`, zero `native_decide`, zero
custom axioms, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarDegSeq

open Finset Filter Topology
open scoped Classical

/-! ### Self-Contained Mathlib Definitions -/

/-- Vertex degree of `v` in a finite `SimpleGraph V`. -/
noncomputable def degreeSeq {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => H.Adj v w)).card

/-- Class-degree matrix `c_{v, j} = |N_H(v) ∩ V_j|` for partition `cls : V → Fin k`. -/
noncomputable def classDegMatrix {V : Type*} [Fintype V] {k : ℕ}
    (H : SimpleGraph V) (cls : V → Fin k) (v : V) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun w => cls w = j ∧ H.Adj v w)).card

abbrev BlockV {V : Type*} {k : ℕ} (cls : V → Fin k) (i : Fin k) : Type _ :=
  {v : V // cls v = i}

abbrev BlockGraphs {V : Type*} [Fintype V] {k : ℕ}
    (cls : V → Fin k) (c : V → Fin k → ℕ) (i : Fin k) : Type _ :=
  {G : SimpleGraph (BlockV cls i) //
    ∀ v : BlockV cls i, (Finset.univ.filter (fun w : BlockV cls i => G.Adj v w)).card = c v.1 i}

abbrev ClassPair (k : ℕ) : Type :=
  {p : Fin k × Fin k // p.1 < p.2}

abbrev BipartiteGraphs {V : Type*} [Fintype V] {k : ℕ}
    (cls : V → Fin k) (c : V → Fin k → ℕ) (i j : Fin k) : Type _ :=
  {R : BlockV cls i → BlockV cls j → Prop //
    (∀ a : BlockV cls i, (Finset.univ.filter (fun b : BlockV cls j => R a b)).card = c a.1 j) ∧
    (∀ b : BlockV cls j, (Finset.univ.filter (fun a : BlockV cls i => R a b)).card = c b.1 i)}

noncomputable def walshEdgeVal (p : ℝ) : ℝ := Real.sqrt ((1 - p) / p)
noncomputable def walshNonEdgeVal (p : ℝ) : ℝ := -Real.sqrt (p / (1 - p))

noncomputable def chiEdge {V : Type*} (p : ℝ) (H : SimpleGraph V) (v w : V) : ℝ :=
  if H.Adj v w then walshEdgeVal p else walshNonEdgeVal p

noncomputable def offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

noncomputable def chiSym2 {V : Type*} (p : ℝ) (H : SimpleGraph V) (e : Sym2 V) : ℝ :=
  if e ∈ H.edgeSet then walshEdgeVal p else walshNonEdgeVal p

noncomputable def starElemSym {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) (v : V) (r : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ.erase v).powersetCard r, ∏ w ∈ S, chiEdge p H v w

noncomputable def psiStar {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) (r : ℕ) : ℝ :=
  ∑ v : V, starElemSym p H v r

noncomputable def psiK2 {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) : ℝ :=
  ∑ e ∈ offDiagSym2 V, chiSym2 p H e

noncomputable def psi2K2 {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ e₁ ∈ offDiagSym2 V,
    ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)),
      chiSym2 p H e₁ * chiSym2 p H e₂

noncomputable def gnpProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) : ℝ :=
  p ^ H.edgeFinset.card * (1 - p) ^ ((offDiagSym2 V).card - H.edgeFinset.card)

noncomputable def degFun {V : Type*} [Fintype V] (H : SimpleGraph V) : V → ℕ :=
  fun v => H.degree v

noncomputable def condExpDeg {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (X : SimpleGraph V → ℝ) (H : SimpleGraph V) : ℝ :=
  (∑ H' ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H' => degFun H' = degFun H),
      gnpProb p H' * X H') /
  (∑ H' ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H' => degFun H' = degFun H),
      gnpProb p H')

noncomputable def injP4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (V × V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d)).card

noncomputable def injC3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)).card

noncomputable def psiP4 {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (Finset.univ : Finset (V × V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d),
    chiEdge p H t.1 t.2.1 * chiEdge p H t.2.1 t.2.2.1 * chiEdge p H t.2.2.1 t.2.2.2

def graphC6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h =>
    let h' : (u.val + 1) % 6 = u.val := h.elim id id
    match u, h' with
    | ⟨0, _⟩, h' => Nat.succ_ne_self 0 h'
    | ⟨1, _⟩, h' => Nat.succ_ne_self 1 h'
    | ⟨2, _⟩, h' => Nat.succ_ne_self 2 h'
    | ⟨3, _⟩, h' => Nat.succ_ne_self 3 h'
    | ⟨4, _⟩, h' => Nat.succ_ne_self 4 h'
    | ⟨5, _⟩, h' => Nat.zero_ne_add_one 4 ((Nat.mod_self 6).symm.trans h')⟩

def graph2C3 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def lemma1HNum {V : Type*} (dhat : ℝ) (P Comp : Finset V) (d c : V → ℝ) : ℝ :=
  (∑ w ∈ Comp, (2 * c w * d w - (dhat - 1) * c w - c w * (c w + 1))) +
    ∑ v ∈ P, d v * (d v - dhat)

noncomputable def pLin {V : Type*} (p0 cov : V → ℝ) (xhat Vhat x : ℝ) (v : V) : ℝ :=
  p0 v + ((x - xhat) / Vhat) * cov v

noncomputable def AbarLin {V : Type*} [Fintype V]
    (p0 cov : V → ℝ) (xhat Vhat : ℝ) (phi : V → ℝ) (x : ℝ) : ℝ :=
  ∑ v : V, pLin p0 cov xhat Vhat x v * phi v

noncomputable def klDiv (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))

noncomputable def h7H (fStar f ω : ℝ) : ℝ :=
  (1 + ω) * Real.log (1 + ω) + (1 - f) * Real.log (1 - f) -
    (1 + ω - f) * Real.log (1 + ω - f) + ω * Real.log (1 - fStar)

def binomPMF (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)

def openNbhd {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

def closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

def closedNbhdSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

def missedSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  Finset.univ \ closedNbhdSet G T

def Covers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  T ⊆ closedNbhdSet G S

noncomputable def domNumTarget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}

noncomputable def domNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  domNumTarget G Finset.univ

def blockedSet {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : Finset W :=
  (closedNbhdSet H T \ T).filter (fun v => closedNbhd H v ⊆ closedNbhdSet H T)

def blockedCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  (blockedSet H T).card

def overlapCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  ∑ v ∈ closedNbhdSet H T \ T, ((openNbhd H v ∩ T).card - 1)

def bDeg {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) : ℕ :=
  (openNbhd H v).card + 2

/-! ### Layer 1: Exact `SimpleGraph` Block Factorization, Walsh Annihilation, `P₄` Witness, and Regular-Graph Trees -/

theorem card_simpleGraphs_with_classDeg {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (cls : V → Fin k) (D : V → ℕ) (c : V → Fin k → ℕ)
    (hcons : ∀ v : V, ∑ j : Fin k, c v j = D v) :
    Fintype.card {H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c} =
      (∏ i : Fin k, Fintype.card (BlockGraphs cls c i)) *
      (∏ p : ClassPair k, Fintype.card (BipartiteGraphs cls c p.1.1 p.1.2)) := by
  sorry

theorem prob_classDeg_eq_prod_div {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (cls : V → Fin k) (D : V → ℕ) (c : V → Fin k → ℕ)
    (hcons : ∀ v : V, ∑ j : Fin k, c v j = D v) :
    ((Fintype.card {H : SimpleGraph V // degreeSeq H = D ∧ classDegMatrix H cls = c} : ℝ) /
      (Fintype.card {H : SimpleGraph V // degreeSeq H = D} : ℝ)) =
      ((∏ i : Fin k, (Fintype.card (BlockGraphs cls c i) : ℝ)) *
       (∏ p : ClassPair k, (Fintype.card (BipartiteGraphs cls c p.1.1 p.1.2) : ℝ))) /
      (Fintype.card {H : SimpleGraph V // degreeSeq H = D} : ℝ) := by
  sorry

theorem walshEdge_orthonormal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * walshEdgeVal p + (1 - p) * walshNonEdgeVal p = 0 ∧
    p * (walshEdgeVal p) ^ 2 + (1 - p) * (walshNonEdgeVal p) ^ 2 = 1 := by
  sorry

theorem starElemSym_eq_krawtchouk {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) (v : V) (r : ℕ) :
    starElemSym p H v r =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose (H.degree v) j : ℝ) *
        (Nat.choose (Fintype.card V - 1 - H.degree v) (r - j) : ℝ) *
        (walshEdgeVal p) ^ j * (walshNonEdgeVal p) ^ (r - j) := by
  sorry

theorem psiK2_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (H : SimpleGraph V) :
    (psiK2 p H) ^ 2 =
      (∑ e ∈ offDiagSym2 V, (chiSym2 p H e) ^ 2) +
      2 * psiStar p H 2 +
      2 * psi2K2 p H := by
  sorry

theorem walsh_star_and_2K2_annihilation {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (X : SimpleGraph V → ℝ) :
    (∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psiK2 p H = 0) ∧
    (∀ r : ℕ, ∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psiStar p H r = 0) ∧
    (∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psi2K2 p H = 0) := by
  sorry

theorem psiP4_sub_eq_of_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) :
    psiP4 p H₁ - psiP4 p H₂ =
      (1 / 2 : ℝ) * (walshEdgeVal p - walshNonEdgeVal p) ^ 3 *
        ((injP4 H₁ : ℝ) - (injP4 H₂ : ℝ)) := by
  sorry

theorem c6_vs_2c3_deg_and_P4 :
    (∀ v : Fin 6, graphC6.degree v = 2) ∧
    (∀ v : Fin 6, graph2C3.degree v = 2) ∧
    injP4 graphC6 = 12 ∧
    injP4 graph2C3 = 0 := by
  sorry

theorem psiP4_not_degMeasurable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    psiP4 p graphC6 ≠ psiP4 p graph2C3 := by
  sorry

theorem regular_injP4_add_injC3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    injP4 G + injC3 G = Fintype.card V * d * (d - 1) ^ 2 := by
  sorry

theorem hom_tree_regular {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (T : SimpleGraph W) (hT : T.IsTree) :
    Fintype.card (T →g G) = Fintype.card V * d ^ (Fintype.card W - 1) := by
  sorry

/-! ### Layer 2: Heterogeneous Block Simplicity, Ten-Piece Identities (`R4`), and Affine `Lemma F` (`R3`) -/

theorem lemma1H_hetero_block_reduction {V : Type*} [DecidableEq V]
    (P O : Finset V) (hdisj : Disjoint P O)
    (d C : V → ℕ) (hC : ∀ w ∈ O, C w ≤ d w)
    (hM : 0 < ∑ v ∈ P ∪ O, (d v : ℝ))
    (hMO : 0 < (∑ w ∈ O, (d w : ℝ)) - ∑ w ∈ O, (C w : ℝ)) :
    let M : ℝ := ∑ v ∈ P ∪ O, (d v : ℝ)
    let M2 : ℝ := ∑ v ∈ P ∪ O, (d v : ℝ) * ((d v : ℝ) - 1)
    let dhat : ℝ := 1 + M2 / M
    let k' : ℝ := ∑ w ∈ O, (C w : ℝ)
    let B1 : ℝ := ∑ w ∈ O, (C w : ℝ) * (d w : ℝ)
    let B2 : ℝ := ∑ w ∈ O, (C w : ℝ) * ((C w : ℝ) + 1)
    let MO : ℝ := (∑ w ∈ O, (d w : ℝ)) - k'
    let M2O : ℝ := ∑ w ∈ O, (((d w - C w : ℕ) : ℝ) * (((d w - C w : ℕ) : ℝ) - 1))
    let Y : ℝ := (2 * B1 - B2 - (dhat - 1) * k' + ∑ v ∈ P, (d v : ℝ) * ((d v : ℝ) - dhat)) / MO
    let lam : ℝ := M2 / (2 * M)
    let lamO : ℝ := M2O / (2 * MO)
    (∑ v ∈ P ∪ O, (d v : ℝ) * ((d v : ℝ) - dhat) = 0) ∧
    (Y = 2 * (lam - lamO)) ∧
    ((lam - lamO) * (1 + lam + lamO) = (dhat / 2) * Y - Y ^ 2 / 4) := by
  sorry

theorem lemma10H_step1_identities {V : Type*} [DecidableEq V]
    (dhat : ℝ) (I A B O : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hIO : Disjoint I O)
    (hAB : Disjoint A B) (hAO : Disjoint A O) (hBO : Disjoint B O)
    (d cI cA cB : V → ℝ) :
    let c1 : V → ℝ := fun w => cI w + cA w
    let c2 : V → ℝ := fun w => cI w + cB w
    let C : V → ℝ := fun w => cI w + cA w + cB w
    let N1 : ℝ := lemma1HNum dhat (I ∪ A) (B ∪ O) d c1
    let N2 : ℝ := lemma1HNum dhat (I ∪ B) (A ∪ O) d c2
    let NO : ℝ := lemma1HNum dhat (I ∪ A ∪ B) O d C
    let Ncross : ℝ :=
      (∑ w ∈ O, (2 * cI w * d w - (dhat - 1) * cI w - cI w * (cI w + 1))) +
      (∑ w ∈ B, (2 * c1 w * d w - (dhat - 1) * c1 w - c1 w * (c1 w + 1))) +
      (∑ w ∈ A, (2 * c2 w * d w - (dhat - 1) * c2 w - c2 w * (c2 w + 1))) +
      2 * (∑ w ∈ O, cA w * cB w) +
      ∑ v ∈ I, d v * (d v - dhat)
    let MU1 : ℝ := (∑ w ∈ B ∪ O, d w) - ∑ w ∈ B ∪ O, c1 w
    let MO : ℝ := (∑ w ∈ O, d w) - ∑ w ∈ O, C w
    let DB : ℝ := ∑ w ∈ B, d w
    let k2 : ℝ := ∑ w ∈ A ∪ O, c2 w
    let ET2A : ℝ := ∑ w ∈ A, c2 w
    let ET1B : ℝ := ∑ w ∈ B, c1 w
    let EIO : ℝ := ∑ w ∈ O, cI w
    (NO = N1 + N2 - Ncross) ∧
    (MU1 - MO = DB + k2 - ET2A - ET1B - EIO) ∧
    (∑ w ∈ O, cA w * (cA w - 1) =
      (∑ w ∈ B ∪ O, c1 w * (c1 w - 1)) - (∑ w ∈ B, c1 w * (c1 w - 1)) -
      2 * (∑ w ∈ O, cA w * cI w) - ∑ w ∈ O, cI w * (cI w - 1)) := by
  sorry

theorem lemma10H_R4_leading_gamma1 (dbar rho th s2 : ℝ) (hd : dbar ≠ 0) :
    let a : ℝ := rho * dbar
    let R2 : ℝ := dbar + th * s2
    let RI1 : ℝ := dbar + 2 * th * s2
    let RIO : ℝ := dbar + 2 * th * s2
    let RI2 : ℝ := dbar + 2 * th * s2
    let theta2 : ℝ := a
    let g4 : ℝ := rho
    let dhatI : ℝ := dbar
    let dhat : ℝ := dbar
    let k1_over_MO : ℝ := rho * (1 + th * s2 / dbar)
    let term_AO_IO : ℝ := (1 / 2 : ℝ) * a * (RI1 - RIO)
    let term_BO : ℝ := theta2 * ((1 / 2 : ℝ) * RI2 - R2) + R2 * g4 * dhatI
    let term_OO_main : ℝ := -(dhat / 2) * (2 * dhatI - dhat) * k1_over_MO
    let term_OO_removed : ℝ := -(a / 2) * (2 * th * s2)
    term_AO_IO + term_BO + term_OO_main + term_OO_removed = -(1 / 2 : ℝ) * a * th * s2 := by
  sorry

theorem cb_covariance_moment_identities {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (d : V → ℝ) (P : Finset V → ℝ)
    (hP_sum : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, P T = 1) :
    let Ω := (Finset.univ : Finset V).powersetCard t
    let DT : Finset V → ℝ := fun T => ∑ u ∈ T, d u
    let p0 : V → ℝ := fun v => ∑ T ∈ Ω, if v ∈ T then P T else 0
    let xhat : ℝ := ∑ T ∈ Ω, P T * DT T
    let cov : V → ℝ := fun v => ∑ T ∈ Ω, P T * ((if v ∈ T then (1 : ℝ) else 0) - p0 v) * (DT T - xhat)
    let Vhat : ℝ := ∑ T ∈ Ω, P T * (DT T - xhat) ^ 2
    (∑ v : V, p0 v = (t : ℝ)) ∧
    (∑ v : V, d v * p0 v = xhat) ∧
    (∑ v : V, cov v = 0) ∧
    (∑ v : V, d v * cov v = Vhat) := by
  sorry

theorem lemmaF_affine_profile {V : Type*} [Fintype V]
    (d p0 cov phi : V → ℝ) (t xhat Vhat : ℝ)
    (hV : Vhat ≠ 0)
    (hp0 : ∑ v : V, p0 v = t)
    (hdp0 : ∑ v : V, d v * p0 v = xhat)
    (hcov0 : ∑ v : V, cov v = 0)
    (hdcov : ∑ v : V, d v * cov v = Vhat) :
    (∀ x : ℝ, ∑ v : V, pLin p0 cov xhat Vhat x v = t) ∧
    (∀ x : ℝ, ∑ v : V, d v * pLin p0 cov xhat Vhat x v = x) ∧
    (∀ x : ℝ, HasDerivAt (AbarLin p0 cov xhat Vhat phi)
      ((1 / Vhat) * ∑ v : V, cov v * phi v) x) ∧
    (∀ x : ℝ, deriv (deriv (AbarLin p0 cov xhat Vhat phi)) x = 0) := by
  sorry

/-! ### Layer 3: Unequal-Block Stratified-Sample Concavity (`Lemma 7-H`, Crown Jewel) -/

theorem lemma7H_hessian_bounds {f ω ωmax : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hω0 : 0 ≤ ω) (hωmax : ω ≤ ωmax) :
    let h_ff : ℝ := ω / ((1 - f) * (1 + ω - f))
    let h_fω : ℝ := 1 / (1 + ω - f)
    let h_ωω : ℝ := -f / ((1 + ω) * (1 + ω - f))
    (0 ≤ h_ff ∧ h_ff ≤ 4 * ωmax) ∧
    (0 < h_fω ∧ h_fω ≤ 2) ∧
    (h_ωω ≤ 0) := by
  sorry

theorem lemma7H_exponent_bound {ι : Type*} (J : Finset ι)
    (s f_j ωtilde : ι → ℝ) (fStar f ωbar ωmax : ℝ)
    (hs : ∀ j ∈ J, 0 ≤ s j)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hωj : ∀ j ∈ J, 0 ≤ ωtilde j ∧ ωtilde j ≤ ωmax)
    (hω0 : 0 ≤ ωbar) (hωmax : ωbar ≤ ωmax)
    (hmean_f : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hmean_ω : ∑ j ∈ J, s j * ωtilde j = (∑ j ∈ J, s j) * ωbar) :
    ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar) ≤
      2 * ωmax * (∑ j ∈ J, s j * (f_j j - f) ^ 2) +
        2 * (∑ j ∈ J, s j * |f_j j - f| * |ωtilde j - ωbar|) := by
  sorry

theorem lemma7H_full_unequal_block {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : β → ℕ) (c : β → ι → ℕ) (s f_j ωtilde : ι → ℝ) (f ωbar ωmax : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d v)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hωbar0 : 0 ≤ ωbar) (hωbar_le : ωbar ≤ ωmax)
    (hωj : ∀ j ∈ J, 0 ≤ ωtilde j ∧ ωtilde j ≤ ωmax)
    (hmean_f : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hωtilde : ∀ j ∈ J,
      let fStar : ℝ := f / (1 + ωbar)
      s j * ωtilde j =
        ∑ v ∈ V, (c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))))
    (hωbar_eq :
      let fStar : ℝ := f / (1 + ωbar)
      (∑ j ∈ J, s j) * ωbar =
        ∑ v ∈ V, (d v : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))))
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - f_j j / (1 + ωtilde j)) ^ (c v j) < 1) :
    let fStar : ℝ := f / (1 + ωbar)
    let g : ι → ℝ := fun j => f_j j / (1 + ωtilde j)
    let MU : ℝ := ∑ v ∈ V, (d v : ℝ)
    (∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j))) +
      ∑ j ∈ J, s j * klDiv (f_j j) (g j) ≤
      (∑ v ∈ V, Real.log (1 - (1 - fStar) ^ (d v))) + MU * klDiv f fStar +
        2 * ωmax * (∑ j ∈ J, s j * (f_j j - f) ^ 2) +
        2 * (∑ j ∈ J, s j * |f_j j - f| * |ωtilde j - ωbar|) := by
  sorry

/-! ### Layer 4: Bivariate Conditional CLT Exact Core (`Lemma C`) -/

theorem finite_fourier_inversion {α : Type*} (Ω : Finset α) (S : α → ℤ) (F : α → ℂ) :
    (∑ ω ∈ Ω, if S ω = 0 then F ω else 0) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∑ ω ∈ Ω, F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I)) := by
  sorry

theorem orthogonalized_moments_zero {α : Type*} (Ω : Finset α) (prob Z : α → ℝ)
    (hsum1 : ∑ ω ∈ Ω, prob ω = 1)
    (hmean0 : ∑ ω ∈ Ω, prob ω * Z ω = 0)
    (hvar_pos : 0 < ∑ ω ∈ Ω, prob ω * (Z ω) ^ 2) :
    let σ2 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 2
    let μ3 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 3
    let μ4 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 4
    let β2 : ℝ := μ3 / σ2
    let β3 : ℝ := μ4 / σ2
    let V2 : α → ℝ := fun ω => (Z ω) ^ 2 - σ2 - β2 * Z ω
    let V3 : α → ℝ := fun ω => (Z ω) ^ 3 - μ3 - β3 * Z ω
    (∑ ω ∈ Ω, prob ω * V2 ω = 0) ∧
    (∑ ω ∈ Ω, prob ω * V3 ω = 0) ∧
    (∑ ω ∈ Ω, prob ω * (V2 ω * Z ω) = 0) ∧
    (∑ ω ∈ Ω, prob ω * (V3 ω * Z ω) = 0) := by
  sorry

theorem binomial_exact_moments (m : ℕ) (p : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    let μ : ℝ := (m : ℝ) * p
    let σ2 : ℝ := (m : ℝ) * p * (1 - p)
    let μ3 : ℝ := σ2 * (1 - 2 * p)
    let μ4 : ℝ := 3 * σ2 ^ 2 + σ2 * (1 - 6 * p * (1 - p))
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k = 1) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) = 0) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 2 = σ2) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 3 = μ3) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 4 = μ4) ∧
    (μ4 - σ2 ^ 2 - μ3 ^ 2 / σ2 = 2 * σ2 ^ 2 * (1 - 1 / (m : ℝ))) := by
  sorry

theorem binomial_cf_norm_le_exp (m : ℕ) {p θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ Real.pi) :
    let σ2 : ℝ := (m : ℝ) * p * (1 - p)
    ‖((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m‖ ≤
      Real.exp (-2 * σ2 * θ ^ 2 / Real.pi ^ 2) := by
  sorry

theorem lemmaC_step4_cf_triangle_bound {α : Type*} (Ω : Finset α) (prob Z W : α → ℝ)
    (hprob : ∀ ω ∈ Ω, 0 ≤ prob ω)
    (hEW : ∑ ω ∈ Ω, prob ω * W ω = 0)
    (hEWZ : ∑ ω ∈ Ω, prob ω * (W ω * Z ω) = 0)
    (u' θ : ℝ) :
    ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ +
        (1 / 2 : ℝ) * |u'| * θ ^ 2 * (∑ ω ∈ Ω, prob ω * |W ω| * (Z ω) ^ 2) +
        (1 / 2 : ℝ) * u' ^ 2 * (∑ ω ∈ Ω, prob ω * (W ω) ^ 2) := by
  sorry

theorem lemmaC_step5_cf_outer_bound {α : Type*} (Ω : Finset α) (prob Z W : α → ℝ)
    (hprob : ∀ ω ∈ Ω, 0 ≤ prob ω) (u' θ : ℝ) :
    ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ +
        |u'| * (∑ ω ∈ Ω, prob ω * |W ω|) := by
  sorry

/-! ### Layer 5: Unimodal Averaging (`Lemma A'`), `Filter.atTop` Reductions (`Theorems 1.1–1.3`), & Enumeration Domains -/

theorem unimodal_interval_gap_bound {r : ℕ} (p : ℤ → ℝ) (m₀ : ℤ) (β₀ : ℝ)
    (a b : Fin r → ℤ) (L_int G_gap : ℕ)
    (hp_nn : ∀ m : ℤ, 0 ≤ p m)
    (hp_sum : ∀ S : Finset ℤ, ∑ m ∈ S, p m ≤ 1)
    (hp_max : ∀ m : ℤ, p m ≤ β₀)
    (hβ_nn : 0 ≤ β₀)
    (hmonoL : ∀ x y : ℤ, x ≤ y → y ≤ m₀ → p x ≤ p y)
    (hmonoR : ∀ x y : ℤ, m₀ ≤ x → x ≤ y → p y ≤ p x)
    (hL_pos : 1 ≤ L_int)
    (hG_pos : 1 ≤ G_gap)
    (hab : ∀ k : Fin r, a k ≤ b k)
    (hlen : ∀ k : Fin r, b k - a k + 1 ≤ (L_int : ℤ))
    (hgap : ∀ k₁ k₂ : Fin r, k₁ < k₂ → b k₁ + 1 + (G_gap : ℤ) ≤ a k₂) :
    ∑ k : Fin r, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤
      (L_int : ℝ) / (G_gap : ℝ) + 3 * β₀ * (L_int : ℝ) := by
  sorry

theorem second_moment_zero_prob_le {α : Type*} (Ω : Finset α) (prob X : α → ℝ)
    (hprob_nn : ∀ ω ∈ Ω, 0 ≤ prob ω)
    (hprob_sum : ∑ ω ∈ Ω, prob ω = 1)
    (hEX_pos : 0 < ∑ ω ∈ Ω, prob ω * X ω) :
    let EX : ℝ := ∑ ω ∈ Ω, prob ω * X ω
    let EX2 : ℝ := ∑ ω ∈ Ω, prob ω * (X ω) ^ 2
    (∑ ω ∈ Ω, if X ω = 0 then prob ω else 0) ≤ EX2 / EX ^ 2 - 1 := by
  sorry

theorem theorem3_of_lemmaD
    {Deg : ℕ → Type*} (Dtyp : ∀ n, Set (Deg n))
    (probLow probZero probTwoPt : ∀ n, Deg n → ℝ)
    (EX EX2 : ∀ n, Deg n → ℝ)
    (δ₁ ε₂ μ : ℕ → ℝ) (C : ℝ) (hC_nn : 0 ≤ C)
    (hunion : ∀ n, ∀ D ∈ Dtyp n, 1 - probLow n D - probZero n D ≤ probTwoPt n D)
    (hcheb : ∀ n, ∀ D ∈ Dtyp n, 0 < EX n D → probZero n D ≤ EX2 n D / (EX n D) ^ 2 - 1)
    (hD1_low : ∀ n, ∀ D ∈ Dtyp n, probLow n D ≤ δ₁ n)
    (hδ₁_zero : Tendsto δ₁ atTop (nhds 0))
    (hEX_lb : ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, μ n ≤ EX n D)
    (hμ_top : Tendsto μ atTop atTop)
    (hD2 : ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, EX2 n D ≤ (1 + ε₂ n) * (EX n D) ^ 2 + C * EX n D)
    (hε₂_zero : Tendsto ε₂ atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, 1 - ε ≤ probTwoPt n D := by
  sorry

theorem theorem2b_anti_concentration
    (L R2 η1 η2 δ : ℕ → ℝ)
    (probGammaIn probSIn : ℕ → ℕ → ℕ → ℝ)
    (hprob_le1 : ∀ n a j, probGammaIn n a j ≤ 1)
    (hL_ge1 : ∀ᶠ n in atTop, 1 ≤ L n)
    (hR2_top : Tendsto R2 atTop atTop)
    (hred : ∀ n a j, probGammaIn n a j ≤ probSIn n a j + η1 n)
    (hη1 : Tendsto η1 atTop (nhds 0))
    (hstrip : ∀ᶠ n in atTop, ∀ a j : ℕ,
      (j : ℝ) ≤ Real.sqrt (R2 n) / (L n) ^ 2 →
      probSIn n a j ≤ (2 * ((j : ℝ) + 1) * (L n) ^ 2 + δ n) / Real.sqrt (R2 n) + η2 n)
    (hη2 : Tendsto η2 atTop (nhds 0))
    (hδ : Tendsto δ atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ a j : ℕ,
      probGammaIn n a j ≤ 2 * ((j : ℝ) + 2) * (L n) ^ 2 / Real.sqrt (R2 n) + ε := by
  sorry

theorem vizing_of_theorem_E0 {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 40)
    (b : ℕ) (hb_ge : ∀ v : W, bDeg H v ≤ b)
    (hγ_ge2 : 2 ≤ domNum H)
    (hA2 : 80 * (Fintype.card W : ℝ) ≤ (domNum H : ℝ) * (b : ℝ))
    (hA4 : ∀ x y : W, x ≠ y → (6 / 5 : ℝ) * (b : ℝ) ≤ ((closedNbhdSet H {x, y}).card : ℝ))
    (hA5 : ∀ T : Finset W, T.card = domNum H - 1 → 2 ≤ (missedSet H T).card)
    (hA6 : ∀ T : Finset W, 2 ≤ domNum H - T.card →
      ((domNum H - T.card : ℕ) : ℝ) ≤ (domNum H : ℝ) / 5 →
      4 * ((domNum H - T.card : ℕ) : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA7 : ∀ T : Finset W, (domNum H : ℝ) / 10 < (T.card : ℝ) →
      (T.card : ℝ) ≤ 4 * (domNum H : ℝ) / 5 →
      8 * (domNum H : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA8 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (2 * (domNum H : ℝ) / ρ) * Real.log (8 * (domNum H : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ))
    (hA9 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (blockedCount H T : ℝ) ≤ (overlapCount H T : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

theorem theorem1_vizing_of_sprinkle_and_E0
    (V_n : ℕ → Type) [∀ n, Fintype (V_n n)] [∀ n, DecidableEq (V_n n)] [∀ n, Nonempty (V_n n)]
    (H_dist : ∀ n, Finset (SimpleGraph (V_n n)))
    (probH : ∀ n, SimpleGraph (V_n n) → ℝ)
    (hprob_nn : ∀ n, ∀ H ∈ H_dist n, 0 ≤ probH n H)
    (hprob_sum : ∀ n, ∑ H ∈ H_dist n, probH n H = 1)
    (L_int G_gap : ℕ → ℕ) (β₀ ε_pin ε_other : ℕ → ℝ)
    (hL_ratio : Tendsto (fun n => (L_int n : ℝ) / (G_gap n : ℝ)) atTop (nhds 0))
    (hβL_zero : Tendsto (fun n => β₀ n * (L_int n : ℝ)) atTop (nhds 0))
    (hpin_zero : Tendsto ε_pin atTop (nhds 0))
    (hother_zero : Tendsto ε_other atTop (nhds 0))
    (IsGoodH : ∀ n, SimpleGraph (V_n n) → Prop)
    (hgood_E0 : ∀ n (H : SimpleGraph (V_n n)), IsGoodH n H →
      ∃ (ρ : ℝ) (b : ℕ), 0 < ρ ∧ ρ ≤ 1 / 40 ∧
        (∀ v : V_n n, bDeg H v ≤ b) ∧
        2 ≤ domNum H ∧
        80 * (Fintype.card (V_n n) : ℝ) ≤ (domNum H : ℝ) * (b : ℝ) ∧
        (∀ x y : V_n n, x ≠ y → (6 / 5 : ℝ) * (b : ℝ) ≤ ((closedNbhdSet H {x, y}).card : ℝ)) ∧
        (∀ T : Finset (V_n n), T.card = domNum H - 1 → 2 ≤ (missedSet H T).card) ∧
        (∀ T : Finset (V_n n), 2 ≤ domNum H - T.card →
          ((domNum H - T.card : ℕ) : ℝ) ≤ (domNum H : ℝ) / 5 →
          4 * ((domNum H - T.card : ℕ) : ℝ) / ρ ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), (domNum H : ℝ) / 10 < (T.card : ℝ) →
          (T.card : ℝ) ≤ 4 * (domNum H : ℝ) / 5 →
          8 * (domNum H : ℝ) / ρ ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
          (2 * (domNum H : ℝ) / ρ) * Real.log (8 * (domNum H : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
          (blockedCount H T : ℝ) ≤ (overlapCount H T : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8))
    (hbad_bound : ∀ᶠ n in atTop,
      (∑ H ∈ H_dist n, if ¬ IsGoodH n H then probH n H else 0) ≤
        ((L_int n : ℝ) / (G_gap n : ℝ) + 3 * β₀ n * (L_int n : ℝ)) + ε_pin n + ε_other n) :
    let VizingAll (n : ℕ) (H : SimpleGraph (V_n n)) : Prop :=
      ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SimpleGraph U),
        domNum G * domNum H ≤ domNum (G □ H)
    Tendsto (fun n => ∑ H ∈ H_dist n, if VizingAll n H then probH n H else 0)
      atTop (nhds 1) := by
  sorry

theorem mw91_big_piece_hyp (dbar MO : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hMO_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) * dbar n ≤ MO n) :
    Tendsto (fun n : ℕ => (2 * dbar n) / (MO n) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
  sorry

theorem mw91_small_piece_hyp (Msmall : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hM_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ) ≤ Msmall n) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (Msmall n) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
  sorry

theorem gmw06_large_cut_hyp (dbar S : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hS_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ S n) :
    Tendsto (fun n : ℕ => (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (S n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  sorry

theorem gmw06_IO_cut_hyp (dbar EIO : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hE_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / dbar n ≤ EIO n) :
    Tendsto (fun n : ℕ => (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (EIO n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  sorry

theorem gmw06_IO_higher_terms_zero (dbar : ℕ → ℝ)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) :
    Tendsto (fun n : ℕ => (dbar n) ^ 3 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) atTop (nhds 0) := by
  sorry

theorem gmw06_AB_cut_hyp (dbar EAB : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hE_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / dbar n ≤ EAB n) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 4 / (EAB n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  sorry

theorem lw23_aqe_hyp (p : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(4 / 5 : ℝ) + ε) ≤ p n)
    (hp_ub : ∀ᶠ n : ℕ in atTop, p n ≤ 1 / 2) :
    let N : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) / 2
    let m : ℕ → ℝ := fun n => p n * N n
    Tendsto (fun n : ℕ => min (m n) (N n - m n) / Real.log (n : ℝ)) atTop atTop := by
  sorry

end PalomarDegSeq
