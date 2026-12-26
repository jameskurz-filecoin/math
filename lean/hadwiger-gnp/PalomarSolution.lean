module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Sqrt
import HadwigerGnp

/-!
# Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense Random Graphs — Palomar Solution

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Discharges all 26 declarations of `PalomarChallenge` directly from `HadwigerGnp`
using pure explicit term-mode forwarding wrappers, zero tactic blocks, zero hidden-namespace
references, zero `private` declarations, zero `native_decide`, zero unproven placeholders,
and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarHadwigerGnp

open Finset MeasureTheory Set
open scoped Classical

/-! ### Self-Contained Definitions Matching `PalomarChallenge` & `HadwigerGnp` -/

noncomputable def bernoulliWeight {ι : Type*} [Fintype ι] (r : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then r else 1 - r

noncomputable def blockNonEmpty (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun x : Fin k → Bool => ∃ i : Fin k, x i = true)

noncomputable def condExpBlock {k : ℕ} (r : ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * f x) / (1 - (1 - r) ^ k)

noncomputable def condCovBlock {k : ℕ} (r : ℝ) (f g : (Fin k → Bool) → ℝ) : ℝ :=
  condExpBlock r (fun x => f x * g x) - condExpBlock r f * condExpBlock r g

def DependsOnlyOn {ι : Type*} (S : Finset ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → f x = f y

def IsIncreasing {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i : ι, x i = true → y i = true) → f x ≤ f y

def IsNegativelyAssociated {ι : Type*} [Fintype ι] [DecidableEq ι] (w : (ι → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
  (∑ x : ι → Bool, w x = 1) ∧
  ∀ (S T : Finset ι) (f g : (ι → Bool) → ℝ),
    Disjoint S T → DependsOnlyOn S f → DependsOnlyOn T g →
    IsIncreasing f → IsIncreasing g →
    (∑ x : ι → Bool, w x * (f x * g x)) ≤
      (∑ x : ι → Bool, w x * f x) * (∑ x : ι → Bool, w x * g x)

noncomputable def prodMeasureWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : (ι₁ → Bool) → ℝ) (w₂ : (ι₂ → Bool) → ℝ) (x : (ι₁ ⊕ ι₂) → Bool) : ℝ :=
  w₁ (x ∘ Sum.inl) * w₂ (x ∘ Sum.inr)

noncomputable def naFactor (r : ℝ) (m d : ℕ) : ℝ :=
  (1 - r) ^ d * (1 - (1 - r) ^ m * (((1 - r)⁻¹) ^ d - 1) / (1 - (1 - r) ^ m))

noncomputable def naEmptyProb {m : ℕ} (r : ℝ) (D : Finset (Fin m)) : ℝ :=
  condExpBlock r (fun x => if ∀ i ∈ D, x i = false then (1 : ℝ) else 0)

def goodCount {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  ((E.powersetCard k).filter P).card

noncomputable def propProb {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  (goodCount E P k : ℝ) / (E.card.choose k : ℝ)

def pivotalEdges {α : Type*} [DecidableEq α]
    (P : Finset α → Prop) [DecidablePred P] (G' : Finset α) : Finset α :=
  G'.filter (fun u => ¬ P (G'.erase u))

noncomputable def condExpPivotal {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  (∑ G' ∈ (E.powersetCard (k + 1)).filter P, ((pivotalEdges P G').card : ℝ)) /
    (goodCount E P (k + 1) : ℝ)

def eqS0 (n t : ℕ) : ℕ := n / t

def eqS1 (n t : ℕ) : ℕ := n / t + 1

def eqM0 (n t : ℕ) : ℕ := t * (n / t + 1) - n

def eqM1 (n t : ℕ) : ℕ := n - t * (n / t)

def deficitMinus (s₀ : ℕ) (k : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 s₀, (s₀ + 1 - r) * k r

def deficitPlus (s₁ N n₀ : ℕ) (k : ℕ → ℕ) : ℕ :=
  n₀ + ∑ r ∈ Finset.Icc (s₁ + 1) N, (r - s₁) * k r

def pairOverlap (x₁ x₂ y₁ y₂ : ℕ) : ℕ :=
  x₁ * y₂ + x₂ * y₁

noncomputable def v1Poly (x : ℝ) : ℝ :=
  (1 - x) ^ 2 - ((2 - x ^ 2) ^ 2 / 2 - 1) - (1 / 2) * x ^ 2

def avoidFamily {U : Type*} [DecidableEq U] (B_tot : Finset (Finset U)) (A : Finset U) : Prop :=
  ∀ B ∈ B_tot, ¬ (B ⊆ A)

def outsidePivotal {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (B_tot : Finset (Finset U)) (A : Finset U) : Finset U :=
  (U₁ \ A).filter (fun v => ∃ B ∈ B_tot, v ∈ B ∧ B.erase v ⊆ A)

def decGoodCount {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F] (a : ℕ) : ℕ :=
  ((U₁.powersetCard a).filter F).card

noncomputable def decPropProb {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F] (a : ℕ) : ℝ :=
  (decGoodCount U₁ F a : ℝ) / (U₁.card.choose a : ℝ)

def regimeBG (lnN₀ lnN₁ lam₀₀ lam₁₁ lam₀₁ x₀ x₁ : ℝ) : ℝ :=
  -x₀ * lnN₀ - x₁ * lnN₁ + x₀ ^ 2 * lam₀₀ + x₁ ^ 2 * lam₁₁ + x₀ * x₁ * lam₀₁

def regimeBGtot (lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ) : ℝ :=
  -x₀ * (1 - x₀) * lam₀₀ - x₁ * (1 - x₁) * lam₁₁ -
    (A - S2_eff) * x₀ * (1 - x₁) - B * x₁ * (1 - x₀) - x₀ * x₁ * F_full

noncomputable def sigmaEdge (p c : ℝ) : ℝ :=
  (1 / c) * Real.sqrt (2 * p / (1 - p))

noncomputable def sigmaEdgeWindow (p κ : ℝ) : ℝ :=
  (1 / (1 + κ)) * Real.sqrt (2 * p / (1 - p))

noncomputable def dtSensitivity (p β s₀ L negLogOneMinusβ : ℝ) : ℝ :=
  (β * s₀ * (s₀ - 1) * L) / ((s₀ + 1) * ((s₀ - 1) * L + s₀ * negLogOneMinusβ)) *
    Real.sqrt (2 * p / (1 - p))

noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ t in Set.Iic z, stdNormalPDF t

/-! ### Pillar 1: Exact Block-Conditioned Negative Association (Lemma 3.1 & Eq. (5.2), 6 Theorems) -/

theorem condExpBlock_mul_le_of_zero {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (S T : Finset (Fin k)) (f g : (Fin k → Bool) → ℝ)
    (hdisj : Disjoint S T) (hf_dep : DependsOnlyOn S f) (hg_dep : DependsOnlyOn T g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf0 : f (fun _ => false) = 0) (hg0 : g (fun _ => false) = 0) :
    condExpBlock r (fun x => f x * g x) ≤ condExpBlock r f * condExpBlock r g :=
  HadwigerGnp.condExpBlock_mul_le_of_zero hk hr0 hr1 S T f g hdisj hf_dep hg_dep hf_nn hg_nn hf0 hg0

theorem condCovBlock_nonpos {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (S T : Finset (Fin k)) (f g : (Fin k → Bool) → ℝ)
    (hdisj : Disjoint S T) (hf_dep : DependsOnlyOn S f) (hg_dep : DependsOnlyOn T g)
    (hf_inc : IsIncreasing f) (hg_inc : IsIncreasing g) :
    condCovBlock r f g ≤ 0 :=
  HadwigerGnp.condCovBlock_nonpos hk hr0 hr1 S T f g hdisj hf_dep hg_dep hf_inc hg_inc

theorem prodMeasureWeight_isNA {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {w₁ : (ι₁ → Bool) → ℝ} {w₂ : (ι₂ → Bool) → ℝ}
    (hw₁ : IsNegativelyAssociated w₁) (hw₂ : IsNegativelyAssociated w₂) :
    IsNegativelyAssociated (prodMeasureWeight w₁ w₂) :=
  HadwigerGnp.prodMeasureWeight_isNA hw₁ hw₂

theorem na_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : (ι → Bool) → ℝ}
    (hw : IsNegativelyAssociated w) {J : ℕ}
    (F : Fin J → Finset ι) (f : Fin J → (ι → Bool) → ℝ)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (F j₁) (F j₂))
    (hdep : ∀ j, DependsOnlyOn (F j) (f j))
    (hinc : ∀ j, IsIncreasing (f j))
    (hnn : ∀ j x, 0 ≤ f j x) :
    (∑ x : ι → Bool, w x * ∏ j : Fin J, f j x) ≤
      ∏ j : Fin J, (∑ x : ι → Bool, w x * f j x) :=
  HadwigerGnp.na_prod_le hw F f hdisj hdep hinc hnn

theorem naEmptyProb_eq_naFactor {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (D : Finset (Fin m)) (hd1 : 1 ≤ D.card) (hdm : D.card < m) :
    naEmptyProb r D = naFactor r m D.card :=
  HadwigerGnp.naEmptyProb_eq_naFactor hr0 hr1 D hd1 hdm

theorem na_log_ratio_upper_bound {ι : Type*} (I : Finset ι) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {s : ℕ} (hs : 1 ≤ s) (d : ι → ℕ)
    (hd : ∀ i ∈ I, d i < s) :
    Real.log ((1 - (1 - r) ^ s * ∏ i ∈ I,
      (1 - (1 - r) ^ s * (((1 - r)⁻¹) ^ (d i) - 1) / (1 - (1 - r) ^ s))) /
      (1 - (1 - r) ^ s)) ≤
      ((1 - r) ^ s) ^ 2 / (1 - (1 - r) ^ s) ^ 2 *
        ∑ i ∈ I, (((1 - r)⁻¹) ^ (d i) - 1) :=
  HadwigerGnp.na_log_ratio_upper_bound I hr0 hr1 hs d hd

/-! ### Pillar 2: Connectivity–Adjacency Decoupling & Pivotal-Edge Double-Counting (Lemmas 3.2–3.3, 5 Theorems) -/

theorem disjointBlock_overlap_le {m₀ s₀ : ℕ} (c : Fin m₀ → Fin m₀ → ℕ)
    (hrow : ∀ i, ∑ j : Fin m₀, c i j ≤ s₀)
    (B_disj : Finset (Fin m₀)) (hB : ∀ j ∈ B_disj, ∀ i : Fin m₀, c i j ≤ 1)
    (i i' : Fin m₀) :
    ∑ j ∈ B_disj, c i j * c i' j ≤ s₀ :=
  HadwigerGnp.disjointBlock_overlap_le c hrow B_disj hB i i'

theorem bernoulli_exp_mgf_eq_prod {ι : Type*} [Fintype ι] (q a : ι → ℝ) (c : ℝ) :
    ∑ x : ι → Bool,
      (∏ e : ι, if x e then q e else 1 - q e) *
        Real.exp (c * ∑ e : ι, if x e then a e else 0) =
      ∏ e : ι, (1 + q e * (Real.exp (c * a e) - 1)) :=
  HadwigerGnp.bernoulli_exp_mgf_eq_prod q a c

theorem connectivity_adjacency_decoupling_bound {Ω : Type*} (s : Finset Ω) (w T X Y : Ω → ℝ)
    {η A B : ℝ} {deficit : ℕ} (hw : ∀ ω ∈ s, 0 ≤ w ω) (hη : 0 ≤ η)
    (hT : ∀ ω ∈ s, T ω ≤ X ω + Y ω)
    (hX : ∑ ω ∈ s, w ω * Real.exp (2 * η * X ω) ≤ Real.exp A)
    (hY : ∑ ω ∈ s, w ω * Real.exp (2 * η * Y ω) ≤ Real.exp B) :
    Real.exp ((deficit : ℝ) * η) * (∑ ω ∈ s, w ω * Real.exp (η * T ω)) ≤
      Real.exp ((deficit : ℝ) * η + (1 / 2) * A + (1 / 2) * B) :=
  HadwigerGnp.connectivity_adjacency_decoupling_bound s w T X Y hw hη hT hX hY

theorem pivotal_edge_double_counting {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P]
    (hmono : ∀ A B : Finset α, A ⊆ B → P A → P B)
    {k : ℕ} (hk : k < E.card) (hpos : 0 < goodCount E P (k + 1)) :
    1 - propProb E P k / propProb E P (k + 1) =
      condExpPivotal E P k / ((k + 1 : ℕ) : ℝ) :=
  HadwigerGnp.pivotal_edge_double_counting E P hmono hk hpos

theorem edge_count_domination {α : Type*} [DecidableEq α]
    (H E_e : Finset α) {k s₀ : ℕ}
    (hH : H.card = k + s₀ ^ 2) (hEe : E_e.card = s₀ ^ 2) :
    (H \ E_e).card = k + s₀ ^ 2 - (H ∩ E_e).card ∧ k ≤ (H \ E_e).card :=
  HadwigerGnp.edge_count_domination H E_e hH hEe

/-! ### Pillar 3: Non-Equitable Deficit Identity, Case II Pigeonhole & Pair-Overlap Gap (Section 4 & Lemma 5.2, 5 Theorems) -/

theorem nonEquitable_deficit_identity {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n) :
    k (eqS0 n t) + deficitMinus (eqS0 n t) k =
      eqM0 n t + deficitPlus (eqS1 n t) N n₀ k :=
  HadwigerGnp.nonEquitable_deficit_identity ht hnt hN k hsum_k hsum_rk

theorem caseII_ks1_lower_bound {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n) :
    eqM1 n t ≤ k (eqS1 n t) + 2 * deficitPlus (eqS1 n t) N n₀ k :=
  HadwigerGnp.caseII_ks1_lower_bound ht hnt hN k hsum_k hsum_rk

theorem caseII_pigeonhole_third {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n)
    (hD : 3 * deficitPlus (eqS1 n t) N n₀ k < eqM1 n t) :
    eqM1 n t ≤ 3 * k (eqS1 n t) :=
  HadwigerGnp.caseII_pigeonhole_third ht hnt hN k hsum_k hsum_rk hD

theorem pairOverlap_gap_le {s₀ x₁ x₂ y₁ y₂ : ℕ} (hs₀ : 3 ≤ s₀)
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀)
    (hc1 : x₁ + y₁ ≤ s₀) (hc2 : x₂ + y₂ ≤ s₀)
    (hlt : pairOverlap x₁ x₂ y₁ y₂ < s₀ ^ 2) :
    pairOverlap x₁ x₂ y₁ y₂ ≤ s₀ ^ 2 - s₀ :=
  HadwigerGnp.pairOverlap_gap_le hs₀ hr1 hr2 hc1 hc2 hlt

theorem contingency_table_pairOverlap_gap {m₀ s₀ : ℕ} (hs₀ : 3 ≤ s₀)
    (C : Fin m₀ → Fin m₀ → ℕ)
    (hrow : ∀ i, ∑ j : Fin m₀, C i j ≤ s₀)
    (hcol : ∀ j, ∑ i : Fin m₀, C i j ≤ s₀)
    {i i' j j' : Fin m₀} (hi : i ≠ i') (hj : j ≠ j')
    (hlt : pairOverlap (C i j) (C i j') (C i' j) (C i' j') < s₀ ^ 2) :
    pairOverlap (C i j) (C i j') (C i' j) (C i' j') ≤ s₀ ^ 2 - s₀ :=
  HadwigerGnp.contingency_table_pairOverlap_gap hs₀ C hrow hcol hi hj hlt

/-! ### Pillar 4: Exact `V₁` Polynomial, Section 6.4 Double Cancellations & Pivotal-Vertex Bounds (5 Theorems) -/

theorem v1Poly_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    v1Poly x ≤ 0 :=
  HadwigerGnp.v1Poly_nonpos hx0 hx1

theorem stage2_S2_coeff_identity (x₁ : ℝ) :
    -(2 - x₁) ^ 2 + (1 - x₁) + (1 / 2) * (2 - x₁) ^ 2 + 1 = (1 / 2) * x₁ * (2 - x₁) :=
  HadwigerGnp.stage2_S2_coeff_identity x₁

theorem orthogonal_cov_double_cancellation {n₁ s₁ a_i q_i : ℝ}
    (hn₁ : n₁ ≠ 0) (hs₁ : s₁ ≠ 0) (ha : a_i ≠ 0) :
    (((n₁ / s₁) ^ 2 * (-(s₁ ^ 2) / a_i + s₁ ^ 2 / n₁ + s₁ ^ 2 * (s₁ - 1) ^ 2 / (2 * a_i ^ 2)) +
      n₁ * ((n₁ / a_i) * (1 - (s₁ - 1) ^ 2 / a_i) - 1)) * q_i ^ 2 =
      -(n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2) ∧
    -(n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2 ≤ 0 :=
  HadwigerGnp.orthogonal_cov_double_cancellation hn₁ hs₁ ha

theorem outsidePivotal_union_card_le {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (W W' : Finset (Finset U)) (A : Finset U)
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hW : W.card = m₁) (hW' : W'.card = m₁) :
    ((outsidePivotal U₁ (W ∪ W') A).card : ℝ) ≤
      (2 - ((W ∩ W').card : ℝ) / (m₁ : ℝ)) * (m₁ : ℝ) :=
  HadwigerGnp.outsidePivotal_union_card_le U₁ W W' A hm₁ hW hW'

theorem stage2_pivotal_step_le_three_div_s1 {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (W W' : Finset (Finset U))
    {m₁ s₁ a : ℕ} (hm₁ : 1 ≤ m₁) (hs₁ : 1 ≤ s₁)
    (hU₁ : U₁.card = m₁ * s₁) (hW : W.card = m₁) (hW' : W'.card = m₁)
    (ha3 : 3 * a ≤ U₁.card) (hpos : 0 < decGoodCount U₁ (avoidFamily (W ∪ W')) a) :
    1 - decPropProb U₁ (avoidFamily (W ∪ W')) (a + 1) /
        decPropProb U₁ (avoidFamily (W ∪ W')) a ≤ 3 / (s₁ : ℝ) :=
  HadwigerGnp.stage2_pivotal_step_le_three_div_s1 U₁ W W' hm₁ hs₁ hU₁ hW hW' ha3 hpos

/-! ### Pillar 5: 2D Regime B Algebraic Identity & Discrete-Gaussian Scale `σ_edge` (Sections 7–8, 5 Theorems) -/

theorem regimeBGtot_exact_identity (lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ) :
    regimeBG (lam₀₀ + A) (lam₁₁ + B) lam₀₀ lam₁₁ (A + B - F_full) x₀ x₁ +
      x₀ * (1 - x₁) * S2_eff =
      regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ :=
  HadwigerGnp.regimeBGtot_exact_identity lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁

theorem regimeBGtot_strict_neg {lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ}
    (hlam₀₀ : 0 ≤ lam₀₀) (hlam₁₁ : 0 ≤ lam₁₁) (hAS : S2_eff < A) (hB : 0 < B) (hF : 0 < F_full)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1)
    (hne : x₀ ≠ 0 ∨ x₁ ≠ 0) :
    regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ < 0 :=
  HadwigerGnp.regimeBGtot_strict_neg hlam₀₀ hlam₁₁ hAS hB hF hx₀0 hx₀1 hx₁0 hx₁1 hne

theorem dtSensitivity_regime_identities {p c κ s₀ L : ℝ}
    (hc : c ≠ 0) (hs₀1 : s₀ - 1 ≠ 0) (hs₀p1 : s₀ + 1 ≠ 0) (hs₀ : s₀ ≠ 0) (hL : L ≠ 0) :
    dtSensitivity p (1 / c) s₀ L 0 = (s₀ / (s₀ + 1)) * sigmaEdge p c ∧
    dtSensitivity p 1 s₀ L (κ * L) =
      (s₀ * (s₀ - 1)) / ((s₀ + 1) * ((1 + κ) * s₀ - 1)) * Real.sqrt (2 * p / (1 - p)) ∧
    (s₀ ^ 2 * L * Real.sqrt (2 * p / (1 - p))) / (2 * s₀ ^ 2 * L) = sigmaEdgeWindow p 1 :=
  HadwigerGnp.dtSensitivity_regime_identities hc hs₀1 hs₀p1 hs₀ hL

theorem stdNormalCDF_symm_interval_lt_one {σ : ℝ} (hσ : 0 < σ) :
    stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) < 1 :=
  HadwigerGnp.stdNormalCDF_symm_interval_lt_one hσ

theorem stdNormalCDF_two_point_le_symm {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    stdNormalCDF ((x + 2) / σ) - stdNormalCDF (x / σ) ≤
      stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) :=
  HadwigerGnp.stdNormalCDF_two_point_le_symm hσ x

end PalomarHadwigerGnp

end
