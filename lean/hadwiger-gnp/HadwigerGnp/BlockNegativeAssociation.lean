module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Pillar 1: Exact Block-Conditioned Negative Association and Marginal Factors

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 3.1 (eqs. (3.1)–(3.2)) and eq. (5.2)
from *Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense
Random Graphs*:

- Product-Bernoulli probability measure `bernoulliWeight r` on finite Boolean blocks `ι → Bool`,
  normalized to sum to `1` and factoring unconditionally across disjoint coordinate subsets.
- Exact non-empty-block conditioning (`blockNonEmpty k = {x : Fin k → Bool | ∃ i, x i = true}`)
  with exact normalization `1 - (1 - r) ^ k`.
- Unconditional proof of Lemma 3.1(1): for any two increasing functions `f, g` depending on
  disjoint subsets `S, T ⊆ Fin k`, `condCovBlock r f g ≤ 0` (and `E[f * g | nonEmpty] ≤ E[f | nonEmpty] * E[g | nonEmpty]`
  when `f 0 = g 0 = 0`).
- Unconditional finite proof of Joag-Dev–Proschan Property P7 (`prodMeasureWeight_isNA`):
  the independent product of two negatively associated finite measures is negatively associated.
- Induction over `J` pairwise disjoint coordinate sets (`na_prod_le`, eq. (3.1)):
  `E_μ[∏_{j=1}^J f_j] ≤ ∏_{j=1}^J E_μ[f_j]`.
- Exact single-block marginal factor (eq. (3.2)):
  `P(D ∩ G = ∅ | blockNonEmpty) = (1 - r)^d * (1 - ε * (b_r^d - 1) / (1 - ε))`.
- Exact eq. (5.2) log-ratio upper bound with the `(ε^2 / (1 - ε)^2) * ∑ (b_r^{d(α,j)} - 1)`
  covariance factor.
-/

@[expose] public section

namespace HadwigerGnp

open Finset
open scoped Classical

/-! ### Core Definitions -/

/-- Product-Bernoulli probability weight on `ι → Bool` with edge probability `r`. -/
noncomputable def bernoulliWeight {ι : Type*} [Fintype ι] (r : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then r else 1 - r

/-- Expectation under the product-Bernoulli measure `bernoulliWeight r`. -/
noncomputable def bernoulliExp {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, bernoulliWeight r x * f x

/-- The non-empty block event `{x : Fin k → Bool | ∃ i, x i = true}`. -/
noncomputable def blockNonEmpty (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun x : Fin k → Bool => ∃ i : Fin k, x i = true)

/-- Conditional expectation on a single `k`-slot block given `blockNonEmpty k`. -/
noncomputable def condExpBlock {k : ℕ} (r : ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * f x) / (1 - (1 - r) ^ k)

/-- Conditional covariance on a single `k`-slot block given `blockNonEmpty k`. -/
noncomputable def condCovBlock {k : ℕ} (r : ℝ) (f g : (Fin k → Bool) → ℝ) : ℝ :=
  condExpBlock r (fun x => f x * g x) - condExpBlock r f * condExpBlock r g

/-- Probability weight on `Fin k → Bool` conditioned on `blockNonEmpty k`. -/
noncomputable def condBlockWeight {k : ℕ} (r : ℝ) (x : Fin k → Bool) : ℝ :=
  if x ∈ blockNonEmpty k then bernoulliWeight r x / (1 - (1 - r) ^ k) else 0

/-- A function `f : (ι → Bool) → ℝ` depends only on coordinates in `S : Finset ι`. -/
def DependsOnlyOn {ι : Type*} (S : Finset ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → f x = f y

/-- Coordinatewise monotonicity (increasingness) on `ι → Bool`. -/
def IsIncreasing {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i : ι, x i = true → y i = true) → f x ≤ f y

/-- Finite negative association (NA) for a probability mass function `w` on `ι → Bool`. -/
def IsNegativelyAssociated {ι : Type*} [Fintype ι] [DecidableEq ι] (w : (ι → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
  (∑ x : ι → Bool, w x = 1) ∧
  ∀ (S T : Finset ι) (f g : (ι → Bool) → ℝ),
    Disjoint S T → DependsOnlyOn S f → DependsOnlyOn T g →
    IsIncreasing f → IsIncreasing g →
    (∑ x : ι → Bool, w x * (f x * g x)) ≤
      (∑ x : ι → Bool, w x * f x) * (∑ x : ι → Bool, w x * g x)

/-- Product probability weight on `(ι₁ ⊕ ι₂) → Bool`. -/
noncomputable def prodMeasureWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : (ι₁ → Bool) → ℝ) (w₂ : (ι₂ → Bool) → ℝ) (x : (ι₁ ⊕ ι₂) → Bool) : ℝ :=
  w₁ (x ∘ Sum.inl) * w₂ (x ∘ Sum.inr)

/-- Exact single-block marginal factor in Lemma 3.1(2) / eq. (3.2). -/
noncomputable def naFactor (r : ℝ) (m d : ℕ) : ℝ :=
  (1 - r) ^ d * (1 - (1 - r) ^ m * (((1 - r)⁻¹) ^ d - 1) / (1 - (1 - r) ^ m))

/-- Conditional probability that all slots in `D ⊆ Fin m` are empty given `blockNonEmpty m`. -/
noncomputable def naEmptyProb {m : ℕ} (r : ℝ) (D : Finset (Fin m)) : ℝ :=
  condExpBlock r (fun x => if ∀ i ∈ D, x i = false then (1 : ℝ) else 0)

/-! ### Product-Bernoulli Normalization and Disjoint-Coordinate Independence -/

theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliWeight r x := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp <;> linarith

theorem bernoulliWeight_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    ∑ x : ι → Bool, bernoulliWeight r x = 1 := by
  unfold bernoulliWeight
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then r else 1 - r)
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp

theorem bernoulliWeight_false_eq {ι : Type*} [Fintype ι] (r : ℝ) :
    bernoulliWeight r (fun _ : ι => false) = (1 - r) ^ (Fintype.card ι) := by
  unfold bernoulliWeight
  calc
    (∏ _i : ι, if (false : Bool) then r else 1 - r) = ∏ _i : ι, (1 - r) := rfl
    _ = (1 - r) ^ (Fintype.card ι) := by rw [Finset.prod_const, Finset.card_univ]

private def bool_sub_equiv {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (ι → Bool) ≃ ({i : ι // i ∈ S} → Bool) × ({i : ι // i ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ : ι => Bool)

private lemma bernoulliWeight_split {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (S : Finset ι) (x : ι → Bool) :
    bernoulliWeight r x =
      bernoulliWeight r (fun i : {i : ι // i ∈ S} => x i.1) *
      bernoulliWeight r (fun i : {i : ι // i ∉ S} => x i.1) := by
  unfold bernoulliWeight
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ S)
    (fun i : ι => if x i then r else 1 - r)).symm

/-- Exact unconditional factorization of product-Bernoulli expectations on disjoint
coordinate sets `S, T`. -/
theorem bernoulliExp_mul_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (S T : Finset ι) (f g : (ι → Bool) → ℝ)
    (hdisj : Disjoint S T) (hf : DependsOnlyOn S f) (hg : DependsOnlyOn T g) :
    bernoulliExp r (fun x => f x * g x) = bernoulliExp r f * bernoulliExp r g := by
  let e := bool_sub_equiv S
  have he_in : ∀ (a : {i : ι // i ∈ S} → Bool) (b : {i : ι // i ∉ S} → Bool)
      (i : ι) (hi : i ∈ S), e.symm (a, b) i = a ⟨i, hi⟩ := by
    intro a b i hi
    simp only [e, bool_sub_equiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
  have he_out : ∀ (a : {i : ι // i ∈ S} → Bool) (b : {i : ι // i ∉ S} → Bool)
      (i : ι) (hi : i ∉ S), e.symm (a, b) i = b ⟨i, hi⟩ := by
    intro a b i hi
    simp only [e, bool_sub_equiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
  have hf_ext : ∀ a : {i : ι // i ∈ S} → Bool, ∀ b₁ b₂ : {i : ι // i ∉ S} → Bool,
      f (e.symm (a, b₁)) = f (e.symm (a, b₂)) := by
    intro a b₁ b₂
    apply hf
    intro i hi
    rw [he_in a b₁ i hi, he_in a b₂ i hi]
  have hg_ext : ∀ a₁ a₂ : {i : ι // i ∈ S} → Bool, ∀ b : {i : ι // i ∉ S} → Bool,
      g (e.symm (a₁, b)) = g (e.symm (a₂, b)) := by
    intro a₁ a₂ b
    apply hg
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hi
    rw [he_out a₁ b i hiS, he_out a₂ b i hiS]
  let f₀ : ({i : ι // i ∈ S} → Bool) → ℝ := fun a => f (e.symm (a, fun _ => false))
  let g₀ : ({i : ι // i ∉ S} → Bool) → ℝ := fun b => g (e.symm (fun _ => false, b))
  have hfg : ∀ a b,
      bernoulliWeight r (e.symm (a, b)) * (f (e.symm (a, b)) * g (e.symm (a, b))) =
        (bernoulliWeight r a * f₀ a) * (bernoulliWeight r b * g₀ b) := by
    intro a b
    have hw := bernoulliWeight_split r S (e.symm (a, b))
    have ha_eq : (fun i : {i : ι // i ∈ S} => e.symm (a, b) i.1) = a := by
      funext i; exact he_in a b i.1 i.2
    have hb_eq : (fun i : {i : ι // i ∉ S} => e.symm (a, b) i.1) = b := by
      funext i; exact he_out a b i.1 i.2
    rw [ha_eq, hb_eq] at hw
    rw [hw, hf_ext a b (fun _ => false), hg_ext a (fun _ => false) b]
    ring
  have hLHS : bernoulliExp r (fun x => f x * g x) =
      (∑ a, bernoulliWeight r a * f₀ a) * (∑ b, bernoulliWeight r b * g₀ b) := by
    unfold bernoulliExp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hfg, ← Finset.mul_sum, ← Finset.sum_mul]
  have hF : bernoulliExp r f = ∑ a, bernoulliWeight r a * f₀ a := by
    unfold bernoulliExp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have step : ∀ a b, bernoulliWeight r (e.symm (a, b)) * f (e.symm (a, b)) =
        (bernoulliWeight r a * f₀ a) * bernoulliWeight r b := by
      intro a b
      have hw := bernoulliWeight_split r S (e.symm (a, b))
      have ha_eq : (fun i : {i : ι // i ∈ S} => e.symm (a, b) i.1) = a := by
        funext i; exact he_in a b i.1 i.2
      have hb_eq : (fun i : {i : ι // i ∉ S} => e.symm (a, b) i.1) = b := by
        funext i; exact he_out a b i.1 i.2
      rw [ha_eq, hb_eq] at hw
      rw [hw, hf_ext a b (fun _ => false)]
      ring
    simp_rw [step, ← Finset.mul_sum, bernoulliWeight_sum_eq_one, mul_one]
  have hG : bernoulliExp r g = ∑ b, bernoulliWeight r b * g₀ b := by
    unfold bernoulliExp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have step : ∀ a b, bernoulliWeight r (e.symm (a, b)) * g (e.symm (a, b)) =
        bernoulliWeight r a * (bernoulliWeight r b * g₀ b) := by
      intro a b
      have hw := bernoulliWeight_split r S (e.symm (a, b))
      have ha_eq : (fun i : {i : ι // i ∈ S} => e.symm (a, b) i.1) = a := by
        funext i; exact he_in a b i.1 i.2
      have hb_eq : (fun i : {i : ι // i ∉ S} => e.symm (a, b) i.1) = b := by
        funext i; exact he_out a b i.1 i.2
      rw [ha_eq, hb_eq] at hw
      rw [hw, hg_ext a (fun _ => false) b]
      ring
    simp_rw [step, ← Finset.mul_sum, ← Finset.sum_mul, bernoulliWeight_sum_eq_one, one_mul]
  rw [hLHS, hF, hG]

/-! ### Single-Block Non-Empty Conditioning and Lemma 3.1(1) -/

private lemma blockNonEmpty_eq_erase_false (k : ℕ) :
    blockNonEmpty k = Finset.univ.erase (fun _ : Fin k => false) := by
  ext x
  simp only [blockNonEmpty, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq, funext_iff, not_forall, Bool.not_eq_false]
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem sum_bernoulliWeight_blockNonEmpty {k : ℕ} (r : ℝ) :
    ∑ x ∈ blockNonEmpty k, bernoulliWeight r x = 1 - (1 - r) ^ k := by
  rw [blockNonEmpty_eq_erase_false]
  have hsum := bernoulliWeight_sum_eq_one (ι := Fin k) r
  have hadd := Finset.add_sum_erase Finset.univ (bernoulliWeight r)
    (Finset.mem_univ (fun _ : Fin k => false))
  have h0 : bernoulliWeight r (fun _ : Fin k => false) = (1 - r) ^ k := by
    simpa [Fintype.card_fin] using bernoulliWeight_false_eq (ι := Fin k) r
  linarith

theorem one_sub_pow_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 1 - (1 - r) ^ k := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 1 - r < 1 := by linarith
  have h3 : (1 - r) ^ k < 1 := pow_lt_one₀ (le_of_lt h1) h2 (by omega)
  linarith

theorem one_sub_pow_le_one {k : ℕ} {r : ℝ} (hr1 : r ≤ 1) :
    1 - (1 - r) ^ k ≤ 1 := by
  have h : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
  linarith

private lemma condExpBlock_eq_div_of_zero {k : ℕ} (r : ℝ) (f : (Fin k → Bool) → ℝ)
    (hf0 : f (fun _ => false) = 0) :
    condExpBlock r f = bernoulliExp r f / (1 - (1 - r) ^ k) := by
  unfold condExpBlock bernoulliExp
  congr 1
  rw [blockNonEmpty_eq_erase_false]
  have hadd := Finset.add_sum_erase Finset.univ (fun x => bernoulliWeight r x * f x)
    (Finset.mem_univ (fun _ : Fin k => false))
  rw [hf0, mul_zero, zero_add] at hadd
  exact hadd

/-- Lemma 3.1(1) core (centered form): for any two non-negative functions `f, g` vanishing at
the all-zero configuration and depending on disjoint coordinate sets `S, T ⊆ Fin k`,
`E[f * g | sum ≥ 1] ≤ E[f | sum ≥ 1] * E[g | sum ≥ 1]`. -/
theorem condExpBlock_mul_le_of_zero {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (S T : Finset (Fin k)) (f g : (Fin k → Bool) → ℝ)
    (hdisj : Disjoint S T) (hf_dep : DependsOnlyOn S f) (hg_dep : DependsOnlyOn T g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf0 : f (fun _ => false) = 0) (hg0 : g (fun _ => false) = 0) :
    condExpBlock r (fun x => f x * g x) ≤ condExpBlock r f * condExpBlock r g := by
  have hq_pos : 0 < 1 - (1 - r) ^ k := one_sub_pow_pos hk hr0 hr1
  have hq_le1 : 1 - (1 - r) ^ k ≤ 1 := one_sub_pow_le_one (le_of_lt hr1)
  have hfg0 : (fun x => f x * g x) (fun _ => false) = 0 := by simp [hf0]
  rw [condExpBlock_eq_div_of_zero r _ hfg0,
      condExpBlock_eq_div_of_zero r f hf0,
      condExpBlock_eq_div_of_zero r g hg0]
  rw [bernoulliExp_mul_of_disjoint r S T f g hdisj hf_dep hg_dep]
  have hEf_nn : 0 ≤ bernoulliExp r f :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (bernoulliWeight_nonneg (le_of_lt hr0) (le_of_lt hr1) x) (hf_nn x))
  have hEg_nn : 0 ≤ bernoulliExp r g :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (bernoulliWeight_nonneg (le_of_lt hr0) (le_of_lt hr1) x) (hg_nn x))
  have hprod_nn : 0 ≤ bernoulliExp r f * bernoulliExp r g := mul_nonneg hEf_nn hEg_nn
  rw [div_mul_div_comm]
  have hden_le : (1 - (1 - r) ^ k) * (1 - (1 - r) ^ k) ≤ 1 - (1 - r) ^ k := by
    nlinarith
  have hden_pos : 0 < (1 - (1 - r) ^ k) * (1 - (1 - r) ^ k) := mul_pos hq_pos hq_pos
  exact div_le_div_of_nonneg_left hprod_nn hden_pos hden_le

/-- Lemma 3.1(1) full covariance inequality: for any two increasing functions `f, g` depending
on disjoint coordinate subsets `S, T ⊆ Fin k`, `Cov(f, g | sum ≥ 1) ≤ 0`. -/
theorem condCovBlock_nonpos {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (S T : Finset (Fin k)) (f g : (Fin k → Bool) → ℝ)
    (hdisj : Disjoint S T) (hf_dep : DependsOnlyOn S f) (hg_dep : DependsOnlyOn T g)
    (hf_inc : IsIncreasing f) (hg_inc : IsIncreasing g) :
    condCovBlock r f g ≤ 0 := by
  let c₁ : ℝ := f (fun _ => false)
  let c₂ : ℝ := g (fun _ => false)
  let f' : (Fin k → Bool) → ℝ := fun x => f x - c₁
  let g' : (Fin k → Bool) → ℝ := fun x => g x - c₂
  have hf'_dep : DependsOnlyOn S f' := fun x y h => by simp [f', hf_dep x y h]
  have hg'_dep : DependsOnlyOn T g' := fun x y h => by simp [g', hg_dep x y h]
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x => sub_nonneg.mpr (hf_inc (fun _ => false) x (by intro i h; cases h))
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x => sub_nonneg.mpr (hg_inc (fun _ => false) x (by intro i h; cases h))
  have hf'0 : f' (fun _ => false) = 0 := sub_self c₁
  have hg'0 : g' (fun _ => false) = 0 := sub_self c₂
  have hmain := condExpBlock_mul_le_of_zero hk hr0 hr1 S T f' g' hdisj hf'_dep hg'_dep hf'_nn hg'_nn hf'0 hg'0
  have hq_ne : 1 - (1 - r) ^ k ≠ 0 := ne_of_gt (one_sub_pow_pos hk hr0 hr1)
  have hlin : ∀ h : (Fin k → Bool) → ℝ, ∀ c : ℝ,
      condExpBlock r (fun x => h x - c) = condExpBlock r h - c := by
    intro h c
    unfold condExpBlock
    have hs : ∑ x ∈ blockNonEmpty k, bernoulliWeight r x * (h x - c) =
        (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * h x) -
        c * (∑ x ∈ blockNonEmpty k, bernoulliWeight r x) := by
      have hterm : ∀ x, bernoulliWeight r x * (h x - c) =
          bernoulliWeight r x * h x - c * bernoulliWeight r x := by
        intro x; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs, sum_bernoulliWeight_blockNonEmpty, sub_div, mul_div_cancel_right₀ _ hq_ne]
  have hcov_eq : condCovBlock r f g = condCovBlock r f' g' := by
    unfold condCovBlock
    have hfg : condExpBlock r (fun x => f' x * g' x) =
        condExpBlock r (fun x => f x * g x) - c₂ * condExpBlock r f - c₁ * condExpBlock r g + c₁ * c₂ := by
      unfold condExpBlock
      have hs : ∑ x ∈ blockNonEmpty k, bernoulliWeight r x * (f' x * g' x) =
          (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * (f x * g x)) -
          c₂ * (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * f x) -
          c₁ * (∑ x ∈ blockNonEmpty k, bernoulliWeight r x * g x) +
          c₁ * c₂ * (∑ x ∈ blockNonEmpty k, bernoulliWeight r x) := by
        have hterm : ∀ x, bernoulliWeight r x * (f' x * g' x) =
            bernoulliWeight r x * (f x * g x) - c₂ * (bernoulliWeight r x * f x) -
            c₁ * (bernoulliWeight r x * g x) + c₁ * c₂ * bernoulliWeight r x := by
          intro x; simp only [f', g']; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hs, sum_bernoulliWeight_blockNonEmpty]
      field_simp [hq_ne]
    rw [hfg, hlin f c₁, hlin g c₂]
    ring
  rw [hcov_eq]
  unfold condCovBlock
  linarith

/-- A single non-empty-conditioned Bernoulli block is negatively associated. -/
theorem condBlockWeight_isNA {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    IsNegativelyAssociated (condBlockWeight (k := k) r) := by
  have hq_pos : 0 < 1 - (1 - r) ^ k := one_sub_pow_pos hk hr0 hr1
  have hq_ne : 1 - (1 - r) ^ k ≠ 0 := ne_of_gt hq_pos
  have hexp : ∀ f : (Fin k → Bool) → ℝ,
      ∑ x : Fin k → Bool, condBlockWeight r x * f x = condExpBlock r f := by
    intro f
    unfold condBlockWeight condExpBlock
    rw [Finset.sum_div]
    have hterm : ∀ x : Fin k → Bool,
        (if x ∈ blockNonEmpty k then bernoulliWeight r x / (1 - (1 - r) ^ k) else 0) * f x =
        if x ∈ blockNonEmpty k then bernoulliWeight r x * f x / (1 - (1 - r) ^ k) else 0 := by
      intro x
      by_cases hx : x ∈ blockNonEmpty k
      · simp [hx, div_mul_eq_mul_div]
      · simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun x => x ∈ blockNonEmpty k)]
    have hfilt : Finset.univ.filter (fun x : Fin k → Bool => x ∈ blockNonEmpty k) = blockNonEmpty k := by
      ext x; simp
    rw [hfilt]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold condBlockWeight
    split_ifs
    · exact div_nonneg (bernoulliWeight_nonneg (le_of_lt hr0) (le_of_lt hr1) x) (le_of_lt hq_pos)
    · exact le_refl 0
  · have h1 := hexp (fun _ => 1)
    simp only [mul_one] at h1
    change ∑ x : Fin k → Bool, condBlockWeight r x = 1
    rw [h1]
    unfold condExpBlock
    simp only [mul_one, sum_bernoulliWeight_blockNonEmpty, div_self hq_ne]
  · intro S T f g hdisj hf_dep hg_dep hf_inc hg_inc
    change (∑ x : Fin k → Bool, condBlockWeight r x * (f x * g x)) ≤
      (∑ x : Fin k → Bool, condBlockWeight r x * f x) *
      (∑ x : Fin k → Bool, condBlockWeight r x * g x)
    rw [hexp (fun x => f x * g x), hexp f, hexp g]
    have hc := condCovBlock_nonpos hk hr0 hr1 S T f g hdisj hf_dep hg_dep hf_inc hg_inc
    unfold condCovBlock at hc
    linarith

/-! ### Joag-Dev–Proschan Property P7 (Product of Independent NA Measures) and Eq. (3.1) -/

private def sumBoolEquiv (ι₁ ι₂ : Type*) :
    ((ι₁ ⊕ ι₂) → Bool) ≃ (ι₁ → Bool) × (ι₂ → Bool) :=
  Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool

/-- Joag-Dev–Proschan Property P7 on finite Boolean spaces: the independent product of two
negatively associated measures is negatively associated. -/
theorem prodMeasureWeight_isNA {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {w₁ : (ι₁ → Bool) → ℝ} {w₂ : (ι₂ → Bool) → ℝ}
    (hw₁ : IsNegativelyAssociated w₁) (hw₂ : IsNegativelyAssociated w₂) :
    IsNegativelyAssociated (prodMeasureWeight w₁ w₂) := by
  rcases hw₁ with ⟨hw₁_nn, hw₁_sum, hw₁_na⟩
  rcases hw₂ with ⟨hw₂_nn, hw₂_sum, hw₂_na⟩
  let e := sumBoolEquiv ι₁ ι₂
  have hsum_eq : ∀ h : ((ι₁ ⊕ ι₂) → Bool) → ℝ,
      ∑ x : (ι₁ ⊕ ι₂) → Bool, prodMeasureWeight w₁ w₂ x * h x =
        ∑ y : ι₂ → Bool, w₂ y * (∑ x : ι₁ → Bool, w₁ x * h (e.symm (x, y))) := by
    intro h
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hl : e.symm (x, y) ∘ Sum.inl = x := by funext i; rfl
    have hr : e.symm (x, y) ∘ Sum.inr = y := by funext j; rfl
    unfold prodMeasureWeight
    rw [hl, hr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (hw₁_nn _) (hw₂_nn _)
  · have h1 := hsum_eq (fun _ => 1)
    simp only [mul_one] at h1
    change ∑ x : (ι₁ ⊕ ι₂) → Bool, prodMeasureWeight w₁ w₂ x = 1
    rw [h1]
    simp_rw [hw₁_sum, mul_one]
    exact hw₂_sum
  · intro S T f g hdisj hf_dep hg_dep hf_inc hg_inc
    let S₁ : Finset ι₁ := Finset.univ.filter (fun i => Sum.inl i ∈ S)
    let S₂ : Finset ι₂ := Finset.univ.filter (fun j => Sum.inr j ∈ S)
    let T₁ : Finset ι₁ := Finset.univ.filter (fun i => Sum.inl i ∈ T)
    let T₂ : Finset ι₂ := Finset.univ.filter (fun j => Sum.inr j ∈ T)
    have hdisj₁ : Disjoint S₁ T₁ := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      simp only [S₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
      exact Finset.disjoint_left.mp hdisj hiS hiT
    have hdisj₂ : Disjoint S₂ T₂ := by
      rw [Finset.disjoint_left]
      intro j hjS hjT
      simp only [S₂, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjT
      exact Finset.disjoint_left.mp hdisj hjS hjT
    let F : (ι₂ → Bool) → ℝ := fun y => ∑ x : ι₁ → Bool, w₁ x * f (e.symm (x, y))
    let G : (ι₂ → Bool) → ℝ := fun y => ∑ x : ι₁ → Bool, w₁ x * g (e.symm (x, y))
    have hstep1 : ∑ x : (ι₁ ⊕ ι₂) → Bool, prodMeasureWeight w₁ w₂ x * (f x * g x) ≤
        ∑ y : ι₂ → Bool, w₂ y * (F y * G y) := by
      rw [hsum_eq (fun x => f x * g x)]
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hw₂_nn y)
      apply hw₁_na S₁ T₁ (fun x => f (e.symm (x, y))) (fun x => g (e.symm (x, y))) hdisj₁
      · intro x₁ x₂ hx
        apply hf_dep
        intro k hk
        cases k with
        | inl i =>
          have hi : i ∈ S₁ := by simp [S₁, hk]
          exact hx i hi
        | inr j => rfl
      · intro x₁ x₂ hx
        apply hg_dep
        intro k hk
        cases k with
        | inl i =>
          have hi : i ∈ T₁ := by simp [T₁, hk]
          exact hx i hi
        | inr j => rfl
      · intro x₁ x₂ hx
        apply hf_inc
        intro k hk
        cases k with
        | inl i => exact hx i hk
        | inr j => exact hk
      · intro x₁ x₂ hx
        apply hg_inc
        intro k hk
        cases k with
        | inl i => exact hx i hk
        | inr j => exact hk
    have hF_dep : DependsOnlyOn S₂ F := by
      intro y₁ y₂ hy
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply hf_dep
      intro k hk
      cases k with
      | inl i => rfl
      | inr j =>
        have hj : j ∈ S₂ := by simp [S₂, hk]
        exact hy j hj
    have hG_dep : DependsOnlyOn T₂ G := by
      intro y₁ y₂ hy
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply hg_dep
      intro k hk
      cases k with
      | inl i => rfl
      | inr j =>
        have hj : j ∈ T₂ := by simp [T₂, hk]
        exact hy j hj
    have hF_inc : IsIncreasing F := by
      intro y₁ y₂ hy
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw₁_nn x)
      apply hf_inc
      intro k hk
      cases k with
      | inl i => exact hk
      | inr j => exact hy j hk
    have hG_inc : IsIncreasing G := by
      intro y₁ y₂ hy
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw₁_nn x)
      apply hg_inc
      intro k hk
      cases k with
      | inl i => exact hk
      | inr j => exact hy j hk
    have hstep2 := hw₂_na S₂ T₂ F G hdisj₂ hF_dep hG_dep hF_inc hG_inc
    have hF_sum : ∑ x : (ι₁ ⊕ ι₂) → Bool, prodMeasureWeight w₁ w₂ x * f x = ∑ y : ι₂ → Bool, w₂ y * F y :=
      hsum_eq f
    have hG_sum : ∑ x : (ι₁ ⊕ ι₂) → Bool, prodMeasureWeight w₁ w₂ x * g x = ∑ y : ι₂ → Bool, w₂ y * G y :=
      hsum_eq g
    rw [hF_sum, hG_sum]
    exact le_trans hstep1 hstep2

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih ht_nn (le_trans hfa hfga)

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  have h := finset_prod_le_prod_real s f (fun _ => 1) hf0 hf1
  simpa using h

/-- Lemma 3.1(2), eq. (3.1): for any negatively associated probability weight `w` and any
`J` non-negative increasing functions `f_1, ..., f_J` depending on pairwise disjoint coordinate
sets `F_1, ..., F_J`, `E_w[∏_j f_j] ≤ ∏_j E_w[f_j]`. -/
theorem na_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : (ι → Bool) → ℝ}
    (hw : IsNegativelyAssociated w) :
    ∀ {J : ℕ} (F : Fin J → Finset ι) (f : Fin J → (ι → Bool) → ℝ),
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (F j₁) (F j₂)) →
      (∀ j, DependsOnlyOn (F j) (f j)) →
      (∀ j, IsIncreasing (f j)) →
      (∀ j x, 0 ≤ f j x) →
      (∑ x : ι → Bool, w x * ∏ j : Fin J, f j x) ≤
        ∏ j : Fin J, (∑ x : ι → Bool, w x * f j x)
  | 0, _, _, _, _, _, _ => by
    simp only [Fin.prod_univ_zero, mul_one]
    exact le_of_eq hw.2.1
  | J + 1, F, f, hdisj, hdep, hinc, hnn => by
    let S : Finset ι := F 0
    let T : Finset ι := Finset.univ.biUnion (fun j : Fin J => F j.succ)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact hdisj 0 j.succ (Fin.succ_ne_zero j).symm
    let f₀ := f 0
    let g := fun x : ι → Bool => ∏ j : Fin J, f j.succ x
    have hg_dep : DependsOnlyOn T g := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro j _
      apply hdep j.succ
      intro i hi
      exact hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)
    have hg_inc : IsIncreasing g := by
      intro x y hxy
      exact finset_prod_le_prod_real Finset.univ _ _
        (fun j _ => hnn j.succ x) (fun j _ => hinc j.succ x y hxy)
    have hsplit : ∀ x, ∏ j : Fin (J + 1), f j x = f₀ x * g x :=
      fun x => Fin.prod_univ_succ (fun j => f j x)
    simp_rw [hsplit]
    have hstep1 := hw.2.2 S T f₀ g hST (hdep 0) hg_dep (hinc 0) hg_inc
    have hih := na_prod_le hw (fun j : Fin J => F j.succ) (fun j : Fin J => f j.succ)
      (fun j₁ j₂ hne => hdisj j₁.succ j₂.succ (by intro h; exact hne (Fin.succ_injective _ h)))
      (fun j => hdep j.succ) (fun j => hinc j.succ) (fun j => hnn j.succ)
    have hf0_nn : 0 ≤ ∑ x : ι → Bool, w x * f₀ x :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hw.1 x) (hnn 0 x))
    rw [Fin.prod_univ_succ]
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hih hf0_nn)

/-! ### Exact Single-Block Marginal Factor (Eq. (3.2)) and Log-Ratio Upper Bound (Eq. (5.2)) -/

/-- Lemma 3.1(2) exact algebraic identity (eq. (3.2)): for a subset `D ⊆ Fin m` of size
`1 ≤ d < m`, the conditional probability that `D` has no edges given `blockNonEmpty m`
equals `(1 - r)^d * (1 - ε * (b_r^d - 1) / (1 - ε))` where `ε = (1 - r)^m` and `b_r = (1 - r)⁻¹`. -/
theorem naEmptyProb_eq_naFactor {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (D : Finset (Fin m)) (hd1 : 1 ≤ D.card) (hdm : D.card < m) :
    naEmptyProb r D = naFactor r m D.card := by
  have hm : 1 ≤ m := by omega
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
  have hden_ne : 1 - (1 - r) ^ m ≠ 0 := ne_of_gt (one_sub_pow_pos hm hr0 hr1)
  let e := bool_sub_equiv D
  have he_in : ∀ (a : {i : Fin m // i ∈ D} → Bool) (b : {i : Fin m // i ∉ D} → Bool)
      (i : Fin m) (hi : i ∈ D), e.symm (a, b) i = a ⟨i, hi⟩ := by
    intro a b i hi
    simp only [e, bool_sub_equiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
  have he_out : ∀ (a : {i : Fin m // i ∈ D} → Bool) (b : {i : Fin m // i ∉ D} → Bool)
      (i : Fin m) (hi : i ∉ D), e.symm (a, b) i = b ⟨i, hi⟩ := by
    intro a b i hi
    simp only [e, bool_sub_equiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
  have hnum : ∑ x ∈ blockNonEmpty m, bernoulliWeight r x *
      (if ∀ i ∈ D, x i = false then (1 : ℝ) else 0) =
      (1 - r) ^ D.card * (1 - (1 - r) ^ (m - D.card)) := by
    have hsplit_all : ∑ x : Fin m → Bool, bernoulliWeight r x *
        (if ∀ i ∈ D, x i = false then (1 : ℝ) else 0) = (1 - r) ^ D.card := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ a : {i : Fin m // i ∈ D} → Bool, ∀ b : {i : Fin m // i ∉ D} → Bool,
          bernoulliWeight r (e.symm (a, b)) *
            (if ∀ i ∈ D, e.symm (a, b) i = false then (1 : ℝ) else 0) =
          (if a = (fun _ => false) then (1 - r) ^ D.card else 0) * bernoulliWeight r b := by
        intro a b
        have hw := bernoulliWeight_split r D (e.symm (a, b))
        have ha_eq : (fun i : {i : Fin m // i ∈ D} => e.symm (a, b) i.1) = a := by
          funext i; exact he_in a b i.1 i.2
        have hb_eq : (fun i : {i : Fin m // i ∉ D} => e.symm (a, b) i.1) = b := by
          funext i; exact he_out a b i.1 i.2
        rw [ha_eq, hb_eq] at hw
        have hcond : (∀ i ∈ D, e.symm (a, b) i = false) ↔ a = (fun _ => false) := by
          constructor
          · intro h; funext i
            rw [← he_in a b i.1 i.2]
            exact h i.1 i.2
          · intro h i hi
            rw [he_in a b i hi, h]
        rw [hw]
        by_cases ha : a = (fun _ => false)
        · have hcond' : ∀ i ∈ D, e.symm (a, b) i = false := hcond.mpr ha
          have hi1 : (if ∀ i ∈ D, e.symm (a, b) i = false then (1 : ℝ) else 0) = 1 := by
            split_ifs; rfl
          have hi2 : (if a = fun _ => false then (1 - r) ^ D.card else 0) = (1 - r) ^ D.card := by
            split_ifs; rfl
          rw [hi1, hi2, ha]
          have hbf := bernoulliWeight_false_eq (ι := {i : Fin m // i ∈ D}) r
          simp only [Fintype.card_coe] at hbf
          rw [hbf]; ring
        · have hcond' : ¬ (∀ i ∈ D, e.symm (a, b) i = false) := mt hcond.mp ha
          have hi1 : (if ∀ i ∈ D, e.symm (a, b) i = false then (1 : ℝ) else 0) = 0 := by
            split_ifs; rfl
          have hi2 : (if a = fun _ => false then (1 - r) ^ D.card else 0) = 0 := by
            split_ifs; rfl
          rw [hi1, hi2]; ring
      simp_rw [hterm, ← Finset.mul_sum, bernoulliWeight_sum_eq_one, mul_one]
      simp
    rw [blockNonEmpty_eq_erase_false]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun x : Fin m → Bool => bernoulliWeight r x * (if ∀ i ∈ D, x i = false then (1 : ℝ) else 0))
      (Finset.mem_univ (fun _ : Fin m => false))
    have h0 : bernoulliWeight r (fun _ : Fin m => false) *
        (if ∀ i ∈ D, (fun _ : Fin m => false) i = false then (1 : ℝ) else 0) = (1 - r) ^ m := by
      have hbf := bernoulliWeight_false_eq (ι := Fin m) r
      simp only [Fintype.card_fin] at hbf
      simp [hbf]
    rw [h0, hsplit_all] at hadd
    have hpow : (1 - r) ^ m = (1 - r) ^ D.card * (1 - r) ^ (m - D.card) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdm)]
    linarith
  unfold naEmptyProb condExpBlock naFactor
  rw [hnum]
  have hpow : (1 - r) ^ m = (1 - r) ^ D.card * (1 - r) ^ (m - D.card) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdm)]
  have hinv : (1 - r) ^ D.card * ((1 - r)⁻¹) ^ D.card = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h1r_ne, one_pow]
  have hmul : (1 - r) ^ D.card * (1 - r) ^ (m - D.card) * ((1 - r)⁻¹) ^ D.card =
      (1 - r) ^ (m - D.card) := by
    calc
      (1 - r) ^ D.card * (1 - r) ^ (m - D.card) * ((1 - r)⁻¹) ^ D.card
          = ((1 - r) ^ D.card * ((1 - r)⁻¹) ^ D.card) * (1 - r) ^ (m - D.card) := by ring
      _ = 1 * (1 - r) ^ (m - D.card) := by rw [hinv]
      _ = (1 - r) ^ (m - D.card) := one_mul _
  have _ := hd1
  rw [div_eq_iff hden_ne]
  have hrhs : (1 - r) ^ D.card * (1 - (1 - r) ^ m * ((1 - r)⁻¹ ^ D.card - 1) / (1 - (1 - r) ^ m)) *
      (1 - (1 - r) ^ m) =
      (1 - r) ^ D.card * ((1 - (1 - r) ^ m) - (1 - r) ^ m * ((1 - r)⁻¹ ^ D.card - 1)) := by
    field_simp [hden_ne]
  rw [hrhs, hpow]
  linear_combination (1 - r) ^ D.card * hmul

/-- Elementary product-to-sum inequality: for `u_α ∈ [0, 1]`,
`1 - ∏_{α ∈ I} (1 - u_α) ≤ ∑_{α ∈ I} u_α`. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ I, 0 ≤ u i) (hu1 : ∀ i ∈ I, u i ≤ 1) :
    1 - ∏ i ∈ I, (1 - u i) ≤ ∑ i ∈ I, u i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, u i ≤ 1 := fun i hi => hu1 i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - u i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hs1 i hi])
    have hprod_le1 : ∏ i ∈ s, (1 - u i) ≤ 1 :=
      finset_prod_le_one_real s _ (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
    have hih := ih hs0 hs1
    nlinarith

/-- Exact eq. (5.2) per-pair log-ratio upper bound: given `ε = (1 - r)^{s₀^2} ∈ (0, 1)`,
`b_r = (1 - r)⁻¹`, and overlaps `d : α → ℕ` (`0 ≤ d i < s₀^2`), the NA conditional
probability ratio satisfies
`ln((1 - ε * ∏_i (1 - ε * (b_r^{d i} - 1) / (1 - ε))) / (1 - ε)) ≤ (ε^2 / (1 - ε)^2) * ∑_i (b_r^{d i} - 1)`. -/
theorem na_log_ratio_upper_bound {ι : Type*} (I : Finset ι) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {s : ℕ} (hs : 1 ≤ s) (d : ι → ℕ)
    (hd : ∀ i ∈ I, d i < s) :
    Real.log ((1 - (1 - r) ^ s * ∏ i ∈ I,
      (1 - (1 - r) ^ s * (((1 - r)⁻¹) ^ (d i) - 1) / (1 - (1 - r) ^ s))) /
      (1 - (1 - r) ^ s)) ≤
      ((1 - r) ^ s) ^ 2 / (1 - (1 - r) ^ s) ^ 2 *
        ∑ i ∈ I, (((1 - r)⁻¹) ^ (d i) - 1) := by
  set ε : ℝ := (1 - r) ^ s
  set b : ℝ := (1 - r)⁻¹
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r_lt1 : 1 - r < 1 := by linarith
  have hb_ge1 : 1 ≤ b := one_le_inv₀ h1r_pos |>.mpr (le_of_lt h1r_lt1)
  have hε_pos : 0 < ε := pow_pos h1r_pos s
  have hε_lt1 : ε < 1 := pow_lt_one₀ (le_of_lt h1r_pos) h1r_lt1 (by omega)
  have h1ε_pos : 0 < 1 - ε := by linarith
  let u : ι → ℝ := fun i => ε * (b ^ (d i) - 1) / (1 - ε)
  have hu0 : ∀ i ∈ I, 0 ≤ u i := by
    intro i _
    have hbpow : 1 ≤ b ^ (d i) := one_le_pow₀ hb_ge1
    exact div_nonneg (mul_nonneg (le_of_lt hε_pos) (by linarith)) (le_of_lt h1ε_pos)
  have hu1 : ∀ i ∈ I, u i ≤ 1 := by
    intro i hi
    rw [div_le_one h1ε_pos]
    have hpow : ε * b ^ (d i) = (1 - r) ^ (s - d i) := by
      have hs_eq : s = (s - d i) + d i := (Nat.sub_add_cancel (le_of_lt (hd i hi))).symm
      calc
        ε * b ^ (d i) = (1 - r) ^ ((s - d i) + d i) * ((1 - r)⁻¹) ^ (d i) := by rw [← hs_eq]
        _ = (1 - r) ^ (s - d i) * ((1 - r) ^ (d i) * ((1 - r)⁻¹) ^ (d i)) := by rw [pow_add]; ring
        _ = (1 - r) ^ (s - d i) * 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt h1r_pos), one_pow]
        _ = (1 - r) ^ (s - d i) := mul_one _
    have hle1 : (1 - r) ^ (s - d i) ≤ 1 := pow_le_one₀ (le_of_lt h1r_pos) (le_of_lt h1r_lt1)
    linarith
  have hprod_nn : 0 ≤ ∏ i ∈ I, (1 - u i) :=
    Finset.prod_nonneg (fun i hi => by linarith [hu1 i hi])
  have hprod_le1 : ∏ i ∈ I, (1 - u i) ≤ 1 :=
    finset_prod_le_one_real I _ (fun i hi => by linarith [hu1 i hi]) (fun i hi => by linarith [hu0 i hi])
  have harg_pos : 0 < (1 - ε * ∏ i ∈ I, (1 - u i)) / (1 - ε) :=
    div_pos (by nlinarith) h1ε_pos
  have hlog := Real.log_le_sub_one_of_pos harg_pos
  have hsub : (1 - ε * ∏ i ∈ I, (1 - u i)) / (1 - ε) - 1 =
      (ε / (1 - ε)) * (1 - ∏ i ∈ I, (1 - u i)) := by
    field_simp [ne_of_gt h1ε_pos]
    ring
  have hsum_bd := one_sub_prod_one_sub_le_sum I u hu0 hu1
  have hsum_eq : (ε / (1 - ε)) * ∑ i ∈ I, u i =
      ε ^ 2 / (1 - ε) ^ 2 * ∑ i ∈ I, (b ^ (d i) - 1) := by
    have hfactor : ∑ i ∈ I, u i = ∑ i ∈ I, (ε / (1 - ε)) * (b ^ (d i) - 1) :=
      Finset.sum_congr rfl (fun i _ => by simp only [u]; ring)
    rw [hfactor, ← Finset.mul_sum]
    field_simp [ne_of_gt h1ε_pos]
  have hbound : (ε / (1 - ε)) * (1 - ∏ i ∈ I, (1 - u i)) ≤
      ε ^ 2 / (1 - ε) ^ 2 * ∑ i ∈ I, (b ^ (d i) - 1) := by
    rw [← hsum_eq]
    exact mul_le_mul_of_nonneg_left hsum_bd (div_nonneg (le_of_lt hε_pos) (le_of_lt h1ε_pos))
  exact le_trans hlog (hsub ▸ hbound)

end HadwigerGnp
