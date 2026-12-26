module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Pillar 4: Exact `V₁` Polynomial, Section 6.4 Double Cancellations, and Pivotal-Vertex Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Section 5 eq. (5.4) and Section 6.4
(exact algebraic cancellations, orthogonal falling-factorial double cancellation, and the
deterministic a priori pivotal-vertex bounds, step (i)) from *Sharp Concentration and
Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense Random Graphs*:

- **Section 5 eq. (5.4):** Exact polynomial identity
  `(1 - x)^2 - ((2 - x^2)^2 / 2 - 1) - (1/2) x^2 = -(1/2) x (1 - x) (4 - x - x^2) ≤ 0`
  for all `x ∈ [0, 1]` (strictly `< 0` on `(0, 1)`, zero iff `x = 0 ∨ x = 1`).
- **Section 6.4 Exact Double-Cancellation Algebra:**
  * `-(2 - x₁)^2 + (1 - x₁) + (1/2) (2 - x₁)^2 + 1 = (1/2) x₁ (2 - x₁)` (vanishing at `x₁ = 0`);
  * `(1/2) (2 - x₁) - 1 = -(1/2) x₁`;
  * Exact Stage-2 matched-block exponent identity eq. (6.13) and strict negativity under
    `F₂ > (1/2) S^2`;
  * Exact orthogonal falling-factorial covariance double cancellation of `± n₁^2 / a_i` and
    `± n₁` leaving the exact leading negative term `-(n₁^2 (s₁ - 1)^2) / (2 a_i^2) * q_i^2 ≤ 0`!
- **Section 6.4, Step (i) Deterministic Pivotal-Vertex Bounds:**
  * Unconditional uniqueness of outside pivotal vertices per block on `F = avoidFamily B_tot`;
  * Deterministic bound `P_i^{out}(A) ≤ |B_tot| = (2 - x₁) m₁`;
  * Exact decreasing-property outside pivotal-vertex double-counting identity
    `1 - g(a + 1) / g(a) = E_{|A|=a}[P_i^{out}(A) | F] / (n₁ - a)`;
  * Deterministic step bound `1 - g(a + 1) / g(a) ≤ 3 / s₁` whenever `a ≤ n₁ / 3`.
-/

@[expose] public section

namespace HadwigerGnp

open Finset
open scoped Classical

/-! ### Part A: Section 5 Exact `V₁` Polynomial (Eq. (5.4)) -/

/-- The net `V₁` tilt polynomial from Section 5, eq. (5.4). -/
noncomputable def v1Poly (x : ℝ) : ℝ :=
  (1 - x) ^ 2 - ((2 - x ^ 2) ^ 2 / 2 - 1) - (1 / 2) * x ^ 2

/-- Eq. (5.4) exact algebraic factorization. -/
theorem v1Poly_eq_factored (x : ℝ) :
    v1Poly x = -(1 / 2) * x * (1 - x) * (4 - x - x ^ 2) := by
  unfold v1Poly
  ring

/-- Eq. (5.4) non-positivity: `v1Poly x ≤ 0` for all `x ∈ [0, 1]`. -/
theorem v1Poly_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    v1Poly x ≤ 0 := by
  rw [v1Poly_eq_factored]
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have h2 : 2 ≤ 4 - x - x ^ 2 := by nlinarith
  nlinarith

/-- Eq. (5.4) strict negativity on `(0, 1)` and exact zero locus `{0, 1}` on `[0, 1]`. -/
theorem v1Poly_neg_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    v1Poly x < 0 := by
  rw [v1Poly_eq_factored]
  have h1 : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have h2 : 2 < 4 - x - x ^ 2 := by nlinarith
  nlinarith

/-! ### Part B: Section 6.4 Exact `S²` / `(s₁ - 1) r^{s₁ - 1}` & Orthogonal Covariance Cancellations -/

/-- Section 6.4 exact `S²` coefficient cancellation:
`-(2 - x₁)^2 + (1 - x₁) + (1/2) (2 - x₁)^2 + 1 = (1/2) x₁ (2 - x₁)`. -/
theorem stage2_S2_coeff_identity (x₁ : ℝ) :
    -(2 - x₁) ^ 2 + (1 - x₁) + (1 / 2) * (2 - x₁) ^ 2 + 1 = (1 / 2) * x₁ * (2 - x₁) := by
  ring

/-- Section 6.4 exact `(s₁ - 1) r_i^{s₁ - 1}` coefficient cancellation:
`(1/2) (2 - x₁) - 1 = -(1/2) x₁`. -/
theorem stage2_variance_ratio_coeff_identity (x₁ : ℝ) :
    (1 / 2) * (2 - x₁) - 1 = -(1 / 2) * x₁ := by
  ring

/-- Section 6.4, eq. (6.13): Exact Stage-2 matched-block exponent identity. -/
theorem stage2_matched_exponent_identity (Λ₀₁ S2 lam₁₁ F₂ x₁ : ℝ) :
    -x₁ * (Λ₀₁ + (1 / 2) * S2 + lam₁₁ + F₂) + x₁ ^ 2 * lam₁₁ + x₁ * Λ₀₁ +
      (1 / 2) * x₁ * (2 - x₁) * S2 =
      -x₁ * (1 - x₁) * lam₁₁ - x₁ * (F₂ - (1 / 2) * (1 - x₁) * S2) := by
  ring

/-- Section 6.4 Stage-2 matched-block strict negativity: whenever `lam₁₁ ≥ 0`, `S2 ≥ 0`, and
`F₂ > (1 / 2) * S2`, the matched-block exponent is `≤ 0` on `[0, 1]` and strictly `< 0` on `(0, 1]`. -/
theorem stage2_matched_exponent_neg {lam₁₁ S2 F₂ x₁ : ℝ}
    (hlam : 0 ≤ lam₁₁) (hS2 : 0 ≤ S2) (hF2 : (1 / 2) * S2 < F₂)
    (hx0 : 0 < x₁) (hx1 : x₁ ≤ 1) :
    -x₁ * (1 - x₁) * lam₁₁ - x₁ * (F₂ - (1 / 2) * (1 - x₁) * S2) < 0 := by
  have h1 : 0 ≤ x₁ * (1 - x₁) * lam₁₁ := mul_nonneg (mul_nonneg (le_of_lt hx0) (by linarith)) hlam
  have h2 : (1 / 2) * (1 - x₁) * S2 ≤ (1 / 2) * S2 := by nlinarith
  have h3 : 0 < F₂ - (1 / 2) * (1 - x₁) * S2 := by linarith
  have h4 : 0 < x₁ * (F₂ - (1 / 2) * (1 - x₁) * S2) := mul_pos hx0 h3
  linarith

/-- Exact falling-factorial quadratic coefficient identity underlying the orthogonal
covariance cancellation:
`∑_{j=0}^{s-1} (-s) = -s^2` and `s^2 * C(s, 2) - s * ∑_{j=0}^{s-1} j = s^2 (s - 1)^2 / 2`. -/
theorem falling_factorial_disjoint_quad_coeff (s : ℕ) :
    ((s : ℝ) ^ 2 * ((s : ℝ) * ((s : ℝ) - 1) / 2) - (s : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) / 2)) =
      (s : ℝ) ^ 2 * ((s : ℝ) - 1) ^ 2 / 2 := by
  ring

/-- Section 6.4 exact orthogonal falling-factorial covariance double cancellation:
combining the `m₁^2 = (n₁ / s₁)^2` disjoint-pair terms
`(-s₁^2 / a_i + s₁^2 / n₁ + s₁^2 (s₁ - 1)^2 / (2 a_i^2))` with the `n₁` orthogonal-pair terms
`((n₁ / a_i) * (1 - (s₁ - 1)^2 / a_i) - 1)` cancels BOTH `± n₁^2 / a_i` and `± n₁`
identically, leaving the exact non-positive leading covariance term
`-(n₁^2 * (s₁ - 1)^2) / (2 * a_i^2) * q_i^2 ≤ 0`. -/
theorem orthogonal_cov_double_cancellation {n₁ s₁ a_i q_i : ℝ}
    (hn₁ : n₁ ≠ 0) (hs₁ : s₁ ≠ 0) (ha : a_i ≠ 0) :
    (((n₁ / s₁) ^ 2 * (-(s₁ ^ 2) / a_i + s₁ ^ 2 / n₁ + s₁ ^ 2 * (s₁ - 1) ^ 2 / (2 * a_i ^ 2)) +
      n₁ * ((n₁ / a_i) * (1 - (s₁ - 1) ^ 2 / a_i) - 1)) * q_i ^ 2 =
      -(n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2) ∧
    -(n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2 ≤ 0 := by
  constructor
  · field_simp [hn₁, hs₁, ha]
    ring
  · have hnum : 0 ≤ n₁ ^ 2 * (s₁ - 1) ^ 2 := mul_nonneg (sq_nonneg n₁) (sq_nonneg (s₁ - 1))
    have hden : 0 < 2 * a_i ^ 2 := by positivity
    have hq : 0 ≤ q_i ^ 2 := sq_nonneg q_i
    have hfrac : 0 ≤ (n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) := div_nonneg hnum (le_of_lt hden)
    have hprod : 0 ≤ (n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2 := mul_nonneg hfrac hq
    have hrew : -(n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2 =
        -((n₁ ^ 2 * (s₁ - 1) ^ 2) / (2 * a_i ^ 2) * q_i ^ 2) := by ring
    linarith

/-! ### Part C: Section 6.4, Step (i) Deterministic Pivotal-Vertex Bounds & Double-Counting -/

/-- Decreasing event `ℱ = {A : ∀ B ∈ B_tot, B ⊈ A}` avoiding every block in `B_tot`. -/
def avoidFamily {U : Type*} [DecidableEq U] (B_tot : Finset (Finset U)) (A : Finset U) : Prop :=
  ∀ B ∈ B_tot, ¬ (B ⊆ A)

/-- Outside pivotal vertices `P_i^{out}(A) = {v ∈ U₁ \ A : ∃ B ∈ B_tot, v ∈ B ∧ B \ {v} ⊆ A}`. -/
def outsidePivotal {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (B_tot : Finset (Finset U)) (A : Finset U) : Finset U :=
  (U₁ \ A).filter (fun v => ∃ B ∈ B_tot, v ∈ B ∧ B.erase v ⊆ A)

/-- Number of `a`-element subsets of `U₁` satisfying a decreasing property `F`. -/
def decGoodCount {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F] (a : ℕ) : ℕ :=
  ((U₁.powersetCard a).filter F).card

/-- Uniform probability `g(a) = P_{|A|=a}(A ∈ F)` on `a`-element subsets of `U₁`. -/
noncomputable def decPropProb {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F] (a : ℕ) : ℝ :=
  (decGoodCount U₁ F a : ℝ) / (U₁.card.choose a : ℝ)

/-- General outside pivotal vertices of `A` for a decreasing property `F`:
`{v ∈ U₁ \ A : ¬ F (insert v A)}`. -/
def decOutsidePivotal {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F] (A : Finset U) : Finset U :=
  (U₁ \ A).filter (fun v => ¬ F (insert v A))

/-- On `avoidFamily B_tot A`, `decOutsidePivotal U₁ (avoidFamily B_tot) A = outsidePivotal U₁ B_tot A`. -/
theorem decOutsidePivotal_avoidFamily_eq {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (B_tot : Finset (Finset U)) (A : Finset U)
    (hA : avoidFamily B_tot A) :
    decOutsidePivotal U₁ (avoidFamily B_tot) A = outsidePivotal U₁ B_tot A := by
  ext v
  simp only [decOutsidePivotal, outsidePivotal, avoidFamily, Finset.mem_filter,
    Finset.mem_sdiff, not_forall, Classical.not_not]
  constructor
  · rintro ⟨⟨hvU, hvA⟩, B, hB, hBsub⟩
    refine ⟨⟨hvU, hvA⟩, B, hB, ?_, ?_⟩
    · by_contra hvB
      apply hA B hB
      intro w hw
      have hw' := hBsub hw
      rcases Finset.mem_insert.mp hw' with rfl | hwA
      · exact False.elim (hvB hw)
      · exact hwA
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwne, hwB⟩
      have hw' := hBsub hwB
      rcases Finset.mem_insert.mp hw' with rfl | hwA
      · exact False.elim (hwne rfl)
      · exact hwA
  · rintro ⟨⟨hvU, hvA⟩, B, hB, hvB, herase⟩
    refine ⟨⟨hvU, hvA⟩, B, hB, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · subst hwv; exact Finset.mem_insert_self w A
    · exact Finset.mem_insert_of_mem (herase (Finset.mem_erase.mpr ⟨hwv, hw⟩))

/-- Uniqueness per block: on `avoidFamily B_tot A`, each block `B ∈ B_tot` has at most one
vertex `v ∈ U₁ \ A` with `v ∈ B ∧ B.erase v ⊆ A`. -/
theorem outsidePivotal_unique_per_block {U : Type*} [DecidableEq U]
    {B_tot : Finset (Finset U)} {A B : Finset U}
    {v₁ v₂ : U} (hv₁A : v₁ ∉ A) (hv₂A : v₂ ∉ A)
    (hv₁B : v₁ ∈ B) (hv₂B : v₂ ∈ B)
    (h1 : B.erase v₁ ⊆ A) (h2 : B.erase v₂ ⊆ A) :
    v₁ = v₂ := by
  have _ := B_tot
  have _ := hv₁A
  have _ := hv₁B
  have _ := h2
  by_contra hne
  have hmem : v₂ ∈ B.erase v₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hv₂B⟩
  exact hv₂A (h1 hmem)

/-- Section 6.4, step (i) deterministic a priori pivotal-vertex bound:
`P_i^{out}(A) ≤ |B_tot|` for every `A`, and for `B_tot = W ∪ W'` with `|W| = |W'| = m₁` and
`|W ∩ W'| = k₁`, `|outsidePivotal U₁ (W ∪ W') A| ≤ 2 * m₁ - k₁`. -/
theorem outsidePivotal_card_le {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (B_tot : Finset (Finset U)) (A : Finset U) :
    (outsidePivotal U₁ B_tot A).card ≤ B_tot.card := by
  let S := outsidePivotal U₁ B_tot A
  have hex : ∀ v ∈ S, ∃ B ∈ B_tot, v ∈ B ∧ B.erase v ⊆ A := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  -- Pick a witness block f(v) ∈ B_tot for each v ∈ S; show f is injective on S
  let f : U → Finset U := fun v =>
    if h : v ∈ S then Classical.choose (hex v h) else ∅
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    have hv' : v ∈ S := Finset.mem_coe.mp hv
    have hf : f v = Classical.choose (hex v hv') := by simp only [f, hv', ↓reduceDIte]
    rw [Finset.mem_coe, hf]
    exact (Classical.choose_spec (hex v hv')).1
  · intro v₁ hv₁ v₂ hv₂ hfeq
    have hv₁' : v₁ ∈ S := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ S := Finset.mem_coe.mp hv₂
    have hf₁ : f v₁ = Classical.choose (hex v₁ hv₁') := by simp only [f, hv₁', ↓reduceDIte]
    have hf₂ : f v₂ = Classical.choose (hex v₂ hv₂') := by simp only [f, hv₂', ↓reduceDIte]
    rw [hf₁, hf₂] at hfeq
    have hspec₁ := Classical.choose_spec (hex v₁ hv₁')
    have hspec₂ := Classical.choose_spec (hex v₂ hv₂')
    have hv₁A : v₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁').1).2
    have hv₂A : v₂ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂').1).2
    rw [← hfeq] at hspec₂
    exact outsidePivotal_unique_per_block (B_tot := B_tot) hv₁A hv₂A
      hspec₁.2.1 hspec₂.2.1 hspec₁.2.2 hspec₂.2.2

/-- Exact union cardinality corollary: for `B_tot = W ∪ W'` with `|W| = |W'| = m₁` (`m₁ ≥ 1`)
and `|W ∩ W'| = k₁`, setting `x₁ = k₁ / m₁` gives
`(outsidePivotal U₁ (W ∪ W') A).card ≤ (2 - x₁) * m₁`. -/
theorem outsidePivotal_union_card_le {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (W W' : Finset (Finset U)) (A : Finset U)
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hW : W.card = m₁) (hW' : W'.card = m₁) :
    ((outsidePivotal U₁ (W ∪ W') A).card : ℝ) ≤
      (2 - ((W ∩ W').card : ℝ) / (m₁ : ℝ)) * (m₁ : ℝ) := by
  have hle := outsidePivotal_card_le U₁ (W ∪ W') A
  have hunion : (W ∪ W').card + (W ∩ W').card = W.card + W'.card :=
    Finset.card_union_add_card_inter W W'
  have hle_real : ((outsidePivotal U₁ (W ∪ W') A).card : ℝ) ≤ ((W ∪ W').card : ℝ) := by
    exact_mod_cast hle
  have hunion_real : ((W ∪ W').card : ℝ) + ((W ∩ W').card : ℝ) = (m₁ : ℝ) + (m₁ : ℝ) := by
    rw [hW, hW'] at hunion
    exact_mod_cast hunion
  have hm₁_ne : (m₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₁ ≠ 0)
  have hrhs : (2 - ((W ∩ W').card : ℝ) / (m₁ : ℝ)) * (m₁ : ℝ) =
      (m₁ : ℝ) + (m₁ : ℝ) - ((W ∩ W').card : ℝ) := by
    field_simp [hm₁_ne]
    ring
  linarith

/-- Exact integer outside pivotal-vertex double-counting identity for ANY decreasing property
`F` on subsets of `U₁` (`∀ A B, A ⊆ B → F B → F A`):
`(n₁ - a) * decGoodCount U₁ F a = (a + 1) * decGoodCount U₁ F (a + 1) + ∑_{A ∈ F_a} |decOutsidePivotal U₁ F A|`. -/
theorem decreasing_pivotal_double_counting_nat {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F]
    (hdec : ∀ A B : Finset U, A ⊆ B → F B → F A) (a : ℕ) :
    (U₁.card - a) * decGoodCount U₁ F a =
      (a + 1) * decGoodCount U₁ F (a + 1) +
      ∑ A ∈ (U₁.powersetCard a).filter F, (decOutsidePivotal U₁ F A).card := by
  let S_a := (U₁.powersetCard a).filter F
  let S_a1 := (U₁.powersetCard (a + 1)).filter F
  have hsplit : (U₁.card - a) * S_a.card =
      (∑ A ∈ S_a, ((U₁ \ A).filter (fun v => F (insert v A))).card) +
      (∑ A ∈ S_a, (decOutsidePivotal U₁ F A).card) := by
    rw [← Finset.sum_add_distrib]
    have hcard : ∀ A ∈ S_a,
        ((U₁ \ A).filter (fun v => F (insert v A))).card + (decOutsidePivotal U₁ F A).card =
          U₁.card - a := by
      intro A hA
      have hmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
      unfold decOutsidePivotal
      have hcard_split :
          ((U₁ \ A).filter (fun v => F (insert v A))).card +
            ((U₁ \ A).filter (fun v => ¬ F (insert v A))).card = (U₁ \ A).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not (U₁ \ A) (U₁ \ A) _)]
        congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hcard_split, Finset.card_sdiff_of_subset hmem.1, hmem.2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  let L := S_a.sigma (fun A => (U₁ \ A).filter (fun v => F (insert v A)))
  let R := S_a1.sigma (fun A' => A')
  have hL : L.card = ∑ A ∈ S_a, ((U₁ \ A).filter (fun v => F (insert v A))).card :=
    Finset.card_sigma _ _
  have hR : R.card = (a + 1) * S_a1.card := by
    rw [Finset.card_sigma]
    have hrow : ∀ A' ∈ S_a1, A'.card = a + 1 := fun A' hA' =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA').1).2
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbij : L.card = R.card := by
    apply Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hA, hv⟩
      rcases Finset.mem_filter.mp hA with ⟨hApow, _⟩
      rcases Finset.mem_powersetCard.mp hApow with ⟨hAsub, hAcard⟩
      rcases Finset.mem_filter.mp hv with ⟨hvsdiff, hFins⟩
      rcases Finset.mem_sdiff.mp hvsdiff with ⟨hvU, hvA⟩
      refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self p.2 p.1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hFins⟩
      · exact Finset.insert_subset_iff.mpr ⟨hvU, hAsub⟩
      · rw [Finset.card_insert_of_notMem hvA, hAcard]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hv₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hv₂⟩
      have hv₁A : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁).1).2
      have hv₂A : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂).1).2
      have h2 : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd heq
      have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := by simpa using congrArg Sigma.fst heq
      have hA : p₁.1 = p₂.1 := by
        have := congrArg (fun s => s.erase p₁.2) h1
        rw [Finset.erase_insert hv₁A, h2, Finset.erase_insert hv₂A] at this
        exact this
      cases p₁; cases p₂
      simp only at hA h2
      subst hA; subst h2; rfl
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hA', hv⟩
      rcases Finset.mem_filter.mp hA' with ⟨hA'pow, hFA'⟩
      rcases Finset.mem_powersetCard.mp hA'pow with ⟨hA'sub, hA'card⟩
      refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            hdec (q.1.erase q.2) q.1 (Finset.erase_subset q.2 q.1) hFA'⟩
          · exact Finset.Subset.trans (Finset.erase_subset q.2 q.1) hA'sub
          · rw [Finset.card_erase_of_mem hv, hA'card]; omega
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hA'sub hv, Finset.notMem_erase q.2 q.1⟩, ?_⟩
          rw [Finset.insert_erase hv]
          exact hFA'
      · refine Sigma.ext ?_ (by simp)
        exact Finset.insert_erase hv
  unfold decGoodCount
  change (U₁.card - a) * S_a.card = (a + 1) * S_a1.card + _
  rw [hsplit, ← hL, hbij, hR]

/-- Section 6.4 exact outside pivotal-vertex double-counting identity:
`1 - g(a + 1) / g(a) = E_{|A|=a}[P_i^{out}(A) | F] / (n₁ - a)`. -/
theorem decreasing_pivotal_vertex_identity {U : Type*} [DecidableEq U] (U₁ : Finset U)
    (F : Finset U → Prop) [DecidablePred F]
    (hdec : ∀ A B : Finset U, A ⊆ B → F B → F A)
    {a : ℕ} (ha : a < U₁.card) (hpos : 0 < decGoodCount U₁ F a) :
    1 - decPropProb U₁ F (a + 1) / decPropProb U₁ F a =
      ((∑ A ∈ (U₁.powersetCard a).filter F, ((decOutsidePivotal U₁ F A).card : ℝ)) /
        (decGoodCount U₁ F a : ℝ)) / ((U₁.card - a : ℕ) : ℝ) := by
  have hnat := decreasing_pivotal_double_counting_nat U₁ F hdec a
  have hreal : ((U₁.card - a : ℕ) : ℝ) * (decGoodCount U₁ F a : ℝ) =
      ((a + 1 : ℕ) : ℝ) * (decGoodCount U₁ F (a + 1) : ℝ) +
      ∑ A ∈ (U₁.powersetCard a).filter F, ((decOutsidePivotal U₁ F A).card : ℝ) := by
    exact_mod_cast hnat
  have hch_nat : U₁.card.choose (a + 1) * (a + 1) = U₁.card.choose a * (U₁.card - a) :=
    Nat.choose_succ_right_eq U₁.card a
  have hch : (U₁.card.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
      (U₁.card.choose a : ℝ) * ((U₁.card - a : ℕ) : ℝ) := by
    exact_mod_cast hch_nat
  have hca_pos : (0 : ℝ) < (U₁.card.choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt ha)
  have hca1_pos : (0 : ℝ) < (U₁.card.choose (a + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos ha
  have hgc_pos : (0 : ℝ) < (decGoodCount U₁ F a : ℝ) := by exact_mod_cast hpos
  have hna_pos : (0 : ℝ) < ((U₁.card - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ha
  unfold decPropProb
  have hca_ne : (U₁.card.choose a : ℝ) ≠ 0 := ne_of_gt hca_pos
  have hca1_ne : (U₁.card.choose (a + 1) : ℝ) ≠ 0 := ne_of_gt hca1_pos
  have hgc_ne : (decGoodCount U₁ F a : ℝ) ≠ 0 := ne_of_gt hgc_pos
  have hna_ne : ((U₁.card - a : ℕ) : ℝ) ≠ 0 := ne_of_gt hna_pos
  field_simp [hca_ne, hca1_ne, hgc_ne, hna_ne]
  have h1 : (U₁.card.choose (a + 1) : ℝ) *
      (((U₁.card - a : ℕ) : ℝ) * (decGoodCount U₁ F a : ℝ) -
        ((a + 1 : ℕ) : ℝ) * (decGoodCount U₁ F (a + 1) : ℝ)) =
      (U₁.card.choose (a + 1) : ℝ) *
        ∑ A ∈ (U₁.powersetCard a).filter F, ((decOutsidePivotal U₁ F A).card : ℝ) := by
    congr 1; linarith
  nlinarith [hch, h1]

/-- Section 6.4, step (i) deterministic step bound: for `B_tot = W ∪ W'` with `|W| = |W'| = m₁`,
`|U₁| = m₁ * s₁` (`s₁ ≥ 1`, `m₁ ≥ 1`), and `3 * a ≤ |U₁|`,
`1 - g(a + 1) / g(a) ≤ 3 / s₁`. -/
theorem stage2_pivotal_step_le_three_div_s1 {U : Type*} [DecidableEq U]
    (U₁ : Finset U) (W W' : Finset (Finset U))
    {m₁ s₁ a : ℕ} (hm₁ : 1 ≤ m₁) (hs₁ : 1 ≤ s₁)
    (hU₁ : U₁.card = m₁ * s₁) (hW : W.card = m₁) (hW' : W'.card = m₁)
    (ha3 : 3 * a ≤ U₁.card) (hpos : 0 < decGoodCount U₁ (avoidFamily (W ∪ W')) a) :
    1 - decPropProb U₁ (avoidFamily (W ∪ W')) (a + 1) /
        decPropProb U₁ (avoidFamily (W ∪ W')) a ≤ 3 / (s₁ : ℝ) := by
  have hU₁_pos : 1 ≤ U₁.card := by rw [hU₁]; exact Nat.mul_pos hm₁ hs₁
  have ha_lt : a < U₁.card := by omega
  have hdec : ∀ A B : Finset U, A ⊆ B → avoidFamily (W ∪ W') B → avoidFamily (W ∪ W') A := by
    intro A B hAB hFB C hC hCA
    exact hFB C hC (Finset.Subset.trans hCA hAB)
  rw [decreasing_pivotal_vertex_identity U₁ (avoidFamily (W ∪ W')) hdec ha_lt hpos]
  have hgc_pos : (0 : ℝ) < (decGoodCount U₁ (avoidFamily (W ∪ W')) a : ℝ) := by
    exact_mod_cast hpos
  have hna_pos : (0 : ℝ) < ((U₁.card - a : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt ha_lt
  have hsum_le : ∑ A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')),
      ((decOutsidePivotal U₁ (avoidFamily (W ∪ W')) A).card : ℝ) ≤
      (decGoodCount U₁ (avoidFamily (W ∪ W')) a : ℝ) * (2 * (m₁ : ℝ)) := by
    have hpt : ∀ A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')),
        ((decOutsidePivotal U₁ (avoidFamily (W ∪ W')) A).card : ℝ) ≤ 2 * (m₁ : ℝ) := by
      intro A hA
      have hFA : avoidFamily (W ∪ W') A := (Finset.mem_filter.mp hA).2
      rw [decOutsidePivotal_avoidFamily_eq U₁ (W ∪ W') A hFA]
      have h1 := outsidePivotal_card_le U₁ (W ∪ W') A
      have h2 : (W ∪ W').card ≤ W.card + W'.card := Finset.card_union_le W W'
      have h3 : (outsidePivotal U₁ (W ∪ W') A).card ≤ 2 * m₁ := by omega
      exact_mod_cast h3
    calc
      ∑ A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')),
          ((decOutsidePivotal U₁ (avoidFamily (W ∪ W')) A).card : ℝ)
          ≤ ∑ _A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')), (2 * (m₁ : ℝ)) :=
            Finset.sum_le_sum hpt
      _ = (decGoodCount U₁ (avoidFamily (W ∪ W')) a : ℝ) * (2 * (m₁ : ℝ)) := by
            unfold decGoodCount
            rw [Finset.sum_const, nsmul_eq_mul]
  have havg_le : (∑ A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')),
      ((decOutsidePivotal U₁ (avoidFamily (W ∪ W')) A).card : ℝ)) /
      (decGoodCount U₁ (avoidFamily (W ∪ W')) a : ℝ) ≤ 2 * (m₁ : ℝ) := by
    rw [div_le_iff₀ hgc_pos]
    linarith
  have hstep1 : ((∑ A ∈ (U₁.powersetCard a).filter (avoidFamily (W ∪ W')),
      ((decOutsidePivotal U₁ (avoidFamily (W ∪ W')) A).card : ℝ)) /
      (decGoodCount U₁ (avoidFamily (W ∪ W')) a : ℝ)) / ((U₁.card - a : ℕ) : ℝ) ≤
      (2 * (m₁ : ℝ)) / ((U₁.card - a : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right havg_le (le_of_lt hna_pos)
  have hstep2 : (2 * (m₁ : ℝ)) / ((U₁.card - a : ℕ) : ℝ) ≤ 3 / (s₁ : ℝ) := by
    have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs₁
    rw [div_le_div_iff₀ hna_pos hs₁_pos]
    have hna_nat : 2 * (m₁ * s₁) ≤ 3 * (U₁.card - a) := by omega
    have hna_real : 2 * ((m₁ : ℝ) * (s₁ : ℝ)) ≤ 3 * ((U₁.card - a : ℕ) : ℝ) := by
      exact_mod_cast hna_nat
    linarith
  exact le_trans hstep1 hstep2

end HadwigerGnp
