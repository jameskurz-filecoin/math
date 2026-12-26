module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Pillar 2: Connectivity–Adjacency Decoupling and Pivotal-Edge Double-Counting

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemmas 3.2, 3.3, and 3.4 from
*Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense Random Graphs*:

- **Lemma 3.2 (Connectivity–Adjacency Decoupling, eq. (3.3)):**
  * Deterministic overlap bound `a_e = ∑_{j ∈ B_disj} c_{ij} c_{i'j} ≤ s₀` and block-count
    deficit `2 m₀ - |B_disj| ≤ k_full + 2 r_part`.
  * Finite weighted Cauchy–Schwarz inequality and exact independent-Bernoulli MGF identity
    `E[exp(2 η ∑_e a_e 1_{S_e})] = ∏_e (1 + q_e (exp(2 η a_e) - 1)) ≤ exp(∑_e q_e (exp(2 η a_e) - 1))`.
  * Complete Cauchy–Schwarz exponential decoupling inequality `E[exp(η T)] ≤ exp((A + B)/2)`
    and full eq. (3.3) product-factor bound.
- **Lemma 3.3(1) (Exact Pivotal-Edge Double-Counting Identity, eq. (3.4)):**
  * Exact finite bijection over `Finset.powersetCard` proving unconditionally for ANY finite
    edge set `E`, `0 ≤ k < |E|`, and increasing graph property `P`:
    `1 - g(k) / g(k + 1) = E_{G(E, k+1)}[P_E(G') | E] / (k + 1)`.
  * Deterministic edge-count domination `|H \ E_e| = k + s₀^2 - |H ∩ E_e| ≥ k`.
  * Universal tilted upper bound (Lemma 3.3(4), eq. (3.7)).
- **Lemma 3.4 (First-Moment Extension Principle):**
  * Finite-space Chebyshev + Markov proof of `P(Z_good = 0) ≤ 4 ε₁ + 2 ε₂`.
-/

@[expose] public section

namespace HadwigerGnp

open Finset
open scoped Classical

/-! ### Part A: Lemma 3.2 — Deterministic Block Bounds & Cauchy–Schwarz Decoupling -/

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Lemma 3.2(1): For any overlap matrix `c` with row sums `≤ s₀` and any block subset `B_disj`
whose columns have entries `≤ 1`, the intra-block overlap `a_e = ∑_{j ∈ B_disj} c_{ij} c_{i'j}`
satisfies `a_e ≤ s₀` deterministically. -/
theorem disjointBlock_overlap_le {m₀ s₀ : ℕ} (c : Fin m₀ → Fin m₀ → ℕ)
    (hrow : ∀ i, ∑ j : Fin m₀, c i j ≤ s₀)
    (B_disj : Finset (Fin m₀)) (hB : ∀ j ∈ B_disj, ∀ i : Fin m₀, c i j ≤ 1)
    (i i' : Fin m₀) :
    ∑ j ∈ B_disj, c i j * c i' j ≤ s₀ := by
  calc
    ∑ j ∈ B_disj, c i j * c i' j
        ≤ ∑ j ∈ B_disj, c i j * 1 :=
          Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_left (c i j) (hB j hj i'))
    _ = ∑ j ∈ B_disj, c i j := by simp
    _ ≤ ∑ j : Fin m₀, c i j :=
          Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
    _ ≤ s₀ := hrow i

/-- Lemma 3.2(1) block-count deficit: if `V_disj = {i | ∀ j, c i j ≤ 1 ∨ c i j = s₀}` and
`W_disj = {j | ∀ i, c i j ≤ 1}`, then the number of omitted blocks `2 m₀ - (|V_disj| + |W_disj|)`
is at most `k_full + 2 * r_part`. -/
theorem disjointBlock_deficit_le {m₀ s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    (c : Fin m₀ → Fin m₀ → ℕ) (hbound : ∀ i j, c i j ≤ s₀) :
    let V_disj := Finset.univ.filter (fun i : Fin m₀ => ∀ j : Fin m₀, c i j ≤ 1 ∨ c i j = s₀)
    let W_disj := Finset.univ.filter (fun j : Fin m₀ => ∀ i : Fin m₀, c i j ≤ 1)
    let k_full := (Finset.univ.filter (fun p : Fin m₀ × Fin m₀ => c p.1 p.2 = s₀)).card
    let r_part := (Finset.univ.filter (fun p : Fin m₀ × Fin m₀ => 2 ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ s₀ - 1)).card
    2 * m₀ ≤ V_disj.card + W_disj.card + k_full + 2 * r_part := by
  intro V_disj W_disj k_full r_part
  let P_part := Finset.univ.filter (fun p : Fin m₀ × Fin m₀ => 2 ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ s₀ - 1)
  let P_full := Finset.univ.filter (fun p : Fin m₀ × Fin m₀ => c p.1 p.2 = s₀)
  have hV_bad : (Finset.univ.filter (fun i : Fin m₀ => ¬ (∀ j : Fin m₀, c i j ≤ 1 ∨ c i j = s₀))).card ≤
      P_part.card := by
    have hsub : Finset.univ.filter (fun i : Fin m₀ => ¬ (∀ j : Fin m₀, c i j ≤ 1 ∨ c i j = s₀)) ⊆
        P_part.image Prod.fst := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or] at hi
      rcases hi with ⟨j, hj1, hjs⟩
      exact Finset.mem_image.mpr ⟨(i, j), by
        simp only [P_part, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle := hbound i j
        omega, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hW_bad : (Finset.univ.filter (fun j : Fin m₀ => ¬ (∀ i : Fin m₀, c i j ≤ 1))).card ≤
      P_full.card + P_part.card := by
    have hsub : Finset.univ.filter (fun j : Fin m₀ => ¬ (∀ i : Fin m₀, c i j ≤ 1)) ⊆
        P_full.image Prod.snd ∪ P_part.image Prod.snd := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
      rcases hj with ⟨i, hi1⟩
      have hle := hbound i j
      by_cases hfull : c i j = s₀
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), by
          simp [P_full, hfull], rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), by
          simp only [P_part, Finset.mem_filter, Finset.mem_univ, true_and]
          omega, rfl⟩)
    calc
      (Finset.univ.filter (fun j : Fin m₀ => ¬ (∀ i : Fin m₀, c i j ≤ 1))).card
          ≤ (P_full.image Prod.snd ∪ P_part.image Prod.snd).card := Finset.card_le_card hsub
      _ ≤ (P_full.image Prod.snd).card + (P_part.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ P_full.card + P_part.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hV_sum : V_disj.card +
      (Finset.univ.filter (fun i : Fin m₀ => ¬ (∀ j : Fin m₀, c i j ≤ 1 ∨ c i j = s₀))).card = m₀ := by
    simpa [Fintype.card_fin] using card_filter_add_card_filter_not'
      (Finset.univ : Finset (Fin m₀)) (fun i => ∀ j : Fin m₀, c i j ≤ 1 ∨ c i j = s₀)
  have hW_sum : W_disj.card +
      (Finset.univ.filter (fun j : Fin m₀ => ¬ (∀ i : Fin m₀, c i j ≤ 1))).card = m₀ := by
    simpa [Fintype.card_fin] using card_filter_add_card_filter_not'
      (Finset.univ : Finset (Fin m₀)) (fun j => ∀ i : Fin m₀, c i j ≤ 1)
  change 2 * m₀ ≤ V_disj.card + W_disj.card + P_full.card + 2 * P_part.card
  omega

/-- Finite weighted Cauchy–Schwarz inequality for non-negative weights `w`. -/
theorem weighted_cauchy_schwarz {Ω : Type*} (s : Finset Ω) (w X Y : Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω) :
    (∑ ω ∈ s, w ω * X ω * Y ω) ^ 2 ≤
      (∑ ω ∈ s, w ω * X ω ^ 2) * (∑ ω ∈ s, w ω * Y ω ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun ω => Real.sqrt (w ω) * X ω) (fun ω => Real.sqrt (w ω) * Y ω)
  have h1 : ∑ ω ∈ s, (Real.sqrt (w ω) * X ω) * (Real.sqrt (w ω) * Y ω) =
      ∑ ω ∈ s, w ω * X ω * Y ω := by
    apply Finset.sum_congr rfl
    intro ω hω
    have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw ω hω)
    calc
      Real.sqrt (w ω) * X ω * (Real.sqrt (w ω) * Y ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * X ω * Y ω := by ring
      _ = w ω * X ω * Y ω := by rw [hsq]
  have h2 : ∑ ω ∈ s, (Real.sqrt (w ω) * X ω) ^ 2 = ∑ ω ∈ s, w ω * X ω ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (hw ω hω)]
  have h3 : ∑ ω ∈ s, (Real.sqrt (w ω) * Y ω) ^ 2 = ∑ ω ∈ s, w ω * Y ω ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (hw ω hω)]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- Exact moment generating function identity for a weighted sum of independent
Bernoulli random variables `S_e ~ Bernoulli(q_e)` with weights `a_e`. -/
theorem bernoulli_exp_mgf_eq_prod {ι : Type*} [Fintype ι] (q a : ι → ℝ) (c : ℝ) :
    ∑ x : ι → Bool,
      (∏ e : ι, if x e then q e else 1 - q e) *
        Real.exp (c * ∑ e : ι, if x e then a e else 0) =
      ∏ e : ι, (1 + q e * (Real.exp (c * a e) - 1)) := by
  have hterm : ∀ x : ι → Bool,
      (∏ e : ι, if x e then q e else 1 - q e) *
        Real.exp (c * ∑ e : ι, if x e then a e else 0) =
      ∏ e : ι, (if x e then q e * Real.exp (c * a e) else 1 - q e) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    cases x e <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (e : ι) (b : Bool) => if b then q e * Real.exp (c * a e) else 1 - q e)]
  apply Finset.prod_congr rfl
  intro e _
  simp
  ring

/-- Exponential upper bound on the independent-Bernoulli MGF using `1 + u ≤ exp u`:
`∏_e (1 + q_e (exp(2 η a_e) - 1)) ≤ exp(∑_e q_e (exp(2 η a_e) - 1))`. -/
theorem bernoulli_exp_mgf_le_exp_sum {ι : Type*} (I : Finset ι) (q a : ι → ℝ) (η : ℝ)
    (hq : ∀ e ∈ I, 0 ≤ q e) (ha : ∀ e ∈ I, 0 ≤ a e) (hη : 0 ≤ η) :
    ∏ e ∈ I, (1 + q e * (Real.exp (2 * η * a e) - 1)) ≤
      Real.exp (∑ e ∈ I, q e * (Real.exp (2 * η * a e) - 1)) := by
  rw [Real.exp_sum]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    have hq_e := hq e (Finset.mem_insert_self e s)
    have ha_e := ha e (Finset.mem_insert_self e s)
    have hexp_e : 1 ≤ Real.exp (2 * η * a e) := Real.one_le_exp (by nlinarith)
    have h1_nn : 0 ≤ 1 + q e * (Real.exp (2 * η * a e) - 1) := by nlinarith
    have h1_le : 1 + q e * (Real.exp (2 * η * a e) - 1) ≤
        Real.exp (q e * (Real.exp (2 * η * a e) - 1)) := by
      linarith [Real.add_one_le_exp (q e * (Real.exp (2 * η * a e) - 1))]
    have hs_nn : 0 ≤ ∏ i ∈ s, (1 + q i * (Real.exp (2 * η * a i) - 1)) := by
      apply Finset.prod_nonneg
      intro i hi
      have hqi := hq i (Finset.mem_insert_of_mem hi)
      have hai := ha i (Finset.mem_insert_of_mem hi)
      have hexpi : 1 ≤ Real.exp (2 * η * a i) := Real.one_le_exp (by nlinarith)
      nlinarith
    have hih := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h1_le hih hs_nn (le_of_lt (Real.exp_pos _))

/-- Lemma 3.2(2) Cauchy–Schwarz exponential decoupling across two blocks:
if `T ω ≤ X ω + Y ω` pointwise with `η ≥ 0`, `∑ w ω * exp(2 η X ω) ≤ exp A`, and
`∑ w ω * exp(2 η Y ω) ≤ exp B`, then `∑ w ω * exp(η T ω) ≤ exp((A + B) / 2)`. -/
theorem cauchy_schwarz_exp_decoupling {Ω : Type*} (s : Finset Ω) (w T X Y : Ω → ℝ)
    {η A B : ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω) (hη : 0 ≤ η)
    (hT : ∀ ω ∈ s, T ω ≤ X ω + Y ω)
    (hX : ∑ ω ∈ s, w ω * Real.exp (2 * η * X ω) ≤ Real.exp A)
    (hY : ∑ ω ∈ s, w ω * Real.exp (2 * η * Y ω) ≤ Real.exp B) :
    ∑ ω ∈ s, w ω * Real.exp (η * T ω) ≤ Real.exp ((A + B) / 2) := by
  have hmono : ∑ ω ∈ s, w ω * Real.exp (η * T ω) ≤
      ∑ ω ∈ s, w ω * Real.exp (η * X ω) * Real.exp (η * Y ω) := by
    apply Finset.sum_le_sum
    intro ω hω
    have hle : η * T ω ≤ η * X ω + η * Y ω := by nlinarith [hT ω hω]
    have hexp : Real.exp (η * T ω) ≤ Real.exp (η * X ω) * Real.exp (η * Y ω) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hle
    have := mul_le_mul_of_nonneg_left hexp (hw ω hω)
    linarith
  have hcs := weighted_cauchy_schwarz s w
    (fun ω => Real.exp (η * X ω)) (fun ω => Real.exp (η * Y ω)) hw
  have hsqX : ∑ ω ∈ s, w ω * Real.exp (η * X ω) ^ 2 =
      ∑ ω ∈ s, w ω * Real.exp (2 * η * X ω) := by
    apply Finset.sum_congr rfl
    intro ω _
    rw [sq, ← Real.exp_add]
    congr 2; ring
  have hsqY : ∑ ω ∈ s, w ω * Real.exp (η * Y ω) ^ 2 =
      ∑ ω ∈ s, w ω * Real.exp (2 * η * Y ω) := by
    apply Finset.sum_congr rfl
    intro ω _
    rw [sq, ← Real.exp_add]
    congr 2; ring
  rw [hsqX, hsqY] at hcs
  have hXnn : 0 ≤ ∑ ω ∈ s, w ω * Real.exp (2 * η * X ω) :=
    Finset.sum_nonneg (fun ω hω => mul_nonneg (hw ω hω) (le_of_lt (Real.exp_pos _)))
  have hYnn : 0 ≤ ∑ ω ∈ s, w ω * Real.exp (2 * η * Y ω) :=
    Finset.sum_nonneg (fun ω hω => mul_nonneg (hw ω hω) (le_of_lt (Real.exp_pos _)))
  have hprod : (∑ ω ∈ s, w ω * Real.exp (η * X ω) * Real.exp (η * Y ω)) ^ 2 ≤
      Real.exp ((A + B) / 2) ^ 2 := by
    have hAB : Real.exp ((A + B) / 2) ^ 2 = Real.exp A * Real.exp B := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hAB]
    exact le_trans hcs (mul_le_mul hX hY hYnn (le_of_lt (Real.exp_pos A)))
  have hsum_nn : 0 ≤ ∑ ω ∈ s, w ω * Real.exp (η * X ω) * Real.exp (η * Y ω) :=
    Finset.sum_nonneg (fun ω hω => mul_nonneg (mul_nonneg (hw ω hω) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _)))
  have hsqrt : ∑ ω ∈ s, w ω * Real.exp (η * X ω) * Real.exp (η * Y ω) ≤
      Real.exp ((A + B) / 2) := by
    nlinarith [Real.exp_pos ((A + B) / 2)]
  exact le_trans hmono hsqrt

/-- Full Lemma 3.2(2) / eq. (3.3) product-factor decoupling bound: multiplying by the
omitted-block connectivity factor `exp(deficit * η_c)` combines with Cauchy–Schwarz decoupling
to yield `exp(deficit * η_c + (1/2) A + (1/2) B)`. -/
theorem connectivity_adjacency_decoupling_bound {Ω : Type*} (s : Finset Ω) (w T X Y : Ω → ℝ)
    {η A B : ℝ} {deficit : ℕ} (hw : ∀ ω ∈ s, 0 ≤ w ω) (hη : 0 ≤ η)
    (hT : ∀ ω ∈ s, T ω ≤ X ω + Y ω)
    (hX : ∑ ω ∈ s, w ω * Real.exp (2 * η * X ω) ≤ Real.exp A)
    (hY : ∑ ω ∈ s, w ω * Real.exp (2 * η * Y ω) ≤ Real.exp B) :
    Real.exp ((deficit : ℝ) * η) * (∑ ω ∈ s, w ω * Real.exp (η * T ω)) ≤
      Real.exp ((deficit : ℝ) * η + (1 / 2) * A + (1 / 2) * B) := by
  have hcs := cauchy_schwarz_exp_decoupling s w T X Y hw hη hT hX hY
  calc
    Real.exp ((deficit : ℝ) * η) * (∑ ω ∈ s, w ω * Real.exp (η * T ω))
        ≤ Real.exp ((deficit : ℝ) * η) * Real.exp ((A + B) / 2) :=
          mul_le_mul_of_nonneg_left hcs (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((deficit : ℝ) * η + (1 / 2) * A + (1 / 2) * B) := by
          rw [← Real.exp_add]; congr 1; ring

/-! ### Part B: Lemma 3.3(1) — Exact Pivotal-Edge Double-Counting Identity (Eq. (3.4)) -/

/-- Number of `k`-edge subsets of `E` satisfying property `P`. -/
def goodCount {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  ((E.powersetCard k).filter P).card

/-- Uniform probability `g(k) = P_{G(E, k)}(P)` on `k`-edge subgraphs of `E`. -/
noncomputable def propProb {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  (goodCount E P k : ℝ) / (E.card.choose k : ℝ)

/-- Pivotal edges of `G'` for property `P`: edges `u ∈ G'` whose removal destroys `P`. -/
def pivotalEdges {α : Type*} [DecidableEq α]
    (P : Finset α → Prop) [DecidablePred P] (G' : Finset α) : Finset α :=
  G'.filter (fun u => ¬ P (G'.erase u))

/-- Conditional expectation `E_{G(E, k+1)}[P_E(G') | E]` of the pivotal-edge count. -/
noncomputable def condExpPivotal {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  (∑ G' ∈ (E.powersetCard (k + 1)).filter P, ((pivotalEdges P G').card : ℝ)) /
    (goodCount E P (k + 1) : ℝ)

/-- Exact integer pivotal-edge double-counting identity over `Finset.powersetCard`:
for ANY finite edge set `E`, `k : ℕ`, and increasing property `P`,
`(k + 1) * goodCount E P (k + 1) = (|E| - k) * goodCount E P k + ∑_{G' ∈ P_{k+1}} |pivotalEdges P G'|`. -/
theorem pivotal_double_counting_nat {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P]
    (hmono : ∀ A B : Finset α, A ⊆ B → P A → P B) (k : ℕ) :
    (k + 1) * goodCount E P (k + 1) =
      (E.card - k) * goodCount E P k +
      ∑ G' ∈ (E.powersetCard (k + 1)).filter P, (pivotalEdges P G').card := by
  let S_k := (E.powersetCard k).filter P
  let S_k1 := (E.powersetCard (k + 1)).filter P
  -- Step 1: split each G' ∈ S_k1 into non-pivotal edges and pivotal edges
  have hsplit : (k + 1) * S_k1.card =
      (∑ G' ∈ S_k1, (G'.filter (fun u => P (G'.erase u))).card) +
      (∑ G' ∈ S_k1, (pivotalEdges P G').card) := by
    rw [← Finset.sum_add_distrib]
    have hcard : ∀ G' ∈ S_k1,
        (G'.filter (fun u => P (G'.erase u))).card + (pivotalEdges P G').card = k + 1 := by
      intro G' hG'
      have hk1 : G'.card = k + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hG').1).2
      unfold pivotalEdges
      rw [card_filter_add_card_filter_not', hk1]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 2: biject {(G, u) | G ∈ S_k, u ∈ E \ G} with {(G', u) | G' ∈ S_k1, u ∈ G', P (G'.erase u)}
  let L := S_k.sigma (fun G => E \ G)
  let R := S_k1.sigma (fun G' => G'.filter (fun u => P (G'.erase u)))
  have hL : L.card = (E.card - k) * S_k.card := by
    rw [Finset.card_sigma]
    have hrow : ∀ G ∈ S_k, (E \ G).card = E.card - k := by
      intro G hG
      have hmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hG).1
      rw [Finset.card_sdiff_of_subset hmem.1, hmem.2]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : R.card = ∑ G' ∈ S_k1, (G'.filter (fun u => P (G'.erase u))).card :=
    Finset.card_sigma _ _
  have hbij : L.card = R.card := by
    apply Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hG, hu⟩
      rcases Finset.mem_filter.mp hG with ⟨hGpow, hGP⟩
      rcases Finset.mem_powersetCard.mp hGpow with ⟨hGsub, hGcard⟩
      rcases Finset.mem_sdiff.mp hu with ⟨huE, huG⟩
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨huE, hGsub⟩
        · rw [Finset.card_insert_of_notMem huG, hGcard]
        · exact hmono p.1 (insert p.2 p.1) (Finset.subset_insert p.2 p.1) hGP
      · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self p.2 p.1, ?_⟩
        rw [Finset.erase_insert huG]
        exact hGP
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hu₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hu₂⟩
      have hu₁G : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp hu₁).2
      have hu₂G : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp hu₂).2
      have h2 : p₁.2 = p₂.2 := by
        simpa using congrArg Sigma.snd heq
      have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := by
        simpa using congrArg Sigma.fst heq
      have hG : p₁.1 = p₂.1 := by
        have := congrArg (fun s => s.erase p₁.2) h1
        rw [Finset.erase_insert hu₁G, h2, Finset.erase_insert hu₂G] at this
        exact this
      cases p₁; cases p₂
      simp only at hG h2
      subst hG; subst h2; rfl
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hG', hu⟩
      rcases Finset.mem_filter.mp hG' with ⟨hG'pow, _⟩
      rcases Finset.mem_powersetCard.mp hG'pow with ⟨hG'sub, hG'card⟩
      rcases Finset.mem_filter.mp hu with ⟨huG', hPerase⟩
      refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hPerase⟩
          · exact Finset.Subset.trans (Finset.erase_subset q.2 q.1) hG'sub
          · rw [Finset.card_erase_of_mem huG', hG'card]; omega
        · exact Finset.mem_sdiff.mpr ⟨hG'sub huG', Finset.notMem_erase q.2 q.1⟩
      · refine Sigma.ext ?_ (by simp)
        exact Finset.insert_erase huG'
  unfold goodCount
  change (k + 1) * S_k1.card = (E.card - k) * S_k.card + _
  rw [hsplit, ← hR, ← hbij, hL]

/-- Lemma 3.3(1), eq. (3.4): Exact Pivotal-Edge Double-Counting Identity.
For ANY finite edge set `E`, `0 ≤ k < |E|`, and increasing graph property `P` with
`goodCount E P (k + 1) > 0`,
`1 - g(k) / g(k + 1) = E_{G(E, k+1)}[P_E(G') | E] / (k + 1)`. -/
theorem pivotal_edge_double_counting {α : Type*} [DecidableEq α] (E : Finset α)
    (P : Finset α → Prop) [DecidablePred P]
    (hmono : ∀ A B : Finset α, A ⊆ B → P A → P B)
    {k : ℕ} (hk : k < E.card) (hpos : 0 < goodCount E P (k + 1)) :
    1 - propProb E P k / propProb E P (k + 1) =
      condExpPivotal E P k / ((k + 1 : ℕ) : ℝ) := by
  have hnat := pivotal_double_counting_nat E P hmono k
  have hreal : ((k + 1 : ℕ) : ℝ) * (goodCount E P (k + 1) : ℝ) =
      ((E.card - k : ℕ) : ℝ) * (goodCount E P k : ℝ) +
      ∑ G' ∈ (E.powersetCard (k + 1)).filter P, ((pivotalEdges P G').card : ℝ) := by
    exact_mod_cast hnat
  have hch_nat : E.card.choose (k + 1) * (k + 1) = E.card.choose k * (E.card - k) :=
    Nat.choose_succ_right_eq E.card k
  have hch : (E.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (E.card.choose k : ℝ) * ((E.card - k : ℕ) : ℝ) := by
    exact_mod_cast hch_nat
  have hck_pos : (0 : ℝ) < (E.card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have hck1_pos : (0 : ℝ) < (E.card.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hgc_pos : (0 : ℝ) < (goodCount E P (k + 1) : ℝ) := by
    exact_mod_cast hpos
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos k
  unfold propProb condExpPivotal
  have hck_ne : (E.card.choose k : ℝ) ≠ 0 := ne_of_gt hck_pos
  have hck1_ne : (E.card.choose (k + 1) : ℝ) ≠ 0 := ne_of_gt hck1_pos
  have hgc_ne : (goodCount E P (k + 1) : ℝ) ≠ 0 := ne_of_gt hgc_pos
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
  field_simp [hck_ne, hck1_ne, hgc_ne, hk1_ne]
  have h1 : (E.card.choose k : ℝ) *
      (((k + 1 : ℕ) : ℝ) * (goodCount E P (k + 1) : ℝ) -
        ((E.card - k : ℕ) : ℝ) * (goodCount E P k : ℝ)) =
      (E.card.choose k : ℝ) *
        ∑ G' ∈ (E.powersetCard (k + 1)).filter P, ((pivotalEdges P G').card : ℝ) := by
    congr 1; linarith
  nlinarith [hch, h1]

/-- Deterministic edge-count domination used in Lemma 3.3(3): for any graph `H` with
`k + s₀^2` edges and any edge block `E_e` of size `s₀^2`, the number of edges of `H`
outside `E_e` equals `k + s₀^2 - |H ∩ E_e|` and is deterministically at least `k`. -/
theorem edge_count_domination {α : Type*} [DecidableEq α]
    (H E_e : Finset α) {k s₀ : ℕ}
    (hH : H.card = k + s₀ ^ 2) (hEe : E_e.card = s₀ ^ 2) :
    (H \ E_e).card = k + s₀ ^ 2 - (H ∩ E_e).card ∧ k ≤ (H \ E_e).card := by
  have hsdiff : (H \ E_e).card + (H ∩ E_e).card = H.card := Finset.card_sdiff_add_card_inter H E_e
  have hinter_le : (H ∩ E_e).card ≤ s₀ ^ 2 := by
    calc (H ∩ E_e).card ≤ E_e.card := Finset.card_le_card Finset.inter_subset_right
      _ = s₀ ^ 2 := hEe
  omega

/-- Lemma 3.3(4), eq. (3.7): Universal tilted upper bound on any finite probability space. -/
theorem universal_tilted_upper_bound {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (E M : Ω → Prop) [DecidablePred E] [DecidablePred M]
    (hw : ∀ ω ∈ s, 0 ≤ w ω) (hM_pos : 0 < ∑ ω ∈ s.filter M, w ω) :
    (∑ ω ∈ s.filter (fun ω => E ω ∧ M ω), w ω) / (∑ ω ∈ s.filter M, w ω) ≤
      (∑ ω ∈ s.filter E, w ω) / (∑ ω ∈ s.filter M, w ω) := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, hω.2.1⟩
  · intro ω hω _
    exact hw ω (Finset.mem_filter.mp hω).1

/-! ### Part C: Lemma 3.4 — First-Moment Extension Principle -/

/-- Lemma 3.4 (First-Moment Extension Principle): on any finite probability space, if
`0 ≤ Z_good ≤ Z`, `Var(Z) / (E[Z])^2 ≤ ε₁`, and `E[Z - Z_good] ≤ ε₂ * E[Z]` with `E[Z] > 0`,
then `P(Z_good = 0) ≤ 4 ε₁ + 2 ε₂`. -/
theorem first_moment_extension_principle {Ω : Type*} (s : Finset Ω) (w Z Z_good : Ω → ℝ)
    {ε₁ ε₂ : ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (hZ_nn : ∀ ω ∈ s, 0 ≤ Z ω) (hZg_nn : ∀ ω ∈ s, 0 ≤ Z_good ω)
    (hZg_le : ∀ ω ∈ s, Z_good ω ≤ Z ω)
    (hEZ_pos : 0 < ∑ ω ∈ s, w ω * Z ω)
    (hvar : ∑ ω ∈ s, w ω * (Z ω - ∑ ω' ∈ s, w ω' * Z ω') ^ 2 ≤
      ε₁ * (∑ ω ∈ s, w ω * Z ω) ^ 2)
    (hbad : ∑ ω ∈ s, w ω * (Z ω - Z_good ω) ≤ ε₂ * (∑ ω ∈ s, w ω * Z ω)) :
    ∑ ω ∈ s.filter (fun ω => Z_good ω = 0), w ω ≤ 4 * ε₁ + 2 * ε₂ := by
  set μ : ℝ := ∑ ω ∈ s, w ω * Z ω
  let S_zero := s.filter (fun ω => Z_good ω = 0)
  let S_low := s.filter (fun ω => Z ω < (1 / 2) * μ)
  let S_bad := s.filter (fun ω => (1 / 2) * μ ≤ Z ω - Z_good ω)
  have hsub : S_zero ⊆ S_low ∪ S_bad := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨hωs, hzg0⟩
    by_cases hlt : Z ω < (1 / 2) * μ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hωs, hlt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hωs, ?_⟩)
      linarith
  have hunion : ∑ ω ∈ S_zero, w ω ≤ (∑ ω ∈ S_low, w ω) + (∑ ω ∈ S_bad, w ω) := by
    calc
      ∑ ω ∈ S_zero, w ω ≤ ∑ ω ∈ S_low ∪ S_bad, w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω hω _ => by
          rcases Finset.mem_union.mp hω with h | h <;> exact hw ω (Finset.mem_filter.mp h).1)
      _ ≤ (∑ ω ∈ S_low, w ω) + (∑ ω ∈ S_bad, w ω) := by
        have hiu := Finset.sum_union_inter (s₁ := S_low) (s₂ := S_bad) (f := w)
        have hinter_nn : 0 ≤ ∑ ω ∈ S_low ∩ S_bad, w ω :=
          Finset.sum_nonneg (fun ω hω => hw ω (Finset.mem_filter.mp (Finset.mem_inter.mp hω).1).1)
        linarith
  -- Chebyshev bound on S_low
  have hcheb : ∑ ω ∈ S_low, w ω ≤ 4 * ε₁ := by
    have h1 : ((1 / 4) * μ ^ 2) * ∑ ω ∈ S_low, w ω ≤
        ∑ ω ∈ S_low, w ω * (Z ω - μ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hωs, hlt⟩
      have hsq : (1 / 4) * μ ^ 2 ≤ (Z ω - μ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hsq (hw ω hωs)
      linarith
    have h2 : ∑ ω ∈ S_low, w ω * (Z ω - μ) ^ 2 ≤ ∑ ω ∈ s, w ω * (Z ω - μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        (fun ω hω _ => mul_nonneg (hw ω hω) (sq_nonneg _))
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hEZ_pos
    nlinarith
  -- Markov bound on S_bad
  have hmark : ∑ ω ∈ S_bad, w ω ≤ 2 * ε₂ := by
    have h1 : ((1 / 2) * μ) * ∑ ω ∈ S_bad, w ω ≤
        ∑ ω ∈ S_bad, w ω * (Z ω - Z_good ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hωs, hge⟩
      have := mul_le_mul_of_nonneg_left hge (hw ω hωs)
      linarith
    have h2 : ∑ ω ∈ S_bad, w ω * (Z ω - Z_good ω) ≤ ∑ ω ∈ s, w ω * (Z ω - Z_good ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        (fun ω hω _ => mul_nonneg (hw ω hω) (sub_nonneg.mpr (hZg_le ω hω)))
    have _ := hZ_nn
    have _ := hZg_nn
    nlinarith
  linarith

end HadwigerGnp
