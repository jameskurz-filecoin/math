module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
import ChiGnpUnified

/-!
# Unified Core Analytic, Probabilistic, and Combinatorial Engines for `χ(G(n, p))` and `χ(G(n, m))` — Palomar Solution

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Discharges all 36 declarations of `PalomarChallenge` directly from `ChiGnpUnified`
using pure explicit proof terms, zero tactic blocks, zero private-namespace references,
zero unproven placeholders, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarChiGnpUnified

open Finset
open scoped Classical

/-! ### Self-Contained Definitions Matching `PalomarChallenge` & `ChiGnpUnified` -/

def binomPMF (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (b.choose m : ℝ) * x ^ m * (1 - x) ^ (b - m)

def Q (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * (m : ℝ) - x ^ 2 * (b : ℝ)

noncomputable def hypergeomOverlapRatio (N m F₁ F₂ C : ℕ) : ℝ :=
  (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ)
    / ((((N - F₁).choose m : ℕ) : ℝ) * (((N - F₂).choose m : ℕ) : ℝ))

def rowSize {n k : ℕ} (σ : Fin n → Fin k) (i : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => σ v = i)).card

def colSize {n k : ℕ} (τ : Fin n → Fin k) (j : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => τ v = j)).card

def cellCount {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) (i j : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j)).card

def monoPairs {n k : ℕ} (σ : Fin n → Fin k) : ℕ :=
  ∑ i : Fin k, (rowSize σ i).choose 2

def overlapPairs {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j).choose 2

noncomputable def centeredX {n k : ℕ} (σ : Fin n → Fin k) (i : Fin k) : ℝ :=
  ((rowSize σ i : ℝ) - 1) - (2 * (monoPairs σ : ℝ)) / (n : ℝ)

noncomputable def centeredY {n k : ℕ} (τ : Fin n → Fin k) (j : Fin k) : ℝ :=
  ((colSize τ j : ℝ) - 1) - (2 * (monoPairs τ : ℝ)) / (n : ℝ)

noncomputable def Q0 {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    (cellCount σ τ π i j : ℝ) * centeredX σ i * centeredY τ j

def Switch {n k : ℕ} (σ τ : Fin n → Fin k) (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∃ u v : Fin n, π' = π * Equiv.swap u v ∧ overlapPairs σ τ π = overlapPairs σ τ π' + 1

noncomputable def E0 {n k : ℕ} (σ τ : Fin n → Fin k) (Q_max Δ_Q : ℝ) (m : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun π => overlapPairs σ τ π = m ∧ |Q0 σ τ π| ≤ Q_max - (m : ℝ) * Δ_Q)

noncomputable def forwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun π' => Switch σ τ π π')).card

noncomputable def backwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k)
    (π' : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun π => Switch σ τ π π')).card

noncomputable def profileWeight (ν p_tilde : ℝ) (a : ℕ) : ℝ :=
  (ν ^ a / (a.factorial : ℝ)) * Real.exp (-p_tilde * ((a : ℝ) * ((a : ℝ) - 1) / 2))

def finExpect {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P ω * f ω

noncomputable def finProb {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (B : Ω → Prop) : ℝ :=
  ∑ ω ∈ univ.filter B, P ω

def finCov {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  finExpect P (fun ω => (f ω - finExpect P f) * (g ω - finExpect P g))

def finVar {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  finCov P f f

noncomputable def equitableCount (n k s₀ r : ℕ) : ℝ :=
  (n.factorial : ℝ) /
    ((r.factorial : ℝ) * ((k - r).factorial : ℝ)
      * ((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ + 1).factorial : ℝ) ^ r))

noncomputable def plantedLaw {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ) (ω : Ω) : ℝ :=
  (Z ω / finExpect P Z) * P ω

noncomputable def tvDist {Ω : Type*} [Fintype Ω] (Q P : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |Q ω - P ω|

def IsProperColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (σ : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → σ u ≠ σ v

noncomputable def IsTameColoring {V : Type*} [Fintype V] {k : ℕ} (lo hi : ℕ)
    (σ : V → Fin k) : Prop :=
  ∀ i : Fin k, lo ≤ (univ.filter (fun v : V => σ v = i)).card ∧
    (univ.filter (fun v : V => σ v = i)).card ≤ hi

noncomputable def Z_tame {V : Type*} [Fintype V] (G : SimpleGraph V) (k lo hi : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ ∧ IsTameColoring lo hi σ)).card : ℝ)
    / (k.factorial : ℝ)

noncomputable def Z_surj {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ ∧ Function.Surjective σ)).card : ℝ)
    / (k.factorial : ℝ)

noncomputable def Z_all {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ)).card : ℝ)
    / (k.factorial : ℝ)

/-! ### Pillar 1: Exact Square-Completion & All 5 Krawtchouk–Walsh Cumulants (6 Theorems) -/

theorem doob_square_completion_exact (t γ' γ x : ℝ) (hx : x ≠ 1) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + γ' * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - γ * ((b : ℝ) * ((b : ℝ) - 1) / 2)
    = (t / (2 * (1 - x))) * Q b x m
      + (γ' - t * x / (1 - x)) * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - (γ - t * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.doob_square_completion_exact t γ' γ x hx b m

theorem binom_expect_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * Q b x m = 0 :=
  ChiGnpUnified.binom_expect_Q_eq_zero b x

theorem binom_var_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (Q b x m) ^ 2
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.binom_var_Q_exact b x

theorem binom_cov_Y_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * Q b x m = 0 :=
  ChiGnpUnified.binom_cov_Y_Q_eq_zero b x

theorem binom_cov_Ysq_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * Q b x m
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.binom_cov_Ysq_Q_exact b x

theorem binom_third_moment_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (Q b x m) ^ 3
      = 8 * x ^ 2 * (1 - x) ^ 2 *
          (6 * x * (1 - x) * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / 6)
            + (1 - 2 * x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)) :=
  ChiGnpUnified.binom_third_moment_Q_exact b x

/-! ### Pillar 2: Krawtchouk–Walsh Zero-`C(b, 3)` Higher Joint Cumulants (3 Theorems) -/

theorem binom_expect_Z3_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3 * Q b x m)
      - 3 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * Q b x m)
      - (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3)
          * (∑ m ∈ range (b + 1), binomPMF b x m * Q b x m)
      = 12 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.binom_expect_Z3_Q_exact b x

theorem binom_expect_Z4_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 * Q b x m)
      - 6 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * Q b x m)
      = x ^ 2 * (1 - x) ^ 2 * (28 - 144 * x * (1 - x)) * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.binom_expect_Z4_Q_exact b x

theorem binom_expect_Z_Q2_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * (Q b x m) ^ 2
      = 8 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) :=
  ChiGnpUnified.binom_expect_Z_Q2_exact b x

/-! ### Pillar 3: Global `Nat.choose` Log-Concavity & Hypergeometric Tangent Envelope (2 Theorems) -/

theorem hypergeom_choose_log_concave {N m F₁ F₂ C : ℕ}
    (hm1 : 1 ≤ m) (hmA : m < N - F₁ - F₂ + C) :
    (N - F₁ - F₂ + C - 1).choose m * (N - F₁ - F₂ + C + 1).choose m
        < ((N - F₁ - F₂ + C).choose m) ^ 2
    ∧ Real.log (((N - F₁ - F₂ + C + 1).choose m : ℕ) : ℝ)
        - 2 * Real.log (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ)
        + Real.log (((N - F₁ - F₂ + C - 1).choose m : ℕ) : ℝ) < 0 :=
  ChiGnpUnified.hypergeom_choose_log_concave hm1 hmA

theorem hypergeom_overlap_global_tangent_envelope {N m F₁ F₂ : ℕ}
    (hF : F₁ + F₂ ≤ N) (hm : m ≤ N - F₁ - F₂) (c₀ C : ℕ) :
    let θ := Real.log (((N - F₁ - F₂ + c₀ + 1 : ℕ) : ℝ)
      / ((N - F₁ - F₂ + c₀ + 1 - m : ℕ) : ℝ))
    Real.log (hypergeomOverlapRatio N m F₁ F₂ C)
      ≤ Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) + ((C : ℝ) - (c₀ : ℝ)) * θ
    ∧ hypergeomOverlapRatio N m F₁ F₂ C
      ≤ hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (((C : ℝ) - (c₀ : ℝ)) * θ) :=
  ChiGnpUnified.hypergeom_overlap_global_tangent_envelope hF hm c₀ C

/-! ### Pillar 4: `Equiv.Perm (Fin n)` Zero-Leak Switching & 1D Chebyshev Association (5 Theorems) -/

theorem centered_bilinear_identity {n k : ℕ} (hn : 0 < n)
    (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin k, ∑ j : Fin k,
        (cellCount σ τ π i j : ℝ) * ((rowSize σ i : ℝ) - 1) * ((colSize τ j : ℝ) - 1)
      = 4 * (monoPairs σ : ℝ) * (monoPairs τ : ℝ) / (n : ℝ) + Q0 σ τ π :=
  ChiGnpUnified.centered_bilinear_identity hn σ τ π

theorem sum_perm_Q0_eq_zero {n k : ℕ} (σ τ : Fin n → Fin k) :
    ∑ π : Equiv.Perm (Fin n), Q0 σ τ π = 0 :=
  ChiGnpUnified.sum_perm_Q0_eq_zero σ τ

theorem Q0_swap_diff_exact {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π
      = (centeredX σ (σ u) - centeredX σ (σ v))
          * (centeredY τ (τ (π v)) - centeredY τ (τ (π u))) :=
  ChiGnpUnified.Q0_swap_diff_exact σ τ π u v

theorem zero_leak_switching_double_count {n k : ℕ} (σ τ : Fin n → Fin k)
    (Q_max Δ_Q : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_Q) :
    ∑ π ∈ E0 σ τ Q_max Δ_Q m, forwardSwitchDeg σ τ π
      ≤ ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), backwardSwitchDeg σ τ π' :=
  ChiGnpUnified.zero_leak_switching_double_count σ τ Q_max Δ_Q hm hlip

theorem chebyshev_sum_antitone_monotone {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w Φ ψ : ι → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m)
    (hΦ : Antitone Φ)
    (hψ : Monotone ψ) :
    (∑ m ∈ s, w m * Φ m * ψ m) * (∑ m ∈ s, w m)
      ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * ψ m) :=
  ChiGnpUnified.chebyshev_sum_antitone_monotone s w Φ ψ hw hΦ hψ

/-! ### Pillar 5: Discrete Log-Concavity, Skewness-Free Tail, Complex Fourier & L² Budget (4 Theorems) -/

theorem discrete_log_concavity_profile {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1)))
      = p_tilde + Real.log (1 + 1 / (a : ℝ))
    ∧ p_tilde < -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1))) :=
  ChiGnpUnified.discrete_log_concavity_profile hν p_tilde ha

theorem skewness_free_gaussian_tail {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a₀ : ℕ) :
    (profileWeight ν p_tilde (a₀ + 1) ≤ profileWeight ν p_tilde a₀ →
      ∀ u : ℕ,
        profileWeight ν p_tilde (a₀ + u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)))
    ∧ ((1 ≤ a₀ → profileWeight ν p_tilde (a₀ - 1) ≤ profileWeight ν p_tilde a₀) →
      ∀ u : ℕ, u ≤ a₀ →
        profileWeight ν p_tilde (a₀ - u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1))) :=
  ChiGnpUnified.skewness_free_gaussian_tail hν p_tilde a₀

theorem unimodal_summation_by_parts_charfn (p : ℕ → ℝ) (N a₀ : ℕ) (ha₀ : a₀ ≤ N)
    (hnonneg : ∀ a ≤ N, 0 ≤ p a)
    (hinc : ∀ a < a₀, p a ≤ p (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < N → p (a + 1) ≤ p a)
    {θ : ℝ} (hθ_ne : θ ≠ 0) (hθ_le : |θ| ≤ Real.pi) :
    ‖∑ a ∈ range (N + 1), (p a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))‖
      ≤ p a₀ / |Real.sin (θ / 2)|
    ∧ p a₀ / |Real.sin (θ / 2)| ≤ Real.pi * p a₀ / |θ| :=
  ChiGnpUnified.unimodal_summation_by_parts_charfn p N a₀ ha₀ hnonneg hinc hdec hθ_ne hθ_le

theorem l2_budget_cluster_sum_bound {k : ℕ} (hk : 0 < k) (q s : ℝ) (b : Fin k → ℝ)
    (hsum : ∑ j : Fin k, (s - b j) = 0)
    (hcap : ∀ j : Fin k, |q * (s - b j)| ≤ 2) :
    (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q * (s - b j))
      ≤ 1 + (2 * q ^ 2 / (k : ℝ)) * ∑ j : Fin k, (s - b j) ^ 2 :=
  ChiGnpUnified.l2_budget_cluster_sum_bound hk q s b hsum hcap

/-! ### Pillar 6: Universal `c > 2` Breakdown, Harris–FKG Covariance & Multi-Giant Margin (4 Theorems) -/

theorem universal_second_moment_explosion_cauchy_schwarz {Ω : Type*} [Fintype Ω]
    (P Z : Ω → ℝ) (B : Ω → Prop) (η : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hEZ_pos : 0 < finExpect P Z)
    (hPB_pos : 0 < finProb P B)
    (hη_nonneg : 0 ≤ η)
    (hret : η * finExpect P Z ≤ ∑ ω ∈ univ.filter B, P ω * Z ω) :
    η ^ 2 / finProb P B
      ≤ finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 :=
  ChiGnpUnified.universal_second_moment_explosion_cauchy_schwarz P Z B η
    hP_nonneg hEZ_pos hPB_pos hη_nonneg hret

theorem single_shared_class_cauchy_schwarz_explosion {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P Z : Ω → ℝ) (E : ι → Ω → Prop) (Z_sub : ι → Ω → ℝ)
    (M₀ c₀ Z_all_mean : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hZsub_nonneg : ∀ i ω, 0 ≤ Z_sub i ω)
    (hM₀_pos : 0 < M₀)
    (hc₀_nonneg : 0 ≤ c₀)
    (hEZ_pos : 0 < finExpect P Z)
    (hEZ_le : finExpect P Z ≤ Z_all_mean)
    (hEI_pos : 0 < ∑ i : ι, finProb P (E i))
    (hS_le : ∀ ω, (∑ i : ι, if E i ω then Z_sub i ω else 0) ≤ M₀ * Z ω)
    (hES_ge : (c₀ / 2) * Z_all_mean
      ≤ finExpect P (fun ω => ∑ i : ι, if E i ω then Z_sub i ω else 0)) :
    c₀ ^ 2 / (4 * M₀ ^ 2 * ∑ i : ι, finProb P (E i))
      ≤ finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 :=
  ChiGnpUnified.single_shared_class_cauchy_schwarz_explosion P Z E Z_sub M₀ c₀ Z_all_mean
    hP_nonneg hZsub_nonneg hM₀_pos hc₀_nonneg hEZ_pos hEZ_le hEI_pos hS_le hES_ge

theorem harris_fkg_covariance_variance_lower_bound {Ω : Type*} [Fintype Ω]
    (P Z I : Ω → ℝ) (c₁ N_α : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hEZ_pos : 0 < finExpect P Z)
    (hVarI_pos : 0 < finVar P I)
    (hc₁_nonneg : 0 ≤ c₁)
    (hN_nonneg : 0 ≤ N_α)
    (hcov : c₁ * finExpect P Z * N_α ≤ finCov P Z I) :
    c₁ ^ 2 * N_α ^ 2 / finVar P I ≤ finVar P Z / (finExpect P Z) ^ 2 :=
  ChiGnpUnified.harris_fkg_covariance_variance_lower_bound P Z I c₁ N_α
    hP_nonneg hEZ_pos hVarI_pos hc₁_nonneg hN_nonneg hcov

theorem region_III_regime_G2_margin {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {q L s : ℝ} (hq : 0 < q) (hL : 0 < L) (hs : 0 ≤ s)
    (t : Fin r → ℝ) (ht_nonneg : ∀ i : Fin r, 0 ≤ t i)
    (hl2 : ∑ i : Fin r, (t i) ^ 2 ≤ 2 * (k : ℝ) / q)
    (hrk : 9 / L ≤ (r : ℝ) / (k : ℝ))
    (hqL : q * L ≤ 2) :
    (q * s / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) * s
    ∧ -(4385 / 10000 : ℝ) * (r : ℝ) * s + (q * s / 2) * ∑ i : Fin r, t i
        ≤ -(1 / 10 : ℝ) * (r : ℝ) * s :=
  ChiGnpUnified.region_III_regime_G2_margin hr hk hq hL hs t ht_nonneg hl2 hrk hqL

/-! ### Pillar 7: Zero-Stirling `STEP_eq`, Quiet Planting TV & Chebyshev LLN Sandwich (6 Theorems) -/

theorem zero_stirling_step_eq_ge_s0 (n : ℕ) {k s₀ r : ℕ} (hr_lo : s₀ ≤ r) (hr_hi : r < k) :
    equitableCount n (k + 1) s₀ (r - s₀) / equitableCount n k s₀ r
      = (r.factorial : ℝ) * ((k - r).factorial : ℝ) * ((s₀ + 1 : ℝ) ^ s₀)
          / (((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ) * (s₀.factorial : ℝ))
    ∧ ((s₀ + 1 : ℝ) ^ s₀) / ((k + 1 : ℝ) ^ (s₀ + 1))
        ≤ equitableCount n (k + 1) s₀ (r - s₀) / equitableCount n k s₀ r :=
  ChiGnpUnified.zero_stirling_step_eq_ge_s0 n hr_lo hr_hi

theorem zero_stirling_step_eq_lt_s0 (n : ℕ) {k s₀ r : ℕ}
    (hs₀ : 0 < s₀) (hr : r < s₀) (hsk : s₀ ≤ k) :
    let t := s₀ - 1 - r
    equitableCount n (k + 1) (s₀ - 1) (k - t) / equitableCount n k s₀ r
      = (r.factorial : ℝ) * ((k - r).factorial : ℝ)
          * ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))
          / (((k - t).factorial : ℝ) * ((t + 1).factorial : ℝ) * (s₀.factorial : ℝ))
    ∧ (1 / (s₀ : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1)
        ≤ equitableCount n (k + 1) (s₀ - 1) (k - t) / equitableCount n k s₀ r :=
  ChiGnpUnified.zero_stirling_step_eq_lt_s0 n hs₀ hr hsk

theorem quiet_planting_tv_le_half_sqrt_second_moment {Ω : Type*} [Fintype Ω]
    (P Z : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hEZ_pos : 0 < finExpect P Z) :
    tvDist (plantedLaw P Z) P
      ≤ (1 / 2 : ℝ) * Real.sqrt (finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1) :=
  ChiGnpUnified.quiet_planting_tv_le_half_sqrt_second_moment P Z hP_nonneg hP_sum hEZ_pos

theorem pointwise_coloring_sandwich {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k lo hi : ℕ} (hlo : 1 ≤ lo) :
    Z_tame G k lo hi ≤ Z_surj G k ∧ Z_surj G k ≤ Z_all G k :=
  ChiGnpUnified.pointwise_coloring_sandwich G hlo

theorem chebyshev_ratio_lln {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ) {ε : ℝ}
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hEZ_pos : 0 < finExpect P Z)
    (hε : 0 < ε) :
    finProb P (fun ω => ε ≤ |Z ω / finExpect P Z - 1|)
      ≤ (1 / ε ^ 2) * (finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1) :=
  ChiGnpUnified.chebyshev_ratio_lln P Z hP_nonneg hP_sum hEZ_pos hε

theorem sandwich_lln_transfer {Ω : Type*} [Fintype Ω]
    (P Z_t Z_m Z_a : Ω → ℝ) {δ ε : ℝ}
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hZt_nonneg : ∀ ω, 0 ≤ Z_t ω)
    (hZt_le_Zm : ∀ ω, Z_t ω ≤ Z_m ω)
    (hZm_le_Za : ∀ ω, Z_m ω ≤ Z_a ω)
    (hEZt_pos : 0 < finExpect P Z_t)
    (hδ_nonneg : 0 ≤ δ)
    (hrem : finExpect P (fun ω => Z_a ω - Z_t ω) ≤ δ * finExpect P Z_t)
    (hε : 0 < ε) :
    finProb P (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|)
      ≤ (9 / ε ^ 2) * (finExpect P (fun ω => Z_t ω ^ 2) / (finExpect P Z_t) ^ 2 - 1)
        + (3 / ε) * δ :=
  ChiGnpUnified.sandwich_lln_transfer P Z_t Z_m Z_a
    hP_nonneg hP_sum hZt_nonneg hZt_le_Zm hZm_le_Za hEZt_pos hδ_nonneg hrem hε

/-! ### Pillar 8: Stirling-Free `Nat.factorial` Discrete `g`-Inequality & `N_{0.25}` Landscape (6 Theorems) -/

theorem multinomial_factorial_entropy_bound {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    ((∑ j ∈ s, m j).factorial : ℝ) * ∏ j ∈ s, ((m j : ℝ) ^ (m j))
      ≤ (∏ j ∈ s, ((m j).factorial : ℝ)) * ((∑ j ∈ s, m j : ℕ) : ℝ) ^ (∑ j ∈ s, m j) :=
  ChiGnpUnified.multinomial_factorial_entropy_bound s m

theorem discrete_factorial_g_inequality {a m : ℕ} (hm0 : 0 < m) (hma : m < a) :
    let α : ℝ := (m : ℝ) / (a : ℝ)
    Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ -(a : ℝ) * (α * Real.log α + (1 - α) * Real.log (1 - α))
    ∧ Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ ((a - m : ℕ) : ℝ) * (1 - Real.log (1 - α)) :=
  ChiGnpUnified.discrete_factorial_g_inequality hm0 hma

theorem alpha_G_secant_decoupling {α : ℝ} (h0 : 0 ≤ α) (h34 : α ≤ 3 / 4) :
    1 - Real.log (1 - α) ≤ 1 - Real.log (1 / 4 : ℝ)
    ∧ 1 - Real.log (1 / 4 : ℝ) < 2387 / 1000
    ∧ (1 - α) * Real.log (1 - α)
        ≤ ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ)) * α
    ∧ (1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ) < -(462 / 1000 : ℝ)
    ∧ (1 - α) * Real.log (1 - α) ≤ -(462 / 1000 : ℝ) * α :=
  ChiGnpUnified.alpha_G_secant_decoupling h0 h34

theorem optimal_matching_three_m_le_row_plus_col {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j)
    (hswap : ∀ i j : Fin k, M i j + M j i ≤ M i i + M j j)
    {i j : Fin k} (hij : i ≠ j) :
    3 * M i j + M j i ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j)
    ∧ 3 * M i j ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j) :=
  ChiGnpUnified.optimal_matching_three_m_le_row_plus_col M hM_nn hswap hij

theorem subregion_IIA_coupled_bound {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j)
    {s : ℝ}
    (ha_ge : ∀ i : Fin k, s ≤ ∑ j : Fin k, M i j)
    (hb_ge : ∀ j : Fin k, s ≤ ∑ i : Fin k, M i j)
    (he_le : ∀ i : Fin k, (∑ j ∈ univ.erase i, M i j) ≤ (1 / 4 : ℝ) * s)
    (hf_le : ∀ j : Fin k, (∑ i ∈ univ.erase j, M i j) ≤ s) :
    let a : Fin k → ℝ := fun i => ∑ j : Fin k, M i j
    let b : Fin k → ℝ := fun j => ∑ i : Fin k, M i j
    let d : Fin k → ℝ := fun i => M i i
    let e : Fin k → ℝ := fun i => ∑ j ∈ univ.erase i, M i j
    let f : Fin k → ℝ := fun j => ∑ i ∈ univ.erase j, M i j
    let Δ₂ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin k, (a i ^ 2 - ∑ j : Fin k, M i j ^ 2)
                + (1 / 2 : ℝ) * ∑ j : Fin k, (b j ^ 2 - ∑ i : Fin k, M i j ^ 2)
    Δ₂ = (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * (d i + d j))
          + (1 / 2 : ℝ) * ∑ i : Fin k, e i ^ 2
          + (1 / 2 : ℝ) * ∑ j : Fin k, f j ^ 2
          - ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j ^ 2
    ∧ ∑ i : Fin k, ∑ j ∈ univ.erase i,
          M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) ≤ Δ₂
    ∧ s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j) - Δ₂
        ≤ -(1 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j) :=
  ChiGnpUnified.subregion_IIA_coupled_bound M hM_nn ha_ge hb_ge he_le hf_le

theorem subregion_IIB_N025_margin {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j)
    (hswap : ∀ i j : Fin k, M i j + M j i ≤ M i i + M j j)
    {s : ℝ} (hs : 0 < s)
    (ha_le : ∀ i : Fin k, ∑ r : Fin k, M i r ≤ s)
    (j : Fin k) (hb_eq : ∑ c : Fin k, M c j = s) :
    let α : ℝ := M j j / s
    (∀ i : Fin k, i ≠ j → M i j / s ≤ 2 / 3)
    ∧ (1 / 4 ≤ α → α ≤ 3 / 4 →
        (3 / 8 : ℝ) ≤ 1 - ∑ i : Fin k, (M i j / s) ^ 2)
    ∧ (0 ≤ α → α ≤ 1 / 4 →
        (4 / 9 : ℝ) ≤ 1 - ∑ i : Fin k, (M i j / s) ^ 2) :=
  ChiGnpUnified.subregion_IIB_N025_margin M hM_nn hswap hs ha_le j hb_eq

end PalomarChiGnpUnified

end
