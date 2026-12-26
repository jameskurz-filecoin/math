module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import ChiGnpUnified.DoobCumulants

/-!
# Exact Zero-`C(b, 3)` Joint Cumulants, Discrete Factorial `g`-Inequality, and `N_{0.25}` Landscape Margins

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4 proofs of three core pillars of the unified chromatic-number analysis:

1. **Pillar 2 (Krawtchouk–Walsh Exact Zero-`C(b, 3)` Higher Joint Cumulants over `Finset.range (b + 1)`):**
   Using `binom_falling_moment` from `DoobCumulants`, proves identically for all `b : ℕ` and `x : ℝ`:
   - `binom_expect_Z3_Q_exact`:
     `E[Z^3 Q] - 3 E[Z^2] E[Z Q] - E[Z^3] E[Q] = 12 x^2 (1 - x)^2 (1 - 2 x) * C(b, 2)` (zero `C(b, 3)`).
   - `binom_expect_Z4_Q_exact`:
     `E[Z^4 Q] - 6 E[Z^2] E[Z^2 Q] = x^2 (1 - x)^2 (28 - 144 x (1 - x)) * C(b, 2)` (zero `C(b, 3)`).
   - `binom_expect_Z_Q2_exact`:
     `E[Z Q^2] = 8 x^2 (1 - x)^2 (1 - 2 x) * C(b, 2)` (zero `C(b, 3)`).
2. **Pillar 6 (Exact `Nat.factorial` Discrete `g`-Inequality & `α_G < 0.75` Secant Decoupling):**
   - `choose_mul_pow_le_pow`, `factorial_lower_stirling_free`, `multinomial_factorial_entropy_bound`,
     and `discrete_factorial_g_inequality`: exact Stirling-free binomial/multinomial entropy and
     `1 - ln(1 - α)` bounds directly from `Nat.factorial`.
   - `alpha_G_secant_decoupling` & `discrete_factorial_alpha_G_bound`: exact convexity/secant
     bounds for `0 ≤ α ≤ 0.75`, proving `1 - ln 0.25 < 2.387`, `(0.25 * ln 0.25) / 0.75 < -0.462`,
     and `(1 - α) * ln(1 - α) ≤ -0.462 * α`.
3. **Pillar 7 (Optimal-Matching Bound `3 m_{ij} ≤ a_i + b_j` & `N_{0.25}` Subregion II-A/II-B Margins):**
   - `optimal_matching_three_m_le_row_plus_col`: for any non-negative matrix `M` satisfying the
     2-swap optimality condition `M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}`, proves `3 M_{ij} + M_{ji} ≤ a_i + b_j`
     and `3 M_{ij} ≤ a_i + b_j` for all `i ≠ j`.
   - `subregion_IIA_coupled_bound`: exact symmetrized pair-deficit identity and coupled lower bound
     with strict `-1/8` per-mover margin in `N_{0.25}` Subregion II-A.
   - `bounded_sum_sq_le_extremal` & `subregion_IIB_N025_margin`: tightened `N_{0.25}` `I₂` margin
     (`≥ 3/8`) and `I₃*` margin (`≥ 4/9 > 0.4385`) derived directly from 2-swap optimal matching.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset
open scoped Classical

/-! ### Pillar 2 (Krawtchouk–Walsh): Exact Zero-`C(b, 3)` Higher Joint Cumulants of `(Z, Q)` under `Bin(b, x)` -/

private lemma fallR_1 (z : ℝ) : fallingReal z 1 = z := by simp [fallingReal]
private lemma fallR_2 (z : ℝ) : fallingReal z 2 = z * (z - 1) := by simp [fallingReal]
private lemma fallR_3 (z : ℝ) : fallingReal z 3 = z * (z - 1) * (z - 2) := by
  simp [fallingReal]; ring
private lemma fallR_4 (z : ℝ) : fallingReal z 4 = z * (z - 1) * (z - 2) * (z - 3) := by
  simp [fallingReal]; ring
private lemma fallR_5 (z : ℝ) :
    fallingReal z 5 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) := by
  simp [fallingReal]; ring
private lemma fallR_6 (z : ℝ) :
    fallingReal z 6 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) := by
  simp [fallingReal]; ring

private lemma m5_pow_1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = (b : ℝ) * x := by
  have h := binom_falling_moment 1 b x
  simp only [fallR_1, pow_one] at h
  exact h

private lemma m5_pow_2 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 2
      = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x := by
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallR_2, fallR_1, pow_one] at h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 2
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, h2, h1]

private lemma m5_pow_3 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 3
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallR_3, fallR_2, fallR_1, pow_one] at h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 3
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))
          + 3 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h2, h1]

private lemma m5_pow_4 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 4
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2)
        + (b : ℝ) * x := by
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallR_4, fallR_3, fallR_2, fallR_1, pow_one] at h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 4
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
          + 6 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 7 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1]

private lemma m5_pow_5 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 5
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5
        + 10 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 25 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2)
        + (b : ℝ) * x := by
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallR_5, fallR_4, fallR_3, fallR_2, fallR_1, pow_one] at h5 h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 5
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4))
          + 10 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)))
          + 25 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h5, h4, h3, h2, h1]

private lemma m5_pow_6 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5)
        + 65 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 90 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 31 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2)
        + (b : ℝ) * x := by
  have h6 := binom_falling_moment 6 b x
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallR_6, fallR_5, fallR_4, fallR_3, fallR_2, fallR_1, pow_one] at h6 h5 h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 6
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) * ((m : ℝ) - 5))
          + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4)))
          + 65 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)))
          + 90 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 31 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h6, h5, h4, h3, h2, h1]

private lemma binom_var_Z_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
      = (b : ℝ) * x * (1 - x) := by
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 2
          + (-2 * x * (b : ℝ)) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2) * binomPMF b x m := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    m5_pow_2, m5_pow_1, binomPMF_sum_eq_one]
  ring

/-- **Theorem 19a (Miracle 5, Exact Zero-`C(b, 3)` Fourth-Order Joint Cumulant `κ(Z³, Q)`):**
For every `b : ℕ` and `x : ℝ`, letting `Z = m - x * b`,
`E[Z³ Q] - 3 E[Z²] E[Z Q] - E[Z³] E[Q] = 12 * x² * (1 - x)² * (1 - 2 x) * C(b, 2)`
with identically zero `C(b, 3)` term. -/
theorem binom_expect_Z3_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3 * Q b x m)
      - 3 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * Q b x m)
      - (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3)
          * (∑ m ∈ range (b + 1), binomPMF b x m * Q b x m)
      = 12 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  rw [binom_cov_Y_Q_eq_zero, binom_expect_Q_eq_zero, mul_zero, mul_zero, sub_zero, sub_zero]
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3 * Q b x m
        = binomPMF b x m * (m : ℝ) ^ 5
          + (c1 + 3 * u) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c0 + 3 * u * c1 + 3 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (3 * u * c0 + 3 * u ^ 2 * c1 + u ^ 3) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (3 * u ^ 2 * c0 + u ^ 3 * c1) * (binomPMF b x m * (m : ℝ))
          + (u ^ 3 * c0) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    m5_pow_5, m5_pow_4, m5_pow_3, m5_pow_2, m5_pow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]
  ring

/-- **Theorem 19b (Miracle 5, Exact Zero-`C(b, 3)` Fifth-Order Joint Cumulant `κ(Z⁴, Q)`):**
For every `b : ℕ` and `x : ℝ`, letting `Z = m - x * b`,
`E[Z⁴ Q] - 6 E[Z²] E[Z² Q] = x² * (1 - x)² * (28 - 144 x (1 - x)) * C(b, 2)`
with exact cancellation of the `b³` / `C(b, 3)` term. -/
theorem binom_expect_Z4_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 * Q b x m)
      - 6 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * Q b x m)
      = x ^ 2 * (1 - x) ^ 2 * (28 - 144 * x * (1 - x)) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  rw [binom_var_Z_exact, binom_cov_Ysq_Q_exact]
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 * Q b x m
        = binomPMF b x m * (m : ℝ) ^ 6
          + (c1 + 4 * u) * (binomPMF b x m * (m : ℝ) ^ 5)
          + (c0 + 4 * u * c1 + 6 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (4 * u * c0 + 6 * u ^ 2 * c1 + 4 * u ^ 3) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (6 * u ^ 2 * c0 + 4 * u ^ 3 * c1 + u ^ 4) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (4 * u ^ 3 * c0 + u ^ 4 * c1) * (binomPMF b x m * (m : ℝ))
          + (u ^ 4 * c0) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    m5_pow_6, m5_pow_5, m5_pow_4, m5_pow_3, m5_pow_2, m5_pow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]
  ring

/-- **Theorem 19c (Miracle 5, Exact Zero-`C(b, 3)` Mixed Third Cumulant `E[Z Q²]`):**
For every `b : ℕ` and `x : ℝ`, letting `Z = m - x * b`,
`E[Z Q²] = 8 * x² * (1 - x)² * (1 - 2 x) * C(b, 2)` with identically zero `C(b, 3)` term. -/
theorem binom_expect_Z_Q2_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * (Q b x m) ^ 2
      = 8 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * (Q b x m) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 5
          + (2 * c1 + u) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c1 ^ 2 + 2 * c0 + 2 * u * c1) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (2 * c1 * c0 + u * c1 ^ 2 + 2 * u * c0) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (c0 ^ 2 + 2 * u * c1 * c0) * (binomPMF b x m * (m : ℝ))
          + (u * c0 ^ 2) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    m5_pow_5, m5_pow_4, m5_pow_3, m5_pow_2, m5_pow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]
  ring

/-! ### Pillar 6: Exact `Nat.factorial` Discrete `g`-Inequality & `α_G < 0.75` Secant Decoupling -/

/-- Exact zero-Stirling binomial entropy inequality in `ℕ`:
`C(a, m) * m^m * (a - m)^(a - m) ≤ a^a` for all `m ≤ a`. -/
theorem choose_mul_pow_le_pow {a m : ℕ} (hm : m ≤ a) :
    a.choose m * m ^ m * (a - m) ^ (a - m) ≤ a ^ a := by
  have hbin : (m + (a - m)) ^ a
      = ∑ j ∈ range (a + 1), m ^ j * (a - m) ^ (a - j) * a.choose j :=
    add_pow m (a - m) a
  have hsum_eq : m + (a - m) = a := Nat.add_sub_of_le hm
  rw [hsum_eq] at hbin
  have hmem : m ∈ range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hsingle := Finset.single_le_sum (f := fun j => m ^ j * (a - m) ^ (a - j) * a.choose j)
    (fun _ _ => Nat.zero_le _) hmem
  rw [← hbin] at hsingle
  linarith

/-- Exact Stirling-free factorial lower bound `(m / e)^m ≤ m!` for every `m : ℕ`. -/
theorem factorial_lower_stirling_free (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hsum : ∑ j ∈ range (m + 1), (m : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hmem : m ∈ range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    le_trans (Finset.single_le_sum (f := fun j => (m : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg m) j) (Nat.cast_nonneg _)) hmem) hsum
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_natCast_mul, mul_one]
  rw [hexp_pow] at hterm
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ m := pow_pos (Real.exp_pos 1) m
  rw [div_pow, div_le_iff₀ hexp_pos]
  have hmul := (div_le_iff₀ hfac_pos).mp hterm
  linarith

/-- **Theorem 20a (Exact Multinomial `Nat.factorial` Entropy Inequality):**
For any finite partition `∑ j ∈ s, m j = a` (`a > 0`),
`(a! / ∏_{j ∈ s} (m j)!) * ∏_{j ∈ s} (m j / a)^(m j) ≤ 1`. -/
theorem multinomial_factorial_entropy_bound {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    ((∑ j ∈ s, m j).factorial : ℝ) * ∏ j ∈ s, ((m j : ℝ) ^ (m j))
      ≤ (∏ j ∈ s, ((m j).factorial : ℝ)) * ((∑ j ∈ s, m j : ℕ) : ℝ) ^ (∑ j ∈ s, m j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    set a' : ℕ := ∑ j ∈ s, m j
    have hsum : ∑ j ∈ insert i s, m j = m i + a' := Finset.sum_insert hi
    rw [hsum, Finset.prod_insert hi, Finset.prod_insert hi]
    have hch : (m i + a').choose (m i) * (m i) ^ (m i) * a' ^ a' ≤ (m i + a') ^ (m i + a') := by
      have h := choose_mul_pow_le_pow (a := m i + a') (m := m i) (Nat.le_add_right _ _)
      rwa [Nat.add_sub_cancel_left] at h
    have hchR : (((m i + a').choose (m i) : ℕ) : ℝ)
        * ((m i : ℝ) ^ (m i)) * ((a' : ℝ) ^ a') ≤ ((m i + a' : ℕ) : ℝ) ^ (m i + a') := by
      exact_mod_cast hch
    have hfac_id : ((m i + a').factorial : ℝ)
        = (((m i + a').choose (m i) : ℕ) : ℝ) * ((m i).factorial : ℝ) * (a'.factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m i) a')
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat.symm
    have hprod_nn : 0 ≤ ((m i).factorial : ℝ) * (∏ j ∈ s, ((m j).factorial : ℝ)) := by
      positivity
    calc
      ((m i + a').factorial : ℝ) * ((m i : ℝ) ^ (m i) * ∏ j ∈ s, (m j : ℝ) ^ (m j))
          = (((m i + a').choose (m i) : ℕ) : ℝ) * ((m i).factorial : ℝ) * ((m i : ℝ) ^ (m i))
              * ((a'.factorial : ℝ) * ∏ j ∈ s, (m j : ℝ) ^ (m j)) := by
            rw [hfac_id]; ring
      _ ≤ (((m i + a').choose (m i) : ℕ) : ℝ) * ((m i).factorial : ℝ) * ((m i : ℝ) ^ (m i))
              * ((∏ j ∈ s, ((m j).factorial : ℝ)) * ((a' : ℝ) ^ a')) := by
            refine mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (((m i).factorial : ℝ) * ∏ j ∈ s, ((m j).factorial : ℝ))
              * ((((m i + a').choose (m i) : ℕ) : ℝ) * ((m i : ℝ) ^ (m i)) * ((a' : ℝ) ^ a')) := by
            ring
      _ ≤ (((m i).factorial : ℝ) * ∏ j ∈ s, ((m j).factorial : ℝ))
              * ((m i + a' : ℕ) : ℝ) ^ (m i + a') := by
            exact mul_le_mul_of_nonneg_left hchR hprod_nn

/-- **Theorem 20b (Exact `Nat.factorial` Discrete `g`-Inequality):**
For all integers `0 < m < a`, setting `α := (m : ℝ) / (a : ℝ)`:
1. Exact binary entropy upper bound:
   `ln(a! / (m! * (a - m)!)) ≤ -a * (α * ln α + (1 - α) * ln(1 - α))`, and
2. Exact Stirling-free `1 - ln(1 - α)` upper bound:
   `ln(a! / (m! * (a - m)!)) ≤ (a - m) * (1 - ln(1 - α))`. -/
theorem discrete_factorial_g_inequality {a m : ℕ} (hm0 : 0 < m) (hma : m < a) :
    let α : ℝ := (m : ℝ) / (a : ℝ)
    Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ -(a : ℝ) * (α * Real.log α + (1 - α) * Real.log (1 - α))
    ∧ Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ ((a - m : ℕ) : ℝ) * (1 - Real.log (1 - α)) := by
  intro α
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_trans hm0 hma
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have ham_pos : (0 : ℝ) < ((a - m : ℕ) : ℝ) := by
    have : 0 < a - m := Nat.sub_pos_of_lt hma
    exact_mod_cast this
  have hα_pos : 0 < α := div_pos hm_pos ha_pos
  have h1mα : 1 - α = ((a - m : ℕ) : ℝ) / (a : ℝ) := by
    dsimp only [α]
    rw [Nat.cast_sub (Nat.le_of_lt hma)]
    field_simp [ne_of_gt ha_pos]
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; exact div_pos ham_pos ha_pos
  have hfac_eq : (a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ))
      = (a.choose m : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hma)
    have hR : (a.choose m : ℝ) * (m.factorial : ℝ) * ((a - m).factorial : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (m.factorial : ℝ) * ((a - m).factorial : ℝ) := by positivity
    rw [div_eq_iff (ne_of_gt hden_pos)]
    linarith
  have hch_pos : (0 : ℝ) < (a.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hma)
  rw [hfac_eq]
  refine ⟨?_, ?_⟩
  · have hnat := choose_mul_pow_le_pow (Nat.le_of_lt hma)
    have hR : (a.choose m : ℝ) * ((m : ℝ) ^ m * ((a - m : ℕ) : ℝ) ^ (a - m)) ≤ (a : ℝ) ^ a := by
      have : (a.choose m : ℝ) * (m : ℝ) ^ m * ((a - m : ℕ) : ℝ) ^ (a - m) ≤ (a : ℝ) ^ a := by
        exact_mod_cast hnat
      linarith
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (ne_of_gt hch_pos) (by positivity),
        Real.log_mul (ne_of_gt (pow_pos hm_pos m)) (ne_of_gt (pow_pos ham_pos (a - m))),
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hlogα : Real.log α = Real.log (m : ℝ) - Real.log (a : ℝ) :=
      Real.log_div (ne_of_gt hm_pos) (ne_of_gt ha_pos)
    have hlog1mα : Real.log (1 - α) = Real.log ((a - m : ℕ) : ℝ) - Real.log (a : ℝ) := by
      rw [h1mα, Real.log_div (ne_of_gt ham_pos) (ne_of_gt ha_pos)]
    have hcast_am : ((a - m : ℕ) : ℝ) = (a : ℝ) - (m : ℝ) := Nat.cast_sub (Nat.le_of_lt hma)
    have hrhs : -(a : ℝ) * (α * Real.log α + (1 - α) * Real.log (1 - α))
        = (a : ℝ) * Real.log (a : ℝ)
          - (m : ℝ) * Real.log (m : ℝ) - ((a - m : ℕ) : ℝ) * Real.log ((a - m : ℕ) : ℝ) := by
      rw [hlogα, hlog1mα, h1mα]
      dsimp only [α]
      field_simp [ne_of_gt ha_pos]
      rw [hcast_am]
      ring
    linarith
  · -- Prove `C(a, m) ≤ (e * a / (a - m))^(a - m)` via `C(a, m) * (a - m)! ≤ a^(a - m)`
    have hchoose_fac_le_pow : ∀ (n r : ℕ), n.choose r * r.factorial ≤ n ^ r := by
      intro n r
      induction r generalizing n with
      | zero => simp
      | succ r ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [Nat.factorial_succ, pow_succ]
          have habs := Nat.add_one_mul_choose_eq n r
          have h1 : (n + 1).choose (r + 1) * ((r + 1) * r.factorial)
              = (n + 1) * (n.choose r * r.factorial) := by
            calc (n + 1).choose (r + 1) * ((r + 1) * r.factorial)
                = ((n + 1).choose (r + 1) * (r + 1)) * r.factorial := by ring
              _ = ((n + 1) * n.choose r) * r.factorial := by rw [← habs]
              _ = (n + 1) * (n.choose r * r.factorial) := by ring
          rw [h1]
          have hpow : n ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ n) r
          calc (n + 1) * (n.choose r * r.factorial)
              ≤ (n + 1) * n ^ r := Nat.mul_le_mul_left _ (ih n)
            _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul_left _ hpow
            _ = (n + 1) ^ r * (n + 1) := by ring
    have hfall : a.choose m * (a - m).factorial ≤ a ^ (a - m) := by
      have hsym : a.choose m = a.choose (a - m) := (Nat.choose_symm (Nat.le_of_lt hma)).symm
      rw [hsym]
      exact hchoose_fac_le_pow a (a - m)
    have hfallR : (a.choose m : ℝ) * ((a - m).factorial : ℝ) ≤ (a : ℝ) ^ (a - m) := by
      exact_mod_cast hfall
    have hst := factorial_lower_stirling_free (a - m)
    have hbound : (a.choose m : ℝ) * (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m)
        ≤ (a : ℝ) ^ (a - m) :=
      le_trans (mul_le_mul_of_nonneg_left hst hch_pos.le) hfallR
    have hdiv_pos : (0 : ℝ) < (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m) := by positivity
    have hch_le : (a.choose m : ℝ) ≤ (Real.exp 1 / (1 - α)) ^ (a - m) := by
      rw [h1mα]
      have heq : (Real.exp 1 / (((a - m : ℕ) : ℝ) / (a : ℝ))) ^ (a - m)
          = (a : ℝ) ^ (a - m) / (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m) := by
        rw [← div_pow]
        congr 1
        field_simp [ne_of_gt ha_pos, ne_of_gt ham_pos, ne_of_gt (Real.exp_pos 1)]
      rw [heq, le_div_iff₀ hdiv_pos]
      exact hbound
    have hlog := Real.log_le_log hch_pos hch_le
    rw [Real.log_pow, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt h1mα_pos),
        Real.log_exp] at hlog
    exact hlog

/-- **Theorem 20c (`α_G ≤ 0.75` Convexity & Secant Decoupling Bounds):**
For every `α : ℝ` with `0 ≤ α ≤ 3 / 4`:
1. `1 - ln(1 - α) ≤ 1 - ln(1 / 4) < 2.387`,
2. `(1 - α) * ln(1 - α) ≤ ((0.25 * ln 0.25) / 0.75) * α`,
3. `(0.25 * ln 0.25) / 0.75 < -0.462`, and hence `(1 - α) * ln(1 - α) ≤ -0.462 * α`. -/
theorem alpha_G_secant_decoupling {α : ℝ} (h0 : 0 ≤ α) (h34 : α ≤ 3 / 4) :
    1 - Real.log (1 - α) ≤ 1 - Real.log (1 / 4 : ℝ)
    ∧ 1 - Real.log (1 / 4 : ℝ) < 2387 / 1000
    ∧ (1 - α) * Real.log (1 - α)
        ≤ ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ)) * α
    ∧ (1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ) < -(462 / 1000 : ℝ)
    ∧ (1 - α) * Real.log (1 - α) ≤ -(462 / 1000 : ℝ) * α := by
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    rw [h4, Real.log_zpow]
    push_cast
    ring
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpart1 : 1 - Real.log (1 - α) ≤ 1 - Real.log (1 / 4 : ℝ) := by
    have hlog_le : Real.log (1 / 4 : ℝ) ≤ Real.log (1 - α) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hpart2 : 1 - Real.log (1 / 4 : ℝ) < 2387 / 1000 := by
    rw [hlog_quarter]
    linarith
  have hpart3 : (1 - α) * Real.log (1 - α)
      ≤ ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ)) * α := by
    have hconv := Real.convexOn_mul_log.2
      (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
      (show (1 / 4 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 1 - (4 / 3 : ℝ) * α by linarith)
      (show (0 : ℝ) ≤ (4 / 3 : ℝ) * α by linarith)
      (by ring : (1 - (4 / 3 : ℝ) * α) + (4 / 3 : ℝ) * α = 1)
    have hpt : (1 - (4 / 3 : ℝ) * α) • (1 : ℝ) + ((4 / 3 : ℝ) * α) • (1 / 4 : ℝ) = 1 - α := by
      simp only [smul_eq_mul]; ring
    rw [hpt] at hconv
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
    have heq : (4 / 3 : ℝ) * α * ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ))
        = ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ)) * α := by ring
    linarith
  have hpart4 : (1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ) < -(462 / 1000 : ℝ) := by
    rw [hlog_quarter]
    linarith
  have hpart5 : (1 - α) * Real.log (1 - α) ≤ -(462 / 1000 : ℝ) * α :=
    le_trans hpart3 (mul_le_mul_of_nonneg_right hpart4.le h0)
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- Combined discrete factorial bound when `α = m / a ≤ 0.75`:
`ln(a! / (m! * (a - m)!)) ≤ 2.387 * (a - m)`. -/
theorem discrete_factorial_alpha_G_bound {a m : ℕ} (hm0 : 0 < m) (hma : m < a)
    (h34 : (m : ℝ) / (a : ℝ) ≤ 3 / 4) :
    Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ (2387 / 1000 : ℝ) * ((a - m : ℕ) : ℝ) := by
  have hdisc := (discrete_factorial_g_inequality hm0 hma).2
  have hsec := alpha_G_secant_decoupling (α := (m : ℝ) / (a : ℝ)) (by positivity) h34
  have hcoef : 1 - Real.log (1 - (m : ℝ) / (a : ℝ)) ≤ 2387 / 1000 :=
    le_trans hsec.1 hsec.2.1.le
  have hmul := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (a - m))
  linarith

/-! ### Pillar 7: Optimal-Matching Bound (`3 m_{ij} ≤ a_i + b_j`) & `N_{0.25}` Subregion II-A/II-B Margins -/

/-- **Theorem 21 (Optimal-Matching 2-Swap Bound `3 m_{ij} ≤ a_i + b_j`):**
For any non-negative `k × k` matrix `M` with row sums `a_i = ∑_r M_{ir}` and column sums
`b_j = ∑_c M_{cj}` satisfying the 2-swap optimality condition
`M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}` for all `i, j`, every off-diagonal entry (`i ≠ j`) satisfies:
`3 * M_{ij} + M_{ji} ≤ a_i + b_j` and hence `3 * M_{ij} ≤ a_i + b_j`. -/
theorem optimal_matching_three_m_le_row_plus_col {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j)
    (hswap : ∀ i j : Fin k, M i j + M j i ≤ M i i + M j j)
    {i j : Fin k} (hij : i ≠ j) :
    3 * M i j + M j i ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j)
    ∧ 3 * M i j ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j) := by
  have hrow : M i i + M i j ≤ ∑ r : Fin k, M i r := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin k))) (fun r _ _ => hM_nn i r)
    rwa [Finset.sum_pair hij] at hsub
  have hcol : M j j + M i j ≤ ∑ c : Fin k, M c j := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, i} : Finset (Fin k))) (fun c _ _ => hM_nn c j)
    rwa [Finset.sum_pair hij.symm] at hsub
  have h2 := hswap i j
  have hji_nn := hM_nn j i
  refine ⟨by linarith, by linarith⟩

/-- **Theorem 22 (Exact Symmetrized Pair-Deficit & Subregion II-A Coupled `N_{0.25}` Bound):**
For any non-negative `k × k` overlap matrix `M` with row sums `a_i`, column sums `b_j`,
diagonals `d_i = M_{ii}`, outgoing movers `e_i = a_i - d_i`, and incoming movers `f_j = b_j - d_j`:
1. Exact symmetrized quadratic pair-deficit identity:
   `(1/2) ∑_i (a_i² - ∑_j M_{ij}²) + (1/2) ∑_j (b_j² - ∑_i M_{ij}²)
     = ∑_{i ≠ j} M_{ij} (d_i + d_j) + (1/2) ∑_i e_i² + (1/2) ∑_j f_j² - ∑_{i ≠ j} M_{ij}²`.
2. Exact coupled lower bound:
   `Δ₂(M) ≥ ∑_{i ≠ j} M_{ij} * (a_i + b_j - (e_i + f_j) / 2 - min (e_i) (f_j))`.
3. In `N_{0.25}` Subregion II-A (where `a_i ≥ s`, `b_j ≥ s`, `e_i ≤ (1/4) * s`, and `f_j ≤ s`),
   every moved vertex pays a strict negative margin `≤ -(1/8) * s`:
   `s * (∑_{i ≠ j} M_{ij}) - Δ₂(M) ≤ -(1 / 8) * s * (∑_{i ≠ j} M_{ij})`. -/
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
        ≤ -(1 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j) := by
  intro a b d e f Δ₂
  have ha_split : ∀ i : Fin k, a i = d i + e i := by
    intro i
    dsimp only [a, d, e]
    exact (Finset.add_sum_erase univ (fun j => M i j) (mem_univ i)).symm
  have hb_split : ∀ j : Fin k, b j = d j + f j := by
    intro j
    dsimp only [b, d, f]
    exact (Finset.add_sum_erase univ (fun i => M i j) (mem_univ j)).symm
  have hrow_sq : ∀ i : Fin k,
      a i ^ 2 - ∑ j : Fin k, M i j ^ 2
        = 2 * d i * e i + e i ^ 2 - ∑ j ∈ univ.erase i, M i j ^ 2 := by
    intro i
    have hsq : ∑ j : Fin k, M i j ^ 2 = d i ^ 2 + ∑ j ∈ univ.erase i, M i j ^ 2 :=
      (Finset.add_sum_erase univ (fun j => M i j ^ 2) (mem_univ i)).symm
    rw [ha_split i, hsq]
    ring
  have hcol_sq : ∀ j : Fin k,
      b j ^ 2 - ∑ i : Fin k, M i j ^ 2
        = 2 * d j * f j + f j ^ 2 - ∑ i ∈ univ.erase j, M i j ^ 2 := by
    intro j
    have hsq : ∑ i : Fin k, M i j ^ 2 = d j ^ 2 + ∑ i ∈ univ.erase j, M i j ^ 2 :=
      (Finset.add_sum_erase univ (fun i => M i j ^ 2) (mem_univ j)).symm
    rw [hb_split j, hsq]
    ring
  have hswap_off : ∀ (G : Fin k → Fin k → ℝ),
      ∑ i : Fin k, ∑ j ∈ univ.erase i, G i j
        = ∑ j : Fin k, ∑ i ∈ univ.erase j, G i j := by
    intro G
    have h1 : ∀ i : Fin k, ∑ j ∈ univ.erase i, G i j
        = ∑ j : Fin k, if i ≠ j then G i j else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [ne_comm]
    have h2 : ∀ j : Fin k, ∑ i ∈ univ.erase j, G i j
        = ∑ i : Fin k, if i ≠ j then G i j else 0 := by
      intro j
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hde : ∑ i : Fin k, d i * e i = ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * d i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdf : ∑ j : Fin k, d j * f j = ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * d j := by
    rw [hswap_off (fun i j => M i j * d j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsq_swap : ∑ j : Fin k, ∑ i ∈ univ.erase j, M i j ^ 2
      = ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j ^ 2 :=
    (hswap_off (fun i j => M i j ^ 2)).symm
  have hid : Δ₂ = (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * (d i + d j))
        + (1 / 2 : ℝ) * ∑ i : Fin k, e i ^ 2
        + (1 / 2 : ℝ) * ∑ j : Fin k, f j ^ 2
        - ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j ^ 2 := by
    dsimp only [Δ₂]
    simp_rw [hrow_sq, hcol_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2e : ∑ i : Fin k, 2 * d i * e i = 2 * ∑ i : Fin k, d i * e i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2f : ∑ j : Fin k, 2 * d j * f j = 2 * ∑ j : Fin k, d j * f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_d : ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * (d i + d j)
        = (∑ i : Fin k, d i * e i) + (∑ j : Fin k, d j * f j) := by
      rw [hde, hdf, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2e, h2f, hsq_swap]
    linarith [hsum_d]
  have he_sq : ∑ i : Fin k, e i ^ 2 = ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * e i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : e i ^ 2 = e i * e i := sq (e i)
    rw [this]
    conv_lhs => rhs; dsimp only [e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hf_sq : ∑ j : Fin k, f j ^ 2 = ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * f j := by
    rw [hswap_off (fun i j => M i j * f j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : f j ^ 2 = f j * f j := sq (f j)
    rw [this]
    conv_lhs => rhs; dsimp only [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hM_le_min : ∀ i : Fin k, ∀ j ∈ univ.erase i, M i j ≤ min (e i) (f j) := by
    intro i j hj
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    refine le_min ?_ ?_
    · exact Finset.single_le_sum (fun r _ => hM_nn i r) hj
    · exact Finset.single_le_sum (fun c _ => hM_nn c j) (Finset.mem_erase.mpr ⟨hij.symm, mem_univ i⟩)
  have hcoup : ∑ i : Fin k, ∑ j ∈ univ.erase i,
        M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) ≤ Δ₂ := by
    rw [hid, he_sq, hf_sq]
    have hcomb : (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * (d i + d j))
          + (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * e i)
          + (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j * f j)
          - ∑ i : Fin k, ∑ j ∈ univ.erase i, M i j ^ 2
        = ∑ i : Fin k, ∑ j ∈ univ.erase i,
            M i j * (a i + b j - (e i + f j) / 2 - M i j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ha_split i, hb_split j]
      ring
    rw [hcomb]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have h1 := hM_le_min i j hj
    exact mul_le_mul_of_nonneg_left (by linarith) (hM_nn i j)
  have hmargin : s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j) - Δ₂
      ≤ -(1 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j) := by
    have hstep : (9 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ univ.erase i, M i j)
        ≤ ∑ i : Fin k, ∑ j ∈ univ.erase i,
            M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hai : s ≤ a i := ha_ge i
      have hbj : s ≤ b j := hb_ge j
      have hei : e i ≤ (1 / 4 : ℝ) * s := he_le i
      have hfj : f j ≤ s := hf_le j
      have hmin : min (e i) (f j) ≤ (1 / 4 : ℝ) * s := le_trans (min_le_left _ _) hei
      have hcoef : (9 / 8 : ℝ) * s ≤ a i + b j - (e i + f j) / 2 - min (e i) (f j) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcoef (hM_nn i j)
      linarith
    linarith [le_trans hstep hcoup]
  exact ⟨hid, hcoup, hmargin⟩

/-- **Extremal Bounded-Sum-of-Squares Lemma:**
For any finite family `x : ι → ℝ` with `0 ≤ x r ≤ U` (`r ∈ s`) and `U ≤ ∑ r ∈ s, x r ≤ 2 * U`,
`∑ r ∈ s, (x r)^2 ≤ U^2 + (∑ r ∈ s, x r - U)^2`. -/
theorem bounded_sum_sq_le_extremal {ι : Type*} (s : Finset ι) (x : ι → ℝ) {U : ℝ}
    (hx_nn : ∀ r ∈ s, 0 ≤ x r)
    (hx_le : ∀ r ∈ s, x r ≤ U)
    (hS_lo : U ≤ ∑ r ∈ s, x r)
    (hS_hi : ∑ r ∈ s, x r ≤ 2 * U) :
    ∑ r ∈ s, (x r) ^ 2 ≤ U ^ 2 + ((∑ r ∈ s, x r) - U) ^ 2 := by
  set S := ∑ r ∈ s, x r
  by_cases hU0 : U ≤ 0
  · have hS0 : S = 0 := by
      have hnn : 0 ≤ S := Finset.sum_nonneg hx_nn
      linarith
    have hx0 : ∀ r ∈ s, x r = 0 := fun r hr => le_antisymm (le_trans (hx_le r hr) hU0) (hx_nn r hr)
    have hsum0 : ∑ r ∈ s, (x r) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hx0 r hr]; norm_num
    rw [hsum0]
    nlinarith
  · push Not at hU0
    by_cases h_all : ∀ r ∈ s, x r ≤ S - U
    · have h1 : ∑ r ∈ s, (x r) ^ 2 ≤ (S - U) * S := by
        calc
          ∑ r ∈ s, (x r) ^ 2 = ∑ r ∈ s, x r * x r :=
            Finset.sum_congr rfl fun r _ => sq (x r)
          _ ≤ ∑ r ∈ s, (S - U) * x r :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (h_all r hr) (hx_nn r hr)
          _ = (S - U) * S := by rw [← Finset.mul_sum]
      nlinarith
    · push Not at h_all
      rcases h_all with ⟨r₀, hr₀, hgt⟩
      have hrem_nn : ∀ r ∈ s.erase r₀, 0 ≤ x r := fun r hr => hx_nn r (Finset.mem_of_mem_erase hr)
      have hrem_sq : ∑ r ∈ s.erase r₀, (x r) ^ 2 ≤ (∑ r ∈ s.erase r₀, x r) ^ 2 := by
        have h := Finset.sum_le_sum (s := s.erase r₀)
          (f := fun r => (x r) ^ 2) (g := fun r => (∑ t ∈ s.erase r₀, x t) * x r)
          fun r hr => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum hrem_nn hr) (hrem_nn r hr)
        rw [← Finset.mul_sum, ← sq] at h
        exact h
      have hsum_split : ∑ r ∈ s.erase r₀, x r = S - x r₀ := by
        have := Finset.add_sum_erase s x hr₀
        linarith
      have hsq_split : ∑ r ∈ s, (x r) ^ 2 = (x r₀) ^ 2 + ∑ r ∈ s.erase r₀, (x r) ^ 2 :=
        (Finset.add_sum_erase s (fun r => (x r) ^ 2) hr₀).symm
      have hle_U : x r₀ ≤ U := hx_le r₀ hr₀
      have hquad : (x r₀) ^ 2 + (S - x r₀) ^ 2 ≤ U ^ 2 + (S - U) ^ 2 := by
        have hdiff : U ^ 2 + (S - U) ^ 2 - ((x r₀) ^ 2 + (S - x r₀) ^ 2)
            = 2 * (U - x r₀) * (x r₀ - (S - U)) := by ring
        have hpos : 0 ≤ 2 * (U - x r₀) * (x r₀ - (S - U)) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        linarith
      rw [hsq_split]
      rw [hsum_split] at hrem_sq
      linarith

/-- **Theorem 23 (Tightened `N_{0.25}` Subregion II-B `I₂` and `I₃*` Margins from Optimal Matching):**
For any non-negative `k × k` overlap matrix `M` satisfying the 2-swap optimal-matching condition
`M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}` with uniform class cap `a_i ≤ s`, `b_j ≤ s`, and a column `j`
of size `b_j = s > 0` with diagonal fraction `α := M_{jj} / s`:
1. **Optimal-matching off-diagonal cap:** `M_{ij} / s ≤ 2 / 3` for every `i ≠ j`.
2. **Tightened `I₂` pair-deficit margin (`1/4 ≤ α ≤ 3/4`):**
   `1 - ∑_i (M_{ij} / s)² ≥ 3 / 8` (`= 0.375`).
3. **Tightened `I₃*` pair-deficit margin (`0 ≤ α ≤ 1/4`):**
   `1 - ∑_i (M_{ij} / s)² ≥ 4 / 9` (`> 0.4385`). -/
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
        (4 / 9 : ℝ) ≤ 1 - ∑ i : Fin k, (M i j / s) ^ 2) := by
  intro α
  let x : Fin k → ℝ := fun i => M i j / s
  have hx_nn : ∀ i : Fin k, 0 ≤ x i := fun i => div_nonneg (hM_nn i j) hs.le
  have hx_sum : ∑ i : Fin k, x i = 1 := by
    dsimp only [x]
    rw [← Finset.sum_div, hb_eq, div_self (ne_of_gt hs)]
  have hoff_cap : ∀ i : Fin k, i ≠ j → x i ≤ 2 / 3 := by
    intro i hij
    have h3 := (optimal_matching_three_m_le_row_plus_col M hM_nn hswap hij).2
    have h2s : 3 * M i j ≤ 2 * s := by linarith [ha_le i, hb_eq]
    dsimp only [x]
    rw [div_le_iff₀ hs]
    linarith
  have hoff_sum : ∑ i ∈ univ.erase j, x i = 1 - α := by
    have h := Finset.add_sum_erase univ x (mem_univ j)
    have hxjj : x j = α := rfl
    linarith
  have hsq_split : ∑ i : Fin k, (x i) ^ 2 = α ^ 2 + ∑ i ∈ univ.erase j, (x i) ^ 2 :=
    (Finset.add_sum_erase univ (fun i => (x i) ^ 2) (mem_univ j)).symm
  have hoff_sq_trivial : ∑ i ∈ univ.erase j, (x i) ^ 2 ≤ (1 - α) ^ 2 := by
    have h := Finset.sum_le_sum (s := univ.erase j)
      (f := fun i => (x i) ^ 2) (g := fun i => (1 - α) * x i)
      fun i hi => by
        rw [sq]
        have hle : x i ≤ 1 - α := by
          rw [← hoff_sum]
          exact Finset.single_le_sum (fun r _ => hx_nn r) hi
        exact mul_le_mul_of_nonneg_right hle (hx_nn i)
    rw [← Finset.mul_sum, hoff_sum, ← sq] at h
    exact h
  have hoff_sq_opt : α ≤ 1 / 3 →
      ∑ i ∈ univ.erase j, (x i) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 + ((1 - α) - 2 / 3) ^ 2 := by
    intro hα_le
    have h0 : 0 ≤ α := hx_nn j
    have h := bounded_sum_sq_le_extremal (univ.erase j) x (U := 2 / 3)
      (fun r _ => hx_nn r)
      (fun r hr => hoff_cap r (Finset.mem_erase.mp hr).1)
      (by rw [hoff_sum]; linarith)
      (by rw [hoff_sum]; linarith)
    rwa [hoff_sum] at h
  refine ⟨hoff_cap, ?_, ?_⟩
  · intro hlo hhi
    rcases le_total α (1 / 3) with h13 | h13
    · have hopt := hoff_sq_opt h13
      rw [hsq_split]
      nlinarith
    · rw [hsq_split]
      nlinarith
  · intro hlo hhi
    have hopt := hoff_sq_opt (by linarith)
    rw [hsq_split]
    nlinarith

end ChiGnpUnified

end
