module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Exact Binomial Cumulants and Square-Completion for Conditioned-Sum Induction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4 proofs of the exact algebraic and finite-binomial moment identities
powering the row-aware 1D conditioned-sum backward dynamic-programming induction:

1. `doob_square_completion_general`, `doob_square_completion_exact`, and
   `doob_square_completion_canonical`: exact Krawtchouk--Walsh square-completion
   of `t * C(m, 2) + γ' * C(b - m, 2)` into `((t + γ') / 2) * Q b x m` plus the
   exact `(t * x - γ' * (1 - x)) * (b - 1) * (m - x * b)` linear drift (general `(3.5)`
   form), together with the parameter-mismatch and canonical forms.
2. `binom_expect_Q_eq_zero`: first-principles finite-sum proof over `Finset.range (b + 1)` that
   `E_{Bin(b, x)}[Q(b, x, m)] = 0` for all `b : ℕ` and `x : ℝ`.
3. `binom_var_Q_exact`: first-principles proof that
   `E_{Bin(b, x)}[Q(b, x, m)^2] = 4 * x^2 * (1 - x)^2 * (b * (b - 1) / 2)` (exact zero `b^3`
   term!) for all `b : ℕ` and `x : ℝ`.
4. `binom_cov_Y_Q_eq_zero`: first-principles proof that
   `E_{Bin(b, x)}[(m - x * b) * Q(b, x, m)] = 0` identically for all `b : ℕ` and `x : ℝ`.
5. `binom_cov_Ysq_Q_exact`: first-principles proof that
   `E_{Bin(b, x)}[(m - x * b)^2 * Q(b, x, m)] = 4 * x^2 * (1 - x)^2 * (b * (b - 1) / 2)`,
   powering the exact 1D local CLT variance-tilt cancellation.
6. `binom_third_moment_Q_exact`: first-principles proof of the exact third moment / cumulant
   `E_{Bin(b, x)}[Q(b, x, m)^3] = 8 * x^2 * (1 - x)^2 * (6 * x * (1 - x) * C(b, 3) + (1 - 2*x)^2 * C(b, 2))`.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset

/-- Binomial probability mass function `C(b, m) * x^m * (1 - x)^(b - m)` on `ℝ`. -/
def binomPMF (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (b.choose m : ℝ) * x ^ m * (1 - x) ^ (b - m)

/-- The exact zero-drift quadratic statistic
`Q(b, x, m) = (m - x * b)^2 - (1 - 2 * x) * m - x^2 * b`. -/
def Q (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * (m : ℝ) - x ^ 2 * (b : ℝ)

/-- Real falling factorial `z * (z - 1) * ... * (z - r + 1)`. -/
def fallingReal (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => z * fallingReal (z - 1) r

/-- General Krawtchouk–Walsh square-completion identity (equation (3.5)) for arbitrary
`t, γ', x : ℝ` and `b, m : ℕ`, with explicit `(t * x - γ' * (1 - x)) * (b - 1) * Z` linear drift. -/
theorem doob_square_completion_general (t γ' x : ℝ) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + γ' * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
    = ((t + γ') / 2) * Q b x m
      + (t * x - γ' * (1 - x)) * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ))
      + (t * x ^ 2 + γ' * (1 - x) ^ 2) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  unfold Q
  ring

/-- **Theorem 1 (Exact Square-Completion with Parameter Mismatch):** For any real parameters
`t, γ', γ, x` with `x ≠ 1` and any `b, m : ℕ`, the single-column quadratic potential increment
decomposes identically into `(t / (2 * (1 - x))) * Q(b, x, m)` plus exact parameter-mismatch terms. -/
theorem doob_square_completion_exact (t γ' γ x : ℝ) (hx : x ≠ 1) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + γ' * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - γ * ((b : ℝ) * ((b : ℝ) - 1) / 2)
    = (t / (2 * (1 - x))) * Q b x m
      + (γ' - t * x / (1 - x)) * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - (γ - t * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  have h1 : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold Q
  field_simp [h1]
  ring

/-- Canonical square-completion identity at `γ' = t * x / (1 - x)` and `γ = t * x`:
the linear drift and remainder both vanish identically for every `b` and `m`. -/
theorem doob_square_completion_canonical (t x : ℝ) (hx : x ≠ 1) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + (t * x / (1 - x)) * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - (t * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2)
    = (t / (2 * (1 - x))) * Q b x m := by
  rw [doob_square_completion_exact t (t * x / (1 - x)) (t * x) x hx b m]
  ring

/-- Binomial normalization: `∑_{m=0}^b binomPMF b x m = 1` for all `b : ℕ` and `x : ℝ`. -/
theorem binomPMF_sum_eq_one (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m = 1 := by
  have h := add_pow x (1 - x) b
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold binomPMF
  ring

/-- Absorption identity for `binomPMF`: for any `b m : ℕ`,
`binomPMF (b + 1) x (m + 1) * (m + 1) = (b + 1) * x * binomPMF b x m`. -/
private lemma binomPMF_succ_mul (b m : ℕ) (x : ℝ) :
    binomPMF (b + 1) x (m + 1) * ((m + 1 : ℕ) : ℝ)
      = ((b + 1 : ℕ) : ℝ) * x * binomPMF b x m := by
  unfold binomPMF
  have hch : (((b + 1).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      = ((b + 1 : ℕ) : ℝ) * (b.choose m : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq b m).symm
  have hsub : (b + 1) - (m + 1) = b - m := Nat.succ_sub_succ b m
  rw [hsub, pow_succ]
  calc
    (((b + 1).choose (m + 1) : ℕ) : ℝ) * (x ^ m * x) * (1 - x) ^ (b - m) * ((m + 1 : ℕ) : ℝ)
        = ((((b + 1).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
            * (x ^ m * x * (1 - x) ^ (b - m)) := by ring
    _ = (((b + 1 : ℕ) : ℝ) * (b.choose m : ℝ)) * (x ^ m * x * (1 - x) ^ (b - m)) := by rw [hch]
    _ = ((b + 1 : ℕ) : ℝ) * x * ((b.choose m : ℝ) * x ^ m * (1 - x) ^ (b - m)) := by ring

/-- Master exact falling-factorial moment of `Bin(b, x)` over `Finset.range (b + 1)`:
`∑_{m=0}^b binomPMF b x m * fallingReal m r = fallingReal b r * x^r`
for every `r b : ℕ` and every `x : ℝ`. -/
theorem binom_falling_moment (r : ℕ) :
    ∀ (b : ℕ) (x : ℝ),
      ∑ m ∈ range (b + 1), binomPMF b x m * fallingReal (m : ℝ) r
        = fallingReal (b : ℝ) r * x ^ r := by
  induction r with
  | zero =>
    intro b x
    simp only [fallingReal, mul_one, pow_zero]
    exact binomPMF_sum_eq_one b x
  | succ r ih =>
    intro b x
    cases b with
    | zero =>
      simp [fallingReal]
    | succ b =>
      rw [Finset.sum_range_succ']
      have h0 : binomPMF (b + 1) x 0 * fallingReal ((0 : ℕ) : ℝ) (r + 1) = 0 := by
        simp [fallingReal]
      rw [h0, add_zero]
      have hterm : ∀ m : ℕ,
          binomPMF (b + 1) x (m + 1) * fallingReal ((m + 1 : ℕ) : ℝ) (r + 1)
            = ((b + 1 : ℕ) : ℝ) * x * (binomPMF b x m * fallingReal (m : ℝ) r) := by
        intro m
        have hfall : fallingReal ((m + 1 : ℕ) : ℝ) (r + 1)
            = ((m + 1 : ℕ) : ℝ) * fallingReal (m : ℝ) r := by
          simp only [fallingReal, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [hfall, ← mul_assoc, binomPMF_succ_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ih b x]
      have hfall_b : fallingReal ((b + 1 : ℕ) : ℝ) (r + 1)
          = ((b + 1 : ℕ) : ℝ) * fallingReal (b : ℝ) r := by
        simp only [fallingReal, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hfall_b, pow_succ]
      ring

/-! ### Exact Raw Power Moments `E[m^k]` (`k = 0, ..., 6`) from Falling-Factorial Moments -/

private lemma fallingReal_0 (z : ℝ) : fallingReal z 0 = 1 := rfl
private lemma fallingReal_1 (z : ℝ) : fallingReal z 1 = z := by simp [fallingReal]
private lemma fallingReal_2 (z : ℝ) : fallingReal z 2 = z * (z - 1) := by simp [fallingReal]
private lemma fallingReal_3 (z : ℝ) : fallingReal z 3 = z * (z - 1) * (z - 2) := by
  simp [fallingReal]; ring
private lemma fallingReal_4 (z : ℝ) : fallingReal z 4 = z * (z - 1) * (z - 2) * (z - 3) := by
  simp [fallingReal]; ring
private lemma fallingReal_5 (z : ℝ) :
    fallingReal z 5 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) := by
  simp [fallingReal]; ring
private lemma fallingReal_6 (z : ℝ) :
    fallingReal z 6 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) := by
  simp [fallingReal]; ring

private lemma binom_pow_1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = (b : ℝ) * x := by
  have h := binom_falling_moment 1 b x
  simp only [fallingReal_1, pow_one] at h
  exact h

private lemma binom_pow_2 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 2
      = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x := by
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallingReal_2, fallingReal_1, pow_one] at h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 2
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, h2, h1]

private lemma binom_pow_3 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 3
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallingReal_3, fallingReal_2, fallingReal_1, pow_one] at h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 3
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))
          + 3 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h2, h1]

private lemma binom_pow_4 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 4
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2)
        + (b : ℝ) * x := by
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallingReal_4, fallingReal_3, fallingReal_2, fallingReal_1, pow_one] at h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 4
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
          + 6 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 7 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1]

private lemma binom_pow_5 (b : ℕ) (x : ℝ) :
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
  simp only [fallingReal_5, fallingReal_4, fallingReal_3, fallingReal_2, fallingReal_1,
    pow_one] at h5 h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 5
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4))
          + 10 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)))
          + 25 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by
    intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h5, h4, h3, h2, h1]

private lemma binom_pow_6 (b : ℕ) (x : ℝ) :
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
  simp only [fallingReal_6, fallingReal_5, fallingReal_4, fallingReal_3, fallingReal_2,
    fallingReal_1, pow_one] at h6 h5 h4 h3 h2 h1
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

/-! ### Exact Moments and Cumulants of `Q(b, x, m)` under `Bin(b, x)` -/

/-- **Theorem 2 (Exact Zero Mean of `Q`):**
`∑_{m=0}^b binomPMF b x m * Q b x m = 0` for every `b : ℕ` and every `x : ℝ`. -/
theorem binom_expect_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * Q b x m = 0 := by
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * Q b x m
        = binomPMF b x m * (m : ℝ) ^ 2
          + (-2 * x * (b : ℝ) - (1 - 2 * x)) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)) * binomPMF b x m := by
    intro m; unfold Q; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    binom_pow_2, binom_pow_1, binomPMF_sum_eq_one]
  ring

/-- **Theorem 3 (Exact Variance of `Q` — Zero `b^3` Term):**
`∑_{m=0}^b binomPMF b x m * (Q b x m)^2 = 4 * x^2 * (1 - x)^2 * (b * (b - 1) / 2)`
for every `b : ℕ` and every `x : ℝ`. -/
theorem binom_var_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (Q b x m) ^ 2
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (Q b x m) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 4
          + (2 * c1) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (c1 ^ 2 + 2 * c0) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (2 * c1 * c0) * (binomPMF b x m * (m : ℝ))
          + (c0 ^ 2) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    binom_pow_4, binom_pow_3, binom_pow_2, binom_pow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]
  ring

/-- **Theorem 4 (Exact Orthogonality of `Y - x * b` and `Q`):**
`∑_{m=0}^b binomPMF b x m * ((m : ℝ) - x * b) * Q b x m = 0`
identically for every `b : ℕ` and every `x : ℝ`. -/
theorem binom_cov_Y_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * Q b x m = 0 := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * Q b x m
        = binomPMF b x m * (m : ℝ) ^ 3
          + (c1 - x * (b : ℝ)) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (c0 - x * (b : ℝ) * c1) * (binomPMF b x m * (m : ℝ))
          + (-x * (b : ℝ) * c0) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    binom_pow_3, binom_pow_2, binom_pow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]
  ring

/-- **Exact Variance-Tilt Covariance `Cov((Y - x * b)^2, Q)`:**
`∑_{m=0}^b binomPMF b x m * ((m : ℝ) - x * b)^2 * Q b x m = 4 * x^2 * (1 - x)^2 * (b * (b - 1) / 2)`,
matching `Var(Q)` identically and cancelling the first-order Binomial-vs-Hypergeometric
mean shift against the 1D local CLT variance tilt for every column profile. -/
theorem binom_cov_Ysq_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * Q b x m
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * Q b x m
        = binomPMF b x m * (m : ℝ) ^ 4
          + (c1 - 2 * x * (b : ℝ)) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (c0 - 2 * x * (b : ℝ) * c1 + x ^ 2 * (b : ℝ) ^ 2) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (-2 * x * (b : ℝ) * c0 + x ^ 2 * (b : ℝ) ^ 2 * c1) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2 * c0) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    binom_pow_4, binom_pow_3, binom_pow_2, binom_pow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]
  ring

/-- **Theorem 5 (Exact Third Moment / Third Cumulant of `Q`):**
`∑_{m=0}^b binomPMF b x m * (Q b x m)^3 = 8 * x^2 * (1 - x)^2 * (6 * x * (1 - x) * C(b, 3) + (1 - 2 * x)^2 * C(b, 2))`
identically for every `b : ℕ` and every `x : ℝ` (written in polynomial falling-factorial form). -/
theorem binom_third_moment_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (Q b x m) ^ 3
      = 8 * x ^ 2 * (1 - x) ^ 2 *
          (6 * x * (1 - x) * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / 6)
            + (1 - 2 * x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (Q b x m) ^ 3
        = binomPMF b x m * (m : ℝ) ^ 6
          + (3 * c1) * (binomPMF b x m * (m : ℝ) ^ 5)
          + (3 * c1 ^ 2 + 3 * c0) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c1 ^ 3 + 6 * c1 * c0) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (3 * c1 ^ 2 * c0 + 3 * c0 ^ 2) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (3 * c1 * c0 ^ 2) * (binomPMF b x m * (m : ℝ))
          + (c0 ^ 3) * binomPMF b x m := by
    intro m; unfold Q; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    binom_pow_6, binom_pow_5, binom_pow_4, binom_pow_3, binom_pow_2, binom_pow_1,
    binomPMF_sum_eq_one]
  dsimp only [c1, c0]
  ring

end ChiGnpUnified

end
