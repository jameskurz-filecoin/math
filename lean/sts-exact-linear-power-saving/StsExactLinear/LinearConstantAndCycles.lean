module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 3: Exact Linear Constant Identity, Stirling Cancellation & Cycle-Closure Entropy

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the exact real-analytic identities determining the linear constant
`c = 1/12 + (log 2)/2` and the cycle-closure entropy and Eulerian factor-count identities:

1. **Dense-packing correction & derivative** (`dense_correction_hasDerivAt`,
   `dense_correction_at_one`): for `f(t) = (t - log(1 + t))/2 - t^2 / 12`,
   `6 f'(t) = 3t/(1+t) - t` for all `t > -1`, and `f(1) = 5/12 - (log 2)/2`.
2. **Exact linear constant identity** (`linear_constant_exact_identity`):
   `log 2 - 1/3 + f(1) = 1/12 + (log 2)/2`.
3. **Exact Stirling `log(2πH)` cancellation** (`stirling_log_2piH_cancellation`):
   `log(2 / √(2πH)) + (1/2) log(2πH) = log 2` for every `H > 0`.
4. **Exact relaxed oriented-factor count identity** (`relaxed_factor_count_identity`):
   for every `s ≥ 1`, `log((2s)! / (2^s (s!)^2)) + 2 g(s) = g(2s)` where
   `g(r) = log(r!) - (r/2) log r`.
5. **Cycle-closure entropy step & finite harmonic-sum bound** (`cycle_closure_entropy_step`,
   `cycle_closure_log_step`, `cycle_closure_log_sum_bound`): for any nonnegative conditional
   distribution on the full space of `k` choices with at most one cycle-closing column weighted by
   `u ≥ 1`, `H(p) + p_{close} log u ≤ log(k - 1 + u)`, and
   `∑_{k=1}^h log(k - 1 + u) ≤ log(h!) + (u - 1) ∑_{k=1}^h 1/k`
   (the harmonic estimate is included in `cycle_closure_log_bound`).
-/

@[expose] public section

namespace StsExactLinear

open Finset

/-- Dense partial-packing correction in (5.1), `f(t) = (t - log(1 + t))/2 - t^2/12`. -/
noncomputable def denseCorrection (t : ℝ) : ℝ :=
  (t - Real.log (1 + t)) / 2 - t ^ 2 / 12

/-- Exact derivative: `6 f'(t) = 3t/(1+t) - t` for every `t > -1`. -/
theorem dense_correction_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt denseCorrection ((3 * t / (1 + t) - t) / 6) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h_id : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h_1t : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using h_id.const_add (1 : ℝ)
  have h_log : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa [one_div] using h_1t.log h1t
  have h_part1 : HasDerivAt (fun x : ℝ => (x - Real.log (1 + x)) / 2)
      ((1 - 1 / (1 + t)) / 2) t := (h_id.sub h_log).div_const 2
  have h_part2 : HasDerivAt (fun x : ℝ => x ^ 2 / 12) (2 * t / 12) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    simpa using hp.div_const 12
  have h_all : HasDerivAt (fun x : ℝ => (x - Real.log (1 + x)) / 2 - x ^ 2 / 12)
      ((1 - 1 / (1 + t)) / 2 - 2 * t / 12) t := h_part1.sub h_part2
  have hderiv : ((1 - 1 / (1 + t)) / 2 - 2 * t / 12) = (3 * t / (1 + t) - t) / 6 := by
    field_simp [h1t]
    ring
  rw [hderiv] at h_all
  exact h_all

/-- Exact endpoint evaluation: `f(1) = 5/12 - (log 2)/2`. -/
theorem dense_correction_at_one :
    denseCorrection 1 = 5 / 12 - Real.log 2 / 2 := by
  unfold denseCorrection
  norm_num
  ring

/-- Linear coefficient in equation (8.8) of Lemma 8.6, `log 2 - 1/3 + f(1) = 1/12 + (log 2)/2`. -/
theorem linear_constant_exact_identity :
    Real.log 2 - 1 / 3 + denseCorrection 1 = 1 / 12 + Real.log 2 / 2 := by
  rw [dense_correction_at_one]
  ring

/-- Exact cancellation of `(1/2) log(2πH)` between the regular-leave local CLT density
    `2 / √(2πH)` and the Stirling prefactor of `H!`. -/
theorem stirling_log_2piH_cancellation (H : ℝ) (hH : 0 < H) :
    Real.log (2 / Real.sqrt (2 * Real.pi * H)) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * H) =
      Real.log 2 := by
  have hpos : 0 < 2 * Real.pi * H := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * H) := Real.sqrt_pos.mpr hpos
  rw [Real.log_div (by norm_num) (ne_of_gt hsqrt_pos), Real.log_sqrt (le_of_lt hpos)]
  ring

/-- Matching-rate cumulative potential `g(r) = log(r!) - (r/2) log r` (with `g(0) = 0`). -/
noncomputable def gRate (r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.log (Nat.factorial r : ℝ) - (r : ℝ) / 2 * Real.log (r : ℝ)

/-- Exact Eulerian-orientation + bipartite-matching identity for `2s`-regular graphs:
    `log((2s)! / (2^s (s!)^2)) + 2 g(s) = g(2s)` for every `s ≥ 1`. -/
theorem relaxed_factor_count_identity (s : ℕ) (hs : 1 ≤ s) :
    Real.log ((Nat.factorial (2 * s) : ℝ) / ((2 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2)) +
        2 * gRate s =
      gRate (2 * s) := by
  have hs0 : s ≠ 0 := by omega
  have h2s0 : 2 * s ≠ 0 := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hfac2s_pos : (0 : ℝ) < (Nat.factorial (2 * s) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * s)
  have hfacs_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2 := by positivity
  unfold gRate
  simp only [hs0, h2s0, ↓reduceIte]
  rw [Real.log_div (ne_of_gt hfac2s_pos) (ne_of_gt hden_pos),
    Real.log_mul (ne_of_gt h2pow_pos) (ne_of_gt (sq_pos_of_pos hfacs_pos)),
    Real.log_pow, Real.log_pow]
  have hcast2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
  rw [hcast2s, Real.log_mul (by norm_num) (ne_of_gt hs_pos)]
  push_cast
  ring

/-- Single-step cycle-closure entropy inequality: for any nonnegative probability distribution
    `p` on `k ≥ 1` choices and any closing choice `i₀` weighted by `u ≥ 1`,
    `-∑ p_i log p_i + p_{i₀} log u ≤ log(k - 1 + u)`. -/
theorem cycle_closure_entropy_step {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin k, p i = 1)
    (i₀ : Fin k) (u : ℝ) (hu : 1 ≤ u) :
    (-∑ i : Fin k, p i * Real.log (p i)) + p i₀ * Real.log u ≤
      Real.log ((k : ℝ) - 1 + u) := by
  let w : Fin k → ℝ := fun i => if i = i₀ then u else 1
  have hw_pos : ∀ i, 0 < w i := fun i => by
    dsimp [w]; split_ifs <;> linarith
  have hZ : ∑ i : Fin k, w i = (k : ℝ) - 1 + u := by
    dsimp [w]
    have hcard : (Finset.univ.erase i₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h1 : (∑ i : Fin k, if i = i₀ then u else (1 : ℝ)) =
        u + ((k - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      congr 1
      calc
        ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then u else (1 : ℝ))
            = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [Finset.ne_of_mem_erase hi]
        _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
        _ = ((k - 1 : ℕ) : ℝ) := by rw [hcard]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [h1, hcast]
    ring
  have hZ_pos : 0 < (k : ℝ) - 1 + u := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hterm : ∀ i : Fin k,
      p i * (-Real.log (p i) + Real.log (w i) - Real.log ((k : ℝ) - 1 + u)) ≤
        w i / ((k : ℝ) - 1 + u) - p i := by
    intro i
    rcases (hp_nonneg i).eq_or_lt with hz | hp_pos
    · rw [← hz, zero_mul, sub_zero]
      exact (div_pos (hw_pos i) hZ_pos).le
    have hpos : 0 < w i / (p i * ((k : ℝ) - 1 + u)) :=
      div_pos (hw_pos i) (mul_pos hp_pos hZ_pos)
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (ne_of_gt (hw_pos i)) (ne_of_gt (mul_pos hp_pos hZ_pos)),
      Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hZ_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
    have hsimp : p i * (w i / (p i * ((k : ℝ) - 1 + u)) - 1) =
        w i / ((k : ℝ) - 1 + u) - p i := by
      have hp0 : p i ≠ 0 := ne_of_gt hp_pos
      field_simp [hp0]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hrhs : ∑ i : Fin k, (w i / ((k : ℝ) - 1 + u) - p i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hZ, div_self (ne_of_gt hZ_pos), hp_sum, sub_self]
  have hwlog : ∑ i : Fin k, p i * Real.log (w i) = p i₀ * Real.log u := by
    have h1 : ∀ i : Fin k, p i * Real.log (w i) = if i = i₀ then p i₀ * Real.log u else 0 := by
      intro i
      dsimp [w]
      split_ifs with hi
      · subst hi; rfl
      · simp
    simp_rw [h1]
    simp
  have hlhs : ∑ i : Fin k, p i * (-Real.log (p i) + Real.log (w i) - Real.log ((k : ℝ) - 1 + u)) =
      (-∑ i : Fin k, p i * Real.log (p i)) + p i₀ * Real.log u - Real.log ((k : ℝ) - 1 + u) := by
    have h1 : ∀ i : Fin k,
        p i * (-Real.log (p i) + Real.log (w i) - Real.log ((k : ℝ) - 1 + u)) =
          -(p i * Real.log (p i)) + p i * Real.log (w i) - p i * Real.log ((k : ℝ) - 1 + u) := by
      intro i; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hp_sum, one_mul, hwlog]
  linarith

/-- Elementary rank-step bound: `log(k - 1 + u) ≤ log k + (u - 1) / k` for `k ≥ 1`, `u ≥ 1`. -/
theorem cycle_closure_log_step (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 1 ≤ u) :
    Real.log ((k : ℝ) - 1 + u) ≤ Real.log (k : ℝ) + (u - 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hratio_pos : 0 < 1 + (u - 1) / (k : ℝ) := by
    have : 0 ≤ (u - 1) / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hk_pos)
    linarith
  have heq : (k : ℝ) - 1 + u = (k : ℝ) * (1 + (u - 1) / (k : ℝ)) := by
    field_simp [ne_of_gt hk_pos]; ring
  rw [heq, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hratio_pos)]
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  linarith

/-- Summed cycle-closure log bound over `k = 1, …, h`:
    `∑_{k=1}^h log(k - 1 + u) ≤ log(h!) + (u - 1) ∑_{k=1}^h 1/k`. -/
theorem cycle_closure_log_sum_bound (h : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      Real.log (Nat.factorial h : ℝ) + (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
  have hfac : ∑ k ∈ Finset.Icc 1 h, Real.log (k : ℝ) = Real.log (Nat.factorial h : ℝ) := by
    induction h with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      rw [ih, Nat.factorial_succ]
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfm : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [Real.log_mul (ne_of_gt hm1) (ne_of_gt hfm)]
  calc
    ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u)
        ≤ ∑ k ∈ Finset.Icc 1 h, (Real.log (k : ℝ) + (u - 1) / (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          exact cycle_closure_log_step k (Finset.mem_Icc.mp hk).1 u hu
    _ = (∑ k ∈ Finset.Icc 1 h, Real.log (k : ℝ)) +
          (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = Real.log (Nat.factorial h : ℝ) + (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
          rw [hfac]

/-- Lemma 2.3, equation (2.12). The scalar estimate before multiplying by N/h.
    Keeping u - 1 makes the estimate exact when u = 1. -/
theorem cycle_closure_log_bound (h : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      Real.log (Nat.factorial h : ℝ) + (u - 1) * (1 + Real.log h) := by
  apply (cycle_closure_log_sum_bound h u hu).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    one_div] using harmonic_le_one_add_log h

end StsExactLinear
