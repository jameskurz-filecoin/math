module

public import ChiGnpE2E.Theorem13Start
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Shared Asymptotic, Stirling, Concentration, and Independent-Set Analysis (`ChiGnpE2E.Asymptotics`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 2A of the end-to-end Lean 4.37.0 formalization of Paper 13 (*Sharp Concentration of the
Chromatic Number of Random Graphs up to the Lottery Onset `p = 2 / ln n`*):

1. **Elementary Real & Complex Taylor Bounds:**
   - Sharp quadratic bounds for `Real.log (1 - x)` and `Real.log (1 + x)`:
     `-x - x^2 ≤ log (1 - x) ≤ -x - x^2 / 2` for `0 ≤ x ≤ 1/2`, and
     `x - x^2 / 2 ≤ log (1 + x) ≤ x` for `0 ≤ x`.
   - Complex exponential Taylor remainder `‖exp (I * x) - (1 + I * x - x^2 / 2)‖ ≤ |x|^3 / 3`
     and power-difference bound `‖z^k - w^k‖ ≤ k * max ‖z‖ ‖w‖ ^ (k - 1) * ‖z - w‖`.
2. **Robbins / Stirling Two-Sided Factorial, Binomial, and Hypergeometric Bounds:**
   - Exact Robbins upper bound `n! ≤ exp (1 / (12 * n)) * √(2 * π * n) * (n / e)^n`
     (bridged directly from Mathlib's `Stirling.log_stirlingSeq_sdiff_le` &
     `Stirling.tendsto_stirlingSeq_sqrt_pi`).
   - Two-sided `Nat.choose` bounds (`(n - a)^a / a! ≤ C(n, a) ≤ n^a / a!`) and logarithmic
     Stirling–Robbins `Nat.choose` estimates.
   - Exact finite hypergeometric upper bound `C(N - F, m) / C(N, m) ≤ (1 - m / N)^F` bridging
     `G(n, m)` to `G(n, p)`.
3. **Exact Binomial Edge-Count Moments, Chebyshev, & Chernoff Bounds on `SimpleGraph (Fin n)`:**
   - Exact `E[e(G)] = p * C(n, 2)`, `Var(e(G)) = p * (1 - p) * C(n, 2)`, and MGF
     `E[exp (θ * e(G))] = (1 - p + p * exp θ)^{C(n, 2)}`.
   - Direct Chebyshev and Chernoff concentration bounds on `gnpProb`, plus `Filter.atTop`
     convergence `P(|e(G) - p * C(n, 2)| ≤ ω(n) * √(p * (1 - p) * C(n, 2))) → 1`.
4. **Exact Grouped `Var(I_a)` Decomposition & `p = c / ln n` Independent-Set Asymptotics:**
   - Exact identity `Var(I_a) = E[I_a] * ∑_{ℓ=2}^a C(a, ℓ) * C(n - a, a - ℓ) * (1 - p)^{C(a,2) - C(ℓ,2)} * (1 - (1 - p)^{C(ℓ,2)})`.
   - Explicit upper independence threshold `alphaPlus c n` matching Paper 13 Eq. `(eq:alpha-plus-def)`.
   - Sharp `Filter.atTop` asymptotics for `alphaPlus c n`, `q_p * alphaPlus c n`, `E[I_{alphaPlus}]`,
     `E[I_{alphaPlus + 1}] → 0`, and `Var(I_{alphaPlus}) / E[I_{alphaPlus}] → 1`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Elementary Real & Complex Analytic Inequalities -/

/-- Exact real cast of `a.choose 2`: `((a.choose 2 : ℕ) : ℝ) = a * (a - 1) / 2`. -/
theorem choose_two_cast (a : ℕ) :
    ((a.choose 2 : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  cases a with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : 2 ∣ (m + 1) * m := by
      simpa using (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hcast : (((m + 1) * m / 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div hdiv (by norm_num)]
      norm_num
    rw [hcast, Nat.cast_mul]
    push_cast
    ring

/-- `Real.log (1 - x) ≤ -x` for every `x < 1`. -/
theorem log_one_sub_le {x : ℝ} (hx : x < 1) : Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- `Real.log (1 + x) ≤ x` for every `-1 < x`. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Quadratic upper bound `Real.log (1 - x) ≤ -x - x ^ 2 / 2` for `0 ≤ x < 1`. -/
theorem log_one_sub_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - Real.log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (t ^ 2 / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ => -u - u ^ 2 / 2) (-1 - t) t := by
      have ha : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      exact ha.sub hb
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have hin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      exact hin.log ht1
    convert h1.sub h2 using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      positivity
  have h0x : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0x
  dsimp only [f] at h0x
  linarith

/-- Quadratic lower bound `-x - x ^ 2 ≤ Real.log (1 - x)` for `0 ≤ x ≤ 1 / 2`. -/
theorem le_log_one_sub_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + (t + t ^ 2)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have hin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      exact hin.log ht1
    have h2 : HasDerivAt (fun u : ℝ => u + u ^ 2) (1 + 2 * t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hasDerivAt_id t).add hp
    convert h1.add h2 using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have h12 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
      have ht0 : 0 ≤ t := ht.1.le
      positivity
  have h0x : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0x
  dsimp only [g] at h0x
  linarith

/-- Quadratic lower bound `x - x ^ 2 / 2 ≤ Real.log (1 + x)` for `0 ≤ x`. -/
theorem le_log_one_add_quad {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hin : HasDerivAt (fun u : ℝ => 1 + u) 1 t :=
        (hasDerivAt_id t).const_add (1 : ℝ)
      exact hin.log ht1
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      exact (hasDerivAt_id t).sub hb
    convert h1.sub h2 using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hh_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hpos : 0 < 1 + t := by linarith [ht.1]
      positivity
  have h0x : h 0 ≤ h x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0x
  dsimp only [h] at h0x
  linarith

private lemma sin_le_id_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  let f : ℝ → ℝ := fun s => s - Real.sin s
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun s _ => ?_)
    have hd : HasDerivAt f (1 - Real.cos s) s := (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    rw [hd.deriv]; linarith [Real.cos_le_one s]
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [f] at h0; simp at h0; linarith

private lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun s hs => ?_)
    rw [interior_Icc] at hs
    have hd : HasDerivAt f (s - Real.sin s) s := by
      have h2 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const (2 : ℝ)) using 1
        ring
      convert (Real.hasDerivAt_cos s).sub h2 using 1; ring
    rw [hd.deriv]; linarith [sin_le_id_nonneg hs.1.le]
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [f] at h0; simp at h0; linarith

private lemma id_sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun s hs => ?_)
    rw [interior_Icc] at hs
    have hd : HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := by
      have hb : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (s ^ 2 / 2) s := by
        convert (hasDerivAt_pow 3 s).div_const (6 : ℝ) using 1; ring
      exact (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub hb)
    rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos hs.1.le]
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [f] at h0; simp at h0; linarith

private lemma cos_le_one_sub_sq_add_fourth {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let f : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun s hs => ?_)
    rw [interior_Icc] at hs
    have hd : HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const (2 : ℝ)) using 1
        ring
      have hb : HasDerivAt (fun r : ℝ => r ^ 4 / 24) (s ^ 3 / 6) s := by
        convert (hasDerivAt_pow 4 s).div_const (24 : ℝ) using 1; ring
      convert (ha.add hb).sub (Real.hasDerivAt_cos s) using 1; ring
    rw [hd.deriv]; linarith [id_sub_cube_div_six_le_sin hs.1.le]
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [f] at h0; simp at h0; linarith

/-- Elementary real cosine quartic Taylor remainder bound `|cos x - (1 - x^2 / 2)| ≤ |x|^4 / 24`. -/
theorem abs_cos_sub_one_add_sq_div_two_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24 := by
  have h1 := one_sub_sq_div_two_le_cos (abs_nonneg x)
  have h2 := cos_le_one_sub_sq_add_fourth (abs_nonneg x)
  rw [Real.cos_abs, sq_abs] at h1 h2
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Elementary real sine cubic remainder bound `|sin x - x| ≤ |x|^3 / 6`. -/
theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (by linarith [sin_le_id_nonneg hx])]
    linarith [id_sub_cube_div_six_le_sin hx]
  · have hnx : 0 ≤ -x := by linarith
    have h1 := sin_le_id_nonneg hnx
    have h2 := id_sub_cube_div_six_le_sin hnx
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hx, abs_of_nonneg (by linarith)]
    linarith

/-- Elementary complex exponential quadratic Taylor remainder:
`‖Complex.exp (Complex.I * x) - (1 + Complex.I * x - x^2 / 2)‖ ≤ |x|^3 / 3` for all `x : ℝ`. -/
theorem norm_cexp_I_mul_sub_quad_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)‖
      ≤ |x| ^ 3 / 3 := by
  set z : ℂ := Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  have hre : z.re = Real.cos x - (1 - x ^ 2 / 2) := by
    dsimp only [z]
    rw [Complex.sub_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    simp [sq]
  have him : z.im = Real.sin x - x := by
    dsimp only [z]
    rw [Complex.sub_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp [sq]
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := by
    have h1 : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
    rw [h1]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg z.re, abs_nonneg z.im, sq_abs z.re, sq_abs z.im]
  have him_le : |z.im| ≤ |x| ^ 3 / 6 := by rw [him]; exact abs_sin_sub_le x
  have hre_le : |z.re| ≤ |x| ^ 3 / 6 := by
    rw [hre]
    by_cases hx4 : |x| ≤ 4
    · calc
        |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24 := abs_cos_sub_one_add_sq_div_two_le x
        _ = |x| ^ 3 * |x| / 24 := by ring
        _ ≤ |x| ^ 3 * 4 / 24 := by
            have : 0 ≤ |x| ^ 3 := by positivity
            nlinarith
        _ = |x| ^ 3 / 6 := by ring
    · push Not at hx4
      have hcos_le : |Real.cos x - (1 - x ^ 2 / 2)| ≤ 2 + |x| ^ 2 / 2 := by
        have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
        have hrew : Real.cos x - (1 - x ^ 2 / 2) = (Real.cos x - 1) + x ^ 2 / 2 := by ring
        rw [hrew]
        have htri := abs_add_le (Real.cos x - 1) (x ^ 2 / 2)
        have hsub : |Real.cos x - 1| ≤ |Real.cos x| + 1 := by
          simpa using abs_sub (Real.cos x) 1
        have hsq : |x ^ 2 / 2| = |x| ^ 2 / 2 := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2), sq_abs]
        linarith
      have hx_pos : 0 ≤ |x| := abs_nonneg x
      nlinarith [sq_nonneg (|x| - 4)]
  linarith

/-- Telescoping complex power difference bound:
`‖z ^ k - w ^ k‖ ≤ k * (max ‖z‖ ‖w‖) ^ (k - 1) * ‖z - w‖`. -/
theorem norm_pow_sub_pow_le (z w : ℂ) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * (max ‖z‖ ‖w‖) ^ (k - 1) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · set M := max ‖z‖ ‖w‖
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg z) (le_max_left _ _)
      have hzM : ‖z‖ ≤ M := le_max_left _ _
      have hwM : ‖w‖ ≤ M := le_max_right _ _
      have hsplit : z ^ (k + 2) - w ^ (k + 2)
          = z * (z ^ (k + 1) - w ^ (k + 1)) + (z - w) * w ^ (k + 1) := by ring
      rw [hsplit]
      have htri := norm_add_le (z * (z ^ (k + 1) - w ^ (k + 1))) ((z - w) * w ^ (k + 1))
      rw [norm_mul, norm_mul, norm_pow] at htri
      have h1 : ‖z‖ * ‖z ^ (k + 1) - w ^ (k + 1)‖
          ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖z - w‖) := by
        have hih : ‖z ^ (k + 1) - w ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖z - w‖ := by
          simpa [M] using ih
        exact mul_le_mul hzM hih (norm_nonneg _) hM_nn
      have h2 : ‖z - w‖ * ‖w‖ ^ (k + 1) ≤ ‖z - w‖ * M ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwM _) (norm_nonneg _)
      have hsimp : M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖z - w‖) + ‖z - w‖ * M ^ (k + 1)
          = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖z - w‖ := by
        push_cast; rw [pow_succ]; ring
      have hsum_le : ‖z‖ * ‖z ^ (k + 1) - w ^ (k + 1)‖ + ‖z - w‖ * ‖w‖ ^ (k + 1)
          ≤ ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖z - w‖ := by
        linarith
      convert le_trans htri hsum_le using 1
      push_cast; ring

/-! ### Part 2: Robbins / Stirling Two-Sided Factorial, Binomial, & Hypergeometric Bounds -/

/-- **Robbins' Exact Upper Bound on `log (stirlingSeq n)`:**
For every `n ≥ 1`, `log (stirlingSeq n) - log (√π) ≤ 1 / (12 * n)`. -/
theorem log_stirlingSeq_sub_log_sqrt_pi_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have htel : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m))
        ≤ 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
      have hnm1_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) + 1 := by positivity
      have hfrac : (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1))
          = 1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * (((n + m + 1 : ℕ) : ℝ))) := by
        push_cast
        field_simp [ne_of_gt hnm_pos, ne_of_gt hnm1_pos]
        ring
      have hadd : n + (m + 1) = n + m + 1 := by omega
      rw [hadd]
      linarith
  have hlim_lhs :
      Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hcomp : Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      have := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
      simpa [Function.comp_def, Nat.add_comm] using this
    exact tendsto_const_nhds.sub (hcomp.log (by positivity))
  have hlim_rhs :
      Tendsto (fun m : ℕ => 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)))
        atTop (𝓝 (1 / (12 * (n : ℝ)))) := by
    have hinv : Tendsto (fun m : ℕ => 1 / (12 * ((n + m : ℕ) : ℝ))) atTop (𝓝 0) := by
      have htop : Tendsto (fun m : ℕ => 12 * ((n + m : ℕ) : ℝ)) atTop atTop := by
        have hnat : Tendsto (fun m : ℕ => ((n + m : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n |>.congr (fun m => Nat.add_comm m n))
        exact hnat.const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop htop
    simpa using tendsto_const_nhds.sub hinv
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall htel)

/-- **Robbins' Sharp Upper Bound on `log n!`:**
For every `n ≥ 1`, `log n! ≤ n * log n - n + log n / 2 + log (2 * π) / 2 + 1 / (12 * n)`. -/
theorem log_factorial_le_robbins {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ)
      ≤ (n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2
        + 1 / (12 * (n : ℝ)) := by
  have hrob := log_stirlingSeq_sub_log_sqrt_pi_le hn
  rw [Stirling.log_stirlingSeq_formula] at hrob
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < 2 := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog_div : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  have hlog_2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (ne_of_gt h2_pos) (ne_of_gt hn_pos)
  have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (ne_of_gt h2_pos) (ne_of_gt hpi_pos)
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
    Real.log_sqrt hpi_pos.le
  rw [hlog_div, hlog_2n, hlog_sqrt] at hrob
  linarith

/-- **Robbins' Sharp Upper Bound on `n!`:**
For every `n ≥ 1`, `n! ≤ exp (1 / (12 * n)) * √(2 * π * n) * (n / e) ^ n`. -/
theorem factorial_le_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ)
      ≤ Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hlog := log_factorial_le_robbins hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrhs_pos : (0 : ℝ) < Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * n)
      * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hlog_rhs :
      Real.log (Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * n)
          * ((n : ℝ) / Real.exp 1) ^ n)
        = (n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2
          + 1 / (12 * (n : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) (ne_of_gt hn_pos),
      Real.log_pow, Real.log_div (ne_of_gt hn_pos) (by positivity), Real.log_exp]
    ring
  rw [← hlog_rhs] at hlog
  exact (Real.log_le_log_iff hfac_pos hrhs_pos).mp hlog

/-- Elementary falling-factorial upper bound `C(n, a) ≤ n^a / a!`. -/
theorem choose_le_pow_div_factorial (n a : ℕ) :
    (n.choose a : ℝ) ≤ (n : ℝ) ^ a / (a.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  rw [le_div_iff₀ hfac_pos]
  have hnat : n.choose a * a.factorial ≤ n ^ a := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n a
  exact_mod_cast hnat

/-- Clean falling-factorial lower bound `(n - a)^a ≤ n.descFactorial a` for `a ≤ n`. -/
theorem pow_sub_le_descFactorial (n : ℕ) : ∀ a : ℕ, a ≤ n → (n - a) ^ a ≤ n.descFactorial a := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : (n - (a + 1)) ^ a ≤ (n - a) ^ a := Nat.pow_le_pow_left (by omega) a
    have h2 : (n - a) ^ a ≤ n.descFactorial a := ih (by omega)
    have h3 : n - (a + 1) ≤ n - a := by omega
    calc
      (n - (a + 1)) ^ a * (n - (a + 1))
          ≤ n.descFactorial a * (n - a) := Nat.mul_le_mul (h1.trans h2) h3
      _ = (n - a) * n.descFactorial a := Nat.mul_comm _ _

/-- Elementary falling-factorial lower bound `(n - a)^a / a! ≤ C(n, a)` for `a ≤ n`. -/
theorem pow_sub_div_factorial_le_choose {n a : ℕ} (ha : a ≤ n) :
    ((n - a : ℕ) : ℝ) ^ a / (a.factorial : ℝ) ≤ (n.choose a : ℝ) := by
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  rw [div_le_iff₀ hfac_pos]
  have hnat : (n - a) ^ a ≤ n.choose a * a.factorial := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_sub_le_descFactorial n a ha
  exact_mod_cast hnat

/-- Elementary factorial ratio bound `a! ≤ a ^ ℓ * (a - ℓ)!` for `ℓ ≤ a`. -/
theorem factorial_le_pow_mul_factorial_sub (a : ℕ) :
    ∀ ℓ : ℕ, ℓ ≤ a → a.factorial ≤ a ^ ℓ * (a - ℓ).factorial := by
  intro ℓ
  induction ℓ with
  | zero => intro _; simp
  | succ ℓ ih =>
    intro hℓ
    have hsub : a - ℓ = (a - (ℓ + 1)) + 1 := by omega
    have hfac_eq : (a - ℓ).factorial = (a - ℓ) * (a - (ℓ + 1)).factorial := by
      rw [hsub, Nat.factorial_succ]
    calc
      a.factorial ≤ a ^ ℓ * (a - ℓ).factorial := ih (by omega)
      _ = a ^ ℓ * ((a - ℓ) * (a - (ℓ + 1)).factorial) := by rw [hfac_eq]
      _ ≤ a ^ ℓ * (a * (a - (ℓ + 1)).factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le a ℓ))
      _ = a ^ (ℓ + 1) * (a - (ℓ + 1)).factorial := by rw [pow_succ]; ring

/-- Stirling upper bound on `C(n, a)` for `a ≥ 1`:
`C(n, a) ≤ (e * n / a) ^ a / √(2 * π * a)`. -/
theorem choose_le_stirling (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (n.choose a : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a / Real.sqrt (2 * Real.pi * a) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hst := Stirling.le_factorial_stirling a
  have hst_pos : 0 < Real.sqrt (2 * Real.pi * a) * ((a : ℝ) / Real.exp 1) ^ a := by positivity
  calc
    (n.choose a : ℝ) ≤ (n : ℝ) ^ a / (a.factorial : ℝ) := choose_le_pow_div_factorial n a
    _ ≤ (n : ℝ) ^ a / (Real.sqrt (2 * Real.pi * a) * ((a : ℝ) / Real.exp 1) ^ a) :=
      div_le_div_of_nonneg_left (by positivity) hst_pos hst
    _ = (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a / Real.sqrt (2 * Real.pi * a) := by
      rw [div_pow, div_pow, mul_pow]
      field_simp [ne_of_gt ha_pos, ne_of_gt (Real.exp_pos 1),
        ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi * a))]

/-- Logarithmic Stirling upper bound on `log C(n, a)` for `1 ≤ a ≤ n`:
`log C(n, a) ≤ a * (log n - log a + 1) - log (2 * π * a) / 2`. -/
theorem log_choose_le_stirling {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Real.log (n.choose a : ℝ)
      ≤ (a : ℝ) * (Real.log n - Real.log a + 1) - Real.log (2 * Real.pi * a) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans ha han
    positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos han)
  have hle := choose_le_stirling n ha
  have hlog := Real.log_le_log hch_pos hle
  have hrhs :
      Real.log ((Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a / Real.sqrt (2 * Real.pi * a))
        = (a : ℝ) * (Real.log n - Real.log a + 1) - Real.log (2 * Real.pi * a) / 2 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_div (by positivity) (ne_of_gt ha_pos),
      Real.log_mul (by positivity) (ne_of_gt hn_pos),
      Real.log_exp, Real.log_sqrt (by positivity)]
    ring
  linarith

/-- Logarithmic Robbins lower bound on `log C(n, a)` for `1 ≤ a < n`:
`a * (log (n - a) - log a + 1) - log (2 * π * a) / 2 - 1 / (12 * a) ≤ log C(n, a)`. -/
theorem le_log_choose_robbins {n a : ℕ} (ha : 1 ≤ a) (han : a < n) :
    (a : ℝ) * (Real.log ((n - a : ℕ) : ℝ) - Real.log a + 1)
        - Real.log (2 * Real.pi * a) / 2 - 1 / (12 * (a : ℝ))
      ≤ Real.log (n.choose a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by
    have : 0 < n - a := by omega
    exact Nat.cast_pos.mpr this
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hge := pow_sub_div_factorial_le_choose (le_of_lt han)
  have hlog := Real.log_le_log (by positivity) hge
  rw [Real.log_div (by positivity) (ne_of_gt hfac_pos), Real.log_pow] at hlog
  have hrob := log_factorial_le_robbins ha
  have hlog_2pia : Real.log (2 * Real.pi * a) = Real.log (2 * Real.pi) + Real.log a :=
    Real.log_mul (by positivity) (ne_of_gt ha_pos)
  linarith

/-- **Exact Finite Hypergeometric Upper Bound (bridging `G(n, m)` to `G(n, p)`):**
For all `N, m, F : ℕ` with `m ≤ N` and `1 ≤ N`:
`C(N - F, m) / C(N, m) ≤ (1 - m / N) ^ F`. -/
theorem choose_sub_div_choose_le_pow {N m : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    ∀ F : ℕ, ((N - F).choose m : ℝ) / (N.choose m : ℝ) ≤ (1 - (m : ℝ) / (N : ℝ)) ^ F := by
  intro F
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1m_nn : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
    rw [sub_nonneg, div_le_one hN_pos]
    exact hmN
  by_cases hFm : N - F < m
  · rw [Nat.choose_eq_zero_of_lt hFm, Nat.cast_zero, zero_div]
    exact pow_nonneg h1m_nn F
  · push Not at hFm
    induction F with
    | zero =>
      simp only [Nat.sub_zero, pow_zero]
      have hpos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
      rw [div_self (ne_of_gt hpos)]
    | succ F ih =>
      have hFm' : m ≤ N - F := by omega
      have hstep_nat : (N - (F + 1)).choose m * (N - F) = (N - F).choose m * (N - F - m) := by
        set a := N - (F + 1)
        have hk : N - F = a + 1 := by omega
        have hma : m ≤ a := by omega
        rw [hk]
        have hsym1 : a.choose m = a.choose (a - m) := (Nat.choose_symm hma).symm
        have hsym2 : (a + 1).choose m = (a + 1).choose (a + 1 - m) :=
          (Nat.choose_symm (by omega)).symm
        have heq_sub : a + 1 - m = (a - m) + 1 := by omega
        rw [hsym1, hsym2, heq_sub]
        have h3 : (a + 1) * a.choose (a - m) = (a + 1).choose (a - m + 1) * (a - m + 1) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le a m)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : a - m + 1 ≤ a + 1)
          have hsub_eq : a + 1 - (a - m + 1) = a - (a - m) := by omega
          rw [hsub_eq, Nat.factorial_succ a, Nat.factorial_succ (a - m)] at hf2
          have hpos : 0 < (a - m).factorial * (a - (a - m)).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc
            (a + 1) * a.choose (a - m) * ((a - m).factorial * (a - (a - m)).factorial)
                = (a + 1) * (a.choose (a - m) * (a - m).factorial * (a - (a - m)).factorial) := by ring
            _ = (a + 1) * a.factorial := by rw [hf1]
            _ = (a + 1).choose (a - m + 1) * ((a - m + 1) * (a - m).factorial) * (a - (a - m)).factorial := hf2.symm
            _ = (a + 1).choose (a - m + 1) * (a - m + 1) * ((a - m).factorial * (a - (a - m)).factorial) := by ring
        linarith
      have hNF_pos : (0 : ℝ) < ((N - F : ℕ) : ℝ) := by
        have : 0 < N - F := by omega
        exact Nat.cast_pos.mpr this
      have hNm_pos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
      have hstep_real :
          ((N - (F + 1)).choose m : ℝ) / (N.choose m : ℝ)
            = ((N - F).choose m : ℝ) / (N.choose m : ℝ)
                * (((N - F - m : ℕ) : ℝ) / ((N - F : ℕ) : ℝ)) := by
        have hcast : ((N - (F + 1)).choose m : ℝ) * ((N - F : ℕ) : ℝ)
            = ((N - F).choose m : ℝ) * ((N - F - m : ℕ) : ℝ) := by exact_mod_cast hstep_nat
        field_simp [ne_of_gt hNm_pos, ne_of_gt hNF_pos]
        linarith
      have hfrac_le : ((N - F - m : ℕ) : ℝ) / ((N - F : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ) := by
        have hcast1 : ((N - F - m : ℕ) : ℝ) = ((N - F : ℕ) : ℝ) - (m : ℝ) := Nat.cast_sub hFm'
        have hNF_le : ((N - F : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N F
        rw [hcast1, sub_div, div_self (ne_of_gt hNF_pos)]
        have hdiv_ge : (m : ℝ) / (N : ℝ) ≤ (m : ℝ) / ((N - F : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hNF_pos hNF_le
        linarith
      rw [hstep_real, pow_succ]
      exact mul_le_mul (ih hFm') hfrac_le (by positivity) (pow_nonneg h1m_nn F)

/-! ### Part 3: Exact Binomial Edge-Count Moments, Chebyshev, & Chernoff on `SimpleGraph (Fin n)` -/

/-- Exact expectation of subset cardinality under `powersetExp S p`. -/
theorem powersetExp_card {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    powersetExp S p (fun T => (T.card : ℝ)) = p * (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    rw [powersetExp_insert ha, ih, Finset.card_insert_of_notMem ha]
    have hshift :
        powersetExp S p (fun T => ((insert a T).card : ℝ))
          = powersetExp S p (fun T => (T.card : ℝ)) + 1 := by
      have h1 : ∀ T ∈ S.powerset, ((insert a T).card : ℝ) = (T.card : ℝ) + 1 := by
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]
      calc
        powersetExp S p (fun T => ((insert a T).card : ℝ))
            = ∑ T ∈ S.powerset, bernoulliWeight S p T * ((T.card : ℝ) + 1) := by
              unfold powersetExp
              refine Finset.sum_congr rfl fun T hT => ?_
              dsimp only
              rw [h1 T hT]
        _ = (∑ T ∈ S.powerset, bernoulliWeight S p T * (T.card : ℝ))
              + ∑ T ∈ S.powerset, bernoulliWeight S p T := by
              simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        _ = powersetExp S p (fun T => (T.card : ℝ)) + 1 := by
              rw [sum_bernoulliWeight]; rfl
    rw [hshift, ih]
    push_cast
    ring

/-- Exact variance of subset cardinality under `powersetExp S p`. -/
theorem powersetExp_card_var {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    powersetExp S p (fun T => ((T.card : ℝ) - p * (S.card : ℝ)) ^ 2)
      = p * (1 - p) * (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    rw [powersetExp_insert ha, Finset.card_insert_of_notMem ha]
    let d : Finset α → ℝ := fun T => (T.card : ℝ) - p * (S.card : ℝ)
    have hzero : powersetExp S p d = 0 := by
      calc
        powersetExp S p d
            = powersetExp S p (fun T => (T.card : ℝ))
                - (p * (S.card : ℝ)) * ∑ T ∈ S.powerset, bernoulliWeight S p T := by
              unfold powersetExp d
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun T _ => by ring
        _ = 0 := by rw [powersetExp_card, sum_bernoulliWeight, mul_one, sub_self]
    have hsum1 :
        powersetExp S p (fun T => ((T.card : ℝ) - p * ((S.card + 1 : ℕ) : ℝ)) ^ 2)
          = powersetExp S p (fun T => (d T) ^ 2) + p ^ 2 := by
      calc
        powersetExp S p (fun T => ((T.card : ℝ) - p * ((S.card + 1 : ℕ) : ℝ)) ^ 2)
            = ∑ T ∈ S.powerset, bernoulliWeight S p T *
                ((d T) ^ 2 - 2 * p * d T + p ^ 2) := by
              unfold powersetExp
              refine Finset.sum_congr rfl fun T _ => ?_
              dsimp only [d]; push_cast; ring
        _ = powersetExp S p (fun T => (d T) ^ 2)
              - 2 * p * powersetExp S p d
              + p ^ 2 * ∑ T ∈ S.powerset, bernoulliWeight S p T := by
              unfold powersetExp
              simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.mul_sum]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun T _ => by ring
              · refine Finset.sum_congr rfl fun T _ => by ring
        _ = powersetExp S p (fun T => (d T) ^ 2) + p ^ 2 := by
              rw [hzero, sum_bernoulliWeight]; ring
    have hsum2 :
        powersetExp S p (fun T => (((insert a T).card : ℝ) - p * ((S.card + 1 : ℕ) : ℝ)) ^ 2)
          = powersetExp S p (fun T => (d T) ^ 2) + (1 - p) ^ 2 := by
      calc
        powersetExp S p (fun T => (((insert a T).card : ℝ) - p * ((S.card + 1 : ℕ) : ℝ)) ^ 2)
            = ∑ T ∈ S.powerset, bernoulliWeight S p T *
                ((d T) ^ 2 + 2 * (1 - p) * d T + (1 - p) ^ 2) := by
              unfold powersetExp
              refine Finset.sum_congr rfl fun T hT => ?_
              dsimp only [d]
              have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
              rw [Finset.card_insert_of_notMem haT]
              push_cast; ring
        _ = powersetExp S p (fun T => (d T) ^ 2)
              + 2 * (1 - p) * powersetExp S p d
              + (1 - p) ^ 2 * ∑ T ∈ S.powerset, bernoulliWeight S p T := by
              unfold powersetExp
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun T _ => by ring
              · refine Finset.sum_congr rfl fun T _ => by ring
        _ = powersetExp S p (fun T => (d T) ^ 2) + (1 - p) ^ 2 := by
              rw [hzero, sum_bernoulliWeight]; ring
    rw [hsum1, hsum2]
    change (1 - p) * (powersetExp S p (fun T => ((T.card : ℝ) - p * (S.card : ℝ)) ^ 2) + p ^ 2)
      + p * (powersetExp S p (fun T => ((T.card : ℝ) - p * (S.card : ℝ)) ^ 2) + (1 - p) ^ 2) = _
    rw [ih]
    push_cast
    ring

/-- Exact exponential MGF of subset cardinality under `powersetExp S p`:
`E[exp (θ * |T|)] = (1 - p + p * exp θ) ^ |S|`. -/
theorem powersetExp_exp_card {α : Type*} [DecidableEq α] (S : Finset α) (p θ : ℝ) :
    powersetExp S p (fun T => Real.exp (θ * (T.card : ℝ)))
      = (1 - p + p * Real.exp θ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    rw [powersetExp_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hshift :
        powersetExp S p (fun T => Real.exp (θ * ((insert a T).card : ℝ)))
          = Real.exp θ * powersetExp S p (fun T => Real.exp (θ * (T.card : ℝ))) := by
      unfold powersetExp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        Real.exp_add]
      ring
    rw [hshift, ih]
    ring

/-- Exact expected edge count of `G ~ G(n, p)`: `E[e(G)] = p * C(n, 2)`. -/
theorem gnpExp_edgeCard (n : ℕ) (p : ℝ) :
    gnpExp n p (fun G => (G.edgeFinset.card : ℝ)) = p * (n.choose 2 : ℝ) := by
  rw [gnpExp_eq_powersetExp]
  have hcongr :
      powersetExp (edgePairs n) p (fun E => ((graphOfFinset E).edgeFinset.card : ℝ))
        = powersetExp (edgePairs n) p (fun E => (E.card : ℝ)) := by
    unfold powersetExp
    refine Finset.sum_congr rfl fun E hE => ?_
    dsimp only
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE)]
  rw [hcongr, powersetExp_card, card_edgePairs]

/-- Exact edge-count variance of `G ~ G(n, p)`: `Var(e(G)) = p * (1 - p) * C(n, 2)`. -/
theorem gnpVar_edgeCard (n : ℕ) (p : ℝ) :
    gnpVar n p (fun G => (G.edgeFinset.card : ℝ)) = p * (1 - p) * (n.choose 2 : ℝ) := by
  unfold gnpVar gnpCov
  simp_rw [gnpExp_edgeCard, ← sq]
  rw [gnpExp_eq_powersetExp]
  have hcongr :
      powersetExp (edgePairs n) p
          (fun E => (((graphOfFinset E).edgeFinset.card : ℝ) - p * (n.choose 2 : ℝ)) ^ 2)
        = powersetExp (edgePairs n) p
          (fun E => ((E.card : ℝ) - p * ((edgePairs n).card : ℝ)) ^ 2) := by
    unfold powersetExp
    refine Finset.sum_congr rfl fun E hE => ?_
    dsimp only
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE), card_edgePairs]
  rw [hcongr, powersetExp_card_var, card_edgePairs]

/-- Exact edge-count exponential MGF in `G(n, p)`:
`E[exp (θ * e(G))] = (1 - p + p * exp θ) ^ C(n, 2)`. -/
theorem gnpExp_exp_edgeCard (n : ℕ) (p θ : ℝ) :
    gnpExp n p (fun G => Real.exp (θ * (G.edgeFinset.card : ℝ)))
      = (1 - p + p * Real.exp θ) ^ (n.choose 2) := by
  rw [gnpExp_eq_powersetExp]
  have hcongr :
      powersetExp (edgePairs n) p (fun E => Real.exp (θ * ((graphOfFinset E).edgeFinset.card : ℝ)))
        = powersetExp (edgePairs n) p (fun E => Real.exp (θ * (E.card : ℝ))) := by
    unfold powersetExp
    refine Finset.sum_congr rfl fun E hE => ?_
    dsimp only
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE)]
  rw [hcongr, powersetExp_exp_card, card_edgePairs]

/-- **Chebyshev's Inequality in `G(n, p)`:**
For any `f : SimpleGraph (Fin n) → ℝ` and `t > 0`,
`P(|f(G) - E[f]| ≥ t) ≤ Var(f) / t^2`. -/
theorem gnpProb_chebyshev {n : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (f : SimpleGraph (Fin n) → ℝ) :
    gnpProb n p (fun G => t ≤ |f G - gnpExp n p f|) ≤ gnpVar n p f / t ^ 2 := by
  have hsub :
      gnpProb n p (fun G => t ≤ |f G - gnpExp n p f|)
        ≤ gnpProb n p (fun G => t ^ 2 ≤ (f G - gnpExp n p f) ^ 2) := by
    refine gnpProb_mono hp0 hp1 fun G hG => ?_
    have hsq := pow_le_pow_left₀ ht.le hG 2
    rwa [sq_abs] at hsq
  have hm := gnpExp_markov (n := n) hp0 hp1 (pow_pos ht 2)
    (fun G => (f G - gnpExp n p f) ^ 2) (fun G => sq_nonneg _)
  have hvar : gnpExp n p (fun G => (f G - gnpExp n p f) ^ 2) = gnpVar n p f := by
    unfold gnpVar gnpCov
    congr 1; funext G; ring
  rw [hvar] at hm
  exact le_trans hsub hm

/-- **Chebyshev Edge-Count Concentration Directly on `SimpleGraph (Fin n)`:**
`P(|e(G) - p * C(n, 2)| ≥ t) ≤ p * (1 - p) * C(n, 2) / t^2`. -/
theorem gnpProb_edgeCard_dev_chebyshev {n : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    gnpProb n p (fun G => t ≤ |(G.edgeFinset.card : ℝ) - p * (n.choose 2 : ℝ)|)
      ≤ p * (1 - p) * (n.choose 2 : ℝ) / t ^ 2 := by
  have h := gnpProb_chebyshev hp0 hp1 ht (fun G : SimpleGraph (Fin n) => (G.edgeFinset.card : ℝ))
  rwa [gnpExp_edgeCard, gnpVar_edgeCard] at h

/-- **Upper Chernoff Bound for Edge Count in `G(n, p)`:**
For any `θ > 0` and threshold `u : ℝ`,
`P(e(G) ≥ u) ≤ exp(-θ * u) * (1 - p + p * exp θ)^{C(n, 2)}`. -/
theorem gnpProb_edgeCard_upper_chernoff {n : ℕ} {p θ u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 < θ) :
    gnpProb n p (fun G => u ≤ (G.edgeFinset.card : ℝ))
      ≤ Real.exp (-θ * u) * (1 - p + p * Real.exp θ) ^ (n.choose 2) := by
  have hsub :
      gnpProb n p (fun G => u ≤ (G.edgeFinset.card : ℝ))
        ≤ gnpProb n p (fun G => Real.exp (θ * u) ≤ Real.exp (θ * (G.edgeFinset.card : ℝ))) := by
    refine gnpProb_mono hp0 hp1 fun G hG => ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG hθ.le)
  have hm := gnpExp_markov (n := n) hp0 hp1 (Real.exp_pos (θ * u))
    (fun G => Real.exp (θ * (G.edgeFinset.card : ℝ))) (fun _ => (Real.exp_pos _).le)
  rw [gnpExp_exp_edgeCard, div_eq_inv_mul, ← Real.exp_neg, neg_mul_eq_neg_mul] at hm
  exact le_trans hsub hm

/-- **Lower Chernoff Bound for Edge Count in `G(n, p)`:**
For any `θ > 0` and threshold `u : ℝ`,
`P(e(G) ≤ u) ≤ exp(θ * u) * (1 - p + p * exp (-θ))^{C(n, 2)}`. -/
theorem gnpProb_edgeCard_lower_chernoff {n : ℕ} {p θ u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 < θ) :
    gnpProb n p (fun G => (G.edgeFinset.card : ℝ) ≤ u)
      ≤ Real.exp (θ * u) * (1 - p + p * Real.exp (-θ)) ^ (n.choose 2) := by
  have hsub :
      gnpProb n p (fun G => (G.edgeFinset.card : ℝ) ≤ u)
        ≤ gnpProb n p (fun G => Real.exp (-θ * u) ≤ Real.exp (-θ * (G.edgeFinset.card : ℝ))) := by
    refine gnpProb_mono hp0 hp1 fun G hG => ?_
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hm := gnpExp_markov (n := n) hp0 hp1 (Real.exp_pos (-θ * u))
    (fun G => Real.exp (-θ * (G.edgeFinset.card : ℝ))) (fun _ => (Real.exp_pos _).le)
  rw [gnpExp_exp_edgeCard, div_eq_inv_mul, ← Real.exp_neg, show -(-θ * u) = θ * u by ring] at hm
  exact le_trans hsub hm

/-- **Asymptotic Typical Edge-Count Window Concentration (`P(e(G) ∈ M) → 1`):**
For any edge probability sequence `p : ℕ → ℝ` eventually in `(0, 1)` and any `ω : ℕ → ℝ`
tending to `∞`, the edge count of `G(n, p n)` lies inside
`|e(G) - p(n) * C(n, 2)| ≤ ω(n) * √(p(n) * (1 - p(n)) * C(n, 2))` with high probability. -/
theorem tendsto_gnpProb_edgeCard_window (p ω : ℕ → ℝ)
    (hp0 : ∀ᶠ n in atTop, 0 < p n) (hp1 : ∀ᶠ n in atTop, p n < 1)
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n : ℕ =>
        gnpProb n (p n)
          (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
      atTop (𝓝 1) := by
  have hlo : ∀ᶠ n in atTop,
      1 - (ω n)⁻¹ ^ 2
        ≤ gnpProb n (p n)
            (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) := by
    filter_upwards [hp0, hp1, hω.eventually_gt_atTop 0, eventually_ge_atTop 2] with n h0 h1 hωpos hn2
    set V := p n * (1 - p n) * (n.choose 2 : ℝ)
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have hV_pos : 0 < V := by
      dsimp only [V]
      have : 0 < 1 - p n := by linarith
      positivity
    set t := ω n * Real.sqrt V
    have ht_pos : 0 < t := mul_pos hωpos (Real.sqrt_pos.mpr hV_pos)
    have hcompl := gnpProb_compl (n := n) (p n)
      (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ t)
    have hbad :
        gnpProb n (p n) (fun G => ¬ |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ t)
          ≤ gnpProb n (p n) (fun G => t ≤ |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|) :=
      gnpProb_mono h0.le h1.le fun G hG => le_of_lt (lt_of_not_ge hG)
    have hcheb := gnpProb_edgeCard_dev_chebyshev (n := n) h0.le h1.le ht_pos
    have hsimp : V / t ^ 2 = (ω n)⁻¹ ^ 2 := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt hV_pos.le]
      field_simp [ne_of_gt hV_pos, ne_of_gt hωpos]
    dsimp only [V] at hsimp
    linarith
  have hhi : ∀ᶠ n in atTop,
      gnpProb n (p n)
        (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) ≤ 1 := by
    filter_upwards [hp0, hp1] with n h0 h1
    exact gnpProb_le_one h0.le h1.le _
  have hlim_lo : Tendsto (fun n : ℕ => 1 - (ω n)⁻¹ ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (ω n)⁻¹ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (ω n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hω
      simpa using h0.pow 2
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

/-! ### Part 4: Exact Grouped `Var(I_a)` Overlap Identity & `p = c / ln n` Asymptotics -/

/-- Exact count of `a`-subsets `S₂ ⊆ Fin n` intersecting a fixed `a`-subset `S₁` in exactly `ℓ`
vertices: `C(a, ℓ) * C(n - a, a - ℓ)`. -/
theorem card_powersetCard_inter_card_eq {n a ℓ : ℕ} {S₁ : Finset (Fin n)} (hS₁ : S₁.card = a) :
    (((Finset.univ : Finset (Fin n)).powersetCard a).filter
        (fun S₂ => (S₁ ∩ S₂).card = ℓ)).card
      = a.choose ℓ * (n - a).choose (a - ℓ) := by
  by_cases hℓa : ℓ ≤ a
  · let D := (S₁.powersetCard ℓ) ×ˢ (((Finset.univ : Finset (Fin n)) \ S₁).powersetCard (a - ℓ))
    have hcard_D : D.card = a.choose ℓ * (n - a).choose (a - ℓ) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS₁,
        Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ, Fintype.card_fin, hS₁]
    rw [← hcard_D]
    symm
    refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
    · rintro ⟨A, B⟩ hp
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.mp (hp.2.1 hxB)).2 (hp.1.1 hxA)
      have hinter : S₁ ∩ (A ∪ B) = A := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1, hxA | hxB⟩
          · exact hxA
          · exact ((Finset.mem_sdiff.mp (hp.2.1 hxB)).2 hx1).elim
        · intro hxA
          exact ⟨hp.1.1 hxA, Or.inl hxA⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2]
        omega
      · rw [hinter, hp.1.2]
    · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      dsimp only at heq
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp₁ hp₂
      have hA : A₁ = A₂ := by
        have h1 : S₁ ∩ (A₁ ∪ B₁) = A₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx1, h⟩ => h.elim id (fun hxB => ((Finset.mem_sdiff.mp (hp₁.2.1 hxB)).2 hx1).elim),
            fun hxA => ⟨hp₁.1.1 hxA, Or.inl hxA⟩⟩
        have h2 : S₁ ∩ (A₂ ∪ B₂) = A₂ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx1, h⟩ => h.elim id (fun hxB => ((Finset.mem_sdiff.mp (hp₂.2.1 hxB)).2 hx1).elim),
            fun hxA => ⟨hp₂.1.1 hxA, Or.inl hxA⟩⟩
        rw [← h1, ← h2, heq]
      have hB : B₁ = B₂ := by
        have h1 : (A₁ ∪ B₁) \ S₁ = B₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hnx1⟩ => h.elim (fun hxA => (hnx1 (hp₁.1.1 hxA)).elim) id,
            fun hxB => ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hp₁.2.1 hxB)).2⟩⟩
        have h2 : (A₂ ∪ B₂) \ S₁ = B₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hnx1⟩ => h.elim (fun hxA => (hnx1 (hp₂.1.1 hxA)).elim) id,
            fun hxB => ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hp₂.2.1 hxB)).2⟩⟩
        rw [← h1, ← h2, heq]
      exact Prod.ext hA hB
    · intro S₂ hS₂
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₂
      refine ⟨(S₁ ∩ S₂, S₂ \ S₁), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_left, hS₂.2⟩, ⟨?_, ?_⟩⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨Finset.mem_univ x, hx.2⟩
        · rw [Finset.card_sdiff, hS₂.2, hS₂.1.2]
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
  · push Not at hℓa
    rw [Nat.choose_eq_zero_of_lt hℓa, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S₂ _ hcard
    have hle : (S₁ ∩ S₂).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
    omega

/-- **Exact Grouped `Var(I_a)` Overlap Identity in `G(n, p)`:**
`Var(I_a) = E[I_a] * ∑_{ℓ ∈ Icc 2 a} C(a, ℓ) * C(n - a, a - ℓ) * (1 - p)^{C(a, 2) - C(ℓ, 2)} * (1 - (1 - p)^{C(ℓ, 2)})`. -/
theorem gnpVar_indepSetCount_eq_exp_mul_sum_ell (n a : ℕ) (p : ℝ) :
    gnpVar n p (fun G => (indepSetCount G a : ℝ))
      = gnpExp n p (fun G => (indepSetCount G a : ℝ))
          * ∑ ℓ ∈ Finset.Icc 2 a,
              (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
                * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2)) := by
  rw [gnpVar_indepSetCount_eq_sum_overlap, gnpExp_indepSetCount]
  have hinner : ∀ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      ∑ S₂ ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter
          (fun S₂ => 2 ≤ (S₁ ∩ S₂).card),
        ((1 - p) ^ (2 * a.choose 2 - (S₁ ∩ S₂).card.choose 2) - (1 - p) ^ (2 * a.choose 2))
      = (1 - p) ^ (a.choose 2)
          * ∑ ℓ ∈ Finset.Icc 2 a,
              (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
                * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2)) := by
    intro S₁ hS₁
    have hS₁_card : S₁.card = a := (Finset.mem_powersetCard.mp hS₁).2
    have hpart :
        ((Finset.univ : Finset (Fin n)).powersetCard a).filter (fun S₂ => 2 ≤ (S₁ ∩ S₂).card)
          = (Finset.Icc 2 a).biUnion (fun ℓ =>
              ((Finset.univ : Finset (Fin n)).powersetCard a).filter (fun S₂ => (S₁ ∩ S₂).card = ℓ)) := by
      ext S₂
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨(S₁ ∩ S₂).card, ⟨h.2, ?_⟩, h.1, rfl⟩
        calc (S₁ ∩ S₂).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
        _ = a := hS₁_card
      · rintro ⟨ℓ, ⟨h2ℓ, _⟩, hmem, hcard⟩
        exact ⟨hmem, hcard ▸ h2ℓ⟩
    rw [hpart, Finset.sum_biUnion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓa : ℓ ≤ a := (Finset.mem_Icc.mp hℓ).2
      have hch_le : ℓ.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hℓa
      have hconst :
          ∑ S₂ ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter (fun S₂ => (S₁ ∩ S₂).card = ℓ),
              ((1 - p) ^ (2 * a.choose 2 - (S₁ ∩ S₂).card.choose 2) - (1 - p) ^ (2 * a.choose 2))
            = (((((Finset.univ : Finset (Fin n)).powersetCard a).filter
                (fun S₂ => (S₁ ∩ S₂).card = ℓ)).card : ℝ))
                * ((1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) - (1 - p) ^ (2 * a.choose 2)) := by
        trans (∑ _S₂ ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter (fun S₂ => (S₁ ∩ S₂).card = ℓ),
            ((1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) - (1 - p) ^ (2 * a.choose 2)))
        · exact Finset.sum_congr rfl fun S₂ hS₂ => by rw [(Finset.mem_filter.mp hS₂).2]
        · rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, card_powersetCard_inter_card_eq hS₁_card, Nat.cast_mul]
      have hpow1 : (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2)
          = (1 - p) ^ (a.choose 2) * (1 - p) ^ (a.choose 2 - ℓ.choose 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : (1 - p) ^ (2 * a.choose 2)
          = (1 - p) ^ (a.choose 2) * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - p) ^ (ℓ.choose 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow1, hpow2]
      ring
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S₂ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  ring

/-! ### Part 5: Asymptotic Scales & Independent-Set Threshold `α_+` at `p = c / ln n` -/

/-- The slowly growing threshold factor `ω(n) = min(ln ln n, (c / ln n)^{-1/4})` from Paper 13. -/
noncomputable def omegaSeq (c : ℝ) (n : ℕ) : ℝ :=
  min (Real.log (Real.log n)) ((c / Real.log n) ^ (-(1 : ℝ) / 4))

/-- The integer upper independence threshold `α_+(n) = max {a ≤ n | E[I_a] ≥ ω(n)⁻¹}`
matching Paper 13 Eq. `(eq:alpha-plus-def)` verbatim. -/
noncomputable def alphaPlus (c : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun a => (omegaSeq c n)⁻¹ ≤ gnpExp n (c / Real.log n) (fun G => (indepSetCount G a : ℝ)))).sup id

/-- `Real.log n → ∞` as `n → ∞`. -/
theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `Real.log (Real.log n) → ∞` as `n → ∞`. -/
theorem tendsto_log_log_nat_atTop : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

/-- `omegaSeq c n → ∞` as `n → ∞` for any `c > 0`. -/
theorem tendsto_omegaSeq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (omegaSeq c) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have h1 : ∀ᶠ n : ℕ in atTop, B ≤ Real.log (Real.log n) :=
    tendsto_log_log_nat_atTop.eventually_ge_atTop B
  have h2 : ∀ᶠ n : ℕ in atTop, B ≤ (c / Real.log n) ^ (-(1 : ℝ) / 4) := by
    have hinv : Tendsto (fun n : ℕ => (Real.log n / c) ^ ((1 : ℝ) / 4)) atTop atTop := by
      have hbase : Tendsto (fun n : ℕ => Real.log n / c) atTop atTop :=
        tendsto_log_nat_atTop.atTop_div_const hc
      exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp hbase
    filter_upwards [hinv.eventually_ge_atTop B, tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hB hlog
    have hrew : (c / Real.log n) ^ (-(1 : ℝ) / 4) = (Real.log n / c) ^ ((1 : ℝ) / 4) := by
      rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hrew]
    exact hB
  filter_upwards [h1, h2] with n hB1 hB2
  exact le_min hB1 hB2

/-- For any `c > 0`, `omegaSeq c n ≤ Real.log (Real.log n)` everywhere. -/
theorem omegaSeq_le_log_log (c : ℝ) (n : ℕ) :
    omegaSeq c n ≤ Real.log (Real.log n) :=
  min_le_left _ _

/-- Standard polylog-vs-power limit: `(Real.log n) ^ k / (n : ℝ) ^ α → 0` for any `k : ℕ` and `α > 0`. -/
theorem tendsto_log_pow_div_rpow_zero (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k / (n : ℝ) ^ α) atTop (𝓝 0) := by
  have h0 := isLittleO_log_rpow_rpow_atTop (k : ℝ) hα
  have h1 := h0.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  simp only [Function.comp_def, Real.rpow_natCast]

/-- Standard `log (log n) / log n → 0` limit. -/
theorem tendsto_log_log_div_log_zero :
    Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h1 := h0.comp tendsto_log_nat_atTop
  refine h1.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n _
  simp only [Function.comp_def, Real.rpow_one]

/-- Key properties of `alphaPlus c n` for all sufficiently large `n`:
`E[I_{α_+}] ≥ ω⁻¹` and `E[I_{α_+ + 1}] < ω⁻¹`. -/
theorem alphaPlus_spec_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      alphaPlus c n ≤ n
      ∧ (omegaSeq c n)⁻¹ ≤ gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
      ∧ gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ))
          < (omegaSeq c n)⁻¹ := by
  filter_upwards [(tendsto_omegaSeq_atTop hc).eventually_gt_atTop 1,
    tendsto_log_nat_atTop.eventually_gt_atTop (2 * c),
    eventually_ge_atTop 4] with n hω1 hlog hn4
  set p := c / Real.log n
  set S := (Finset.range (n + 1)).filter
    (fun a => (omegaSeq c n)⁻¹ ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)))
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [gnpExp_indepSetCount]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_eq_zero_of_lt (by omega : 0 < 2),
      pow_zero, mul_one]
    exact inv_le_one_of_one_le₀ hω1.le
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hmax_mem : alphaPlus c n ∈ S := by
    unfold alphaPlus
    rcases Finset.exists_mem_eq_sup S hS_ne id with ⟨a, haS, haeq⟩
    simpa [S, p, haeq] using haS
  have hle_n : alphaPlus c n ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1)
  have hge_ω : (omegaSeq c n)⁻¹ ≤ gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
    (Finset.mem_filter.mp hmax_mem).2
  have hlt_next : gnpExp n p (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ)) < (omegaSeq c n)⁻¹ := by
    by_cases htop : alphaPlus c n = n
    · rw [htop, gnpExp_indepSetCount, Nat.choose_eq_zero_of_lt (by omega : n < n + 1),
        Nat.cast_zero, zero_mul]
      exact inv_pos.mpr (by linarith)
    · have hnot : alphaPlus c n + 1 ∉ S := by
        intro hmem
        have hle : alphaPlus c n + 1 ≤ alphaPlus c n := Finset.le_sup (f := id) hmem
        omega
      rw [Finset.mem_filter, Finset.mem_range] at hnot
      push Not at hnot
      exact hnot (by omega)
  exact ⟨hle_n, hge_ω, hlt_next⟩

/-- `E[I_{alphaPlus c n + 1}] → 0` as `n → ∞` (for every `c > 0`, giving `α(G) ≤ α_+` whp). -/
theorem tendsto_gnpExp_indepSetCount_alphaPlus_succ {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ =>
        gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ)))
      atTop (𝓝 0) := by
  have hlo : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ)) := by
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop (2 * c)] with n hlog
    have hp0 : 0 ≤ c / Real.log n := by positivity
    have hp1 : c / Real.log n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact gnpExp_nonneg hp0 hp1 fun _ => Nat.cast_nonneg _
  have hhi : ∀ᶠ n : ℕ in atTop,
      gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ))
        ≤ (omegaSeq c n)⁻¹ := by
    filter_upwards [alphaPlus_spec_eventually hc] with n hn
    exact hn.2.2.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_omegaSeq_atTop hc)) hlo hhi

/-- Modular Step 1 of `alphaPlus` asymptotics: upper bounds on `qp * α_+` and `α_+`, plus `2 ≤ α_+` and `2 * α_+ ≤ n`. -/
theorem alphaPlus_upper_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let p := c / Real.log n
      let qp := -Real.log (1 - p)
      let a := alphaPlus c n
      0 < p ∧ p ≤ 1 / 100 ∧ 2 ≤ a ∧ 2 * a ≤ n
      ∧ qp * (a : ℝ) ≤ (2.1 : ℝ) * Real.log n
      ∧ (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log n) ^ 2
      ∧ -Real.log (Real.log n) ≤ (a : ℝ) * (Real.log n - Real.log a + 1)
          - ((a : ℝ) * ((a : ℝ) - 1) / 2) * qp := by
  have hlogsq_div_n := tendsto_log_pow_div_rpow_zero 2 (by positivity : (0 : ℝ) < 1)
  filter_upwards [alphaPlus_spec_eventually hc,
    (tendsto_omegaSeq_atTop hc).eventually_gt_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop (max (100 * c) 100),
    tendsto_log_log_div_log_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100),
    hlogsq_div_n.eventually_lt_const (by positivity : (0 : ℝ) < c / 100),
    eventually_ge_atTop 1000] with n hspec hω2 hlog hll hsqn hn1000
  have hlog_ge100 : 100 < Real.log n := lt_of_le_of_lt (le_max_right _ _) hlog
  have hlog_ge100c : 100 * c < Real.log n := lt_of_le_of_lt (le_max_left _ _) hlog
  set p := c / Real.log n
  set qp := -Real.log (1 - p)
  set a := alphaPlus c n
  have hp_pos : 0 < p := div_pos hc (by linarith)
  have hp_le : p ≤ 1 / 100 := by dsimp only [p]; rw [div_le_iff₀ (by linarith)]; linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hqp_lo : p ≤ qp := by dsimp only [qp]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hqp_hi : qp ≤ p + p ^ 2 := by
    dsimp only [qp]; linarith [le_log_one_sub_quad hp_pos.le (by linarith : p ≤ 1 / 2)]
  have ha_ge2 : 2 ≤ a := by
    have h2_mem : 2 ∈ (Finset.range (n + 1)).filter
        (fun j => (omegaSeq c n)⁻¹ ≤ gnpExp n p (fun G => (indepSetCount G j : ℝ))) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [gnpExp_indepSetCount]
      have hch2 : (100 : ℝ) ≤ (n.choose 2 : ℝ) := by
        have : 100 ≤ n.choose 2 := by
          rw [Nat.choose_two_right]
          have hnm1 : 999 ≤ n - 1 := by omega
          have : 200 ≤ n * (n - 1) := by nlinarith
          omega
        exact_mod_cast this
      have h1p : (1 / 2 : ℝ) ≤ (1 - p) ^ ((2 : ℕ).choose 2) := by norm_num; linarith
      have hinv : (omegaSeq c n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith
    exact Finset.le_sup (f := id) h2_mem
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hE_a_lo : (omegaSeq c n)⁻¹ ≤ (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
    simpa [gnpExp_indepSetCount] using hspec.2.1
  have hch_pos : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hspec.1)
  have hlog_Ea_hi :
      -Real.log (Real.log n) ≤ (a : ℝ) * (Real.log n - Real.log a + 1)
        - ((a : ℝ) * ((a : ℝ) - 1) / 2) * qp := by
    have hlog_ω : Real.log (omegaSeq c n) ≤ Real.log (Real.log n) := by
      have h1 : omegaSeq c n ≤ Real.log (Real.log n) := omegaSeq_le_log_log c n
      have h3 : Real.log (omegaSeq c n) ≤ omegaSeq c n - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hlog1 := Real.log_le_log (inv_pos.mpr (by linarith)) hE_a_lo
    rw [Real.log_inv, Real.log_mul (ne_of_gt hch_pos) (ne_of_gt (pow_pos h1p_pos _)),
      Real.log_pow, choose_two_cast] at hlog1
    have hch_le := log_choose_le_stirling (by omega : 1 ≤ a) hspec.1
    have h2pia : 0 ≤ Real.log (2 * Real.pi * a) / 2 := by
      have hge1 : 1 ≤ 2 * Real.pi * a := by
        have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
        nlinarith [Real.two_le_pi]
      exact div_nonneg (Real.log_nonneg hge1) (by positivity)
    dsimp only [qp]
    linarith
  have hqp_a_hi : qp * (a : ℝ) ≤ (2.1 : ℝ) * Real.log n := by
    have ha2_real : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
    have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
    have hll_le : Real.log (Real.log n) ≤ (1 / 100 : ℝ) * Real.log n :=
      ((div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log n)).mp hll).le
    have h1 : ((a : ℝ) - 1) / 2 * qp ≤ Real.log n + 1 + Real.log (Real.log n) / (a : ℝ) := by
      have hmul : (a : ℝ) * (((a : ℝ) - 1) / 2 * qp)
          ≤ (a : ℝ) * (Real.log n + 1 + Real.log (Real.log n) / (a : ℝ)) := by
        have hcan : (a : ℝ) * (Real.log (Real.log n) / (a : ℝ)) = Real.log (Real.log n) :=
          mul_div_cancel₀ _ (ne_of_gt ha_pos)
        nlinarith
      exact le_of_mul_le_mul_left hmul ha_pos
    have hdiv_le : Real.log (Real.log n) / (a : ℝ) ≤ Real.log (Real.log n) :=
      div_le_self (Real.log_nonneg (by linarith)) (by linarith)
    have hqp_le1 : qp ≤ 0.02 := by nlinarith
    nlinarith
  have ha_hi : (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log n) ^ 2 := by
    have h1 : p * (a : ℝ) ≤ (2.1 : ℝ) * Real.log n := by nlinarith
    dsimp only [p] at h1
    have h2 : c * (a : ℝ) ≤ (2.1 : ℝ) * (Real.log n) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log n)
      have hcan : c / Real.log n * (a : ℝ) * Real.log n = c * (a : ℝ) := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < Real.log n)]
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have h2a_le_n : 2 * a ≤ n := by
    have hsq : (Real.log n) ^ 2 / (n : ℝ) < c / 100 := by simpa [Real.rpow_one] using hsqn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq' : (Real.log n) ^ 2 < c / 100 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsq
    have h2a_real : (2 * a : ℝ) ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq'.le (by positivity : (0 : ℝ) ≤ 2.2 / c)
      have hcancel : (2.2 : ℝ) / c * (c / 100 * (n : ℝ)) = (2.2 : ℝ) / 100 * (n : ℝ) := by
        field_simp [ne_of_gt hc]
      nlinarith
    exact_mod_cast h2a_real
  exact ⟨hp_pos, hp_le, ha_ge2, h2a_le_n, hqp_a_hi, ha_hi, hlog_Ea_hi⟩

/-- Modular Step 2 of `alphaPlus` asymptotics: lower bounds on `qp * α_+` and `α_+`. -/
theorem alphaPlus_lower_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let p := c / Real.log n
      let qp := -Real.log (1 - p)
      let a := alphaPlus c n
      (1.8 : ℝ) * Real.log n ≤ qp * (a : ℝ)
      ∧ (1.5 : ℝ) / c * (Real.log n) ^ 2 ≤ (a : ℝ) := by
  have hlogsq_div_n05 := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [alphaPlus_upper_eventually hc, alphaPlus_spec_eventually hc,
    (tendsto_omegaSeq_atTop hc).eventually_gt_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop (max (100 * c) 100),
    hlogsq_div_n05.eventually_lt_const (by positivity : (0 : ℝ) < c / 4),
    eventually_ge_atTop 1000] with n hup hspec hω2 hlog hsq05 hn1000
  rcases hup with ⟨hp_pos, hp_le, ha_ge2, h2a_le_n, _, ha_hi, _⟩
  have hlog_ge100 : 100 < Real.log n := lt_of_le_of_lt (le_max_right _ _) hlog
  set p := c / Real.log n
  set qp := -Real.log (1 - p)
  set a := alphaPlus c n
  have h1p_pos : 0 < 1 - p := by linarith
  have hqp_hi : qp ≤ 1.01 * p := by
    have h1 : qp ≤ p + p ^ 2 := by
      dsimp only [qp]; linarith [le_log_one_sub_quad hp_pos.le (by linarith : p ≤ 1 / 2)]
    nlinarith
  have ha1_lt_n : a + 1 < n := by omega
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (n.choose (a + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hE_next_lt1 : (n.choose (a + 1) : ℝ) * (1 - p) ^ ((a + 1).choose 2) < 1 := by
    have hlt : (n.choose (a + 1) : ℝ) * (1 - p) ^ ((a + 1).choose 2) < (omegaSeq c n)⁻¹ := by
      simpa [gnpExp_indepSetCount] using hspec.2.2
    exact lt_of_lt_of_le hlt (inv_le_one_of_one_le₀ (by linarith))
  have hlog_neg :
      ((a + 1 : ℕ) : ℝ) * (Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1)
          - Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / 2 - 1 / (12 * ((a + 1 : ℕ) : ℝ))
          - (((a + 1 : ℕ) : ℝ) * (a : ℝ) / 2) * qp
        ≤ 0 := by
    have hlog0 : Real.log ((n.choose (a + 1) : ℝ) * (1 - p) ^ ((a + 1).choose 2)) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log (by positivity) hE_next_lt1.le
    rw [Real.log_mul (ne_of_gt hch_pos) (ne_of_gt (pow_pos h1p_pos _)), Real.log_pow,
      choose_two_cast] at hlog0
    have hrob := le_log_choose_robbins (by omega : 1 ≤ a + 1) ha1_lt_n
    have hsub1 : ((a + 1 : ℕ) : ℝ) - 1 = (a : ℝ) := by push_cast; ring
    rw [hsub1] at hlog0
    dsimp only [qp]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_a1 : Real.log ((a + 1 : ℕ) : ℝ) ≤ 0.05 * Real.log n := by
    have hn05_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hn_pos _
    have hsq' : (Real.log n) ^ 2 < c / 4 * (n : ℝ) ^ ((1 : ℝ) / 20) := (div_lt_iff₀ hn05_pos).mp hsq05
    have hmul := mul_le_mul_of_nonneg_left hsq'.le (by positivity : (0 : ℝ) ≤ 2.2 / c)
    have hcancel : (2.2 : ℝ) / c * (c / 4 * (n : ℝ) ^ ((1 : ℝ) / 20))
        = (2.2 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 20) := by field_simp [ne_of_gt hc]
    have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
      push_cast; nlinarith
    calc
      Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 20)) :=
        Real.log_le_log ha1_pos ha1_le
      _ = (1 : ℝ) / 20 * Real.log n := Real.log_rpow hn_pos _
      _ = 0.05 * Real.log n := by ring
  have hlog_na : Real.log ((n - (a + 1) : ℕ) : ℝ) ≥ 0.98 * Real.log n := by
    have hna_ge : (n : ℝ) / 3 ≤ ((n - (a + 1) : ℕ) : ℝ) := by
      have : n ≤ 3 * (n - (a + 1)) := by omega
      have hcast : (n : ℝ) ≤ 3 * ((n - (a + 1) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) / 3) hna_ge
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hdiv_step :
      (a : ℝ) / 2 * qp ≥ Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1
        - Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / (2 * ((a + 1 : ℕ) : ℝ))
        - 1 / (12 * ((a + 1 : ℕ) : ℝ) ^ 2) := by
    have hmul :
        ((a + 1 : ℕ) : ℝ) * ((a : ℝ) / 2 * qp)
          ≥ ((a + 1 : ℕ) : ℝ) * (Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1
              - Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / (2 * ((a + 1 : ℕ) : ℝ))
              - 1 / (12 * ((a + 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 : ((a + 1 : ℕ) : ℝ) * (Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / (2 * ((a + 1 : ℕ) : ℝ)))
          = Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / 2 := by field_simp [ne_of_gt ha1_pos]
      have h2 : ((a + 1 : ℕ) : ℝ) * (1 / (12 * ((a + 1 : ℕ) : ℝ) ^ 2))
          = 1 / (12 * ((a + 1 : ℕ) : ℝ)) := by field_simp [ne_of_gt ha1_pos]
      nlinarith
    exact le_of_mul_le_mul_left hmul ha1_pos
  have ha1_3 : (3 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + 1)
  have htail1 : Real.log (2 * Real.pi * ((a + 1 : ℕ) : ℝ)) / (2 * ((a + 1 : ℕ) : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity), Real.log_mul (by positivity) (ne_of_gt ha1_pos)]
    have hlog2pi : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hloga : Real.log ((a + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos ha1_pos
    nlinarith [Real.pi_lt_four]
  have htail2 : 1 / (12 * ((a + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hqp_a_lo : (1.8 : ℝ) * Real.log n ≤ qp * (a : ℝ) := by linarith
  have ha_lo : (1.5 : ℝ) / c * (Real.log n) ^ 2 ≤ (a : ℝ) := by
    have h1 : (1.8 : ℝ) * Real.log n ≤ 1.01 * p * (a : ℝ) :=
      le_trans hqp_a_lo (mul_le_mul_of_nonneg_right hqp_hi (Nat.cast_nonneg a))
    have hlog_pos : 0 < Real.log n := by linarith
    have h2 : (1.8 : ℝ) * (Real.log n) ^ 2 ≤ 1.01 * c * (a : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      have hcan : 1.01 * p * (a : ℝ) * Real.log n = 1.01 * c * (a : ℝ) := by
        dsimp only [p]; field_simp [ne_of_gt hlog_pos]
      have hsq : (1.8 : ℝ) * Real.log n * Real.log n = (1.8 : ℝ) * (Real.log n) ^ 2 := by ring
      linarith
    have h3 : (1.5 : ℝ) * (Real.log n) ^ 2 ≤ c * (a : ℝ) := by
      have hsq_nn : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  exact ⟨hqp_a_lo, ha_lo⟩

/-- Modular Step 3 of `alphaPlus` asymptotics: `E[I_{α_+}] ≤ n` eventually for every `c > 0`. -/
theorem alphaPlus_exp_le_n_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) ≤ (n : ℝ) := by
  filter_upwards [alphaPlus_upper_eventually hc, alphaPlus_lower_eventually hc,
    alphaPlus_spec_eventually hc,
    (tendsto_omegaSeq_atTop hc).eventually_gt_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop (max (100 * c) 100),
    tendsto_log_log_div_log_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_ge_atTop 1000] with n hup hlo hspec hω2 hlog hll hn1000
  rcases hup with ⟨hp_pos, hp_le, ha_ge2, h2a_le_n, _, _, hlog_Ea_hi⟩
  rcases hlo with ⟨_, ha_lo⟩
  set p := c / Real.log n
  set qp := -Real.log (1 - p)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog_ge100 : 100 < Real.log n := lt_of_le_of_lt (le_max_right _ _) hlog
  have hlog_ge100c : 100 * c < Real.log n := lt_of_le_of_lt (le_max_left _ _) hlog
  have hqp_hi : qp ≤ 0.02 := by
    have h1 : qp ≤ p + p ^ 2 := by
      dsimp only [qp]; linarith [le_log_one_sub_quad hp_pos.le (by linarith : p ≤ 1 / 2)]
    nlinarith
  have hqp_a_sharp : qp * (a : ℝ) ≤ 2 * Real.log n - 2 * Real.log a + 4 := by
    have h1 : ((a : ℝ) - 1) / 2 * qp ≤ Real.log n - Real.log a + 1 + Real.log (Real.log n) / (a : ℝ) := by
      have hmul : (a : ℝ) * (((a : ℝ) - 1) / 2 * qp)
          ≤ (a : ℝ) * (Real.log n - Real.log a + 1 + Real.log (Real.log n) / (a : ℝ)) := by
        have hcan : (a : ℝ) * (Real.log (Real.log n) / (a : ℝ)) = Real.log (Real.log n) :=
          mul_div_cancel₀ _ (ne_of_gt ha_pos)
        nlinarith
      exact le_of_mul_le_mul_left hmul ha_pos
    have hll_div_a : Real.log (Real.log n) / (a : ℝ) ≤ 0.5 := by
      rw [div_le_iff₀ ha_pos]
      have hll_le : Real.log (Real.log n) ≤ (1 / 100 : ℝ) * Real.log n :=
        ((div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log n)).mp hll).le
      have h100 : 100 < Real.log n / c := (lt_div_iff₀ hc).mpr hlog_ge100c
      have hmul : (1.5 : ℝ) / c * (Real.log n) ^ 2 = 1.5 * (Real.log n / c) * Real.log n := by ring
      rw [hmul] at ha_lo
      nlinarith
    linarith
  have hch_ratio : (n.choose a : ℝ) * ((n - a : ℕ) : ℝ) = (n.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
    have hcast : (n.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) = (n.choose a : ℝ) * ((n - a : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n a
    linarith
  have hch2_succ : (a + 1).choose 2 = a.choose 2 + a := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hE_ratio :
      gnpExp n p (fun G => (indepSetCount G a : ℝ)) * ((n - a : ℕ) : ℝ) * (1 - p) ^ a
        = gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) * ((a + 1 : ℕ) : ℝ) := by
    rw [gnpExp_indepSetCount, gnpExp_indepSetCount, hch2_succ, pow_add]
    calc
      (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) * ((n - a : ℕ) : ℝ) * (1 - p) ^ a
          = ((n.choose a : ℝ) * ((n - a : ℕ) : ℝ)) * ((1 - p) ^ (a.choose 2) * (1 - p) ^ a) := by ring
      _ = ((n.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) * ((1 - p) ^ (a.choose 2) * (1 - p) ^ a) := by
          rw [hch_ratio]
      _ = (n.choose (a + 1) : ℝ) * ((1 - p) ^ (a.choose 2) * (1 - p) ^ a) * ((a + 1 : ℕ) : ℝ) := by ring
  have h1p_pow_ge : (a : ℝ) ^ 2 / ((n : ℝ) ^ 2 * Real.exp 4) ≤ (1 - p) ^ a := by
    have hpow_eq : (1 - p) ^ a = Real.exp (-qp * (a : ℝ)) := by
      rw [← Real.exp_log (pow_pos h1p_pos a), Real.log_pow]
      dsimp only [qp]; congr 1; ring
    have hexp_eval : Real.exp (-(2 * Real.log n - 2 * Real.log a + 4))
        = (a : ℝ) ^ 2 / ((n : ℝ) ^ 2 * Real.exp 4) := by
      have hrew : -(2 * Real.log n - 2 * Real.log a + 4) = 2 * Real.log a - (2 * Real.log n + 4) := by ring
      rw [hrew, Real.exp_sub, Real.exp_add,
        show (2 : ℝ) * Real.log a = ((2 : ℕ) : ℝ) * Real.log a by norm_num, Real.exp_natCast_mul,
        Real.exp_log ha_pos,
        show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_natCast_mul,
        Real.exp_log hn_pos]
    rw [hpow_eq, ← hexp_eval]
    exact Real.exp_le_exp.mpr (by linarith)
  have hna_ge : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - a) := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n - a : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hEa_nn : 0 ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
    gnpExp_nonneg hp_pos.le (by linarith) fun _ => Nat.cast_nonneg _
  have hEnext_lt1 : gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) < 1 :=
    lt_of_lt_of_le hspec.2.2 (inv_le_one_of_one_le₀ (by linarith))
  have hprod_lo :
      gnpExp n p (fun G => (indepSetCount G a : ℝ)) * (a : ℝ) ^ 2 / (2 * (n : ℝ) * Real.exp 4)
        ≤ ((a + 1 : ℕ) : ℝ) := by
    have hrew :
        gnpExp n p (fun G => (indepSetCount G a : ℝ)) * (a : ℝ) ^ 2 / (2 * (n : ℝ) * Real.exp 4)
          = gnpExp n p (fun G => (indepSetCount G a : ℝ)) * ((n : ℝ) / 2)
              * ((a : ℝ) ^ 2 / ((n : ℝ) ^ 2 * Real.exp 4)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 4)]
    rw [hrew]
    calc
      gnpExp n p (fun G => (indepSetCount G a : ℝ)) * ((n : ℝ) / 2)
          * ((a : ℝ) ^ 2 / ((n : ℝ) ^ 2 * Real.exp 4))
        ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)) * ((n - a : ℕ) : ℝ) * (1 - p) ^ a :=
          mul_le_mul (mul_le_mul_of_nonneg_left hna_ge hEa_nn) h1p_pow_ge (by positivity) (by positivity)
      _ = gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) * ((a + 1 : ℕ) : ℝ) := hE_ratio
      _ ≤ 1 * ((a + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hEnext_lt1.le (by positivity)
      _ = ((a + 1 : ℕ) : ℝ) := one_mul _
  have ha_big : (1000 : ℝ) ≤ (a : ℝ) := by
    have h100 : 100 < Real.log n / c := (lt_div_iff₀ hc).mpr hlog_ge100c
    have hmul : (1.5 : ℝ) / c * (Real.log n) ^ 2 = 1.5 * (Real.log n / c) * Real.log n := by ring
    rw [hmul] at ha_lo; nlinarith
  have hexp4 : Real.exp 4 < 100 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hpow4 : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [h4]; norm_num at hpow4; linarith
  rw [div_le_iff₀ (by positivity)] at hprod_lo
  have hcoeff : ((a + 1 : ℕ) : ℝ) * (2 * Real.exp 4) ≤ (a : ℝ) ^ 2 := by push_cast; nlinarith
  have hfinal : gnpExp n p (fun G => (indepSetCount G a : ℝ)) * (a : ℝ) ^ 2 ≤ (n : ℝ) * (a : ℝ) ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right hfinal (pow_pos ha_pos 2)

/-- Combined `alphaPlus` asymptotics summary theorem. -/
theorem alphaPlus_asymptotics_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let p := c / Real.log n
      let qp := -Real.log (1 - p)
      let a := alphaPlus c n
      0 < p ∧ p ≤ 1 / 100 ∧ 2 ≤ a ∧ 2 * a ≤ n
      ∧ (1.8 : ℝ) * Real.log n ≤ qp * (a : ℝ)
      ∧ qp * (a : ℝ) ≤ (2.1 : ℝ) * Real.log n
      ∧ (1.5 : ℝ) / c * (Real.log n) ^ 2 ≤ (a : ℝ)
      ∧ (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log n) ^ 2
      ∧ gnpExp n p (fun G => (indepSetCount G a : ℝ)) ≤ (n : ℝ) := by
  filter_upwards [alphaPlus_upper_eventually hc, alphaPlus_lower_eventually hc,
    alphaPlus_exp_le_n_eventually hc] with n hup hlo hexp
  exact ⟨hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hlo.1, hup.2.2.2.2.1, hlo.2, hup.2.2.2.2.2.1, hexp⟩

/-- Finite combinatorial ratio bound used in `Var(I_a)` overlap analysis:
if `2 * a ≤ n` and `2 * a^2 / n ≤ log 2`, then for every `ℓ ≤ a`,
`C(a, ℓ) * C(n - a, a - ℓ) ≤ 2 * (a^2 / n)^ℓ * C(n, a)`. -/
theorem choose_overlap_ratio_le {n a ℓ : ℕ} (h2a : 2 * a ≤ n) (hn : 1 ≤ n)
    (hℓa : ℓ ≤ a) (hsq : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ Real.log 2) :
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
      ≤ 2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * (n.choose a : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by
    have : 0 < n - a := by omega
    exact Nat.cast_pos.mpr this
  have hna_ratio : ((n : ℝ) / ((n - a : ℕ) : ℝ)) ^ a ≤ 2 := by
    have hna_ge : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - a) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - a : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_le : (n : ℝ) / ((n - a : ℕ) : ℝ) ≤ 1 + 2 * (a : ℝ) / (n : ℝ) := by
      have hsub : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
      rw [div_le_iff₀ hna_pos, hsub]
      nlinarith [div_mul_cancel₀ (2 * (a : ℝ)) (ne_of_gt hn_pos)]
    calc
      ((n : ℝ) / ((n - a : ℕ) : ℝ)) ^ a
          ≤ (1 + 2 * (a : ℝ) / (n : ℝ)) ^ a := pow_le_pow_left₀ (by positivity) hdiv_le a
      _ ≤ (Real.exp (2 * (a : ℝ) / (n : ℝ))) ^ a :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * (a : ℝ) / (n : ℝ))]) a
      _ = Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hsq
      _ = 2 := Real.exp_log (by norm_num)
  have h1 : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ ℓ := by
    have := choose_le_pow_div_factorial a ℓ
    have hfac : (1 : ℝ) ≤ (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    exact le_trans this (div_le_self (by positivity) hfac)
  have h2 : ((n - a).choose (a - ℓ) : ℝ) ≤ (n : ℝ) ^ (a - ℓ) / ((a - ℓ).factorial : ℝ) := by
    have hle := choose_le_pow_div_factorial (n - a) (a - ℓ)
    have hna_le : ((n - a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n a
    exact le_trans hle (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hna_le _) (by positivity))
  have h3 : (a.factorial : ℝ) / ((a - ℓ).factorial : ℝ) ≤ (a : ℝ) ^ ℓ := by
    have hfac_pos : (0 : ℝ) < ((a - ℓ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_iff₀ hfac_pos]
    exact_mod_cast factorial_le_pow_mul_factorial_sub a ℓ hℓa
  have h4 : ((n - a : ℕ) : ℝ) ^ a / (a.factorial : ℝ) ≤ (n.choose a : ℝ) :=
    pow_sub_div_factorial_le_choose (by omega)
  have hna_bound : (n : ℝ) ^ a ≤ 2 * ((n - a : ℕ) : ℝ) ^ a := by
    rw [div_pow, div_le_iff₀ (pow_pos hna_pos a)] at hna_ratio; linarith
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hfac2_pos : (0 : ℝ) < ((a - ℓ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_split : (n : ℝ) ^ a = (n : ℝ) ^ (a - ℓ) * (n : ℝ) ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓa]
  have h5 : (n : ℝ) ^ (a - ℓ) / ((a - ℓ).factorial : ℝ)
      ≤ 2 * ((a : ℝ) / (n : ℝ)) ^ ℓ * (n.choose a : ℝ) := by
    calc
      (n : ℝ) ^ (a - ℓ) / ((a - ℓ).factorial : ℝ)
          = ((n : ℝ) ^ a / (n : ℝ) ^ ℓ) * ((a.factorial : ℝ) / ((a - ℓ).factorial : ℝ)) / (a.factorial : ℝ) := by
            rw [hpow_split]; field_simp [ne_of_gt hn_pos, ne_of_gt hfac_pos, ne_of_gt hfac2_pos]
      _ ≤ (2 * ((n - a : ℕ) : ℝ) ^ a / (n : ℝ) ^ ℓ) * (a : ℝ) ^ ℓ / (a.factorial : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hfac_pos.le
            exact mul_le_mul (div_le_div_of_nonneg_right hna_bound (by positivity)) h3 (by positivity) (by positivity)
      _ = 2 * ((a : ℝ) / (n : ℝ)) ^ ℓ * (((n - a : ℕ) : ℝ) ^ a / (a.factorial : ℝ)) := by
            rw [div_pow]; ring
      _ ≤ 2 * ((a : ℝ) / (n : ℝ)) ^ ℓ * (n.choose a : ℝ) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
  calc
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        ≤ (a : ℝ) ^ ℓ * (2 * ((a : ℝ) / (n : ℝ)) ^ ℓ * (n.choose a : ℝ)) :=
          mul_le_mul h1 (h2.trans h5) (by positivity) (by positivity)
    _ = 2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * (n.choose a : ℝ) := by
          rw [div_pow, div_pow, sq, mul_pow]; ring

/-- Modular bound on the left overlap block `3 ≤ ℓ ≤ a / 3` of `Var(I_a) / E[I_a]`. -/
private lemma indepSetCount_var_left_term_le {n a ℓ : ℕ} {p : ℝ}
    (hn1000 : 1000 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (h2a : 2 * a ≤ n) (hℓ3 : 3 ≤ ℓ) (hℓa3 : ℓ ≤ a / 3)
    (hqp_a : -Real.log (1 - p) * (a : ℝ) ≤ (2.1 : ℝ) * Real.log n)
    (ha_sq : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 20))
    (hEa_le : gnpExp n p (fun G => (indepSetCount G a : ℝ)) ≤ (n : ℝ)) :
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2))
      ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
  set qp := -Real.log (1 - p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1p_pos : 0 < 1 - p := by linarith
  have hqp_pos : 0 < qp := by dsimp only [qp]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hℓa : ℓ ≤ a := by omega
  have hsq_log2 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ Real.log 2 := by
    have h17 : (100 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) ^ (17 : ℕ) := by
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) h1000 17
      norm_num at hpow ⊢; linarith
    have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
      have hrp := Real.rpow_le_rpow (by positivity) h17 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (100 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le] at hrp
      norm_num at hrp; exact hrp
    have hprod : (n : ℝ) ^ ((3 : ℝ) / 20) * (n : ℝ) ^ ((17 : ℝ) / 20) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := le_log_one_add_quad (by norm_num : (0 : ℝ) ≤ 1); norm_num at h; exact h
    rw [div_le_iff₀ hn_pos]
    nlinarith [Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 20)]
  have hch := choose_overlap_ratio_le h2a (by omega) hℓa hsq_log2
  have hch2_le : ℓ.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hℓa
  have hpow_eq : (1 - p) ^ (a.choose 2 - ℓ.choose 2)
      = (1 - p) ^ (a.choose 2) * Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ)) := by
    have h1 : (1 - p) ^ (ℓ.choose 2) = Real.exp (-qp * ((ℓ.choose 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_log (pow_pos h1p_pos _), Real.log_pow]; dsimp only [qp]; congr 1; ring
    have h2 : (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - p) ^ (ℓ.choose 2) = (1 - p) ^ (a.choose 2) := by
      rw [← pow_add, Nat.sub_add_cancel hch2_le]
    have h3 : Real.exp (-qp * ((ℓ.choose 2 : ℕ) : ℝ)) * Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      (1 - p) ^ (a.choose 2 - ℓ.choose 2)
          = (1 - p) ^ (a.choose 2 - ℓ.choose 2) * ((1 - p) ^ (ℓ.choose 2) * Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ))) := by
            rw [h1, h3, mul_one]
      _ = ((1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - p) ^ (ℓ.choose 2)) * Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ)) := by ring
      _ = (1 - p) ^ (a.choose 2) * Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ)) := by rw [h2]
  have hexp_le : Real.exp (qp * ((ℓ.choose 2 : ℕ) : ℝ)) ≤ ((n : ℝ) ^ (0.35 : ℝ)) ^ ℓ := by
    have hch2_ℓ : ((ℓ.choose 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) * (a : ℝ) / 6 := by
      rw [choose_two_cast]
      have h3ℓ : 3 * ((ℓ : ℝ) - 1) ≤ (a : ℝ) := by
        have : 3 * ℓ ≤ a := by omega
        have hcast : (3 * ℓ : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hch2_ℓ hqp_pos.le
    nlinarith
  have hbase_le : (a : ℝ) ^ 2 / (n : ℝ) * (n : ℝ) ^ (0.35 : ℝ) ≤ (n : ℝ) ^ (-(0.5 : ℝ)) := by
    calc
      (a : ℝ) ^ 2 / (n : ℝ) * (n : ℝ) ^ (0.35 : ℝ)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 20) / (n : ℝ) * (n : ℝ) ^ (0.35 : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_sq hn_pos.le) (by positivity)
      _ = (n : ℝ) ^ (-(0.5 : ℝ)) := by
            rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hn_pos, ← Real.rpow_neg_one,
              ← Real.rpow_add hn_pos]
            congr 1; norm_num
  have hbase_pow : ((a : ℝ) ^ 2 / (n : ℝ) * (n : ℝ) ^ (0.35 : ℝ)) ^ ℓ ≤ (n : ℝ) ^ (-(1.5 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_le ℓ
    have hle1 : (n : ℝ) ^ (-(0.5 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h2 := pow_le_pow_of_le_one (by positivity) hle1 hℓ3
    have h3 : ((n : ℝ) ^ (-(0.5 : ℝ))) ^ 3 = (n : ℝ) ^ (-(1.5 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    linarith
  have hsub_le : 1 - (1 - p) ^ (ℓ.choose 2) ≤ 1 := by linarith [pow_nonneg h1p_pos.le (ℓ.choose 2)]
  have hsub_nn : 0 ≤ 1 - (1 - p) ^ (ℓ.choose 2) := by
    linarith [pow_le_one₀ h1p_pos.le (by linarith : 1 - p ≤ 1) (n := ℓ.choose 2)]
  have hEa_eq : (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) = gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
    (gnpExp_indepSetCount n a p).symm
  have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) := by
    have h5 : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      nlinarith
    have hrp := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le] at hrp
    norm_num at hrp
    simpa [show (2 : ℝ) / 5 = 0.4 by norm_num] using hrp
  calc
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2))
      ≤ (2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * (n.choose a : ℝ))
          * ((1 - p) ^ (a.choose 2) * ((n : ℝ) ^ (0.35 : ℝ)) ^ ℓ) * 1 := by
        refine mul_le_mul ?_ hsub_le hsub_nn (by positivity)
        rw [hpow_eq]
        exact mul_le_mul hch (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
    _ = 2 * ((a : ℝ) ^ 2 / (n : ℝ) * (n : ℝ) ^ (0.35 : ℝ)) ^ ℓ * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
        rw [mul_pow, ← hEa_eq]; ring
    _ ≤ 2 * (n : ℝ) ^ (-(1.5 : ℝ)) * (n : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbase_pow (by norm_num)) hEa_le
          (gnpExp_nonneg hp0.le (by linarith) fun _ => Nat.cast_nonneg _) (by positivity)
    _ = 2 * (n : ℝ) ^ (-(0.5 : ℝ)) := by
        have hstep : (n : ℝ) ^ (-(1.5 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (-(0.5 : ℝ)) := by
          rw [← Real.rpow_add_one (ne_of_gt hn_pos)]; congr 1; norm_num
        rw [mul_assoc, hstep]
    _ ≤ (n : ℝ) ^ (0.4 : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
    _ = (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num

/-- Modular bound on the right overlap block `a / 3 + 1 ≤ ℓ ≤ a - 1` of `Var(I_a) / E[I_a]`. -/
private lemma indepSetCount_var_right_term_le {n a ℓ : ℕ} {p : ℝ}
    (hn1000 : 1000 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 100)
    (hlog100 : 100 < Real.log n)
    (hℓ_lo : a / 3 + 1 ≤ ℓ) (hℓ_hi : ℓ ≤ a - 1)
    (hqp_a : (1.8 : ℝ) * Real.log n ≤ -Real.log (1 - p) * (a : ℝ))
    (ha_n005 : (a : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ)) :
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2))
      ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
  set qp := -Real.log (1 - p)
  set m := a - ℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1p_pos : 0 < 1 - p := by linarith
  have hqp_pos : 0 < qp := by dsimp only [qp]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hqp_le : qp ≤ 0.02 := by
    have h1 : qp ≤ p + p ^ 2 := by
      dsimp only [qp]; linarith [le_log_one_sub_quad hp0.le (by linarith : p ≤ 1 / 2)]
    nlinarith
  have hm1 : 1 ≤ m := by omega
  have h3m : 3 * m ≤ 2 * a := by omega
  have hch1 : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ m := by
    rw [← Nat.choose_symm (by omega : ℓ ≤ a)]
    have := choose_le_pow_div_factorial a m
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact le_trans this (div_le_self (by positivity) hfac)
  have hch2 : ((n - a).choose m : ℝ) ≤ (n : ℝ) ^ m := by
    have := choose_le_pow_div_factorial (n - a) m
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hna_le : ((n - a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n a
    exact le_trans (le_trans this (div_le_self (by positivity) hfac))
      (pow_le_pow_left₀ (by positivity) hna_le m)
  have hdiff_ge : (m : ℝ) * ((2 : ℝ) / 3 * (a : ℝ) - 1 / 2) ≤ ((a.choose 2 - ℓ.choose 2 : ℕ) : ℝ) := by
    have hle_ch : ℓ.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [Nat.cast_sub hle_ch, choose_two_cast, choose_two_cast]
    have hℓm : (ℓ : ℝ) = (a : ℝ) - (m : ℝ) := by
      have : ℓ + m = a := by omega
      have hcast : (ℓ : ℝ) + (m : ℝ) = (a : ℝ) := by exact_mod_cast this
      linarith
    have h3mr : 3 * (m : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h3m
    rw [hℓm]; nlinarith
  have hpow_le : (1 - p) ^ (a.choose 2 - ℓ.choose 2) ≤ ((n : ℝ) ^ (-(1.15 : ℝ))) ^ m := by
    have hpow_eq : (1 - p) ^ (a.choose 2 - ℓ.choose 2)
        = Real.exp (-qp * ((a.choose 2 - ℓ.choose 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_log (pow_pos h1p_pos _), Real.log_pow]; dsimp only [qp]; congr 1; ring
    rw [hpow_eq, Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1.15 * Real.log n ≤ qp * ((2 : ℝ) / 3 * (a : ℝ) - 1 / 2) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hdiff_ge hqp_pos.le
    nlinarith
  have hbase_le : (a : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1.15 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
    calc
      (a : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1.15 : ℝ))
          ≤ (n : ℝ) ^ (0.05 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1.15 : ℝ)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_n005 hn_pos.le) (by positivity)
      _ = (n : ℝ) ^ (-(1 : ℝ) / 10) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hbase_pow : ((a : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1.15 : ℝ))) ^ m ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_le m
    have hle1 : (n : ℝ) ^ (-(1 : ℝ) / 10) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    simpa using h1.trans (pow_le_pow_of_le_one (by positivity) hle1 hm1)
  have hsub_le : 1 - (1 - p) ^ (ℓ.choose 2) ≤ 1 := by linarith [pow_nonneg h1p_pos.le (ℓ.choose 2)]
  have hsub_nn : 0 ≤ 1 - (1 - p) ^ (ℓ.choose 2) := by
    linarith [pow_le_one₀ h1p_pos.le (by linarith : 1 - p ≤ 1) (n := ℓ.choose 2)]
  calc
    (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2))
      ≤ (a : ℝ) ^ m * (n : ℝ) ^ m * ((n : ℝ) ^ (-(1.15 : ℝ))) ^ m * 1 := by
        refine mul_le_mul ?_ hsub_le hsub_nn (by positivity)
        exact mul_le_mul (mul_le_mul hch1 hch2 (by positivity) (by positivity)) hpow_le (by positivity) (by positivity)
    _ = ((a : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(1.15 : ℝ))) ^ m := by rw [mul_pow, mul_pow]; ring
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := hbase_pow

/-- **Exact Asymptotic Variance-to-Mean Equivalence for `I_{α_+}` in `G(n, c / ln n)`:**
For every fixed `c > 0`, `Var(I_{α_+}) / E[I_{α_+}] → 1` as `n → ∞`. -/
theorem tendsto_gnpVar_div_gnpExp_indepSetCount_alphaPlus {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ =>
        gnpVar n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
          / gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)))
      atTop (𝓝 1) := by
  have hlog8_n := tendsto_log_pow_div_rpow_zero 8 (by positivity : (0 : ℝ) < 1)
  have hlog2_n01 := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 10)
  have hlog4_n015 := tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 3 / 20)
  have hlog2_n005 := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 20)
  let err : ℕ → ℝ := fun n =>
    (n : ℝ) ^ (-(1 : ℝ) / 2)
      + 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ))
      + 2 * (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10))
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    dsimp only [err]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring] using this
    have h2 : Tendsto (fun n : ℕ => 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ))) atTop (𝓝 0) := by
      have h8 : Tendsto (fun n : ℕ => (Real.log n) ^ 8 / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using hlog8_n
      simpa using h8.const_mul (100 * ((2.2 / c) ^ 4))
    have h3 : Tendsto (fun n : ℕ => 2 * (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10))) atTop (𝓝 0) := by
      simpa using hlog2_n01.const_mul (2 * (2.2 / c))
    simpa using (h1.add h2).add h3
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 - err n
        ≤ gnpVar n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
            / gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
      ∧ gnpVar n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
            / gnpExp n (c / Real.log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ 1 + err n := by
    filter_upwards [alphaPlus_asymptotics_eventually hc,
      alphaPlus_spec_eventually hc,
      (tendsto_omegaSeq_atTop hc).eventually_gt_atTop 2,
      tendsto_log_nat_atTop.eventually_gt_atTop (max (100 * c) 100),
      hlog4_n015.eventually_lt_const (by positivity : (0 : ℝ) < (c / 3) ^ 2),
      hlog2_n005.eventually_lt_const (by positivity : (0 : ℝ) < c / 4),
      eventually_ge_atTop 1000] with n hasym hspec hω2 hlog h4_015 h2_005 hn1000
    set p := c / Real.log n
    set qp := -Real.log (1 - p)
    set a := alphaPlus c n
    rcases hasym with ⟨hp_pos, hp_le, ha_ge2, h2a_le_n, hqp_a_lo, hqp_a_hi, ha_lo, ha_hi, hEa_le_n⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1p_pos : 0 < 1 - p := by linarith
    have hlog_ge100 : 100 < Real.log n := lt_of_le_of_lt (le_max_right _ _) hlog
    have hlog_ge100c : 100 * c < Real.log n := lt_of_le_of_lt (le_max_left _ _) hlog
    have hEa_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
    let f : ℕ → ℝ := fun ℓ =>
      (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (a.choose 2 - ℓ.choose 2) * (1 - (1 - p) ^ (ℓ.choose 2))
    have hratio_eq :
        gnpVar n p (fun G => (indepSetCount G a : ℝ)) / gnpExp n p (fun G => (indepSetCount G a : ℝ))
          = (1 - (1 - p) ^ (a.choose 2)) + ∑ ℓ ∈ Finset.Icc 2 (a - 1), f ℓ := by
      rw [gnpVar_indepSetCount_eq_exp_mul_sum_ell, mul_div_cancel_left₀ _ (ne_of_gt hEa_pos)]
      have hsplit : Finset.Icc 2 a = insert a (Finset.Icc 2 (a - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : a ∉ Finset.Icc 2 (a - 1) := by simp; omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right,
        Nat.sub_self, pow_zero]
      dsimp only [f]; ring
    have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc 2 (a - 1), f ℓ := by
      refine Finset.sum_nonneg fun ℓ _ => ?_
      have hsub_nn : 0 ≤ 1 - (1 - p) ^ (ℓ.choose 2) := by
        linarith [pow_le_one₀ h1p_pos.le (by linarith : 1 - p ≤ 1) (n := ℓ.choose 2)]
      dsimp only [f]; positivity
    have hdiag_err : (1 - p) ^ (a.choose 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hpow_eq : (1 - p) ^ (a.choose 2) = Real.exp (-qp * ((a.choose 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_log (pow_pos h1p_pos _), Real.log_pow]; dsimp only [qp]; congr 1; ring
      rw [hpow_eq, Real.rpow_def_of_pos hn_pos, choose_two_cast]
      refine Real.exp_le_exp.mpr ?_
      have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
      nlinarith
    have ha_sq : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 20) := by
      have hn015_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 20) := Real.rpow_pos_of_pos hn_pos _
      have h4' : (Real.log n) ^ 4 < (c / 3) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 20) := (div_lt_iff₀ hn015_pos).mp h4_015
      have ha2 : (a : ℝ) ^ 2 ≤ (2.2 / c) ^ 2 * (Real.log n) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) ha_hi 2; simpa [mul_pow, ← pow_mul] using this
      have hmul := mul_le_mul_of_nonneg_left h4'.le (by positivity : (0 : ℝ) ≤ (2.2 / c) ^ 2)
      have hsimp : (2.2 / c) ^ 2 * ((c / 3) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 20))
          = (2.2 / 3) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 20) := by field_simp [ne_of_gt hc]
      have hle1 : (2.2 / 3 : ℝ) ^ 2 ≤ 1 := by norm_num
      nlinarith
    have ha_n005 : (a : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ) := by
      have hn005_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hn_pos _
      have h2' : (Real.log n) ^ 2 < c / 4 * (n : ℝ) ^ ((1 : ℝ) / 20) := (div_lt_iff₀ hn005_pos).mp h2_005
      have hmul := mul_le_mul_of_nonneg_left h2'.le (by positivity : (0 : ℝ) ≤ 2.2 / c)
      have hsimp : (2.2 : ℝ) / c * (c / 4 * (n : ℝ) ^ ((1 : ℝ) / 20))
          = (2.2 / 4) * (n : ℝ) ^ ((1 : ℝ) / 20) := by field_simp [ne_of_gt hc]
      rw [show (0.05 : ℝ) = (1 : ℝ) / 20 by norm_num]
      nlinarith
    have ha_ge6 : 6 ≤ a := by
      have h100 : 100 < Real.log n / c := (lt_div_iff₀ hc).mpr hlog_ge100c
      have hmul : (1.5 : ℝ) / c * (Real.log n) ^ 2 = 1.5 * (Real.log n / c) * Real.log n := by ring
      rw [hmul] at ha_lo
      have : (6 : ℝ) ≤ (a : ℝ) := by nlinarith
      exact_mod_cast this
    -- Bound `f 2`
    have hsq_log2 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ Real.log 2 := by
      have h17 : (100 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) ^ (17 : ℕ) := by
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) h1000 17
        norm_num at hpow ⊢; linarith
      have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
        have hrp := Real.rpow_le_rpow (by positivity) h17 (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast (100 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le] at hrp
        norm_num at hrp; exact hrp
      have hprod : (n : ℝ) ^ ((3 : ℝ) / 20) * (n : ℝ) ^ ((17 : ℝ) / 20) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := le_log_one_add_quad (by norm_num : (0 : ℝ) ≤ 1); norm_num at h; exact h
      rw [div_le_iff₀ hn_pos]
      nlinarith [Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 20)]
    have hf2 : f 2 ≤ 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ)) := by
      have hch := choose_overlap_ratio_le h2a_le_n (by omega) ha_ge2 hsq_log2
      have hch2_2 : (2 : ℕ).choose 2 = 1 := by decide
      have h1p_inv : (1 - p) ^ (a.choose 2 - 1) * (1 - p) = (1 - p) ^ (a.choose 2) := by
        rw [← pow_succ]; congr 1
        have := Nat.choose_le_choose 2 ha_ge2; norm_num at this; omega
      have h1p_le : (1 - p) ^ (a.choose 2 - (2 : ℕ).choose 2) ≤ 2 * (1 - p) ^ (a.choose 2) := by
        rw [hch2_2]; nlinarith [pow_nonneg h1p_pos.le (a.choose 2 - 1)]
      have hsub_le : 1 - (1 - p) ^ ((2 : ℕ).choose 2) ≤ 1 := by rw [hch2_2, pow_one]; linarith
      have hsub_nn : 0 ≤ 1 - (1 - p) ^ ((2 : ℕ).choose 2) := by rw [hch2_2, pow_one]; linarith
      have hEa_eq : (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) = gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
        (gnpExp_indepSetCount n a p).symm
      have ha4 : (a : ℝ) ^ 4 ≤ (2.2 / c) ^ 4 * (Real.log n) ^ 8 := by
        have := pow_le_pow_left₀ (by positivity) ha_hi 4; simpa [mul_pow, ← pow_mul] using this
      calc
        f 2 ≤ (2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ 2 * (n.choose a : ℝ)) * (2 * (1 - p) ^ (a.choose 2)) * 1 := by
              dsimp only [f]
              exact mul_le_mul (mul_le_mul hch h1p_le (by positivity) (by positivity)) hsub_le hsub_nn (by positivity)
        _ = 4 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ 2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
              rw [← hEa_eq]; ring
        _ ≤ 4 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hEa_le_n (by positivity)
        _ = 4 * ((a : ℝ) ^ 4 / (n : ℝ)) := by field_simp [ne_of_gt hn_pos]
        _ ≤ 4 * (((2.2 / c) ^ 4 * (Real.log n) ^ 8) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha4 hn_pos.le) (by norm_num)
        _ = 4 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ)) := by ring
        _ ≤ 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ)) := by
              have : 0 ≤ (2.2 / c) ^ 4 * ((Real.log n) ^ 8 / (n : ℝ)) := by positivity
              linarith
    -- Sum `f ℓ` over `ℓ ∈ Icc 2 (a - 1)`
    have hsum_le :
        ∑ ℓ ∈ Finset.Icc 2 (a - 1), f ℓ
          ≤ 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ))
            + 2 * (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) := by
      have hsplit1 : Finset.Icc 2 (a - 1) = insert 2 (Finset.Icc 3 (a - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : 2 ∉ Finset.Icc 3 (a - 1) := by simp
      have hsplit2 : Finset.Icc 3 (a - 1) = Finset.Icc 3 (a / 3) ∪ Finset.Icc (a / 3 + 1) (a - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 3 (a / 3)) (Finset.Icc (a / 3 + 1) (a - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit1, Finset.sum_insert hnot2, hsplit2, Finset.sum_union hdisj]
      have hleft : ∑ ℓ ∈ Finset.Icc 3 (a / 3), f ℓ ≤ (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        calc
          ∑ ℓ ∈ Finset.Icc 3 (a / 3), f ℓ
              ≤ ∑ _ℓ ∈ Finset.Icc 3 (a / 3), (n : ℝ) ^ (-(1 : ℝ) / 10) :=
                Finset.sum_le_sum fun ℓ hℓ =>
                  indepSetCount_var_left_term_le hn1000 hp_pos (by linarith) h2a_le_n
                    (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 hqp_a_hi ha_sq hEa_le_n
          _ = ((Finset.Icc 3 (a / 3)).card : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have : (Finset.Icc 3 (a / 3)).card ≤ a := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
      have hright : ∑ ℓ ∈ Finset.Icc (a / 3 + 1) (a - 1), f ℓ ≤ (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        calc
          ∑ ℓ ∈ Finset.Icc (a / 3 + 1) (a - 1), f ℓ
              ≤ ∑ _ℓ ∈ Finset.Icc (a / 3 + 1) (a - 1), (n : ℝ) ^ (-(1 : ℝ) / 10) :=
                Finset.sum_le_sum fun ℓ hℓ =>
                  indepSetCount_var_right_term_le hn1000 hp_pos hp_le hlog_ge100
                    (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 hqp_a_lo ha_n005
          _ = ((Finset.Icc (a / 3 + 1) (a - 1)).card : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have : (Finset.Icc (a / 3 + 1) (a - 1)).card ≤ a := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
      have ha_term : (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10)
          ≤ (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) := by
        calc
          (a : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10)
              ≤ ((2.2 : ℝ) / c * (Real.log n) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_right ha_hi (by positivity)
          _ = (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) := by
                rw [show (-(1 : ℝ) / 10) = -((1 : ℝ) / 10) by ring, Real.rpow_neg hn_pos.le,
                  div_eq_mul_inv]; ring
      linarith
    rw [hratio_eq]
    dsimp only [err]
    have hdiag_nn : 0 ≤ (1 - p) ^ (a.choose 2) := by positivity
    have herr_extra : 0 ≤ 100 * ((2.2 / c) ^ 4) * ((Real.log n) ^ 8 / (n : ℝ))
        + 2 * (2.2 / c) * ((Real.log n) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) := by positivity
    have hdiag_rpow_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_lim)
    (by simpa using tendsto_const_nhds.add herr_lim)
    (hbound.mono fun _ h => h.1)
    (hbound.mono fun _ h => h.2)

end ChiGnpE2E
