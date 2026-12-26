module

public import ChiGnpE2E.RegionIIAsymptotics
public import Mathlib.Tactic

/-!
# Region III (Multi-Giant Heavy-Skeleton) Asymptotic Closure & Unconditional End-to-End Theorem 1.1(a) on the Engine 2 Range

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 5D of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Exact Heavy-Skeleton Permutation Decomposition & Stirling-Free Telescoping `g`-Inequality
   (Paper 13 Lemma 5.3):**
   - `heavySkeleton`, `skeletonBadEdges`, `gFun`, `gFun_convexOn`, `gFun_nonneg`, `gFun_mono`.
   - `log_falling_div_pow_ge_neg_g` and `log_falling_div_pow_le_neg_g_err` (pure telescoping on
     `x log x - x`, zero integrals).
   - `perm_heavy_skeleton_decomp`: exact permutation fiber bound reducing any heavy skeleton `H`
     to `P_exact(H)` times the uniform residual light-table expectation on `Equiv.Perm (Fin (n - h))`.
2. **Secant Decoupling, Residual Light Table, & Medium-Cell Sum (Paper 13 Lemma 5.4):**
   - `regionIII_secant_decoupling`: applies `alpha_G_secant_decoupling` (`α_G < 3 / 4`) and
     monotonicity of `gFun`.
   - `regionIII_residual_half_bound` (`h ≤ n / 2`, via `gnm_pair_ratio_le_tangent_envelope`,
     `hypergeom_poisson_mgf_cancellation_bound`, and `engine2_residual_light_table_single`) and
     `regionIII_residual_large_bound` (`h > n / 2`, via `C(L) ≤ n / 4`).
   - `regionIII_medium_sum_le`: proves `∑_{i, j} ∑_{m = 3}^{⌊0.85 s⌋} e^{4 m} w_{ij}(m) ≤ 2 n^{-1/4}`.
3. **Multi-Giant Case Analysis (Regimes G1 & G2, plus `h > n / 2`) & Region III Closure
   (Paper 13 Theorem 5.5):**
   - `regionIII_giant_bracket_le`, `regionIII_giant_weight_le`, `regionIII_profile_avg_single`,
     and `regionIII_asymptotic_engine2` (`R_III ≤ n^{-1/20}` uniformly across `[M_-, M_+]`).
4. **Unconditional End-to-End Theorem 1.1(a) on Native `SimpleGraph.chromaticNumber` across the
   Entire Engine 2 Range `n^{-0.15} ≤ p(n) ≤ (2 - ε) / log n`:**
   - `engine2_second_moment_asymptotic`: uniform `E[Y_tame²] / E[Y_tame]² ≤ 1 + 3 n^{-1/20}`.
   - `main_thm_1_1_engine2_gnm`: unconditional two-point concentration in `G(n, m(n))`.
   - `main_thm_1_1_engine2_gnp`: unconditional two-point concentration in `G(n, p(n))`.
   - `main_lln_engine2_gnm`: unconditional fixed-`m` LLN for `Y_tame(K + 1)`.
   - `main_quiet_planting_engine2_gnm`: unconditional quiet-planting TV contiguity in `G(n, m(n))`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Heavy Skeletons, Stirling-Free Telescoping `g`-Inequality, & Permutation Fiber Decomposition -/

/-- Heavy skeleton of an overlap matrix at threshold `r₀ = 3`: keeps cells with `M_{ij} ≥ 3`
and zeroes out light cells (`M_{ij} ≤ 2`). -/
noncomputable def heavySkeleton {n k : ℕ} (σ τ : Fin n → Fin k) : Fin k → Fin k → ℕ :=
  fun i j => if 3 ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0

/-- Total monochromatic overlap edges inside a skeleton matrix `H`: `C(H) = ∑_{i, j} C(H_{ij}, 2)`. -/
def skeletonBadEdges {k : ℕ} (H : Fin k → Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, (H i j).choose 2

/-- Paper 13 strictly convex entropy function `g(x) := x + (1 - x) * log (1 - x)` on `[0, 1]`.
Because `Real.log 0 = 0` in Mathlib, `gFun 1 = 1` automatically. -/
noncomputable def gFun (x : ℝ) : ℝ :=
  x + (1 - x) * Real.log (1 - x)

theorem gFun_zero : gFun 0 = 0 := by
  unfold gFun; simp

theorem gFun_one : gFun 1 = 1 := by
  unfold gFun; simp

theorem gFun_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) gFun := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx1 : 1 - x ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hx.2]
  have hy1 : 1 - y ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hy.2]
  have hconv := Real.convexOn_mul_log.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hpt : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by nlinarith only [hab]
  rw [hpt] at hconv
  unfold gFun
  linarith only [hconv]

theorem gFun_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ gFun x := by
  unfold gFun
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · have hpos : 0 < 1 - x := by linarith
    have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := by
      have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
      exact this
    rw [one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hrew : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
      field_simp [ne_of_gt hpos]; ring
    linarith only [hmul, hrew]

theorem gFun_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    gFun x ≤ gFun y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy_pos : 0 < y := lt_of_le_of_lt h0 hlt
    have ht0 : 0 ≤ x / y := div_nonneg h0 hy_pos.le
    have ht1 : x / y ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hconv := gFun_convexOn.2
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
      (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy_pos.le, h1⟩)
      (show 0 ≤ 1 - x / y by linarith only [ht1]) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, gFun_zero] at hconv
    have hpt : (x / y) * y = x := div_mul_cancel₀ x (ne_of_gt hy_pos)
    rw [hpt] at hconv
    have hgy_nn : 0 ≤ gFun y := gFun_nonneg hy_pos.le h1
    nlinarith only [hconv, ht1, hgy_nn]

/-- Elementary helper `φ(x) = x log x - x` for telescoping bounds on `∑ log j`. -/
private noncomputable def phiLog (x : ℝ) : ℝ :=
  x * Real.log x - x

private lemma phiLog_diff_le_log {j : ℕ} (hj : 1 ≤ j) :
    phiLog (j : ℝ) - phiLog ((j - 1 : ℕ) : ℝ) ≤ Real.log (j : ℝ) := by
  unfold phiLog
  rcases eq_or_lt_of_le hj with rfl | hgt
  · simp
  · have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
    rw [Real.log_div (ne_of_gt hj_pos) (ne_of_gt hj1_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hj1_pos.le
    have hrew : ((j - 1 : ℕ) : ℝ) * ((j : ℝ) / ((j - 1 : ℕ) : ℝ) - 1) = 1 := by
      rw [hcast]; field_simp [show (j : ℝ) - 1 ≠ 0 by linarith only [hcast, hj1_pos]]; ring
    rw [hrew] at hmul
    rw [hcast] at hmul ⊢
    linarith only [hmul]

private lemma log_le_phiLog_diff {j : ℕ} (hj : 1 ≤ j) :
    Real.log (j : ℝ) ≤ phiLog ((j + 1 : ℕ) : ℝ) - phiLog (j : ℝ) := by
  unfold phiLog
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
  rw [Real.log_div (ne_of_gt hj_pos) (ne_of_gt hj1_pos)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hj1_pos.le
  have hrew : ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1) = -1 := by
    push_cast; field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hrew] at hmul
  push_cast at hmul ⊢
  linarith only [hmul]

private lemma log_falling_eq_sum (a r : ℕ) (hr : r ≤ a) :
    Real.log ((a.factorial : ℝ) / ((a - r).factorial : ℝ))
      = ∑ t ∈ Finset.range r, Real.log (((a - r + 1 + t : ℕ) : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle : r ≤ a := by omega
    have hpos1 : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < ((a - r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos3 : (0 : ℝ) < ((a - (r + 1)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : (a - r).factorial = (a - r) * (a - (r + 1)).factorial := by
      have hsub : a - r = (a - (r + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hfacR : ((a - r).factorial : ℝ) = ((a - r : ℕ) : ℝ) * ((a - (r + 1)).factorial : ℝ) := by
      exact_mod_cast hfac
    have hdiv_eq : (a.factorial : ℝ) / ((a - (r + 1)).factorial : ℝ)
        = ((a - r : ℕ) : ℝ) * ((a.factorial : ℝ) / ((a - r).factorial : ℝ)) := by
      have hne : ((a - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a - r ≠ 0 by omega)
      rw [hfacR, ← mul_div_assoc, mul_div_mul_left _ _ hne]
    rw [hdiv_eq, Real.log_mul (by exact_mod_cast (show a - r ≠ 0 by omega)) (ne_of_gt (div_pos hpos1 hpos2)),
        ih hle, Finset.sum_range_succ']
    have h0 : a - (r + 1) + 1 + 0 = a - r := by omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2; omega

/-- **Stirling-Free Exact Lower Bound on Falling Factorials (Paper 13 Lemma 5.3, denominator):**
For all `1 ≤ n` and `0 ≤ h ≤ n`,
`log (n! / ((n - h)! * n^h)) ≥ -n * gFun (h / n)` with ZERO error term! -/
theorem log_falling_div_pow_ge_neg_g {n h : ℕ} (hn : 1 ≤ n) (hh : h ≤ n) :
    -((n : ℝ) * gFun ((h : ℝ) / (n : ℝ)))
      ≤ Real.log ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnh_pos : (0 : ℝ) < ((n - h).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsplit : (n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)
      = ((n.factorial : ℝ) / ((n - h).factorial : ℝ)) / (n : ℝ) ^ h := by
    rw [div_div]
  rw [hsplit, Real.log_div (ne_of_gt (div_pos hfac_pos hnh_pos)) (ne_of_gt (pow_pos hn_pos h)),
      Real.log_pow, log_falling_eq_sum n h hh]
  have htel : phiLog (n : ℝ) - phiLog ((n - h : ℕ) : ℝ)
      ≤ ∑ t ∈ Finset.range h, Real.log (((n - h + 1 + t : ℕ) : ℝ)) := by
    have hsum_tel : ∑ t ∈ Finset.range h, (phiLog (((n - h + 1 + t : ℕ) : ℝ))
        - phiLog (((n - h + t : ℕ) : ℝ))) = phiLog (n : ℝ) - phiLog ((n - h : ℕ) : ℝ) := by
      have h1 := Finset.sum_range_sub (fun t => phiLog (((n - h + t : ℕ) : ℝ))) h
      have h2 : n - h + h = n := Nat.sub_add_cancel hh
      have h3 : n - h + 0 = n - h := by omega
      rw [h2, h3] at h1
      have hstep : ∀ t : ℕ, n - h + 1 + t = n - h + (t + 1) := fun t => by omega
      simp_rw [hstep]; exact h1
    rw [← hsum_tel]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := phiLog_diff_le_log (j := n - h + 1 + t) (by omega)
    have hsub : n - h + 1 + t - 1 = n - h + t := by omega
    rwa [hsub] at h1
  -- Show `phiLog n - phiLog (n - h) - h * log n = -n * gFun (h / n)`!
  have hid : phiLog (n : ℝ) - phiLog ((n - h : ℕ) : ℝ) - (h : ℝ) * Real.log (n : ℝ)
      = -((n : ℝ) * gFun ((h : ℝ) / (n : ℝ))) := by
    unfold phiLog gFun
    have hcast : ((n - h : ℕ) : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub hh
    have h1m : 1 - (h : ℝ) / (n : ℝ) = ((n - h : ℕ) : ℝ) / (n : ℝ) := by
      rw [hcast]; field_simp [ne_of_gt hn_pos]
    rw [h1m]
    rcases eq_or_lt_of_le hh with rfl | hlt
    · simp; field_simp [ne_of_gt hn_pos]
    · have hnhR_pos : (0 : ℝ) < ((n - h : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - h by omega)
      rw [Real.log_div (ne_of_gt hnhR_pos) (ne_of_gt hn_pos), hcast]
      field_simp [ne_of_gt hn_pos]; ring
  linarith only [htel, hid]

/-- **Stirling-Free Upper Bound on Falling Factorials (Paper 13 Lemma 5.3, rows & columns):**
For all `1 ≤ a` and `0 ≤ r ≤ a`,
`log (a! / ((a - r)! * a^r)) ≤ -a * gFun (r / a) + (4 * log (e * a) / a) * r`. -/
theorem log_falling_div_pow_le_neg_g_err {a r : ℕ} (ha : 1 ≤ a) (hr : r ≤ a) :
    Real.log ((a.factorial : ℝ) / (((a - r).factorial : ℝ) * (a : ℝ) ^ r))
      ≤ -((a : ℝ) * gFun ((r : ℝ) / (a : ℝ)))
        + (4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ)) * (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [gFun_zero]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hr_posR : (0 : ℝ) < (r : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have har_pos : (0 : ℝ) < ((a - r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsplit : (a.factorial : ℝ) / (((a - r).factorial : ℝ) * (a : ℝ) ^ r)
      = ((a.factorial : ℝ) / ((a - r).factorial : ℝ)) / (a : ℝ) ^ r := by rw [div_div]
  rw [hsplit, Real.log_div (ne_of_gt (div_pos hfac_pos har_pos)) (ne_of_gt (pow_pos ha_pos r)),
      Real.log_pow, log_falling_eq_sum a r hr]
  have htel : ∑ t ∈ Finset.range r, Real.log (((a - r + 1 + t : ℕ) : ℝ))
      ≤ phiLog ((a + 1 : ℕ) : ℝ) - phiLog (((a - r + 1 : ℕ) : ℝ)) := by
    have hsum_tel : ∑ t ∈ Finset.range r, (phiLog (((a - r + 1 + t + 1 : ℕ) : ℝ))
        - phiLog (((a - r + 1 + t : ℕ) : ℝ))) = phiLog ((a + 1 : ℕ) : ℝ) - phiLog (((a - r + 1 : ℕ) : ℝ)) := by
      have h1 := Finset.sum_range_sub (fun t => phiLog (((a - r + 1 + t : ℕ) : ℝ))) r
      have h2 : a - r + 1 + r = a + 1 := by omega
      have h3 : a - r + 1 + 0 = a - r + 1 := by omega
      rw [h2, h3] at h1
      have hstep : ∀ t : ℕ, a - r + 1 + t + 1 = a - r + 1 + (t + 1) := fun t => by omega
      simp_rw [hstep]; exact h1
    rw [← hsum_tel]
    exact Finset.sum_le_sum fun t _ => log_le_phiLog_diff (j := a - r + 1 + t) (by omega)
  have hid : phiLog (a : ℝ) - phiLog ((a - r : ℕ) : ℝ) - (r : ℝ) * Real.log (a : ℝ)
      = -((a : ℝ) * gFun ((r : ℝ) / (a : ℝ))) := by
    unfold phiLog gFun
    have hcast : ((a - r : ℕ) : ℝ) = (a : ℝ) - (r : ℝ) := Nat.cast_sub hr
    have h1m : 1 - (r : ℝ) / (a : ℝ) = ((a - r : ℕ) : ℝ) / (a : ℝ) := by
      rw [hcast]; field_simp [ne_of_gt ha_pos]
    rw [h1m]
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp; field_simp [ne_of_gt ha_pos]
    · have harR_pos : (0 : ℝ) < ((a - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - r by omega)
      rw [Real.log_div (ne_of_gt harR_pos) (ne_of_gt ha_pos), hcast]
      field_simp [ne_of_gt ha_pos]; ring
  -- Bound the telescoping discrepancy `(phiLog (a + 1) - phiLog a) - (phiLog (m + 1) - phiLog m)` where `m = a - r`!
  set m : ℕ := a - r
  have hlogea_ge1 : 1 ≤ Real.log (Real.exp 1 * (a : ℝ)) := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ha_pos), Real.log_exp]
    have : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
    linarith only [this]
  have hloga1_le : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (Real.exp 1 * (a : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    push_cast; nlinarith only [he2, ha1]
  have hphi_a_le : phiLog ((a + 1 : ℕ) : ℝ) - phiLog (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
    unfold phiLog
    have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < ((a + 1 : ℕ) : ℝ) by positivity) ha_pos)
    rw [Real.log_div (by positivity) (ne_of_gt ha_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hrew : (a : ℝ) * (((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1) = 1 := by
      push_cast; field_simp [ne_of_gt ha_pos]; ring
    rw [hrew] at hmul
    push_cast at hmul ⊢; linarith only [hmul]
  have herr : (phiLog ((a + 1 : ℕ) : ℝ) - phiLog (a : ℝ))
      - (phiLog ((m + 1 : ℕ) : ℝ) - phiLog (m : ℝ))
      ≤ (4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ)) * (r : ℝ) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · -- `m = 0`, so `r = a`!
      have hra : r = a := by dsimp only [m] at hm0; omega
      have hphim : phiLog ((m + 1 : ℕ) : ℝ) - phiLog (m : ℝ) = -1 := by
        rw [hm0]; unfold phiLog; simp
      rw [hphim, hra]
      have hrew : 4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ) * (a : ℝ) = 4 * Real.log (Real.exp 1 * (a : ℝ)) :=
        div_mul_cancel₀ _ (ne_of_gt ha_pos)
      linarith only [hphi_a_le, hloga1_le, hlogea_ge1, hrew]
    · -- `m ≥ 1`: `phiLog (m + 1) - phiLog m ≥ log (m + 1) - 1 / (m + 1)`!
      have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_posR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hphi_m_ge : Real.log ((m + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)
          ≤ phiLog ((m + 1 : ℕ) : ℝ) - phiLog (m : ℝ) := by
        unfold phiLog
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_posR hm1_posR)
        rw [Real.log_div (ne_of_gt hm_posR) (ne_of_gt hm1_posR)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hm_posR.le
        have hrew : (m : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) = -((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
        have hrew2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
        push_cast at hmul hrew hrew2 ⊢
        linarith only [hmul, hrew, hrew2]
      have hdiff_le : (phiLog ((a + 1 : ℕ) : ℝ) - phiLog (a : ℝ))
          - (phiLog ((m + 1 : ℕ) : ℝ) - phiLog (m : ℝ))
          ≤ Real.log (((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [Real.log_div (by positivity) (ne_of_gt hm1_posR)]
        linarith only [hphi_a_le, hphi_m_ge]
      refine le_trans hdiff_le ?_
      by_cases hhalf : 2 * r ≤ a
      · -- `r ≤ a / 2`, so `m + 1 ≥ a / 2`!
        have hm1_ge : (a : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
          have : a ≤ 2 * (m + 1) := by dsimp only [m]; omega
          have hR : (a : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hlog_le : Real.log (((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
            ≤ (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < ((a + 1 : ℕ) : ℝ) by positivity) hm1_posR)
          have hrew : ((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            have hnat : a + 1 = m + 1 + r := by dsimp only [m]; omega
            have hR : ((a + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
            rw [hR]; field_simp [ne_of_gt hm1_posR]; ring
          linarith only [h1, hrew]
        have h1_le_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have hsum_le : (r : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) ≤ 4 * (r : ℝ) / (a : ℝ) := by
          have ha1 : (r : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) / ((a : ℝ) / 2) :=
            div_le_div_of_nonneg_left hr_posR.le (by positivity) hm1_ge
          have hb1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) / ((a : ℝ) / 2) :=
            le_trans (div_le_div_of_nonneg_right h1_le_r hm1_posR.le) ha1
          have hrew : (r : ℝ) / ((a : ℝ) / 2) = 2 * (r : ℝ) / (a : ℝ) := by ring
          have hrew2 : 2 * (2 * (r : ℝ) / (a : ℝ)) = 4 * (r : ℝ) / (a : ℝ) := by ring
          linarith only [ha1, hb1, hrew, hrew2]
        have hmul := mul_le_mul_of_nonneg_right hlogea_ge1 (show 0 ≤ 4 * (r : ℝ) / (a : ℝ) by positivity)
        have hrew : 4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ) * (r : ℝ)
            = Real.log (Real.exp 1 * (a : ℝ)) * (4 * (r : ℝ) / (a : ℝ)) := by ring
        linarith only [hlog_le, hsum_le, hmul, hrew]
      · -- `r > a / 2`: `log ((a + 1) / (m + 1)) + 1 / (m + 1) ≤ 2 * log (e * a) ≤ 4 * log (e * a) * r / a`!
        have hr_half : (a : ℝ) / 2 ≤ (r : ℝ) := by
          have : a ≤ 2 * r := by omega
          have hR : (a : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        have hlog_div_le : Real.log (((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
          rw [Real.log_div (by positivity) (ne_of_gt hm1_posR)]
          linarith only [Real.log_nonneg hm1_ge1]
        have hinv_le1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hm1_posR).mpr hm1_ge1
        have h2le : 2 * Real.log (Real.exp 1 * (a : ℝ))
            ≤ (4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ)) * (r : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hr_half (show 0 ≤ 4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ) by positivity)
          have hrew : 4 * Real.log (Real.exp 1 * (a : ℝ)) / (a : ℝ) * ((a : ℝ) / 2)
              = 2 * Real.log (Real.exp 1 * (a : ℝ)) := by field_simp [ne_of_gt ha_pos]; ring
          linarith only [hmul, hrew]
        linarith only [hlog_div_le, hloga1_le, hinv_le1, hlogea_ge1, h2le]
  dsimp only [m] at herr
  linarith only [htel, hid, herr]

/-- Helper: given any profile `d : Fin k → ℕ` summing to `m`, there exists a coloring
`ρ : Fin m → Fin k` realizing `d` (immediate from `card_maps_with_profile_mul_prod_factorial`). -/
private lemma exists_coloring_of_profile {m k : ℕ} (d : Fin k → ℕ) (hd : ∑ c : Fin k, d c = m) :
    ∃ ρ : Fin m → Fin k, ∀ c : Fin k, (colorClassFinset ρ c).card = d c := by
  have hmul := card_maps_with_profile_mul_prod_factorial d hd
  have hpos : 0 < ((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card := by
    by_contra h0
    have heq : ((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card = 0 := by omega
    rw [heq, zero_mul] at hmul
    exact (Nat.factorial_pos m).ne hmul
  rcases Finset.card_pos.mp hpos with ⟨ρ, hρ⟩
  exact ⟨ρ, (Finset.mem_filter.mp hρ).2⟩

/-- Helper: exact multinomial card for functions `S → Option (Fin k)` matching prescribed class
sizes `H_row : Fin k → ℕ` (with `r := ∑ j, H_row j ≤ S.card` and leftover `S.card - r` mapped to `none`). -/
private lemma card_option_profile_mul_factorial {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset α) (H_row : Fin k → ℕ) (hr : ∑ j : Fin k, H_row j ≤ S.card) :
    let F := (Finset.univ : Finset ({v // v ∈ S} → Option (Fin k))).filter (fun f =>
      ∀ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ S} => f v = some j)).card = H_row j)
    F.card * ((S.card - ∑ j : Fin k, H_row j).factorial * ∏ j : Fin k, (H_row j).factorial)
      = S.card.factorial := by
  intro F
  let eS : Fin S.card ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eOpt : Option (Fin k) ≃ Fin (k + 1) :=
    { toFun := fun o => match o with | some j => j.castSucc | none => Fin.last k
      invFun := fun c => if h : c.val < k then some ⟨c.val, h⟩ else none
      left_inv := fun o => by cases o with | none => simp | some j => simp [Fin.castSucc]
      right_inv := fun c => by
        by_cases h : c.val < k
        · simp [h]
        · have hc : c = Fin.last k := by ext; simp only [Fin.val_last]; omega
          simp [hc] }
  let α_prof : Fin (k + 1) → ℕ :=
    fun c => if h : c.val < k then H_row ⟨c.val, h⟩ else S.card - ∑ j : Fin k, H_row j
  have hsum_α : ∑ c : Fin (k + 1), α_prof c = S.card := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin k, α_prof j.castSucc = ∑ j : Fin k, H_row j :=
      Finset.sum_congr rfl fun j _ => by simp [α_prof, j.isLt]
    have hlast : α_prof (Fin.last k) = S.card - ∑ j : Fin k, H_row j := by simp [α_prof]
    rw [hcast, hlast, Nat.add_sub_of_le hr]
  have hprod_α : ∏ c : Fin (k + 1), (α_prof c).factorial
      = (S.card - ∑ j : Fin k, H_row j).factorial * ∏ j : Fin k, (H_row j).factorial := by
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp [α_prof]
    · exact Finset.prod_congr rfl fun j _ => by simp [α_prof, j.isLt]
  let Φ : ({v // v ∈ S} → Option (Fin k)) ≃ (Fin S.card → Fin (k + 1)) :=
    Equiv.arrowCongr eS.symm eOpt
  have hcard_eq : F.card = ((Finset.univ : Finset (Fin S.card → Fin (k + 1))).filter
      (fun g => ∀ c : Fin (k + 1), (colorClassFinset g c).card = α_prof c)).card := by
    refine Finset.card_bij (fun f _ => Φ f) ?_ (fun _ _ _ _ h => Φ.injective h) ?_
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      have hcard_c : (colorClassFinset (Φ f) c).card
          = (Finset.univ.filter (fun v : {v // v ∈ S} => f v = eOpt.symm c)).card := by
        unfold colorClassFinset
        refine Finset.card_bij (fun i _ => eS i) ?_ (fun _ _ _ _ h => eS.injective h) ?_
        · intro i hi
          have hfi : eOpt (f (eS i)) = c := by simpa [Φ, Equiv.arrowCongr] using (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eOpt.eq_symm_apply.mpr hfi⟩
        · intro v hv
          refine ⟨eS.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.apply_symm_apply v⟩
          have hfv : f v = eOpt.symm c := (Finset.mem_filter.mp hv).2
          simp [Φ, Equiv.arrowCongr, hfv]
      rw [hcard_c]
      by_cases hc : c.val < k
      · have hsym : eOpt.symm c = some ⟨c.val, hc⟩ := by simp [eOpt, hc]
        rw [hsym, hf' ⟨c.val, hc⟩]; simp [α_prof, hc]
      · have hsym : eOpt.symm c = none := by simp [eOpt, hc]
        rw [hsym]; simp only [α_prof, hc, ↓reduceDIte]
        have htot : ∑ o : Option (Fin k), (Finset.univ.filter (fun v : {v // v ∈ S} => f v = o)).card = S.card := by
          have h1 : (Finset.univ : Finset {v // v ∈ S}).card = S.card := Fintype.card_coe S
          rw [← h1]
          have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          exact hfib.symm
        rw [Fintype.sum_option] at htot
        have hsum_some : ∑ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ S} => f v = some j)).card
            = ∑ j : Fin k, H_row j := Finset.sum_congr rfl fun j _ => hf' j
        omega
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      refine ⟨Φ.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, Φ.apply_symm_apply g⟩
      have hcard_j : (Finset.univ.filter (fun v : {v // v ∈ S} => Φ.symm g v = some j)).card
          = (colorClassFinset g j.castSucc).card := by
        unfold colorClassFinset
        refine Finset.card_bij (fun v _ => eS.symm v) ?_ (fun _ _ _ _ h => eS.symm.injective h) ?_
        · intro v hv
          have hgv : eOpt.symm (g (eS.symm v)) = some j := by
            simpa [Φ, Equiv.arrowCongr] using (Finset.mem_filter.mp hv).2
          have hge : g (eS.symm v) = eOpt (some j) := eOpt.symm_apply_eq.mp hgv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        · intro i hi
          refine ⟨eS i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.symm_apply_apply i⟩
          have hgi : g i = j.castSucc := (Finset.mem_filter.mp hi).2
          simp [Φ, Equiv.arrowCongr, hgi, eOpt, j.isLt]
      rw [hcard_j, hg' j.castSucc]; simp [α_prof, j.isLt]
  rw [hcard_eq, ← hprod_α]
  exact card_maps_with_profile_mul_prod_factorial α_prof hsum_α

set_option maxHeartbeats 600000 in
/-- **Exact Heavy-Skeleton Permutation Fiber Decomposition (Paper 13 Lemma 5.3):**
For any two colorings `σ, τ₀ : Fin n → Fin k` with profiles `a, b`, any realizable heavy skeleton
`H : Fin k → Fin k → ℕ` (every entry `0` or `≥ 3`, row sums `r i ≤ a i`, col sums `c j ≤ b j`,
total `h := ∑ i, ∑ j, H i j`), any canonical residual colorings `σ', τ' : Fin (n - h) → Fin k`
realizing the residual profiles `a i - r i` and `b j - c j`, and any non-negative function
`f : ℕ → ℝ`, the uniform permutation expectation over `{π ∈ S_n | heavySkeleton σ (τ₀ ∘ π) = H}`
is bounded by `P_exact(H)` times the uniform residual light-table expectation over `S_{n - h}`! -/
theorem perm_heavy_skeleton_decomp {n k : ℕ} (σ τ₀ : Fin n → Fin k)
    (H : Fin k → Fin k → ℕ)
    (_hH_trich : ∀ i j : Fin k, H i j = 0 ∨ 3 ≤ H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - ∑ i : Fin k, ∑ j : Fin k, H i j) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j)
    (f : ℕ → ℝ) (hf_nn : ∀ x : ℕ, 0 ≤ f x) :
    let a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    let r : Fin k → ℕ := fun i => ∑ j : Fin k, H i j
    let c : Fin k → ℕ := fun j => ∑ i : Fin k, H i j
    let h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    (∑ π : Equiv.Perm (Fin n),
        if heavySkeleton σ (fun v => τ₀ (π v)) = H then
          f (overlapBadEdges σ (fun v => τ₀ (π v)))
        else 0) / (n.factorial : ℝ)
      ≤ (((n - h).factorial : ℝ) / (n.factorial : ℝ))
          * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - r i).factorial : ℝ)))
          * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - c j).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
          * ((∑ π' : Equiv.Perm (Fin (n - h)),
                if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
                  f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
                else 0) / ((n - h).factorial : ℝ)) := by
  intro a b r c h
  have hh_le_n : h ≤ n := by
    calc h = ∑ i : Fin k, r i := rfl
      _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hH_row i
      _ = n := sum_card_colorClassFinset σ
  -- Define valid `σ`-skeleton assignments `ValidFσ` and valid `τ₀`-skeleton assignments `ValidFτ`.
  let ValidFσ : Finset (Fin n → Option (Fin k)) :=
    Finset.univ.filter fun f₁ =>
      ∀ i j : Fin k, (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = some j)).card = H i j
  let ValidFτ : Finset (Fin n → Option (Fin k)) :=
    Finset.univ.filter fun f₂ =>
      ∀ i j : Fin k, (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = some i)).card = H i j
  -- Exact card of `ValidFσ` and `ValidFτ` via product over color classes + `card_option_profile_mul_factorial`:
  have hcard_Fσ : (ValidFσ.card : ℝ)
      = (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - r i).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
    -- Biject `ValidFσ` with `Fintype.piFinset (fun i => F_i)` where `F_i` is the per-class option-profile finset!
    let Fi : ∀ i : Fin k, Finset ({v // v ∈ colorClassFinset σ i} → Option (Fin k)) :=
      fun i => Finset.univ.filter fun g =>
        ∀ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ colorClassFinset σ i} => g v = some j)).card = H i j
    have hbij : ValidFσ.card = (Fintype.piFinset Fi).card := by
      refine Finset.card_bij (fun f₁ _ i v => f₁ v.1) ?_ ?_ ?_
      · intro f₁ hf₁
        have hf₁' := (Finset.mem_filter.mp hf₁).2
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rw [← hf₁' i j]
        refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro v hv
          have hv1 : σ v.1 = i := (Finset.mem_filter.mp v.2).2
          have hv2 : f₁ v.1 = some j := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩
        · intro v hv
          obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
          exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, rfl⟩
      · intro f₁ _ f₂ _ heq
        funext v
        have hv : v ∈ colorClassFinset σ (σ v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact congrFun (congrFun heq (σ v)) ⟨v, hv⟩
      · intro g hg
        have hg' := Fintype.mem_piFinset.mp hg
        let f₁ : Fin n → Option (Fin k) := fun v =>
          g (σ v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩, ?_⟩
        · have hgi := (Finset.mem_filter.mp (hg' i)).2 j
          rw [← hgi]
          refine Finset.card_bij (fun v hv => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩⟩)
            ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          · intro v hv
            obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [f₁] at hv2; subst hv1; exact hv2
          · intro v hv
            rcases v with ⟨v, hv'⟩
            have hv1 : σ v = i := (Finset.mem_filter.mp hv').2
            have hv2 : g i ⟨v, hv'⟩ = some j := (Finset.mem_filter.mp hv).2
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, ?_⟩, Subtype.ext rfl⟩
            dsimp only [f₁]; subst hv1; exact hv2
        · funext i ⟨v, hv⟩
          have hv1 : σ v = i := (Finset.mem_filter.mp hv).2
          dsimp only [f₁]; subst hv1; rfl
    have hnat_prod : ValidFσ.card * ∏ i : Fin k, ((a i - r i).factorial * ∏ j : Fin k, (H i j).factorial)
        = ∏ i : Fin k, (a i).factorial := by
      rw [hbij, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ =>
        card_option_profile_mul_factorial (colorClassFinset σ i) (fun j => H i j) (hH_row i)
    have hR : (ValidFσ.card : ℝ) * ∏ i : Fin k, ((((a i - r i).factorial : ℝ)) * ∏ j : Fin k, ((H i j).factorial : ℝ))
        = ∏ i : Fin k, ((a i).factorial : ℝ) := by exact_mod_cast hnat_prod
    have hden_pos : (0 : ℝ) < ∏ i : Fin k, ((((a i - r i).factorial : ℝ)) * ∏ j : Fin k, ((H i j).factorial : ℝ)) :=
      Finset.prod_pos fun i _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [eq_div_of_mul_eq (ne_of_gt hden_pos) hR, Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin k, ((a i).factorial : ℝ))
        / ((∏ i : Fin k, ((a i - r i).factorial : ℝ)) * (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)))
        = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ))
            * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
      rw [Finset.prod_div_distrib]
      have hinv : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
          = 1 / (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := by
        simp [one_div, Finset.prod_inv_distrib]
      rw [hinv]; ring
    exact h1
  have hcard_Fτ : (ValidFτ.card : ℝ)
      = (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - c j).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
    let Fj : ∀ j : Fin k, Finset ({w // w ∈ colorClassFinset τ₀ j} → Option (Fin k)) :=
      fun j => Finset.univ.filter fun g =>
        ∀ i : Fin k, (Finset.univ.filter (fun w : {w // w ∈ colorClassFinset τ₀ j} => g w = some i)).card = H i j
    have hbij : ValidFτ.card = (Fintype.piFinset Fj).card := by
      refine Finset.card_bij (fun f₂ _ j w => f₂ w.1) ?_ ?_ ?_
      · intro f₂ hf₂
        have hf₂' := (Finset.mem_filter.mp hf₂).2
        refine Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [← hf₂' i j]
        refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro w hw
          have hw1 : τ₀ w.1 = j := (Finset.mem_filter.mp w.2).2
          have hw2 : f₂ w.1 = some i := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩
        · intro w hw
          obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
          exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩, rfl⟩
      · intro f₁ _ f₂ _ heq
        funext w
        have hw : w ∈ colorClassFinset τ₀ (τ₀ w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact congrFun (congrFun heq (τ₀ w)) ⟨w, hw⟩
      · intro g hg
        have hg' := Fintype.mem_piFinset.mp hg
        let f₂ : Fin n → Option (Fin k) := fun w =>
          g (τ₀ w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine ⟨f₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩, ?_⟩
        · have hgj := (Finset.mem_filter.mp (hg' j)).2 i
          rw [← hgj]
          refine Finset.card_bij (fun w hw => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩⟩)
            ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          · intro w hw
            obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [f₂] at hw2; subst hw1; exact hw2
          · intro w hw
            rcases w with ⟨w, hw'⟩
            have hw1 : τ₀ w = j := (Finset.mem_filter.mp hw').2
            have hw2 : g j ⟨w, hw'⟩ = some i := (Finset.mem_filter.mp hw).2
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, ?_⟩, Subtype.ext rfl⟩
            dsimp only [f₂]; subst hw1; exact hw2
        · funext j ⟨w, hw⟩
          have hw1 : τ₀ w = j := (Finset.mem_filter.mp hw).2
          dsimp only [f₂]; subst hw1; rfl
    have hnat_prod : ValidFτ.card * ∏ j : Fin k, ((b j - c j).factorial * ∏ i : Fin k, (H i j).factorial)
        = ∏ j : Fin k, (b j).factorial := by
      rw [hbij, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ =>
        card_option_profile_mul_factorial (colorClassFinset τ₀ j) (fun i => H i j) (hH_col j)
    have hR : (ValidFτ.card : ℝ) * ∏ j : Fin k, ((((b j - c j).factorial : ℝ)) * ∏ i : Fin k, ((H i j).factorial : ℝ))
        = ∏ j : Fin k, ((b j).factorial : ℝ) := by exact_mod_cast hnat_prod
    have hden_pos : (0 : ℝ) < ∏ j : Fin k, ((((b j - c j).factorial : ℝ)) * ∏ i : Fin k, ((H i j).factorial : ℝ)) :=
      Finset.prod_pos fun j _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [eq_div_of_mul_eq (ne_of_gt hden_pos) hR, Finset.prod_mul_distrib]
    have hcomm : (∏ j : Fin k, ∏ i : Fin k, ((H i j).factorial : ℝ))
        = (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := Finset.prod_comm
    rw [hcomm]
    have hinv : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        = 1 / (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_div_distrib, hinv]; ring
  -- Partition `S_H := {π | heavySkeleton σ (τ₀ ∘ π) = H}` by `(fσ π, fτ π) ∈ ValidFσ ×ˢ ValidFτ`!
  let S_H : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => heavySkeleton σ (fun v => τ₀ (π v)) = H
  let fσ : Equiv.Perm (Fin n) → (Fin n → Option (Fin k)) := fun π v =>
    if 3 ≤ overlapMatrix σ (fun u => τ₀ (π u)) (σ v) (τ₀ (π v)) then some (τ₀ (π v)) else none
  let fτ : Equiv.Perm (Fin n) → (Fin n → Option (Fin k)) := fun π w =>
    if 3 ≤ overlapMatrix σ (fun u => τ₀ (π u)) (σ (π.symm w)) (τ₀ w) then some (σ (π.symm w)) else none
  have hmaps : ∀ π ∈ S_H, (fσ π, fτ π) ∈ ValidFσ ×ˢ ValidFτ := by
    intro π hπ
    have hH_eq : heavySkeleton σ (fun v => τ₀ (π v)) = H := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩⟩
    · have hcell : heavySkeleton σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
      unfold heavySkeleton at hcell
      by_cases h3 : 3 ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j
      · simp only [h3, ↓reduceIte] at hcell; rw [← hcell]; unfold overlapMatrix
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fσ]
        constructor
        · rintro ⟨rfl, hfv⟩
          split_ifs at hfv with hge
          exact ⟨rfl, Option.some.inj hfv⟩
        · rintro ⟨rfl, rfl⟩; simp [h3]
      · simp only [h3, ↓reduceIte] at hcell; rw [← hcell]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
        obtain ⟨_, rfl, hfv⟩ := Finset.mem_filter.mp hv
        dsimp only [fσ] at hfv
        split_ifs at hfv with hge
        have hj := Option.some.inj hfv; subst hj; exact h3 hge
    · have hcell : heavySkeleton σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
      unfold heavySkeleton at hcell
      by_cases h3 : 3 ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j
      · simp only [h3, ↓reduceIte] at hcell; rw [← hcell]; unfold overlapMatrix
        refine Finset.card_bij (fun w _ => π.symm w) ?_ (fun _ _ _ _ h => π.symm.injective h) ?_
        · intro w hw
          obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
          dsimp only [fτ] at hw2
          split_ifs at hw2 with hge
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj hw2, by simp [hw1]⟩
        · intro v hv
          obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
          refine ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, ?_⟩, π.symm_apply_apply v⟩
          dsimp only [fτ]; simp [hv1, hv2, h3]
      · simp only [h3, ↓reduceIte] at hcell; rw [← hcell]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
        dsimp only [fτ] at hw2
        split_ifs at hw2 with hge
        have hi := Option.some.inj hw2; rw [hi, hw1] at hge; exact h3 hge
  -- Step 2: For each fixed `(f₁, f₂) ∈ ValidFσ ×ˢ ValidFτ`, bound the fiber sum!
  set R_res : ℝ := ∑ π' : Equiv.Perm (Fin (n - h)),
    if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
      f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
    else 0
  have hfiber_le : ∀ p ∈ ValidFσ ×ˢ ValidFτ,
      ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p), f (overlapBadEdges σ (fun v => τ₀ (π v)))
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res := by
    intro ⟨f₁, f₂⟩ hp
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hp
    have hf₁' := (Finset.mem_filter.mp hf₁).2
    have hf₂' := (Finset.mem_filter.mp hf₂).2
    let Uij : Fin k × Fin k → Finset (Fin n) := fun q =>
      Finset.univ.filter (fun v => σ v = q.1 ∧ f₁ v = some q.2)
    let Vij : Fin k × Fin k → Finset (Fin n) := fun q =>
      Finset.univ.filter (fun w => τ₀ w = q.2 ∧ f₂ w = some q.1)
    let Ures : Finset (Fin n) := Finset.univ.filter (fun v => f₁ v = none)
    let Vres : Finset (Fin n) := Finset.univ.filter (fun w => f₂ w = none)
    have hUres_i : ∀ i : Fin k, (Ures.filter (fun v => σ v = i)).card = a i - r i := by
      intro i
      have htot : ∑ o : Option (Fin k),
          (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = o)).card = a i := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f₁) (s := colorClassFinset σ i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        dsimp only [a]; rw [hfib]
        refine Finset.sum_congr rfl fun o _ => ?_
        congr 1; ext v; simp [colorClassFinset]
      rw [Fintype.sum_option] at htot
      have hsome : ∑ j : Fin k, (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = some j)).card = r i :=
        Finset.sum_congr rfl fun j _ => hf₁' i j
      have hnone : (Ures.filter (fun v => σ v = i)).card
          = (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = none)).card := by
        congr 1; ext v; simp [Ures, and_comm]
      rw [hnone]; omega
    have hVres_j : ∀ j : Fin k, (Vres.filter (fun w => τ₀ w = j)).card = b j - c j := by
      intro j
      have htot : ∑ o : Option (Fin k),
          (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = o)).card = b j := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f₂) (s := colorClassFinset τ₀ j)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        dsimp only [b]; rw [hfib]
        refine Finset.sum_congr rfl fun o _ => ?_
        congr 1; ext w; simp [colorClassFinset]
      rw [Fintype.sum_option] at htot
      have hsome : ∑ i : Fin k, (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = some i)).card = c j :=
        Finset.sum_congr rfl fun i _ => hf₂' i j
      have hnone : (Vres.filter (fun w => τ₀ w = j)).card
          = (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = none)).card := by
        congr 1; ext w; simp [Vres, and_comm]
      rw [hnone]; omega
    -- Construct color-preserving bijections `eU : Fin (n - h) ≃ {v // v ∈ Ures}` and `eV : Fin (n - h) ≃ {w // w ∈ Vres}`!
    have heU_ex : ∃ eU : Fin (n - h) ≃ {v // v ∈ Ures}, ∀ x, σ (eU x).1 = σ' x := by
      have hclass : ∀ i : Fin k, Nonempty ({x : Fin (n - h) // σ' x = i} ≃ {v : {v // v ∈ Ures} // σ v.1 = i}) := fun i => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        have h1 : Fintype.card {x : Fin (n - h) // σ' x = i} = (colorClassFinset σ' i).card := by
          rw [Fintype.card_subtype]; rfl
        have h2 : Fintype.card {v : {v // v ∈ Ures} // σ v.1 = i} = (Ures.filter (fun v => σ v = i)).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro v hv; exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
          · intro v hv; obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
            exact ⟨⟨v, hv1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, rfl⟩
        rw [h1, h2, hσ' i, hUres_i i]
      let gi := fun i => Classical.choice (hclass i)
      let e1 : Fin (n - h) ≃ Σ i : Fin k, {x : Fin (n - h) // σ' x = i} := (Equiv.sigmaFiberEquiv σ').symm
      let e2 : (Σ i : Fin k, {x : Fin (n - h) // σ' x = i}) ≃ (Σ i : Fin k, {v : {v // v ∈ Ures} // σ v.1 = i}) :=
        Equiv.sigmaCongrRight gi
      let e3 : (Σ i : Fin k, {v : {v // v ∈ Ures} // σ v.1 = i}) ≃ {v // v ∈ Ures} :=
        Equiv.sigmaFiberEquiv (fun v : {v // v ∈ Ures} => σ v.1)
      refine ⟨(e1.trans e2).trans e3, fun x => ?_⟩
      change σ ((gi (σ' x) ⟨x, rfl⟩).1).1 = σ' x
      exact (gi (σ' x) ⟨x, rfl⟩).2
    have heV_ex : ∃ eV : Fin (n - h) ≃ {w // w ∈ Vres}, ∀ y, τ₀ (eV y).1 = τ' y := by
      have hclass : ∀ j : Fin k, Nonempty ({y : Fin (n - h) // τ' y = j} ≃ {w : {w // w ∈ Vres} // τ₀ w.1 = j}) := fun j => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        have h1 : Fintype.card {y : Fin (n - h) // τ' y = j} = (colorClassFinset τ' j).card := by
          rw [Fintype.card_subtype]; rfl
        have h2 : Fintype.card {w : {w // w ∈ Vres} // τ₀ w.1 = j} = (Vres.filter (fun w => τ₀ w = j)).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩
          · intro w hw; obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
            exact ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩, rfl⟩
        rw [h1, h2, hτ' j, hVres_j j]
      let gj := fun j => Classical.choice (hclass j)
      let e1 : Fin (n - h) ≃ Σ j : Fin k, {y : Fin (n - h) // τ' y = j} := (Equiv.sigmaFiberEquiv τ').symm
      let e2 : (Σ j : Fin k, {y : Fin (n - h) // τ' y = j}) ≃ (Σ j : Fin k, {w : {w // w ∈ Vres} // τ₀ w.1 = j}) :=
        Equiv.sigmaCongrRight gj
      let e3 : (Σ j : Fin k, {w : {w // w ∈ Vres} // τ₀ w.1 = j}) ≃ {w // w ∈ Vres} :=
        Equiv.sigmaFiberEquiv (fun w : {w // w ∈ Vres} => τ₀ w.1)
      refine ⟨(e1.trans e2).trans e3, fun y => ?_⟩
      change τ₀ ((gj (τ' y) ⟨y, rfl⟩).1).1 = τ' y
      exact (gj (τ' y) ⟨y, rfl⟩).2
    rcases heU_ex with ⟨eU, heU⟩
    rcases heV_ex with ⟨eV, heV⟩
    -- Define the target product type `T := (∀ q : Fin k × Fin k, {v // v ∈ Uij q} ≃ {w // w ∈ Vij q}) × Equiv.Perm (Fin (n - h))`!
    let HeavyBij := ∀ q : Fin k × Fin k, {v // v ∈ Uij q} ≃ {w // w ∈ Vij q}
    have hcard_HeavyBij : (Fintype.card HeavyBij : ℝ) = ∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ) := by
      have hnat : Fintype.card HeavyBij = ∏ i : Fin k, ∏ j : Fin k, (H i j).factorial := by
        rw [Fintype.card_pi, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        have hU : Fintype.card {v // v ∈ Uij (i, j)} = H i j := by rw [Fintype.card_coe]; exact hf₁' i j
        have hV : Fintype.card {w // w ∈ Vij (i, j)} = H i j := by rw [Fintype.card_coe]; exact hf₂' i j
        have heq : {v // v ∈ Uij (i, j)} ≃ {w // w ∈ Vij (i, j)} := Fintype.equivOfCardEq (hU.trans hV.symm)
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hU]
      exact_mod_cast hnat
    -- For every `π` in the fiber `Fib := S_H.filter (fun π => (fσ π, fτ π) = (f₁, f₂))`, extract `(φ, π')`!
    let Fib := S_H.filter (fun π => (fσ π, fτ π) = (f₁, f₂))
    have hmap_fib : ∀ π ∈ Fib,
        ∃ z : HeavyBij × Equiv.Perm (Fin (n - h)),
          (∀ q : Fin k × Fin k, ∀ v : {v // v ∈ Uij q}, (z.1 q v).1 = π v.1) ∧
          (∀ x : Fin (n - h), (eV (z.2 x)).1 = π (eU x).1) ∧
          (∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (z.2 w)) i j ≤ 2) ∧
          overlapBadEdges σ (fun v => τ₀ (π v)) = skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (z.2 w)) := by
      intro π hπ
      obtain ⟨hπS, hfeq⟩ := Finset.mem_filter.mp hπ
      have hH_eq : heavySkeleton σ (fun v => τ₀ (π v)) = H := (Finset.mem_filter.mp hπS).2
      have hf1_eq : fσ π = f₁ := congrArg Prod.fst hfeq
      have hf2_eq : fτ π = f₂ := congrArg Prod.snd hfeq
      have hπ_Ures : ∀ v : Fin n, v ∈ Ures ↔ π v ∈ Vres := fun v => by
        simp only [Ures, Vres, Finset.mem_filter, Finset.mem_univ, true_and, ← hf1_eq, ← hf2_eq, fσ, fτ,
          Equiv.symm_apply_apply]
        split_ifs <;> simp
      have hπ_Uij : ∀ (q : Fin k × Fin k) (v : Fin n), v ∈ Uij q ↔ π v ∈ Vij q := fun q v => by
        simp only [Uij, Vij, Finset.mem_filter, Finset.mem_univ, true_and, ← hf1_eq, ← hf2_eq, fσ, fτ,
          Equiv.symm_apply_apply]
        split_ifs with h3
        · constructor
          · rintro ⟨h1, h2⟩; exact ⟨Option.some.inj h2, congrArg some h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨Option.some.inj h2, congrArg some h1⟩
        · simp
      let φ : HeavyBij := fun q =>
        { toFun := fun v => ⟨π v.1, (hπ_Uij q v.1).mp v.2⟩
          invFun := fun w => ⟨π.symm w.1, (hπ_Uij q (π.symm w.1)).mpr (by simp [w.2])⟩
          left_inv := fun v => Subtype.ext (π.symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext (π.apply_symm_apply w.1) }
      let π_res : {v // v ∈ Ures} ≃ {w // w ∈ Vres} :=
        { toFun := fun v => ⟨π v.1, (hπ_Ures v.1).mp v.2⟩
          invFun := fun w => ⟨π.symm w.1, (hπ_Ures (π.symm w.1)).mpr (by simp [w.2])⟩
          left_inv := fun v => Subtype.ext (π.symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext (π.apply_symm_apply w.1) }
      let π' : Equiv.Perm (Fin (n - h)) := (eU.trans π_res).trans eV.symm
      have hπ'_act : ∀ x : Fin (n - h), (eV (π' x)).1 = π (eU x).1 := fun x => by
        dsimp only [π', Equiv.trans_apply, π_res]; simp
      have hM_cell : ∀ i j : Fin k,
          overlapMatrix σ' (fun w => τ' (π' w)) i j =
            if 3 ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j then 0
            else overlapMatrix σ (fun u => τ₀ (π u)) i j := fun i j => by
        unfold overlapMatrix
        have hbij_res : (Finset.univ.filter (fun x : Fin (n - h) => σ' x = i ∧ τ' (π' x) = j)).card
            = (Ures.filter (fun v : Fin n => σ v = i ∧ τ₀ (π v) = j)).card := by
          refine Finset.card_bij (fun x _ => (eU x).1) ?_
            (fun _ _ _ _ h => eU.injective (Subtype.ext h)) ?_
          · intro x hx
            obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
            refine Finset.mem_filter.mpr ⟨(eU x).2, ?_, ?_⟩
            · rw [heU x, hx1]
            · rw [← hπ'_act x, heV (π' x), hx2]
          · intro v hv
            obtain ⟨hvU, hv1, hv2⟩ := Finset.mem_filter.mp hv
            refine ⟨eU.symm ⟨v, hvU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · rw [← heU]; simpa using hv1
            · rw [← heV, hπ'_act]; simpa using hv2
            · simp
        rw [hbij_res]
        split_ifs with h3
        · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
          obtain ⟨hvU, hv1, hv2⟩ := Finset.mem_filter.mp hv
          have hnone : fσ π v = none := by rw [hf1_eq]; exact (Finset.mem_filter.mp hvU).2
          dsimp only [fσ] at hnone; rw [hv1, hv2] at hnone
          split_ifs at hnone with hge
          exact hge h3
        · congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ures, ← hf1_eq, fσ]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; refine ⟨?_, h1, h2⟩; rw [h1, h2]
            split_ifs with hge
            · exact absurd hge h3
            · rfl
      have hle2 : ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 := fun i j => by
        rw [hM_cell i j]; split_ifs with h3 <;> omega
      have hbad : overlapBadEdges σ (fun v => τ₀ (π v))
          = skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)) := by
        unfold overlapBadEdges skeletonBadEdges
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcell : heavySkeleton σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
        unfold heavySkeleton at hcell
        rw [hM_cell i j, ← hcell]
        split_ifs <;> simp
      exact ⟨(φ, π'), fun _ _ => rfl, hπ'_act, hle2, hbad⟩
    choose zOf hzOf using hmap_fib
    -- Injectivity of `π ↦ zOf π hπ` on `Fib`!
    have hz_inj : ∀ π₁ (h₁ : π₁ ∈ Fib), ∀ π₂ (h₂ : π₂ ∈ Fib), zOf π₁ h₁ = zOf π₂ h₂ → π₁ = π₂ := by
      intro π₁ h₁ π₂ h₂ heq
      ext v
      rcases hfv : f₁ v with _ | j
      · have hvU : v ∈ Ures := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
        set x := eU.symm ⟨v, hvU⟩
        have h1 := (hzOf π₁ h₁).2.1 x
        have h2 := (hzOf π₂ h₂).2.1 x
        have heU_x : (eU x).1 = v := by simp [x]
        rw [heU_x] at h1 h2
        rw [← h1, ← h2, congrArg Prod.snd heq]
      · have hvU : v ∈ Uij (σ v, j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hfv⟩
        have h1 := (hzOf π₁ h₁).1 (σ v, j) ⟨v, hvU⟩
        have h2 := (hzOf π₂ h₂).1 (σ v, j) ⟨v, hvU⟩
        rw [← h1, ← h2]
        have hfst : (zOf π₁ h₁).1 = (zOf π₂ h₂).1 := congrArg Prod.fst heq
        rw [hfst]
    -- Bound the sum over `Fib` by summing over `HeavyBij × Equiv.Perm (Fin (n - h))`!
    let target : HeavyBij × Equiv.Perm (Fin (n - h)) → ℝ := fun z =>
      if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (z.2 w)) i j ≤ 2 then
        f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (z.2 w)))
      else 0
    have hsum_target : ∑ z : HeavyBij × Equiv.Perm (Fin (n - h)), target z
        = (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res := by
      rw [Fintype.sum_prod_type]
      simp only [target, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard_HeavyBij]
      rfl
    rw [← hsum_target]
    -- Re-index `Fib` via `zOf` into `Finset.univ : Finset (HeavyBij × Equiv.Perm (Fin (n - h)))`!
    have hrew_fib : ∑ π ∈ Fib, f (overlapBadEdges σ (fun v => τ₀ (π v)))
        = ∑ π ∈ Fib.attach, target (zOf π.1 π.2) := by
      rw [← Finset.sum_attach Fib (fun π => f (overlapBadEdges σ (fun v => τ₀ (π v))))]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only [target]
      rw [ite_eq_left_iff.mpr (fun h => absurd (hzOf π.1 π.2).2.2.1 h), (hzOf π.1 π.2).2.2.2]
    rw [hrew_fib]
    have hinj_att : Function.Injective (fun π : {π // π ∈ Fib} => zOf π.1 π.2) :=
      fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ h => Subtype.ext (hz_inj π₁ h₁ π₂ h₂ h)
    calc
      ∑ π ∈ Fib.attach, target (zOf π.1 π.2)
          = ∑ z ∈ Fib.attach.image (fun π => zOf π.1 π.2), target z :=
            (Finset.sum_image (fun a _ b _ h => hinj_att h)).symm
      _ ≤ ∑ z ∈ (Finset.univ : Finset (HeavyBij × Equiv.Perm (Fin (n - h)))), target z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
              dsimp only [target]; split_ifs; exact hf_nn _; exact le_rfl
  -- Step 3: Sum `hfiber_le` over `(f₁, f₂) ∈ ValidFσ ×ˢ ValidFτ` and cancel `∏_{i, j} H_{ij}!`!
  have hsum_SH : ∑ π : Equiv.Perm (Fin n),
      (if heavySkeleton σ (fun v => τ₀ (π v)) = H then
        f (overlapBadEdges σ (fun v => τ₀ (π v)))
      else 0)
      = ∑ p ∈ ValidFσ ×ˢ ValidFτ, ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p),
          f (overlapBadEdges σ (fun v => τ₀ (π v))) := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsum_SH]
  have htot_le : (∑ p ∈ ValidFσ ×ˢ ValidFτ, ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p),
        f (overlapBadEdges σ (fun v => τ₀ (π v))))
      ≤ ((ValidFσ.card : ℝ) * (ValidFτ.card : ℝ))
          * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
    calc
      _ ≤ ∑ _p ∈ ValidFσ ×ˢ ValidFτ, (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res :=
            Finset.sum_le_sum hfiber_le
      _ = ((ValidFσ ×ˢ ValidFτ).card : ℝ)
            * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((ValidFσ.card : ℝ) * (ValidFτ.card : ℝ))
            * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
            rw [Finset.card_product, Nat.cast_mul]
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnhfac_pos : (0 : ℝ) < ((n - h).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hHfac_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine le_trans (div_le_div_of_nonneg_right htot_le hnfac_pos.le) (le_of_eq ?_)
  rw [hcard_Fσ, hcard_Fτ]
  have hcancel : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
      * (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    exact one_div_mul_cancel (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  set A := ∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ)
  set B := ∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - c j).factorial : ℝ)
  set I := ∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ)
  set P := ∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)
  have hIP : I * P = 1 := hcancel
  have hrew : (A * I * (B * I) * (P * R_res)) / (n.factorial : ℝ)
      = (A * B * I * (I * P) * R_res) / (n.factorial : ℝ) := by ring
  rw [hrew, hIP, mul_one]
  field_simp [ne_of_gt hnfac_pos, ne_of_gt hnhfac_pos]

/-! ### Part 2: Secant Decoupling, Residual Light Table, & Medium-Cell Sum -/

/-- **Convex Secant Decoupling for Region III (Paper 13 Lemma 5.4(1)):**
Whenever `h_G / n ≤ 3 / 4` and `h_G + h_med ≤ n`, the `g`-entropy term decouples into the
giant-only `g`-entropy term plus `(2387 / 1000) * h_med`! -/
theorem regionIII_secant_decoupling {n k : ℕ} (hn : 1 ≤ n)
    (a b : Fin k → ℕ) (G H_med : Fin k → Fin k → ℕ)
    (ha_pos : ∀ i : Fin k, 1 ≤ a i) (hb_pos : ∀ j : Fin k, 1 ≤ b j)
    (hG_row : ∀ i : Fin k, ∑ j : Fin k, (G i j + H_med i j) ≤ a i)
    (hG_col : ∀ j : Fin k, ∑ i : Fin k, (G i j + H_med i j) ≤ b j)
    (hG_match_row : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < G i j)).card ≤ 1)
    (hG_match_col : ∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => 0 < G i j)).card ≤ 1)
    (h_tot_le : (∑ i : Fin k, ∑ j : Fin k, (G i j + H_med i j)) ≤ n)
    (hαG_le : ((∑ i : Fin k, ∑ j : Fin k, G i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) :
    let r : Fin k → ℕ := fun i => ∑ j : Fin k, (G i j + H_med i j)
    let c : Fin k → ℕ := fun j => ∑ i : Fin k, (G i j + H_med i j)
    let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
    let h_med : ℕ := ∑ i : Fin k, ∑ j : Fin k, H_med i j
    let h : ℕ := h_G + h_med
    (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
      - ∑ i : Fin k, (a i : ℝ) * gFun ((r i : ℝ) / (a i : ℝ))
      - ∑ j : Fin k, (b j : ℝ) * gFun ((c j : ℝ) / (b j : ℝ))
      ≤ ((n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
          - ∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
                  + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
              else 0)
        + (2387 / 1000 : ℝ) * (h_med : ℝ) := by
  intro r c h_G h_med h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, (G i j + H_med i j) := by
    dsimp only [h, h_G, h_med]
    simp_rw [Finset.sum_add_distrib]
  have hh_le_nR : (h : ℝ) ≤ (n : ℝ) := by rw [hh_eq]; exact_mod_cast h_tot_le
  set α_G : ℝ := (h_G : ℝ) / (n : ℝ)
  set α_med : ℝ := (h_med : ℝ) / (n : ℝ)
  have hαG_nn : 0 ≤ α_G := by positivity
  have hαmed_nn : 0 ≤ α_med := by positivity
  have hsum_α : (h : ℝ) / (n : ℝ) = α_G + α_med := by
    dsimp only [h, α_G, α_med]; push_cast; ring
  have hsum_α_le1 : α_G + α_med ≤ 1 := by
    rw [← hsum_α]; exact (div_le_one hn_pos).mpr hh_le_nR
  -- Step 1: Convex secant bound `n * gFun (α_G + α_med) ≤ n * gFun α_G + (2387 / 1000) * h_med`!
  have hsec_top : (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
      ≤ (n : ℝ) * gFun α_G + (2387 / 1000 : ℝ) * (h_med : ℝ) := by
    rw [hsum_α]
    have h1m_pos : 0 < 1 - α_G := by linarith only [hαG_le]
    set t : ℝ := α_med / (1 - α_G)
    have ht0 : 0 ≤ t := div_nonneg hαmed_nn h1m_pos.le
    have ht1 : t ≤ 1 := (div_le_one h1m_pos).mpr (by linarith only [hsum_α_le1])
    have hconv := gFun_convexOn.2
      (show α_G ∈ Set.Icc (0 : ℝ) 1 from ⟨hαG_nn, by linarith only [hαG_le]⟩)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
      (show 0 ≤ 1 - t by linarith only [ht1]) ht0 (by ring)
    simp only [smul_eq_mul, mul_one, gFun_one] at hconv
    have hpt : (1 - t) * α_G + t = α_G + α_med := by
      dsimp only [t]; field_simp [ne_of_gt h1m_pos]; ring
    rw [hpt] at hconv
    have hslope_eq : (1 - gFun α_G) / (1 - α_G) = 1 - Real.log (1 - α_G) := by
      unfold gFun; field_simp [ne_of_gt h1m_pos]; ring
    have hslope_le : 1 - Real.log (1 - α_G) ≤ 2387 / 1000 := by
      have hsec := alpha_G_secant_decoupling hαG_nn hαG_le
      linarith only [hsec.1, hsec.2.1]
    have hconv' : gFun (α_G + α_med) ≤ gFun α_G + (1 - Real.log (1 - α_G)) * α_med := by
      have hrw : (1 - t) * gFun α_G + t = gFun α_G + ((1 - gFun α_G) / (1 - α_G)) * α_med := by
        dsimp only [t]; field_simp [ne_of_gt h1m_pos]; ring
      rw [hrw, hslope_eq] at hconv; exact hconv
    have hmul1 := mul_le_mul_of_nonneg_right hslope_le hαmed_nn
    have hconv2 : gFun (α_G + α_med) ≤ gFun α_G + 2387 / 1000 * α_med := by linarith only [hconv', hmul1]
    have hmul2 := mul_le_mul_of_nonneg_left hconv2 hn_pos.le
    have hrew : (n : ℝ) * (gFun α_G + 2387 / 1000 * α_med)
        = (n : ℝ) * gFun α_G + 2387 / 1000 * (h_med : ℝ) := by
      dsimp only [α_med]; field_simp [ne_of_gt hn_pos]
    linarith only [hmul2, hrew]
  -- Step 2: Row lower bound `∑ i, a_i * gFun (r_i / a_i) ≥ ∑ i, ∑ j, if 0 < G i j then a_i * gFun (G_{ij} / a_i) else 0`!
  have hrow_ge : ∑ i : Fin k, ∑ j : Fin k, (if 0 < G i j then (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) else 0)
      ≤ ∑ i : Fin k, (a i : ℝ) * gFun ((r i : ℝ) / (a i : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    have hri_le1 : (r i : ℝ) / (a i : ℝ) ≤ 1 := (div_le_one hai_pos).mpr (by exact_mod_cast hG_row i)
    set S_i := Finset.univ.filter (fun j : Fin k => 0 < G i j)
    rw [← Finset.sum_filter]
    change ∑ j ∈ S_i, (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) ≤ _
    rcases S_i.eq_empty_or_nonempty with hEmp | ⟨j₀, hj₀⟩
    · rw [hEmp, Finset.sum_empty]
      exact mul_nonneg hai_pos.le (gFun_nonneg (by positivity) hri_le1)
    · have hsing : S_i = {j₀} := Finset.card_le_one.mp (hG_match_row i) |> fun h1 => by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj => h1 j hj j₀ hj₀, fun h => h ▸ hj₀⟩
      rw [hsing, Finset.sum_singleton]
      have hG_le_r : G i j₀ ≤ r i := by
        calc G i j₀ ≤ G i j₀ + H_med i j₀ := Nat.le_add_right _ _
          _ ≤ ∑ j : Fin k, (G i j + H_med i j) :=
              Finset.single_le_sum (f := fun j => G i j + H_med i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
      refine mul_le_mul_of_nonneg_left (gFun_mono (by positivity) ?_ hri_le1) hai_pos.le
      exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le_r) hai_pos.le
  -- Step 3: Column lower bound `∑ j, b_j * gFun (c_j / b_j) ≥ ∑ i, ∑ j, if 0 < G i j then b_j * gFun (G_{ij} / b_j) else 0`!
  have hcol_ge : ∑ i : Fin k, ∑ j : Fin k, (if 0 < G i j then (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ)) else 0)
      ≤ ∑ j : Fin k, (b j : ℝ) * gFun ((c j : ℝ) / (b j : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hbj_pos : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr (hb_pos j)
    have hcj_le1 : (c j : ℝ) / (b j : ℝ) ≤ 1 := (div_le_one hbj_pos).mpr (by exact_mod_cast hG_col j)
    set T_j := Finset.univ.filter (fun i : Fin k => 0 < G i j)
    rw [← Finset.sum_filter]
    change ∑ i ∈ T_j, (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ)) ≤ _
    rcases T_j.eq_empty_or_nonempty with hEmp | ⟨i₀, hi₀⟩
    · rw [hEmp, Finset.sum_empty]
      exact mul_nonneg hbj_pos.le (gFun_nonneg (by positivity) hcj_le1)
    · have hsing : T_j = {i₀} := Finset.card_le_one.mp (hG_match_col j) |> fun h1 => by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun hi => h1 i hi i₀ hi₀, fun h => h ▸ hi₀⟩
      rw [hsing, Finset.sum_singleton]
      have hG_le_c : G i₀ j ≤ c j := by
        calc G i₀ j ≤ G i₀ j + H_med i₀ j := Nat.le_add_right _ _
          _ ≤ ∑ i : Fin k, (G i j + H_med i j) :=
              Finset.single_le_sum (f := fun i => G i j + H_med i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      refine mul_le_mul_of_nonneg_left (gFun_mono (by positivity) ?_ hcj_le1) hbj_pos.le
      exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le_c) hbj_pos.le
  have hsplit_sum :
      (∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0)
        = (∑ i : Fin k, ∑ j : Fin k, if 0 < G i j then (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) else 0)
          + (∑ i : Fin k, ∑ j : Fin k, if 0 < G i j then (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  linarith only [hsec_top, hrow_ge, hcol_ge, hsplit_sum]

set_option maxHeartbeats 600000 in
/-- **Residual Light-Table Bound for `h ≤ n / 2` (Paper 13 Lemma 5.4(2)):**
Combines `hypergeom_overlap_global_tangent_envelope`, `hypergeom_poisson_mgf_cancellation_bound`,
and `engine2_residual_light_table_single` to bound the conditional residual expectation on
`n' = n - h ≥ n / 2` vertices by `3 * exp (q_M * C(H) + (1 / log n) * h)`. -/
theorem regionIII_residual_half_bound {n M k s_max h : ℕ} {t_cap : ℝ}
    (hn : 10000 ≤ n) (_hk : 1 ≤ k) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hs_max : 1 ≤ s_max) (hh_half : 2 * h ≤ n)
    (htcap_nn : 0 ≤ t_cap) (htcap_le : t_cap ≤ (s_max : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : 100000 ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hpM_s2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
  intro N F₁ F₂ p_M q_M
  let n' : ℕ := n - h
  set c₀ : ℕ := skeletonBadEdges H
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hn'_lo : n / 2 ≤ n' := by dsimp only [n']; omega
  have hn'_hi : n' ≤ n := Nat.sub_le n h
  have hn'_ge : (n : ℝ) / 2 ≤ (n' : ℝ) := by
    have hR : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_half
    have hcast : (n' : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
    linarith only [hR, hcast]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith only [hn'_ge, hn_pos]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hN'_ge : (n' : ℝ) ^ 2 / 4 ≤ (n'.choose 2 : ℝ) := by
    rw [choose_two_cast]; nlinarith only [hn'_ge, hnR]
  have hN'_pos : (0 : ℝ) < (n'.choose 2 : ℝ) := by linarith only [hN'_ge, show (0 : ℝ) < (n' : ℝ) ^ 2 / 4 by positivity]
  have hpM_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
  have hpM_sm : p_M ≤ 2 / 100000 :=
    le_trans hpM_hi (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn)
  -- Bound `F₁, F₂ ≤ n * s_max / 2 ≤ N / 8` and `c₀ ≤ min(F₁, F₂)` and `c₀ ≤ s_max * h / 2`!
  have hF_bound : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
    have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hs_rpow, h84, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hF1_N8 : (F₁ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
  have hF2_N8 : (F₂ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    have hR : ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hF1_N8, hF2_N8, hM_N8, hN_pos]
    exact_mod_cast hR
  have hc₀_le_F1 : c₀ ≤ F₁ := by
    dsimp only [c₀, skeletonBadEdges, F₁]; rw [card_monoEdges σ]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsum_ch : ∑ j : Fin k, (H i j).choose 2 ≤ (∑ j : Fin k, H i j).choose 2 := by
      have hgen : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y => by
            have h1 : 2 * x.choose 2 = x * (x - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
            have h2 : 2 * y.choose 2 = y * (y - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
            have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
            have h4 : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
              rcases x with _ | x
              · simp
              · rcases y with _ | y
                · simp
                · have hxy : (x + 1 + (y + 1) - 1) = x + y + 1 := by omega
                  rw [hxy, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
            omega
          exact le_trans (Nat.add_le_add_left ih _) (hadd _ _)
      exact le_trans (hgen Finset.univ (fun j => H i j)) le_rfl
    exact le_trans hsum_ch (Nat.choose_le_choose 2 (hH_row i))
  have hc₀_le_F2 : c₀ ≤ F₂ := by
    dsimp only [c₀, skeletonBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsum_ch : ∑ i : Fin k, (H i j).choose 2 ≤ (∑ i : Fin k, H i j).choose 2 := by
      have hgen : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ i ∈ S, (g i).choose 2 ≤ (∑ i ∈ S, g i).choose 2 := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y => by
            have h1 : 2 * x.choose 2 = x * (x - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
            have h2 : 2 * y.choose 2 = y * (y - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
            have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by
              rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
            have h4 : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
              rcases x with _ | x
              · simp
              · rcases y with _ | y
                · simp
                · have hxy : (x + 1 + (y + 1) - 1) = x + y + 1 := by omega
                  rw [hxy, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
            omega
          exact le_trans (Nat.add_le_add_left ih _) (hadd _ _)
      exact le_trans (hgen Finset.univ (fun i => H i j)) le_rfl
    exact le_trans hsum_ch (Nat.choose_le_choose 2 (hH_col j))
  have hc₀_le_sh : (c₀ : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 := by
    dsimp only [c₀, skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
        ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hHij : (H i j : ℝ) ≤ (s_max : ℝ) := by
        have hle : H i j ≤ s_max := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          (le_trans (hH_row i) (hσ_max i))
        exact_mod_cast hle
      nlinarith only [hHij, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have hsum_h : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
    calc
      ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
          ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := h1
      _ = (∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ)) * (s_max : ℝ) / 2 := by
            simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (s_max : ℝ) * (h : ℝ) / 2 := by rw [hsum_h]; ring
  -- Apply `hypergeom_overlap_global_tangent_envelope` at `c₀`!
  set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
      dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith only [hcast, hF1_N8, hF2_N8, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_N8]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; refine Real.log_nonneg ((one_le_div hM0m_pos).mpr ?_)
    exact_mod_cast Nat.sub_le M0 M
  have hθ_le_2p : θ ≤ 2 * p_M := by
    dsimp only [θ]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hM0_pos hM0m_pos)
    have hrew : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
      have hM0m_cast : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
      rw [hM0m_cast]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_cast]]; ring
    have h2 : (M : ℝ) / ((M0 - M : ℕ) : ℝ) ≤ (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hM0m_ge
    have h3 : (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M := by dsimp only [p_M]; ring
    linarith only [h1, hrew, h2, h3]
  have hθ_hi : θ ≤ 4 / Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpM_hi zero_le_two
    linarith only [hθ_le_2p, this, show 2 * (2 / Real.log (n : ℝ)) = 4 / Real.log (n : ℝ) by ring]
  have hθs2 : θ * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000 := by
    have h1 := mul_le_mul_of_nonneg_right hθ_le_2p (sq_nonneg (s_max : ℝ))
    dsimp only [p_M, N] at h1
    linarith only [h1, hpM_s2, hrpow_pos (16 / 100 : ℝ),
      show 2 * ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 = 2 * (((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2) by ring]
  have hσ'_max : ∀ i : Fin k, (colorClassFinset σ' i).card ≤ s_max := fun i => by
    rw [hσ' i]; exact le_trans (Nat.sub_le _ _) (hσ_max i)
  have hτ'_max : ∀ j : Fin k, (colorClassFinset τ' j).card ≤ s_max := fun j => by
    rw [hτ' j]; exact le_trans (Nat.sub_le _ _) (hτ_max j)
  -- Step 1: Pointwise tangent envelope + `engine2_residual_light_table_single`!
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
    unfold hypergeomOverlapRatio
    have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hstep1 :
      (∑ π' : Equiv.Perm (Fin n'),
          if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
            hypergeomOverlapRatio N M F₁ F₂ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))
          else 0) / (n'.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ c₀
            * ((∑ π' : Equiv.Perm (Fin n'),
                  if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
                    Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ))
                  else 0) / (n'.factorial : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ => ?_) (Nat.cast_nonneg _)
    split_ifs
    · have henv := (hypergeom_overlap_global_tangent_envelope (N := N) (m := M) (F₁ := F₁) (F₂ := F₂)
        (by omega) (by omega) c₀ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))).2
      refine le_trans henv (le_of_eq ?_)
      dsimp only [θ, M0]; congr 2; push_cast; ring
    · simp
  have hres := engine2_residual_light_table_single hn hn'_lo hn'_hi hs_max σ' τ' hσ'_max hτ'_max
    hθ_nn hθ_hi hs_rpow hlogn hn04 hlog_rpow hθs2
  dsimp only at hres
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
  have hcomb1 := le_trans hstep1 (mul_le_mul_of_nonneg_left hres hR_pos.le)
  -- Step 2: Apply `hypergeom_poisson_mgf_cancellation_bound` at `c₀` and bound all 3 error terms!
  have hcancel := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
    hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
  dsimp only at hcancel
  have hNm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N8]
  have hNm_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNm_ge, hN_pos]
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  -- Error 1: `E_cancel ≤ 1 / 20 + (1 / (3 * log n)) * h`!
  have hEcancel_le :
      lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
        + ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
      ≤ 1 / 20 + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    have h1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))) ≤ 1 / 20 := by
      have hnum : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
        have hM_eq : (M : ℝ) = p_M * (N : ℝ) := by dsimp only [p_M]; field_simp [ne_of_gt hN_pos]
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
      have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
        nlinarith only [hM0m_ge, hNm_ge, hN_pos]
      have hfrac : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
          ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hden) ?_
        have hrew : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
            = 4 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
        rw [hrew, div_le_iff₀ hN_pos]
        have hmul := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
        have hrew2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith only [hmul, hrew2]
      have hprod := mul_le_mul hlam_le hfrac (by positivity) (sq_nonneg _)
      have hs3 : (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ)) ≤ 16 * (n : ℝ) ^ (-(52 / 100 : ℝ)) := by
        have h1' : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
          have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
          have hb : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [ha, hb]
        have h2' : (n : ℝ) ^ (48 / 100 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(52 / 100 : ℝ)) := by
          rw [div_eq_iff (ne_of_gt hn_pos), ← Real.rpow_add_one (ne_of_gt hn_pos)]; norm_num
        have h3' : p_M ≤ 1 := by linarith only [hpM_sm]
        have h4' : (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ))
            = 16 * p_M * ((s_max : ℝ) ^ 3 / (n : ℝ)) := by ring
        rw [h4', ← h2']
        have h5' := div_le_div_of_nonneg_right h1' hn_pos.le
        nlinarith only [h5', h3', hpM_nn, div_nonneg (pow_nonneg (Nat.cast_nonneg s_max) 3) hn_pos.le]
      have h52 : 16 * (n : ℝ) ^ (-(52 / 100 : ℝ)) ≤ 1 / 20 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        have hge : (320 : ℝ) ≤ (n : ℝ) ^ (52 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 320) hge
        linarith only [hinv]
      linarith only [hprod, hs3, h52]
    have h2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
        ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
      have hMNm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
        have h := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hNm_ge
        have hrw : (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M := by dsimp only [p_M]; ring
        linarith only [h, hrw]
      have hF1c : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have hmul1 := mul_le_mul hF1_le hc₀_le_sh (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by positivity)
        have hrw : ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) * ((n : ℝ) ^ 2 / 4)
            = (n : ℝ) * (s_max : ℝ) / 2 * ((s_max : ℝ) * (h : ℝ) / 2) := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith only [hmul1, hmul2, hrw]
      have hprod := mul_le_mul hMNm hF1c (by positivity) (by positivity)
      have hcoef : 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (3 * Real.log (n : ℝ)) := by
        have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
        have h2' : 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 4 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) h1' (by positivity) (by positivity)
          linarith only [this, show 2 * (2 / Real.log (n : ℝ)) * (n : ℝ) ^ (-(68 / 100 : ℝ))
              = 4 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) by ring]
        have h68 : 4 * (n : ℝ) ^ (-(68 / 100 : ℝ)) ≤ 1 / 3 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          have hge : (12 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
          have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) hge
          linarith only [hinv]
        have hdiv := div_le_div_of_nonneg_right h68 (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn])
        linarith only [h2', hdiv, show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
      have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
      linarith only [hprod, hmul, show 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ) * (h : ℝ))
          = 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
    linarith only [h1, h2]
  -- Error 2: `(θ - q_M) * c₀ ≤ (1 / (3 * log n)) * h`!
  have hθq_le : (θ - q_M) * (c₀ : ℝ) ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
      have hdiff_eq : θ - q_M = Real.log (((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))) := by
        dsimp only [θ, q_M, p_M]
        have h1mp : 1 - (M : ℝ) / (N : ℝ) = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
          have hNm_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
          rw [hNm_cast]; field_simp [ne_of_gt hN_pos]
        rw [h1mp, Real.log_div (ne_of_gt hNm_pos) (ne_of_gt hN_pos),
            Real.log_div (ne_of_gt hM0_pos) (ne_of_gt hM0m_pos),
            Real.log_div (ne_of_gt (mul_pos hM0_pos hNm_pos)) (ne_of_gt (mul_pos hM0m_pos hN_pos)),
            Real.log_mul (ne_of_gt hM0_pos) (ne_of_gt hNm_pos),
            Real.log_mul (ne_of_gt hM0m_pos) (ne_of_gt hN_pos)]
        ring
      rw [hdiff_eq]
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM0_pos hNm_pos)
        (mul_pos hM0m_pos hN_pos))
      have hsub : ((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) - 1
          = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
        have hNm_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
        have hM0m_cast : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
        rw [hNm_cast, hM0m_cast]
        field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_cast],
          ne_of_gt hN_pos]; ring
      have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
        have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hcast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hnum_le : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
        have hM_eq : (M : ℝ) = p_M * (N : ℝ) := by dsimp only [p_M]; field_simp [ne_of_gt hN_pos]
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
      have hden_ge : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * (N : ℝ) := by
        nlinarith only [hM0m_ge, hN_pos]
      have hfrac : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
          ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        have h1 : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
            ≤ (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hM0m_pos hN_pos).le
        have h2 : (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
            ≤ (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        have h3 : (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2)
            = 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
        have h4 : 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hmul := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
          nlinarith only [hmul, hrw, show 0 ≤ p_M * (n : ℝ) * (s_max : ℝ) by positivity]
        linarith only [h1, h2, h3, h4]
      linarith only [hlog1, hsub, hfrac]
    have hmul := mul_le_mul hθ_sub_q hc₀_le_sh (Nat.cast_nonneg _) (by positivity)
    have hcoef : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) / 2) ≤ 1 / (3 * Real.log (n : ℝ)) := by
      have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
        rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
      have h2' : 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 16 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 8)) h1' (by positivity) (by positivity)
        linarith only [this, show 8 * (2 / Real.log (n : ℝ)) * (n : ℝ) ^ (-(68 / 100 : ℝ))
            = 16 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) by ring]
      have h68 : 16 * (n : ℝ) ^ (-(68 / 100 : ℝ)) ≤ 1 / 3 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        have hge : (48 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48) hge
        linarith only [hinv]
      have hdiv := div_le_div_of_nonneg_right h68 (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn])
      linarith only [h2', hdiv, show 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) / 2)
          = 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
    have hmul2 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
    linarith only [hmul, hmul2, show 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2)
        = (16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) / 2)) * (h : ℝ) by ring]
  -- Error 3: `(lam' - lam) * (exp θ - 1) ≤ 1 / 20 + (1 / (3 * log n)) * h`!
  have hlam_diff_le : (lam' - lam) * (Real.exp θ - 1) ≤ 1 / 20 + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    -- Bound `F₁' / n' - F₁ / n ≤ 2 * h * (t_cap + 1) / n` (and same for `F₂'`)!
    have hF_drop : ∀ (ρ : Fin n → Fin k) (ρ' : Fin n' → Fin k) (d : Fin k → ℕ),
        (∀ c, |((colorClassFinset ρ c).card : ℝ) - s| ≤ t_cap) →
        (∀ c, d c ≤ (colorClassFinset ρ c).card) →
        (∑ c : Fin k, d c = h) →
        (∀ c, (colorClassFinset ρ' c).card = (colorClassFinset ρ c).card - d c) →
        ((monoEdges ρ').card : ℝ) / (n' : ℝ) ≤ ((monoEdges ρ).card : ℝ) / (n : ℝ) + 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) := by
      intro ρ ρ' d hρ_tame hd_le hd_sum hρ'_eq
      have hdiff_F : ((monoEdges ρ').card : ℝ) ≤ ((monoEdges ρ).card : ℝ) - ((s - t_cap - 1) / 2) * (h : ℝ) := by
        rw [card_monoEdges ρ', card_monoEdges ρ]; push_cast
        have hsum_step : ∑ c : Fin k, (((colorClassFinset ρ c).card.choose 2 : ℝ) - ((colorClassFinset ρ' c).card.choose 2 : ℝ))
            ≥ ∑ c : Fin k, ((s - t_cap - 1) / 2) * (d c : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [hρ'_eq c, choose_two_cast, choose_two_cast, Nat.cast_sub (hd_le c)]
          set a_c : ℝ := ((colorClassFinset ρ c).card : ℝ)
          set d_c : ℝ := (d c : ℝ)
          have hda : d_c ≤ a_c := by dsimp only [d_c, a_c]; exact_mod_cast hd_le c
          have hd_nn : 0 ≤ d_c := Nat.cast_nonneg _
          have ha_lo : s - t_cap ≤ a_c := by linarith only [(abs_le.mp (hρ_tame c)).1]
          have hid : a_c * (a_c - 1) / 2 - (a_c - d_c) * (a_c - d_c - 1) / 2
              = d_c * (2 * a_c - d_c - 1) / 2 := by ring
          rw [hid]
          nlinarith only [hda, hd_nn, ha_lo]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
        have hd_sumR : ∑ c : Fin k, (d c : ℝ) = (h : ℝ) := by exact_mod_cast hd_sum
        rw [hd_sumR] at hsum_step; linarith only [hsum_step]
      have hF_ub : ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
        rw [card_monoEdges ρ]; push_cast
        have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
            ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s + t_cap) / 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [choose_two_cast]
          have hc : ((colorClassFinset ρ c).card : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp (hρ_tame c)).2]
          nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
        have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
        rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
      have hnum : (n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ).card : ℝ)
          ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) := by
        have hcast : (n' : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have h1 := mul_le_mul_of_nonneg_left hdiff_F hn_pos.le
        have h2 := mul_le_mul_of_nonneg_left hF_ub (Nat.cast_nonneg h)
        nlinarith only [h1, h2, hn_pos, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      have hdiv_step : ((monoEdges ρ').card : ℝ) / (n' : ℝ) - ((monoEdges ρ).card : ℝ) / (n : ℝ)
          = ((n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ).card : ℝ)) / ((n : ℝ) * (n' : ℝ)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hn'_pos]
      rw [← sub_le_iff_le_add', hdiv_step]
      refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hn_pos hn'_pos).le) ?_
      have h2 := div_le_div_of_nonneg_left (show 0 ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) by positivity)
        (show 0 < (n : ℝ) * ((n : ℝ) / 2) by positivity) (mul_le_mul_of_nonneg_left hn'_ge hn_pos.le)
      have hrw : (n : ℝ) * (h : ℝ) * (t_cap + 1) / ((n : ℝ) * ((n : ℝ) / 2)) = 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith only [h2, hrw]
    have hd1 := hF_drop σ σ' (fun i => ∑ j : Fin k, H i j) hσ_tame hH_row hh_eq.symm hσ'
    have hd2 := hF_drop τ₀ τ' (fun j => ∑ i : Fin k, H i j) hτ_tame hH_col (by rw [Finset.sum_comm]; exact hh_eq.symm) hτ'
    set δ : ℝ := 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hδ_le : δ ≤ 2 * (s_max : ℝ) := by
      dsimp only [δ]; rw [div_le_iff₀ hn_pos]
      have hh_n : (h : ℝ) ≤ (n : ℝ) / 2 := by
        have hR : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_half
        linarith only [hR]
      have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
      nlinarith only [hh_n, htcap_le, hs1, hn_pos]
    have hFn1 : (F₁ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hF1_le]
    have hFn2 : (F₂ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hF2_le]
    have hprod_n : (((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))
        ≤ ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) + 3 * (s_max : ℝ) * δ := by
      have hmul := mul_le_mul hd1 hd2 (div_nonneg (Nat.cast_nonneg _) hn'_pos.le) (by positivity)
      nlinarith only [hmul, hFn1, hFn2, hδ_nn, hδ_le]
    -- Convert `1 / C(n', 2) = 2 / (n' * (n' - 1)) = (2 / n'^2) * (1 + 1 / (n' - 1))`!
    have hlam'_bound : lam' ≤ lam + 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) := by
      have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
      have hlam'_eq : lam' = (2 * (n' : ℝ) / ((n' : ℝ) - 1)) * ((((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))) := by
        dsimp only [lam']; rw [choose_two_cast]; field_simp [ne_of_gt hn'_pos, ne_of_gt hn'm1_pos]
      have hlam_ge : 2 * (((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ))) ≤ lam := by
        dsimp only [lam]; rw [choose_two_cast]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hnR]
        rw [le_div_iff₀ (by positivity)]
        have hrew : 2 * ((F₁ : ℝ) / (n : ℝ) * ((F₂ : ℝ) / (n : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
            = (F₁ : ℝ) * (F₂ : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by field_simp [ne_of_gt hn_pos]
        rw [hrew]
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        nlinarith only [hle1, mul_nonneg (Nat.cast_nonneg F₁ : (0 : ℝ) ≤ _) (Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]
      have hfac_n' : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 2 + 6 / (n : ℝ) := by
        rw [div_le_iff₀ hn'm1_pos]
        have h1 : (n : ℝ) / 3 ≤ (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 / (n : ℝ) by positivity)
        have h3 : 6 / (n : ℝ) * ((n : ℝ) / 3) = 2 := by field_simp [ne_of_gt hn_pos]; ring
        linarith only [h2, h3]
      have hfac_le3 : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 25 / 10 := by
        have : 6 / (n : ℝ) ≤ 5 / 10 := by rw [div_le_iff₀ hn_pos]; linarith only [hnR]
        linarith only [hfac_n', this]
      have hprod_le_s2 : ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) ≤ (s_max : ℝ) ^ 2 / 4 := by
        have := mul_le_mul hFn1 hFn2 (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by positivity)
        linarith only [this]
      rw [hlam'_eq]
      have h1 := mul_le_mul_of_nonneg_left hprod_n (show 0 ≤ 2 * (n' : ℝ) / ((n' : ℝ) - 1) by positivity)
      rw [mul_add] at h1
      have h2 := mul_le_mul_of_nonneg_right hfac_n' (mul_nonneg (div_nonneg (Nat.cast_nonneg F₁) hn_pos.le) (div_nonneg (Nat.cast_nonneg F₂) hn_pos.le))
      rw [add_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hfac_le3 (show 0 ≤ 3 * (s_max : ℝ) * δ by positivity)
      have h4 := mul_le_mul_of_nonneg_left hprod_le_s2 (show 0 ≤ 6 / (n : ℝ) by positivity)
      linarith only [h1, h2, h3, h4, hlam_ge, show (6 / (n : ℝ)) * ((s_max : ℝ) ^ 2 / 4) = (3 / 2) * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show 4 * (s_max : ℝ) ^ 2 / (n : ℝ) = 4 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity, show (0 : ℝ) ≤ (s_max : ℝ) * δ by positivity]
    have hθ_sm : θ ≤ 4 / 100000 :=
      le_trans hθ_hi (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn)
    have hexp_sub : Real.exp θ - 1 ≤ 4 * p_M := by
      have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
      nlinarith only [hq, hθ_nn, hθ_sm, hθ_le_2p]
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ_nn]
    have hmul := mul_le_mul_of_nonneg_right (show lam' - lam ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by linarith only [hlam'_bound]) hexp_nn
    have hmul2 := mul_le_mul_of_nonneg_left hexp_sub (show 0 ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
    -- Term A: `4 * p_M * (4 * s_max^2 / n) ≤ 1 / 20`!
    have htermA : 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 20 := by
      have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
        rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
      have h68 : 16 * (n : ℝ) ^ (-(68 / 100 : ℝ)) ≤ 1 / 20 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        have hge : (320 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 320) hge
        linarith only [hinv]
      have hp1 : p_M ≤ 1 := by linarith only [hpM_sm]
      have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 16 * p_M by positivity)
      have h3' : 16 * p_M * (n : ℝ) ^ (-(68 / 100 : ℝ)) ≤ 16 * (n : ℝ) ^ (-(68 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hp1]) (hrpow_pos _).le
      linarith only [h2', h3', h68,
        show 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) = 16 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
    -- Term B: `4 * p_M * (8 * s_max * δ) ≤ (1 / (3 * log n)) * h`!
    have htermB : 4 * p_M * (8 * (s_max : ℝ) * δ) ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
      have ht1 : t_cap + 1 ≤ 2 * (s_max : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        linarith only [htcap_le, hs1]
      have hδ_ub : δ ≤ 4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) := by
        dsimp only [δ]
        have h1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 2 * (h : ℝ) by positivity)
        have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
        linarith only [h2, show 2 * (h : ℝ) * (2 * (s_max : ℝ)) / (n : ℝ) = 4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) by ring]
      have hprod := mul_le_mul_of_nonneg_left hδ_ub (show 0 ≤ 4 * p_M * (8 * (s_max : ℝ)) by positivity)
      have hcoef : 128 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (3 * Real.log (n : ℝ)) := by
        have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
        have h2' : 128 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 256 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 128)) h1' (by positivity) (by positivity)
          linarith only [this, show 128 * (2 / Real.log (n : ℝ)) * (n : ℝ) ^ (-(68 / 100 : ℝ))
              = 256 * (n : ℝ) ^ (-(68 / 100 : ℝ)) / Real.log (n : ℝ) by ring]
        have h68 : 256 * (n : ℝ) ^ (-(68 / 100 : ℝ)) ≤ 1 / 3 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          have hge : (768 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
          have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 768) hge
          linarith only [hinv]
        have hdiv := div_le_div_of_nonneg_right h68 (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn])
        linarith only [h2', hdiv, show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
      have hmul' := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
      linarith only [hprod, hmul', show 4 * p_M * (8 * (s_max : ℝ)) * (4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ))
          = 128 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
    linarith only [hmul, hmul2, htermA, htermB,
      show (8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ)) * (4 * p_M)
          = 4 * p_M * (8 * (s_max : ℝ) * δ) + 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
  -- Combine `hcomb1` with `hcancel`, `hEcancel_le`, `hθq_le`, `hlam_diff_le`, and `2 * exp (1 / 10) ≤ 3`!
  refine le_trans hcomb1 ?_
  have hlog_comb : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀ * Real.exp (lam' * (Real.exp θ - 1)))
      ≤ 1 / 10 + q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) := by
    rw [Real.log_mul (ne_of_gt hR_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have hsplit_h : (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ)
        + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) = (1 / Real.log (n : ℝ)) * (h : ℝ) := by ring
    linarith only [hcancel, hEcancel_le, hθq_le, hlam_diff_le, hsplit_h]
  have hexp_comb := Real.exp_le_exp.mpr hlog_comb
  rw [Real.exp_log (mul_pos hR_pos (Real.exp_pos _))] at hexp_comb
  have h2e : 2 * Real.exp (1 / 10 : ℝ) ≤ 3 := by
    have hq := exp_quad_upper_on_interval (u := 1 / 10) (by norm_num)
    linarith only [hq]
  have hrhs_eq : Real.exp (1 / 10 + q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))
      = Real.exp (1 / 10 : ℝ) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_2 := mul_le_mul_of_nonneg_left hexp_comb zero_le_two
  rw [hrhs_eq] at hmul_2
  have hmul_3 := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))).le
  linarith only [hmul_2, hmul_3,
    show hypergeomOverlapRatio N M F₁ F₂ c₀ * (2 * Real.exp (lam' * (Real.exp θ - 1)))
      = 2 * (hypergeomOverlapRatio N M F₁ F₂ c₀ * Real.exp (lam' * (Real.exp θ - 1))) by ring,
    show 2 * (Real.exp (1 / 10 : ℝ) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
      = (2 * Real.exp (1 / 10 : ℝ)) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) by ring]

set_option maxHeartbeats 600000 in
/-- **Residual Light-Table Bound for `h > n / 2` (Paper 13 Lemma 5.4(3)):**
Deterministically every light residual table `L` (`max L ≤ 2`) on `n' = n - h < n / 2` vertices
satisfies `C(L) ≤ n' / 2 ≤ n / 4`, and applying `hypergeom_poisson_mgf_cancellation_bound` at
`c₀ = C(H) + C(L)` immediately yields `R(C(H) + C(L)) ≤ 3 * exp (q_M * C(H) + (1 / log n) * h + (2 / log n) * n)`. -/
theorem regionIII_residual_large_bound {n M k s_max h : ℕ}
    (hn : 10000 ≤ n) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max) (_hh_le_n : h ≤ n)
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : 100000 ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (σ τ₀ : Fin n → Fin k)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          + (2 / Real.log (n : ℝ)) * (n : ℝ)) := by
  intro N F₁ F₂ p_M q_M
  let n' : ℕ := n - h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
  have hpM_sm : p_M ≤ 2 / 100000 :=
    le_trans hpM_hi (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn)
  have hF_bound : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
    have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hs_rpow, h84, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hF1_N8 : (F₁ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
  have hF2_N8 : (F₂ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    have hR : ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hF1_N8, hF2_N8, hM_N8, hN_pos]
    exact_mod_cast hR
  have hNm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N8]
  have hNm_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNm_ge, hN_pos]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hlam_le : (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hcH_le_sh : (skeletonBadEdges H : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 := by
    dsimp only [skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
        ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hHij : (H i j : ℝ) ≤ (s_max : ℝ) := by
        have hle : H i j ≤ s_max := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          (le_trans (hH_row i) (hσ_max i))
        exact_mod_cast hle
      nlinarith only [hHij, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have hsum_h : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
    calc
      ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
          ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := h1
      _ = (∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ)) * (s_max : ℝ) / 2 := by
            simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (s_max : ℝ) * (h : ℝ) / 2 := by rw [hsum_h]; ring
  -- Pointwise bound on every `π'` with `max L ≤ 2`!
  have hpt : ∀ π' : Equiv.Perm (Fin n'),
      (if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
        ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
            + (2 / Real.log (n : ℝ)) * (n : ℝ)) := by
    intro π'
    split_ifs with hL2
    · set cL : ℕ := overlapBadEdges σ' (fun w => τ' (π' w))
      set c₀ : ℕ := skeletonBadEdges H + cL
      -- First prove `c₀ ≤ F₁` and `c₀ ≤ F₂`!
      have hch_add : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y => by
        have h1 : 2 * x.choose 2 = x * (x - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
        have h2 : 2 * y.choose 2 = y * (y - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
        have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
        have h4 : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
          rcases x with _ | x
          · simp
          · rcases y with _ | y
            · simp
            · have hxy : (x + 1 + (y + 1) - 1) = x + y + 1 := by omega
              rw [hxy, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
        omega
      have hsum_ch : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (Nat.add_le_add_left ih _) (hch_add _ _)
      have hc₀_le_F1 : c₀ ≤ F₁ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₁]; rw [card_monoEdges σ, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hsum_ch Finset.univ (fun j => H i j)
        have h2 := hsum_ch Finset.univ (fun j => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        rw [sum_overlapMatrix_col, hσ' i] at h2
        have h3 := le_trans (Nat.add_le_add h1 h2) (hch_add _ _)
        rwa [Nat.add_sub_of_le (hH_row i)] at h3
      have hc₀_le_F2 : c₀ ≤ F₂ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2),
            ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hsum_ch Finset.univ (fun i => H i j)
        have h2 := hsum_ch Finset.univ (fun i => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        have hrow_perm : ∑ i : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j = (colorClassFinset τ' j).card := by
          rw [sum_overlapMatrix_row]
          unfold colorClassFinset
          refine Finset.card_bij (fun w _ => π' w) ?_ (fun _ _ _ _ h => π'.injective h) ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro w hw; exact ⟨π'.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π'.apply_symm_apply w⟩
        rw [hrow_perm, hτ' j] at h2
        have h3 := le_trans (Nat.add_le_add h1 h2) (hch_add _ _)
        rwa [Nat.add_sub_of_le (hH_col j)] at h3
      -- Bound `cL ≤ n' / 2 ≤ n / 2`!
      have hcL_le : (cL : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat : 2 * cL ≤ n' := by
          dsimp only [cL, overlapBadEdges]
          rw [Finset.mul_sum]
          calc
            ∑ i : Fin k, 2 * ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2
                = ∑ i : Fin k, ∑ j : Fin k, 2 * (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 :=
                  Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  have hle := hL2 i j
                  interval_cases (overlapMatrix σ' (fun w => τ' (π' w)) i j) <;> decide
            _ = n' := sum_overlapMatrix_total σ' (fun w => τ' (π' w))
        have hR : 2 * (cL : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hnat (Nat.sub_le n h))
        linarith only [hR]
      -- Apply `hypergeom_poisson_mgf_cancellation_bound` at `c₀`!
      have hcancel := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcancel
      set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
      set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
      have hM0_ge : (9 / 10 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
        have hF1_50 : (F₁ : ℝ) ≤ (N : ℝ) / 50 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
        have hF2_50 : (F₂ : ℝ) ≤ (N : ℝ) / 50 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
        have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hcast, hF1_50, hF2_50, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
      have hM0m_ge45 : (4 / 5 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
        have hM_50 : (M : ℝ) ≤ (N : ℝ) / 50 := by
          have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_50]
      have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge45, hN_pos]
      have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
      have hθ_nn : 0 ≤ θ := by
        dsimp only [θ]; refine Real.log_nonneg ((one_le_div hM0m_pos).mpr ?_)
        exact_mod_cast Nat.sub_le M0 M
      have hθ_le_54p : θ ≤ (5 / 4 : ℝ) * p_M := by
        dsimp only [θ]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hM0_pos hM0m_pos)
        have hrew : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
          have hM0m_cast : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
          rw [hM0m_cast]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_cast]]; ring
        have h2 : (M : ℝ) / ((M0 - M : ℕ) : ℝ) ≤ (M : ℝ) / ((4 / 5 : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hM0m_ge45
        have h3 : (M : ℝ) / ((4 / 5 : ℝ) * (N : ℝ)) = (5 / 4 : ℝ) * p_M := by dsimp only [p_M]; ring
        linarith only [h1, hrew, h2, h3]
      have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        have hdiff_eq : θ - q_M = Real.log (((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))) := by
          dsimp only [θ, q_M, p_M]
          have h1mp : 1 - (M : ℝ) / (N : ℝ) = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
            have hNm_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
            rw [hNm_cast]; field_simp [ne_of_gt hN_pos]
          rw [h1mp, Real.log_div (ne_of_gt hNm_pos) (ne_of_gt hN_pos),
              Real.log_div (ne_of_gt hM0_pos) (ne_of_gt hM0m_pos),
              Real.log_div (ne_of_gt (mul_pos hM0_pos hNm_pos)) (ne_of_gt (mul_pos hM0m_pos hN_pos)),
              Real.log_mul (ne_of_gt hM0_pos) (ne_of_gt hNm_pos),
              Real.log_mul (ne_of_gt hM0m_pos) (ne_of_gt hN_pos)]
          ring
        rw [hdiff_eq]
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM0_pos hNm_pos)
          (mul_pos hM0m_pos hN_pos))
        have hsub : ((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) - 1
            = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
          have hNm_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
          have hM0m_cast : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
          rw [hNm_cast, hM0m_cast]
          field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_cast],
            ne_of_gt hN_pos]; ring
        have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
          have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
            dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          linarith only [hcast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
        have hnum_le : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
          have hM_eq : (M : ℝ) = p_M * (N : ℝ) := by dsimp only [p_M]; field_simp [ne_of_gt hN_pos]
          rw [hM_eq]
          exact mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
        have hden_ge : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * (N : ℝ) := by
          nlinarith only [hM0m_ge, hN_pos]
        have h1 : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
            ≤ (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2) :=
          le_trans (div_le_div_of_nonneg_right hnum_le (mul_pos hM0m_pos hN_pos).le)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
        have h3 : (p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ))) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2)
            = 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
        have h4 : 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hmul := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
          nlinarith only [hmul, hrw, show 0 ≤ p_M * (n : ℝ) * (s_max : ℝ) by positivity]
        linarith only [hlog1, hsub, h1, h3, h4]
      have hlam_exp_nn : 0 ≤ (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) * (Real.exp θ - 1) :=
        mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp θ, hθ_nn])
      have hE1 : ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))) ≤ 1 / 2 := by
        have hnum : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
          have hM_eq : (M : ℝ) = p_M * (N : ℝ) := by dsimp only [p_M]; field_simp [ne_of_gt hN_pos]
          rw [hM_eq]
          exact mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by nlinarith only [hM0m_ge, hNm_ge, hN_pos]
        have hfrac : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
            ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hden) ?_
          have hrew : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
              = 4 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
          rw [hrew, div_le_iff₀ hN_pos]
          have hmul := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrew2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
          linarith only [hmul, hrew2]
        have hprod := mul_le_mul hlam_le hfrac (by positivity) (sq_nonneg _)
        have hs3 : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
          have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
          have hb : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [ha, hb]
        have h52 : (s_max : ℝ) ^ 3 / (n : ℝ) ≤ (n : ℝ) ^ (-(52 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(52 / 100 : ℝ) + 1 = 48 / 100 by norm_num]; exact hs3
        have hinv : 16 * (n : ℝ) ^ (-(52 / 100 : ℝ)) ≤ 1 / 2 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          have hge : (32 : ℝ) ≤ (n : ℝ) ^ (52 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
          linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hge]
        have hp1 : p_M ≤ 1 := by linarith only [hpM_sm]
        have hrew : (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ)) = 16 * p_M * ((s_max : ℝ) ^ 3 / (n : ℝ)) := by ring
        nlinarith only [hprod, hrew, h52, hinv, hp1, hpM_nn, hrpow_pos (-(52 / 100 : ℝ))]
      have hE2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (2 * Real.log (n : ℝ))) * (n : ℝ) := by
        have hMNm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
          have h := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hNm_ge
          have hrw : (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M := by dsimp only [p_M]; ring
          linarith only [h, hrw]
        have hF1_N : (F₁ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hmul := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 2 * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw : 2 * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) * (s_max : ℝ) / 2 := by
            field_simp [ne_of_gt hn_pos]; ring
          linarith only [hmul, hrw, hF1_le]
        have hc0_ub : (c₀ : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 + (n : ℝ) / 2 := by
          dsimp only [c₀]; push_cast; linarith only [hcH_le_sh, hcL_le]
        have hprod1 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
            ≤ (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2 + (n : ℝ) / 2) := by
          have h1 := mul_le_mul hMNm hF1_N (by positivity) (by positivity)
          have hrew2 : 2 * p_M * (2 * (s_max : ℝ) / (n : ℝ)) = 4 * p_M * (s_max : ℝ) / (n : ℝ) := by ring
          rw [hrew2] at h1
          have h2 := mul_le_mul h1 hc0_ub (Nat.cast_nonneg c₀) (by positivity)
          have hrew1 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * (c₀ : ℝ)
              = ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) := by ring
          linarith only [h2, hrew1]
        have hs2_n : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 16 := by
          have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
            rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
          have hge : (16 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div] at h1'
          exact le_trans h1' (one_div_le_one_div_of_le (by norm_num) hge)
        have hs1_n : (s_max : ℝ) / (n : ℝ) ≤ 1 / 16 := by
          have : (s_max : ℝ) / (n : ℝ) ≤ (n : ℝ) / 100 / (n : ℝ) := div_le_div_of_nonneg_right hsmax_n hn_pos.le
          have hrw : (n : ℝ) / 100 / (n : ℝ) = 1 / 100 := by field_simp [ne_of_gt hn_pos]
          linarith only [this, hrw]
        have ha : (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2) ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) := by
          have hcoef : 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) hs2_n (by positivity) (by positivity)
            linarith only [h1, show 2 * (2 / Real.log (n : ℝ)) * (1 / 16 : ℝ) = 1 / (4 * Real.log (n : ℝ)) by ring,
              show 1 / (2 * Real.log (n : ℝ)) = 2 * (1 / (4 * Real.log (n : ℝ))) by ring,
              show (0 : ℝ) < 1 / (4 * Real.log (n : ℝ)) by positivity]
          have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
          linarith only [this, show (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2)
              = 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
        have hb : (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) ≤ (1 / (2 * Real.log (n : ℝ))) * (n : ℝ) := by
          have hcoef : 2 * p_M * ((s_max : ℝ) / (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) hs1_n (by positivity) (by positivity)
            linarith only [h1, show 2 * (2 / Real.log (n : ℝ)) * (1 / 16 : ℝ) = 1 / (4 * Real.log (n : ℝ)) by ring,
              show 1 / (2 * Real.log (n : ℝ)) = 2 * (1 / (4 * Real.log (n : ℝ))) by ring,
              show (0 : ℝ) < 1 / (4 * Real.log (n : ℝ)) by positivity]
          have := mul_le_mul_of_nonneg_right hcoef hn_pos.le
          linarith only [this, show (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((n : ℝ) / 2)
              = 2 * p_M * ((s_max : ℝ) / (n : ℝ)) * (n : ℝ) by ring]
        linarith only [hprod1, ha, hb]
      have hθcH : (θ - q_M) * (skeletonBadEdges H : ℝ) ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) := by
        have hmul := mul_le_mul hθ_sub_q hcH_le_sh (Nat.cast_nonneg _) (by positivity)
        have hs2_n : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 64 := by
          have h1' : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
            rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos), show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
          have hge : (64 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div] at h1'
          exact le_trans h1' (one_div_le_one_div_of_le (by norm_num) hge)
        have hcoef : 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 8)) hs2_n (by positivity) (by positivity)
          linarith only [h1, show 8 * (2 / Real.log (n : ℝ)) * (1 / 64 : ℝ) = 1 / (4 * Real.log (n : ℝ)) by ring,
            show 1 / (2 * Real.log (n : ℝ)) = 2 * (1 / (4 * Real.log (n : ℝ))) by ring,
            show (0 : ℝ) < 1 / (4 * Real.log (n : ℝ)) by positivity]
        have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
        linarith only [hmul, this, show 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2)
            = 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
      have hθcL : θ * (cL : ℝ) ≤ (5 / (4 * Real.log (n : ℝ))) * (n : ℝ) := by
        have hθ_hi : θ ≤ 5 / (2 * Real.log (n : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 5 / 4)
          have hrw : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = 5 / (2 * Real.log (n : ℝ)) := by ring
          linarith only [hθ_le_54p, ha, hrw]
        have h1 := mul_le_mul hθ_hi hcL_le (Nat.cast_nonneg cL) (by positivity)
        linarith only [h1, show 5 / (2 * Real.log (n : ℝ)) * ((n : ℝ) / 2) = (5 / (4 * Real.log (n : ℝ))) * (n : ℝ) by ring]
      have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
        unfold hypergeomOverlapRatio
        have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        positivity
      have hlog_R : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          ≤ 1 / 2 + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
            + (2 / Real.log (n : ℝ)) * (n : ℝ) := by
        have hc0_eq : (c₀ : ℝ) = (skeletonBadEdges H : ℝ) + (cL : ℝ) := by dsimp only [c₀]; push_cast; rfl
        have hsplit1 : θ * (c₀ : ℝ) = q_M * (skeletonBadEdges H : ℝ) + (θ - q_M) * (skeletonBadEdges H : ℝ) + θ * (cL : ℝ) := by
          rw [hc0_eq]; ring
        have hsplit_h : (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (2 * Real.log (n : ℝ))) * (h : ℝ)
            = (1 / Real.log (n : ℝ)) * (h : ℝ) := by ring
        have hsplit_n : (1 / (2 * Real.log (n : ℝ))) * (n : ℝ) + (5 / (4 * Real.log (n : ℝ))) * (n : ℝ)
            ≤ (2 / Real.log (n : ℝ)) * (n : ℝ) := by
          have hrew : (2 / Real.log (n : ℝ)) * (n : ℝ) - ((1 / (2 * Real.log (n : ℝ))) * (n : ℝ)
              + (5 / (4 * Real.log (n : ℝ))) * (n : ℝ)) = (1 / (4 * Real.log (n : ℝ))) * (n : ℝ) := by ring
          have hnn : 0 ≤ (1 / (4 * Real.log (n : ℝ))) * (n : ℝ) := by positivity
          linarith only [hrew, hnn]
        linarith only [hcancel, hlam_exp_nn, hE1, hE2, hθcH, hθcL, hsplit1, hsplit_h, hsplit_n]
      have hexp_R := Real.exp_le_exp.mpr hlog_R
      rw [Real.exp_log hR_pos] at hexp_R
      refine le_trans hexp_R ?_
      have hehalf : Real.exp (1 / 2 : ℝ) ≤ 3 := by
        have hq := exp_quad_upper_on_interval (u := 1 / 2) (by norm_num)
        linarith only [hq]
      rw [show (1 / 2 : ℝ) + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          + (2 / Real.log (n : ℝ)) * (n : ℝ)
          = (1 / 2 : ℝ) + (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          + (2 / Real.log (n : ℝ)) * (n : ℝ)) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hehalf (Real.exp_pos _).le
    · positivity
  have hcard_perm : ((Finset.univ : Finset (Equiv.Perm (Fin n'))).card : ℝ) = (n'.factorial : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (n'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hfac_pos]
  calc
    ∑ π' : Equiv.Perm (Fin n'),
        (if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
        ≤ ∑ _π' : Equiv.Perm (Fin n'),
            3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
              + (2 / Real.log (n : ℝ)) * (n : ℝ)) := Finset.sum_le_sum fun π' _ => hpt π'
    _ = 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          + (2 / Real.log (n : ℝ)) * (n : ℝ)) * (n'.factorial : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_perm, mul_comm]

/-- **Medium-Cell Generating Sum Bound (Paper 13 Theorem 5.5, Medium-Cell Audit):**
On the Engine 2 range, for `ε_tot ≤ 1 / 100` and `m₂ := ⌊0.85 * s⌋`,
`∑_{i, j} ∑_{m = 3}^{m₂} exp (4 * m) * w_{ij}(m) ≤ 2 * n^{-1/4}`! -/
theorem regionIII_medium_sum_le {n k s_max : ℕ} {q_M ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n) (hs_max : 1 ≤ s_max)
    (hqM_pos : 0 < q_M) (_hε_nn : 0 ≤ ε_tot) (hε_le : ε_tot ≤ 1 / 100)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (_hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hsmax_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hqs_ub : q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hlogn : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ))
    (_hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hs_ge1000 : 1000 ≤ (n : ℝ) / (k : ℝ))
    (a b : Fin k → ℕ)
    (ha_max : ∀ i : Fin k, a i ≤ s_max) (hb_max : ∀ j : Fin k, b j ≤ s_max) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
    ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc 3 m₂,
        Real.exp (4 * (m : ℝ))
          * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
              * Real.exp (q_M * (m.choose 2 : ℝ)))
      ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro s m₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
  set μ_max : ℝ := (s_max : ℝ) ^ 2 / (n : ℝ)
  have hμ_pos : 0 < μ_max := by dsimp only [μ_max]; positivity
  -- First replace `a i * b j / n ≤ μ_max`, reducing the double sum over `(i, j)` to `k^2 * ∑_{m = 3}^{m₂} ...`!
  have hred : ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc 3 m₂,
        Real.exp (4 * (m : ℝ))
          * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
              * Real.exp (q_M * (m.choose 2 : ℝ)))
      ≤ ∑ m ∈ Finset.Icc 3 m₂,
          (k : ℝ) ^ 2 * (Real.exp (4 * (m : ℝ))
            * ((μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ)))) := by
    have hpt : ∀ i j : Fin k, ∑ m ∈ Finset.Icc 3 m₂,
          Real.exp (4 * (m : ℝ))
            * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
                * Real.exp (q_M * (m.choose 2 : ℝ)))
        ≤ ∑ m ∈ Finset.Icc 3 m₂,
            Real.exp (4 * (m : ℝ))
              * ((μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))) := by
      intro i j
      refine Finset.sum_le_sum fun m _ => ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ m) (Nat.cast_nonneg _))
        (Real.exp_pos _).le) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn_pos.le) (Real.exp_pos _).le
      have ha : (a i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_max i
      have hb : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_max j
      nlinarith only [ha, hb, (Nat.cast_nonneg (a i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ _)]
    calc
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ∑ m ∈ Finset.Icc 3 m₂,
            Real.exp (4 * (m : ℝ))
              * ((μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (k : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 3 m₂,
            Real.exp (4 * (m : ℝ))
              * ((μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))) := by
            simp [sq, mul_assoc]
      _ = _ := Finset.mul_sum _ _ _
  refine le_trans hred ?_
  -- Define `W m` and split `Icc 3 m₂` into `{3}`, `Icc 4 m₁`, and `Icc (m₁ + 1) m₂` where `m₁ := ⌊0.1 * s⌋`!
  let W : ℕ → ℝ := fun m =>
    (k : ℝ) ^ 2 * (Real.exp (4 * (m : ℝ))
      * ((μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))))
  -- Elementary bound `m! ≥ (m / e)^m` for all `m ≥ 1`!
  have hfac_ge : ∀ m : ℕ, 1 ≤ m → ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := fun m hm => by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
    have hterm := le_trans (Finset.single_le_sum
      (f := fun j => (m : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))) hsum
    have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_pow] at hterm
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hterm]
  have hμ_le_sk : μ_max ≤ (121 / 100 : ℝ) * (s / (k : ℝ)) := by
    dsimp only [μ_max, s]
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmax_le 2
    have h2 : ((11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ))) ^ 2 / (n : ℝ) = (121 / 100 : ℝ) * ((n : ℝ) / (k : ℝ) / (k : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]; ring
    linarith only [div_le_div_of_nonneg_right h1 hn_pos.le, h2]
  have hs_le_rpow : s ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    dsimp only [s]; rw [div_le_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_rpow, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hlogs_le : Real.log s ≤ (16 / 100 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hs_pos hs_le_rpow; rwa [Real.log_rpow hn_pos] at h
  -- Unified log bound for any `m` with `1 ≤ m`:
  have hlogW_le : ∀ m : ℕ, 1 ≤ m →
      Real.log (W m) ≤ -((m : ℝ) - 2) * Real.log (k : ℝ)
        + (m : ℝ) * (53 / 10 + Real.log (s / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hW_pos : 0 < W m := by dsimp only [W]; positivity
    have hW_le : W m ≤ (k : ℝ) ^ 2 * Real.exp (4 * (m : ℝ))
        * (((121 / 100 : ℝ) * (s / (k : ℝ)) * Real.exp ε_tot) ^ m / ((m : ℝ) / Real.exp 1) ^ m)
        * Real.exp (q_M * ((m : ℝ) * ((m : ℝ) - 1) / 2)) := by
      dsimp only [W]
      rw [choose_two_cast]
      have h1 : (μ_max * Real.exp ε_tot) ^ m ≤ ((121 / 100 : ℝ) * (s / (k : ℝ)) * Real.exp ε_tot) ^ m :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hμ_le_sk (Real.exp_pos _).le) m
      have h2 : (μ_max * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
          ≤ ((121 / 100 : ℝ) * (s / (k : ℝ)) * Real.exp ε_tot) ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
        div_le_div₀ (by positivity) h1 (by positivity) (hfac_ge m hm)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (q_M * ((m : ℝ) * ((m : ℝ) - 1) / 2))).le
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos (pow_pos hk_pos 2) (Real.exp_pos (4 * (m : ℝ)))).le
      linarith only [h4]
    have hlog := Real.log_le_log hW_pos hW_le
    conv_rhs at hlog =>
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
          Real.log_pow, Real.log_exp, Real.log_exp,
          Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow,
          Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
          Real.log_mul (by norm_num) (ne_of_gt (div_pos hs_pos hk_pos)),
          Real.log_div (ne_of_gt hs_pos) (ne_of_gt hk_pos),
          Real.log_exp, Real.log_div (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
    have hlog121 : Real.log (121 / 100 : ℝ) ≤ 21 / 100 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 121 / 100); linarith only [this]
    have hlog_sm : Real.log (s / (m : ℝ)) = Real.log s - Real.log (m : ℝ) :=
      Real.log_div (ne_of_gt hs_pos) (ne_of_gt hm_pos)
    rw [hlog_sm]
    nlinarith only [hlog, hlog121, hε_le, hm_pos]
  -- Bound `W 3 ≤ n^{-1/4}`!
  have hW3_le : W 3 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 := hlogW_le 3 (by norm_num)
    have hq_tiny : q_M * ((3 : ℝ) - 1) / 2 ≤ (3 / 1000 : ℝ) * Real.log (k : ℝ) := by
      have h1' : 1000 * q_M ≤ q_M * s := by nlinarith only [hs_ge1000, hqM_pos]
      linarith only [h1', hqs_ub, hlogk_big]
    have hlog_s3 : Real.log (s / (3 : ℝ)) ≤ (20 / 100 : ℝ) * Real.log (k : ℝ) := by
      have h1' : Real.log (s / (3 : ℝ)) ≤ Real.log s := by
        rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)]
        linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
      linarith only [h1', hlogs_le, hlogk_ge, hlogk_big]
    have hlog_fin : Real.log (W 3) ≤ -(1 / 4 : ℝ) * Real.log (n : ℝ) := by
      push_cast at h1 hq_tiny hlog_s3
      nlinarith only [h1, hq_tiny, hlog_s3, hlogk_ge, hlogk_big]
    have hexp := Real.exp_le_exp.mpr hlog_fin
    rw [Real.exp_log (by dsimp only [W]; positivity), mul_comm, ← Real.rpow_def_of_pos hn_pos] at hexp
    exact hexp
  -- Bound EVERY `m ∈ Icc 4 m₂` by `(n : ℝ) ^ (-(1 / 2 : ℝ))`!
  have hW4_le : ∀ m ∈ Finset.Icc 4 m₂, W m ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    obtain ⟨hm4, hmm2⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hmm2R : (m : ℝ) ≤ (85 / 100 : ℝ) * s := le_trans (by exact_mod_cast hmm2) (Nat.floor_le (by positivity))
    have h1 := hlogW_le m (by omega)
    have hlog_fin : Real.log (W m) ≤ -(1 / 2 : ℝ) * Real.log (n : ℝ) := by
      by_cases hsmall : (m : ℝ) ≤ (1 / 10 : ℝ) * s
      · have hqm : q_M * ((m : ℝ) - 1) / 2 ≤ (11 / 100 : ℝ) * Real.log (k : ℝ) := by
          have ha : q_M * ((m : ℝ) - 1) ≤ (1 / 10 : ℝ) * (q_M * s) := by nlinarith only [hsmall, hqM_pos]
          linarith only [ha, hqs_ub, hlogk_big]
        have hlogsm : Real.log (s / (m : ℝ)) ≤ (20 / 100 : ℝ) * Real.log (k : ℝ) := by
          have ha : Real.log (s / (m : ℝ)) ≤ Real.log s := by
            rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hm_pos)]
            linarith only [Real.log_nonneg (by linarith only [hm4R] : (1 : ℝ) ≤ (m : ℝ))]
          linarith only [ha, hlogs_le, hlogk_ge, hlogk_big]
        have hbr : 53 / 10 + Real.log (s / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2 ≤ (32 / 100 : ℝ) * Real.log (k : ℝ) := by
          linarith only [hlogsm, hqm, hlogk_big]
        have hmul := mul_le_mul_of_nonneg_left hbr hm_pos.le
        nlinarith only [h1, hmul, hm4R, hlogk_ge, hlogk_big]
      · push Not at hsmall
        have hsm_le : s / (m : ℝ) ≤ 10 := by
          rw [div_le_iff₀ hm_pos]; linarith only [hsmall]
        have hlogsm : Real.log (s / (m : ℝ)) ≤ 9 := by
          exact le_trans (Real.log_le_log (div_pos hs_pos hm_pos) hsm_le)
            (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)])
        have hqm : q_M * ((m : ℝ) - 1) / 2 ≤ (86 / 100 : ℝ) * Real.log (k : ℝ) := by
          have ha : q_M * ((m : ℝ) - 1) ≤ (85 / 100 : ℝ) * (q_M * s) := by nlinarith only [hmm2R, hqM_pos]
          linarith only [ha, hqs_ub, hlogk_big]
        have hbr : 53 / 10 + Real.log (s / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2 ≤ (87 / 100 : ℝ) * Real.log (k : ℝ) := by
          linarith only [hlogsm, hqm, hlogk_big]
        have hmul := mul_le_mul_of_nonneg_left hbr hm_pos.le
        have hm_ge100 : (100 : ℝ) ≤ (m : ℝ) := by linarith only [hsmall, hs_ge1000]
        nlinarith only [h1, hmul, hm_ge100, hlogk_ge, hlogk_big]
    have hexp := Real.exp_le_exp.mpr hlog_fin
    rw [Real.exp_log (by dsimp only [W]; positivity), mul_comm, ← Real.rpow_def_of_pos hn_pos] at hexp
    exact hexp
  -- Combine `W 3` + `∑_{m=4}^{m₂} W m`!
  have hm2_ge3 : 3 ≤ m₂ := by
    have : (3 : ℝ) ≤ (85 / 100 : ℝ) * s := by linarith only [hs_ge1000]
    exact Nat.le_floor this
  have hsplit_Icc : Finset.Icc 3 m₂ = insert 3 (Finset.Icc 4 m₂) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_Icc, Finset.sum_insert (by simp)]
  have hsum4 : ∑ m ∈ Finset.Icc 4 m₂, W m ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      ∑ m ∈ Finset.Icc 4 m₂, W m
          ≤ ∑ _m ∈ Finset.Icc 4 m₂, (n : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hW4_le
      _ = ((Finset.Icc 4 m₂).card : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by simp
      _ ≤ (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (hrpow_pos _).le
            have hc : (Finset.Icc 4 m₂).card ≤ m₂ := by rw [Nat.card_Icc]; omega
            have hm2R : (m₂ : ℝ) ≤ s := le_trans (Nat.floor_le (by positivity)) (by linarith only [hs_pos])
            exact le_trans (by exact_mod_cast hc) (le_trans hm2R hs_le_rpow)
      _ = (n : ℝ) ^ (-(34 / 100 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := hrpow_mono _ _ (by norm_num)
  dsimp only [W] at hW3_le hsum4
  linarith only [hW3_le, hsum4]

/-! ### Part 3: Multi-Giant Bounds (Regimes G1 & G2, plus `h > n / 2`) & Region III Closure -/

/-- Helper: `log y ≤ 4 * √(√y)` for all `0 < y`, proved in 4 lines with zero `rpow`. -/
private lemma log_le_four_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  set z : ℝ := Real.sqrt (Real.sqrt y)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy)
  have hz4 : z ^ 4 = y := by
    have h1 : z ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    have h2 : (z ^ 2) ^ 2 = y := by rw [h1, Real.sq_sqrt hy.le]
    linarith only [h2, show z ^ 4 = (z ^ 2) ^ 2 by ring]
  have hlog := Real.log_le_sub_one_of_pos hz_pos
  have h4 : Real.log y = 4 * Real.log z := by rw [← hz4, Real.log_pow]; push_cast; ring
  linarith only [h4, hlog]

/-- Helper: binary entropy upper bound `h * log (a / h) - (a - h) * log ((a - h) / a) ≤ M * (log (a / M) + 2)`
whenever `0 ≤ a - h ≤ M` and `0 < M ≤ a`. -/
private lemma giant_entropy_le {a h M : ℝ} (ha : 0 < a) (hh0 : 0 < h) (hha : h ≤ a)
    (hM0 : 0 < M) (hMa : M ≤ a) (hdiff : a - h ≤ M) :
    h * Real.log (a / h) - (a - h) * Real.log ((a - h) / a)
      ≤ M * (Real.log (a / M) + 2) := by
  set ξ : ℝ := a - h
  have hξ_nn : 0 ≤ ξ := by dsimp only [ξ]; linarith only [hha]
  -- Part A: `h * log (a / h) ≤ ξ` (since `log (a / h) = log (1 + ξ / h) ≤ ξ / h`).
  have hA : h * Real.log (a / h) ≤ ξ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hh0)
    have hmul := mul_le_mul_of_nonneg_left h1 hh0.le
    have hrew : h * (a / h - 1) = ξ := by dsimp only [ξ]; field_simp [ne_of_gt hh0]
    linarith only [hmul, hrew]
  -- Part B: `-ξ * log (ξ / a) = ξ * log (a / ξ) ≤ M * (log (a / M) + 1)`.
  have hB : -(ξ * Real.log (ξ / a)) ≤ M * (Real.log (a / M) + 1) := by
    rcases eq_or_lt_of_le hξ_nn with hξ0 | hξ_pos
    · rw [← hξ0]; simp only [zero_mul, neg_zero]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      nlinarith only [hM0, hlog_nn]
    · have hrew : -(ξ * Real.log (ξ / a)) = ξ * Real.log (a / M) + ξ * Real.log (M / ξ) := by
        rw [Real.log_div (ne_of_gt hξ_pos) (ne_of_gt ha),
            Real.log_div (ne_of_gt ha) (ne_of_gt hM0),
            Real.log_div (ne_of_gt hM0) (ne_of_gt hξ_pos)]
        ring
      rw [hrew]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      have h1 : ξ * Real.log (a / M) ≤ M * Real.log (a / M) :=
        mul_le_mul_of_nonneg_right hdiff hlog_nn
      have h2 : ξ * Real.log (M / ξ) ≤ M := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hM0 hξ_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hξ_pos.le
        have hcancel : ξ * (M / ξ - 1) = M - ξ := by field_simp [ne_of_gt hξ_pos]
        linarith only [hmul, hcancel, hξ_pos]
      linarith only [h1, h2]
  dsimp only [ξ] at hA hB
  linarith only [hA, hB, hdiff]

set_option maxHeartbeats 600000 in
/-- **Per-Giant Bracket Bound (Paper 13 Theorem 5.5, Case 2):**
For EVERY giant cell `(a, b, h)` (oversized `h ≥ s` OR undersized `0.85 * s ≤ h < s`),
the combined entropy + factorial + edge-tilt + `g`-term bracket satisfies
`h log(ab/n) - log(h!) + q_M C(h, 2) + ε_tot h - a g(h/a) - b g(h/b) ≤ -h + (q_M s / 2) * max(h - s, 0) + (ε / 1000) * s`! -/
theorem regionIII_giant_bracket_le {n k a b h : ℕ} {ε q_M t_cap ε_tot : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2) (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (_hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap) (_hεtot_nn : 0 ≤ ε_tot)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hlogn_ε : max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hqtcap_le : q_M * t_cap / 2 ≤ 1)
    (htcap_sq_lo : (9 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ t_cap ^ 2)
    (htcap_sq_hi : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ (1 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hs_lo : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hεtot_le : ε_tot ≤ 40 / Real.log (n : ℝ))
    (ha_tame : |(a : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : |(b : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hh_lo : (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (h : ℝ))
    (hha : h ≤ a) (hhb : h ≤ b) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
      + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
      - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(h : ℝ) + (q_M * s / 2) * max ((h : ℝ) - s) 0 + (ε / 1000) * s := by
  intro s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ε
  have hlogn_e2 : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn_ε
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn10]
  have hs_big : (10 : ℝ) ^ 18 ≤ s := by nlinarith only [hs_lo, hlogn10]
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith only [hh_lo, hs_pos]
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hhb)
  have ha_hi : (a : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp ha_tame).2, htcap_s]
  have hb_hi : (b : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp hb_tame).2, htcap_s]
  have hh_hi : (h : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans (by exact_mod_cast hha) ha_hi
  have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hha
  have hhbR : (h : ℝ) ≤ (b : ℝ) := by exact_mod_cast hhb
  -- Step 1: Lower bound `h! ≥ (h / e)^h`, i.e., `-log (h!) ≤ h - h * log h`!
  have hneg_log_fac : -Real.log (h.factorial : ℝ) ≤ (h : ℝ) - (h : ℝ) * Real.log (h : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg h) (h + 1)
    have hterm := le_trans (Finset.single_le_sum
      (f := fun j => (h : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self h))) hsum
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos h))).mp hterm
    have hlog := Real.log_le_log (pow_pos hh_pos h) h1
    rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos h))),
        Real.log_exp] at hlog
    linarith only [hlog]
  -- Step 2: Exact algebraic expansion of `h log(ab/n) + (h - h log h) - a g(h/a) - b g(h/b)`!
  have hexpand :
      (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) + ((h : ℝ) - (h : ℝ) * Real.log (h : ℝ))
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      = -(h : ℝ) - (h : ℝ) * Real.log (k : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s)
        + ((h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ)))
        + ((h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))) := by
    unfold gFun
    have h1a : 1 - (h : ℝ) / (a : ℝ) = ((a : ℝ) - (h : ℝ)) / (a : ℝ) := by field_simp [ne_of_gt ha_pos]
    have h1b : 1 - (h : ℝ) / (b : ℝ) = ((b : ℝ) - (h : ℝ)) / (b : ℝ) := by field_simp [ne_of_gt hb_pos]
    rw [h1a, h1b,
        Real.log_div (ne_of_gt (mul_pos ha_pos hb_pos)) (ne_of_gt hn_pos),
        Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hb_pos),
        Real.log_div (ne_of_gt hh_pos) (ne_of_gt hs_pos),
        Real.log_div (ne_of_gt ha_pos) (ne_of_gt hh_pos),
        Real.log_div (ne_of_gt hb_pos) (ne_of_gt hh_pos)]
    have hlogs : Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) := by
      dsimp only [s]; exact Real.log_div (ne_of_gt hn_pos) (ne_of_gt hk_pos)
    rw [hlogs]
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]; ring
  -- Step 3: Simplify `q_M * C(h, 2) - h * log k`!
  set t : ℝ := (h : ℝ) - s
  have hqt_step : q_M * (h.choose 2 : ℝ) - (h : ℝ) * Real.log (k : ℝ)
      ≤ (q_M * t / 2) * (h : ℝ) + (2 / Real.log (n : ℝ)) * (h : ℝ) := by
    rw [choose_two_cast]
    have h1 : q_M * ((h : ℝ) * ((h : ℝ) - 1) / 2) ≤ q_M * ((h : ℝ) * (h : ℝ) / 2) := by
      nlinarith only [hqM_pos, hh_pos]
    have h2 : q_M * ((h : ℝ) * (h : ℝ) / 2) - (h : ℝ) * Real.log (k : ℝ)
        = (q_M * t / 2) * (h : ℝ) + (q_M * s / 2 - Real.log (k : ℝ)) * (h : ℝ) := by
      dsimp only [t]; ring
    have h3 := mul_le_mul_of_nonneg_right hqs_hi hh_pos.le
    linarith only [h1, h2, h3]
  -- Useful tiny-error bounds from `log n ≥ 10^12 / ε^2`:
  have hinv_logn : 1 / Real.log (n : ℝ) ≤ ε / (10 : ℝ) ^ 11 := by
    rw [div_le_div_iff₀ (by linarith only [hlogn10]) (by positivity)]
    have h1 : (10 : ℝ) ^ 11 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
    have h2 : (10 : ℝ) ^ 11 / ε ≤ Real.log (n : ℝ) := le_trans h1 hlogn_e2
    have hmul := mul_le_mul_of_nonneg_left h2 hε0.le
    linarith only [hmul, mul_div_cancel₀ ((10 : ℝ) ^ 11) (ne_of_gt hε0)]
  have hεtot_h : (ε_tot + 2 / Real.log (n : ℝ)) * (h : ℝ) ≤ (ε / 10000) * s := by
    have h1 : ε_tot + 2 / Real.log (n : ℝ) ≤ 42 / Real.log (n : ℝ) := by
      linarith only [hεtot_le, show 40 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) = 42 / Real.log (n : ℝ) by ring]
    have h2 : 42 / Real.log (n : ℝ) ≤ 42 * (ε / (10 : ℝ) ^ 11) := by
      have := mul_le_mul_of_nonneg_left hinv_logn (by norm_num : (0 : ℝ) ≤ 42)
      linarith only [this, show 42 * (1 / Real.log (n : ℝ)) = 42 / Real.log (n : ℝ) by ring]
    have h3 := mul_le_mul h1 hh_hi hh_pos.le (by positivity)
    nlinarith only [h3, h2, hs_pos, hε0]
  -- Key entropy bound for any `M ≤ 2 * t_cap` (used in oversized AND small-undersized cases!):
  have htcap_pos : 0 < t_cap := by
    by_contra hle; push Not at hle
    have : t_cap = 0 := le_antisymm hle htcap_nn
    rw [this] at htcap_sq_lo; nlinarith only [htcap_sq_lo, hs_pos]
  have htcap_entropy : ∀ (M : ℝ), 0 < M → M ≤ 2 * t_cap →
      M * (Real.log ((11 / 10 : ℝ) * s / M) + 2) ≤ (ε / 10000) * s := by
    intro M hM0 hM_le
    -- Since `M ≤ 2 * t_cap`, use `M * log (1.1 * s / M) ≤ 2 * t_cap * (log (1.1 * s / (2 * t_cap)) + 1)`!
    have h1 : M * (Real.log ((11 / 10 : ℝ) * s / M) + 2) ≤ 2 * t_cap * (Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + 3) := by
      have hsplit : M * Real.log ((11 / 10 : ℝ) * s / M)
          = M * Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + M * Real.log (2 * t_cap / M) := by
        rw [Real.log_div (by positivity) (ne_of_gt hM0),
            Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (ne_of_gt hM0)]; ring
      have hlog_nn : 0 ≤ Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) := by
        refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
        linarith only [htcap_s, hs_pos]
      have ha : M * Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) ≤ 2 * t_cap * Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) :=
        mul_le_mul_of_nonneg_right hM_le hlog_nn
      have hb : M * Real.log (2 * t_cap / M) ≤ 2 * t_cap := by
        have hlg : Real.log (2 * t_cap / M) ≤ 2 * t_cap / M - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by positivity) hM0)
        have hmul := mul_le_mul_of_nonneg_left hlg hM0.le
        have hrew : M * (2 * t_cap / M - 1) = 2 * t_cap - M := by field_simp [ne_of_gt hM0]
        linarith only [hmul, hrew, hM0]
      linarith only [hsplit, ha, hb, hM_le]
    -- Bound `2 * t_cap ≤ 3 * √s` and `1.1 * s / (2 * t_cap) ≤ √s`!
    have htcap_le_sq : t_cap ≤ 2 * Real.sqrt s := by
      have hsq : t_cap ^ 2 ≤ (2 * Real.sqrt s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le]; nlinarith only [htcap_sq_hi, hs_pos]
      nlinarith only [hsq, htcap_nn, Real.sqrt_nonneg s]
    have htcap_ge_sq : (9 / 10 : ℝ) * Real.sqrt s ≤ t_cap := by
      have hsq : ((9 / 10 : ℝ) * Real.sqrt s) ^ 2 ≤ t_cap ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le]; nlinarith only [htcap_sq_lo, hs_pos]
      nlinarith only [hsq, htcap_nn, Real.sqrt_nonneg s]
    have harg_le : (11 / 10 : ℝ) * s / (2 * t_cap) ≤ Real.sqrt s := by
      rw [div_le_iff₀ (by positivity)]
      have h1' := mul_le_mul_of_nonneg_left htcap_ge_sq (by norm_num : (0 : ℝ) ≤ 2)
      have h2' := mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg s)
      rw [show Real.sqrt s * (2 * ((9 / 10 : ℝ) * Real.sqrt s)) = (18 / 10 : ℝ) * (Real.sqrt s * Real.sqrt s) by ring,
          Real.mul_self_sqrt hs_pos.le] at h2'
      linarith only [h2', hs_pos]
    have harg_le_s : (11 / 10 : ℝ) * s / (2 * t_cap) ≤ s := by
      refine le_trans harg_le ?_
      have h1' : (1 : ℝ) ≤ Real.sqrt s := by rw [Real.le_sqrt zero_le_one hs_pos.le]; linarith only [hs_big]
      nlinarith only [h1', Real.sq_sqrt hs_pos.le]
    have hlog_arg : Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) ≤ 4 * Real.sqrt (Real.sqrt s) :=
      le_trans (Real.log_le_log (by positivity) harg_le_s) (log_le_four_sqrt_sqrt hs_pos)
    -- Clean exact bound: `5 * 10^5 / ε ≤ √(√s)`!
    have hss_ge : (5 * (10 : ℝ) ^ 5) / ε ≤ Real.sqrt (Real.sqrt s) := by
      have hsqs : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt s := by
        rw [Real.le_sqrt (by linarith only [hlogn10]) hs_pos.le]
        nlinarith only [hs_lo, hlogn10]
      refine Real.le_sqrt_of_sq_le ?_
      have h1' : ((5 * (10 : ℝ) ^ 5) / ε) ^ 2 = (1 / 4 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) := by ring
      have h2' : (1 / 4 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        have : 0 ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by positivity
        linarith only [hlogn_e2, this]
      linarith only [h1', h2', hsqs]
    have hss_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt s) := by
      have h1' : (1 : ℝ) ≤ (5 * (10 : ℝ) ^ 5) / ε := by
        rw [one_le_div hε0]; linarith only [hε2]
      exact le_trans h1' hss_ge
    have hstep2 : 2 * t_cap * (Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + 3)
        ≤ 28 * Real.sqrt s * Real.sqrt (Real.sqrt s) := by
      have ha : 2 * t_cap ≤ 4 * Real.sqrt s := by linarith only [htcap_le_sq]
      have hb : Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + 3 ≤ 7 * Real.sqrt (Real.sqrt s) := by
        linarith only [hlog_arg, hss_ge1]
      have hmul := mul_le_mul ha hb (by linarith only [Real.log_nonneg ((one_le_div (by positivity)).mpr (show 2 * t_cap ≤ (11 / 10 : ℝ) * s by linarith only [htcap_s, hs_pos]))]) (by positivity)
      linarith only [hmul, show (4 * Real.sqrt s) * (7 * Real.sqrt (Real.sqrt s)) = 28 * Real.sqrt s * Real.sqrt (Real.sqrt s) by ring]
    have hstep3 : 28 * Real.sqrt s * Real.sqrt (Real.sqrt s) ≤ (ε / 10000) * s := by
      have hss_pos : 0 < Real.sqrt (Real.sqrt s) := by positivity
      have hs_eq : s = Real.sqrt s * (Real.sqrt (Real.sqrt s) * Real.sqrt (Real.sqrt s)) := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg s), Real.mul_self_sqrt hs_pos.le]
      conv_rhs => rw [hs_eq]
      have h1' : 28 ≤ (ε / 10000) * Real.sqrt (Real.sqrt s) := by
        have hmul := mul_le_mul_of_nonneg_left hss_ge (show 0 ≤ ε / 10000 by positivity)
        have hrew : (ε / 10000) * (5 * (10 : ℝ) ^ 5 / ε) = 50 := by field_simp [ne_of_gt hε0]; ring
        linarith only [hmul, hrew]
      have h2' := mul_le_mul_of_nonneg_right h1' (mul_pos (Real.sqrt_pos.mpr hs_pos) hss_pos).le
      linarith only [h2']
    linarith only [h1, hstep2, hstep3]
  -- Split into Oversized (`0 ≤ t`) vs Undersized (`t < 0`)!
  by_cases ht_nn : 0 ≤ t
  · -- Case (i): Oversized giant (`0 ≤ t ≤ t_cap`)!
    have hmax : max t 0 = t := max_eq_left ht_nn
    rw [hmax]
    have ht_le : t ≤ t_cap := by dsimp only [t]; linarith only [hhaR, (abs_le.mp ha_tame).2]
    have hξa : (a : ℝ) - (h : ℝ) ≤ t_cap := by dsimp only [t] at ht_nn; linarith only [(abs_le.mp ha_tame).2, ht_nn]
    have hξb : (b : ℝ) - (h : ℝ) ≤ t_cap := by dsimp only [t] at ht_nn; linarith only [(abs_le.mp hb_tame).2, ht_nn]
    have htcap_le_a : t_cap ≤ (a : ℝ) := by linarith only [(abs_le.mp ha_tame).1, htcap_s, hs_pos]
    have htcap_le_b : t_cap ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_tame).1, htcap_s, hs_pos]
    have hEa : (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
        ≤ (ε / 10000) * s := by
      refine le_trans (giant_entropy_le ha_pos hh_pos hhaR htcap_pos htcap_le_a hξa) ?_
      have hlg : Real.log ((a : ℝ) / t_cap) + 2 ≤ Real.log ((11 / 10 : ℝ) * s / t_cap) + 2 := by
        linarith only [Real.log_le_log (div_pos ha_pos htcap_pos) (div_le_div_of_nonneg_right ha_hi htcap_pos.le)]
      refine le_trans (mul_le_mul_of_nonneg_left hlg htcap_pos.le) ?_
      exact htcap_entropy t_cap htcap_pos (by linarith only [htcap_pos])
    have hEb : (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
        ≤ (ε / 10000) * s := by
      refine le_trans (giant_entropy_le hb_pos hh_pos hhbR htcap_pos htcap_le_b hξb) ?_
      have hlg : Real.log ((b : ℝ) / t_cap) + 2 ≤ Real.log ((11 / 10 : ℝ) * s / t_cap) + 2 := by
        linarith only [Real.log_le_log (div_pos hb_pos htcap_pos) (div_le_div_of_nonneg_right hb_hi htcap_pos.le)]
      refine le_trans (mul_le_mul_of_nonneg_left hlg htcap_pos.le) ?_
      exact htcap_entropy t_cap htcap_pos (by linarith only [htcap_pos])
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 2 * t_cap := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hh_pos hs_pos)
      have hrew : (h : ℝ) / s - 1 = t / s := by dsimp only [t]; field_simp [ne_of_gt hs_pos]
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [h1, hrew] : Real.log ((h : ℝ) / s) ≤ t / s) hh_pos.le
      have h3 : (h : ℝ) * (t / s) ≤ ((11 / 10 : ℝ) * s) * (t_cap / s) :=
        mul_le_mul hh_hi (div_le_div_of_nonneg_right ht_le hs_pos.le) (div_nonneg ht_nn hs_pos.le) (by positivity)
      have h4 : ((11 / 10 : ℝ) * s) * (t_cap / s) = (11 / 10 : ℝ) * t_cap := by field_simp [ne_of_gt hs_pos]
      linarith only [h2, h3, h4, htcap_pos]
    have hqt_extra : (q_M * t / 2) * (h : ℝ) ≤ (q_M * s / 2) * t + t_cap := by
      have hrew : (q_M * t / 2) * (h : ℝ) = (q_M * s / 2) * t + (q_M * t / 2) * t := by dsimp only [t]; ring
      have h1 : q_M * t / 2 ≤ 1 := le_trans (by nlinarith only [hqM_pos, ht_le]) hqtcap_le
      have h2 : (q_M * t / 2) * t ≤ t_cap := by nlinarith only [h1, ht_nn, ht_le]
      linarith only [hrew, h2]
    have h3tcap : 3 * t_cap ≤ (ε / 10000) * s := by
      have htcap_le_sq : t_cap ≤ 2 * Real.sqrt s := by
        have hsq : t_cap ^ 2 ≤ (2 * Real.sqrt s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hs_pos.le]; nlinarith only [htcap_sq_hi, hs_pos]
        nlinarith only [hsq, htcap_nn, Real.sqrt_nonneg s]
      have hsqs : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt s := by
        rw [Real.le_sqrt (by linarith only [hlogn10]) hs_pos.le]
        nlinarith only [hs_lo, hlogn10]
      have h1 : 6 ≤ (ε / 10000) * Real.sqrt s := by
        have h1' : 60000 / ε ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
          have ha : 120000 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
            rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
          linarith only [ha, hlogn_e2, show (1 / 2 : ℝ) * (120000 / ε) = 60000 / ε by ring]
        have h2' := mul_le_mul_of_nonneg_left (le_trans h1' hsqs) (show 0 ≤ ε / 10000 by positivity)
        have hrew : (ε / 10000) * (60000 / ε) = 6 := by field_simp [ne_of_gt hε0]; ring
        linarith only [h2', hrew]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s)
      rw [mul_assoc, Real.mul_self_sqrt hs_pos.le] at h2
      linarith only [htcap_le_sq, h2]
    have hεs : 0 < ε * s := mul_pos hε0 hs_pos
    linarith only [hneg_log_fac, hexpand, hqt_step, hεtot_h, hEa, hEb, hlog_hs, hqt_extra, h3tcap, hεs,
      show (ε / 10000) * s = (1 / 10000) * (ε * s) by ring,
      show (ε / 1000) * s = (1 / 1000) * (ε * s) by ring]
  · -- Case (ii): Undersized giant (`-0.15 * s ≤ t < 0`), write `δ := -t / s ∈ (0, 0.15]`!
    push Not at ht_nn
    have hmax : max t 0 = 0 := max_eq_right ht_nn.le
    rw [hmax, mul_zero]
    set δ : ℝ := -t / s
    have hδ_pos : 0 < δ := div_pos (by linarith only [ht_nn]) hs_pos
    have hδ_le : δ ≤ 15 / 100 := by
      dsimp only [δ, t]; rw [div_le_iff₀ hs_pos]; linarith only [hh_lo]
    have hlog_hs_np : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 0 := by
      have hle1 : (h : ℝ) / s ≤ 1 := (div_le_one hs_pos).mpr (by dsimp only [t] at ht_nn; linarith only [ht_nn])
      exact mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (div_pos hh_pos hs_pos).le hle1)
    have hqt_neg : (q_M * t / 2) * (h : ℝ) ≤ -(80 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [ne_of_gt hs_pos]
      have h1 : (q_M * s / 2) * (h : ℝ) ≥ (80 / 100 : ℝ) * Real.log (k : ℝ) * s := by
        have hqs_ge : (199 / 100 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by linarith only [hqs_lo, hlogk_big]
        have hmul := mul_le_mul (show (199 / 200 : ℝ) * Real.log (k : ℝ) ≤ q_M * s / 2 by linarith only [hqs_ge])
          hh_lo (by positivity) (by positivity)
        nlinarith only [hmul, hlogk_big, hs_pos]
      have hrew : (q_M * t / 2) * (h : ℝ) = -δ * ((q_M * s / 2) * (h : ℝ)) := by rw [ht_eq]; ring
      nlinarith only [hrew, h1, hδ_pos]
    have hξa : (a : ℝ) - (h : ℝ) ≤ δ * s + t_cap := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [ne_of_gt hs_pos]
      dsimp only [t] at ht_eq; linarith only [(abs_le.mp ha_tame).2, ht_eq]
    have hξb : (b : ℝ) - (h : ℝ) ≤ δ * s + t_cap := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [ne_of_gt hs_pos]
      dsimp only [t] at ht_eq; linarith only [(abs_le.mp hb_tame).2, ht_eq]
    have hlδs : 0 < Real.log (k : ℝ) * (δ * s) := mul_pos (by linarith only [hlogk_big]) (mul_pos hδ_pos hs_pos)
    have hεs : 0 < ε * s := mul_pos hε0 hs_pos
    by_cases hδ_sm : δ * s ≤ t_cap
    · -- Subcase (ii-a): `δ * s ≤ t_cap`, so `a - h, b - h ≤ 2 * t_cap`!
      have h2t_le_a : 2 * t_cap ≤ (a : ℝ) := by linarith only [(abs_le.mp ha_tame).1, htcap_s, hs_pos]
      have h2t_le_b : 2 * t_cap ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_tame).1, htcap_s, hs_pos]
      have hEa : (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
          ≤ (ε / 10000) * s := by
        refine le_trans (giant_entropy_le ha_pos hh_pos hhaR (by positivity) h2t_le_a (by linarith only [hξa, hδ_sm])) ?_
        have hlg : Real.log ((a : ℝ) / (2 * t_cap)) + 2 ≤ Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + 2 := by
          have hlg0 : Real.log ((a : ℝ) / (2 * t_cap)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) :=
            Real.log_le_log (div_pos ha_pos (by positivity)) (div_le_div_of_nonneg_right ha_hi (by positivity))
          linarith only [hlg0]
        refine le_trans (mul_le_mul_of_nonneg_left hlg (by positivity)) ?_
        exact htcap_entropy (2 * t_cap) (by positivity) le_rfl
      have hEb : (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
          ≤ (ε / 10000) * s := by
        refine le_trans (giant_entropy_le hb_pos hh_pos hhbR (by positivity) h2t_le_b (by linarith only [hξb, hδ_sm])) ?_
        have hlg : Real.log ((b : ℝ) / (2 * t_cap)) + 2 ≤ Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) + 2 := by
          have hlg0 : Real.log ((b : ℝ) / (2 * t_cap)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * t_cap)) :=
            Real.log_le_log (div_pos hb_pos (by positivity)) (div_le_div_of_nonneg_right hb_hi (by positivity))
          linarith only [hlg0]
        refine le_trans (mul_le_mul_of_nonneg_left hlg (by positivity)) ?_
        exact htcap_entropy (2 * t_cap) (by positivity) le_rfl
      have hqt_np : (q_M * t / 2) * (h : ℝ) ≤ 0 := by
        linarith only [hqt_neg, hlδs, show -(80 / 100 : ℝ) * Real.log (k : ℝ) * δ * s = -(80 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring]
      linarith only [hneg_log_fac, hexpand, hqt_step, hεtot_h, hlog_hs_np, hqt_np, hEa, hEb, hεs,
        show (ε / 10000) * s = (1 / 10000) * (ε * s) by ring,
        show (ε / 1000) * s = (1 / 1000) * (ε * s) by ring]
    · -- Subcase (ii-b): `t_cap < δ * s`, so `a - h, b - h ≤ 2 * δ * s` and `-0.80 * log k * δ * s` crushes both entropies!
      push Not at hδ_sm
      have h2δ_le_a : 2 * δ * s ≤ (a : ℝ) := by nlinarith only [(abs_le.mp ha_tame).1, htcap_s, hδ_le, hs_pos]
      have h2δ_le_b : 2 * δ * s ≤ (b : ℝ) := by nlinarith only [(abs_le.mp hb_tame).1, htcap_s, hδ_le, hs_pos]
      have hlog_invδ : Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) ≤ (15 / 100 : ℝ) * Real.log (k : ℝ) := by
        have harg : (11 / 10 : ℝ) * s / (2 * δ * s) ≤ s / t_cap := by
          have h1 : (11 / 10 : ℝ) * s / (2 * δ * s) = (11 / 20 : ℝ) * (s / (δ * s)) := by field_simp [ne_of_gt hs_pos, ne_of_gt hδ_pos]; ring
          rw [h1]
          have h2 : s / (δ * s) ≤ s / t_cap := div_le_div_of_nonneg_left hs_pos.le htcap_pos hδ_sm.le
          nlinarith only [h2, div_nonneg hs_pos.le htcap_pos.le]
        have hstcap_le : s / t_cap ≤ 2 * (n : ℝ) ^ (8 / 100 : ℝ) := by
          have ht_ge : (9 / 10 : ℝ) * Real.sqrt s ≤ t_cap := by
            have hsq : ((9 / 10 : ℝ) * Real.sqrt s) ^ 2 ≤ t_cap ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hs_pos.le]; nlinarith only [htcap_sq_lo, hs_pos]
            nlinarith only [hsq, htcap_nn, Real.sqrt_nonneg s]
          have hs_rpow : s ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
            dsimp only [s]; rw [div_le_iff₀ hk_pos]
            have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            nlinarith only [hk_rpow, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
          have hsqs_le : Real.sqrt s ≤ (n : ℝ) ^ (8 / 100 : ℝ) := by
            rw [Real.sqrt_le_left (Real.rpow_pos_of_pos hn_pos _).le]
            have hsq : ((n : ℝ) ^ (8 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (16 / 100 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [hs_rpow, hsq]
          rw [div_le_iff₀ htcap_pos]
          have h1 := mul_le_mul_of_nonneg_left ht_ge (show 0 ≤ 2 * (n : ℝ) ^ (8 / 100 : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hsqs_le (Real.sqrt_nonneg s)
          rw [Real.mul_self_sqrt hs_pos.le] at h2
          nlinarith only [h1, h2, hs_pos]
        have hlog1 := Real.log_le_log (by positivity) (le_trans harg hstcap_le)
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)), Real.log_rpow hn_pos] at hlog1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hlog1, hlog2, hlogk_ge, hlogn10]
      have hEa : (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
          ≤ (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
        refine le_trans (giant_entropy_le ha_pos hh_pos hhaR (by positivity) h2δ_le_a (by linarith only [hξa, hδ_sm])) ?_
        have h1 : Real.log ((a : ℝ) / (2 * δ * s)) + 2 ≤ (16 / 100 : ℝ) * Real.log (k : ℝ) := by
          have ha1 : Real.log ((a : ℝ) / (2 * δ * s)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) :=
            Real.log_le_log (div_pos ha_pos (by positivity)) (div_le_div_of_nonneg_right ha_hi (by positivity))
          linarith only [ha1, hlog_invδ, hlogk_big]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * δ * s by positivity)
        linarith only [h2, hlδs,
          show 2 * δ * s * ((16 / 100 : ℝ) * Real.log (k : ℝ)) = (32 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring,
          show (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s = (35 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring]
      have hEb : (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
          ≤ (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
        refine le_trans (giant_entropy_le hb_pos hh_pos hhbR (by positivity) h2δ_le_b (by linarith only [hξb, hδ_sm])) ?_
        have h1 : Real.log ((b : ℝ) / (2 * δ * s)) + 2 ≤ (16 / 100 : ℝ) * Real.log (k : ℝ) := by
          have hb1 : Real.log ((b : ℝ) / (2 * δ * s)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) :=
            Real.log_le_log (div_pos hb_pos (by positivity)) (div_le_div_of_nonneg_right hb_hi (by positivity))
          linarith only [hb1, hlog_invδ, hlogk_big]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * δ * s by positivity)
        linarith only [h2, hlδs,
          show 2 * δ * s * ((16 / 100 : ℝ) * Real.log (k : ℝ)) = (32 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring,
          show (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s = (35 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring]
      have hcrush : (q_M * t / 2) * (h : ℝ)
          + ((h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ)))
          + ((h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ)))
          ≤ 0 := by
        linarith only [hqt_neg, hEa, hEb, hlδs,
          show -(80 / 100 : ℝ) * Real.log (k : ℝ) * δ * s = -(80 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring,
          show (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s = (35 / 100 : ℝ) * (Real.log (k : ℝ) * (δ * s)) by ring]
      linarith only [hneg_log_fac, hexpand, hqt_step, hεtot_h, hlog_hs_np, hcrush, hεs,
        show (ε / 10000) * s = (1 / 10000) * (ε * s) by ring,
        show (ε / 1000) * s = (1 / 1000) * (ε * s) by ring]

set_option maxHeartbeats 600000 in
/-- **Multi-Giant Weight Bound (Paper 13 Theorem 5.5, Regimes G1 & G2):**
For ANY nonempty giant partial matching `G` of size `r ≥ 1` with `α_G := h_G / n ≤ 3 / 4`:
1. Always `log W(G) ≤ -(ε / 100) * r * s` (combining Regime G1 `r ≤ 9 k / log k` and Regime G2 `r > 9 k / log k`!).
2. Moreover, if `h_G ≥ (49 / 100) * n`, then `log W(G) ≤ -(5 / 100) * n`! -/
theorem regionIII_giant_weight_le {n k : ℕ} {ε q_M t_cap ε_tot : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2) (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap) (hεtot_nn : 0 ≤ ε_tot)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hlogn_ε : max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hq_logk : q_M * Real.log (k : ℝ) ≤ 2)
    (hqtcap_gap : q_M * t_cap / 2 ≤ 1 - ε / 64)
    (htcap_sq_lo : (9 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ t_cap ^ 2)
    (htcap_sq_hi : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ (1 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hs_lo : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hεtot_le : ε_tot ≤ 40 / Real.log (n : ℝ))
    (a b : Fin k → ℕ)
    (ha_tame : ∀ i : Fin k, |(a i : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : ∀ j : Fin k, |(b j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (ha_l2 : ∑ i : Fin k, ((a i : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M)
    (G : Fin k → Fin k → ℕ)
    (hG_match_row : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < G i j)).card ≤ 1)
    (hG_giant : ∀ i j : Fin k, 0 < G i j →
      (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j)
    (hαG_le : ((∑ i : Fin k, ∑ j : Fin k, G i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
    let logWG : ℝ :=
      (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
        + ∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
                - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
                - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
            else 0
    logWG ≤ -(ε / 100 : ℝ) * (r : ℝ) * s
    ∧ ((49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) → logWG ≤ -(4 / 100 : ℝ) * (n : ℝ)) := by
  intro s r h_G logWG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ε
  have hlogn_e2 : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn_ε
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn10]
  set E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
  have hr_eq : r = E.card := rfl
  -- Step 1: Sum `regionIII_giant_bracket_le` over `(i, j) ∈ E` and cancel `+h_G` from `n * gFun (h_G / n)`!
  set α_G : ℝ := (h_G : ℝ) / (n : ℝ)
  have hαG_nn : 0 ≤ α_G := by dsimp only [α_G]; positivity
  have hlogWG_step :
      logWG ≤ (1 - α_G) * (n : ℝ) * Real.log (1 - α_G)
        + (q_M * s / 2) * ∑ p ∈ E, max ((G p.1 p.2 : ℝ) - s) 0
        + (ε / 1000) * (r : ℝ) * s := by
    have hsum_le :
        (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
                - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
                - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
            else 0)
        ≤ ∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              -(G i j : ℝ) + (q_M * s / 2) * max ((G i j : ℝ) - s) 0 + (ε / 1000) * s
            else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hpos
      · obtain ⟨hlo, hha, hhb⟩ := hG_giant i j hpos
        exact regionIII_giant_bracket_le hε0 hε2 hn hk hkn hqM_pos htcap_nn hεtot_nn hk_rpow
          hlogn_ε hqs_lo hqs_hi (by linarith only [hqtcap_gap, hε0]) htcap_sq_lo htcap_sq_hi
          htcap_s hs_lo hεtot_le (ha_tame i) (hb_tame j) hlo hha hhb
      · exact le_rfl
    have hsum_eq :
        (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              -(G i j : ℝ) + (q_M * s / 2) * max ((G i j : ℝ) - s) 0 + (ε / 1000) * s
            else 0)
        = -(h_G : ℝ) + (q_M * s / 2) * (∑ p ∈ E, max ((G p.1 p.2 : ℝ) - s) 0) + (ε / 1000) * (r : ℝ) * s := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      change ∑ p ∈ E, (-(G p.1 p.2 : ℝ) + (q_M * s / 2) * max ((G p.1 p.2 : ℝ) - s) 0 + (ε / 1000) * s) = _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, ← hr_eq]
      have hhG_E : ∑ p ∈ E, (G p.1 p.2 : ℝ) = (h_G : ℝ) := by
        dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
        refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
        simp [hp]
      rw [hhG_E]; ring
    have hg_eq : (n : ℝ) * gFun α_G = (h_G : ℝ) + (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) := by
      unfold gFun; dsimp only [α_G]; field_simp [ne_of_gt hn_pos]
    dsimp only [logWG]
    linarith only [hsum_le, hsum_eq, hg_eq]
  -- Define `E₊ := {p ∈ E | s < G p.1 p.2}` (oversized giants), `r₊ := E₊.card`!
  set E_pos : Finset (Fin k × Fin k) := E.filter (fun p => s < (G p.1 p.2 : ℝ))
  have hsum_pos_eq : ∑ p ∈ E, max ((G p.1 p.2 : ℝ) - s) 0 = ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s) := by
    conv_rhs => dsimp only [E_pos]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hgt
    · exact max_eq_left (by linarith only [hgt])
    · push Not at hgt; exact max_eq_right (by linarith only [hgt])
  -- Cauchy–Schwarz on `E₊` using `ha_l2` (every `p ∈ E₊` has distinct first coordinate `p.1` by `hG_match_row`!):
  have hcs_Epos : ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s)
      ≤ Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) := by
    have hinj : Set.InjOn Prod.fst (E_pos : Set (Fin k × Fin k)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ ∈ E := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
      have h2 : p₂ ∈ E := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
      have hg1 : 0 < G p₁.1 p₁.2 := (Finset.mem_filter.mp h1).2
      have hg2 : 0 < G p₁.1 p₂.2 := by rw [heq]; exact (Finset.mem_filter.mp h2).2
      have h2eq : p₁.2 = p₂.2 := Finset.card_le_one.mp (hG_match_row p₁.1)
        p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩)
        p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩)
      exact Prod.ext heq h2eq
    set I_pos : Finset (Fin k) := E_pos.image Prod.fst
    have hcard_I : I_pos.card = E_pos.card := Finset.card_image_of_injOn hinj
    have hsum_le_I : ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s) ≤ ∑ i ∈ I_pos, ((a i : ℝ) - s) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun p hp => ?_
      have hG_le_a : (G p.1 p.2 : ℝ) ≤ (a p.1 : ℝ) := by
        exact_mod_cast (hG_giant p.1 p.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2).2.1
      linarith only [hG_le_a]
    have hcs := region_III_multigiant_cauchy_schwarz hqM_pos (fun i => (a i : ℝ) - s) I_pos ha_l2
    rw [hcard_I] at hcs
    exact le_trans hsum_le_I hcs
  -- Lower bound on `h_G` in terms of `r` and `r₊ = E_pos.card`: `h_G ≥ (0.85 * r + 0.15 * r₊) * s`!
  have hhG_ge_θ : ((85 / 100 : ℝ) * (r : ℝ) + (15 / 100 : ℝ) * (E_pos.card : ℝ)) * s ≤ (h_G : ℝ) := by
    have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
      dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
      symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
      simp [hp]
    rw [hhG_E]
    have h1 : ∑ p ∈ E, ((85 / 100 : ℝ) * s + if s < (G p.1 p.2 : ℝ) then (15 / 100 : ℝ) * s else 0)
        ≤ ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlo := (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).1
      split_ifs with hgt <;> linarith only [hlo, hgt]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hr_eq,
        ← Finset.sum_filter] at h1
    change (r : ℝ) * ((85 / 100 : ℝ) * s) + ∑ _p ∈ E_pos, (15 / 100 : ℝ) * s ≤ _ at h1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith only [h1]
  -- Helper proving the Regime G2 bound (`-(11 / 100) * r * s`) whenever `9 * k / log k ≤ r`!
  have hG2_bound : (9 * (k : ℝ) / Real.log (k : ℝ) ≤ (r : ℝ)) → logWG ≤ -(11 / 100 : ℝ) * (r : ℝ) * s := by
    intro hr_big
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_big
    have hsec := (alpha_G_secant_decoupling hαG_nn hαG_le).2.2
    have hterm1 : (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) ≤ -(462 / 1000 : ℝ) * (h_G : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsec hn_pos.le
      have hrew1 : (n : ℝ) * ((1 - α_G) * Real.log (1 - α_G)) = (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) := by ring
      have hrew2 : (n : ℝ) * (-(462 / 1000 : ℝ) * α_G) = -(462 / 1000 : ℝ) * (h_G : ℝ) := by
        dsimp only [α_G]; field_simp [ne_of_gt hn_pos]
      linarith only [h1, hrew1, hrew2]
    set θ : ℝ := (E_pos.card : ℝ) / (r : ℝ)
    set u : ℝ := Real.sqrt θ
    have hEpos_le : (E_pos.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ E)
    have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hr_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hr_pos).mpr hEpos_le
    have hu0 : 0 ≤ u := Real.sqrt_nonneg θ
    have hu1 : u ≤ 1 := by rw [Real.sqrt_le_one]; exact hθ1
    have hu2 : u ^ 2 = θ := Real.sq_sqrt hθ0
    have hterm2 : (q_M * s / 2) * ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s) ≤ (1 / 3 : ℝ) * u * (r : ℝ) * s := by
      have hqk : 9 * q_M * (k : ℝ) ≤ 2 * (r : ℝ) := by
        have h1 : 9 * (k : ℝ) ≤ (r : ℝ) * Real.log (k : ℝ) := (div_le_iff₀ hlogk_pos).mp hr_big
        have h2 := mul_le_mul_of_nonneg_left h1 hqM_pos.le
        have h3 : q_M * ((r : ℝ) * Real.log (k : ℝ)) = (r : ℝ) * (q_M * Real.log (k : ℝ)) := by ring
        nlinarith only [h2, h3, hq_logk, hr_pos]
      have hsq : ((q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M))) ^ 2 ≤ ((1 / 3 : ℝ) * u * (r : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, hu2]
        dsimp only [θ]
        have hrew1 : (q_M / 2) ^ 2 * ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M))
            = (E_pos.card : ℝ) * (q_M * (k : ℝ) / 2) := by field_simp [ne_of_gt hqM_pos]
        have hrew2 : (1 / 3 : ℝ) ^ 2 * ((E_pos.card : ℝ) / (r : ℝ)) * (r : ℝ) ^ 2
            = (E_pos.card : ℝ) * ((r : ℝ) / 9) := by field_simp [ne_of_gt hr_pos]; ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_left (by linarith only [hqk]) (Nat.cast_nonneg _)
      have hlin : (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) ≤ (1 / 3 : ℝ) * u * (r : ℝ) := by
        nlinarith only [hsq, show 0 ≤ (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) by positivity,
          show 0 ≤ (1 / 3 : ℝ) * u * (r : ℝ) by positivity]
      have h1 := mul_le_mul_of_nonneg_left hcs_Epos (show 0 ≤ q_M * s / 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hlin hs_pos.le
      linarith only [h1, h2, show q_M * s / 2 * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M))
          = (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) * s by ring]
    -- Elementary quadratic bound `-(462/1000) * (0.85 + 0.15 * u^2) + (1/3) * u ≤ -12 / 100` for `0 ≤ u ≤ 1`!
    have hpoly : -(462 / 1000 : ℝ) * (85 / 100 + 15 / 100 * u ^ 2) + (1 / 3 : ℝ) * u ≤ -(12 / 100 : ℝ) := by
      have hdiff : (1 - u) * (1 / 3 - (693 / 10000 : ℝ) * (1 + u)) ≥ 0 :=
        mul_nonneg (by linarith only [hu1]) (by linarith only [hu1])
      linarith only [hdiff]
    have hcomb_rs : -(462 / 1000 : ℝ) * (h_G : ℝ) + (1 / 3 : ℝ) * u * (r : ℝ) * s ≤ -(12 / 100 : ℝ) * (r : ℝ) * s := by
      have h1 : (85 / 100 + 15 / 100 * u ^ 2) * ((r : ℝ) * s) ≤ (h_G : ℝ) := by
        rw [hu2]; dsimp only [θ]
        have hrew : (85 / 100 + 15 / 100 * ((E_pos.card : ℝ) / (r : ℝ))) * ((r : ℝ) * s)
            = ((85 / 100 : ℝ) * (r : ℝ) + (15 / 100 : ℝ) * (E_pos.card : ℝ)) * s := by
          field_simp [ne_of_gt hr_pos]
        rw [hrew]; exact hhG_ge_θ
      have h2 := mul_le_mul_of_nonneg_right hpoly (mul_pos hr_pos hs_pos).le
      nlinarith only [h1, h2]
    rw [hsum_pos_eq] at hlogWG_step
    have hrs_pos : 0 < (r : ℝ) * s := mul_pos hr_pos hs_pos
    have hεrs : (ε / 1000) * (r : ℝ) * s ≤ (2 / 1000 : ℝ) * ((r : ℝ) * s) := by nlinarith only [hε2, hrs_pos]
    nlinarith only [hlogWG_step, hterm1, hterm2, hcomb_rs, hεrs, hrs_pos]
  refine ⟨?_, ?_⟩
  · -- Part 1: Split on `r < 9 * k / log k` (Regime G1) vs `9 * k / log k ≤ r` (Regime G2)!
    by_cases hG2 : 9 * (k : ℝ) / Real.log (k : ℝ) ≤ (r : ℝ)
    · have h := hG2_bound hG2
      have hrs_nn : 0 ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
      nlinarith only [h, hε2, hrs_nn]
    · push Not at hG2
      -- Regime G1: `α_G ≤ 10 / log k ≤ ε / 1000`, so `(1 - α_G) * n * log (1 - α_G) ≤ -h_G + (ε / 1000) * r * s`!
      have hhG_ub : (h_G : ℝ) ≤ (11 / 10 : ℝ) * (r : ℝ) * s := by
        have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
          dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
          symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
          simp [hp]
        rw [hhG_E]
        calc
          ∑ p ∈ E, (G p.1 p.2 : ℝ) ≤ ∑ _p ∈ E, (11 / 10 : ℝ) * s := Finset.sum_le_sum fun p hp => by
            have h1 : (G p.1 p.2 : ℝ) ≤ (a p.1 : ℝ) := by exact_mod_cast (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).2.1
            linarith only [h1, (abs_le.mp (ha_tame p.1)).2, htcap_s]
          _ = (11 / 10 : ℝ) * (r : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul, ← hr_eq]; ring
      have hαG_sm : α_G ≤ 10 / Real.log (k : ℝ) := by
        dsimp only [α_G]; rw [div_le_iff₀ hn_pos]
        have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
        have h1 : (11 / 10 : ℝ) * (r : ℝ) * s ≤ (11 / 10 : ℝ) * (9 * (k : ℝ) / Real.log (k : ℝ)) * s := by
          nlinarith only [hG2, hs_pos]
        have h2 : (11 / 10 : ℝ) * (9 * (k : ℝ) / Real.log (k : ℝ)) * s = (99 / 10 : ℝ) * (n : ℝ) / Real.log (k : ℝ) := by
          rw [← hks]; ring
        have h3 : (99 / 10 : ℝ) * (n : ℝ) / Real.log (k : ℝ) ≤ 10 / Real.log (k : ℝ) * (n : ℝ) := by
          have : 0 ≤ (n : ℝ) / Real.log (k : ℝ) := by positivity
          linarith only [this, show (99 / 10 : ℝ) * (n : ℝ) / Real.log (k : ℝ) = (99 / 10 : ℝ) * ((n : ℝ) / Real.log (k : ℝ)) by ring,
            show 10 / Real.log (k : ℝ) * (n : ℝ) = 10 * ((n : ℝ) / Real.log (k : ℝ)) by ring]
        linarith only [hhG_ub, h1, h2, h3]
      have hαG_ε : α_G ≤ ε / 2000 := by
        have h1 : 10 / Real.log (k : ℝ) ≤ 12 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hlogk_pos (by linarith only [hlogn10])]; linarith only [hlogk_ge, hlogn10]
        have h2 : 12 / Real.log (n : ℝ) ≤ ε / 2000 := by
          rw [div_le_div_iff₀ (by linarith only [hlogn10]) (by norm_num)]
          have ha : 24000 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
            rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
          have hmul := mul_le_mul_of_nonneg_left (le_trans ha hlogn_e2) hε0.le
          linarith only [hmul, mul_div_cancel₀ 24000 (ne_of_gt hε0)]
        linarith only [hαG_sm, h1, h2]
      have hterm1 : (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) ≤ -(h_G : ℝ) + (ε / 1000) * (r : ℝ) * s := by
        have h1m_pos : 0 < 1 - α_G := by linarith only [hαG_le]
        have hlog1m : Real.log (1 - α_G) ≤ -α_G := by
          have := Real.log_le_sub_one_of_pos h1m_pos; linarith only [this]
        have hmul := mul_le_mul_of_nonneg_left hlog1m (show 0 ≤ (1 - α_G) * (n : ℝ) by positivity)
        have hrew : (1 - α_G) * (n : ℝ) * (-α_G) = -(h_G : ℝ) + α_G * (h_G : ℝ) := by
          dsimp only [α_G]; field_simp [ne_of_gt hn_pos]; ring
        have herr : α_G * (h_G : ℝ) ≤ (ε / 1000) * (r : ℝ) * s := by
          have h := mul_le_mul hαG_ε hhG_ub (Nat.cast_nonneg _) (by positivity)
          have hεrs : 0 ≤ ε * ((r : ℝ) * s) := mul_nonneg hε0.le (mul_nonneg (Nat.cast_nonneg r) hs_pos.le)
          linarith only [h, hεrs,
            show (ε / 2000) * ((11 / 10 : ℝ) * (r : ℝ) * s) = (11 / 20000 : ℝ) * (ε * ((r : ℝ) * s)) by ring,
            show (ε / 1000) * (r : ℝ) * s = (20 / 20000 : ℝ) * (ε * ((r : ℝ) * s)) by ring]
        linarith only [hmul, hrew, herr]
      -- Apply `region_III_regime_G1_margin` with `η₀ := ε / 64` to every giant `p ∈ E`!
      have hsum_G1 : -(h_G : ℝ) + (q_M * s / 2) * ∑ p ∈ E, max ((G p.1 p.2 : ℝ) - s) 0
          ≤ -(ε / 64 : ℝ) * (r : ℝ) * s := by
        have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
          dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
          symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
          simp [hp]
        rw [hhG_E, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc
          ∑ p ∈ E, (-(G p.1 p.2 : ℝ) + q_M * s / 2 * max ((G p.1 p.2 : ℝ) - s) 0)
              ≤ ∑ _p ∈ E, -(ε / 64 : ℝ) * s := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpt := hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2
                have hm := region_III_regime_G1_margin (q := q_M) (t_cap := t_cap) (η₀ := ε / 64)
                  (s := s) (h := (G p.1 p.2 : ℝ)) (t_pos := max ((G p.1 p.2 : ℝ) - s) 0)
                  hqM_pos.le hs_pos.le hqtcap_gap (by linarith only [hε2]) ?_
                · linarith only [hm, show q_M * s / 2 * max ((G p.1 p.2 : ℝ) - s) 0
                      = (q_M * max ((G p.1 p.2 : ℝ) - s) 0 / 2) * s by ring]
                · by_cases hge : s ≤ (G p.1 p.2 : ℝ)
                  · left; refine ⟨hge, ?_⟩
                    rw [max_eq_left (by linarith only [hge])]
                    have h1 : (G p.1 p.2 : ℝ) ≤ (a p.1 : ℝ) := by exact_mod_cast hpt.2.1
                    linarith only [h1, (abs_le.mp (ha_tame p.1)).2]
                  · right; refine ⟨hpt.1, max_eq_right (by linarith only [hge])⟩
          _ = -(ε / 64 : ℝ) * (r : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul, ← hr_eq]; ring
      have hεrs : 0 ≤ ε * ((r : ℝ) * s) := mul_nonneg hε0.le (mul_nonneg (Nat.cast_nonneg r) hs_pos.le)
      linarith only [hlogWG_step, hterm1, hsum_G1, hεrs,
        show (ε / 1000) * (r : ℝ) * s = (1 / 1000 : ℝ) * (ε * ((r : ℝ) * s)) by ring,
        show (ε / 64 : ℝ) * (r : ℝ) * s = (1 / 64 : ℝ) * (ε * ((r : ℝ) * s)) by ring,
        show (ε / 100 : ℝ) * (r : ℝ) * s = (1 / 100 : ℝ) * (ε * ((r : ℝ) * s)) by ring]
  · -- Part 2: When `0.49 * n ≤ h_G`, we are automatically in Regime G2 and `r * s ≥ (0.49 / 1.1) * n`!
    intro hhG_49
    have hhG_ub : (h_G : ℝ) ≤ (11 / 10 : ℝ) * (r : ℝ) * s := by
      have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
        dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
        symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
        simp [hp]
      rw [hhG_E]
      calc
        ∑ p ∈ E, (G p.1 p.2 : ℝ) ≤ ∑ _p ∈ E, (11 / 10 : ℝ) * s := Finset.sum_le_sum fun p hp => by
          have h1 : (G p.1 p.2 : ℝ) ≤ (a p.1 : ℝ) := by exact_mod_cast (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).2.1
          linarith only [h1, (abs_le.mp (ha_tame p.1)).2, htcap_s]
        _ = (11 / 10 : ℝ) * (r : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul, ← hr_eq]; ring
    have hrs_ge : (49 / 110 : ℝ) * (n : ℝ) ≤ (r : ℝ) * s := by linarith only [hhG_49, hhG_ub]
    have hG2 : 9 * (k : ℝ) / Real.log (k : ℝ) ≤ (r : ℝ) := by
      have hr_ge : (49 / 110 : ℝ) * (k : ℝ) ≤ (r : ℝ) := by
        have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
        have h1 : (49 / 110 : ℝ) * (k : ℝ) * s ≤ (r : ℝ) * s := by nlinarith only [hrs_ge, hks]
        exact (mul_le_mul_iff_left₀ hs_pos).mp h1
      have h9 : 9 / Real.log (k : ℝ) ≤ 49 / 110 := by
        rw [div_le_iff₀ hlogk_pos]; linarith only [hlogk_ge, hlogn10]
      have hmul := mul_le_mul_of_nonneg_right h9 hk_pos.le
      linarith only [hr_ge, hmul, show 9 * (k : ℝ) / Real.log (k : ℝ) = 9 / Real.log (k : ℝ) * (k : ℝ) by ring]
    have h := hG2_bound hG2
    nlinarith only [h, hrs_ge, hn_pos]

set_option maxHeartbeats 800000 in
/-- **Deterministic Region-III Profile-Average Bound (Paper 13 Theorem 5.5 on Engine 2 Range):**
For any two tame colorings `σ, τ₀ ∈ tameColorings n k t_cap L2_cap`, the uniform profile average
of `1_{isRegionIII 3 (1/4) σ τ} * P(σ ∧ τ) / (P(σ) * P(τ))` is `≤ n^{-1/20}`! -/
theorem regionIII_profile_avg_single {n M k s_max : ℕ} {ε t_cap : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2) (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (htcap_nn : 0 ≤ t_cap)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn_ε : max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hpM_s2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000)
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_ub : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hqtcap_gap : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 - ε / 64)
    (htcap_sq_lo : (9 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ t_cap ^ 2)
    (htcap_sq_hi : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ (1 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hsmax_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hs_lo : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_l2 : ∑ i : Fin k, (((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
      ≤ 2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII 3 (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  intro b
  set N : ℕ := n.choose 2
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ε
  have hlogn_e2 : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn_ε
  have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hpM_2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
  have hpM_pos : 0 < p_M := div_pos (by positivity) (by exact_mod_cast (show 0 < N from Nat.choose_pos (by omega)))
  have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
    le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10)
  have hqM_pos : 0 < q_M := by
    dsimp only [q_M]
    have : Real.log (1 - p_M) < 0 :=
      Real.log_neg (by linarith only [hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 < 1 by norm_num]) (by linarith only [hpM_pos])
    linarith only [this]
  have hqM_logk : q_M * Real.log (k : ℝ) ≤ 2 := by
    have hq_le : q_M ≤ p_M + p_M ^ 2 := by
      dsimp only [q_M]; linarith only [le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 2 by norm_num])]
    have h1 : p_M * Real.log (n : ℝ) ≤ 2 - ε / 2 := (le_div_iff₀ (by linarith only [hlogn10])).mp hpM_hi
    have h2 : p_M ^ 2 * Real.log (n : ℝ) ≤ ε / 2 := by
      have ha : p_M ^ 2 * Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
        have hsq := pow_le_pow_left₀ hpM_pos.le hpM_2 2
        have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn10])
        have hrw : (2 / Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = 4 / Real.log (n : ℝ) := by
          field_simp [show Real.log (n : ℝ) ≠ 0 by linarith only [hlogn10]]; ring
        linarith only [hmul, hrw]
      have hb : 4 / Real.log (n : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ (by linarith only [hlogn10])]
        have h1' : 8 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
        have hmul := mul_le_mul_of_nonneg_left (le_trans h1' hlogn_e2) hε0.le
        linarith only [hmul, mul_div_cancel₀ 8 (ne_of_gt hε0)]
      linarith only [ha, hb]
    have hqn : q_M * Real.log (n : ℝ) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn10])
      linarith only [this, h1, h2]
    exact le_trans (mul_le_mul_of_nonneg_left hlogk_le hqM_pos.le) hqn
  -- Basic class size lower/upper bounds:
  have hs_ge1000 : 1000 ≤ s := by nlinarith only [hs_lo, hlogn10]
  have ha_pos : ∀ i : Fin k, 1 ≤ a i := fun i => by
    have h1 : (9 / 10 : ℝ) * s ≤ (a i : ℝ) := by linarith only [(abs_le.mp (hσ_tame i)).1, htcap_s]
    have : (1 : ℝ) ≤ (a i : ℝ) := by linarith only [h1, hs_ge1000]
    exact_mod_cast this
  have hb_pos : ∀ j : Fin k, 1 ≤ b j := fun j => by
    have h1 : (9 / 10 : ℝ) * s ≤ (b j : ℝ) := by linarith only [(abs_le.mp (hτ_tame j)).1, htcap_s]
    have : (1 : ℝ) ≤ (b j : ℝ) := by linarith only [h1, hs_ge1000]
    exact_mod_cast this
  have hF_le_N8 : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (N : ℝ) / 8 := fun ρ hρ => by
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_rpow, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  -- Step 1: Convert `mapsWithProfile b` average to `Equiv.Perm (Fin n)` average via `avg_mapsWithProfile_eq_avg_perm`!
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  -- Rewrite the summand as `hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (τ₀ ∘ π))`!
  have hrew_perm :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0)
        = ∑ π : Equiv.Perm (Fin n),
            if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
              hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
            else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · have hprof_π : ∀ j : Fin k, (colorClassFinset (fun v => τ₀ (π v)) j).card = b j := fun j => by
        dsimp only [b]; unfold colorClassFinset
        refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
      have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        exact Finset.sum_congr rfl fun j _ => by rw [hprof_π j]
      have hF1_N8 := hF_le_N8 σ hσ_max
      have hF2_N8 := hF_le_N8 τ₀ hτ_max
      have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N from Nat.choose_pos (by omega))
        have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
      have hF_sum : F₁ + F₂ ≤ N := by
        have hR : ((F₁ + F₂ : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hF1_N8, hF2_N8, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)]
        exact_mod_cast hR
      have hm1 : M ≤ N - F₁ := by
        have hR : ((F₁ + M : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hF1_N8, hM_N8, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)]
        have hnat : F₁ + M ≤ N := by exact_mod_cast hR
        omega
      have hm2 : M ≤ N - F₂ := by
        have hR : ((F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hF2_N8, hM_N8, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)]
        have hnat : F₂ + M ≤ N := by exact_mod_cast hR
        omega
      rw [gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ (fun v => τ₀ (π v))
        (by dsimp only [F₁, F₂] at hF_sum; rw [hFτ_eq]; exact hF_sum)
        (by dsimp only [F₁] at hm1; exact hm1)
        (by dsimp only [F₂] at hm2; rw [hFτ_eq]; exact hm2), hFτ_eq]
    · rfl
  rw [hrew_perm]
  -- Step 2: Stratify Region III permutations by their heavy skeleton `H := heavySkeleton σ (τ₀ ∘ π)`!
  let R3Perms : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v))
  let ValidSkel : Finset (Fin k → Fin k → ℕ) :=
    R3Perms.image fun π => heavySkeleton σ (fun v => τ₀ (π v))
  have hstrat :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ ∑ H ∈ ValidSkel,
            (∑ π : Equiv.Perm (Fin n),
                if heavySkeleton σ (fun v => τ₀ (π v)) = H then
                  hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
                else 0) / (n.factorial : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_filter]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π => heavySkeleton σ (fun v => τ₀ (π v)))
      (t := ValidSkel) (fun π hπ => Finset.mem_image.mpr ⟨π, hπ, rfl⟩)]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun π _ _ => by
      unfold hypergeomOverlapRatio; positivity
    intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  refine le_trans hstrat ?_
  -- Step 3: For every `H ∈ ValidSkel`, split `H = G(H) + H_med(H)` and prove all structural properties + weight bound!
  let giantOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (85 / 100 : ℝ) * s ≤ (H i j : ℝ) then H i j else 0
  let medOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (H i j : ℝ) < (85 / 100 : ℝ) * s then H i j else 0
  set m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
  set ε_tot : ℝ := 40 / Real.log (n : ℝ)
  have hεtot_le : ε_tot ≤ 1 / 100 := by
    dsimp only [ε_tot]; rw [div_le_iff₀ (by linarith only [hlogn10])]; linarith only [hlogn10]
  let w_cell : Fin k → Fin k → ℕ → ℝ := fun i j m =>
    (((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))
  let M_wt : (Fin k → Fin k → ℕ) → ℝ := fun Hm =>
    ∏ i : Fin k, ∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp (4 * (Hm i j : ℝ)) * w_cell i j (Hm i j)
  -- Per-skeleton structural properties for every `H ∈ ValidSkel`:
  have hH_props : ∀ H ∈ ValidSkel,
      (∀ i j : Fin k, H i j = 0 ∨ 3 ≤ H i j) ∧
      (∃ i j : Fin k, 3 ≤ H i j) ∧
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ a i) ∧
      (∀ j : Fin k, ∑ i : Fin k, H i j ≤ b j) ∧
      (∀ i j : Fin k, H i j = giantOf H i j + medOf H i j) ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (((∑ i : Fin k, ∑ j : Fin k, giantOf H i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) ∧
      (∀ i j : Fin k, medOf H i j = 0 ∨ medOf H i j ∈ Finset.Icc 3 m₂) := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨π, hπ, rfl⟩
    have hR3 : isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) := (Finset.mem_filter.mp hπ).2
    have htrich : ∀ i j, heavySkeleton σ (fun v => τ₀ (π v)) i j = 0 ∨ 3 ≤ heavySkeleton σ (fun v => τ₀ (π v)) i j := by
      intro i j; unfold heavySkeleton; split_ifs with h3; right; exact h3; left; rfl
    have hne : ∃ i j, 3 ≤ heavySkeleton σ (fun v => τ₀ (π v)) i j := by
      have hnotI := hR3.1; unfold isRegionI at hnotI; push Not at hnotI
      rcases hnotI with ⟨i, j, hij⟩
      exact ⟨i, j, by unfold heavySkeleton; simp only [hij, ↓reduceIte]⟩
    have hrow : ∀ i, ∑ j : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j ≤ a i := fun i => by
      calc ∑ j : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j
          ≤ ∑ j : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun j _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = a i := sum_overlapMatrix_col σ (fun v => τ₀ (π v)) i
    have hcol : ∀ j, ∑ i : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j ≤ b j := fun j => by
      calc ∑ i : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j
          ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun i _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = b j := by
            rw [sum_overlapMatrix_row]; dsimp only [b]; unfold colorClassFinset
            refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
            · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
    have hadd : ∀ i j, heavySkeleton σ (fun v => τ₀ (π v)) i j
        = giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j + medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j := by
      intro i j; dsimp only [giantOf, medOf]
      by_cases hge : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j : ℝ)
      · simp only [hge, not_lt.mpr hge, ↓reduceIte, add_zero]
      · simp only [hge, not_le.mp hge, ↓reduceIte, zero_add]
    have hmrow : ∀ i, (Finset.univ.filter (fun j : Fin k => 0 < giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro i
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne_j
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j₁ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₁).2; dsimp only [giantOf] at hp
        split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j₂ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₂).2; dsimp only [giantOf] at hp
        split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeleton σ (fun v => τ₀ (π v)) i j₁ + heavySkeleton σ (fun v => τ₀ (π v)) i j₂ ≤ a i := by
        calc _ = ∑ j ∈ ({j₁, j₂} : Finset (Fin k)), heavySkeleton σ (fun v => τ₀ (π v)) i j := by
                  rw [Finset.sum_pair hne_j]
          _ ≤ ∑ j : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ a i := hrow i
      have ha_ub : (a i : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hσ_tame i)).2, htcap_s]
      have hsum2R : (heavySkeleton σ (fun v => τ₀ (π v)) i j₁ : ℝ) + (heavySkeleton σ (fun v => τ₀ (π v)) i j₂ : ℝ) ≤ (a i : ℝ) := by
        exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, ha_ub, hs_pos]
    have hmcol : ∀ j, (Finset.univ.filter (fun i : Fin k => 0 < giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro j
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      by_contra hne_i
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i₁ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₁).2; dsimp only [giantOf] at hp
        split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i₂ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₂).2; dsimp only [giantOf] at hp
        split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeleton σ (fun v => τ₀ (π v)) i₁ j + heavySkeleton σ (fun v => τ₀ (π v)) i₂ j ≤ b j := by
        calc _ = ∑ i ∈ ({i₁, i₂} : Finset (Fin k)), heavySkeleton σ (fun v => τ₀ (π v)) i j := by
                  rw [Finset.sum_pair hne_i]
          _ ≤ ∑ i : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ b j := hcol j
      have hb_ub : (b j : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hτ_tame j)).2, htcap_s]
      have hsum2R : (heavySkeleton σ (fun v => τ₀ (π v)) i₁ j : ℝ) + (heavySkeleton σ (fun v => τ₀ (π v)) i₂ j : ℝ) ≤ (b j : ℝ) := by
        exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, hb_ub, hs_pos]
    -- Extend the partial matching `giantOf H` to a permutation `ρ : Equiv.Perm (Fin k)` to deduce `h_G / n ≤ 3 / 4` from `¬ isRegionII (1/4)`!
    have hαG : ((∑ i : Fin k, ∑ j : Fin k, giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4 := by
      let G0 := giantOf (heavySkeleton σ (fun v => τ₀ (π v)))
      let U_m : Finset (Fin k) := Finset.univ.filter fun i => ∃ j, 0 < G0 i j
      let V_m : Finset (Fin k) := Finset.univ.filter fun j => ∃ i, 0 < G0 i j
      have hmatch_ex : ∀ i ∈ U_m, ∃ j, 0 < G0 i j := fun i hi => (Finset.mem_filter.mp hi).2
      choose f_m hf_m using hmatch_ex
      have hf_mem : ∀ i (hi : i ∈ U_m), f_m i hi ∈ V_m := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hf_m i hi⟩⟩
      have hf_inj : ∀ i₁ (h₁ : i₁ ∈ U_m) i₂ (h₂ : i₂ ∈ U_m), f_m i₁ h₁ = f_m i₂ h₂ → i₁ = i₂ := by
        intro i₁ h₁ i₂ h₂ heq
        exact Finset.card_le_one.mp (hmcol (f_m i₁ h₁))
          i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i₁ h₁⟩)
          i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf_m i₂ h₂⟩)
      have hbij_UV : U_m.card = V_m.card := by
        refine Finset.card_bij (fun i hi => f_m i hi) hf_mem hf_inj ?_
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij⟩
        have hi : i ∈ U_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
        refine ⟨i, hi, Finset.card_le_one.mp (hmrow i)
          (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
      have hcompl_card : U_mᶜ.card = V_mᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, hbij_UV]
      let e_rest : {i : Fin k // i ∈ U_mᶜ} ≃ {j : Fin k // j ∈ V_mᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card])
      let ρ_fun : Fin k → Fin k := fun i =>
        if hi : i ∈ U_m then f_m i hi else (e_rest ⟨i, Finset.mem_compl.mpr hi⟩).1
      have hρ_inj : Function.Injective ρ_fun := by
        intro i₁ i₂ heq
        dsimp only [ρ_fun] at heq
        by_cases h1 : i₁ ∈ U_m <;> by_cases h2 : i₂ ∈ U_m
        · simp only [h1, h2, ↓reduceDIte] at heq; exact hf_inj i₁ h1 i₂ h2 heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hv1 := hf_mem i₁ h1
          have hv2 := Finset.mem_compl.mp (e_rest ⟨i₂, Finset.mem_compl.mpr h2⟩).2
          exact (hv2 (heq ▸ hv1)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hv2 := hf_mem i₂ h2
          have hv1 := Finset.mem_compl.mp (e_rest ⟨i₁, Finset.mem_compl.mpr h1⟩).2
          exact (hv1 (heq.symm ▸ hv2)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hsub : (⟨i₁, Finset.mem_compl.mpr h1⟩ : {i // i ∈ U_mᶜ}) = ⟨i₂, Finset.mem_compl.mpr h2⟩ :=
            e_rest.injective (Subtype.ext heq)
          exact congrArg Subtype.val hsub
      let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective ρ_fun ((Finite.injective_iff_bijective).mp hρ_inj)
      have hdiag_ge : ∑ i : Fin k, ∑ j : Fin k, G0 i j ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ U_m
        · have hsing : ∑ j : Fin k, G0 i j = G0 i (f_m i hi) := by
            rw [Finset.sum_eq_single (f_m i hi)]
            · intro j _ hne
              by_contra hpos
              have hgt : 0 < G0 i j := Nat.pos_of_ne_zero hpos
              exact hne (Finset.card_le_one.mp (hmrow i)
                j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
                (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩))
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsing]
          have hρi : ρ i = f_m i hi := by change ρ_fun i = _; simp [ρ_fun, hi]
          rw [hρi]
          dsimp only [G0, giantOf, heavySkeleton]
          split_ifs <;> omega
        · have hzero : ∑ j : Fin k, G0 i j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)
          rw [hzero]; exact Nat.zero_le _
      have hnotII := hR3.2; unfold isRegionII at hnotII; push Not at hnotII
      have hmov_gt := hnotII ρ
      unfold movedVertices at hmov_gt
      have hle_n := sum_overlapMatrix_perm_le_n σ (fun v => τ₀ (π v)) ρ
      rw [Nat.cast_sub hle_n] at hmov_gt
      have hdiagR : ((∑ i : Fin k, ∑ j : Fin k, G0 i j : ℕ) : ℝ)
          ≤ ((∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρ i) : ℕ) : ℝ) := by exact_mod_cast hdiag_ge
      rw [div_le_iff₀ hn_pos]; linarith only [hmov_gt, hdiagR]
    have hmed_Icc : ∀ i j, medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j = 0 ∨
        medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j ∈ Finset.Icc 3 m₂ := by
      intro i j; dsimp only [medOf]
      by_cases hlt : (heavySkeleton σ (fun v => τ₀ (π v)) i j : ℝ) < (85 / 100 : ℝ) * s
      · simp only [hlt, ↓reduceIte]
        rcases htrich i j with h0 | h3
        · left; exact h0
        · right; exact Finset.mem_Icc.mpr ⟨h3, Nat.le_floor hlt.le⟩
      · simp only [hlt, ↓reduceIte, true_or]
    exact ⟨htrich, hne, hrow, hcol, hadd, hmrow, hmcol, hαG, hmed_Icc⟩
  -- Step 4: Per-skeleton weight bound combining `perm_heavy_skeleton_decomp`, telescoping `g`-inequality,
  -- `regionIII_secant_decoupling`, and `regionIII_residual_half_bound` / `regionIII_residual_large_bound`!
  have hskel_bound : ∀ H ∈ ValidSkel,
      let G := giantOf H
      let Hm := medOf H
      let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
      let h_med : ℕ := ∑ i : Fin k, ∑ j : Fin k, Hm i j
      let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
      (∑ π : Equiv.Perm (Fin n),
          if heavySkeleton σ (fun v => τ₀ (π v)) = H then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ (if r = 0 then
              if 2 * (h_G + h_med) ≤ n then 3 * M_wt Hm
              else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt Hm
            else
              3 * Real.exp (-(ε / 100 : ℝ) * (r : ℝ) * s) * M_wt Hm) := by
    intro H hH G Hm h_G h_med r
    obtain ⟨htrich, _, hrow, hcol, hadd, hmrow, hmcol, hαG, hmed_Icc⟩ := hH_props H hH
    set h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    have hh_eq : h = h_G + h_med := by
      dsimp only [h, h_G, h_med]
      calc ∑ i : Fin k, ∑ j : Fin k, H i j
          = ∑ i : Fin k, ∑ j : Fin k, (G i j + Hm i j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hadd i j
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hh_le_n : h ≤ n := by
      calc h = ∑ i : Fin k, ∑ j : Fin k, H i j := rfl
        _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hrow i
        _ = n := sum_card_colorClassFinset σ
    -- Construct canonical residual colorings `σ', τ' : Fin (n - h) → Fin k`!
    have hsum_a' : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) = n - h := by
      have h1 : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) + ∑ i : Fin k, ∑ j : Fin k, H i j = ∑ i : Fin k, a i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrow i)
      have h2 : ∑ i : Fin k, a i = n := sum_card_colorClassFinset σ
      omega
    have hsum_b' : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) = n - h := by
      have h1 : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) + ∑ j : Fin k, ∑ i : Fin k, H i j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hcol j)
      have h2 : ∑ j : Fin k, b j = n := sum_card_colorClassFinset τ₀
      have h3 : ∑ j : Fin k, ∑ i : Fin k, H i j = h := by rw [Finset.sum_comm]
      omega
    obtain ⟨σ', hσ'⟩ := exists_coloring_of_profile (fun i => a i - ∑ j : Fin k, H i j) hsum_a'
    obtain ⟨τ', hτ'⟩ := exists_coloring_of_profile (fun j => b j - ∑ i : Fin k, H i j) hsum_b'
    -- Apply `perm_heavy_skeleton_decomp`!
    have hdec := perm_heavy_skeleton_decomp σ τ₀ H htrich hrow hcol σ' τ' hσ' hτ'
      (fun c => hypergeomOverlapRatio N M F₁ F₂ c) (fun _ => by unfold hypergeomOverlapRatio; positivity)
    dsimp only at hdec
    -- Bound `log P_exact(H)` via `log_falling_div_pow_ge_neg_g` and `log_falling_div_pow_le_neg_g_err`!
    set P_ex : ℝ := (((n - h).factorial : ℝ) / (n.factorial : ℝ))
      * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ)))
      * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ)))
      * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
    have hPex_pos : 0 < P_ex := by
      dsimp only [P_ex]
      exact mul_pos (mul_pos (mul_pos
        (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hlog_Pex : Real.log P_ex
        ≤ (∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
          - ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))
          - ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))
          + (39 / Real.log (n : ℝ)) * (h : ℝ) := by
      -- Express `P_ex` using `a_i^{r_i}`, `b_j^{c_j}`, `n^h` and apply the two telescoping `g`-inequalities!
      have hPex_rew : P_ex
          = (1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)))
            * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
            * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
            * (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)) := by
        have hpow_a : ∏ i : Fin k, ∏ j : Fin k, (a i : ℝ) ^ (H i j)
            = ∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j) :=
          Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (a i : ℝ))
        have hpow_b : ∏ i : Fin k, ∏ j : Fin k, (b j : ℝ) ^ (H i j)
            = ∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j) := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => H i j) (b j : ℝ))
        have hpow_n : ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j) = (n : ℝ) ^ h := by
          dsimp only [h]
          calc ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j)
              = ∏ i : Fin k, (n : ℝ) ^ (∑ j : Fin k, H i j) :=
                Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (n : ℝ))
            _ = (n : ℝ) ^ (∑ i : Fin k, ∑ j : Fin k, H i j) :=
                Finset.prod_pow_eq_pow_sum Finset.univ (fun i => ∑ j : Fin k, H i j) (n : ℝ)
        have hprod4 : ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)
            = ((∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) * (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) / (n : ℝ) ^ h)
                * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
          simp_rw [div_pow, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          rw [hpow_a, hpow_b, hpow_n]; simp only [Finset.prod_const_one]; ring
        have hprod2 : ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))
            = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - ∑ j : Fin k, H i j).factorial : ℝ))
                / (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        have hprod3 : ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))
            = (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - ∑ i : Fin k, H i j).factorial : ℝ))
                / (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        rw [hprod2, hprod3, hprod4]
        have hpa : (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)
        have hpb : (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)
        have hpn : (n : ℝ) ^ h ≠ 0 := ne_of_gt (pow_pos hn_pos h)
        have hnf : (n.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have hnhf : ((n - h).factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        dsimp only [P_ex]; field_simp [hpa, hpb, hpn, hnf, hnhf]
      have hp1_pos : (0 : ℝ) < 1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)) :=
        one_div_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hn_pos h)))
      have hp2_pos : (0 : ℝ) < ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)) :=
        Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _))
      have hp3_pos : (0 : ℝ) < ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)) :=
        Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _))
      have hp4_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ) :=
        Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
          div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [hPex_rew,
          Real.log_mul (ne_of_gt (mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos)) (ne_of_gt hp4_pos),
          Real.log_mul (ne_of_gt (mul_pos hp1_pos hp2_pos)) (ne_of_gt hp3_pos),
          Real.log_mul (ne_of_gt hp1_pos) (ne_of_gt hp2_pos),
          one_div, Real.log_inv]
      have hlog_p2 : Real.log (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          = ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))) :=
        Real.log_prod fun i _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)))
      have hlog_p3 : Real.log (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          = ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))) :=
        Real.log_prod fun j _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)))
      have hlog_p4 : Real.log (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ))
          = ∑ i : Fin k, ∑ j : Fin k, ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)) := by
        rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod fun j _ => ne_of_gt (div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.log_div (ne_of_gt (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))), Real.log_pow]
      rw [hlog_p2, hlog_p3, hlog_p4]
      have hden_ge := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ n) hh_le_n
      have herr_coef : ∀ x : ℕ, (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ (n : ℝ) →
          4 * Real.log (Real.exp 1 * (x : ℝ)) / (x : ℝ) ≤ 19 / Real.log (n : ℝ) := fun x hx_lo hx_hi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith only [hx_lo, hs_pos]
        have hlogx : Real.log (Real.exp 1 * (x : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hx_pos), Real.log_exp]
          have := Real.log_le_log hx_pos hx_hi; linarith only [this, hlogn10]
        rw [div_le_div_iff₀ hx_pos (by linarith only [hlogn10])]
        have hx_ge : (45 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (x : ℝ) := by nlinarith only [hx_lo, hs_lo]
        nlinarith only [hlogx, hx_ge, hlogn10]
      have hsum_row : ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          ≤ -(∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))) + (19 / Real.log (n : ℝ)) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => log_falling_div_pow_le_neg_g_err (ha_pos i) (hrow i)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ)
            ≤ (19 / Real.log (n : ℝ)) * (h : ℝ) := by
          have ha_err : ∀ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) ≤ 19 / Real.log (n : ℝ) := fun i =>
            herr_coef (a i) (by linarith only [(abs_le.mp (hσ_tame i)).1, htcap_s])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq (sum_card_colorClassFinset σ)))
          calc
            _ ≤ ∑ i : Fin k, (19 / Real.log (n : ℝ)) * ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_err i) (Nat.cast_nonneg _)
            _ = (19 / Real.log (n : ℝ)) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; push_cast; rfl
        linarith only [h1, h2]
      have hsum_col : ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          ≤ -(∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))) + (19 / Real.log (n : ℝ)) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => log_falling_div_pow_le_neg_g_err (hb_pos j) (hcol j)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ)
            ≤ (19 / Real.log (n : ℝ)) * (h : ℝ) := by
          have hb_err : ∀ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) ≤ 19 / Real.log (n : ℝ) := fun j =>
            herr_coef (b j) (by linarith only [(abs_le.mp (hτ_tame j)).1, htcap_s])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (sum_card_colorClassFinset τ₀)))
          calc
            _ ≤ ∑ j : Fin k, (19 / Real.log (n : ℝ)) * ((∑ i : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb_err j) (Nat.cast_nonneg _)
            _ = (19 / Real.log (n : ℝ)) * (h : ℝ) := by
                  rw [← Finset.mul_sum]; congr 1; dsimp only [h]; rw [Finset.sum_comm]; push_cast; rfl
        linarith only [h1, h2]
      have h38 : (19 / Real.log (n : ℝ)) * (h : ℝ) + (19 / Real.log (n : ℝ)) * (h : ℝ) ≤ (39 / Real.log (n : ℝ)) * (h : ℝ) := by
        have : 0 ≤ (1 / Real.log (n : ℝ)) * (h : ℝ) := by positivity
        linarith only [this, show (39 / Real.log (n : ℝ)) * (h : ℝ) = 39 * ((1 / Real.log (n : ℝ)) * (h : ℝ)) by ring,
          show (19 / Real.log (n : ℝ)) * (h : ℝ) = 19 * ((1 / Real.log (n : ℝ)) * (h : ℝ)) by ring]
      linarith only [hden_ge, hsum_row, hsum_col, h38]
    -- Apply `regionIII_secant_decoupling`!
    have hsec := regionIII_secant_decoupling (by omega : 1 ≤ n) a b G Hm ha_pos hb_pos
      (fun i => by have := hrow i; exact le_of_eq_of_le (Finset.sum_congr rfl fun j _ => (hadd i j).symm) this)
      (fun j => by have := hcol j; exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => (hadd i j).symm) this)
      hmrow hmcol (by rw [show ∑ i, ∑ j, (G i j + Hm i j) = h from by dsimp only [h]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hadd i j).symm]; exact hh_le_n)
      hαG
    dsimp only at hsec
    -- Rewrite `log (M_wt Hm)` cleanly!
    have hMwt_pos : 0 < M_wt Hm := by
      dsimp only [M_wt]; refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs; exact one_pos
      dsimp only [w_cell]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _))
    have hlog_Mwt : Real.log (M_wt Hm)
        = 4 * (h_med : ℝ)
          + ∑ i : Fin k, ∑ j : Fin k,
              if 0 < Hm i j then
                (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                  - Real.log ((Hm i j).factorial : ℝ)
                  + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
              else 0 := by
      dsimp only [M_wt]
      rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => by
            split_ifs; exact one_pos
            dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
      have hterm : ∀ i : Fin k, Real.log (∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp (4 * (Hm i j : ℝ)) * w_cell i j (Hm i j))
          = ∑ j : Fin k, (4 * (Hm i j : ℝ) + if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ) else 0) := fun i => by
        rw [Real.log_prod fun j _ => ne_of_gt (by
              split_ifs; exact one_pos
              dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : Hm i j = 0
        · simp only [h0, ↓reduceIte]; simp
        · have hpos : 0 < Hm i j := Nat.pos_of_ne_zero h0
          simp only [h0, hpos, ↓reduceIte]; dsimp only [w_cell]
          have hμ_ij : (0 : ℝ) < (a i : ℝ) * (b j : ℝ) / (n : ℝ) :=
            div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos
          have hpow_pos : (0 : ℝ) < ((a i : ℝ) * (b j : ℝ) / (n : ℝ) * Real.exp ε_tot) ^ (Hm i j) :=
            pow_pos (mul_pos hμ_ij (Real.exp_pos _)) _
          have hfac_p : (0 : ℝ) < ((Hm i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (mul_pos (div_pos hpow_pos hfac_p) (Real.exp_pos _))),
              Real.log_exp,
              Real.log_mul (ne_of_gt (div_pos hpow_pos hfac_p)) (ne_of_gt (Real.exp_pos _)),
              Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hfac_p),
              Real.log_pow, Real.log_mul (ne_of_gt hμ_ij) (ne_of_gt (Real.exp_pos _)),
              Real.log_exp, Real.log_exp]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; dsimp only [h_med]; push_cast; rfl
    -- Split the `H`-sum into `G`-sum + `Hm`-sum (since `G` and `Hm` have disjoint supports)!
    have hsplit_cell :
        (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
              + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)))
        = (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
            else 0)
          + (∑ i : Fin k, ∑ j : Fin k,
            if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G, Hm, giantOf, medOf]
      by_cases h0 : H i j = 0
      · have h0lt : ¬((85 / 100 : ℝ) * s ≤ (0 : ℝ)) := by linarith only [hs_pos]
        have h0lt' : (0 : ℝ) < (85 / 100 : ℝ) * s := by linarith only [hs_pos]
        have hch0 : (0 : ℕ).choose 2 = 0 := by decide
        simp only [h0, hch0, Nat.cast_zero, h0lt, h0lt', lt_irrefl, ↓reduceIte, zero_mul, Nat.factorial_zero,
          Nat.cast_one, Real.log_one, sub_zero, mul_zero, add_zero]
      · have hpos : 0 < H i j := Nat.pos_of_ne_zero h0
        by_cases hge : (85 / 100 : ℝ) * s ≤ (H i j : ℝ)
        · simp only [hge, not_lt.mpr hge, hpos, lt_irrefl 0, ↓reduceIte, add_zero]
        · simp only [hge, not_le.mp hge, hpos, lt_irrefl 0, ↓reduceIte, zero_add]
    -- Apply `regionIII_giant_weight_le` to `G`!
    have hG_giants : ∀ i j : Fin k, 0 < G i j → (85 / 100 : ℝ) * s ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j := by
      intro i j hpos; dsimp only [G, giantOf] at hpos ⊢
      split_ifs at hpos with hge
      · simp only [hge, ↓reduceIte]
        exact ⟨trivial, le_trans (Finset.single_le_sum (f := fun j => H i j) (fun j _ => Nat.zero_le (H i j)) (Finset.mem_univ j)) (hrow i),
          le_trans (Finset.single_le_sum (f := fun i => H i j) (fun i _ => Nat.zero_le (H i j)) (Finset.mem_univ i)) (hcol j)⟩
      · omega
    have hWG := regionIII_giant_weight_le hε0 hε2 hn hk hkn hqM_pos htcap_nn (by positivity)
      hk_rpow hlogn_ε hqs_lo hqs_hi hqM_logk hqtcap_gap htcap_sq_lo htcap_sq_hi htcap_s hs_lo le_rfl
      a b hσ_tame hτ_tame hσ_l2 G hmrow hG_giants hαG
    dsimp only at hWG
    -- Combine `hlog_Pex` + `hsec` + `hsplit_cell` + `hlog_Mwt` + `hWG`!
    set logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    have hmaster_log :
        Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          ≤ logWG + Real.log (M_wt Hm) - (1613 / 1000 : ℝ) * (h_med : ℝ) := by
      have htot_sum : (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + q_M * (skeletonBadEdges H : ℝ) + ε_tot * (h : ℝ)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
                + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)) := by
        dsimp only [skeletonBadEdges, h]; push_cast
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hrow_eq : ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (a i : ℝ))
          = ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by
          have hs : ∑ j : Fin k, (G i j + Hm i j) = ∑ j : Fin k, H i j := Finset.sum_congr rfl fun j _ => (hadd i j).symm
          rw [hs]
      have hcol_eq : ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (b j : ℝ))
          = ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by
          have hs : ∑ i : Fin k, (G i j + Hm i j) = ∑ i : Fin k, H i j := Finset.sum_congr rfl fun i _ => (hadd i j).symm
          rw [hs]
      rw [hrow_eq, hcol_eq, ← hh_eq] at hsec
      have hG_comb :
          (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                  + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              else 0)
            - (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
              else 0)
            = logWG - (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) := by
        dsimp only [logWG]
        have hsub : ∀ f₁ f₂ : Fin k → Fin k → ℝ,
            (∑ i : Fin k, ∑ j : Fin k, f₁ i j) - (∑ i : Fin k, ∑ j : Fin k, f₂ i j)
              = ∑ i : Fin k, ∑ j : Fin k, (f₁ i j - f₂ i j) := fun f₁ f₂ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
        rw [hsub]; symm; rw [add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have h39_1 : (39 / Real.log (n : ℝ)) * (h : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) = ε_tot * (h : ℝ) := by
        dsimp only [ε_tot]; ring
      linarith only [hlog_Pex, hsec, htot_sum, hsplit_cell, hlog_Mwt, hG_comb, h39_1]
    -- Now dispatch `2 * h ≤ n` vs `2 * h > n`!
    by_cases hhalf : 2 * h ≤ n
    · have hres := regionIII_residual_half_bound hn (by omega) hM1 hM_lt hs_max hhalf htcap_nn
        (by
          have ha0 : (a ⟨0, by omega⟩ : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ_max ⟨0, by omega⟩
          have ha_lo : (9 / 10 : ℝ) * s ≤ (a ⟨0, by omega⟩ : ℝ) := by linarith only [(abs_le.mp (hσ_tame ⟨0, by omega⟩)).1, htcap_s]
          linarith only [htcap_s, ha_lo, ha0])
        hs_rpow (by linarith only [hlogn10]) hn04 hlog_rpow hpM_2 hpM_s2 σ τ₀ hσ_tame hτ_tame hσ_max hτ_max
        H rfl hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
          ≤ 3 * Real.exp (logWG + Real.log (M_wt Hm)) := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      rw [Real.exp_add, Real.exp_log hMwt_pos]
      split_ifs with hr0 h2h
      · have hlogWG_0 : logWG ≤ 0 := by
          have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp1 : Real.exp logWG ≤ 1 := by simpa using Real.exp_le_exp.mpr hlogWG_0
        nlinarith only [hexp1, hMwt_pos]
      · omega
      · have hexp := Real.exp_le_exp.mpr hWG.1
        have hmul := mul_le_mul_of_nonneg_right hexp hMwt_pos.le
        nlinarith only [hmul]
    · -- Branch `2 * h > n`: apply `regionIII_residual_large_bound`!
      push Not at hhalf
      have hres := regionIII_residual_large_bound hn hM_lt hs_max hh_le_n hs_rpow (by linarith only [hlogn10])
        hn04 hpM_2 σ τ₀ hσ_max hτ_max H rfl hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
            + (2 / Real.log (n : ℝ)) * (n : ℝ)))
          ≤ 3 * Real.exp (logWG + (2 / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
              + (2 / Real.log (n : ℝ)) * (n : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
              + (2 / Real.log (n : ℝ)) * (n : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (2 / Real.log (n : ℝ)) * (n : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (2 / Real.log (n : ℝ)) * (n : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        rw [heq1]
        have heq2 : 3 * Real.exp (logWG + (2 / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm
            = 3 * Real.exp (logWG + Real.log (M_wt Hm) - (1613 / 1000 : ℝ) * (h_med : ℝ) + (2 / Real.log (n : ℝ)) * (n : ℝ)) := by
          conv_lhs => rhs; rw [← Real.exp_log hMwt_pos]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      have h2logn : 2 / Real.log (n : ℝ) ≤ 1 / 1000 := by
        rw [div_le_iff₀ (by linarith only [hlogn10])]; linarith only [hlogn10]
      split_ifs with hr0 h2h
      · omega
      · -- `r = 0`, `2 * h > n`, so `h_G = 0`, `h_med = h > n / 2`, crushing `(2 / log n) * n` to `-0.7 * n`!
        have hhG0 : h_G = 0 := by
          have hE0 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)) = ∅ :=
            Finset.card_eq_zero.mp hr0
          dsimp only [h_G]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_contra hne
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hE0] at hmem; exact Finset.notMem_empty _ hmem
        have hhmed_half : (n : ℝ) / 2 ≤ (h_med : ℝ) := by
          have hnat : n ≤ 2 * h_med := by omega
          have hR : (n : ℝ) ≤ 2 * (h_med : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hlogWG0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp_le : Real.exp (logWG + (2 / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogWG0, h2logn, hhmed_half, hn_pos])
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
        exact hmul
      · -- `r ≥ 1`, `2 * h > n`: split on `h_med ≥ (1 / 100) * n` vs `h_med < (1 / 100) * n`!
        have hexp_le : Real.exp (logWG + (2 / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(ε / 100 : ℝ) * (r : ℝ) * s) := by
          refine Real.exp_le_exp.mpr ?_
          by_cases hmed_big : (1 / 100 : ℝ) * (n : ℝ) ≤ (h_med : ℝ)
          · have hcrush : (2 / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ) ≤ 0 := by
              nlinarith only [h2logn, hmed_big, hn_pos]
            linarith only [hWG.1, hcrush]
          · push Not at hmed_big
            have hhG_49 : (49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) := by
              have hR : (n : ℝ) < 2 * ((h_G : ℝ) + (h_med : ℝ)) := by exact_mod_cast (by omega : n < 2 * (h_G + h_med))
              linarith only [hR, hmed_big]
            have hWG_n := hWG.2 hhG_49
            have hrs_le_n : (r : ℝ) * s ≤ (n : ℝ) := by
              have hr_le_k : r ≤ k := by
                set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
                have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
                  have h2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
                  exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1)
                    p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                    p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
                calc r = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
                  _ = k := Fintype.card_fin k
              have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
              have h1 : (r : ℝ) * s ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_k) hs_pos.le
              linarith only [h1, hks]
            have hεrs_le : (ε / 100 : ℝ) * (r : ℝ) * s ≤ (2 / 100 : ℝ) * (n : ℝ) := by
              have hrs_nn : 0 ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
              nlinarith only [hrs_le_n, hε2, hrs_nn]
            nlinarith only [hWG_n, h2logn, hεrs_le, hn_pos, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
  -- Step 5: Bound the medium-cell generating sum `∑ Hm ∈ AllMed, M_wt Hm ≤ exp (2 n^{-1/4}) ≤ 2`!
  let MedVal : Finset ℕ := insert 0 (Finset.Icc 3 m₂)
  let AllMed : Finset (Fin k → Fin k → ℕ) :=
    Fintype.piFinset fun _i => Fintype.piFinset fun _j => MedVal
  have hMed_prod : ∑ Hm ∈ AllMed, M_wt Hm
      = ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
    dsimp only [AllMed, M_wt]
    symm
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)
          = ∏ i : Fin k, ∏ j : Fin k, ∑ m ∈ MedVal,
              (if m = 0 then (1 : ℝ) else Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            dsimp only [MedVal]
            rw [Finset.sum_insert (by simp)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm3 := (Finset.mem_Icc.mp hm).1
            simp only [show m ≠ 0 by omega, ↓reduceIte]
      _ = ∏ i : Fin k, ∑ row ∈ Fintype.piFinset (fun _j : Fin k => MedVal),
            ∏ j : Fin k, (if row j = 0 then (1 : ℝ) else Real.exp (4 * (row j : ℝ)) * w_cell i j (row j)) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = ∑ Hm ∈ Fintype.piFinset (fun _i : Fin k => Fintype.piFinset (fun _j : Fin k => MedVal)),
            ∏ i : Fin k, ∏ j : Fin k, (if Hm i j = 0 then (1 : ℝ) else Real.exp (4 * (Hm i j : ℝ)) * w_cell i j (Hm i j)) :=
            prod_sum_eq_sum_piFinset _ _
  have hmed_sum_le := regionIII_medium_sum_le hn hk hkn hs_max hqM_pos (by dsimp only [ε_tot]; positivity) hεtot_le
    hk_rpow hs_rpow hsmax_le hqs_ub hlogn10 hn001 hs_ge1000 a b hσ_max hτ_max
  dsimp only at hmed_sum_le
  have hAllMed_le : ∑ Hm ∈ AllMed, M_wt Hm ≤ Real.exp (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [hMed_prod]
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)
          ≤ ∏ i : Fin k, ∏ j : Fin k, Real.exp (∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => ?_) (fun i _ => ?_)
            · refine add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => ?_)
              dsimp only [w_cell]; positivity
            · refine Finset.prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
                fun j _ => by linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)]
      _ = Real.exp (∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
            simp_rw [← Real.exp_sum]
      _ ≤ Real.exp (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := Real.exp_le_exp.mpr hmed_sum_le
  have hn14_sm : 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    have hge : (20 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) hge]
  have hAllMed_le2 : ∑ Hm ∈ AllMed, M_wt Hm ≤ 2 := by
    refine le_trans hAllMed_le ?_
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hq, hn14_sm, hu_nn]
  have hAllMed_ne0 : ∑ Hm ∈ AllMed.erase 0, M_wt Hm ≤ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h0_mem : (0 : Fin k → Fin k → ℕ) ∈ AllMed := by
      refine Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_insert_self 0 _
    have hM0 : M_wt 0 = 1 := by dsimp only [M_wt]; simp
    have hsum_eq : ∑ Hm ∈ AllMed, M_wt Hm = M_wt 0 + ∑ Hm ∈ AllMed.erase 0, M_wt Hm :=
      (Finset.add_sum_erase AllMed M_wt h0_mem).symm
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hAllMed_le, hsum_eq, hM0, hq, hn14_sm, hu_nn]
  -- Step 6: Split `ValidSkel` into `S1A` (`r = 0, 2h ≤ n`), `S1B` (`r = 0, 2h > n`), and `S2` (`r ≥ 1`), and sum `hskel_bound`!
  refine le_trans (Finset.sum_le_sum hskel_bound) ?_
  let isR0 : (Fin k → Fin k → ℕ) → Prop :=
    fun H => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card = 0
  let isHalf : (Fin k → Fin k → ℕ) → Prop :=
    fun H => 2 * ((∑ i, ∑ j, giantOf H i j) + (∑ i, ∑ j, medOf H i j)) ≤ n
  rw [← Finset.sum_filter_add_sum_filter_not ValidSkel isR0]
  have hS1_split :
      ∑ H ∈ ValidSkel.filter isR0,
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      = (∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H))
        + (∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
            3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (ValidSkel.filter isR0) isHalf]
    congr 1
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
      simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
      simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
  -- Case 1A (`r = 0, 2h ≤ n`): `medOf` is injective on `ValidSkel.filter isR0` and lands in `AllMed.erase 0`!
  have hmed_inj_r0 : Set.InjOn medOf ((ValidSkel.filter isR0 : Finset _) : Set _) := by
    intro H₁ h₁ H₂ h₂ heq
    have h1V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
    have h2V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
    have hr1 : isR0 H₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hr2 : isR0 H₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have hG0 : ∀ H, isR0 H → ∀ i j, giantOf H i j = 0 := fun H hr i j => by
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [Finset.card_eq_zero.mp hr] at hmem; exact Finset.notMem_empty _ hmem
    funext i j
    rw [(hH_props H₁ h1V).2.2.2.2.1 i j, (hH_props H₂ h2V).2.2.2.2.1 i j,
        hG0 H₁ hr1 i j, hG0 H₂ hr2 i j, zero_add, zero_add]
    exact congrFun (congrFun heq i) j
  have hmed_in_AllMed : ∀ H ∈ ValidSkel, medOf H ∈ AllMed := fun H hH =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => by
      rcases (hH_props H hH).2.2.2.2.2.2.2.2 i j with h0 | hI
      · exact h0 ▸ Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem hI
  have hCase1A : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H)
      ≤ 12 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter isHalf).image medOf ⊆ AllMed.erase 0 := by
      intro Hm hHm
      rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      have hHV := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      have hr0 : isR0 H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      refine Finset.mem_erase.mpr ⟨?_, hmed_in_AllMed H hHV⟩
      intro hzero
      rcases (hH_props H hHV).2.1 with ⟨i, j, hij⟩
      have hG0 : giantOf H i j = 0 := by
        by_contra hne
        have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [Finset.card_eq_zero.mp hr0] at hmem; exact Finset.notMem_empty _ hmem
      have hadd := (hH_props H hHV).2.2.2.2.1 i j
      have hm0 : medOf H i j = 0 := congrFun (congrFun hzero i) j
      omega
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, M_wt (medOf H)
        ≤ ∑ Hm ∈ AllMed.erase 0, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
          split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    linarith only [hsum_le, hAllMed_ne0]
  have hCase1B : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
        3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
      ≤ 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter (fun H => ¬ isHalf H)).image medOf ⊆ AllMed := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      exact hmed_in_AllMed H (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), M_wt (medOf H)
        ≤ ∑ Hm ∈ AllMed, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
          split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le hAllMed_le2) (show 0 ≤ 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) by positivity)
    linarith only [hmul]
  -- Case 2 (`r ≥ 1`): group by `r = |supp(giantOf H)| ∈ Icc 1 k`, count giant skeletons `≤ (k^2 * (s_max + 1))^r`!
  have hCase2 :
      ∑ H ∈ ValidSkel.filter (fun H => ¬ isR0 H),
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    let S2 := ValidSkel.filter (fun H => ¬ isR0 H)
    have hrew : ∑ H ∈ S2,
          (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
            else 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
        = ∑ H ∈ S2,
            3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
      Finset.sum_congr rfl fun H hH => by simp only [(Finset.mem_filter.mp hH).2, ↓reduceIte]
    rw [hrew]
    -- Fiber over `(giantOf H, medOf H)`: `H ↦ (giantOf H, medOf H)` is INJECTIVE on `ValidSkel`!
    let ValidGiants := S2.image giantOf
    have hpair_inj : Set.InjOn (fun H => (giantOf H, medOf H)) (S2 : Set _) := by
      intro H₁ h₁ H₂ h₂ heq
      funext i j
      rw [(hH_props H₁ (Finset.mem_filter.mp h₁).1).2.2.2.2.1 i j,
          (hH_props H₂ (Finset.mem_filter.mp h₂).1).2.2.2.2.1 i j]
      have hG := congrFun (congrFun (congrArg Prod.fst heq) i) j
      have hM := congrFun (congrFun (congrArg Prod.snd heq) i) j
      dsimp only at hG hM
      rw [hG, hM]
    have hsum_prod :
        ∑ H ∈ S2, 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H)
        ≤ (∑ G ∈ ValidGiants, 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card : ℝ) * s))
            * (∑ Hm ∈ AllMed, M_wt Hm) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsub : S2.image (fun H => (giantOf H, medOf H)) ⊆ ValidGiants ×ˢ AllMed := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨H, hH, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨H, hH, rfl⟩,
          hmed_in_AllMed H (Finset.mem_filter.mp hH).1⟩
      have himg : ∑ q ∈ S2.image (fun H => (giantOf H, medOf H)),
          3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < q.1 p.1 p.2)).card : ℝ) * s) * M_wt q.2
          = ∑ H ∈ S2, 3 * Real.exp (-(ε / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
        Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hpair_inj h₁ h₂ heq)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_
      refine mul_nonneg (by positivity) ?_
      dsimp only [M_wt]
      refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact zero_le_one
      · dsimp only [w_cell]; positivity
    refine le_trans hsum_prod ?_
    -- Fiber `ValidGiants` by `r := |supp G| ∈ Icc 1 k`!
    let rOf : (Fin k → Fin k → ℕ) → ℕ := fun G => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    have hr_in : ∀ G ∈ ValidGiants, rOf G ∈ Finset.Icc 1 k := by
      intro G hG; rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
      have hr_ne0 : rOf (giantOf H) ≠ 0 := (Finset.mem_filter.mp hH).2
      have hmrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.2.2.2.1
      have hr_le_k : rOf (giantOf H) ≤ k := by
        set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < giantOf H p.1 p.2)
        have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 : 0 < giantOf H p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1)
            p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        calc rOf (giantOf H) = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
          _ = k := Fintype.card_fin k
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne0, hr_le_k⟩
    -- Count `(ValidGiants.filter (rOf · = r)).card ≤ (k^2 * (s_max + 1))^r`!
    have hcard_Gr : ∀ r ∈ Finset.Icc 1 k,
        ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) ≤ ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r := by
      intro r _
      let Supp : (Fin k → Fin k → ℕ) → Finset (Fin k × Fin k) :=
        fun G => Finset.univ.filter (fun p => 0 < G p.1 p.2)
      have hS_maps : ∀ G ∈ ValidGiants.filter (fun G => rOf G = r),
          Supp G ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r := fun G hG =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hG).2⟩
      have hfib_S : ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r,
          ((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)).card ≤ (s_max + 1) ^ r := by
        intro S hS
        have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        let toFun : (Fin k → Fin k → ℕ) → ({p // p ∈ S} → Fin (s_max + 1)) := fun G p =>
          ⟨min (G p.1.1 p.1.2) s_max, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have hinj : Set.InjOn toFun (((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)) : Set _) := by
          intro G₁ h₁ G₂ h₂ heq
          have hS1 : Supp G₁ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          have hS2 : Supp G₂ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
          have hle_smax : ∀ G ∈ ValidGiants, ∀ i j, G i j ≤ s_max := fun G hG i j => by
            rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
            have hrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.1 i
            have h1 : giantOf H i j ≤ H i j := by dsimp only [giantOf]; split_ifs <;> omega
            exact le_trans h1 (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans hrow (hσ_max i)))
          have hG1V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
          have hG2V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
          funext i j
          by_cases hp : (i, j) ∈ S
          · have hval := congrArg Fin.val (congrFun heq ⟨(i, j), hp⟩)
            dsimp only [toFun] at hval
            rwa [Nat.min_eq_left (hle_smax G₁ hG1V i j), Nat.min_eq_left (hle_smax G₂ hG2V i j)] at hval
          · have h01 : G₁ i j = 0 := by
              by_contra hne; apply hp; rw [← hS1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            have h02 : G₂ i j = 0 := by
              by_contra hne; apply hp; rw [← hS2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            rw [h01, h02]
        have hcard_le := Finset.card_le_card_of_injOn toFun (fun _ _ => Finset.mem_univ _) hinj
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard] at hcard_le
        exact hcard_le
      have htot_nat : (ValidGiants.filter (fun G => rOf G = r)).card ≤ (k * k).choose r * (s_max + 1) ^ r := by
        rw [Finset.card_eq_sum_card_fiberwise hS_maps]
        calc
          _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r, (s_max + 1) ^ r :=
                Finset.sum_le_sum hfib_S
          _ = ((Finset.univ : Finset (Fin k × Fin k)).powersetCard r).card * (s_max + 1) ^ r := by simp
          _ = (k * k).choose r * (s_max + 1) ^ r := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hchoose_le : ((k * k).choose r : ℝ) ≤ ((k : ℝ) ^ 2) ^ r := by
        have h1 : ((k * k).choose r : ℝ) ≤ ((k * k : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := choose_le_pow_div_factorial (k * k) r
        have h2 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have h3 := le_trans h1 (div_le_self (by positivity) h2)
        have hrw : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
        rwa [hrw] at h3
      have htotR : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ)
          ≤ ((k * k).choose r : ℝ) * ((s_max : ℝ) + 1) ^ r := by exact_mod_cast htot_nat
      refine le_trans htotR ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    -- Bound the base `(k^2 * (s_max + 1)) * exp (-(ε / 100) * s) ≤ n^{-10}`!
    have hbase_tiny : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(ε / 100 : ℝ) * s) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      have hks_le : (k : ℝ) ^ 2 * ((s_max : ℝ) + 1) ≤ (n : ℝ) ^ (4 : ℝ) := by
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hs_n : (s_max : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          have hs1 : (s_max : ℝ) ≤ (n : ℝ) := le_trans hs_rpow (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (16 / 100 : ℝ) ≤ 1)) (by rw [Real.rpow_one]))
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hs1, hnR]
        have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [h4]; exact mul_le_mul (pow_le_pow_left₀ hk_pos.le hk_n 2) hs_n (by positivity) (by positivity)
      have h1 : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(ε / 100 : ℝ) * s)
          ≤ Real.exp (4 * Real.log (n : ℝ) - (ε / 100 : ℝ) * s) := by
        have hrew : (n : ℝ) ^ (4 : ℝ) * Real.exp (-(ε / 100 : ℝ) * s) = Real.exp (4 * Real.log (n : ℝ) - (ε / 100 : ℝ) * s) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
        rw [← hrew]; exact mul_le_mul_of_nonneg_right hks_le (Real.exp_pos _).le
      refine le_trans h1 ?_
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hεs : 14 * Real.log (n : ℝ) ≤ (ε / 100 : ℝ) * s := by
        have h1' : 2800 / ε ≤ Real.log (n : ℝ) := by
          have ha : 2800 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
          exact le_trans ha hlogn_e2
        have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ ε / 200 * Real.log (n : ℝ) by positivity)
        have hrew : ε / 200 * Real.log (n : ℝ) * (2800 / ε) = 14 * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hε0]; ring
        have h3' := mul_le_mul_of_nonneg_left hs_lo (show 0 ≤ ε / 100 by positivity)
        linarith only [h2', hrew, h3', show (ε / 100) * ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)
            = ε / 200 * Real.log (n : ℝ) * Real.log (n : ℝ) by ring]
      linarith only [hεs]
    -- Sum over `r ∈ Icc 1 k`:
    have hGsum : ∑ G ∈ ValidGiants, 3 * Real.exp (-(ε / 100 : ℝ) * (rOf G : ℝ) * s)
        ≤ 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hr_in]
      calc
        ∑ r ∈ Finset.Icc 1 k, ∑ G ∈ ValidGiants.filter (fun G => rOf G = r),
            3 * Real.exp (-(ε / 100 : ℝ) * (rOf G : ℝ) * s)
            ≤ ∑ r ∈ Finset.Icc 1 k, 3 * (n : ℝ) ^ (-(10 : ℝ)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hconst : ∑ G ∈ ValidGiants.filter (fun G => rOf G = r),
                    3 * Real.exp (-(ε / 100 : ℝ) * (rOf G : ℝ) * s)
                  = ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * (3 * Real.exp (-(ε / 100 : ℝ) * (r : ℝ) * s)) := by
                rw [Finset.sum_congr rfl fun G hG => by rw [(Finset.mem_filter.mp hG).2],
                    Finset.sum_const, nsmul_eq_mul]
              rw [hconst]
              have hpow : (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r) * Real.exp (-(ε / 100 : ℝ) * (r : ℝ) * s)
                  = (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(ε / 100 : ℝ) * s)) ^ r := by
                conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul]
                congr 2; ring
              have hle1 : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * Real.exp (-(ε / 100 : ℝ) * (r : ℝ) * s)
                  ≤ ((n : ℝ) ^ (-(10 : ℝ))) ^ r := by
                refine le_trans (mul_le_mul_of_nonneg_right (hcard_Gr r hr) (Real.exp_pos _).le) ?_
                rw [hpow]; exact pow_le_pow_left₀ (by positivity) hbase_tiny r
              have hpow_le : ((n : ℝ) ^ (-(10 : ℝ))) ^ r ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
                have hle_one : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by
                  rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
                  exact (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr (Real.one_le_rpow hn_ge1 (by norm_num))
                exact pow_le_of_le_one (by positivity) hle_one (by omega)
              nlinarith only [hle1, hpow_le]
        _ = ((Finset.Icc 1 k).card : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by simp
        _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
              rw [hc]; exact_mod_cast hkn
        _ = 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
              have h9 : (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ)) := by
                conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; norm_num
              linarith only [h9, show (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) = 3 * ((n : ℝ) * (n : ℝ) ^ (-(10 : ℝ))) by ring]
    have hfin := mul_le_mul hGsum hAllMed_le2 (Finset.sum_nonneg fun _ _ => by
      dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity) (by positivity)
    have h6_le : 6 * (n : ℝ) ^ (-(9 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(9 : ℝ)) = (n : ℝ) ^ (-(35 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(35 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hfin, h6_le]
  -- Step 7: Combine Case 1A (`≤ 12 n^{-1/4}`), Case 1B (`≤ 6 exp(-0.7 n)`), and Case 2 (`≤ n^{-1/4}`) → `≤ n^{-1/20}`!
  have h1B_tiny : 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hexp_le : 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
      have h6e : (6 : ℝ) ≤ Real.exp 2 := by
        have h2 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h2, hsq]
      refine le_trans (mul_le_mul_of_nonneg_right h6e (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hlogn_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hlogn_n, hnR]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(1 / 4 : ℝ))]
    exact hexp_le
  have h14_to_20 : 14 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 14 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))]
  rw [hS1_split]
  linarith only [hCase1A, hCase1B, hCase2, h1B_tiny, h14_to_20]

set_option maxHeartbeats 600000 in
/-- **Unconditional Engine 2 Region-III Asymptotic Closure (`R_III ≤ n^{-1/20}`):**
Uniformly across the entire typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `ε ∈ (0, 2)` and EVERY `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, the Region III
second-moment contribution of `tameColorings n (K + 1) t_cap L2_cap` satisfies `R_III ≤ n^{-1/20}`! -/
theorem regionIII_asymptotic_engine2 {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let M_lo := M_minus n (p n) (ω n)
      let K := K_gnm n M_lo (1 / ω n)
      let k := K + 1
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
        let q_M : ℝ := -Real.log (1 - p_M)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionIII 3 (1 / 4 : ℝ))
          ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine2_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hlog2_rpow] with n hth hlogn_ε hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_rpow, hpM_ε, hk_rpow, hqs_close, hqtcap_gap, htcap_s,
    hs_tcap_rpow, hEpos, _, hEtame_ge⟩ := hspec
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ε
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn10]
    exact le_trans h1 (le_trans hlog2_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set s_max : ℕ := Nat.floor (s + t_cap)
  set A := tameColorings n k t_cap L2_cap
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hk_le_n)
  have hpM_2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_ε (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
  have hN_pos_nat : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hpM_pos : 0 < p_M := div_pos (by positivity) (by exact_mod_cast hN_pos_nat)
  have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 := le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10)
  have hqM_pos : 0 < q_M := by
    dsimp only [q_M]
    have h1 : 0 < 1 - p_M := by linarith only [hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 < 1 by norm_num]
    linarith only [Real.log_neg h1 (by linarith only [hpM_pos])]
  -- Deduce sharp upper bound `q_M * s / 2 - log k ≤ 2 / log n` in 5 lines from `Z_all_gnm_le_jensen` + `hEtame_ge`!
  have hqs_hi_sharp : q_M * s / 2 - Real.log (k : ℝ) ≤ 2 / Real.log (n : ℝ) := by
    have hZ_ge1 : 1 ≤ Z_all_gnm n M k := by
      have h1 : 1 ≤ Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by linarith only [hlogk_ge, hlogn10]))
      have h2 : gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n M k := by
        rw [Z_all_gnm_eq_div_factorial]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        unfold gnmExp
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
        rw [card_coloring_eq_sum_proper]
        unfold tameColoringCount coloringSubsetCount
        rw [← Finset.sum_boole]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
      exact le_trans h1 (le_trans hEtame_ge h2)
    have hZ_le := Z_all_gnm_le_jensen (n := n) (m := M) (k := k) (by omega) hN_pos_nat hM_lt
    dsimp only at hZ_le
    have hlog := Real.log_le_log zero_lt_one (le_trans hZ_ge1 hZ_le)
    rw [Real.log_one, Real.log_exp] at hlog
    have h0 : 0 ≤ Real.log (k : ℝ) - q_M * (s - 1) / 2 :=
      nonneg_of_mul_nonneg_right hlog hn_pos
    have hq_le : q_M ≤ 3 / Real.log (n : ℝ) := by
      have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 2 by norm_num])
      dsimp only [q_M]
      have h2 : p_M ^ 2 ≤ p_M / 2 := by nlinarith only [hpM_pos, hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 2 by norm_num]
      linarith only [h1, h2, hpM_2, show (3 / 2 : ℝ) * (2 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) by ring]
    linarith only [h0, hq_le,
      show (1 / 2 : ℝ) * (3 / Real.log (n : ℝ)) = 3 / (2 * Real.log (n : ℝ)) by ring,
      show 2 / Real.log (n : ℝ) - 3 / (2 * Real.log (n : ℝ)) = 1 / (2 * Real.log (n : ℝ)) by ring,
      show (0 : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) by linarith only [div_pos zero_lt_one (by linarith only [hlogn10] : (0 : ℝ) < 2 * Real.log (n : ℝ))]]
  have hs_lo : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hq_le : q_M ≤ 3 / Real.log (n : ℝ) := by
      have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 2 by norm_num])
      dsimp only [q_M]
      have h2 : p_M ^ 2 ≤ p_M / 2 := by nlinarith only [hpM_pos, hpM_sm, show (2 : ℝ) / (10 : ℝ) ^ 10 ≤ 1 / 2 by norm_num]
      linarith only [h1, h2, hpM_2, show (3 / 2 : ℝ) * (2 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) by ring]
    have hqs_ge : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
      dsimp only [q_M, p_M, k, K, M_lo] at hqs_close hlogk_ge ⊢
      linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn10]
    have hmul := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ s by positivity)
    have h1 : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ (3 / Real.log (n : ℝ)) * s := le_trans hqs_ge hmul
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.log (n : ℝ) by linarith only [hlogn10])
    have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s) = 3 * s := by
      field_simp [show Real.log (n : ℝ) ≠ 0 by linarith only [hlogn10]]
    nlinarith only [h2, hrew, hlogn10]
  have htcap_sq : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogk_ge, hlogn10])) hqM_pos.le)
  have htcap_sq_lo : (9 / 10 : ℝ) * s ≤ t_cap ^ 2 := by
    rw [htcap_sq, le_div_iff₀ hqM_pos]
    have hqs_ub : q_M * s ≤ 2 * Real.log (k : ℝ) + 1 / 100 := by
      dsimp only [q_M, p_M, s, k, K, M_lo] at hqs_close ⊢; linarith only [(abs_le.mp hqs_close).2]
    nlinarith only [hqs_ub, hlogk_ge, hlogn10, hε0]
  have htcap_sq_hi : t_cap ^ 2 ≤ 2 * s := by
    rw [htcap_sq, div_le_iff₀ hqM_pos]
    have hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by
      dsimp only [q_M, p_M, s, k, K, M_lo] at hqs_close ⊢; linarith only [(abs_le.mp hqs_close).1]
    nlinarith only [hqs_lo, hlogk_ge, hlogn10, hε2]
  have hs_max_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by
    have ht : t_cap ≤ s / 10 := by dsimp only [t_cap, q_M, p_M, s, k, K, M_lo] at htcap_s ⊢; linarith only [htcap_s]
    exact le_trans (Nat.floor_le (by positivity)) (by linarith only [ht])
  have hs_max_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    have ht : s + t_cap ≤ (n : ℝ) ^ (16 / 100 : ℝ) - 1 := by dsimp only [t_cap, q_M, p_M, s, k, K, M_lo] at hs_tcap_rpow ⊢; exact hs_tcap_rpow
    exact le_trans (Nat.floor_le (by positivity)) (by linarith only [ht])
  have hs_max_1 : 1 ≤ s_max := by
    have : ((1 : ℕ) : ℝ) ≤ s + t_cap := by
      push_cast; nlinarith only [hs_lo, hlogn10, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
    dsimp only [s_max]; exact Nat.le_floor this
  have hpM_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000 := by
    have hps_le : p_M * s ≤ 3 * Real.log (n : ℝ) := by
      have hp_le_q : p_M ≤ q_M := by
        dsimp only [q_M]; have := Real.log_le_sub_one_of_pos (show 0 < 1 - p_M by linarith only [hpM_sm]); linarith only [this]
      have h1 := mul_le_mul_of_nonneg_right hp_le_q (show 0 ≤ s by positivity)
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn10]
    have hs_ub2 : s ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn10])
      have hp_le_q : p_M ≤ q_M := by
        dsimp only [q_M]; have := Real.log_le_sub_one_of_pos (show 0 < 1 - p_M by linarith only [hpM_sm]); linarith only [this]
      have hq_inv : 1 / q_M ≤ (n : ℝ) ^ (155 / 1000 : ℝ) := by
        rw [one_div_le hqM_pos (Real.rpow_pos_of_pos hn_pos _), one_div, ← Real.rpow_neg hn_pos.le]
        exact le_trans hpM_rpow hp_le_q
      have hmul := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by linarith only [hlogn10])
      linarith only [h1, hmul, show 3 * Real.log (n : ℝ) / q_M = 3 * Real.log (n : ℝ) * (1 / q_M) by ring]
    have h1 : p_M * (s_max : ℝ) ^ 2 ≤ 4 * (p_M * s) * s := by
      have hsq : (s_max : ℝ) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hs_max_le, hs_lo, hlogn10]) 2
      have hmul := mul_le_mul_of_nonneg_left hsq hpM_pos.le
      linarith only [hmul, show p_M * (2 * s) ^ 2 = 4 * (p_M * s) * s by ring]
    have h2 : 4 * (p_M * s) * s ≤ 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_right hps_le (show 0 ≤ s by positivity)
      have hb := mul_le_mul_of_nonneg_left hs_ub2 (show 0 ≤ 12 * Real.log (n : ℝ) by linarith only [hlogn10])
      linarith only [ha, hb, show 12 * Real.log (n : ℝ) * (3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ))
          = 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (155 / 1000 : ℝ) by ring]
    have h3 : 36 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (5 / 1000 : ℝ) / 4000 := by
      have hsp : (n : ℝ) ^ (5 / 1000 : ℝ) = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4_ge : (144000 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [hsp, h4_ge, hlog2_le, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
    have hprod : (n : ℝ) ^ (5 / 1000 : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos (155 / 1000 : ℝ)).le
    linarith only [h1, h2, hmul, hprod]
  -- Apply `gnm_secondMomentRegion_le_of_profile_avg` + `regionIII_profile_avg_single`!
  have hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A) := by
    intro σ τ hcard
    simp only [A, tameColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> (intro ⟨h1, h2⟩; refine ⟨fun c => ?_, ?_⟩)
    · rw [← hcard c]; exact h1 c
    · simpa only [← hcard] using h2
    · rw [hcard c]; exact h1 c
    · simpa only [hcard] using h2
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges σ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
          exact_mod_cast Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2])
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_max_rpow, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast hN_pos_nat
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := fun σ hσ τ hτ => by
    have hR : (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    exact_mod_cast hR
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := fun σ hσ => by
    have hR : (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by exact_mod_cast hR
    omega
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII 3 (1 / 4 : ℝ)) hM_lt.le hprof_inv
    hF_sum hmA hEpos ?_
  intro σ hσ τ₀ hτ₀
  obtain ⟨_, hσ_tame, hσ_l2⟩ := Finset.mem_filter.mp hσ
  obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp hτ₀
  have hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max := fun i =>
    Nat.le_floor (by linarith only [(abs_le.mp (hσ_tame i)).2])
  have hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp (hτ_tame j)).2])
  exact regionIII_profile_avg_single hε0 hε2 hn (by omega) hk_le_n hM1 hM_lt hs_max_1
    (Real.sqrt_nonneg _) hk_rpow hs_max_rpow hlogn_ε hn001 hlog_rpow hpM_ε hpM_s2
    (by linarith only [(abs_le.mp hqs_close).1]) (by linarith only [(abs_le.mp hqs_close).2])
    hqs_hi_sharp hqtcap_gap htcap_sq_lo htcap_sq_hi
    (by dsimp only [s] at htcap_s; linarith only [htcap_s]) hs_max_le hs_lo σ τ₀ hσ_tame hτ_tame hσ_l2 hσ_max hτ_max

/-! ### Part 4: Unconditional End-to-End Theorem 1.1(a), Fixed-`m` LLN, & Quiet Planting on the Engine 2 Range -/

/-- **Unconditional Uniform Second-Moment Ratio Closure across the Typical Edge Window (`Engine 2` Range):**
Combines `engine2_regionI_asymptotic` (`R_I ≤ 1 + n^{-1/20}`), `regionII_asymptotic_engine2` (`R_II ≤ n^{-1/20}`),
and `regionIII_asymptotic_engine2` (`R_III ≤ n^{-1/20}`) via `gnm_second_moment_three_region_decomp` to prove
uniformly over all `M ∈ [M_-, M_+]` that
`E_{G(n, M)}[Y_tame(K + 1)²] / E_{G(n, M)}[Y_tame(K + 1)]² ≤ 1 + 3 * n^{-1/20}`! -/
theorem engine2_second_moment_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let M_lo := M_minus n (p n) (ω n)
      let K := K_gnm n M_lo (1 / ω n)
      let k := K + 1
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
        let q_M : ℝ := -Real.log (1 - p_M)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) ∧
        gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ) ^ 2)
          / (gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))) ^ 2
          ≤ 1 + 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine2_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR1 := engine2_regionI_asymptotic hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR2 := regionII_asymptotic_engine2 hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR3 := regionIII_asymptotic_engine2 hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hmain, hR1, hR2, hR3, hlog_big, hn001_big] with n hth hr1 hr2 hr3 hlogn10 hn001
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, _, hk_le_n, _, hM_lt, _, hpM_ε, hk_rpow, hqs_close, _, _, hs_tcap_rpow, hEpos, _, _⟩ := hspec
  have h1 := hr1 M hM_le hM_win
  have h2 := hr2 M hM_le hM_win
  have h3 := hr3 M hM_le hM_win
  dsimp only at h1 h2 h3
  set A := tameColorings n k t_cap L2_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  -- Verify Region I / II separation `2 * k < (3 / 4) * n`, `hF`, and `hmA`!
  have hsep : ((k * (3 - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
    have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
    have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
      le_trans hpM_ε (le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10))
    have hqM_le1 : q_M ≤ 1 := by
      have hp_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
      have := le_log_one_sub_quad hp_nn (by linarith only [hpM_sm])
      dsimp only [q_M]; nlinarith only [this, hpM_sm, hp_nn]
    have hs_ge10 : 10 ≤ (n : ℝ) / (k : ℝ) := by
      have hqs_ge : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
        linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn10]
      nlinarith only [hqs_ge, hqM_le1, hlogn10, show (0 : ℝ) ≤ (n : ℝ) / (k : ℝ) by positivity]
    have h10k : 10 * (k : ℝ) ≤ (n : ℝ) := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hs_ge10
    push_cast; nlinarith only [h10k, show (0 : ℝ) < (k : ℝ) by positivity]
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + t_cap) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * ((n : ℝ) / (k : ℝ) + t_cap) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ (n : ℝ) / (k : ℝ) + t_cap := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hst_n : (n : ℝ) / (k : ℝ) + t_cap ≤ (n : ℝ) / 16 := by
      have h84 : (16 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      dsimp only [t_cap, q_M, p_M, k, K, M_lo] at hs_tcap_rpow ⊢
      nlinarith only [hs_tcap_rpow, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [hsum, hst_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
      le_trans hpM_ε (le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10))
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := fun σ hσ τ hτ => by
    have hR : (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    exact_mod_cast hR
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := fun σ hσ => by
    have hR : (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by exact_mod_cast hR
    omega
  refine ⟨hEpos, ?_⟩
  have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := 3) (θ_near := 1 / 4)
    A hsep hF_sum hmA hEpos
  change gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ _
  linarith only [hdecomp, h1, h2, h3]

/-- **UNCONDITIONAL END-TO-END THEOREM 1.1(a) IN `G(n, p)` ON THE ENTIRE ENGINE 2 RANGE
`n^{-0.15} ≤ p(n) ≤ (2 - ε) / log n`:**
Directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, for EVERY
`ε ∈ (0, 2)`, EVERY `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, and EVERY diverging `ω(n) → ∞` with
`ω(n) ≤ log n`, the chromatic number `χ(G(n, p(n)))` is concentrated on the two consecutive values
`{K, K + 1}` with probability tending to `1`, where `K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)`. -/
theorem main_thm_1_1_engine2_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have hsm := engine2_second_moment_asymptotic hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 1, hp_lo] with n hn hlo
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog)
    linarith only [hhi, h1]
  have hδ_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).le
  have hδ_zero : Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul (3 : ℝ)
  refine main_two_point_gnp_of_window_sm p ω (fun n => 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)))
    hp0 hp1 hω_top hδ_nn hδ_zero ?_
  filter_upwards [hsm] with n hsm_n
  intro K M hM_le hM_win
  set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log ((K + 1 : ℕ) : ℝ) / q_M)
  set L2_cap : ℝ := 2 * ((K + 1 : ℕ) : ℝ) / q_M
  exact ⟨tameColorings n (K + 1) t_cap L2_cap, hsm_n M hM_le hM_win⟩

/-- **UNCONDITIONAL END-TO-END THEOREM 1.1(a) IN `G(n, m)` ON THE ENTIRE ENGINE 2 RANGE
`n^{-0.15} ≤ m(n) / C(n, 2) ≤ (2 - ε) / log n`:**
Directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, at the exact
fixed-`m` first-moment threshold `K := K_gnm n (m n) (1 / ω n)`, the chromatic number `χ(G(n, m(n)))`
is concentrated on `{K, K + 1}` with probability tending to `1`! -/
theorem main_thm_1_1_engine2_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ (m n : ℝ) / (n.choose 2 : ℝ))
    (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (m n) (1 / ω n)
        gnmProb n (m n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  let p : ℕ → ℝ := fun n => (m n : ℝ) / (n.choose 2 : ℝ)
  have hsm := engine2_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 * (n : ℝ) ^ (-(1 / 20 : ℝ))
  have hδ_zero : Tendsto δ atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    simpa [δ] using h.const_mul (3 : ℝ)
  have hlo_lim : Tendsto (fun n : ℕ => 1 - 1 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10, hm_le, hm_lo, hm_hi, hsm, hlog_big,
      hω_top.eventually_ge_atTop (4 : ℝ), hδ_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with n hn hmn hmlo hmhi hsm_n hlog hω4 hδ14
    set K_M := K_gnm n (m n) (1 / ω n)
    set K_lo := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hpn_eq : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hN_pos)
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)|
        ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      rw [hpn_eq, sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω4]) (Real.sqrt_nonneg _)
    have hMlo_le : M_minus n (p n) (ω n) ≤ m n := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]
        exact Nat.floor_le_of_le (by rw [hpn_eq]; linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (n.choose 2 : ℝ)))])
    have hK_mono : K_lo ≤ K_M := K_gnm_monotone_m (by omega) hMlo_le hmn ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    -- First-moment lower bound at `K_M`: `1 - 1 / ω n ≤ P(χ(G) ≥ K_M)`!
    have hlo_prob : 1 - 1 / ω n ≤ gnmProb n (m n) (fun G => (K_M : ℕ∞) ≤ G.chromaticNumber) :=
      gnmProb_chromaticNumber_ge_K_gnm (by omega) hmn (by positivity) ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    -- Second-moment upper bound at `K_lo + 1`: `1 - δ n / (1 + δ n) ≤ P(χ(G) ≤ K_lo + 1)`!
    obtain ⟨hEpos, hrat⟩ := hsm_n (m n) hmn hwin_m
    set p_M : ℝ := (m n : ℝ) / (n.choose 2 : ℝ)
    set q_M : ℝ := -Real.log (1 - p_M)
    set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log ((K_lo + 1 : ℕ) : ℝ) / q_M)
    set L2_cap : ℝ := 2 * ((K_lo + 1 : ℕ) : ℝ) / q_M
    set A := tameColorings n (K_lo + 1) t_cap L2_cap
    change 0 < gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ)) at hEpos
    change gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
        / (gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + δ n at hrat
    have hEX2_pos : 0 < gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hden_pos : (0 : ℝ) < ((n.choose 2).choose (m n) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
      have hsum0 : ∑ G ∈ graphsWithEdges n (m n), (coloringSubsetCount A G : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden_pos)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).le
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n (m n) (fun G => G.chromaticNumber ≤ ((K_lo + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := m n) A hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
          / gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]
        linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring
      rw [heq]; exact le_trans hinv hpz
    -- Combine `P(K_M ≤ χ(G))` and `P(χ(G) ≤ K_lo + 1)` with `K_lo ≤ K_M`:
    -- Note `K_M ≤ χ(G) ∧ χ(G) ≤ K_lo + 1` implies `χ(G) = K_M ∨ χ(G) = K_M + 1`!
    have hunion := gnmProb_union_le n (m n)
      (fun G => ¬ (K_M : ℕ∞) ≤ G.chromaticNumber)
      (fun G => ¬ G.chromaticNumber ≤ ((K_lo + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hmn, gnmProb_compl hmn] at hunion
    have hcompl := gnmProb_compl hmn (fun G => G.chromaticNumber = (K_M : ℕ∞) ∨ G.chromaticNumber = ((K_M + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n (m n) (fun G => ¬ (G.chromaticNumber = (K_M : ℕ∞) ∨ G.chromaticNumber = ((K_M + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n (m n) (fun G => ¬ (K_M : ℕ∞) ≤ G.chromaticNumber ∨ ¬ G.chromaticNumber ≤ ((K_lo + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n (m n) fun G hnot => ?_
      by_contra hboth; push Not at hboth; apply hnot
      cases h : G.chromaticNumber with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_lo + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_M ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_lo + 1 := by exact_mod_cast hboth.2
        have hcases : a = K_M ∨ a = K_M + 1 := by omega
        rcases hcases with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  · filter_upwards [hm_le] with n hmn
    exact gnmProb_le_one hmn _

/-- **UNCONDITIONAL FIXED-`m` LAW OF LARGE NUMBERS FOR TAME COLORINGS (`Engine 2` Range):**
For every `δ > 0`, `P_{G(n, m(n))}(|Y_tame(K_lo + 1) / E[Y_tame(K_lo + 1)] - 1| ≥ δ) → 0`! -/
theorem main_lln_engine2_gnm {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ (m n : ℝ) / (n.choose 2 : ℝ))
    (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let p_n : ℝ := (m n : ℝ) / (n.choose 2 : ℝ)
        let k := K_gnm n (M_minus n p_n (ω n)) (1 / ω n) + 1
        let q_n : ℝ := -Real.log (1 - p_n)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_n)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_n
        let Z : SimpleGraph (Fin n) → ℝ := fun G => (tameColoringCount G k t_cap L2_cap : ℝ)
        gnmProb n (m n) (fun G => δ ≤ |Z G / gnmExp n (m n) Z - 1|))
      atTop (nhds 0) := by
  let p : ℕ → ℝ := fun n => (m n : ℝ) / (n.choose 2 : ℝ)
  have hsm := engine2_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hhi_lim : Tendsto (fun n : ℕ => (1 / δ ^ 2) * (3 * (n : ℝ) ^ (-(1 / 20 : ℝ)))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) atTop (nhds 0) := by
      simpa using h.const_mul (3 : ℝ)
    have h4 := h3.const_mul (1 / δ ^ 2)
    rwa [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards with n; exact gnmProb_nonneg n (m n) _
  · filter_upwards [eventually_ge_atTop 10, hm_le, hsm, hω_top.eventually_ge_atTop (1 : ℝ)] with n hn hmn hsm_n hω1
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have hpn : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hN_pos)
      rw [hpn, sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω1]) (Real.sqrt_nonneg _)
    obtain ⟨hEpos, hrat⟩ := hsm_n (m n) hmn hwin_m
    have hch := gnmProb_chebyshev_ratio_lln hmn _ hEpos hδ
    exact le_trans hch (mul_le_mul_of_nonneg_left (by linarith only [hrat]) (by positivity))

/-- **UNCONDITIONAL QUIET-PLANTING TOTAL-VARIATION CONTIGUITY IN `G(n, m)` (`Engine 2` Range):**
The size-biased planted coloring law on `graphsWithEdges n (m n)` is asymptotically indistinguishable
in total variation from uniform `G(n, m(n))` (`TV(Q_planted, Unif(G(n, m(n)))) → 0`)! -/
theorem main_quiet_planting_engine2_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ (m n : ℝ) / (n.choose 2 : ℝ))
    (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let p_n : ℝ := (m n : ℝ) / (n.choose 2 : ℝ)
        let k := K_gnm n (M_minus n p_n (ω n)) (1 / ω n) + 1
        let q_n : ℝ := -Real.log (1 - p_n)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_n)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_n
        let Z : SimpleGraph (Fin n) → ℝ := fun G => (tameColoringCount G k t_cap L2_cap : ℝ)
        (1 / 2 : ℝ) * ∑ G ∈ graphsWithEdges n (m n),
          |(Z G / gnmExp n (m n) Z) / ((n.choose 2).choose (m n) : ℝ)
            - 1 / ((n.choose 2).choose (m n) : ℝ)|)
      atTop (nhds 0) := by
  let p : ℕ → ℝ := fun n => (m n : ℝ) / (n.choose 2 : ℝ)
  have hsm := engine2_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hhi_lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt (3 * (n : ℝ) ^ (-(1 / 20 : ℝ)))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) atTop (nhds 0) := by simpa using h.const_mul (3 : ℝ)
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (3 * (n : ℝ) ^ (-(1 / 20 : ℝ)))) atTop (nhds 0) := by
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
      rwa [Real.sqrt_zero] at h4
    simpa using hsq.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · filter_upwards [eventually_ge_atTop 10, hm_le, hsm, hω_top.eventually_ge_atTop (1 : ℝ)] with n hn hmn hsm_n hω1
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have hpn : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hN_pos)
      rw [hpn, sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω1]) (Real.sqrt_nonneg _)
    obtain ⟨hEpos, hrat⟩ := hsm_n (m n) hmn hwin_m
    have htv := gnm_quiet_planting_tv_le_half_sqrt_sm hmn _ hEpos
    exact le_trans htv (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hrat])) (by norm_num))

end ChiGnpE2E
