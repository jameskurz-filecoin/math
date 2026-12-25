module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic

/-!
# Asymptotic Enumeration Domain Verification (`DegSeqVizing.EnumHypotheses`)

Explicitly verifies INSIDE Lean 4.37.0 (over `Filter.atTop`, `Real.rpow`, and `Real.log`) that
for EVERY `ε ∈ (0, 1/20)` and EVERY edge-density sequence `p : ℕ → ℝ` in the Paper 12 regime
`n^{-4/5 + ε} ≤ p(n) ≤ (ln n)^3 n^{-3/4}` (so average degree `d̄(n) = n p(n)` satisfies
`n^{1/5 + ε} ≤ d̄(n) ≤ (ln n)^3 n^{1/4}`), the **exact textbook hypotheses** of all three
external asymptotic enumeration / transfer theorems (Section 2.3) hold
unconditionally across ALL pieces:

1. **McKay–Wormald (1991), Theorem 5.2 (`MW91_thm52`):**
   - Whole graph `V` / `O–O` piece (`k_max = 2 d̄`, `M^O = 0.8 n d̄`):
     `k_max / (M^O)^{1/3} = O(n^{-1/6} L²) → 0` (`mw91_big_piece_hyp`).
   - Small pieces `T–T`, `A–A`, `B–B` (`k_max = L²`, `M_small = c n^{3/4} L^{-1}`):
     `k_max / M_small^{1/3} = O(n^{-1/4} L^{7/3}) → 0` (`mw91_small_piece_hyp`).

2. **Greenhill–McKay–Wang (2006), Theorem 1.3 (`GMW06_thm13`) across ALL cut pieces:**
   - Large cuts `T–U`, `A–O`, `B–O` (`s_max = 2 d̄`, `t_max = L²`, `S = c n`):
     `s_max t_max / S^{2/3} = O(n^{-5/12} L^5) → 0` (`gmw06_large_cut_hyp`).
   - **Overlap cut `I–O` on `|x| ≤ 1/10`** (`s_max = 2 d̄`, `t_max = L²`, `E_IO = c n / d̄`):
     `s_max t_max / E_IO^{2/3} = O(d̄^{5/3} L² / n^{2/3}) = O(n^{-1/4} L^7) → 0` (`gmw06_IO_cut_hyp`),
     AND higher-order GMW terms `d̄^3 L^4 / n = O(n^{-1/4} L^{13}) → 0`
     (`gmw06_IO_higher_terms_zero`).
   - Cross cut `A–B` (`s_max = L²`, `t_max = L²`, `E_AB = c n / d̄`):
     `s_max t_max / E_AB^{2/3} = O(n^{-1/2} L^6) → 0` (`gmw06_AB_cut_hyp`).

3. **Liebenau–Wormald (2023), Proposition 1.1(i) (`LW23_prop11i`):**
   - For `m(n) = (1/2) n (n - 1) p(n)` and `N(n) = (1/2) n (n - 1)`:
     `min(m(n), N(n) - m(n)) / ln n → +∞` (`lw23_aqe_hyp`).
-/

@[expose] public section

namespace DegSeqVizing

open Filter Topology

section EnumHypotheses

/-- Core polylog-beats-power helper: for any `α > 0` and `k : ℕ`,
`(Real.log n)^k / n^α → 0` as `n → ∞`. -/
lemma log_pow_div_rpow_tendsto_zero {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / ((n : ℝ) ^ α)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) atTop (nhds 0) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (k : ℝ) hα
    have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ (k : ℝ) / x ^ α) atTop (nhds 0) :=
      h0.tendsto_div_nhds_zero
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast]
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Helper: if `0 ≤ f n ≤ C * (log n)^k / n^α` eventually (`α > 0`), then `f → 0`. -/
lemma tendsto_zero_of_polylog_bound {f : ℕ → ℝ} {C α : ℝ} {k : ℕ}
    (hα : 0 < α)
    (hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hub : ∀ᶠ n : ℕ in atTop, f n ≤ C * ((Real.log (n : ℝ)) ^ k / ((n : ℝ) ^ α))) :
    Tendsto f atTop (nhds 0) := by
  have htop : Tendsto (fun n : ℕ => C * ((Real.log (n : ℝ)) ^ k / ((n : ℝ) ^ α))) atTop (nhds 0) := by
    simpa [mul_zero] using (log_pow_div_rpow_tendsto_zero hα k).const_mul C
  exact squeeze_zero' hnn hub htop

/-- Helper: `Real.log n ≥ 1` eventually. -/
lemma eventually_one_le_log : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))

/-- Helper: `(n : ℝ) > 0` eventually. -/
lemma eventually_nat_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  exact_mod_cast (by omega : 0 < n)

/-- **McKay–Wormald (1991) Thm 5.2 Domain Hypothesis (Whole Graph `V` & `O–O` Piece):**
With `d̄(n) ≤ 3 (ln n)^3 n^{1/4}`, `k_max = 2 d̄`, and `M^O ≥ c n d̄` (`c > 0`):
`k_max / (M^O)^{1/3} → 0` (at rate `O(n^{-1/6} L²)`). -/
theorem mw91_big_piece_hyp (dbar MO : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hMO_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) * dbar n ≤ MO n) :
    Tendsto (fun n : ℕ => (2 * dbar n) / (MO n) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 2 * 3 ^ (2 / 3 : ℝ) / c ^ (1 / 3 : ℝ))
    (α := 1 / 6) (k := 2) (by norm_num)
  · filter_upwards [eventually_nat_pos, hd_pos, hMO_lb] with n hn hd hMO
    have hMO_pos : 0 < MO n := lt_of_lt_of_le (mul_pos (mul_pos hc hn) hd) hMO
    exact div_nonneg (by linarith) (Real.rpow_nonneg hMO_pos.le _)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hd_pos, hd_ub, hMO_lb] with
      n hn hlog hd hdub hMO
    have hMO_pos : 0 < MO n := lt_of_lt_of_le (mul_pos (mul_pos hc hn) hd) hMO
    have hcnd : 0 < c * (n : ℝ) * dbar n := mul_pos (mul_pos hc hn) hd
    have hstep1 : (2 * dbar n) / (MO n) ^ (1 / 3 : ℝ) ≤
        (2 * dbar n) / (c * (n : ℝ) * dbar n) ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hcnd _)
        (Real.rpow_le_rpow hcnd.le hMO (by norm_num))
    have hrew : (2 * dbar n) / (c * (n : ℝ) * dbar n) ^ (1 / 3 : ℝ) =
        (2 / c ^ (1 / 3 : ℝ)) * (dbar n) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (mul_pos hc hn).le hd.le, Real.mul_rpow hc.le hn.le]
      have hd_eq : dbar n = (dbar n) ^ (2 / 3 : ℝ) * (dbar n) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hd]; norm_num
      have hne1 : (dbar n) ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd _)
      have hne2 : c ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hne3 : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have h1 : (2 * ((dbar n) ^ (2 / 3 : ℝ) * (dbar n) ^ (1 / 3 : ℝ))) /
            (c ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (dbar n) ^ (1 / 3 : ℝ)) =
          (2 / c ^ (1 / 3 : ℝ)) * (dbar n) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
        field_simp [hne1, hne2, hne3]
      rwa [← hd_eq] at h1
    have hd23 : (dbar n) ^ (2 / 3 : ℝ) ≤
        3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      calc (dbar n) ^ (2 / 3 : ℝ)
          ≤ (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hd.le hdub (by norm_num)
        _ = 3 ^ (2 / 3 : ℝ) * ((Real.log (n : ℝ)) ^ 3) ^ (2 / 3 : ℝ) *
              ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3))
              (Real.rpow_nonneg hn.le _), Real.mul_rpow (by norm_num) (pow_nonneg (by linarith) 3)]
        _ = 3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have hL3 : ((Real.log (n : ℝ)) ^ 3) ^ (2 / 3 : ℝ) = (Real.log (n : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast (Real.log (n : ℝ)) 3, ← Real.rpow_mul (by linarith)]
              norm_num
            have hn14 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_mul hn.le]; norm_num
            rw [hL3, hn14]
    have hcoeff_nn : 0 ≤ 2 / c ^ (1 / 3 : ℝ) := div_nonneg (by norm_num) (Real.rpow_nonneg hc.le _)
    have hcomb : (2 / c ^ (1 / 3 : ℝ)) * (dbar n) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) ≤
        (2 * 3 ^ (2 / 3 : ℝ) / c ^ (1 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 6 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hd23 hcoeff_nn
      have hdiv := div_le_div_of_nonneg_right hmul (Real.rpow_nonneg hn.le (1 / 3 : ℝ))
      have hnsplit : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have hn16 : (n : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hc13 : c ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hrhs_eq :
          (2 / c ^ (1 / 3 : ℝ)) * (3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)) /
            (n : ℝ) ^ (1 / 3 : ℝ) =
          (2 * 3 ^ (2 / 3 : ℝ) / c ^ (1 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 6 : ℝ)) := by
        rw [hnsplit]; field_simp [hn16, hc13]
      linarith
    linarith

/-- **McKay–Wormald (1991) Thm 5.2 Domain Hypothesis (Small Pieces `T–T`, `A–A`, `B–B`):**
With `k_max = L²` and `M_small ≥ c n^{3/4} / L` (`c > 0`):
`k_max / M_small^{1/3} → 0` (at rate `O(n^{-1/4} L^3)`). -/
theorem mw91_small_piece_hyp (Msmall : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hM_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ) ≤ Msmall n) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (Msmall n) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 1 / c ^ (1 / 3 : ℝ)) (α := 1 / 4) (k := 3) (by norm_num)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hM_lb] with n hn hlog hM
    have hpos : 0 < Msmall n :=
      lt_of_lt_of_le (div_pos (mul_pos hc (Real.rpow_pos_of_pos hn _)) (by linarith)) hM
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hM_lb] with n hn hlog hM
    have hlb_pos : 0 < c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ) :=
      div_pos (mul_pos hc (Real.rpow_pos_of_pos hn _)) (by linarith)
    have h1 : (Real.log (n : ℝ)) ^ 2 / (Msmall n) ^ (1 / 3 : ℝ) ≤
        (Real.log (n : ℝ)) ^ 2 / (c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hlb_pos _)
        (Real.rpow_le_rpow hlb_pos.le hM (by norm_num))
    have h2 : (c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ^ (1 / 3 : ℝ) =
        c ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow (mul_pos hc (Real.rpow_pos_of_pos hn _)).le (by linarith),
          Real.mul_rpow hc.le (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le]
      norm_num
    have hL13 : (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
        _ = Real.log (n : ℝ) := Real.rpow_one _
    have hstep2 :
        (Real.log (n : ℝ)) ^ 2 / (c * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤
        (1 / c ^ (1 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [h2]
      have hL13_pos : 0 < (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
      have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn _
      have heq : (Real.log (n : ℝ)) ^ 2 / (c ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) =
          (1 / c ^ (1 / 3 : ℝ)) * (((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        field_simp [ne_of_gt hL13_pos, ne_of_gt hc13_pos, ne_of_gt hn14_pos]
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hc13_pos.le)
      apply div_le_div_of_nonneg_right _ hn14_pos.le
      have : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤
          (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hL13 (sq_nonneg _)
      linarith [show (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 3 by ring]
    linarith

/-- **Greenhill–McKay–Wang (2006) Thm 1.3 Domain Hypothesis (Large Cuts `T–U`, `A–O`, `B–O`):**
With `s_max = 2 d̄` (`d̄ ≤ 3 L³ n^{1/4}`), `t_max = L²`, and `S ≥ c n` (`c > 0`):
`s_max t_max / S^{2/3} → 0` (at rate `O(n^{-5/12} L^5)`). -/
theorem gmw06_large_cut_hyp (dbar S : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hS_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ S n) :
    Tendsto (fun n : ℕ => (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (S n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 6 / c ^ (2 / 3 : ℝ)) (α := 5 / 12) (k := 5) (by norm_num)
  · filter_upwards [eventually_nat_pos, hd_pos, hS_lb] with n hn hd hS
    have hSpos : 0 < S n := lt_of_lt_of_le (mul_pos hc hn) hS
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.rpow_nonneg hSpos.le _)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hd_pos, hd_ub, hS_lb] with
      n hn hlog hd hdub hS
    have hcn : 0 < c * (n : ℝ) := mul_pos hc hn
    have h1 : (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (S n) ^ (2 / 3 : ℝ) ≤
        (2 * (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))) * (Real.log (n : ℝ)) ^ 2 /
          (c * (n : ℝ)) ^ (2 / 3 : ℝ) := by
      have hnum : (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 ≤
          (2 * (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))) * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hden := Real.rpow_le_rpow hcn.le hS (by norm_num : (0 : ℝ) ≤ 2 / 3)
      calc (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (S n) ^ (2 / 3 : ℝ)
          ≤ (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (c * (n : ℝ)) ^ (2 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))
              (Real.rpow_pos_of_pos hcn _) hden
        _ ≤ _ := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hcn.le _)
    have hrew :
        (2 * (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))) * (Real.log (n : ℝ)) ^ 2 /
          (c * (n : ℝ)) ^ (2 / 3 : ℝ) =
        (6 / c ^ (2 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (5 / 12 : ℝ)) := by
      rw [Real.mul_rpow hc.le hn.le]
      have hnsplit : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have hc23 : c ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hn512 : (n : ℝ) ^ (5 / 12 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      rw [hnsplit]; field_simp [hc23, hn14, hn512]; ring
    linarith

/-- **Greenhill–McKay–Wang (2006) Thm 1.3 Domain Hypothesis (Overlap Cut `I–O` on `|x| ≤ 1/10`):**
With `s_max = 2 d̄`, `t_max = L²`, `E_IO ≥ c n / d̄` (`c > 0`), and `d̄ ≤ 3 L³ n^{1/4}`:
`s_max t_max / E_IO^{2/3} → 0` (at rate `O(n^{-1/4} L^7)`). -/
theorem gmw06_IO_cut_hyp (dbar EIO : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hE_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / dbar n ≤ EIO n) :
    Tendsto (fun n : ℕ => (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (EIO n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 2 * 3 ^ (5 / 3 : ℝ) / c ^ (2 / 3 : ℝ))
    (α := 1 / 4) (k := 7) (by norm_num)
  · filter_upwards [eventually_nat_pos, hd_pos, hE_lb] with n hn hd hE
    have hEpos : 0 < EIO n := lt_of_lt_of_le (div_pos (mul_pos hc hn) hd) hE
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.rpow_nonneg hEpos.le _)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hd_pos, hd_ub, hE_lb] with
      n hn hlog hd hdub hE
    have hlb_pos : 0 < c * (n : ℝ) / dbar n := div_pos (mul_pos hc hn) hd
    have h1 : (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (EIO n) ^ (2 / 3 : ℝ) ≤
        (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (c * (n : ℝ) / dbar n) ^ (2 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))
        (Real.rpow_pos_of_pos hlb_pos _) (Real.rpow_le_rpow hlb_pos.le hE (by norm_num))
    have hrew1 : (2 * dbar n) * (Real.log (n : ℝ)) ^ 2 / (c * (n : ℝ) / dbar n) ^ (2 / 3 : ℝ) =
        (2 / c ^ (2 / 3 : ℝ)) * (dbar n) ^ (5 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow (mul_pos hc hn).le hd.le, Real.mul_rpow hc.le hn.le]
      have hd53 : dbar n * (dbar n) ^ (2 / 3 : ℝ) = (dbar n) ^ (5 / 3 : ℝ) := by
        calc dbar n * (dbar n) ^ (2 / 3 : ℝ)
            = (dbar n) ^ (1 : ℝ) * (dbar n) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = (dbar n) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hd 1 (2 / 3)).symm
          _ = (dbar n) ^ (5 / 3 : ℝ) := by norm_num
      have hc23 : c ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hn23 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hd23 : (dbar n) ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd _)
      rw [← hd53]; field_simp [hc23, hn23, hd23]
    have hd53_ub : (dbar n) ^ (5 / 3 : ℝ) ≤
        3 ^ (5 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (5 / 12 : ℝ) := by
      calc (dbar n) ^ (5 / 3 : ℝ)
          ≤ (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (5 / 3 : ℝ) :=
            Real.rpow_le_rpow hd.le hdub (by norm_num)
        _ = 3 ^ (5 / 3 : ℝ) * ((Real.log (n : ℝ)) ^ 3) ^ (5 / 3 : ℝ) *
              ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (5 / 3 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3))
              (Real.rpow_nonneg hn.le _), Real.mul_rpow (by norm_num) (pow_nonneg (by linarith) 3)]
        _ = 3 ^ (5 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (5 / 12 : ℝ) := by
            have hL5 : ((Real.log (n : ℝ)) ^ 3) ^ (5 / 3 : ℝ) = (Real.log (n : ℝ)) ^ 5 := by
              rw [← Real.rpow_natCast (Real.log (n : ℝ)) 3, ← Real.rpow_mul (by linarith)]
              norm_num
            have hn512 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (5 / 3 : ℝ) = (n : ℝ) ^ (5 / 12 : ℝ) := by
              rw [← Real.rpow_mul hn.le]; norm_num
            rw [hL5, hn512]
    have hcoeff_nn : 0 ≤ 2 / c ^ (2 / 3 : ℝ) := div_nonneg (by norm_num) (Real.rpow_nonneg hc.le _)
    have hstep2 :
        (2 / c ^ (2 / 3 : ℝ)) * (dbar n) ^ (5 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 / 3 : ℝ) ≤
        (2 * 3 ^ (5 / 3 : ℝ) / c ^ (2 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 7 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd53_ub hcoeff_nn) (sq_nonneg (Real.log (n : ℝ)))
      have hd2 := div_le_div_of_nonneg_right hm1 (Real.rpow_nonneg hn.le (2 / 3 : ℝ))
      have hnsplit : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (5 / 12 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have hc23 : c ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hn512 : (n : ℝ) ^ (5 / 12 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hrhs_eq :
          (2 / c ^ (2 / 3 : ℝ)) * (3 ^ (5 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (5 / 12 : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 / 3 : ℝ) =
          (2 * 3 ^ (5 / 3 : ℝ) / c ^ (2 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 7 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hnsplit]; field_simp [hc23, hn512, hn14]
      linarith
    linarith

/-- **Higher-Order GMW Terms on `I–O` Vanish (`Section 2.3`):**
Reducing `GMW` to its 1-term form on `I–O` drops terms of size `O(d̄³ L⁴ / n) = O(n^{-1/4} L^{13}) → 0`. -/
theorem gmw06_IO_higher_terms_zero (dbar : ℕ → ℝ)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) :
    Tendsto (fun n : ℕ => (dbar n) ^ 3 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 27) (α := 1 / 4) (k := 13) (by norm_num)
  · filter_upwards [eventually_nat_pos, hd_pos] with n hn hd
    exact div_nonneg (mul_nonneg (pow_nonneg hd.le 3) (pow_nonneg (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) 2 |> fun _ => by positivity)) hn.le
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hd_pos, hd_ub] with n hn hlog hd hdub
    have h3 : (dbar n) ^ 3 ≤ 27 * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc (dbar n) ^ 3
          ≤ (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ hd.le hdub 3
        _ = 27 * (Real.log (n : ℝ)) ^ 9 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by ring
        _ = 27 * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hn.le]; norm_num
    have hnsplit : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn]; norm_num
    have hn34 : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
    have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
    have hmul := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ)) 4)
    have hdiv := div_le_div_of_nonneg_right hmul hn.le
    have hrhs : 27 * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) =
        27 * ((Real.log (n : ℝ)) ^ 13 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      calc 27 * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)
          = 27 * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4 /
              ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by rw [← hnsplit]
        _ = 27 * ((Real.log (n : ℝ)) ^ 13 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
            field_simp [hn34, hn14]
    linarith

/-- **Greenhill–McKay–Wang (2006) Thm 1.3 Domain Hypothesis (Cross Cut `A–B`):**
With `s_max = L²`, `t_max = L²`, `E_AB ≥ c n / d̄` (`c > 0`), and `d̄ ≤ 3 L³ n^{1/4}`:
`s_max t_max / E_AB^{2/3} → 0` (at rate `O(n^{-1/2} L^6)`). -/
theorem gmw06_AB_cut_hyp (dbar EAB : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd_pos : ∀ᶠ n : ℕ in atTop, 0 < dbar n)
    (hd_ub : ∀ᶠ n : ℕ in atTop, dbar n ≤ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hE_lb : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) / dbar n ≤ EAB n) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 4 / (EAB n) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_polylog_bound (C := 3 ^ (2 / 3 : ℝ) / c ^ (2 / 3 : ℝ))
    (α := 1 / 2) (k := 6) (by norm_num)
  · filter_upwards [eventually_nat_pos, hd_pos, hE_lb] with n hn hd hE
    have hEpos : 0 < EAB n := lt_of_lt_of_le (div_pos (mul_pos hc hn) hd) hE
    exact div_nonneg (by positivity) (Real.rpow_nonneg hEpos.le _)
  · filter_upwards [eventually_nat_pos, eventually_one_le_log, hd_pos, hd_ub, hE_lb] with
      n hn hlog hd hdub hE
    have hlb_pos : 0 < c * (n : ℝ) / dbar n := div_pos (mul_pos hc hn) hd
    have h1 : (Real.log (n : ℝ)) ^ 4 / (EAB n) ^ (2 / 3 : ℝ) ≤
        (Real.log (n : ℝ)) ^ 4 / (c * (n : ℝ) / dbar n) ^ (2 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlb_pos _)
        (Real.rpow_le_rpow hlb_pos.le hE (by norm_num))
    have hd23 : (dbar n) ^ (2 / 3 : ℝ) ≤
        3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      calc (dbar n) ^ (2 / 3 : ℝ)
          ≤ (3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hd.le hdub (by norm_num)
        _ = 3 ^ (2 / 3 : ℝ) * ((Real.log (n : ℝ)) ^ 3) ^ (2 / 3 : ℝ) *
              ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3))
              (Real.rpow_nonneg hn.le _), Real.mul_rpow (by norm_num) (pow_nonneg (by linarith) 3)]
        _ = 3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have hL2 : ((Real.log (n : ℝ)) ^ 3) ^ (2 / 3 : ℝ) = (Real.log (n : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast (Real.log (n : ℝ)) 3, ← Real.rpow_mul (by linarith)]; norm_num
            have hn16 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_mul hn.le]; norm_num
            rw [hL2, hn16]
    have hrew : (Real.log (n : ℝ)) ^ 4 / (c * (n : ℝ) / dbar n) ^ (2 / 3 : ℝ) =
        (Real.log (n : ℝ)) ^ 4 * (dbar n) ^ (2 / 3 : ℝ) / (c ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [Real.div_rpow (mul_pos hc hn).le hd.le, Real.mul_rpow hc.le hn.le]
      have hd23_ne : (dbar n) ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd _)
      have hc23_ne : c ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hn23_ne : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      field_simp [hd23_ne, hc23_ne, hn23_ne]
    have hstep2 :
        (Real.log (n : ℝ)) ^ 4 * (dbar n) ^ (2 / 3 : ℝ) / (c ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        (3 ^ (2 / 3 : ℝ) / c ^ (2 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ (1 / 2 : ℝ)) := by
      have hden_pos : 0 < c ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hn _)
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd23 (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4)) hden_pos.le
      have hnsplit : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have hc23 : c ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hn16 : (n : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hn12 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn _)
      have hrhs :
          (Real.log (n : ℝ)) ^ 4 * (3 ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)) /
            (c ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) =
          (3 ^ (2 / 3 : ℝ) / c ^ (2 / 3 : ℝ)) * ((Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hnsplit]; field_simp [hc23, hn16, hn12]
      linarith
    linarith

/-- **Liebenau–Wormald (2023) Prop 1.1(i) Asymptotic Quite Equivalence Domain:**
For `m(n) = p(n) * N(n)` with `N(n) = n (n - 1) / 2` and `n^{-4/5 + ε} ≤ p(n) ≤ 1/2` (`ε > 0`),
`min(m(n), N(n) - m(n)) / ln n → +∞`. -/
theorem lw23_aqe_hyp (p : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(4 / 5 : ℝ) + ε) ≤ p n)
    (hp_ub : ∀ᶠ n : ℕ in atTop, p n ≤ 1 / 2) :
    let N : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) / 2
    let m : ℕ → ℝ := fun n => p n * N n
    Tendsto (fun n : ℕ => min (m n) (N n - m n) / Real.log (n : ℝ)) atTop atTop := by
  intro N m
  -- Since `p ≤ 1/2`, `m ≤ N - m`, so `min(m, N - m) = m ≥ (1/4) n^{6/5 + ε}` eventually.
  have hrec : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) / (n : ℝ) ^ (6 / 5 : ℝ)) atTop (nhds 0) := by
    simpa [pow_one] using log_pow_div_rpow_tendsto_zero (α := 6 / 5) (by norm_num) 1
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) ^ (6 / 5 : ℝ) / Real.log (n : ℝ))) atTop atTop := by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) ^ (6 / 5 : ℝ) := by
      filter_upwards [eventually_nat_pos, eventually_one_le_log] with n hn hlog
      exact div_pos (by linarith) (Real.rpow_pos_of_pos hn _)
    have h := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrec hpos))
    refine h.congr' ?_
    filter_upwards [eventually_nat_pos, eventually_one_le_log] with n hn hlog
    simp [Function.comp, inv_div]
  have hscaled : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * ((n : ℝ) ^ (6 / 5 : ℝ) / Real.log (n : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hinv
  refine Filter.tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), eventually_one_le_log, hp_lb, hp_ub] with
    n hn hlog hplb hpub
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ N n := by dsimp only [N]; nlinarith
  have hN_nn : 0 ≤ N n := by linarith [sq_nonneg (n : ℝ)]
  have hmin : min (m n) (N n - m n) = m n := by
    apply min_eq_left
    dsimp only [m]; nlinarith
  rw [hmin]
  have hp_ge : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ p n := by
    have h1 : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 5 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact h1.trans hplb
  have hm_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (6 / 5 : ℝ) ≤ m n := by
    have hpow : (n : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (1 / 4 : ℝ) * (n : ℝ) ^ (6 / 5 : ℝ) := by
      have hsq : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_two (n : ℝ)).symm
      rw [hsq]
      calc (n : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ (2 : ℝ) / 4)
          = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := by ring
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ) + 2) := by rw [← Real.rpow_add hn_pos]
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (6 / 5 : ℝ) := by norm_num
    have hmul : (n : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ 2 / 4) ≤ p n * N n :=
      mul_le_mul hp_ge hN_ge (by positivity) (le_trans (Real.rpow_nonneg hn_pos.le _) hp_ge)
    dsimp only [m]; linarith
  have hdiv := div_le_div_of_nonneg_right hm_ge (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ))
  have hrew : (1 / 4 : ℝ) * (n : ℝ) ^ (6 / 5 : ℝ) / Real.log (n : ℝ) =
      (1 / 4 : ℝ) * ((n : ℝ) ^ (6 / 5 : ℝ) / Real.log (n : ℝ)) := by ring
  linarith

end EnumHypotheses

end DegSeqVizing
