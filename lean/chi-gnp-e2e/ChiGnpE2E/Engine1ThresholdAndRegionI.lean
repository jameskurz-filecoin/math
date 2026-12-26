module

public import ChiGnpE2E.Engine1BackwardDP
public import ChiGnpE2E.Engine2Asymptotics
public import Mathlib.Tactic

/-!
# Engine 1 Threshold Location, Tame-Profile Mass Equivalence, Unified Doob-DP Wrapper, & Region I Closure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 6A of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Sparse-Regime Threshold Location (`engine1_K_bounds_single`):**
   On `p_lo ∈ [(1/2) n^{-2/3} (log n)^2, 2 n^{-0.14}]`, locates `K = K_gnm n M_lo (1 / ω)`
   with `n^{1/3} ≤ K ≤ n^{0.87}`, `10^94 + 1 ≤ K`, `K + 1 ≤ n`, and
   `|q_lo * (n / K) - 2 log K| ≤ 1 / 200`, `|q_lo * (n / (K + 1)) - 2 log (K + 1)| ≤ 1 / 200`.
2. **Sparse-Regime Tame-Mass Equivalence (`engine1_tame_mass_single`, `engine1_threshold_and_tame_asymptotics`):**
   Uniformly across the typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
   for EVERY `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`, proves `E[Y_tame] / E[Y_all] → 1` and
   the first-moment unit-step lower bound `exp ((1 / 4) * s * log k) ≤ E[Y_tame(k)] / k!`.
3. **Unified Sparse-Regime Doob-DP Light-Table Bound (`engine1_dp_single`):**
   Instantiates Master Theorem 3.6 (`engine1_doob_dp_bound`) at cutoff
   `ρ_D := max ⌈300 s_max^2 / n⌉ ⌈4 log n⌉` for BOTH Case I bulk (`h = 0, n' = n`) and
   Case II heterogeneous residual (`0 < 2 * h ≤ n`, `n' = n - h`).
4. **Unconditional Engine 1 Region I Asymptotic Closure (`engine1_regionI_asymptotic`):**
   Combines `gnm_secondMomentRegion_le_of_profile_avg`, `gnm_pair_ratio_le_tangent_envelope`,
   `hypergeom_poisson_mgf_cancellation_sharp`, and `engine1_dp_single` (Case I) to prove
   `R_I ≤ 1 + 1 / log n` uniformly across `[M_-, M_+]`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Sparse-Regime Threshold Location & Tame-Profile Mass Equivalence -/

set_option maxHeartbeats 800000 in
/-- **Deterministic Threshold Location for `K = K_gnm n M_lo (1 / ω)` in the Engine 1 Regime:**
For any `p_lo ∈ [(1/2) n^{-2/3} (log n)^2, 2 n^{-0.14}]`, locates `K` with `n^{1/3} ≤ K ≤ n^{0.87}`
and pins `q_lo * (n / K)` and `q_lo * (n / (K + 1))` within `1 / 200` of `2 log K` / `2 log (K + 1)`. -/
theorem engine1_K_bounds_single {n M_lo : ℕ} {ω : ℝ}
    (hn : 10000 ≤ n) (hM_pos : 1 ≤ M_lo) (hM_lt : M_lo < n.choose 2)
    (hω_lo : 2 ≤ ω) (hω_hi : ω ≤ Real.log (n : ℝ))
    (hlogn : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hloglog : Real.log (Real.log (n : ℝ)) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ))
    (hp_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M_lo : ℝ) / (n.choose 2 : ℝ))
    (hp_hi : (M_lo : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ))) :
    let p_lo : ℝ := (M_lo : ℝ) / (n.choose 2 : ℝ)
    let q_lo : ℝ := -Real.log (1 - p_lo)
    let K := K_gnm n M_lo (1 / ω)
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ)
    ∧ (K : ℝ) ≤ (n : ℝ) ^ (87 / 100 : ℝ)
    ∧ (10 : ℕ) ^ 94 + 1 ≤ K
    ∧ K + 1 ≤ n
    ∧ |q_lo * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 1 / 200
    ∧ |q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) - 2 * Real.log ((K + 1 : ℕ) : ℝ)| ≤ 1 / 200 := by
  intro p_lo q_lo K
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hp_pos : 0 < p_lo := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hn14_small : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num)))
  have hp_le_small : p_lo ≤ 1 / 50000 := by linarith only [hp_hi, hn14_small]
  have hq_ge_p : p_lo ≤ q_lo := by
    dsimp only [q_lo]; linarith only [log_one_sub_le (show p_lo < 1 by linarith only [hp_le_small])]
  have hq_le_2p : q_lo ≤ p_lo + p_lo ^ 2 := by
    dsimp only [q_lo]; linarith only [le_log_one_sub_quad hp_pos.le (show p_lo ≤ 1 / 2 by linarith only [hp_le_small])]
  have hq_pos : 0 < q_lo := lt_of_lt_of_le hp_pos hq_ge_p
  have hq_le_small : q_lo ≤ 1 / 40000 := by nlinarith only [hq_le_2p, hp_le_small, hp_pos]
  have hq_le_3rpow : q_lo ≤ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
    nlinarith only [hq_le_2p, hp_le_small, hp_pos, hp_hi]
  have hη1 : 1 / ω ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  have hKspec := K_gnm_spec (n := n) (m := M_lo) (η := 1 / ω) (by omega) hM_lt.le hη1
  have hK1 : 1 ≤ K := hKspec.1
  have hKn : K ≤ n := hKspec.2.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  -- Step 1: Upper bound on `q_lo * (n / K)` via `Z_all_gnm_le_jensen`:
  have hjensen := Z_all_gnm_le_jensen (n := n) (m := M_lo) (k := K) hK1 (by omega) hM_lt
  dsimp only at hjensen
  have hZ_ge : 1 / ω ≤ Real.exp ((n : ℝ) * (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2)) :=
    le_trans hKspec.2.2.1 hjensen
  have hlog_jen : -Real.log ω ≤ (n : ℝ) * (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2) := by
    have h := Real.log_le_log (by positivity : 0 < 1 / ω) hZ_ge
    rwa [Real.log_exp, one_div, Real.log_inv] at h
  have hlogω_small : 2 * Real.log ω / (n : ℝ) ≤ 1 / 10000 := by
    rw [div_le_iff₀ hn_pos]
    have hlogω : Real.log ω ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (by linarith only [hω_lo]) hω_hi
    have hlog_n_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
    have h999 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
      le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (999 / 1000 : ℝ) (by norm_num))
    have hmul : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (999 / 1000 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hlogω, hloglog, hlog_n_le, h999, hmul, hrpow_pos (1 / 1000 : ℝ)]
  have hqs_K_ub : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 2 * Real.log (K : ℝ) + 1 / 1000 := by
    have h1 : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 2 * Real.log (K : ℝ) + q_lo + 2 * Real.log ω / (n : ℝ) := by
      have h2 := (div_le_iff₀ hn_pos).mpr (by linarith only [hlog_jen] :
        -Real.log ω ≤ (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2) * (n : ℝ))
      have hrew : -Real.log ω / (n : ℝ) = -(Real.log ω / (n : ℝ)) := by ring
      have hrew2 : 2 * Real.log ω / (n : ℝ) = 2 * (Real.log ω / (n : ℝ)) := by ring
      linarith only [h2, hrew, hrew2]
    linarith only [h1, hq_le_small, hlogω_small]
  -- Deduce `n^{1/3} ≤ K` and `10^94 + 1 ≤ K`!
  have hK_ge_rpow : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have hnk_le : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by linarith only [hqs_K_ub, hlogK_le, hlogn]
      have h2 : (n : ℝ) / (K : ℝ) ≤ 3 * Real.log (n : ℝ) / q_lo := (le_div_iff₀ hq_pos).mpr (by linarith only [h1])
      have hq_lo_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ q_lo := le_trans hp_lo hq_ge_p
      have h3 : 3 * Real.log (n : ℝ) / q_lo ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq_lo_ge
      have h4 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
          = (6 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        field_simp [hlogn_pos.ne', (hrpow_pos (2 / 3 : ℝ)).ne']; ring
      have h5 : 6 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
      have h6 : (6 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        nlinarith only [h5, hrpow_pos (2 / 3 : ℝ)]
      linarith only [h2, h3, h4, h6]
    have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 := (div_le_iff₀ hK_pos).mp hnk_le
    nlinarith only [h1, hmul, hrpow_pos (2 / 3 : ℝ)]
  have hK94 : (10 : ℕ) ^ 94 + 1 ≤ K := by
    have hpow : ((10 : ℝ) ^ 6) ^ (333 : ℕ) ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (333 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hn001 333
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (333 : ℕ) = (n : ℝ) ^ (333 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h10 : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ ((10 : ℝ) ^ 6) ^ (333 : ℕ) :=
      le_trans (by norm_num : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ ((10 : ℝ) ^ 6) ^ (16 : ℕ))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hK_ge : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ (K : ℝ) :=
      le_trans h10 (le_trans hpow (by rw [hrw]; exact le_trans (hrpow_mono _ _ (by norm_num)) hK_ge_rpow))
    exact_mod_cast hK_ge
  -- Step 2: Upper bound on `K` (and lower bound on `q_lo * (n / (K + 1))`) via `Z_all_gnm_ge_equitable`!
  set L_nq : ℝ := Real.log ((n : ℝ) * q_lo)
  have hnq_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) * q_lo := by
    have hsp : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hlog2_ge2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have h1 := mul_le_mul_of_nonneg_left (le_trans hp_lo hq_ge_p) hn_pos.le
    have h2 : (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = (n : ℝ) ^ (1 / 3 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 2) := by rw [← hsp]; ring
    nlinarith only [h1, h2, hlog2_ge2, hrpow_pos (1 / 3 : ℝ)]
  have hnq_le : (n : ℝ) * q_lo ≤ (n : ℝ) ^ (87 / 100 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hq_le_3rpow hn_pos.le
    have hsp : (n : ℝ) * (3 * (n : ℝ) ^ (-(14 / 100 : ℝ))) = 3 * (n : ℝ) ^ (86 / 100 : ℝ) := by
      have : (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (86 / 100 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith only [this, show (n : ℝ) * (3 * (n : ℝ) ^ (-(14 / 100 : ℝ))) = 3 * ((n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ))) by ring]
    have hsp2 : (n : ℝ) ^ (87 / 100 : ℝ) = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 100 : ℝ) (by norm_num)))
    nlinarith only [h1, hsp, hsp2, h3, hrpow_pos (86 / 100 : ℝ)]
  have hLnq_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ L_nq := by
    dsimp only [L_nq]; have h := Real.log_le_log (hrpow_pos _) hnq_ge; rwa [Real.log_rpow hn_pos] at h
  have hLnq_le : L_nq ≤ Real.log (n : ℝ) := by
    dsimp only [L_nq]
    exact Real.log_le_log (mul_pos hn_pos hq_pos) (by nlinarith only [hq_le_small, hn_pos])
  have hLnq_pos : 0 < L_nq := by linarith only [hLnq_ge, hlogn]
  have hlog2L_le : Real.log (2 * L_nq) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (2 * L_nq) ≤ Real.log (2 * Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith only [hLnq_pos]) (by linarith only [hLnq_le])
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogn_pos)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hlog2, hloglog, hlogn]
  set s_test : ℝ := (2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500) / q_lo
  have hs_test_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) / q_lo ≤ s_test := by
    dsimp only [s_test]
    exact div_le_div_of_nonneg_right (by linarith only [hLnq_ge, hlog2L_le, hlogn]) hq_pos.le
  have hs_test_le : s_test ≤ 2 * L_nq / q_lo := by
    dsimp only [s_test]
    have hlog2L_nn : 0 ≤ Real.log (2 * L_nq) := Real.log_nonneg (by linarith only [hLnq_ge, hlogn])
    exact div_le_div_of_nonneg_right (by linarith only [hlog2L_nn]) hq_pos.le
  have hs_test_pos : 0 < s_test := lt_of_lt_of_le (by positivity) hs_test_ge
  have hs_test_ge_rpow : (n : ℝ) ^ (14 / 100 : ℝ) ≤ s_test := by
    have h1 : (6 / 10 : ℝ) * Real.log (n : ℝ) / (3 * (n : ℝ) ^ (-(14 / 100 : ℝ))) ≤ (6 / 10 : ℝ) * Real.log (n : ℝ) / q_lo :=
      div_le_div_of_nonneg_left (by positivity) hq_pos hq_le_3rpow
    have h2 : (6 / 10 : ℝ) * Real.log (n : ℝ) / (3 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
        = ((2 / 10 : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (14 / 100 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [(hrpow_pos (14 / 100 : ℝ)).ne']; ring
    have h3 : (1 : ℝ) ≤ (2 / 10 : ℝ) * Real.log (n : ℝ) := by linarith only [hlogn]
    nlinarith only [hs_test_ge, h1, h2, h3, hrpow_pos (14 / 100 : ℝ)]
  have hs_test_rpow : s_test ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have hq_lo_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ q_lo := le_trans hp_lo hq_ge_p
    have h1 : 2 * L_nq / q_lo ≤ 2 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
      refine le_trans (div_le_div_of_nonneg_right (show 2 * L_nq ≤ 2 * Real.log (n : ℝ) by linarith only [hLnq_le]) hq_pos.le) ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hq_lo_ge
    have h2 : 2 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 4 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (hrpow_pos (2 / 3 : ℝ)).ne']; ring
    linarith only [hs_test_le, h1, h2]
  have hs_test_le_n23 : s_test ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h4 : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
    have h1 : 4 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (4 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
    nlinarith only [hs_test_rpow, h4, h1, hrpow_pos (2 / 3 : ℝ)]
  set k_hi := Nat.ceil ((n : ℝ) / s_test)
  have hk_hi_ge : (n : ℝ) / s_test ≤ (k_hi : ℝ) := Nat.le_ceil _
  have hk_hi_le : (k_hi : ℝ) ≤ (n : ℝ) / s_test + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk_hi_ge_nq : (n : ℝ) * q_lo / (2 * L_nq) ≤ (k_hi : ℝ) := by
    have h1 : (n : ℝ) * q_lo / (2 * L_nq) = (n : ℝ) / (2 * L_nq / q_lo) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hLnq_pos]
    rw [h1]
    exact le_trans (div_le_div_of_nonneg_left hn_pos.le hs_test_pos hs_test_le) hk_hi_ge
  have hn_div_stest_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) / s_test := by
    rw [le_div_iff₀ hs_test_pos]
    have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hs_test_le_n23, hmul, hrpow_pos (1 / 3 : ℝ)]
  have hk_hi_pos : 1 ≤ k_hi := by
    have h1 : (1 : ℝ) ≤ (k_hi : ℝ) :=
      le_trans (Real.one_le_rpow hn_ge1 (by norm_num)) (le_trans hn_div_stest_ge hk_hi_ge)
    exact_mod_cast h1
  have hk_hi_le_rpow : (k_hi : ℝ) ≤ (n : ℝ) ^ (87 / 100 : ℝ) := by
    have h1 : (n : ℝ) / s_test ≤ (n : ℝ) ^ (86 / 100 : ℝ) := by
      rw [div_le_iff₀ hs_test_pos]
      have hmul : (n : ℝ) ^ (86 / 100 : ℝ) * (n : ℝ) ^ (14 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_test_ge_rpow, hmul, hrpow_pos (86 / 100 : ℝ)]
    have hsp : (n : ℝ) ^ (87 / 100 : ℝ) = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 100 : ℝ) (by norm_num)))
    have h86 : (1 : ℝ) ≤ (n : ℝ) ^ (86 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    nlinarith only [hk_hi_le, h1, hsp, h2, h86]
  have hs_test_ge10 : 10 ≤ s_test :=
    le_trans (by norm_num) (le_trans hn001 (le_trans (hrpow_mono (1 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num)) hs_test_ge_rpow))
  have hk_hi_le_n : k_hi + 1 ≤ n := by
    have h1 : (n : ℝ) / s_test ≤ (n : ℝ) / 10 :=
      div_le_div_of_nonneg_left hn_pos.le (by norm_num) hs_test_ge10
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum : ((k_hi + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith only [hk_hi_le, h1, hnR]
    exact_mod_cast hsum
  -- Apply `Z_all_gnm_ge_equitable` at `k_hi` to prove `1 ≤ Z_all_gnm n M_lo k_hi`, hence `K ≤ k_hi`!
  have hs_hi_le : (n : ℝ) / (k_hi : ℝ) ≤ s_test := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk_hi_pos)]
    have := (div_le_iff₀ hs_test_pos).mp hk_hi_ge
    linarith only [this]
  have hFeq_le : (equitableMonoPairs n k_hi : ℝ) ≤ (n : ℝ) * (s_test + 1) / 2 := by
    set b := n / k_hi
    set r := n % k_hi
    have hb_le : (b : ℝ) ≤ (n : ℝ) / (k_hi : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk_hi_pos)]; exact_mod_cast Nat.div_mul_le_self n k_hi
    have hch1 : 2 * (b.choose 2) = b * (b - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
    have hch2 : 2 * ((b + 1).choose 2) = (b + 1) * b := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
      have hev : Even ((b + 1) * b) := by rw [mul_comm]; exact Nat.even_mul_succ_self b
      exact Nat.div_mul_cancel hev.two_dvd
    have hnat : 2 * equitableMonoPairs n k_hi ≤ n * (b + 1) := by
      unfold equitableMonoPairs
      change 2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2) ≤ n * (b + 1)
      have h1 : 2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2)
          = (k_hi - r) * (b * (b - 1)) + r * ((b + 1) * b) := by
        have ha : 2 * ((k_hi - r) * b.choose 2) = (k_hi - r) * (2 * b.choose 2) := by ring
        have hb' : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
        rw [mul_add, ha, hb', hch1, hch2]
      have hsum_eq : (k_hi - r) * b + r * (b + 1) = n := by
        have hr_lt : r < k_hi := Nat.mod_lt n hk_hi_pos
        have hdiv : k_hi * b + r = n := by have := Nat.div_add_mod n k_hi; omega
        have hkr : (k_hi - r) + r = k_hi := by omega
        calc (k_hi - r) * b + r * (b + 1) = ((k_hi - r) + r) * b + r := by ring
          _ = k_hi * b + r := by rw [hkr]
          _ = n := hdiv
      have hA : (k_hi - r) * (b * (b - 1)) ≤ ((k_hi - r) * b) * (b + 1) := by
        have : (k_hi - r) * (b * (b - 1)) = ((k_hi - r) * b) * (b - 1) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le b 1) (Nat.le_succ b))
      have hB : r * ((b + 1) * b) ≤ (r * (b + 1)) * (b + 1) := by
        have : r * ((b + 1) * b) = (r * (b + 1)) * b := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ b)
      calc
        2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2)
            = (k_hi - r) * (b * (b - 1)) + r * ((b + 1) * b) := h1
        _ ≤ ((k_hi - r) * b) * (b + 1) + (r * (b + 1)) * (b + 1) := Nat.add_le_add hA hB
        _ = ((k_hi - r) * b + r * (b + 1)) * (b + 1) := by ring
        _ = n * (b + 1) := by rw [hsum_eq]
    have hR : 2 * (equitableMonoPairs n k_hi : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hnat
    have hmul : (n : ℝ) * ((b : ℝ) + 1) ≤ (n : ℝ) * (s_test + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb_le, hs_hi_le]) hn_pos.le
    linarith only [hR, hmul]
  have hFeq_div_N : (equitableMonoPairs n k_hi : ℝ) / (N : ℝ) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
    rw [div_le_iff₀ hN_pos]
    have hst1 : s_test + 1 ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith only [hs_test_le_n23, hs_test_ge10]
    have h1 : (n : ℝ) * (s_test + 1) / 2 ≤ (n : ℝ) ^ (5 / 3 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hst1 hn_pos.le
      have hrw : (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (5 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith only [hmul, hrw]
    have h2 : (n : ℝ) ^ (5 / 3 : ℝ) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ)) * ((n : ℝ) ^ 2 / 4) := by
      have hmul : (n : ℝ) ^ (-(3 / 10 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (17 / 10 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have hsp : (n : ℝ) ^ (17 / 10 : ℝ) = (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (5 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 30 : ℝ) (by norm_num)))
      nlinarith only [hmul, hsp, h4, hrpow_pos (5 / 3 : ℝ)]
    have h3 := mul_le_mul_of_nonneg_left hN_ge (hrpow_pos (-(3 / 10 : ℝ))).le
    linarith only [hFeq_le, h1, h2, h3]
  have hn30_small : (n : ℝ) ^ (-(3 / 10 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (3 / 10 : ℝ) (by norm_num)))
  have hMF_lt : M_lo + equitableMonoPairs n k_hi < N := by
    have hM_le : (M_lo : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp hp_le_small; linarith only [this, hN_pos]
    have hF_le : (equitableMonoPairs n k_hi : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp (le_trans hFeq_div_N hn30_small); linarith only [this, hN_pos]
    have hsum : ((M_lo + equitableMonoPairs n k_hi : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith only [hM_le, hF_le, hN_pos]
    exact_mod_cast hsum
  have hZ_khi_ge1 : 1 ≤ Z_all_gnm n M_lo k_hi := by
    have heq := Z_all_gnm_ge_equitable (n := n) (M := M_lo) (k := k_hi) (by omega) hk_hi_pos (by omega) hMF_lt
    refine le_trans ?_ heq
    conv_lhs => rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    set F_eq := equitableMonoPairs n k_hi
    set p_eff := (M_lo : ℝ) / ((N - F_eq : ℕ) : ℝ)
    set q_eff := -Real.log (1 - p_eff)
    have hNFeq_ge : (1 - (n : ℝ) ^ (-(3 / 10 : ℝ))) * (N : ℝ) ≤ ((N - F_eq : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have := (div_le_iff₀ hN_pos).mp hFeq_div_N
      linarith only [this]
    have hNFeq_pos : (0 : ℝ) < ((N - F_eq : ℕ) : ℝ) := by nlinarith only [hNFeq_ge, hn30_small, hN_pos]
    have hp_eff_le : p_eff ≤ p_lo * (1 + 2 * (n : ℝ) ^ (-(3 / 10 : ℝ))) := by
      dsimp only [p_eff, p_lo]
      have h1 : (M_lo : ℝ) / ((N - F_eq : ℕ) : ℝ) ≤ (M_lo : ℝ) / ((1 - (n : ℝ) ^ (-(3 / 10 : ℝ))) * (N : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by nlinarith only [hn30_small, hN_pos]) hNFeq_ge
      have hinv : 1 / (1 - (n : ℝ) ^ (-(3 / 10 : ℝ))) ≤ 1 + 2 * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
        rw [div_le_iff₀ (by linarith only [hn30_small])]
        nlinarith only [hn30_small, hrpow_pos (-(3 / 10 : ℝ))]
      have hrew : (M_lo : ℝ) / ((1 - (n : ℝ) ^ (-(3 / 10 : ℝ))) * (N : ℝ))
          = ((M_lo : ℝ) / (N : ℝ)) * (1 / (1 - (n : ℝ) ^ (-(3 / 10 : ℝ)))) := by
        rw [div_mul_div_comm, mul_one, mul_comm (N : ℝ)]
      rw [hrew] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hinv hp_pos.le)
    have hq_diff : q_eff - q_lo ≤ 4 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
      have hp_eff_lt1 : p_eff ≤ 1 / 2 := by nlinarith only [hp_eff_le, hp_le_small, hn30_small, hp_pos]
      have h1m_pos : 0 < 1 - p_eff := by linarith only [hp_eff_lt1]
      have h1mlo_pos : 0 < 1 - p_lo := by linarith only [hp_le_small]
      have hsub : q_eff - q_lo = -Real.log ((1 - p_eff) / (1 - p_lo)) := by
        dsimp only [q_eff, q_lo]; rw [Real.log_div (ne_of_gt h1m_pos) (ne_of_gt h1mlo_pos)]; ring
      rw [hsub]
      have hratio_eq : (1 - p_eff) / (1 - p_lo) = 1 - (p_eff - p_lo) / (1 - p_lo) := by
        field_simp [ne_of_gt h1mlo_pos]; ring
      rw [hratio_eq]
      have hdp_nn : 0 ≤ (p_eff - p_lo) / (1 - p_lo) := by
        have hpe_ge : p_lo ≤ p_eff := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNFeq_pos (by exact_mod_cast Nat.sub_le N F_eq)
        exact div_nonneg (by linarith only [hpe_ge]) h1mlo_pos.le
      have hdp_le : (p_eff - p_lo) / (1 - p_lo) ≤ 3 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
        rw [div_le_iff₀ h1mlo_pos]
        have h23 : 2 / 3 ≤ 1 - p_lo := by linarith only [hp_le_small]
        have h1 : p_eff - p_lo ≤ 2 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by nlinarith only [hp_eff_le]
        have h2 : 2 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) ≤ 3 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) * (1 - p_lo) := by
          have hmul := mul_le_mul_of_nonneg_left h23 (show 0 ≤ 3 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) by positivity)
          linarith only [hmul]
        linarith only [h1, h2]
      have hdp_half : (p_eff - p_lo) / (1 - p_lo) ≤ 1 / 3 := by
        nlinarith only [hdp_le, hp_le_small, hn30_small, hp_pos, hrpow_pos (-(3 / 10 : ℝ))]
      have hql := le_log_one_sub_quad hdp_nn (by linarith only [hdp_half])
      nlinarith only [hql, hdp_nn, hdp_le, hdp_half]
    have hqeff_s : q_eff * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ L_nq - Real.log (2 * L_nq) - 1 / 1000 + 1 / 5000 := by
      have hq_nn : 0 ≤ q_eff := by
        dsimp only [q_eff]
        have : p_eff ≤ 1 / 2 := by nlinarith only [hp_eff_le, hp_le_small, hn30_small, hp_pos]
        have : 0 ≤ p_eff := by dsimp only [p_eff]; positivity
        linarith only [Real.log_nonpos (show 0 ≤ 1 - p_eff by linarith) (show 1 - p_eff ≤ 1 by linarith)]
      have h1 : q_eff * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ q_eff * (s_test + 1) / 2 := by
        nlinarith only [hs_hi_le, hq_nn]
      have h2 : q_lo * s_test / 2 = L_nq - Real.log (2 * L_nq) - 1 / 1000 := by
        dsimp only [s_test]; field_simp [ne_of_gt hq_pos]; ring
      have h3 : (q_eff - q_lo) * s_test / 2 ≤ 1 / 10000 := by
        have hqs_le : q_lo * s_test ≤ 2 * Real.log (n : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hs_test_le hq_pos.le
          have hcan : q_lo * (2 * L_nq / q_lo) = 2 * L_nq := by field_simp [ne_of_gt hq_pos]
          linarith only [h, hcan, hLnq_le]
        have hps_le : p_lo * s_test ≤ 2 * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hq_ge_p hs_test_pos.le
          linarith only [this, hqs_le]
        have ha : (q_eff - q_lo) * s_test ≤ 4 * (p_lo * s_test) * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hq_diff hs_test_pos.le
          linarith only [this, show 4 * p_lo * (n : ℝ) ^ (-(3 / 10 : ℝ)) * s_test = 4 * (p_lo * s_test) * (n : ℝ) ^ (-(3 / 10 : ℝ)) by ring]
        have hlog_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ)) = (n : ℝ) ^ (-(299 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h299 : (n : ℝ) ^ (-(299 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (299 / 1000 : ℝ) (by norm_num)))
        have hb : 4 * (p_lo * s_test) * (n : ℝ) ^ (-(3 / 10 : ℝ)) ≤ 8 * (n : ℝ) ^ (-(299 / 1000 : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_right (le_trans hps_le (by linarith only [hlog_r] : 2 * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 1000 : ℝ))) (hrpow_pos (-(3 / 10 : ℝ))).le
          nlinarith only [hmul, hsp]
        linarith only [ha, hb, h299]
      have h4 : q_eff / 2 ≤ 1 / 10000 := by nlinarith only [hq_diff, hq_le_small, hp_le_small, hn30_small, hp_pos]
      have hsplit : q_eff * (s_test + 1) / 2 = q_lo * s_test / 2 + (q_eff - q_lo) * s_test / 2 + q_eff / 2 := by ring
      linarith only [h1, h2, h3, h4, hsplit]
    have hlog_khi_ge : L_nq - Real.log (2 * L_nq) ≤ Real.log (k_hi : ℝ) := by
      have h1 := Real.log_le_log (div_pos (mul_pos hn_pos hq_pos) (by linarith only [hLnq_pos])) hk_hi_ge_nq
      rw [Real.log_div (ne_of_gt (mul_pos hn_pos hq_pos)) (by linarith only [hLnq_pos])] at h1
      exact h1
    have hpen_le : (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) ≤ (n : ℝ) * (1 / 5000) := by
      have hk_ub : (k_hi : ℝ) ≤ 2 * (n : ℝ) / s_test := by
        have h1 : 1 ≤ (n : ℝ) / s_test :=
          le_trans (Real.one_le_rpow hn_ge1 (by norm_num)) hn_div_stest_ge
        have hrew : 2 * (n : ℝ) / s_test = 2 * ((n : ℝ) / s_test) := by ring
        linarith only [hk_hi_le, h1, hrew]
      have hdiv : (2 * Real.log (n : ℝ) + 5) / s_test ≤ 1 / 10000 := by
        rw [div_le_iff₀ hs_test_pos]
        have h1 : 2 * Real.log (n : ℝ) + 5 ≤ 3 * Real.log (n : ℝ) := by linarith only [hlogn]
        have hlog_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) ^ (14 / 100 : ℝ) = (n : ℝ) ^ (139 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h139 : (30000 : ℝ) ≤ (n : ℝ) ^ (139 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (139 / 1000 : ℝ) (by norm_num)))
        nlinarith only [h1, hlog_r, hsp, h139, hs_test_ge_rpow, hrpow_pos (1 / 1000 : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right hk_ub (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn])
      have h3 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * (n : ℝ) by positivity)
      linarith only [h2, h3, show 2 * (n : ℝ) / s_test * (2 * Real.log (n : ℝ) + 5)
          = 2 * (n : ℝ) * ((2 * Real.log (n : ℝ) + 5) / s_test) by ring]
    nlinarith only [hqeff_s, hlog_khi_ge, hpen_le, hn_pos]
  have hK_le_khi : K ≤ k_hi := by
    by_contra hgt; push Not at hgt
    have hlt := hKspec.2.2.2 k_hi hk_hi_pos hgt
    linarith only [hZ_khi_ge1, hlt, hη1]
  have hK_le_rpow : (K : ℝ) ≤ (n : ℝ) ^ (87 / 100 : ℝ) :=
    le_trans (by exact_mod_cast hK_le_khi) hk_hi_le_rpow
  have hK1_le_n : K + 1 ≤ n := by omega
  -- Step 3: Lower bound on `q_lo * (n / (K + 1))`!
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hlog_K1_ub : Real.log ((K + 1 : ℕ) : ℝ) ≤ L_nq - Real.log (2 * L_nq) + 1 / 1000 := by
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / s_test + 2 := by
      have : (K : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast hK_le_khi
      push_cast; linarith only [this, hk_hi_le]
    have hns_le : (n : ℝ) / s_test ≤ (1 + 1 / 10000) * ((n : ℝ) * q_lo / (2 * L_nq)) := by
      have hden_ge : (1 - 1 / 2000) * (2 * L_nq) ≤ 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 := by
        linarith only [hlog2L_le, hLnq_ge, hlogn]
      have hdiv := div_le_div_of_nonneg_left (mul_pos hn_pos hq_pos).le
        (by linarith only [hLnq_pos] : 0 < (1 - 1 / 2000) * (2 * L_nq)) hden_ge
      have hrew1 : (n : ℝ) / s_test = (n : ℝ) * q_lo / (2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500) := by
        dsimp only [s_test]; field_simp [ne_of_gt hq_pos]
      have hrew2 : (n : ℝ) * q_lo / ((1 - 1 / 2000) * (2 * L_nq))
          = (1 / (1 - 1 / 2000)) * ((n : ℝ) * q_lo / (2 * L_nq)) := by ring
      have hcoef : (1 : ℝ) / (1 - 1 / 2000) ≤ 1 + 1 / 10000 + 1 / 1000 := by norm_num
      have hcoef2 : (1 : ℝ) / (1 - 1 / 2000) ≤ 1 + 1 / 1500 := by norm_num
      -- Tighter: use `hlog2L_le` directly!
      have hden_ge2 : (1 - 1 / 20000) * (2 * L_nq) ≤ 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 := by
        have h1 : Real.log (2 * L_nq) ≤ (1 / 30000 : ℝ) * L_nq := by
          have : Real.log (2 * L_nq) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ) + 1 := by
            have ha : Real.log (2 * L_nq) ≤ Real.log (2 * Real.log (n : ℝ)) :=
              Real.log_le_log (by linarith only [hLnq_pos]) (by linarith only [hLnq_le])
            rw [Real.log_mul (by norm_num) (ne_of_gt hlogn_pos)] at ha
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith only [ha, hlog2, hloglog]
          linarith only [this, hLnq_ge, hlogn]
        linarith only [h1, hLnq_ge, hlogn]
      have hdiv2 := div_le_div_of_nonneg_left (mul_pos hn_pos hq_pos).le
        (by linarith only [hLnq_pos] : 0 < (1 - 1 / 20000) * (2 * L_nq)) hden_ge2
      have hrew3 : (n : ℝ) * q_lo / ((1 - 1 / 20000) * (2 * L_nq))
          = (1 / (1 - 1 / 20000)) * ((n : ℝ) * q_lo / (2 * L_nq)) := by ring
      have hcoef3 : (1 : ℝ) / (1 - 1 / 20000) ≤ 1 + 1 / 10000 := by norm_num
      have hpos_rhs : 0 ≤ (n : ℝ) * q_lo / (2 * L_nq) := by positivity
      linarith only [hdiv2, hrew1, hrew3, mul_le_mul_of_nonneg_right hcoef3 hpos_rhs]
    have h2_le : 2 ≤ (1 / 10000) * ((n : ℝ) * q_lo / (2 * L_nq)) := by
      have h1 : (n : ℝ) ^ (1 / 3 : ℝ) / (2 * Real.log (n : ℝ)) ≤ (n : ℝ) * q_lo / (2 * L_nq) := by
        have ha := div_le_div_of_nonneg_right hnq_ge (show 0 ≤ 2 * L_nq by linarith only [hLnq_pos])
        have hb := div_le_div_of_nonneg_left (hrpow_pos (1 / 3 : ℝ)).le (by linarith only [hLnq_pos])
          (show 2 * L_nq ≤ 2 * Real.log (n : ℝ) by linarith only [hLnq_le])
        linarith only [ha, hb]
      have hlog_sm : 40000 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have hlr : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hbig : (40000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 3 - 1 / 1000 : ℝ) (by norm_num)))
        nlinarith only [hlr, hsp, hbig, hrpow_pos (1 / 1000 : ℝ)]
      have hge : 20000 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (2 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hlog_sm]
      linarith only [h1, hge]
    have hK1_ub2 : ((K + 1 : ℕ) : ℝ) ≤ (1 + 1 / 1000) * ((n : ℝ) * q_lo / (2 * L_nq)) := by
      have hpos_rhs : 0 ≤ (n : ℝ) * q_lo / (2 * L_nq) := by positivity
      linarith only [hK1_le, hns_le, h2_le, hpos_rhs]
    have hlog := Real.log_le_log hK1_pos hK1_ub2
    rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos (mul_pos hn_pos hq_pos) (by linarith only [hLnq_pos]))),
        Real.log_div (ne_of_gt (mul_pos hn_pos hq_pos)) (by linarith only [hLnq_pos])] at hlog
    have hlog1 : Real.log (1 + 1 / 1000 : ℝ) ≤ 1 / 1000 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1000)]
    linarith only [hlog, hlog1]
  have hqs_K1_lb : 2 * Real.log ((K + 1 : ℕ) : ℝ) - 1 / 200 ≤ q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
    have hq_st : q_lo * s_test = 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 := by
      dsimp only [s_test]; field_simp [ne_of_gt hq_pos]
    have h2_tiny : 2 ≤ (1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test) := by
      have hlr : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
      have hsp : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hbig1 : (20000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 3 - 1 / 1000 : ℝ) (by norm_num)))
      have hbig : 20000 * Real.log (n : ℝ) ≤ (n : ℝ) / s_test := by
        nlinarith only [hn_div_stest_ge, hlr, hsp, hbig1, hrpow_pos (1 / 1000 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 1 / (10000 * Real.log (n : ℝ)) by positivity)
      have hcan : 1 / (10000 * Real.log (n : ℝ)) * (20000 * Real.log (n : ℝ)) = 2 := by
        field_simp [ne_of_gt hlogn_pos]; ring
      linarith only [hmul, hcan]
    have hk_ub2 : ((K + 1 : ℕ) : ℝ) ≤ (1 + 1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test) := by
      have : (K : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast hK_le_khi
      have hk_ub0 : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / s_test + 2 := by push_cast; linarith only [this, hk_hi_le]
      linarith only [hk_ub0, h2_tiny]
    have hdiv_ge2 : (1 - 1 / (10000 * Real.log (n : ℝ))) * s_test ≤ (n : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hK1_pos]
      have hpos_l : 0 ≤ 1 - 1 / (10000 * Real.log (n : ℝ)) := by
        have : 1 / (10000 * Real.log (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hlogn]
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hk_ub2 (mul_nonneg hpos_l hs_test_pos.le)
      have hrew : (1 - 1 / (10000 * Real.log (n : ℝ))) * s_test
            * ((1 + 1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test))
          = (1 - (1 / (10000 * Real.log (n : ℝ))) ^ 2) * (n : ℝ) := by
        field_simp [ne_of_gt hs_test_pos]; ring
      rw [hrew] at hmul
      nlinarith only [hmul, hn_pos, sq_nonneg (1 / (10000 * Real.log (n : ℝ)))]
    have hmul_q := mul_le_mul_of_nonneg_left hdiv_ge2 hq_pos.le
    have hrew_q : q_lo * ((1 - 1 / (10000 * Real.log (n : ℝ))) * s_test)
        = (1 - 1 / (10000 * Real.log (n : ℝ))) * (q_lo * s_test) := by ring
    rw [hrew_q, hq_st] at hmul_q
    have hrem : (1 / (10000 * Real.log (n : ℝ))) * (2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500) ≤ 1 / 5000 := by
      have h1 : 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 ≤ 2 * Real.log (n : ℝ) := by
        have hnn : 0 ≤ Real.log (2 * L_nq) := Real.log_nonneg (by linarith only [hLnq_ge, hlogn])
        linarith only [hLnq_le, hnn]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (10000 * Real.log (n : ℝ)) by positivity)
      have hcan : 1 / (10000 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) = 1 / 5000 := by
        field_simp [ne_of_gt hlogn_pos]; ring
      linarith only [h2, hcan]
    linarith only [hmul_q, hrem, hlog_K1_ub]
  have hK_le_K1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) := Real.log_le_log hK_pos hK_le_K1
  have hdiv_anti : (n : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) :=
    div_le_div_of_nonneg_left hn_pos.le hK_pos hK_le_K1
  have hqs_K1_ub : q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ 2 * Real.log ((K + 1 : ℕ) : ℝ) + 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hdiv_anti hq_pos.le
    linarith only [this, hqs_K_ub, hlog_mono]
  have hqs_K_lb : 2 * Real.log (K : ℝ) - 1 / 200 ≤ q_lo * ((n : ℝ) / (K : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hdiv_anti hq_pos.le
    linarith only [this, hqs_K1_lb, hlog_mono]
  refine ⟨hK_ge_rpow, hK_le_rpow, hK94, hK1_le_n,
    abs_le.mpr ⟨by linarith only [hqs_K_lb], by linarith only [hqs_K_ub]⟩,
    abs_le.mpr ⟨by linarith only [hqs_K1_lb], by linarith only [hqs_K1_ub]⟩⟩

set_option maxHeartbeats 600000 in
/-- **Single-Scale Tame-Profile Mass Equivalence in `G(n, M)` (Engine 1 Sparse Regime):**
Same proof structure as `engine2_tame_mass_single`, relaxed to `(1 / 2) * log n ≤ q_M * s`
so it covers the full Engine 1 sparse range down to `p = n^{-2/3} (log n)^2`. -/
theorem engine1_tame_mass_single {n M k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM_pos : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hlogn : 100 ≤ Real.log (n : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hq_small : -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / (25000 : ℝ) ^ 2)
    (hs_lo : 200 / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 100)
    (hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hσ_small : 1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / 10000)
    (hlogk_ge : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k : ℝ))
    (hhigh : Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hl2_tail : 1000 * Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (92 / 100 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)))
    (hk_pow_small : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
    ∧ (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
        / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
  intro p_M q_M t_cap L2_cap
  set N := n.choose 2
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set x₀ := Nat.floor ((n : ℝ) * (s - 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hp_le02 : p_M ≤ 1 / 50 := by
    have : 2 / Real.log (n : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith
  have hq_pos : 0 < q_M := by
    dsimp only [q_M]
    linarith [log_one_sub_le (show p_M < 1 by linarith)]
  have h1s_ge : 1 ≤ s := by
    dsimp only [s]; rw [one_le_div hk_pos]; exact_mod_cast hkn
  have hx0_le : (x₀ : ℝ) ≤ (n : ℝ) ^ 2 / 200 := by
    have hfl : (x₀ : ℝ) ≤ (n : ℝ) * (s - 1) / 2 := Nat.floor_le (by nlinarith only [hn_pos, h1s_ge])
    nlinarith only [hfl, hs_hi, hn_pos]
  have hx0_lt_N4 : (x₀ : ℝ) ≤ (N : ℝ) / 4 := by linarith
  have hL2_le : L2_cap ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    dsimp only [L2_cap]
    have hk_eq : (k : ℝ) = (n : ℝ) / s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    have hrew : 2 * (k : ℝ) / q_M = 2 * ((n : ℝ) / (q_M * s)) := by rw [hk_eq]; ring
    rw [hrew]
    have h1 := div_le_div_of_nonneg_left hn_pos.le (by linarith : 0 < (1 / 2 : ℝ) * Real.log (n : ℝ)) hqs_ge
    have h2 : (n : ℝ) / ((1 / 2 : ℝ) * Real.log (n : ℝ)) = 2 * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [h1, h2, show 2 * (2 * (n : ℝ) / Real.log (n : ℝ)) = 4 * (n : ℝ) / Real.log (n : ℝ) by ring]
  have hFhi_sub_le : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    have hL2_nn : 0 ≤ L2_cap / 2 := by dsimp only [L2_cap]; positivity
    have hceil : (Nat.ceil (L2_cap / 2) : ℝ) < L2_cap / 2 + 1 := Nat.ceil_lt_add_one hL2_nn
    have h2 : (2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) / 2)
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at this
        linarith
      linarith
    have h4 : 4 * (n : ℝ) / Real.log (n : ℝ) = 2 * (n : ℝ) / Real.log (n : ℝ) + 2 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hhalf : (4 * (n : ℝ) / Real.log (n : ℝ)) / 2 = 2 * (n : ℝ) / Real.log (n : ℝ) := by ring
    push_cast; linarith
  have hFhi_le_N4 : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 : 4 * (n : ℝ) / Real.log (n : ℝ) ≤ 4 * (n : ℝ) / 100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogn
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hFhi_sub_le, h1, hN_ge, hnR]
  have hM_le_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 := (div_le_iff₀ hN_pos).mp hp_le02; linarith
  have hFmax_lt : x₀ + Nat.ceil (L2_cap / 2) + 1 + M < N := by
    have hsumR : (x₀ : ℝ) + ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) + (M : ℝ) < (N : ℝ) := by linarith
    have hcast : ((x₀ + Nat.ceil (L2_cap / 2) + 1 + M : ℕ) : ℝ) < (N : ℝ) := by push_cast at hsumR ⊢; linarith
    exact_mod_cast hcast
  have hx0_lt : x₀ + M < N := by omega
  set p_eff : ℝ := (M : ℝ) / ((N - x₀ : ℕ) : ℝ)
  set q_eff : ℝ := -Real.log (1 - p_eff)
  have hNx0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - x₀ : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith
  have hNx0_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by linarith
  have hp_eff_ge : p_M ≤ p_eff :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNx0_pos (by exact_mod_cast Nat.sub_le N x₀)
  have hp_eff_le : p_eff ≤ (4 / 3 : ℝ) * p_M := by
    dsimp only [p_eff, p_M]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hNx0_ge
    linarith [show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * ((M : ℝ) / (N : ℝ)) by ring]
  have hq_eff_ge : q_M ≤ q_eff := by
    dsimp only [q_M, q_eff]
    linarith [Real.log_le_log (by linarith : 0 < 1 - p_eff) (by linarith : 1 - p_eff ≤ 1 - p_M)]
  have hq_eff_pos : 0 < q_eff := lt_of_lt_of_le hq_pos hq_eff_ge
  have hq_eff_le : q_eff ≤ 1 / (18000 : ℝ) ^ 2 := by
    have hq_le_2p : q_eff ≤ p_eff + p_eff ^ 2 := by
      have := le_log_one_sub_quad (show 0 ≤ p_eff by linarith) (show p_eff ≤ 1 / 2 by linarith)
      dsimp only [q_eff]; linarith
    have hp_le_qM : p_M ≤ q_M := by dsimp only [q_M]; linarith [log_one_sub_le (show p_M < 1 by linarith)]
    have hsq : p_eff ^ 2 ≤ (3 / 100 : ℝ) * p_eff := by nlinarith only [hp_eff_le, hp_le02, hp_eff_ge, hp_pos]
    have h1 : q_eff ≤ (103 / 100 : ℝ) * ((4 / 3 : ℝ) * q_M) := by nlinarith only [hq_le_2p, hsq, hp_eff_le, hp_le_qM]
    have h2 : (103 / 100 : ℝ) * (4 / 3 : ℝ) * (1 / (25000 : ℝ) ^ 2) ≤ 1 / (18000 : ℝ) ^ 2 := by norm_num
    have hq_small' : q_M ≤ 1 / (25000 : ℝ) ^ 2 := hq_small
    nlinarith only [h1, h2, hq_small']
  have hs_lo' : 200 / q_M ≤ s := hs_lo
  have hs_hi' : s ≤ (n : ℝ) / 100 := hs_hi
  have hs_pos : 0 < s := by linarith
  have hs_lt_n : s < (n : ℝ) := by linarith
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq (by omega : 1 ≤ n) q_eff hs_pos hs_lt_n
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode n hν_pos hq_eff_pos.le
  set σ₀_eff := 1 / Real.sqrt q_eff
  have hσ_eff_le : σ₀_eff ≤ 1 / Real.sqrt q_M :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq_pos) (Real.sqrt_le_sqrt hq_eff_ge)
  have hσ_eff_sq : σ₀_eff ^ 2 = 1 / q_eff := by
    dsimp only [σ₀_eff]; rw [div_pow, one_pow, Real.sq_sqrt hq_eff_pos.le]
  have hs_ge200 : 200 * σ₀_eff ^ 2 ≤ finMean n (tiltedPMF n ν q_eff) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    linarith [show 200 * (1 / q_M) = 200 / q_M by ring]
  have hs_hi_n : finMean n (tiltedPMF n ν q_eff) + (1 / 2) * σ₀_eff ^ 2 ≤ (n : ℝ) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    have h2 : 1 / q_M ≤ (n : ℝ) / 2 := by linarith [show 200 / q_M = 200 * (1 / q_M) by ring]
    linarith
  have hint := tilted_mode_interior_of_mean hν_pos hq_eff_pos hq_eff_le ha₀_le hinc hdec hs_ge200 hs_hi_n
  have hq_eff_10k : q_eff ≤ 1 / 10000 := le_trans hq_eff_le (by norm_num)
  have hm := tiltedPMF_master_lclt_hypotheses hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec hint.1 hint.2
  have hmean_dist : |s - (a₀ : ℝ)| ≤ 240 * σ₀_eff := by
    have := hm.2.2.2.2.1; rw [hν_mean] at this; exact this
  have ha₀_hi4 : a₀ + ⌊4 * σ₀_eff⌋₊ ≤ n := by
    have ha₀_leR : (a₀ : ℝ) ≤ s + 240 * σ₀_eff := by linarith [(abs_le.mp hmean_dist).1]
    have hfl : (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ 4 * σ₀_eff := Nat.floor_le (by positivity)
    have hsumR : (a₀ : ℝ) + (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hsumR
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (by positivity) hlogk_ge
  have htcap_ge : 20000 / ε * σ₀_eff ≤ t_cap := by
    have h1 : (20000 / ε) ^ 2 * (1 / q_eff) ≤ (2 + ε / 4) * Real.log (k : ℝ) / q_M := by
      have hdiv_le : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
      have hcoef : (20000 / ε) ^ 2 ≤ (2 + ε / 4) * Real.log (k : ℝ) := by
        have hrew : (20000 / ε) ^ 2 = 4 * (10 : ℝ) ^ 8 / ε ^ 2 := by ring
        have hsmall : 4 * (10 : ℝ) ^ 8 / ε ^ 2 ≤ (10 : ℝ) ^ 10 / ε ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        have h2ge : 2 ≤ 2 + ε / 4 := by linarith
        nlinarith only [hrew, hsmall, hlogk_ge, h2ge, hlogk_pos]
      have hmul := mul_le_mul hcoef hdiv_le (by positivity) (by positivity)
      linarith [show (2 + ε / 4) * Real.log (k : ℝ) * (1 / q_M) = (2 + ε / 4) * Real.log (k : ℝ) / q_M by ring]
    have hsq_eq : (20000 / ε * σ₀_eff) ^ 2 = (20000 / ε) ^ 2 * (1 / q_eff) := by rw [mul_pow, hσ_eff_sq]
    rw [Real.le_sqrt (by positivity) (by positivity), hsq_eq]; exact h1
  have hσ_eff_ge100 : 100 ≤ σ₀_eff := by
    dsimp only [σ₀_eff]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_eff_pos)]
    have hsq : Real.sqrt q_eff ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  set u₀ := ⌊t_cap - 240 * σ₀_eff⌋₊
  have hu₀_le : 240 * σ₀_eff + (u₀ : ℝ) ≤ t_cap := by
    have hdiff_nn : 0 ≤ t_cap - 240 * σ₀_eff := by
      have : 240 ≤ 20000 / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith only [this, htcap_ge, hσ_eff_ge100]
    linarith [Nat.floor_le hdiff_nn]
  have hu₀_ge : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) - 1 := by
    have hfl : t_cap - 240 * σ₀_eff - 1 ≤ (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (t_cap - 240 * σ₀_eff)]
    have h1 : 240 * σ₀_eff + 2 ≤ (ε / 64) * t_cap := by
      have h242 : 242 * σ₀_eff ≤ (ε / 64) * (20000 / ε * σ₀_eff) := by
        have hrew : (ε / 64) * (20000 / ε * σ₀_eff) = (20000 / 64 : ℝ) * σ₀_eff := by field_simp [ne_of_gt hε0]
        rw [hrew]; linarith
      have hmul := mul_le_mul_of_nonneg_left htcap_ge (show 0 ≤ ε / 64 by positivity)
      linarith
    linarith
  have hu₀_1 : 1 ≤ u₀ := by
    have : (1 : ℝ) ≤ (u₀ : ℝ) := by
      have : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith
    exact_mod_cast this
  have hhigh_eff : Real.sqrt k * σ₀_eff * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (Real.sqrt_nonneg k)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k)
    linarith
  have hL2_eff : 2 * (k : ℝ) / q_eff ≤ L2_cap :=
    div_le_div_of_nonneg_left (by positivity) hq_pos hq_eff_ge
  have htame_prob := tiltedPMF_tame_compl_prob_le hk94 hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec
    hint.1 ha₀_hi4 hhigh_eff hν_mean hu₀_1 hu₀_le hL2_eff
  dsimp only at htame_prob
  have hterm1_le : 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hexp_ge : (1 + ε / 16) * Real.log (k : ℝ) ≤ (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
      have hu₀_sq : ((1 - ε / 64) * t_cap) ^ 2 ≤ (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
        have hnn : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        have hu1 : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) := by linarith
        nlinarith only [hu₀_ge, hu1, hnn]
      have htcap_sq : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hq_pos.le)
      have hcoef : 1 + ε / 16 ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) := by
        have hdiff : (1 - ε / 64) ^ 2 * (1 + ε / 8) - (1 + ε / 16)
            = ε * (1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768) := by ring
        have hinner : 0 ≤ 1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768 := by nlinarith only [hε0, hε2]
        nlinarith only [hdiff, hinner, hε0]
      have h1 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2
          = (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) := by
        rw [mul_pow, htcap_sq]; field_simp [ne_of_gt hq_pos]; ring
      have h2 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2 ≤ (q_eff / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) :=
        mul_le_mul (by linarith only [hq_eff_ge]) hu₀_sq (sq_nonneg _) (by linarith only [hq_eff_pos])
      have h3 : (1 + ε / 16) * Real.log (k : ℝ) ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
      linarith only [h1, h2, h3]
    have hexp_le : Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [hexp_ge])
    have hmul_k : (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) = (k : ℝ) ^ (-(ε / 32 : ℝ)) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have hk1 : (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => lhs; rw [hk1]
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
    have h4_nn : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) := by positivity
    calc
      4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
          ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le h4_nn
      _ = (4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ))) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
            rw [mul_assoc, hmul_k]; ring
      _ ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_pow_small (Real.rpow_nonneg hk_pos.le _)
  have hterm2_le : 1000 * Real.sqrt k * σ₀_eff * (92 / 100 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (show 0 ≤ 1000 * Real.sqrt k by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 92 / 100) k)
    linarith
  set P_tot := sumProb n k (tiltedPMF n ν q_eff) n
  set isTameProf : (Fin k → ℕ) → Prop := fun α =>
    (∀ c : Fin k, |(α c : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
    (∑ c : Fin k, ((α c : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap
  set P_bad := ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ isTameProf (fun c => (α c : ℕ))),
    ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
  have hPtot_pos : 0 < P_tot := htame_prob.1
  have hratio_le : P_bad / P_tot ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith [htame_prob.2]
  have hk_pow_le_half : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
    have hnn : 0 ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := Real.rpow_nonneg hk_pos.le _
    linarith
  have hPbad_lt : P_bad < P_tot := by
    have h1 : P_bad ≤ (1 / 2 : ℝ) * P_tot := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half)
    linarith
  have hgnm := gnm_tame_mass_ratio_bound (n := n) (M := M) (k := k)
    (t_cap := t_cap) (L2_cap := L2_cap) (ν := ν) (by omega) hν_pos (by dsimp only [L2_cap]; positivity)
    hx0_lt hFmax_lt
  dsimp only at hgnm
  have hgnm_res := hgnm.resolve_right (not_le.mpr hPbad_lt)
  set F_hi := x₀ + Nat.ceil (L2_cap / 2) + 1
  set err : ℝ := (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2 / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))
  have herr_le : err ≤ 1 / 2 := by
    have hNFM_ge : (N : ℝ) / 4 ≤ ((N - F_hi - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [F_hi]; push_cast at hFhi_le_N4 ⊢; linarith only [hx0_lt_N4, hFhi_le_N4, hM_le_N4]
    have hdiff_eq : ((F_hi - x₀ : ℕ) : ℝ) = ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) := by
      dsimp only [F_hi]; congr 1; omega
    have hden_ge : (3 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) := by
      have h1 := mul_le_mul hNx0_ge hNFM_ge (by linarith only [hN_pos]) (by linarith only [hNx0_pos])
      linarith only [h1]
    have hnum_le : (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2
        ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) * (16 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) := by
      have hM_le : (M : ℝ) ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hp_hi
      have hsq : ((F_hi - x₀ : ℕ) : ℝ) ^ 2 ≤ (4 * (n : ℝ) / Real.log (n : ℝ)) ^ 2 := by
        rw [hdiff_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hFhi_sub_le 2
      have h1 := mul_le_mul hM_le hsq (sq_nonneg _) (by positivity)
      rwa [show (4 * (n : ℝ) / Real.log (n : ℝ)) ^ 2 = 16 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 by ring] at h1
    have hden_pos : 0 < ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) :=
      mul_pos hNx0_pos (by linarith only [hNFM_ge, hN_pos])
    dsimp only [err]
    rw [div_le_iff₀ hden_pos]
    have h4n2 : 4 * (n : ℝ) ^ 2 ≤ 16 * (N : ℝ) := by linarith only [hN_ge]
    have hlog2 : (10 : ℝ) ^ 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ^ 6 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have hfrac_le : (2 / Real.log (n : ℝ)) * (N : ℝ) * (16 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2)
        ≤ 128 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 := by
      have hrew : (2 / Real.log (n : ℝ)) * (N : ℝ) * (16 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2)
          = (32 * (n : ℝ) ^ 2) * (N : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have h1 : 32 * (n : ℝ) ^ 2 * (N : ℝ) ≤ 128 * (N : ℝ) ^ 2 := by nlinarith only [h4n2, hN_pos]
      have h2 : 128 * (N : ℝ) ^ 2 ≤ 128 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
        have hrew2 : 128 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3
            = 128 * (N : ℝ) ^ 2 * ((Real.log (n : ℝ)) ^ 3 / (10 : ℝ) ^ 6) := by ring
        rw [hrew2]
        have hge1 : 1 ≤ (Real.log (n : ℝ)) ^ 3 / (10 : ℝ) ^ 6 := (one_le_div (by positivity)).mpr hlog3
        nlinarith only [hge1, sq_nonneg (N : ℝ)]
      linarith
    linarith
  have hexp_err : Real.exp err ≤ 2 := by
    refine le_trans (Real.exp_le_exp.mpr herr_le) ?_
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hPdiff_ge : (1 / 2 : ℝ) * P_tot ≤ P_tot - P_bad := by
    have := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half); linarith
  have hfrac_bad : P_bad / (P_tot - P_bad) ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hPbad_nn : 0 ≤ P_bad :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
    calc
      P_bad / (P_tot - P_bad) ≤ P_bad / ((1 / 2 : ℝ) * P_tot) :=
          div_le_div_of_nonneg_left hPbad_nn (by positivity) hPdiff_ge
      _ = 2 * (P_bad / P_tot) := by ring
      _ ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith
  have hcoef_le : Real.exp err * (P_bad / (P_tot - P_bad)) ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hmul := mul_le_mul hexp_err hfrac_bad (div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _)
      (by linarith)) zero_le_two
    linarith
  have hEall_pos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    have hFeq_lt : M + equitableMonoPairs n k < N := by
      have hFeq_le : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := by
        set b := n / k
        set r := n % k
        have hb_le : (b : ℝ) ≤ s := by
          dsimp only [s, b]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        have hch1 : 2 * (b.choose 2) = b * (b - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
        have hch2 : 2 * ((b + 1).choose 2) = (b + 1) * b := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
          have hev : Even ((b + 1) * b) := by rw [mul_comm]; exact Nat.even_mul_succ_self b
          exact Nat.div_mul_cancel hev.two_dvd
        have hnat : 2 * equitableMonoPairs n k ≤ n * (b + 1) := by
          unfold equitableMonoPairs
          change 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2) ≤ n * (b + 1)
          have h1 : 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2)
              = (k - r) * (b * (b - 1)) + r * ((b + 1) * b) := by
            have ha : 2 * ((k - r) * b.choose 2) = (k - r) * (2 * b.choose 2) := by ring
            have hb' : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
            rw [mul_add, ha, hb', hch1, hch2]
          have hsum_eq : (k - r) * b + r * (b + 1) = n := by
            have hr_lt : r < k := Nat.mod_lt n (by omega)
            have hdiv : k * b + r = n := by have := Nat.div_add_mod n k; omega
            have hkr : (k - r) + r = k := by omega
            calc (k - r) * b + r * (b + 1) = ((k - r) + r) * b + r := by ring
              _ = k * b + r := by rw [hkr]
              _ = n := hdiv
          have hA : (k - r) * (b * (b - 1)) ≤ ((k - r) * b) * (b + 1) := by
            have : (k - r) * (b * (b - 1)) = ((k - r) * b) * (b - 1) := by ring
            rw [this]; exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le b 1) (Nat.le_succ b))
          have hB : r * ((b + 1) * b) ≤ (r * (b + 1)) * (b + 1) := by
            have : r * ((b + 1) * b) = (r * (b + 1)) * b := by ring
            rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ b)
          calc
            2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2)
                = (k - r) * (b * (b - 1)) + r * ((b + 1) * b) := h1
            _ ≤ ((k - r) * b) * (b + 1) + (r * (b + 1)) * (b + 1) := Nat.add_le_add hA hB
            _ = ((k - r) * b + r * (b + 1)) * (b + 1) := by ring
            _ = n * (b + 1) := by rw [hsum_eq]
        have hR : 2 * (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hnat
        have hmul : (n : ℝ) * ((b : ℝ) + 1) ≤ (n : ℝ) * (s + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        linarith
      have hFeq_N4 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 4 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hFeq_le, hs_hi', hN_ge, hnR]
      have hsumR : (M : ℝ) + (equitableMonoPairs n k : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast (show ((M + equitableMonoPairs n k : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith)
    have hZpos : 0 < Z_all_gnm n M k :=
      lt_of_lt_of_le (Real.exp_pos _) (Z_all_gnm_ge_equitable (by omega) (by omega) hkn hFeq_lt)
    rw [Z_all_gnm_eq_div_factorial] at hZpos
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hZpos
  have hEtame_nn : 0 ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hEtame_pos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
    by_contra hle; push Not at hle
    have h0 : gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) = 0 := le_antisymm hle hEtame_nn
    rw [h0, sub_zero, mul_zero] at hgnm_res
    linarith
  refine ⟨hEtame_pos, ?_⟩
  rw [div_le_iff₀ hEtame_pos]
  exact le_trans hgnm_res (mul_le_mul_of_nonneg_right hcoef_le hEtame_pos.le)

/-- Elementary Stirling-free upper bound `m! ≤ (m / 2)^m` for all `m ≥ 6` (5-line induction via Bernoulli). -/
private lemma factorial_le_half_pow {m : ℕ} (hm : 6 ≤ m) :
    (m.factorial : ℝ) ≤ ((m : ℝ) / 2) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hbern : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (k : ℝ) by linarith only [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]) k
      have hcan : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
      linarith only [h, hcan]
    have hrew : (((k + 1 : ℕ) : ℝ) / 2) ^ (k + 1)
        = (((k + 1 : ℕ) : ℝ) / 2) * (1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) / 2) ^ k := by
      rw [pow_succ', mul_assoc, ← mul_pow]; congr 1
      have h1 : (1 + 1 / (k : ℝ)) * ((k : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) / 2 := by
        push_cast; field_simp [hk_pos.ne']
      rw [h1]
    rw [hrew]
    have hstep : ((k + 1 : ℕ) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) / 2) * (1 + 1 / (k : ℝ)) ^ k := by
      have hmul := mul_le_mul_of_nonneg_left hbern (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 by positivity)
      linarith only [hmul]
    exact mul_le_mul hstep ih (Nat.cast_nonneg _) (by positivity)

set_option maxHeartbeats 600000 in
/-- **General Equitable-Split Unit-Step Lower Bound on `Z_all_gnm n M (k + 1)`:**
Works for ALL `k ≥ 1` and ALL `s_min ≥ 6` (including `s_min > k` in the sparse Engine 1 regime!).
By moving `d c ∈ {⌊s_min / k⌋, ⌈s_min / k⌉}` vertices from each class `c : Fin k` to `Fin.last k`,
with `d_max := s_min / k + 1 ≤ s_min / 2`, proves
`(1 / (k + 1)) * (E[Y_A] / k!) ≤ (1 - M / C(n, 2))^ΔF * Z_all_gnm n M (k + 1)`
where `ΔF := s_min * (s_min - d_max) - s_min.choose 2`. -/
theorem gnm_step_tame_lower_bound_general {n M k s_min : ℕ}
    (hN : 1 ≤ n.choose 2) (hMN : M < n.choose 2)
    (hk1 : 1 ≤ k) (hsmin6 : 6 ≤ s_min) (hdmax_le : s_min / k + 1 ≤ s_min / 2)
    (A : Finset (Fin n → Fin k))
    (hA_min : ∀ σ ∈ A, ∀ c : Fin k, s_min ≤ (colorClassFinset σ c).card) :
    let d_max : ℕ := s_min / k + 1
    let ΔF : ℕ := s_min * (s_min - d_max) - s_min.choose 2
    (1 / ((k + 1 : ℕ) : ℝ)) * (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ))
      ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * Z_all_gnm n M (k + 1) := by
  intro d_max ΔF
  let d : Fin k → ℕ := fun c => s_min / k + if c.1 < s_min % k then 1 else 0
  have hd_le : ∀ c : Fin k, d c ≤ d_max := fun c => by dsimp only [d, d_max]; split_ifs <;> omega
  have hd_sum : ∑ c : Fin k, d c = s_min := by
    have hsplit : ∑ c : Fin k, d c
        = (∑ _c : Fin k, s_min / k) + ∑ c : Fin k, (if c.1 < s_min % k then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
    have hmod_lt : s_min % k < k := Nat.mod_lt s_min hk1
    have hrem : ∑ c : Fin k, (if c.1 < s_min % k then 1 else 0) = s_min % k := by
      rw [Finset.sum_boole]
      have hcard : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => c.1 < s_min % k)).card = s_min % k := by
        trans (Finset.range (s_min % k)).card
        · refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
          · intro c hc; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ h; exact Fin.ext h
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨⟨i, lt_trans hi hmod_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · exact Finset.card_range _
      simpa using hcard
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hrem]
    have := Nat.div_add_mod s_min k; omega
  let R : (Fin n → Fin k) → (Fin n → Fin (k + 1)) → Prop := fun σ τ =>
    (∀ v : Fin n, τ v ≠ Fin.last k → τ v = Fin.castSucc (σ v)) ∧
    (∀ c : Fin k, (colorClassFinset σ c ∩ colorClassFinset τ (Fin.last k)).card = d c)
  -- Step 1: Out-degree of each `σ ∈ A` is `≥ ∏ c, s_min.choose (d c)`.
  have hout_ge : ∀ σ ∈ A, ∏ c : Fin k, s_min.choose (d c) ≤ (Finset.univ.filter (fun τ => R σ τ)).card := by
    intro σ hσ
    let choices : Finset (∀ c : Fin k, Finset (Fin n)) :=
      Fintype.piFinset (fun c : Fin k => (colorClassFinset σ c).powersetCard (d c))
    have hch_ge : ∏ c : Fin k, s_min.choose (d c) ≤ choices.card := by
      dsimp only [choices]; rw [Fintype.card_piFinset]
      refine Finset.prod_le_prod fun c _ => ?_
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose (d c) (hA_min σ hσ c)
    let mkτ : (∀ c : Fin k, Finset (Fin n)) → (Fin n → Fin (k + 1)) := fun S v =>
      if v ∈ S (σ v) then Fin.last k else Fin.castSucc (σ v)
    have hmaps : Set.MapsTo mkτ (choices : Set _) ((Finset.univ.filter (fun τ => R σ τ) : Finset _) : Set _) := by
      intro S hS
      have hS' : ∀ c : Fin k, S c ⊆ colorClassFinset σ c ∧ (S c).card = d c := fun c =>
        Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hS) c)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · intro v hv; dsimp only [mkτ] at hv ⊢
        split_ifs at hv ⊢
        · exact False.elim (hv rfl)
        · rfl
      · intro c
        have heq : colorClassFinset σ c ∩ colorClassFinset (mkτ S) (Fin.last k) = S c := by
          ext v
          simp only [Finset.mem_inter, colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, mkτ]
          constructor
          · rintro ⟨hσv, hlast⟩
            rw [hσv] at hlast
            split_ifs at hlast with hmem
            · exact hmem
            · exact False.elim (Fin.castSucc_ne_last c hlast)
          · intro hv
            have hσv : σ v = c := (Finset.mem_filter.mp ((hS' c).1 hv)).2
            refine ⟨hσv, ?_⟩
            rw [hσv]; simp [hv]
        rw [heq, (hS' c).2]
    have hinj : Set.InjOn mkτ (choices : Set _) := by
      intro S₁ h1 S₂ h2 heq
      have hS1 : ∀ c : Fin k, S₁ c ⊆ colorClassFinset σ c := fun c =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h1) c)).1
      have hS2 : ∀ c : Fin k, S₂ c ⊆ colorClassFinset σ c := fun c =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h2) c)).1
      funext c; ext v
      constructor <;> intro hv
      · have hσv : σ v = c := (Finset.mem_filter.mp (hS1 c hv)).2
        have hval := congrFun heq v
        dsimp only [mkτ] at hval; rw [hσv] at hval; simp only [hv, ↓reduceIte] at hval
        split_ifs at hval with h2v
        · exact h2v
        · exact False.elim (Fin.castSucc_ne_last c hval.symm)
      · have hσv : σ v = c := (Finset.mem_filter.mp (hS2 c hv)).2
        have hval := congrFun heq v
        dsimp only [mkτ] at hval; rw [hσv] at hval; simp only [hv, ↓reduceIte] at hval
        split_ifs at hval with h1v
        · exact h1v
        · exact False.elim (Fin.castSucc_ne_last c hval)
    exact le_trans hch_ge (Finset.card_le_card_of_injOn mkτ hmaps hinj)
  -- Step 2: In-degree of each `τ : Fin n → Fin (k + 1)` satisfies `in_deg(τ) * ∏ c, (d c)! ≤ s_min!`.
  have hin_le : ∀ τ : Fin n → Fin (k + 1),
      (A.filter (fun σ => R σ τ)).card * (∏ c : Fin k, (d c).factorial) ≤ s_min.factorial := by
    intro τ
    set U := colorClassFinset τ (Fin.last k)
    by_cases hUcard : U.card = s_min
    · let eU : U ≃ Fin s_min := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hUcard, Fintype.card_fin])
      let toProf : (Fin n → Fin k) → (Fin s_min → Fin k) := fun σ i => σ (eU.symm i).1
      have hmaps : Set.MapsTo toProf ((A.filter (fun σ => R σ τ) : Finset _) : Set _)
          ((mapsWithProfile (n := s_min) d : Finset _) : Set _) := by
        intro σ hσ
        have hR := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩)
        rw [← hR.2 c]
        refine Finset.card_bij (fun (i : Fin s_min) _ => (eU.symm i).1) ?_ ?_ ?_
        · intro i hi
          have hσi : σ (eU.symm i).1 = c := (Finset.mem_filter.mp hi).2
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, (eU.symm i).2⟩
        · intro i₁ _ i₂ _ h; exact eU.symm.injective (Subtype.ext h)
        · intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hσv, hUv⟩
          refine ⟨eU ⟨v, hUv⟩, ?_, by simp⟩
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, toProf, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hσv).2
      have hinj : Set.InjOn toProf ((A.filter (fun σ => R σ τ) : Finset _) : Set _) := by
        intro σ₁ h1 σ₂ h2 heq
        have hR1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hR2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        funext v
        by_cases hv : v ∈ U
        · have h := congrFun heq (eU ⟨v, hv⟩)
          simpa only [toProf, Equiv.symm_apply_apply] using h
        · have hne : τ v ≠ Fin.last k := by
            simp only [U, colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
          exact Fin.castSucc_injective k ((hR1.1 v hne).symm.trans (hR2.1 v hne))
      have hc := Finset.card_le_card_of_injOn toProf hmaps hinj
      have hprod_eq := card_maps_with_profile_mul_prod_factorial d hd_sum
      calc
        (A.filter (fun σ => R σ τ)).card * ∏ c : Fin k, (d c).factorial
            ≤ (mapsWithProfile (n := s_min) d).card * ∏ c : Fin k, (d c).factorial :=
              Nat.mul_le_mul_right _ hc
        _ = s_min.factorial := hprod_eq
    · have hempty : A.filter (fun σ => R σ τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro σ _ hR; apply hUcard
        have hfib := Finset.card_eq_sum_card_fiberwise (s := U) (t := (Finset.univ : Finset (Fin k)))
          (f := σ) (fun _ _ => Finset.mem_univ _)
        rw [hfib, ← hd_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hR.2 c]; congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_inter, colorClassFinset, Finset.mem_univ, true_and, U]
        exact and_comm
      rw [hempty, Finset.card_empty, zero_mul]; exact Nat.zero_le _
  -- Step 3: Exact monochromatic-pair drop `F(τ) + ΔF ≤ F(σ)` whenever `σ ∈ A` and `R σ τ`.
  have hF_drop : ∀ σ ∈ A, ∀ τ : Fin n → Fin (k + 1), R σ τ →
      (monoEdges τ).card + ΔF ≤ (monoEdges σ).card := by
    intro σ hσ τ hR
    set U := colorClassFinset τ (Fin.last k)
    have hUcard : U.card = s_min := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := U) (t := (Finset.univ : Finset (Fin k)))
        (f := σ) (fun _ _ => Finset.mem_univ _)
      rw [hfib, ← hd_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hR.2 c]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_inter, colorClassFinset, Finset.mem_univ, true_and, U]
      exact and_comm
    have hclass_sz : ∀ c : Fin k, (colorClassFinset τ (Fin.castSucc c)).card + d c = (colorClassFinset σ c).card := by
      intro c
      rw [← hR.2 c]
      have hpart : colorClassFinset τ (Fin.castSucc c) = colorClassFinset σ c \ U := by
        ext v; simp only [colorClassFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, U]
        constructor
        · intro hτv
          have hne : τ v ≠ Fin.last k := by rw [hτv]; exact Fin.castSucc_ne_last c
          exact ⟨Fin.castSucc_injective k ((hR.1 v hne).symm.trans hτv), hne⟩
        · rintro ⟨hσv, hne⟩; rw [hR.1 v hne, hσv]
      rw [hpart]
      exact Finset.card_sdiff_add_card_inter (colorClassFinset σ c) U
    rw [card_monoEdges τ, card_monoEdges σ, Fin.sum_univ_castSucc]
    change (∑ c : Fin k, (colorClassFinset τ (Fin.castSucc c)).card.choose 2) + U.card.choose 2 + ΔF
      ≤ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
    rw [hUcard]
    have hdrop_c : ∀ c : Fin k,
        (colorClassFinset τ (Fin.castSucc c)).card.choose 2 + d c * (s_min - d_max)
          ≤ (colorClassFinset σ c).card.choose 2 := by
      intro c
      set a := (colorClassFinset σ c).card
      set a' := (colorClassFinset τ (Fin.castSucc c)).card
      have ha_eq : a' + d c = a := hclass_sz c
      have ha_ge : s_min ≤ a := hA_min σ hσ c
      have hdc_le : d c ≤ d_max := hd_le c
      -- `2 * (a.choose 2 - a'.choose 2) = a*(a-1) - a'*(a'-1) = d c * (2 * a' + d c - 1) ≥ 2 * d c * (s_min - d_max)`!
      have h2a : 2 * a.choose 2 = a * (a - 1) := by
        rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
      have h2a' : 2 * a'.choose 2 = a' * (a' - 1) := by
        rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a').two_dvd
      rcases Nat.eq_zero_or_pos (d c) with hd0 | hdpos
      · rw [hd0, zero_mul, add_zero]; rw [hd0, add_zero] at ha_eq; rw [ha_eq]
      · have h1 : s_min - d_max ≤ a' := by omega
        have hmul : 2 * (a'.choose 2 + d c * (s_min - d_max)) ≤ 2 * a.choose 2 := by
          rw [mul_add, h2a', h2a]
          have hsub1 : a' * (a' - 1) + d c * (2 * a' + d c - 1) = a * (a - 1) := by
            rcases Nat.eq_zero_or_pos a' with ha'0 | ha'pos
            · rw [ha'0] at ha_eq ⊢; simp only [zero_mul, zero_add, mul_zero]; rw [← ha_eq]; simp
            · zify [ha'pos, show 1 ≤ a by omega, show 1 ≤ 2 * a' + d c by omega]
              have hZ : (a' : ℤ) + (d c : ℤ) = (a : ℤ) := by exact_mod_cast ha_eq
              nlinarith only [hZ]
          have h2le : 2 * (d c * (s_min - d_max)) ≤ d c * (2 * a' + d c - 1) := by
            have : 2 * (s_min - d_max) ≤ 2 * a' + d c - 1 := by omega
            calc 2 * (d c * (s_min - d_max)) = d c * (2 * (s_min - d_max)) := by ring
              _ ≤ d c * (2 * a' + d c - 1) := Nat.mul_le_mul_left (d c) this
          omega
        omega
    have hsum_drop : (∑ c : Fin k, (colorClassFinset τ (Fin.castSucc c)).card.choose 2) + s_min * (s_min - d_max)
        ≤ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := by
      have h1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hdrop_c c
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd_sum] at h1; exact h1
    have hch_le : s_min.choose 2 ≤ s_min * (s_min - d_max) := by
      rw [Nat.choose_two_right]
      have h1 : s_min * (s_min - 1) / 2 ≤ s_min * (s_min - d_max) := by
        have h2 : s_min - 1 ≤ 2 * (s_min - d_max) := by omega
        exact Nat.div_le_of_le_mul (by calc s_min * (s_min - 1) ≤ s_min * (2 * (s_min - d_max)) := Nat.mul_le_mul_left s_min h2
          _ = 2 * (s_min * (s_min - d_max)) := by ring)
      exact h1
    dsimp only [ΔF]; omega
  -- Step 4: Ratio `s_min! ≤ (∏ c, s_min.choose (d c)) * (∏ c, (d c)!)`!
  have hdeg_ratio : (s_min.factorial : ℝ)
      ≤ ((∏ c : Fin k, s_min.choose (d c) : ℕ) : ℝ) * ((∏ c : Fin k, (d c).factorial : ℕ) : ℝ) := by
    have hnat : (s_min - d_max) ^ s_min ≤ (∏ c : Fin k, s_min.choose (d c)) * (∏ c : Fin k, (d c).factorial) := by
      rw [← Finset.prod_mul_distrib]
      conv_lhs => arg 2; rw [← hd_sum]
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun c _ => ?_
      have hfall := Nat.descFactorial_eq_factorial_mul_choose s_min (d c)
      rw [mul_comm, ← hfall]
      have hge : ∀ m : ℕ, m ≤ d_max → (s_min - d_max) ^ m ≤ s_min.descFactorial m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [pow_succ', Nat.descFactorial_succ]
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact hge (d c) (hd_le c)
    have hR : (((s_min - d_max : ℕ) : ℝ)) ^ s_min
        ≤ ((∏ c : Fin k, s_min.choose (d c) : ℕ) : ℝ) * ((∏ c : Fin k, (d c).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hhalf : ((s_min : ℝ) / 2) ^ s_min ≤ (((s_min - d_max : ℕ) : ℝ)) ^ s_min := by
      refine pow_le_pow_left₀ (by positivity) ?_ s_min
      have h2 : s_min ≤ 2 * (s_min - d_max) := by omega
      have h2R : (s_min : ℝ) ≤ 2 * ((s_min - d_max : ℕ) : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    exact le_trans (factorial_le_half_pow hsmin6) (le_trans hhalf hR)
  -- Step 5: Weighted double count!
  have hprob_step : ∀ σ ∈ A, ∀ τ : Fin n → Fin (k + 1), R σ τ →
      gnmProb n M (fun G => isProperMap G σ)
        ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ) := by
    intro σ hσ τ hR
    have hdrop := hF_drop σ hσ τ hR
    rw [gnmProb_isProperMap, gnmProb_isProperMap, ← card_monoEdges σ, ← card_monoEdges τ]
    have hN_pos : (0 : ℝ) < ((n.choose 2).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN.le)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp
    · by_cases hMF : M ≤ n.choose 2 - (monoEdges τ).card
      · have hpos_A : 1 ≤ n.choose 2 - (monoEdges τ).card := by omega
        have hsub := choose_sub_div_choose_le_pow (N := n.choose 2 - (monoEdges τ).card) (m := M) hMF hpos_A ΔF
        have hidx : n.choose 2 - (monoEdges σ).card ≤ (n.choose 2 - (monoEdges τ).card) - ΔF := by omega
        have hmono_ch : ((n.choose 2 - (monoEdges σ).card).choose M : ℝ)
            ≤ (((n.choose 2 - (monoEdges τ).card - ΔF).choose M : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose M hidx
        have hch_pos : (0 : ℝ) < (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hMF)
        have hbase_le : 1 - (M : ℝ) / ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ)
            ≤ 1 - (M : ℝ) / (n.choose 2 : ℝ) := by
          have hleN : ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
            exact_mod_cast Nat.sub_le (n.choose 2) _
          have hposN : (0 : ℝ) < ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by exact_mod_cast hpos_A
          linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg M) hposN hleN]
        have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by
          have hposN : (0 : ℝ) < ((n.choose 2 - (monoEdges τ).card : ℕ) : ℝ) := by exact_mod_cast hpos_A
          rw [sub_nonneg, div_le_one hposN]; exact_mod_cast hMF
        have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le ΔF
        have h1 : (((n.choose 2 - (monoEdges τ).card - ΔF).choose M : ℕ) : ℝ)
            ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ) := by
          linarith [(div_le_iff₀ hch_pos).mp (le_trans hsub hpow_le)]
        exact le_trans hmono_ch h1
      · have h0 : (n.choose 2 - (monoEdges σ).card).choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero]
        have hbase_nn : 0 ≤ 1 - (M : ℝ) / (n.choose 2 : ℝ) := by
          rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hMN.le
        exact mul_nonneg (pow_nonneg hbase_nn ΔF) (Nat.cast_nonneg _)
  set P_out : ℕ := ∏ c : Fin k, s_min.choose (d c)
  set P_dfac : ℕ := ∏ c : Fin k, (d c).factorial
  have hdouble :
      (P_out : ℝ) * gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
        ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF
            * ((s_min.factorial : ℝ) / (P_dfac : ℝ))
            * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin (k + 1))) : ℝ)) := by
    rw [gnmExp_coloringSubsetCount, gnmExp_card_coloring]
    have hP_pos : (0 : ℝ) < (P_dfac : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun c _ => Nat.factorial_pos (d c))
    have hprob_nn : ∀ {k' : ℕ} (f : Fin n → Fin k'), 0 ≤ gnmProb n M (fun G => isProperMap G f) :=
      fun _ => gnmProb_nonneg n M _
    have hbase_nn : 0 ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF := by
      refine pow_nonneg ?_ ΔF
      rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hMN.le
    calc
      (P_out : ℝ) * ∑ σ ∈ A, (((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ)
          = ∑ σ ∈ A, (P_out : ℝ) * gnmProb n M (fun G => isProperMap G σ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_; rw [gnmProb_isProperMap]
      _ ≤ ∑ σ ∈ A, ((Finset.univ.filter (fun τ => R σ τ)).card : ℝ) * gnmProb n M (fun G => isProperMap G σ) :=
            Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right (by exact_mod_cast hout_ge σ hσ) (hprob_nn σ)
      _ = ∑ σ ∈ A, ∑ _τ ∈ Finset.univ.filter (fun τ => R σ τ), gnmProb n M (fun G => isProperMap G σ) := by
            refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ A, ∑ τ ∈ Finset.univ.filter (fun τ => R σ τ),
            (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ) :=
            Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun τ hτ =>
              hprob_step σ hσ τ (Finset.mem_filter.mp hτ).2
      _ = ∑ τ : Fin n → Fin (k + 1),
            ((A.filter (fun σ => R σ τ)).card : ℝ)
              * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ)) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ : Fin n → Fin (k + 1),
            ((s_min.factorial : ℝ) / (P_dfac : ℝ))
              * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            have hle : ((A.filter (fun σ => R σ τ)).card : ℝ) ≤ (s_min.factorial : ℝ) / (P_dfac : ℝ) := by
              rw [le_div_iff₀ hP_pos]; exact_mod_cast hin_le τ
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg hbase_nn (hprob_nn τ))
      _ = (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * ((s_min.factorial : ℝ) / (P_dfac : ℝ))
            * ∑ τ : Fin n → Fin (k + 1), (((n.choose 2 - ∑ c : Fin (k + 1), (colorClassFinset τ c).card.choose 2).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ) := by
            have hrew : ∀ τ : Fin n → Fin (k + 1),
                (s_min.factorial : ℝ) / (P_dfac : ℝ) * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmProb n M (fun G => isProperMap G τ))
                  = (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * ((s_min.factorial : ℝ) / (P_dfac : ℝ))
                      * ((((n.choose 2 - ∑ c : Fin (k + 1), (colorClassFinset τ c).card.choose 2).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ)) := by
              intro τ; rw [gnmProb_isProperMap]; ring
            simp_rw [hrew]; rw [← Finset.mul_sum]
  -- Divide by `(k + 1)!` and use `(s_min! / P_dfac) ≤ P_out`!
  have hP_pos : (0 : ℝ) < (P_dfac : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun c _ => Nat.factorial_pos (d c))
  have hPout_pos : (0 : ℝ) < (P_out : ℝ) := by
    have h1 : (s_min.factorial : ℝ) / (P_dfac : ℝ) ≤ (P_out : ℝ) := (div_le_iff₀ hP_pos).mpr hdeg_ratio
    exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hP_pos) h1
  have hratio_le1 : ((s_min.factorial : ℝ) / (P_dfac : ℝ)) / (P_out : ℝ) ≤ 1 := by
    rw [div_le_one hPout_pos, div_le_iff₀ hP_pos]; exact hdeg_ratio
  have hfac1 : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_pos : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hstep1 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
      ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin (k + 1))) : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hdouble hPout_pos.le
    rw [mul_div_cancel_left₀ _ hPout_pos.ne'] at hdiv
    have hrew : (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * ((s_min.factorial : ℝ) / (P_dfac : ℝ))
          * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin (k + 1))) : ℝ)) / (P_out : ℝ)
        = (((s_min.factorial : ℝ) / (P_dfac : ℝ)) / (P_out : ℝ))
            * ((1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin (k + 1))) : ℝ))) := by ring
    rw [hrew] at hdiv
    have hE_nn : 0 ≤ (1 - (M : ℝ) / (n.choose 2 : ℝ)) ^ ΔF * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin (k + 1))) : ℝ)) := by
      refine mul_nonneg (pow_nonneg ?_ ΔF) (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hMN.le
    exact le_trans hdiv (mul_le_of_le_one_left hE_nn hratio_le1)
  have hdiv2 := div_le_div_of_nonneg_right hstep1 hfac_pos.le
  rw [Z_all_gnm_eq_div_factorial]
  conv_rhs => rw [← mul_div_assoc]
  have hlhs : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (((k + 1).factorial : ℕ) : ℝ)
      = (1 / ((k + 1 : ℕ) : ℝ)) * (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ)) := by
    rw [hfac1]; ring
  linarith only [hdiv2, hlhs]

/-! ### Part 2: Unconditional Engine 1 Threshold, Tame-Mass Equivalence, & Unit-Step Lower Bound -/

private lemma gnmExp_coloringSubsetCount_le_card_coloring_e1 (n M k : ℕ) (A : Finset (Fin n → Fin k)) :
    gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
      ≤ gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  rw [gnmExp_coloringSubsetCount, gnmExp_card_coloring]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

set_option maxHeartbeats 800000 in
/-- **Unconditional Engine 1 Threshold Location, Tame-Profile Mass Equivalence, & Unit-Step Lower Bound:**
For ANY `ε ∈ (0, 2)`, ANY sparse edge-density sequence `p : ℕ → ℝ` eventually in
`[n^{-2/3} (log n)^2, n^{-0.14}]`, and ANY diverging `ω : ℕ → ℝ` (`ω → ∞`, `ω n ≤ log n`),
eventually in `n`, setting `M_lo := M_minus n (p n) (ω n)` and `K := K_gnm n M_lo (1 / ω n)`,
EVERY `M ≤ C(n, 2)` in the typical edge window `|M - p n * C(n, 2)| ≤ ω n * √(p n * (1 - p n) * C(n, 2))`
simultaneously satisfies:
- `n^{1/3} ≤ k ≤ n^{0.88}` and `10^94 + 1 ≤ k ≤ n`,
- `(1/2) n^{-2/3} (log n)^2 ≤ p_M ≤ 2 n^{-0.14}`,
- `|q_M * s - 2 log k| ≤ 1 / 100`, `q_M * t_cap / 2 ≤ 1 / 100`, `t_cap ≤ s / (log n)^3`,
- tame-profile mass `0 < E[Y_tame]` and `(E[Y_all] - E[Y_tame]) / E[Y_tame] ≤ 4 * k^{-ε/32}`,
- first-moment unit-step lower bound `exp ((1 / 4) * s * log k) ≤ E[Y_tame(k)] / k!`. -/
theorem engine1_threshold_and_tame_asymptotics {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)))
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
        let s : ℝ := (n : ℝ) / (k : ℝ)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        10000 ≤ n
        ∧ (10 : ℕ) ^ 94 + 1 ≤ k
        ∧ k ≤ n
        ∧ 1 ≤ M ∧ M < n.choose 2
        ∧ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p_M
        ∧ p_M ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ))
        ∧ (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ)
        ∧ (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ)
        ∧ |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100
        ∧ q_M * t_cap / 2 ≤ 1 / 100
        ∧ t_cap ≤ s / (Real.log (n : ℝ)) ^ 3
        ∧ 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
        ∧ (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
            / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
          ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ))
        ∧ Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
            ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hloglog : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 100000 :=
    tendsto_log_log_div_log_zero.eventually (Iic_mem_nhds (by norm_num))
  have hkpow_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) ≤ 1 / (8 * (10 : ℝ) ^ 10) :=
    ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3 * (ε / 32))).comp
      tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by positivity))
  have hω2 : ∀ᶠ n : ℕ in atTop, 2 ≤ ω n := hω_top.eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_hi, hω2, hω_ub, hlog_big, hn001_big,
    hlog2_rpow, hloglog, hkpow_ev] with n hn hplo hphi hωlo hωhi hlogbig hn001 hlog2div hll hkpow
  intro M_lo K k M hM_le hM_win p_M q_M s t_cap L2_cap
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogbig
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogbig
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn10]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (hrpow_pos (1 / 1000 : ℝ))).mp hlog2div
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn10]
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ) :=
    (div_le_iff₀ hlogn_pos).mp hll
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hn14_small : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num)))
  have hp_le_half : p n ≤ 1 / 50000 := by linarith only [hphi, hn14_small]
  -- Window fluctuation: `(ΔW + 1) / (p n * N) ≤ n^{-6/10}`!
  set ΔW : ℝ := ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))
  have hpN_ge : (n : ℝ) ^ (4 / 3 : ℝ) ≤ p n * (N : ℝ) := by
    have hmul := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hrew : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = (n : ℝ) ^ (4 / 3 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / 4) := by rw [← hsp]; ring
    have hlog2_4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn10]
    nlinarith only [hmul, hrew, hlog2_4, hrpow_pos (4 / 3 : ℝ)]
  have hΔW_small : (ΔW + 1) / (p n * (N : ℝ)) ≤ (n : ℝ) ^ (-(6 / 10 : ℝ)) := by
    have hΔW_le : ΔW ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
      dsimp only [ΔW]
      have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      exact mul_le_mul hωhi hsq (Real.sqrt_nonneg _) hlogn_pos.le
    have hsq_pN_ge : (n : ℝ) ^ (2 / 3 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hrw : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrw]; exact hpN_ge
    rw [div_le_iff₀ (mul_pos hp_pos hN_pos)]
    have h1 : ΔW + 1 ≤ 2 * Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
      have hge1 : 1 ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
        have h23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        nlinarith only [hsq_pN_ge, h23, hlogn10]
      linarith only [hΔW_le, hge1]
    have h2 : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (-(6 / 10 : ℝ)) * Real.sqrt (p n * (N : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(6 / 10 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 15 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsp2 : (n : ℝ) ^ (1 / 15 : ℝ) = (n : ℝ) ^ (1 / 15 - 1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hbig : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 15 - 1 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 15 - 1 / 1000 : ℝ) (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left hsq_pN_ge (hrpow_pos (-(6 / 10 : ℝ))).le
      nlinarith only [hmul, hsp, hsp2, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
    have hmul2 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (p n * (N : ℝ)))
    have hsq_eq : Real.sqrt (p n * (N : ℝ)) * Real.sqrt (p n * (N : ℝ)) = p n * (N : ℝ) :=
      Real.mul_self_sqrt (mul_pos hp_pos hN_pos).le
    have hrew : (n : ℝ) ^ (-(6 / 10 : ℝ)) * Real.sqrt (p n * (N : ℝ)) * Real.sqrt (p n * (N : ℝ))
        = (n : ℝ) ^ (-(6 / 10 : ℝ)) * (p n * (N : ℝ)) := by rw [mul_assoc, hsq_eq]
    linarith only [h1, hmul2, hrew]
  have hn60_small : (n : ℝ) ^ (-(6 / 10 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (6 / 10 : ℝ) (by norm_num)))
  have hM_lo_win : |(M_lo : ℝ) - p n * (N : ℝ)| ≤ ΔW + 1 := by
    dsimp only [M_lo, M_minus]
    have hpos_sub : 0 ≤ p n * (N : ℝ) - ΔW := by
      have := (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp (le_trans hΔW_small hn60_small)
      nlinarith only [this, hp_pos, hN_pos]
    rw [max_eq_right hpos_sub]
    have hfl1 : (Nat.floor (p n * (N : ℝ) - ΔW) : ℝ) ≤ p n * (N : ℝ) - ΔW := Nat.floor_le hpos_sub
    have hfl2 : p n * (N : ℝ) - ΔW - 1 ≤ (Nat.floor (p n * (N : ℝ) - ΔW) : ℝ) := by
      linarith [Nat.lt_floor_add_one (p n * (N : ℝ) - ΔW)]
    have hΔW_nn : 0 ≤ ΔW := by dsimp only [ΔW]; positivity
    exact abs_le.mpr ⟨by linarith only [hfl2], by linarith only [hfl1, hΔW_nn]⟩
  have hM_ge_lo : M_lo ≤ M := by
    dsimp only [M_lo, M_minus]
    have hpos_sub : 0 ≤ p n * (N : ℝ) - ΔW := by
      have := (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp (le_trans hΔW_small hn60_small)
      nlinarith only [this, hp_pos, hN_pos]
    rw [max_eq_right hpos_sub]
    exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hM_win).1])
  have hdens_of_win : ∀ M' : ℕ, |(M' : ℝ) - p n * (N : ℝ)| ≤ ΔW + 1 →
      1 ≤ M' ∧ M' < N
      ∧ p n * (1 - (n : ℝ) ^ (-(6 / 10 : ℝ))) ≤ (M' : ℝ) / (N : ℝ)
      ∧ (M' : ℝ) / (N : ℝ) ≤ p n * (1 + (n : ℝ) ^ (-(6 / 10 : ℝ)))
      ∧ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ)
      ∧ (M' : ℝ) / (N : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := fun M' hwin => by
    have hΔW_pN : ΔW + 1 ≤ (n : ℝ) ^ (-(6 / 10 : ℝ)) * (p n * (N : ℝ)) :=
      (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp hΔW_small
    have hloM : p n * (N : ℝ) * (1 - (n : ℝ) ^ (-(6 / 10 : ℝ))) ≤ (M' : ℝ) := by
      linarith only [(abs_le.mp hwin).1, hΔW_pN]
    have hhiM : (M' : ℝ) ≤ p n * (N : ℝ) * (1 + (n : ℝ) ^ (-(6 / 10 : ℝ))) := by
      linarith only [(abs_le.mp hwin).2, hΔW_pN]
    have hM'1 : 1 ≤ M' := by
      have h43 : (10 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (4 / 3 : ℝ) (by norm_num)))
      have : (1 : ℝ) ≤ (M' : ℝ) := by nlinarith only [hloM, hpN_ge, h43, hn60_small]
      exact_mod_cast this
    have hM'lt : M' < N := by
      have h12 : p n * (1 + (n : ℝ) ^ (-(6 / 10 : ℝ))) < 1 := by
        nlinarith only [hp_le_half, hn60_small, hp_pos, hrpow_pos (-(6 / 10 : ℝ))]
      have : (M' : ℝ) < (N : ℝ) := by nlinarith only [hhiM, h12, hN_pos]
      exact_mod_cast this
    have hdiv_lo : p n * (1 - (n : ℝ) ^ (-(6 / 10 : ℝ))) ≤ (M' : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [hloM]
    have hdiv_hi : (M' : ℝ) / (N : ℝ) ≤ p n * (1 + (n : ℝ) ^ (-(6 / 10 : ℝ))) := by
      rw [div_le_iff₀ hN_pos]; linarith only [hhiM]
    have hlo_b : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) := by
      have hhalf : (1 / 2 : ℝ) * p n ≤ p n * (1 - (n : ℝ) ^ (-(6 / 10 : ℝ))) := by
        nlinarith only [hn60_small, hp_pos]
      nlinarith only [hdiv_lo, hhalf, hplo]
    have hhi_b : (M' : ℝ) / (N : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      have h2 : p n * (1 + (n : ℝ) ^ (-(6 / 10 : ℝ))) ≤ 2 * p n := by nlinarith only [hn60_small, hp_pos]
      nlinarith only [hdiv_hi, h2, hphi]
    exact ⟨hM'1, hM'lt, hdiv_lo, hdiv_hi, hlo_b, hhi_b⟩
  obtain ⟨hMlo1, hMlo_lt, hplo_lo, hplo_hi, hplo_rpow, hplo_hi2⟩ := hdens_of_win M_lo hM_lo_win
  obtain ⟨hM1, hM_lt, hpM_lo, hpM_hi, hpM_rpow, hpM_hi2⟩ := hdens_of_win M (by linarith only [hM_win])
  -- Apply `engine1_K_bounds_single` at `M_lo`!
  have hKb := engine1_K_bounds_single hn hMlo1 hMlo_lt hωlo hωhi hlogn10 hn001 hlog2_le hll_le hplo_rpow hplo_hi2
  dsimp only at hKb
  obtain ⟨hK_ge_rpow, hK_le_rpow, hK94, hk_le_n, hqlo_K, hqlo_k⟩ := hKb
  set p_lo : ℝ := (M_lo : ℝ) / (N : ℝ)
  set q_lo : ℝ := -Real.log (1 - p_lo)
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi2, hn14_small]
  have hplo_sm : p_lo ≤ 1 / 50000 := by linarith only [hplo_hi2, hn14_small]
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_le_2p : q_M ≤ p_M + p_M ^ 2 := by
    dsimp only [q_M]
    linarith only [le_log_one_sub_quad (show 0 ≤ p_M by dsimp only [p_M]; positivity) (by linarith only [hpM_sm])]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hplo_pos : 0 < p_lo := div_pos (Nat.cast_pos.mpr hMlo1) hN_pos
  have hqlo_ge_p : p_lo ≤ q_lo := by
    dsimp only [q_lo]; linarith only [log_one_sub_le (show p_lo < 1 by linarith only [hplo_sm])]
  have hqlo_pos : 0 < q_lo := lt_of_lt_of_le hplo_pos hqlo_ge_p
  have hqlo_le_2p : q_lo ≤ p_lo + p_lo ^ 2 := by
    dsimp only [q_lo]
    linarith only [le_log_one_sub_quad hplo_pos.le (by linarith only [hplo_sm])]
  -- Bound `|q_M - q_lo| ≤ 4 * p n * n^{-6/10}` and transfer `|q_lo * s - 2 log k| ≤ 1/200` to `q_M`!
  have hqM_le_qlo_diff : |q_M - q_lo| ≤ 4 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) := by
    have hp_diff : |p_M - p_lo| ≤ 2 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) :=
      abs_le.mpr ⟨by linarith only [hpM_lo, hplo_hi], by linarith only [hpM_hi, hplo_lo]⟩
    have hq_ge : q_lo ≤ q_M := by
      have hle : p_lo ≤ p_M := div_le_div_of_nonneg_right (by exact_mod_cast hM_ge_lo) hN_pos.le
      have hlog := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - p_lo by linarith only [hle])
      dsimp only [q_lo, q_M]; linarith only [hlog]
    rw [abs_of_nonneg (by linarith only [hq_ge])]
    have h1m_M : 0 < 1 - p_M := by linarith only [hpM_sm]
    have h1m_lo : 0 < 1 - p_lo := by linarith only [hplo_sm]
    have hsub : q_M - q_lo = -Real.log (1 - (p_M - p_lo) / (1 - p_lo)) := by
      dsimp only [q_M, q_lo]
      have hratio : 1 - (p_M - p_lo) / (1 - p_lo) = (1 - p_M) / (1 - p_lo) := by
        field_simp [ne_of_gt h1m_lo]; ring
      rw [hratio, Real.log_div (ne_of_gt h1m_M) (ne_of_gt h1m_lo)]; ring
    rw [hsub]
    have hdp_nn : 0 ≤ (p_M - p_lo) / (1 - p_lo) :=
      div_nonneg (by linarith only [div_le_div_of_nonneg_right (by exact_mod_cast hM_ge_lo : (M_lo : ℝ) ≤ (M : ℝ)) hN_pos.le]) h1m_lo.le
    have hdp_le : (p_M - p_lo) / (1 - p_lo) ≤ 3 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) := by
      rw [div_le_iff₀ h1m_lo]
      have h1m_ge : 2 / 3 ≤ 1 - p_lo := by linarith only [hplo_sm]
      have h1 := (abs_le.mp hp_diff).2
      have h2 : 2 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) ≤ 3 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) * (1 - p_lo) := by
        have hmul := mul_le_mul_of_nonneg_left h1m_ge (show 0 ≤ 3 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) by positivity)
        linarith only [hmul]
      linarith only [h1, h2]
    have hdp_half : (p_M - p_lo) / (1 - p_lo) ≤ 1 / 3 := by
      have h1 : 3 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) ≤ 1 / 3 := by
        nlinarith only [hp_le_half, hn60_small, hp_pos, hrpow_pos (-(6 / 10 : ℝ))]
      linarith only [hdp_le, h1]
    have hql := le_log_one_sub_quad hdp_nn (by linarith only [hdp_half])
    nlinarith only [hql, hdp_nn, hdp_le, hdp_half]
  have hk_ge_rpow : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ K
    linarith only [hK_ge_rpow, this]
  have hk_le_rpow : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
    have hK1 : (k : ℝ) = (K : ℝ) + 1 := by exact_mod_cast rfl
    have hsp : (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (87 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (1 / 100 : ℝ) (by norm_num)))
    have h87 : (1 : ℝ) ≤ (n : ℝ) ^ (87 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    nlinarith only [hK1, hK_le_rpow, hsp, h2, h87]
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_ge_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hk_le_n)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn10]
  have hqM_s_close : |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hps_le : p n * s ≤ 6 * Real.log (n : ℝ) := by
      have hp_2plo : p n ≤ 2 * p_lo := by nlinarith only [hplo_lo, hn60_small, hp_pos]
      have hqlo_s : q_lo * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqlo_k).2, hlogk_le, hlogn10]
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have h1 := mul_le_mul_of_nonneg_right (le_trans hp_2plo (show 2 * p_lo ≤ 2 * q_lo by linarith only [hqlo_ge_p])) hs_nn
      linarith only [h1, hqlo_s]
    have hdiff_s : |q_M - q_lo| * s ≤ 1 / 200 := by
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have h1 := mul_le_mul_of_nonneg_right hqM_le_qlo_diff hs_nn
      have hrew : 4 * p n * (n : ℝ) ^ (-(6 / 10 : ℝ)) * s = 4 * (p n * s) * (n : ℝ) ^ (-(6 / 10 : ℝ)) := by ring
      have h2 : 4 * (p n * s) * (n : ℝ) ^ (-(6 / 10 : ℝ)) ≤ 24 * (n : ℝ) ^ (-(599 / 1000 : ℝ)) := by
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(6 / 10 : ℝ)) = (n : ℝ) ^ (-(599 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right (le_trans hps_le (by linarith only [hlog_rpow] : 6 * Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 1000 : ℝ))) (hrpow_pos (-(6 / 10 : ℝ))).le
        nlinarith only [hmul, hsp]
      have h599 : (n : ℝ) ^ (-(599 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (599 / 1000 : ℝ) (by norm_num)))
      linarith only [h1, hrew, h2, h599]
    have htri : |q_M * s - 2 * Real.log (k : ℝ)| ≤ |q_M - q_lo| * s + |q_lo * s - 2 * Real.log (k : ℝ)| := by
      have hrew : q_M * s - 2 * Real.log (k : ℝ) = (q_M - q_lo) * s + (q_lo * s - 2 * Real.log (k : ℝ)) := by ring
      rw [hrew]
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have := abs_add_le ((q_M - q_lo) * s) (q_lo * s - 2 * Real.log (k : ℝ))
      rwa [abs_mul, abs_of_nonneg hs_nn] at this
    linarith only [htri, hdiff_s, hqlo_k]
  -- `q_M * t_cap / 2 ≤ 1 / 100` AND `t_cap ≤ s / (log n)^3`!
  have hqM_le_3rpow : q_M ≤ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
    nlinarith only [hqM_le_2p, hpM_sm, hpM_pos, hpM_hi2]
  have hqM_logn_le : q_M * Real.log (n : ℝ) ≤ 3 * (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
    have h1 := mul_le_mul hqM_le_3rpow hlog_rpow hlogn_pos.le (by positivity)
    have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    linarith only [h1, hsp, show 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)
        = 3 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring]
  have hqtcap_le_rpow : q_M * t_cap ≤ 3 * (n : ℝ) ^ (-(139 / 2000 : ℝ)) := by
    have hsq : (q_M * t_cap) ^ 2 ≤ (3 * (n : ℝ) ^ (-(139 / 2000 : ℝ))) ^ 2 := by
      have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hqM_pos.le)
      have hrew1 : (q_M * t_cap) ^ 2 = (2 + ε / 4) * (q_M * Real.log (k : ℝ)) := by
        rw [mul_pow, ht2]; field_simp [ne_of_gt hqM_pos]
      have hrew2 : (3 * (n : ℝ) ^ (-(139 / 2000 : ℝ))) ^ 2 = 9 * (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
        rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrew1, hrew2]
      have hqk : q_M * Real.log (k : ℝ) ≤ 3 * (n : ℝ) ^ (-(139 / 1000 : ℝ)) :=
        le_trans (mul_le_mul_of_nonneg_left hlogk_le hqM_pos.le) hqM_logn_le
      nlinarith only [hqk, hε0, hε2, hrpow_pos (-(139 / 1000 : ℝ))]
    have hnn : 0 ≤ q_M * t_cap := mul_nonneg hqM_pos.le (Real.sqrt_nonneg _)
    nlinarith only [hsq, hnn, hrpow_pos (-(139 / 2000 : ℝ))]
  have hqtcap_gap : q_M * t_cap / 2 ≤ 1 / 100 := by
    have h139 : (n : ℝ) ^ (-(139 / 2000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (139 / 2000 : ℝ) (by norm_num)))
    linarith only [hqtcap_le_rpow, h139]
  have htcap_le_s_log3 : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlogn_pos 3)]
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
      linarith only [(abs_le.mp hqM_s_close).1, hlogk_ge, hlogn10]
    have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
      have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [h1, h2]
    have hprod : q_M * (t_cap * (Real.log (n : ℝ)) ^ 3) ≤ q_M * s := by
      have h1 : q_M * (t_cap * (Real.log (n : ℝ)) ^ 3) = (q_M * t_cap) * (Real.log (n : ℝ)) ^ 3 := by ring
      rw [h1]
      have h2 := mul_le_mul hqtcap_le_rpow hlog3 (pow_nonneg hlogn_pos.le 3) (by positivity)
      have hsp : (n : ℝ) ^ (-(139 / 2000 : ℝ)) * (n : ℝ) ^ (3 / 1000 : ℝ) = (n : ℝ) ^ (-(133 / 2000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h133 : (n : ℝ) ^ (-(133 / 2000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (hrpow_pos _)]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      have h3 : 3 * (n : ℝ) ^ (-(139 / 2000 : ℝ)) * (n : ℝ) ^ (3 / 1000 : ℝ) ≤ 3 := by
        rw [mul_assoc, hsp]; linarith only [h133]
      linarith only [h2, h3, hqs_ge, hlogn10]
    exact (mul_le_mul_iff_right₀ hqM_pos).mp hprod
  -- Helper calling `engine1_tame_mass_single` at `(M, k)`, `(M_lo, K)`, `(M_lo, k)`:
  have hcall_tame : ∀ (M' k' : ℕ), 1 ≤ M' → M' < N → (10 : ℕ) ^ 94 + 1 ≤ k' → k' ≤ n →
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k' : ℝ) →
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) →
      (M' : ℝ) / (N : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) →
      |(-Real.log (1 - (M' : ℝ) / (N : ℝ))) * ((n : ℝ) / (k' : ℝ)) - 2 * Real.log (k' : ℝ)| ≤ 1 / 100 →
      let q' : ℝ := -Real.log (1 - (M' : ℝ) / (N : ℝ))
      let tc' : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k' : ℝ) / q')
      let L2' : ℝ := 2 * (k' : ℝ) / q'
      0 < gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ))
      ∧ (gnmExp n M' (fun G => (Fintype.card (G.Coloring (Fin k')) : ℝ))
          - gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ)))
          / gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ))
        ≤ 4 * (k' : ℝ) ^ (-(ε / 32 : ℝ)) := fun M' k' hM'1 hM'lt hk'94 hk'n hk'rpow hp'lo hp'hi hq's => by
    intro q' tc' L2'
    have hp'_sm : (M' : ℝ) / (N : ℝ) ≤ 2 / (10 : ℝ) ^ 6 := by linarith only [hp'hi, hn14_small]
    have hp'_2log : (M' : ℝ) / (N : ℝ) ≤ 2 / Real.log (n : ℝ) := by
      have h1 : 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 2 / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlogn_pos]
        have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h139 : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (hrpow_pos _)]; exact Real.one_le_rpow hn_ge1 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hlog_rpow (hrpow_pos (-(14 / 100 : ℝ))).le
        rw [hsp] at hmul; linarith only [hmul, h139,
          show 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ) = 2 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ)) by ring]
      exact le_trans hp'hi h1
    have hq'_ge : (M' : ℝ) / (N : ℝ) ≤ q' := by
      dsimp only [q']; linarith only [log_one_sub_le (show (M' : ℝ) / (N : ℝ) < 1 by linarith only [hp'_sm])]
    have hq'_pos : 0 < q' := lt_of_lt_of_le (by positivity) (le_trans hp'lo hq'_ge)
    have hq'_le_2p : q' ≤ (M' : ℝ) / (N : ℝ) + ((M' : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp only [q']; linarith only [le_log_one_sub_quad (show (0 : ℝ) ≤ (M' : ℝ) / (N : ℝ) by positivity) (by linarith only [hp'_sm])]
    have hq'_small : q' ≤ 1 / (25000 : ℝ) ^ 2 := by
      have hp'_nn : (0 : ℝ) ≤ (M' : ℝ) / (N : ℝ) := by positivity
      have hn14_tiny : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hsq : ((10 : ℝ) ^ 6) ^ 2 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn001 2
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hle := hrpow_mono (2 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num)
        linarith only [hsq, hrw, hle, show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
      nlinarith only [hq'_le_2p, hp'hi, hn14_tiny, hp'_nn]
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
    have hlogk'_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k' : ℝ) := by
      have h := Real.log_le_log (hrpow_pos _) hk'rpow; rwa [Real.log_rpow hn_pos] at h
    have hqs'_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q' * ((n : ℝ) / (k' : ℝ)) := by
      linarith only [(abs_le.mp hq's).1, hlogk'_ge, hlogn10]
    have hs'_lo : 200 / q' ≤ (n : ℝ) / (k' : ℝ) := by
      rw [div_le_iff₀ hq'_pos]; linarith only [hqs'_ge, hlogn10]
    have hs'_hi : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 100 := by
      have hk'_ge100 : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 100 ≤ k' by omega)
      exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk'_ge100
    have hσ'_le_n13 : 1 / Real.sqrt q' ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [one_div_le (Real.sqrt_pos.mpr hq'_pos) (hrpow_pos _), Real.le_sqrt (by positivity) hq'_pos.le, one_div]
      have hsq : ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ 2 = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hsq]
      have hlog2_2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn10]
      have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
        nlinarith only [hlog2_2, hrpow_pos (-(2 / 3 : ℝ))]
      exact le_trans h1 (le_trans hp'lo hq'_ge)
    have hσ'_small : 1 / Real.sqrt q' ≤ (n : ℝ) / 10000 := by
      have h23 : (10000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (2 / 3 : ℝ) (by norm_num)))
      have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hσ'_le_n13, h23, hmul, hrpow_pos (1 / 3 : ℝ)]
    have hlogk'_ε : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k' : ℝ) := by
      have h1 : (10 : ℝ) ^ 10 / ε ^ 2 ≤ (1 / 3 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) := by
        have hrew : (1 / 3 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) = (1 / 3 * (10 : ℝ) ^ 12) / ε ^ 2 := by ring
        rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
      nlinarith only [h1, hlogn_ε, hlogk'_ge]
    have hk'_ge10 : (10000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 10000 ≤ k' by omega)
    have hσ'_le_k' : 1 / Real.sqrt q' ≤ (k' : ℝ) := le_trans hσ'_le_n13 hk'rpow
    have hsqrt_k'_le : Real.sqrt (k' : ℝ) ≤ (k' : ℝ) := by rw [Real.sqrt_le_left hk'_pos.le]; nlinarith only [hk'_ge10]
    have hpow92_le : (92 / 100 : ℝ) ^ k' ≤ 1 / (2000 * (k' : ℝ) ^ 3) := by
      have hlog92 : Real.log (92 / 100 : ℝ) ≤ -(8 / 100 : ℝ) := by
        have h := log_one_sub_le (x := 8 / 100) (by norm_num)
        linarith [show (1 : ℝ) - 8 / 100 = 92 / 100 by norm_num]
      have hexp1 : (92 / 100 : ℝ) ^ k' ≤ Real.exp (-(8 / 100 : ℝ) * (k' : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 92 / 100) k'), Real.log_pow]
        exact Real.exp_le_exp.mpr (by nlinarith only [hlog92, hk'_pos])
      have hexp_ge : 2000 * (k' : ℝ) ^ 3 ≤ Real.exp ((8 / 100 : ℝ) * (k' : ℝ)) := by
        have hx_nn : 0 ≤ (8 / 100 : ℝ) * (k' : ℝ) := by positivity
        have hsum := Real.sum_le_exp_of_nonneg hx_nn 5
        have hterm4 : ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / ((4 : ℕ).factorial : ℝ)
            ≤ ∑ i ∈ Finset.range 5, ((8 / 100 : ℝ) * (k' : ℝ)) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => ((8 / 100 : ℝ) * (k' : ℝ)) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (by simp)
        have h4 : 2000 * (k' : ℝ) ^ 3 ≤ ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
          have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
          rw [hfac]
          have hrew : ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / 24 = (4096 / 2400000000 : ℝ) * (k' : ℝ) * (k' : ℝ) ^ 3 := by ring
          rw [hrew]
          have hbig : (2000 : ℝ) ≤ (4096 / 2400000000 : ℝ) * (k' : ℝ) := by
            have hk94R : ((10 : ℝ) ^ 94 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k' by omega)
            linarith only [hk94R]
          exact mul_le_mul_of_nonneg_right hbig (pow_nonneg hk'_pos.le 3)
        linarith only [hsum, hterm4, h4]
      rw [neg_mul, Real.exp_neg] at hexp1
      exact le_trans hexp1 (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hexp_ge)
    have hhigh' : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (3 / 4 : ℝ) ^ k' ≤ 1 / 1600 := by
      have h34 : (3 / 4 : ℝ) ^ k' ≤ (92 / 100 : ℝ) ^ k' := pow_le_pow_left₀ (by norm_num) (by norm_num) k'
      have h1 : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') ≤ (k' : ℝ) ^ 2 := by
        have h := mul_le_mul hsqrt_k'_le hσ'_le_k' (by positivity) hk'_pos.le
        linarith only [h, show (k' : ℝ) * (k' : ℝ) = (k' : ℝ) ^ 2 by ring]
      have h2 := mul_le_mul h1 (le_trans h34 hpow92_le) (by positivity) (sq_nonneg _)
      have h3 : (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) = 1 / (2000 * (k' : ℝ)) := by field_simp [ne_of_gt hk'_pos]
      have h4 : 1 / (2000 * (k' : ℝ)) ≤ 1 / 1600 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hk'_ge10])
      linarith only [h2, h3, h4]
    have hl2_tail' : 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
        ≤ (1 / 2 : ℝ) * (k' : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have h1 : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') ≤ (k' : ℝ) ^ 2 := by
        have h := mul_le_mul hsqrt_k'_le hσ'_le_k' (by positivity) hk'_pos.le
        linarith only [h, show (k' : ℝ) * (k' : ℝ) = (k' : ℝ) ^ 2 by ring]
      have h2 : 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
          ≤ 1000 * (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) := by
        have ha : 1000 * (Real.sqrt (k' : ℝ) * (1 / Real.sqrt q')) ≤ 1000 * (k' : ℝ) ^ 2 := by linarith only [h1]
        have hb := mul_le_mul ha hpow92_le (by positivity) (by positivity)
        linarith only [hb, show 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
            = 1000 * (Real.sqrt (k' : ℝ) * (1 / Real.sqrt q')) * (92 / 100 : ℝ) ^ k' by ring]
      have h3 : 1000 * (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) = (1 / 2 : ℝ) * (k' : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg hk'_pos.le, Real.rpow_one, inv_eq_one_div]; field_simp [ne_of_gt hk'_pos]; ring
      have h4 : (k' : ℝ) ^ (-(1 : ℝ)) ≤ (k' : ℝ) ^ (-(ε / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hk'_ge10]) (by linarith only [hε2])
      linarith only [h2, h3, h4]
    have hk'_pow_small : 4 * (10 : ℝ) ^ 10 * (k' : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
      have hk'_neg : (k' : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
        have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk'rpow (by linarith only [hε0])
      linarith only [le_trans hk'_neg hkpow]
    exact engine1_tame_mass_single hε0 hε2 hn hk'94 hk'n hM'1 hM'lt (le_trans (by norm_num) hlogn10)
      hp'_2log hq'_small hs'_lo hs'_hi hqs'_ge hσ'_small hlogk'_ε hhigh' hl2_tail' hk'_pow_small
  have htame_Mk := hcall_tame M k hM1 hM_lt (by omega) hk_le_n hk_ge_rpow hpM_rpow hpM_hi2 hqM_s_close
  dsimp only at htame_Mk
  have htame_MloK := hcall_tame M_lo K hMlo1 hMlo_lt hK94 (by omega) hK_ge_rpow hplo_rpow hplo_hi2
    (le_trans hqlo_K (by norm_num))
  dsimp only at htame_MloK
  have htame_Mlok := hcall_tame M_lo k hMlo1 hMlo_lt (by omega) hk_le_n hk_ge_rpow hplo_rpow hplo_hi2
    (le_trans hqlo_k (by norm_num))
  dsimp only at htame_Mlok
  -- Step 4: Unit-step lower bound `exp ((1 / 4) * s * log k) ≤ E_{G(n, M)}[Y_tame(k)] / k!` via `gnm_step_tame_lower_bound_general`!
  have hZ_Mlo_k : Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ)) ≤ Z_all_gnm n M_lo k := by
    set s_K : ℝ := (n : ℝ) / (K : ℝ)
    set tc_K : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (K : ℝ) / q_lo)
    set L2_K : ℝ := 2 * (K : ℝ) / q_lo
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hlogK_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
      have h := Real.log_le_log (hrpow_pos _) hK_ge_rpow; rwa [Real.log_rpow hn_pos] at h
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast (show K ≤ n by omega))
    have hqlo_le_3 : q_lo ≤ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by nlinarith only [hqlo_le_2p, hplo_sm, hplo_pos, hplo_hi2]
    have hqlo_logn : q_lo * Real.log (n : ℝ) ≤ 1 := by
      have h1 := mul_le_mul hqlo_le_3 hlog_rpow hlogn_pos.le (by positivity)
      have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h139 : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (139 / 1000 : ℝ) (by norm_num)))
      rw [mul_assoc, hsp] at h1; linarith only [h1, h139]
    have hqlo_tcK : q_lo * tc_K ≤ 2 := by
      have hsq : (q_lo * tc_K) ^ 2 ≤ 4 := by
        have ht2 : tc_K ^ 2 = (2 + ε / 4) * Real.log (K : ℝ) / q_lo :=
          Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogK_ge, hlogn10])) hqlo_pos.le)
        have hrew : (q_lo * tc_K) ^ 2 = (2 + ε / 4) * (q_lo * Real.log (K : ℝ)) := by
          rw [mul_pow, ht2]; field_simp [ne_of_gt hqlo_pos]
        rw [hrew]
        have hqk : q_lo * Real.log (K : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hlogK_le hqlo_pos.le) hqlo_logn
        nlinarith only [hqk, hε0, hε2]
      nlinarith only [hsq, mul_nonneg hqlo_pos.le (Real.sqrt_nonneg ((2 + ε / 4) * Real.log (K : ℝ) / q_lo))]
    have hs_le_sK : s ≤ s_K := div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast Nat.le_succ K)
    have htcK_le : tc_K ≤ s_K / 20 := by
      have hqsK_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_lo * s_K := by
        linarith only [(abs_le.mp hqlo_K).1, hlogK_ge, hlogn10]
      have h1 : q_lo * (20 * tc_K) ≤ q_lo * s_K := by linarith only [hqlo_tcK, hqsK_ge, hlogn10]
      have h2 : 20 * tc_K ≤ s_K := (mul_le_mul_iff_right₀ hqlo_pos).mp h1
      linarith only [h2]
    have hsK_ge1000 : 1000 ≤ s_K := by
      have hqsK_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_lo * s_K := by
        linarith only [(abs_le.mp hqlo_K).1, hlogK_ge, hlogn10]
      have hqlo_sm : q_lo ≤ 1 / 10000 := by nlinarith only [hqlo_le_2p, hplo_sm, hplo_pos]
      have hsK_nn : 0 ≤ s_K := by dsimp only [s_K]; positivity
      nlinarith only [hqsK_ge, hqlo_sm, hlogn10, hsK_nn]
    set s_min : ℕ := Nat.floor (s_K - tc_K)
    have hs_min_ge : (9 / 10 : ℝ) * s_K ≤ (s_min : ℝ) := by
      have hfl : s_K - tc_K - 1 ≤ (s_min : ℝ) := by linarith [Nat.lt_floor_add_one (s_K - tc_K)]
      linarith only [hfl, htcK_le, hsK_ge1000]
    have hs_min_ge100 : 100 ≤ s_min := by
      have : (100 : ℝ) ≤ (s_min : ℝ) := by linarith only [hs_min_ge, hsK_ge1000]
      exact_mod_cast this
    have hdmax_le : s_min / K + 1 ≤ s_min / 100 := by
      have hK_ge200 : 200 ≤ K := by omega
      have hdiv_le : s_min / K ≤ s_min / 200 := Nat.div_le_div_left hK_ge200 (by omega)
      have hs_min_200 : 200 ≤ s_min := by
        have : (200 : ℝ) ≤ (s_min : ℝ) := by linarith only [hs_min_ge, hsK_ge1000]
        exact_mod_cast this
      omega
    have hA_min : ∀ σ ∈ tameColorings n K tc_K L2_K, ∀ c : Fin K, s_min ≤ (colorClassFinset σ c).card := by
      intro σ hσ c; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).1])
    have hN1 : 1 ≤ N := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge, hnR]
      exact_mod_cast h1
    have hstep := gnm_step_tame_lower_bound_general (n := n) (M := M_lo) (k := K) (s_min := s_min)
      hN1 hMlo_lt (by omega) (by omega) (by omega) (tameColorings n K tc_K L2_K) hA_min
    dsimp only at hstep
    have hEtameK_ge : 1 / (2 * ω n) ≤ gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ) := by
      have hK_pow1 : 4 * (K : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
        have h1 : (K : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
          have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
          rw [← hrw]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hK_ge_rpow (by linarith only [hε0])
        linarith only [h1, hkpow]
      have hrat : gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin K)) : ℝ))
          ≤ 2 * gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) := by
        have h := (div_le_iff₀ htame_MloK.1).mp (le_trans htame_MloK.2 hK_pow1); linarith only [h]
      have hKspec := K_gnm_spec (n := n) (m := M_lo) (η := 1 / ω n) (by omega) hMlo_lt.le
        ((div_le_one (by linarith only [hωlo])).mpr (by linarith only [hωlo]))
      have hZ_lo : 1 / ω n ≤ gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin K)) : ℝ)) / (K.factorial : ℝ) := by
        rw [← Z_all_gnm_eq_div_factorial]; exact hKspec.2.2.1
      have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have hdiv := div_le_div_of_nonneg_right hrat hfac_pos.le
      linarith only [hZ_lo, hdiv, show 1 / (2 * ω n) = (1 / ω n) / 2 by ring,
        show 2 * gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)
            = 2 * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) by ring]
    set d_max : ℕ := s_min / K + 1
    set ΔF : ℕ := s_min * (s_min - d_max) - s_min.choose 2
    have hΔF_ge : (38 / 100 : ℝ) * s ^ 2 ≤ (ΔF : ℝ) := by
      have hnat : 98 * s_min * s_min ≤ 200 * ΔF + 200 * s_min := by
        have h2ch : 2 * s_min.choose 2 = s_min * (s_min - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self s_min).two_dvd
        have hd : 100 * d_max ≤ s_min := by dsimp only [d_max]; omega
        have hch_le : s_min.choose 2 ≤ s_min * (s_min - d_max) := by
          rw [Nat.choose_two_right]
          exact Nat.div_le_of_le_mul (by
            have h1 : s_min - 1 ≤ 2 * (s_min - d_max) := by omega
            calc s_min * (s_min - 1) ≤ s_min * (2 * (s_min - d_max)) := Nat.mul_le_mul_left s_min h1
              _ = 2 * (s_min * (s_min - d_max)) := by ring)
        have h2Δ : 2 * ΔF + s_min * (s_min - 1) = 2 * (s_min * (s_min - d_max)) := by dsimp only [ΔF]; omega
        have hsub : s_min * (s_min - d_max) + s_min * d_max = s_min * s_min := by
          rw [← Nat.mul_add]; congr 1; omega
        have hsub1 : s_min * (s_min - 1) + s_min = s_min * s_min := by
          rw [← Nat.mul_succ]; congr 1; omega
        have hmd : 100 * (s_min * d_max) ≤ s_min * s_min := by
          calc 100 * (s_min * d_max) = s_min * (100 * d_max) := by ring
            _ ≤ s_min * s_min := Nat.mul_le_mul_left s_min hd
        have h98 : 98 * s_min * s_min = 98 * (s_min * s_min) := by ring
        omega
      have hR : 98 * (s_min : ℝ) * (s_min : ℝ) ≤ 200 * (ΔF : ℝ) + 200 * (s_min : ℝ) := by exact_mod_cast hnat
      have hsmin_s : (9 / 10 : ℝ) * s ≤ (s_min : ℝ) := by linarith only [hs_min_ge, hs_le_sK]
      have hsmin_100 : (100 : ℝ) ≤ (s_min : ℝ) := by exact_mod_cast hs_min_ge100
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      nlinarith only [hR, hsmin_s, hsmin_100, hs_nn]
    have hpow_eq : (1 - p_lo) ^ ΔF = Real.exp (-q_lo * (ΔF : ℝ)) := by
      rw [← Real.exp_log (pow_pos (by linarith only [hplo_sm] : 0 < 1 - p_lo) ΔF), Real.log_pow]
      dsimp only [q_lo]; congr 1; ring
    have hcount_eq : gnmExp n M_lo (fun G => (coloringSubsetCount (tameColorings n K tc_K L2_K) G : ℝ))
        = gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) := rfl
    rw [hcount_eq] at hstep
    have hstep_comb : 1 / ((k : ℝ) * (2 * ω n)) ≤ Real.exp (-q_lo * (ΔF : ℝ)) * Z_all_gnm n M_lo k := by
      rw [← hpow_eq]
      have ha : (1 / (k : ℝ)) * (1 / (2 * ω n))
          ≤ (1 / (k : ℝ)) * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hEtameK_ge (by positivity)
      exact le_trans (by linarith only [ha, show 1 / ((k : ℝ) * (2 * ω n)) = (1 / (k : ℝ)) * (1 / (2 * ω n)) by ring]) hstep
    have hZ_ge_exp : Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) ≤ Z_all_gnm n M_lo k := by
      have hmul := mul_le_mul_of_nonneg_left hstep_comb (Real.exp_pos (q_lo * (ΔF : ℝ))).le
      have hcan : Real.exp (q_lo * (ΔF : ℝ)) * (Real.exp (-q_lo * (ΔF : ℝ)) * Z_all_gnm n M_lo k) = Z_all_gnm n M_lo k := by
        rw [← mul_assoc, ← Real.exp_add, show q_lo * (ΔF : ℝ) + -q_lo * (ΔF : ℝ) = 0 by ring, Real.exp_zero, one_mul]
      linarith only [hmul, hcan, show Real.exp (q_lo * (ΔF : ℝ)) * (1 / ((k : ℝ) * (2 * ω n)))
          = Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) by ring]
    have hexp_margin : Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
        ≤ Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) := by
      have hden_pos : 0 < (k : ℝ) * (2 * ω n) := mul_pos (by positivity) (by linarith only [hωlo])
      rw [le_div_iff₀ hden_pos, ← Real.exp_log hden_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hqs_lo : (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ q_lo * s := by
        linarith only [(abs_le.mp hqlo_k).1, hlogk_ge, hlogn10]
      have hqΔF : (72 / 100 : ℝ) * s * Real.log (k : ℝ) ≤ q_lo * (ΔF : ℝ) := by
        have h1 : q_lo * ((38 / 100 : ℝ) * s ^ 2) ≤ q_lo * (ΔF : ℝ) := mul_le_mul_of_nonneg_left hΔF_ge hqlo_pos.le
        have h2 : (38 / 100 : ℝ) * s * ((19 / 10 : ℝ) * Real.log (k : ℝ)) ≤ (38 / 100 : ℝ) * s * (q_lo * s) :=
          mul_le_mul_of_nonneg_left hqs_lo (by dsimp only [s]; positivity)
        have h3 : (38 / 100 : ℝ) * s * (q_lo * s) = q_lo * ((38 / 100 : ℝ) * s ^ 2) := by ring
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [h1, h2, h3, hs_nn, hlogk_pos]
      have hlog_den : Real.log ((k : ℝ) * (2 * ω n)) ≤ 3 * Real.log (k : ℝ) := by
        rw [Real.log_mul (by positivity) (by linarith only [hωlo])]
        have h2ω : 2 * ω n ≤ (k : ℝ) ^ 2 := by
          have hk_ge : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
          have hωk : ω n ≤ (k : ℝ) := le_trans hωhi (le_trans hlog_rpow (le_trans (hrpow_mono _ _ (by norm_num)) hk_ge_rpow))
          nlinarith only [hωk, hk_ge]
        have h := Real.log_le_log (by linarith only [hωlo]) h2ω
        rw [Real.log_pow] at h; push_cast at h; linarith only [h]
      have hs_ge100 : 100 ≤ s := by
        have hqlo_sm : q_lo ≤ 1 / 10000 := by nlinarith only [hqlo_le_2p, hplo_sm, hplo_pos]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [hqs_lo, hqlo_sm, hlogk_ge, hlogn10, hs_nn]
      nlinarith only [hqΔF, hlog_den, hs_ge100, hlogk_pos]
    exact le_trans hexp_margin hZ_ge_exp
  -- Window transfer from `M_lo` to `M`!
  have hEtame_Mk_ge : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
      ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
    set tc_lo : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_lo)
    set L2_lo : ℝ := 2 * (k : ℝ) / q_lo
    set A_lo := tameColorings n k tc_lo L2_lo
    have hk_pow1 : 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
      have h1 : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
        have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(1 / 3 * (ε / 32) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [← hrw]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk_ge_rpow (by linarith only [hε0])
      linarith only [h1, hkpow]
    have hElo_ge : (1 / 2 : ℝ) * Z_all_gnm n M_lo k
        ≤ gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) := by
      have hrat := (div_le_iff₀ htame_Mlok.1).mp (le_trans htame_Mlok.2 hk_pow1)
      have hcnt : gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ))
          = gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) := rfl
      rw [hcnt, Z_all_gnm_eq_div_factorial]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hdiv := div_le_div_of_nonneg_right (show gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          ≤ 2 * gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) by linarith only [hrat]) hfac_pos.le
      linarith only [hdiv, show 2 * gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) / (k.factorial : ℝ)
          = 2 * (gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) / (k.factorial : ℝ)) by ring]
    have htc_lo_le : tc_lo ≤ s := by
      have hqlo_le_3 : q_lo ≤ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by nlinarith only [hqlo_le_2p, hplo_sm, hplo_pos, hplo_hi2]
      have hqlo_logn : q_lo * Real.log (n : ℝ) ≤ 1 := by
        have h1 := mul_le_mul hqlo_le_3 hlog_rpow hlogn_pos.le (by positivity)
        have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h139 : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (139 / 1000 : ℝ) (by norm_num)))
        rw [mul_assoc, hsp] at h1; linarith only [h1, h139]
      have hqtc : q_lo * tc_lo ≤ 4 := by
        have hsq : (q_lo * tc_lo) ^ 2 ≤ 16 := by
          have ht2 : tc_lo ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_lo :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hqlo_pos.le)
          have hrew : (q_lo * tc_lo) ^ 2 = (2 + ε / 4) * (q_lo * Real.log (k : ℝ)) := by
            rw [mul_pow, ht2]; field_simp [ne_of_gt hqlo_pos]
          rw [hrew]
          have hqk : q_lo * Real.log (k : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hlogk_le hqlo_pos.le) hqlo_logn
          nlinarith only [hqk, hε0, hε2]
        nlinarith only [hsq, mul_nonneg hqlo_pos.le (Real.sqrt_nonneg ((2 + ε / 4) * Real.log (K : ℝ) / q_lo))]
      have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_lo * s := by
        linarith only [(abs_le.mp hqlo_k).1, hlogk_ge, hlogn10]
      exact (mul_le_mul_iff_right₀ hqlo_pos).mp (by linarith only [hqtc, hqs_ge, hlogn10])
    have hF_Alo_le : ∀ σ ∈ A_lo, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * s := by
      intro σ hσ; rw [card_monoEdges σ]; push_cast
      have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ 2 * s := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2, htc_lo_le]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_mul, htot] at hsum; exact hsum
    have hNM_ge : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM_lt.le]
      have hM_le : (M : ℝ) ≤ (N : ℝ) / 50000 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this]
      linarith only [hM_le, hN_pos]
    have hns_small : (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith only [hNM_ge, hN_pos])]
      have hs_n100 : s ≤ (n : ℝ) / 100 := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk100
      nlinarith only [hs_n100, hN_ge, hNM_ge, hn_pos]
    have htransfer_exp : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
        ≤ (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) ^ (M - M_lo) := by
      have hbase_pos : 0 < 1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ) := by linarith only [hns_small]
      rw [← Real.exp_log (pow_pos hbase_pos _), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog_ge : -2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)) ≤ Real.log (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) := by
        have hx_nn : 0 ≤ (n : ℝ) * s / ((N - M : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg hn_pos.le (by dsimp only [s]; positivity)) (by linarith only [hNM_ge, hN_pos])
        have hq := le_log_one_sub_quad hx_nn hns_small; nlinarith only [hq, hx_nn, hns_small]
      have hMdiff : ((M - M_lo : ℕ) : ℝ) ≤ 2 * (ΔW + 1) := by
        rw [Nat.cast_sub hM_ge_lo]; linarith only [(abs_le.mp hM_win).2, (abs_le.mp hM_lo_win).1]
      have hΔW1_le : 2 * (ΔW + 1) ≤ 4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        have hΔW_le : ΔW ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
          dsimp only [ΔW]
          exact mul_le_mul hωhi (Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)]))
            (Real.sqrt_nonneg _) hlogn_pos.le
        have hpN_le : p n * (N : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
          have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
          have hp_2log : p n ≤ 2 / Real.log (n : ℝ) := by
            rw [le_div_iff₀ hlogn_pos]
            have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have h139 : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (hrpow_pos _)]; exact Real.one_le_rpow hn_ge1 (by norm_num)
            have hmul := mul_le_mul hphi hlog_rpow hlogn_pos.le (hrpow_pos _).le
            rw [hsp] at hmul; linarith only [hmul, h139]
          have hmul := mul_le_mul hp_2log hN_le (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul, show 2 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) ^ 2 / Real.log (n : ℝ) by ring]
        have hsq_le : Real.sqrt (p n * (N : ℝ)) ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
          rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hlogn_pos.le]; exact hpN_le
        have hprod : Real.log (n : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) = (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
            Real.mul_self_sqrt hlogn_pos.le
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogn_pos)]
          linarith only [hsq, show (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))
              = (n : ℝ) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) by ring]
        have hΔW_bound : ΔW ≤ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hsq_le hlogn_pos.le; linarith only [hΔW_le, this, hprod]
        have h1_le : 1 ≤ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have hsq1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr (by linarith only [hlogn10])
          nlinarith only [hn_ge1, hsq1]
        linarith only [hΔW_bound, h1_le]
      have hfrac_le : (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 8 * s / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hNM_ge, hN_pos]) hn_pos]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [hNM_ge, hN_ge, hs_nn, hn_pos]
      have hprod_le : ((M - M_lo : ℕ) : ℝ) * (2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)))
          ≤ (1 / 10 : ℝ) * s * Real.log (k : ℝ) := by
        have h1 : ((M - M_lo : ℕ) : ℝ) * (2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)))
            ≤ (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) * (2 * (8 * s / (n : ℝ))) :=
          mul_le_mul (le_trans hMdiff hΔW1_le) (by linarith only [hfrac_le]) (by positivity) (by positivity)
        have h2 : (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) * (2 * (8 * s / (n : ℝ)))
            = 64 * s * Real.sqrt (Real.log (n : ℝ)) := by field_simp [ne_of_gt hn_pos]; ring
        have h3 : 64 * Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 10 : ℝ) * Real.log (k : ℝ) := by
          have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 10000 := by
            rw [Real.sqrt_le_left (by positivity)]
            have h108 : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ) := le_trans (by norm_num) hlogn10
            nlinarith only [h108, hlogn_pos]
          linarith only [hsq, hlogk_ge, hlogn_pos]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [h1, h2, h3, hs_nn]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg (M - M_lo))
      linarith only [hmul, hprod_le]
    have hEM_all_ge : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
        * (gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ))
        ≤ Z_all_gnm n M k := by
      have hAlo_le_all : gnmExp n M (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n M k := by
        rw [Z_all_gnm_eq_div_factorial]
        exact div_le_div_of_nonneg_right (gnmExp_coloringSubsetCount_le_card_coloring_e1 n M k A_lo) (Nat.cast_nonneg _)
      refine le_trans ?_ hAlo_le_all
      rw [gnmExp_coloringSubsetCount (n := n) (m := M_lo) A_lo,
          gnmExp_coloringSubsetCount (n := n) (m := M) A_lo,
          mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => ?_) (Nat.cast_nonneg _)
      have hF_le := hF_Alo_le σ hσ
      have hFM_le : (monoEdges σ).card + M ≤ N := by
        have h1 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 4 := by
          have hs_n100 : s ≤ (n : ℝ) / 100 := by
            have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
            dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk100
          nlinarith only [hF_le, hs_n100, hN_ge, hn_pos]
        have h2 : (M : ℝ) ≤ (N : ℝ) / 4 := by
          have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [h1, h2, hN_pos])
      rw [← card_monoEdges σ]
      have hwin_σ := choose_sub_div_choose_window_ratio_ge (N := N) (F := (monoEdges σ).card)
        (m₁ := M_lo) (m₂ := M) hM_ge_lo hFM_le hM_lt
      have hbase_le : 1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 1 - ((monoEdges σ).card : ℝ) / ((N - M : ℕ) : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hF_le (show (0 : ℝ) ≤ ((N - M : ℕ) : ℝ) by positivity)
        linarith only [hdiv]
      have hpow_le : (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) ^ (M - M_lo)
          ≤ (1 - ((monoEdges σ).card : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_lo) :=
        pow_le_pow_left₀ (by linarith only [hns_small]) hbase_le (M - M_lo)
      have hprob_nn : 0 ≤ (((N - (monoEdges σ).card).choose M_lo : ℕ) : ℝ) / (N.choose M_lo : ℝ) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_right (le_trans htransfer_exp hpow_le) hprob_nn) hwin_σ
    have hEtame_half : (1 / 2 : ℝ) * Z_all_gnm n M k
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
      have hrat := (div_le_iff₀ htame_Mk.1).mp (le_trans htame_Mk.2 hk_pow1)
      rw [Z_all_gnm_eq_div_factorial]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hle2 : gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          ≤ 2 * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
        dsimp only [t_cap, L2_cap, q_M, p_M]; linarith only [hrat]
      have hdiv := div_le_div_of_nonneg_right hle2 hfac_pos.le
      linarith only [hdiv, show 2 * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ)
          = 2 * (gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ)) by ring]
    have hcomb1 : (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ))
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
      have h1 : (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
          ≤ gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hZ_Mlo_k (by norm_num)) hElo_ge
      have h2 : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ)) * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ)))
          ≤ Z_all_gnm n M k :=
        le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hEM_all_ge
      have h3 : (1 / 2 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
          * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))))
          = (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
        have hadd : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ)) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
            = Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        linarith only [hadd, show (1 / 2 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
            * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))))
            = (1 / 4 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
                * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))) by ring]
      exact le_trans (by linarith only [h3, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]) hEtame_half
    have h14_le : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
        ≤ (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
      have h4_le : (4 : ℝ) ≤ Real.exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ)) := by
        have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqM_s_close).1, hlogk_ge, hlogn10]
        have hs_ge1 : 1 ≤ s := by
          have hqM_sm : q_M ≤ 1 := by nlinarith only [hqM_le_2p, hpM_sm, hpM_pos]
          have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
          nlinarith only [hqs_ge, hqM_sm, hlogn10, hs_nn]
        have harg : (4 : ℝ) ≤ (3 / 20 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hs_ge1, hlogk_ge, hlogn10]
        linarith only [Real.add_one_le_exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ)), harg]
      have hmul := mul_le_mul_of_nonneg_left h4_le (Real.exp_pos ((1 / 4 : ℝ) * s * Real.log (k : ℝ))).le
      have hadd : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * Real.exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ))
          = Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [hmul, hadd]
    exact le_trans h14_le hcomb1
  exact ⟨hn, by omega, hk_le_n, hM1, hM_lt, hpM_rpow, hpM_hi2, hk_ge_rpow, hk_le_rpow, hqM_s_close,
    hqtcap_gap, htcap_le_s_log3, htame_Mk.1, htame_Mk.2, hEtame_Mk_ge⟩

/-! ### Part 3: Unified Sparse-Regime Doob-DP Wrapper (`engine1_dp_single`, Cases I & II) -/

/-- Engine 1 heavy-cell / Doob-DP truncation cutoff `ρ_D := max ⌈300 s_max^2 / n⌉ ⌈4 log n⌉`. -/
noncomputable def engine1Cutoff (n s_max : ℕ) : ℕ :=
  max (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ))) (Nat.ceil (4 * Real.log (n : ℝ)))

set_option maxHeartbeats 1200000 in
/-- **Unified Single-Scale Engine 1 Doob-DP Light-Table Bound (Paper 13 Theorem 3.6):**
Covers BOTH **Case I bulk** (`n' = n`, `h_def = 0`, `k_top = 0`) and **Case II heterogeneous
residual** (`n / 2 ≤ n' ≤ n`, `h_def = n - n'`, `k_top * (s_max / 2) ≤ n - n'`) on
`Equiv.Perm (Fin n')`, yielding
`(∑ p, 1_{Region I(ρ_D)} * exp(t * C(σ₀, τ₀ ∘ p))) / n'!`
`≤ exp((exp t - 1) * F(σ₀) * F(τ₀) / C(n', 2) + (1 / 100) * (n - n') + (1 / 8) * n^{-1/20})`. -/
theorem engine1_dp_single {n n' k s_max : ℕ} {t t_cap : ℝ}
    (hn : 10000 ≤ n) (hn'_lo : n / 2 ≤ n') (hn'_hi : n' ≤ n)
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (_hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (ht_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ t)
    (ht_hi : t ≤ 6 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hts_lo : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ t * ((n : ℝ) / (k : ℝ)))
    (hts_hi : t * ((n : ℝ) / (k : ℝ)) ≤ 6 * Real.log (n : ℝ))
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (htcap_nn : 0 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (σ₀ τ₀ : Fin n' → Fin k)
    (hσ_hi : ∀ i : Fin k, (colorClassFinset σ₀ i).card ≤ s_max)
    (hτ_hi : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (hdef_sum : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ₀ i).card : ℝ)) ≤ ((n - n' : ℕ) : ℝ))
    (hktop_le : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)).card : ℝ)
        * ((s_max : ℝ) / 2) ≤ ((n - n' : ℕ) : ℝ)) :
    let ρ := engine1Cutoff n s_max
    (∑ p : Equiv.Perm (Fin n'),
        if isRegionI ρ σ₀ (τ₀ ∘ p) then Real.exp (t * (overlapBadEdges σ₀ (τ₀ ∘ p) : ℝ)) else 0)
      / (n'.factorial : ℝ)
      ≤ Real.exp (
          (Real.exp t - 1) * (((monoEdges σ₀).card : ℝ) * ((monoEdges τ₀).card : ℝ) / (n'.choose 2 : ℝ))
          + (1 / 100 : ℝ) * ((n - n' : ℕ) : ℝ)
          + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) := by
  intro ρ
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set h_def : ℝ := ((n - n' : ℕ) : ℝ)
  set k_top : ℕ := ((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  -- Basic bounds on `s`, `s_max`, `n'`, `t`, `ρ`:
  have hs_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_hi, hmul, hrpow_pos (12 / 100 : ℝ)]
  have hs_le_n23 : s ≤ 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 6 * Real.log (n : ℝ) / t := (le_div_iff₀ ht0).mpr (by linarith only [hts_hi])
    have h2 : 6 * Real.log (n : ℝ) / t ≤ 6 * Real.log (n : ℝ) / ((1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht_lo
    have h3 : 6 * Real.log (n : ℝ) / ((1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (hrpow_pos (2 / 3 : ℝ)).ne']; ring
    linarith only [h1, h2, h3]
  have hsmax_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ (s_max : ℝ) := le_trans hs_ge_rpow hs_max_lo
  have hsmax_le_n23 : (s_max : ℝ) ≤ 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, hs_le_n23, hpos,
      show 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 24 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 27 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hs_max_100k : 100000 ≤ s_max := by
    have h1 : (100000 : ℝ) ≤ (s_max : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (le_trans (hrpow_mono (1 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num)) hsmax_ge_rpow))
    exact_mod_cast h1
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hsmax_le_n : (s_max : ℝ) ≤ (n : ℝ) := by
    have h1 : 27 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have h3 : 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (27 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
    nlinarith only [hsmax_le_n23, h1, h2, h3, hrpow_pos (2 / 3 : ℝ)]
  have hn14_tiny : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq : ((10 : ℝ) ^ 6) ^ 2 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have ht1 : t ≤ 1 / 10000 := by linarith only [ht_hi, hn14_tiny]
  have hθ'_le : Real.exp t - 1 ≤ (11 / 10 : ℝ) * t := by
    have hq := exp_quad_upper_on_interval (u := t) (by linarith only [ht1])
    nlinarith only [hq, ht0, ht1]
  have hθ'_ge : t ≤ Real.exp t - 1 := by linarith only [Real.add_one_le_exp t]
  have htsmax_lo : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ t * (s_max : ℝ) :=
    le_trans hts_lo (mul_le_mul_of_nonneg_left hs_max_lo ht0.le)
  have htsmax_hi : t * (s_max : ℝ) ≤ 7 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs_max_hi ht0.le
    linarith only [h1, hts_hi, hlogn_pos]
  -- Bounds on `ρ = engine1Cutoff n s_max`:
  have hρ_ge_4log : 4 * Real.log (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hρ_ge_300 : 300 * (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))
  have hρ_1000 : 1000 ≤ ρ := by
    have h1 : (1000 : ℝ) ≤ (ρ : ℝ) := by linarith only [hρ_ge_4log, hlogn]
    exact_mod_cast h1
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by positivity
  have hρ_le_sum : (ρ : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 5 * Real.log (n : ℝ) := by
    dsimp only [ρ, engine1Cutoff]
    have h1 : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    rw [Nat.cast_max]
    exact max_le (by
      have h301 : 301 * (s_max : ℝ) ^ 2 / (n : ℝ) = 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + (s_max : ℝ) ^ 2 / (n : ℝ) := by ring
      linarith only [h1, h301, hlogn, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity])
      (by linarith only [h2, hlogn, show (0 : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity])
  -- KEY MASTER SMALLNESS BOUND: `t * ρ^2 ≤ 1 / 10^13`!
  have htρ2_tiny : t * (ρ : ℝ) ^ 2 ≤ 1 / (10 : ℝ) ^ 13 := by
    have hcase1 : t * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by
      have hrew : t * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2
          = 301 ^ 2 * (t * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
      rw [hrew]
      have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 27 ^ 3 / (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (s_max : ℝ) ^ 3 ≤ (27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hsmax_pos.le hsmax_le_n23 3
        have h2 : (27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3
            = 27 ^ 3 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
          rw [div_pow, mul_pow,
            show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        have h3 : 27 ^ 3 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 27 ^ 3 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by ring
        linarith only [h1, h2, h3]
      have hmul := mul_le_mul (show 301 ^ 2 * (t * (s_max : ℝ)) ≤ 301 ^ 2 * (7 * Real.log (n : ℝ)) by linarith only [htsmax_hi])
        hs3 (by positivity) (by positivity)
      have hcan : 301 ^ 2 * (7 * Real.log (n : ℝ)) * (27 ^ 3 / (Real.log (n : ℝ)) ^ 3)
          = (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        field_simp [hlogn_pos.ne']
      have hlog2_ge : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
      have hdiv_le : (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (10 : ℝ) ^ 24 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog2_ge
      have hnum : (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (10 : ℝ) ^ 24 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by norm_num
      linarith only [hmul, hcan, hdiv_le, hnum]
    have hcase2 : t * (5 * Real.log (n : ℝ)) ^ 2 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by
      have h1 : t * (5 * Real.log (n : ℝ)) ^ 2 = 25 * t * (Real.log (n : ℝ)) ^ 2 := by ring
      rw [h1]
      have h2 := mul_le_mul ht_hi hlog2_rpow (sq_nonneg _) (by positivity)
      have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h139 : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (139 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      linarith only [h2, hsp, h139,
        show 6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = 6 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring,
        show 25 * t * (Real.log (n : ℝ)) ^ 2 = 25 * (t * (Real.log (n : ℝ)) ^ 2) by ring]
    have hsq_le : (ρ : ℝ) ^ 2 ≤ 2 * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2 + 2 * (5 * Real.log (n : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ hρ_pos.le hρ_le_sum 2
      nlinarith only [h1, sq_nonneg (301 * (s_max : ℝ) ^ 2 / (n : ℝ) - 5 * Real.log (n : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hsq_le ht0.le
    linarith only [hmul, hcase1, hcase2]
  -- Also `s_max / ρ ≥ n^{11/100}`!
  have hsmax_div_ρ : (n : ℝ) ^ (11 / 100 : ℝ) ≤ (s_max : ℝ) / (ρ : ℝ) := by
    rw [le_div_iff₀ hρ_pos]
    have h1 : (n : ℝ) ^ (11 / 100 : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ (s_max : ℝ) / 2 := by
      have hrew : (n : ℝ) ^ (11 / 100 : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ))
          = (301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) / (n : ℝ)) * (s_max : ℝ) := by ring
      rw [hrew]
      have hfac : 301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        have ha : (s_max : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          have h27 : 27 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
          nlinarith only [hsmax_le_n23, h27, hrpow_pos (2 / 3 : ℝ),
            show 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (27 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
        have hb := mul_le_mul_of_nonneg_left ha (hrpow_pos (11 / 100 : ℝ)).le
        have hsp : (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (233 / 300 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hsp2 : (n : ℝ) = (n : ℝ) ^ (67 / 300 : ℝ) * (n : ℝ) ^ (233 / 300 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hbig : (602 : ℝ) ≤ (n : ℝ) ^ (67 / 300 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (67 / 300 : ℝ) (by norm_num)))
        rw [hsp] at hb
        nlinarith only [hb, hsp2, hbig, hrpow_pos (233 / 300 : ℝ),
          show 301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) = 301 * ((n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ)) by ring]
      nlinarith only [hfac, hsmax_pos]
    have h2 : (n : ℝ) ^ (11 / 100 : ℝ) * (5 * Real.log (n : ℝ)) ≤ (s_max : ℝ) / 2 := by
      have ha := mul_le_mul_of_nonneg_left (show 5 * Real.log (n : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 1000 : ℝ) by linarith only [hlog_rpow])
        (hrpow_pos (11 / 100 : ℝ)).le
      have hsp : (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsp2 : (n : ℝ) ^ (12 / 100 : ℝ) = (n : ℝ) ^ (9 / 1000 : ℝ) * (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hbig : (10 : ℝ) ≤ (n : ℝ) ^ (9 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (9 / 1000 : ℝ) (by norm_num)))
      have hrew : (n : ℝ) ^ (11 / 100 : ℝ) * (5 * (n : ℝ) ^ (1 / 1000 : ℝ)) = 5 * (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← hsp]; ring
      nlinarith only [ha, hrew, hsp2, hbig, hsmax_ge_rpow, hrpow_pos (111 / 1000 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left hρ_le_sum (hrpow_pos (11 / 100 : ℝ)).le
    linarith only [hmul, h1, h2]
  -- Choose DP parameters `R_star`, `M_A`, `τ_tail`, `δ_glob`!
  set R_star : ℝ := 1000 * Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) + 2000 * Real.log (n : ℝ)
  set M_A : ℝ := 1 / 10
  set τ_tail : ℝ := 2 * (n : ℝ) ^ (-(100 : ℝ))
  set δ_glob : ℝ := min (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ))
  have hR_le_1000ρ : R_star ≤ 1000 * (ρ : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ (ρ : ℝ) / 4 := by linarith only [hρ_ge_4log]
    have hsq : Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) ≤ (ρ : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hlog_le, hρ_pos]
    dsimp only [R_star]; linarith only [hsq, hlog_le]
  -- Check `hbot_ne` and `hcap_top`!
  set S_top := (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)
  set S_bot := (Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * (colorClassFinset σ₀ i).card)
  have hnbot_ge_n5 : (n : ℝ) / 5 ≤ ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) := by
    have hn'_ge : (n : ℝ) / 2 - 1 ≤ (n' : ℝ) := by
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
      linarith only [hR]
    have hpart : (∑ i ∈ S_top, (colorClassFinset σ₀ i).card) + (∑ i ∈ S_bot, (colorClassFinset σ₀ i).card) = n' := by
      conv_rhs => rw [← sum_card_colorClassFinset σ₀]
      have hcompl : S_bot = (Finset.univ : Finset (Fin k)).filter (fun i => ¬ 4 * (colorClassFinset σ₀ i).card < s_max) := by
        ext i; simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    have htop_sum : ((∑ i ∈ S_top, (colorClassFinset σ₀ i).card : ℕ) : ℝ) ≤ h_def / 2 := by
      push_cast
      calc ∑ i ∈ S_top, ((colorClassFinset σ₀ i).card : ℝ)
          ≤ ∑ _i ∈ S_top, (s_max : ℝ) / 4 := Finset.sum_le_sum fun i hi => by
            have hlt : 4 * (colorClassFinset σ₀ i).card < s_max := (Finset.mem_filter.mp hi).2
            have hR : 4 * ((colorClassFinset σ₀ i).card : ℝ) < (s_max : ℝ) := by exact_mod_cast hlt
            linarith only [hR]
        _ = (k_top : ℝ) * ((s_max : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ h_def / 2 := by linarith only [hktop_le]
    have hhdef_eq : h_def = (n : ℝ) - (n' : ℝ) := by dsimp only [h_def]; rw [Nat.cast_sub hn'_hi]
    have hpartR : ((∑ i ∈ S_top, (colorClassFinset σ₀ i).card : ℕ) : ℝ)
        + ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) = (n' : ℝ) := by exact_mod_cast hpart
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hpartR, htop_sum, hhdef_eq, hn'_ge, hnR]
  have hbot_ne : S_bot.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, Nat.cast_zero] at hnbot_ge_n5
    linarith only [hnbot_ge_n5, hn_pos]
  have hcap_top : s_max ^ 2 ≤ 12 * ρ * ∑ i ∈ S_bot, (colorClassFinset σ₀ i).card := by
    have h1 : (s_max : ℝ) ^ 2 ≤ 12 * (ρ : ℝ) * ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) := by
      have ha : 300 * (s_max : ℝ) ^ 2 ≤ (ρ : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hρ_ge_300
      have hb := mul_le_mul_of_nonneg_left hnbot_ge_n5 (show 0 ≤ 12 * (ρ : ℝ) by positivity)
      nlinarith only [ha, hb, sq_nonneg (s_max : ℝ)]
    exact_mod_cast (by simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h1 : ((s_max ^ 2 : ℕ) : ℝ) ≤ ((12 * ρ * ∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ))
  -- Verify `htail_glob` via `binom_bernstein_tail_le`!
  have htail_glob : ∀ (b_c : ℕ), b_c ≤ s_max → ∀ (x_c y_c : ℝ),
      0 < x_c → x_c ≤ 4 / 5 → x_c * (b_c : ℝ) ≤ 13 * (ρ : ℝ) →
      0 < y_c → y_c ≤ 9 / 10 → |y_c - x_c| * (b_c : ℝ) ≤ 1 / 2 →
      ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|),
        binomPMF b_c y_c m ≤ τ_tail := by
    intro b_c _ x_c y_c _ _ hxb hy0 hy910 hdiff
    have hR2_pos : 0 < R_star / 2 := by dsimp only [R_star]; positivity
    have hsub : (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|)
        ⊆ (range (b_c + 1)).filter (fun m : ℕ => R_star / 2 < |(m : ℝ) - y_c * (b_c : ℝ)|) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmr, hgt⟩
      refine Finset.mem_filter.mpr ⟨hmr, ?_⟩
      have htri : |(m : ℝ) - x_c * (b_c : ℝ)| ≤ |(m : ℝ) - y_c * (b_c : ℝ)| + |y_c - x_c| * (b_c : ℝ) := by
        have heq : (m : ℝ) - x_c * (b_c : ℝ) = ((m : ℝ) - y_c * (b_c : ℝ)) + (y_c - x_c) * (b_c : ℝ) := by ring
        rw [heq]
        have := abs_add_le ((m : ℝ) - y_c * (b_c : ℝ)) ((y_c - x_c) * (b_c : ℝ))
        have hmul_abs : |(y_c - x_c) * (b_c : ℝ)| = |y_c - x_c| * (b_c : ℝ) := by
          rw [abs_mul]; congr 1; exact abs_of_nonneg (Nat.cast_nonneg b_c)
        linarith only [this, hmul_abs]
      have hR_big : 2 ≤ R_star := by dsimp only [R_star]; linarith only [hlogn, Real.sqrt_nonneg ((ρ : ℝ) * Real.log (n : ℝ))]
      linarith only [hgt, htri, hdiff, hR_big]
    have hbern := binom_bernstein_tail_le b_c hy0.le (by linarith only [hy910]) hR2_pos
    dsimp only at hbern
    have hsum_le : ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|), binomPMF b_c y_c m
        ≤ ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star / 2 < |(m : ℝ) - y_c * (b_c : ℝ)|), binomPMF b_c y_c m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
        unfold binomPMF; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0.le _)) (pow_nonneg (by linarith only [hy910]) _)
    refine le_trans (le_trans hsum_le hbern) ?_
    dsimp only [τ_tail]; rw [Real.rpow_def_of_pos hn_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    set σ2 : ℝ := (b_c : ℝ) * y_c * (1 - y_c)
    have hσ2_le : σ2 ≤ 14 * (ρ : ℝ) := by
      have hyb : y_c * (b_c : ℝ) ≤ 14 * (ρ : ℝ) := by
        have h1 : y_c * (b_c : ℝ) - x_c * (b_c : ℝ) ≤ |y_c - x_c| * (b_c : ℝ) := by
          have := le_abs_self (y_c - x_c)
          nlinarith only [this, (Nat.cast_nonneg b_c : (0 : ℝ) ≤ _)]
        have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (show 1 ≤ ρ by omega)
        linarith only [h1, hdiff, hxb, hρ1]
      dsimp only [σ2]; nlinarith only [hyb, hy0, hy910, (Nat.cast_nonneg b_c : (0 : ℝ) ≤ _)]
    have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hy0.le) (by linarith only [hy910])
    have hden_pos : 0 < 4 * (σ2 + R_star / 2) := by linarith only [hσ2_nn, hR2_pos]
    have hrat_ge : 100 * Real.log (n : ℝ) ≤ (R_star / 2) ^ 2 / (4 * (σ2 + R_star / 2)) := by
      rw [le_div_iff₀ hden_pos]
      have hA : 500 * Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) ≤ R_star / 2 := by dsimp only [R_star]; linarith only [hlogn_pos]
      have hB : 1000 * Real.log (n : ℝ) ≤ R_star / 2 := by dsimp only [R_star]; linarith only [Real.sqrt_nonneg ((ρ : ℝ) * Real.log (n : ℝ))]
      have hsqA : 250000 * ((ρ : ℝ) * Real.log (n : ℝ)) ≤ (R_star / 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hA 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; linarith only [h1]
      have hsqB : 1000 * Real.log (n : ℝ) * (R_star / 2) ≤ (R_star / 2) ^ 2 := by nlinarith only [hB, hR2_pos]
      have h1 : 400 * Real.log (n : ℝ) * σ2 ≤ 5600 * ((ρ : ℝ) * Real.log (n : ℝ)) := by
        nlinarith only [hσ2_le, hlogn_pos]
      nlinarith only [hsqA, hsqB, h1, hlogn_pos, hR2_pos]
    linarith only [hrat_ge]
  -- Check `τ_tail` and `δ_glob` hypotheses!
  have hn100_tiny : (n : ℝ) ^ (-(100 : ℝ)) * (n : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn90_le : (n : ℝ) ^ (-(90 : ℝ)) ≤ 1 / (10 : ℝ) ^ 30 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h5 : ((10 : ℝ) ^ 6) ^ 5 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hn001 5
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 5 = (n : ℝ) ^ (5 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h5, hrw, hrpow_mono (5 / 1000 : ℝ) 90 (by norm_num),
      show ((10 : ℝ) ^ 6) ^ 5 = (10 : ℝ) ^ 30 by norm_num]
  have hks5_le : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) ≤ 2 * (n : ℝ) ^ (6 : ℝ) := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hs5 : (s_max : ℝ) ^ 5 ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hsmax_pos.le hsmax_le_n 5
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := one_le_pow₀ hn_ge1
    have hmul : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) ≤ (n : ℝ) * (2 * (n : ℝ) ^ (5 : ℕ)) :=
      mul_le_mul hk_le_n (by linarith only [hs5, h1n]) (by positivity) hn_pos.le
    have hrw : (n : ℝ) * (2 * (n : ℝ) ^ (5 : ℕ)) = 2 * (n : ℝ) ^ (6 : ℝ) := by
      have h6 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h6]; ring
    exact le_trans hmul (le_of_eq hrw)
  have hks5τ : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail ≤ 4 * (n : ℝ) ^ (-(90 : ℝ)) := by
    dsimp only [τ_tail]
    have h1 := mul_le_mul_of_nonneg_right hks5_le (show 0 ≤ 2 * (n : ℝ) ^ (-(100 : ℝ)) by positivity)
    have h6_10 : (n : ℝ) ^ (6 : ℝ) ≤ (n : ℝ) ^ (10 : ℝ) := hrpow_mono 6 10 (by norm_num)
    have h2 : 2 * (n : ℝ) ^ (6 : ℝ) * (2 * (n : ℝ) ^ (-(100 : ℝ))) ≤ 4 * ((n : ℝ) ^ (-(100 : ℝ)) * (n : ℝ) ^ (10 : ℝ)) := by
      nlinarith only [h6_10, hrpow_pos (-(100 : ℝ))]
    linarith only [h1, h2, hn100_tiny]
  have hs_le_ks5 : ∀ p : ℕ, p ≤ 5 → ((s_max : ℝ) ^ p + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := fun p hp => by
    have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hp_le : (s_max : ℝ) ^ p ≤ (s_max : ℝ) ^ 5 := pow_le_pow_right₀ hs1 hp
    nlinarith only [hp_le, hk1, pow_nonneg hsmax_pos.le 5]
  have hδ0 : 0 < δ_glob := by dsimp only [δ_glob]; exact lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le : δ_glob ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))) := min_le_left _ _
  have hδ_quartic : 500 * (ρ : ℝ) * (s_max : ℝ) * δ_glob ^ 4 ≤ 1 / 2 := by
    have h1 : δ_glob ≤ (1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ) := min_le_right _ _
    have hpow := pow_le_pow_left₀ hδ0.le h1 4
    have h4 : ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) ^ 4 = 1 / (1000 * (ρ : ℝ) * (s_max : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h4] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 500 * (ρ : ℝ) * (s_max : ℝ) by positivity)
    have hcan : 500 * (ρ : ℝ) * (s_max : ℝ) * (1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) = 1 / 2 := by
      field_simp [hρ_pos.ne', hsmax_pos.ne']; ring
    linarith only [hmul, hcan]
  have hρ_ge1 : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ_1000
  have hsrρ : Real.sqrt (13 * (ρ : ℝ)) ≤ (ρ : ℝ) := by
    rw [Real.sqrt_le_left hρ_pos.le]; nlinarith only [hρ_ge1]
  have hsrρ1 : Real.sqrt (ρ : ℝ) ≤ (ρ : ℝ) := by
    rw [Real.sqrt_le_left hρ_pos.le]; nlinarith only [hρ_ge1]
  -- Invoke Master Theorem 3.6 (`engine1_doob_dp_bound`)!
  have hdp := engine1_doob_dp_bound (n' := n') (k := k) (s_max := s_max) (ρ := ρ) (r₀ := ρ)
    σ₀ τ₀ (t := t) (R_star := R_star) (M_A := M_A) (τ_tail := τ_tail) (δ_glob := δ_glob)
    (δ_row := 2 * t_cap) (h_def := h_def)
    (Nat.le_succ ρ) hs_max_100k hρ_1000 hσ_hi hτ_hi (by positivity) (Nat.cast_nonneg _)
    hdef_sum hbot_ne hcap_top ht0 ht1
    (by nlinarith only [hθ'_le, htρ2_tiny, sq_nonneg (ρ : ℝ)])
    (by nlinarith only [htρ2_tiny, hρ_ge1, ht0])
    (by nlinarith only [htρ2_tiny])
    (by nlinarith only [htρ2_tiny, hρ_ge1, ht0])
    (by
      have h1 : (1 + Real.sqrt (13 * (ρ : ℝ))) ≤ 2 * (ρ : ℝ) := by linarith only [hsrρ, hρ_ge1]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t * (13 * (ρ : ℝ)) by positivity)
      nlinarith only [h2, htρ2_tiny])
    (by dsimp only [M_A]; norm_num) (by dsimp only [M_A]; norm_num)
    (by dsimp only [M_A]; nlinarith only [hθ'_le, htρ2_tiny, sq_nonneg (ρ : ℝ)])
    (by dsimp only [R_star]; positivity)
    (by
      have hR2 : R_star ^ 2 ≤ 10 ^ 6 * (ρ : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by dsimp only [R_star]; positivity) hR_le_1000ρ 2
        linarith only [this, show (1000 * (ρ : ℝ)) ^ 2 = 10 ^ 6 * (ρ : ℝ) ^ 2 by ring]
      have h1 : R_star ^ 2 + R_star + 13 * (ρ : ℝ) ≤ (10 ^ 6 + 1013) * (ρ : ℝ) ^ 2 := by
        nlinarith only [hR2, hR_le_1000ρ, hρ_ge1]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * t / 2 by positivity)
      linarith only [h2, htρ2_tiny,
        show 3 * t / 2 * ((10 ^ 6 + 1013) * (ρ : ℝ) ^ 2) = (3 * (10 ^ 6 + 1013) / 2 : ℝ) * (t * (ρ : ℝ) ^ 2) by ring])
    (by
      have h1 : (Real.exp t - 1) * (ρ : ℝ) * R_star ≤ (11 / 10 : ℝ) * t * (ρ : ℝ) * (1000 * (ρ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hθ'_le hρ_pos.le) hR_le_1000ρ (by dsimp only [R_star]; positivity) (by positivity)
      nlinarith only [h1, htρ2_tiny])
    (by
      have h1 : 1 + Real.sqrt (ρ : ℝ) ≤ 2 * (ρ : ℝ) := by linarith only [hsrρ1, hρ_ge1]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hθ'_le hρ_pos.le) h1 (by positivity) (by positivity)
      nlinarith only [h2, htρ2_tiny])
    (by dsimp only [τ_tail]; positivity)
    (by
      have h1 := mul_le_mul_of_nonneg_right (hs_le_ks5 4 (by norm_num)) (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
      linarith only [h1, hks5τ, hn90_le])
    (by
      have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 3 ≤ 5 by norm_num)]) hk_pos.le
      have h1 : 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail ≤ 120 * (n : ℝ) ^ (-(90 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        nlinarith only [this, hks5τ]
      have hrhs_ge : (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (n' : ℝ))) ≥ (n : ℝ) ^ (-(2 : ℝ)) := by
        have hts1 : (1 : ℝ) ≤ t * (s_max : ℝ) := by linarith only [htsmax_lo, hlogn]
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
        have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
        have hrew : (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (n' : ℝ)))
            = ((t * (s_max : ℝ)) * (s_max : ℝ)) / (200 * (n' : ℝ)) := by ring
        rw [hrew, ge_iff_le, le_div_iff₀ (by positivity)]
        have h200 : 200 * (n' : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
          have h1' : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ)) := by
            conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hinv : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 10000 := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_one, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hnR
          nlinarith only [hn'_le, h1', hinv, hrpow_pos (-(2 : ℝ))]
        nlinarith only [hts1, hs1, h200]
      have hn90_n2 : 120 * (n : ℝ) ^ (-(90 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(90 : ℝ)) = (n : ℝ) ^ (-(88 : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h88 : (n : ℝ) ^ (-(88 : ℝ)) ≤ 1 / 120 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (hrpow_mono _ _ (by norm_num))))
        nlinarith only [hsp, h88, hrpow_pos (-(2 : ℝ))]
      linarith only [h1, hrhs_ge, hn90_n2])
    (by
      have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 4 ≤ 5 by norm_num)]) hk_pos.le
      have h1 : 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ 1600 * (n : ℝ) ^ (-(90 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        nlinarith only [this, hks5τ]
      have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
      linarith only [h1, hn90_le, hsR])
    (by linarith only [hks5τ, hn90_le])
    htail_glob hδ0 hδ_le hδ_quartic
    (by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (Real.exp t - 1) * (s_max : ℝ) :=
        le_trans htsmax_lo (mul_le_mul_of_nonneg_right hθ'_ge hsmax_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hρ_pos.le
      have h3 : (1 / 4 : ℝ) * Real.log (n : ℝ) * (ρ : ℝ) ≥ 2 * (10 : ℝ) ^ 10 * (ρ : ℝ) := by
        nlinarith only [hlogn, hρ_pos]
      nlinarith only [h2, h3, hρ_ge1])
    (by
      have hlog_le : Real.log (3 * Real.sqrt (s_max : ℝ)) ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        have hsq : Real.sqrt (s_max : ℝ) ≤ (s_max : ℝ) / 10 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
          nlinarith only [hsR]
        linarith only [hsq, hsmax_le_n]
      have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (Real.exp t - 1) * (s_max : ℝ) :=
        le_trans htsmax_lo (mul_le_mul_of_nonneg_right hθ'_ge hsmax_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
      have hρ_40k : (40000 : ℝ) ≤ (ρ : ℝ) := by linarith only [hρ_ge_4log, hlogn]
      have h3 : 10000 * Real.log (n : ℝ) ≤ (ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)) := by
        nlinarith only [h2, hρ_40k, hlogn_pos]
      linarith only [hlog_le, h3, hlogn_pos,
        show 0.015 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4)
            = (15 / 4000 : ℝ) * ((ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ))) by ring])
    (by
      have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (Real.exp t - 1) * (s_max : ℝ) :=
        le_trans htsmax_lo (mul_le_mul_of_nonneg_right hθ'_ge hsmax_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
      nlinarith only [h2, hρ_ge1, hlogn])
  dsimp only at hdp
  refine le_trans hdp (Real.exp_le_exp.mpr ?_)
  -- Bound EVERY error term in the RHS of `engine1_doob_dp_bound`!
  set η_bulk : ℝ := (2 * t_cap + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2
  have hn'm1_ge : (n : ℝ) / 3 ≤ (n' : ℝ) - 1 := by
    have hnat : n ≤ 2 * (n / 2) + 1 := by omega
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hR, hnR]
  have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by linarith only [hn'm1_ge, hn_pos]
  have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
  have hlogk1_le : 1 + Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      push_cast; linarith only [this, hn_ge1]
    have h1 := Real.log_le_log (by positivity) hk1_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hlog2, hlogn]
  have hlogk1_pos : 0 < 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    linarith only [hnn]
  -- Useful decay factor: `(n : ℝ) ^ (-(13 / 200 : ℝ)) ≤ (1 / 10^15) * (n : ℝ) ^ (-(1 / 20 : ℝ))`!
  have hdecay_13 : (n : ℝ) ^ (-(13 / 200 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(3 / 200 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : (n : ℝ) ^ (-(3 / 200 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hp3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
      have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [hp3, hrw, hrpow_mono (3 / 1000 : ℝ) (3 / 200 : ℝ) (by norm_num),
        show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
    nlinarith only [hsp, h3, hrpow_pos (-(1 / 20 : ℝ))]
  -- Bound `t * √(s_max * ρ) ≤ 650 * n^{-13/200}`!
  have ht_sr_sρ : t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) ≤ 650 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have hsq : (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ))) ^ 2 ≤ (650 * (n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
        show ((n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 = (n : ℝ) ^ (-(13 / 100 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
      have h1 : t ^ 2 * ((s_max : ℝ) * (ρ : ℝ))
          ≤ 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) + 5 * (t * (s_max : ℝ)) * (t * Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hρ_le_sum (show 0 ≤ t ^ 2 * (s_max : ℝ) by positivity)
        linarith only [this, show t ^ 2 * (s_max : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 5 * Real.log (n : ℝ))
            = 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) + 5 * (t * (s_max : ℝ)) * (t * Real.log (n : ℝ)) by ring]
      have hA : 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) ≤ 400000 * (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
        have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
        have hsdiv : (s_max : ℝ) / (n : ℝ) ≤ 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [show 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
              = 27 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
          exact hsmax_le_n23
        have hmul := mul_le_mul (show 301 * (t * (s_max : ℝ)) ^ 2 ≤ 301 * 49 * (Real.log (n : ℝ)) ^ 2 by linarith only [hts2])
          hsdiv (by positivity) (by positivity)
        have hcan : 301 * 49 * (Real.log (n : ℝ)) ^ 2 * (27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            = 301 * 49 * 27 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']
        have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 1000 - 1 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
          exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
        linarith only [hmul, hcan, hprod, hrpow_pos (-(13 / 100 : ℝ))]
      have hB : 5 * (t * (s_max : ℝ)) * (t * Real.log (n : ℝ)) ≤ 210 * (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
        have h1' : 5 * (t * (s_max : ℝ)) * (t * Real.log (n : ℝ)) ≤ 5 * (7 * Real.log (n : ℝ)) * (6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ)) :=
          mul_le_mul (by linarith only [htsmax_hi]) (mul_le_mul_of_nonneg_right ht_hi hlogn_pos.le) (by positivity) (by positivity)
        have hrew : 5 * (7 * Real.log (n : ℝ)) * (6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ))
            = 210 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ))) := by ring
        have hprod : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_right hlog2_rpow (hrpow_pos (-(14 / 100 : ℝ))).le
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
        linarith only [h1', hrew, hprod]
      have hpos13 := hrpow_pos (-(13 / 100 : ℝ))
      linarith only [h1, hA, hB, hpos13]
    nlinarith only [hsq, show 0 ≤ t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) by positivity, hrpow_pos (-(13 / 200 : ℝ))]
  -- Bound `t * ρ ≤ t * √(s_max * ρ)` (since `ρ ≤ s_max`!)
  have hρ_le_smax : (ρ : ℝ) ≤ (s_max : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have := (le_div_iff₀ hρ_pos).mp (le_trans h1 hsmax_div_ρ)
    linarith only [this]
  have htρ_le : t * (ρ : ℝ) ≤ 650 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have h1 : (ρ : ℝ) ≤ Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) := by
      rw [Real.le_sqrt hρ_pos.le (by positivity)]; nlinarith only [hρ_le_smax, hρ_pos]
    linarith only [mul_le_mul_of_nonneg_left h1 ht0.le, ht_sr_sρ]
  -- Bound `t * √s_max * (1 + log(k+1)) ≤ 20 * n^{-13/200}`!
  have ht_sr_s : t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ≤ 20 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have hsq : (t * Real.sqrt (s_max : ℝ)) ^ 2 ≤ 42 * Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hsmax_pos.le]
      have h1 : t ^ 2 * (s_max : ℝ) = t * (t * (s_max : ℝ)) := by ring
      rw [h1]
      have h2 := mul_le_mul ht_hi htsmax_hi (by positivity) (by positivity)
      linarith only [h2]
    have hsq2 : (t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))) ^ 2
        ≤ 168 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      rw [mul_pow]
      have hl2 : (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hlogk1_pos.le hlogk1_le 2; linarith only [this]
      have hmul := mul_le_mul hsq hl2 (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hlog3 : (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
      have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
        have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have ha := mul_le_mul_of_nonneg_right hl3 (hrpow_pos (-(14 / 100 : ℝ))).le
      have hsp : (n : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(137 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
    have hsq_fin : (t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))) ^ 2
        ≤ (20 * (n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 := by
      conv_rhs =>
        rw [mul_pow,
          show ((n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 = (n : ℝ) ^ (-(13 / 100 : ℝ)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
      linarith only [hsq2, hlog3, hrpow_pos (-(13 / 100 : ℝ))]
    nlinarith only [hsq_fin, show 0 ≤ t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) by positivity, hrpow_pos (-(13 / 200 : ℝ))]
  -- Bound the `s_max / (n' - 1)` bracket terms!
  have hterm_bracket :
      ((s_max : ℝ) / ((n' : ℝ) - 1)) * (
          200001 * t ^ 2 * (n' : ℝ)
          + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
          + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
        ≤ (1 / 200 : ℝ) * h_def + (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hn'_div : (n' : ℝ) / ((n' : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hn'm1_pos]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'm1_ge, hnR]
    have hs_div_n' : (s_max : ℝ) / ((n' : ℝ) - 1) ≤ 81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
      have h1 : (s_max : ℝ) / ((n' : ℝ) - 1) ≤ (s_max : ℝ) / ((n : ℝ) / 3) :=
        div_le_div_of_nonneg_left hsmax_pos.le (by positivity) hn'm1_ge
      have h2 : (s_max : ℝ) / ((n : ℝ) / 3) = 3 * ((s_max : ℝ) / (n : ℝ)) := by ring
      have h3 : (s_max : ℝ) / (n : ℝ) ≤ 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [show 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
            = 27 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
        exact hsmax_le_n23
      linarith only [h1, h2, h3,
        show 3 * (27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) = 81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) by ring]
    -- Piece 1: `200001 * t^2 * s_max * (n' / (n' - 1)) ≤ 10^{-10} * n^{-1/20}`
    have hp1 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ)) ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ))
          = 200001 * (t * (t * (s_max : ℝ))) * ((n' : ℝ) / ((n' : ℝ) - 1)) := by ring
      rw [hrew]
      have h1 : t * (t * (s_max : ℝ)) ≤ 42 * Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
        have := mul_le_mul ht_hi htsmax_hi (by positivity) (by positivity); linarith only [this]
      have h2 : Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(14 / 100 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      have h3 := mul_le_mul (show 200001 * (t * (t * (s_max : ℝ))) ≤ 200001 * 42 * (n : ℝ) ^ (-(13 / 200 : ℝ)) by linarith only [h1, h2])
        hn'_div (by positivity) (by positivity)
      linarith only [h3, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    -- Piece 2: `175000 * t^3 * (1 + 13 ρ) * s_max^2 * (n' / (n' - 1)) ≤ (1 / 256) * n^{-1/20}`
    have hp2 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
          = 175000 * (t * (s_max : ℝ)) ^ 2 * (t * (1 + 13 * (ρ : ℝ))) * ((n' : ℝ) / ((n' : ℝ) - 1)) := by ring
      rw [hrew]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have ht1ρ : t * (1 + 13 * (ρ : ℝ)) ≤ 14 * (t * (ρ : ℝ)) := by nlinarith only [ht0, hρ_ge1]
      have hprod : (Real.log (n : ℝ)) ^ 2 * (t * (ρ : ℝ)) ≤ 650 * (n : ℝ) ^ (-(6 / 100 : ℝ)) := by
        have h1 := mul_le_mul hlog2_rpow htρ_le (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(64 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hle := hrpow_mono (-(64 / 1000 : ℝ)) (-(6 / 100 : ℝ)) (by norm_num)
        linarith only [h1, hsp, hle,
          show (n : ℝ) ^ (1 / 1000 : ℝ) * (650 * (n : ℝ) ^ (-(13 / 200 : ℝ)))
              = 650 * ((n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ))) by ring]
      have h6_20 : (n : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(1 / 100 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h100 : (n : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1 / 100 : ℝ) (by norm_num),
            show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
        nlinarith only [hsp, h100, hrpow_pos (-(1 / 20 : ℝ))]
      have hm1 : 175000 * (t * (s_max : ℝ)) ^ 2 * (t * (1 + 13 * (ρ : ℝ)))
          ≤ 175000 * 49 * 14 * 650 * (n : ℝ) ^ (-(6 / 100 : ℝ)) := by
        have ha := mul_le_mul (show 175000 * (t * (s_max : ℝ)) ^ 2 ≤ 175000 * 49 * (Real.log (n : ℝ)) ^ 2 by linarith only [hts2])
          ht1ρ (by positivity) (by positivity)
        linarith only [ha, hprod]
      have hm2 := mul_le_mul hm1 hn'_div (by positivity) (by positivity)
      linarith only [hm2, h6_20, hrpow_pos (-(1 / 20 : ℝ))]
    -- Pieces 3 & 4: `(s_max / (n' - 1)) * (12 t + 800004 t^2 s_max^2) * (1 + log(k+1)) ≤ (1 / 256) * n^{-1/20}`
    have hp34 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hts_ge1 : (1 : ℝ) ≤ t * (s_max : ℝ) := by linarith only [htsmax_lo, hlogn]
      have h1 : 12 * t + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 ≤ 800020 * (t * (s_max : ℝ)) ^ 2 := by
        nlinarith only [hts_ge1, ht1]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have hmul := mul_le_mul hs_div_n'
        (mul_le_mul (le_trans h1 (show 800020 * (t * (s_max : ℝ)) ^ 2 ≤ 800020 * (49 * (Real.log (n : ℝ)) ^ 2) by linarith only [hts2]))
          hlogk1_le hlogk1_pos.le (by positivity))
        (by positivity) (by positivity)
      have hcan : (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) * (800020 * (49 * (Real.log (n : ℝ)) ^ 2) * (2 * Real.log (n : ℝ)))
          = 81 * 800020 * 49 * 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
        field_simp [hlogn_pos.ne']
      have hprod : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right hlog2_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 1000 - 1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      have hrew_l : 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ)) + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          = (12 * t + 800004 * t ^ 2 * (s_max : ℝ) ^ 2) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew_l]; linarith only [hmul, hcan, hprod, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    -- Piece 5: `(s_max / (n' - 1)) * 1200 * η_bulk^2 * t^2 * s_max^3 * (1 + log(k+1)) ≤ (1 / 256) * n^{-1/20}`
    have hp5 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hη_sq : η_bulk ^ 2 ≤ 3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2
          + 3 * (600 * t * (1 + 13 * (ρ : ℝ))) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2 := by
        dsimp only [η_bulk]
        nlinarith only [sq_nonneg ((2 * t_cap + 1) / (s_max : ℝ) - 600 * t * (1 + 13 * (ρ : ℝ))),
          sq_nonneg (600 * t * (1 + 13 * (ρ : ℝ)) - 200 / (s_max : ℝ) ^ 2),
          sq_nonneg ((2 * t_cap + 1) / (s_max : ℝ) - 200 / (s_max : ℝ) ^ 2)]
      -- Since `2 * t_cap + 1 ≤ 4 * √s_max` and `200 / s_max^2 ≤ 1 / √s_max`, terms 1 & 3 give `≤ 51 / s_max`!
      have htcap_le_2sr : 2 * t_cap + 1 ≤ 4 * Real.sqrt (s_max : ℝ) := by
        have h1 : t_cap ≤ 2 * Real.sqrt (s_max : ℝ) - 1 / 2 := by
          have hs100 : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
          have hsq : Real.sqrt (s_max : ℝ) ≥ 100 := by rw [ge_iff_le, Real.le_sqrt (by norm_num) hsmax_pos.le]; linarith only [hs100]
          have ht2 : t_cap ^ 2 ≤ 2 * (s_max : ℝ) := le_trans htcap_sq (by linarith only [hs_max_lo])
          have hrt : t_cap ≤ (3 / 2 : ℝ) * Real.sqrt (s_max : ℝ) := by
            have hsq2 : t_cap ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (s_max : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hsmax_pos.le]; linarith only [ht2, hsmax_pos]
            nlinarith only [hsq2, htcap_nn, Real.sqrt_nonneg (s_max : ℝ)]
          linarith only [hrt, hsq]
        linarith only [h1]
      have hη13 : 3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2 ≤ 51 / (s_max : ℝ) := by
        have ha : ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 ≤ 16 / (s_max : ℝ) := by
          rw [div_pow]
          have h1 := pow_le_pow_left₀ (by positivity) htcap_le_2sr 2
          rw [mul_pow, Real.sq_sqrt hsmax_pos.le] at h1
          rw [div_le_div_iff₀ (sq_pos_of_pos hsmax_pos) hsmax_pos]; nlinarith only [h1, hsmax_pos]
        have hb : (200 / (s_max : ℝ) ^ 2) ^ 2 ≤ 1 / (s_max : ℝ) := by
          rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hsmax_pos 4) hsmax_pos]
          have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
          have hs2 : (100000 : ℝ) ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hsR]
          have hs3 : (40000 : ℝ) ≤ (s_max : ℝ) ^ 3 := by nlinarith only [hsR, hs2]
          nlinarith only [hs3, hsmax_pos]
        linarith only [ha, hb, show 3 * (16 / (s_max : ℝ)) + 3 * (1 / (s_max : ℝ)) = 51 / (s_max : ℝ) by ring]
      -- And `η_bulk^2 * s_max^2 ≤ 51 * s_max + 3 * (8400 * t * ρ * s_max)^2`!
      -- Even cleaner: multiply `η_bulk^2` by `(s_max / (n' - 1)) * 1200 * (t * s_max)^2 * s_max * (1 + log(k+1))`!
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          = 1200 * (η_bulk ^ 2 * (s_max : ℝ)) * ((s_max : ℝ) / ((n' : ℝ) - 1)) * (t * (s_max : ℝ)) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have hη_smax : η_bulk ^ 2 * (s_max : ℝ) ≤ 51 + 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) := by
        have h1 : 3 * (600 * t * (1 + 13 * (ρ : ℝ))) ^ 2 * (s_max : ℝ)
            ≤ 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) := by
          have ha : 600 * t * (1 + 13 * (ρ : ℝ)) ≤ 8400 * (t * (ρ : ℝ)) := by nlinarith only [ht0, hρ_ge1]
          have hb := pow_le_pow_left₀ (by positivity) ha 2
          have hc := mul_le_mul_of_nonneg_right hb hsmax_pos.le
          have hrew2 : (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ)
              = (8400 * (t * (ρ : ℝ))) ^ 2 * (s_max : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith only [hc, hrew2]
        have h2 : (3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2) * (s_max : ℝ) ≤ 51 := by
          have := mul_le_mul_of_nonneg_right hη13 hsmax_pos.le
          rwa [div_mul_cancel₀ _ hsmax_pos.ne'] at this
        have h3 := mul_le_mul_of_nonneg_right hη_sq hsmax_pos.le
        linarith only [h1, h2, h3]
      -- Note `3 * (8400 * t * √(s_max * ρ))^2 * ρ = 3 * 8400^2 * (t * ρ)^2 * s_max`!
      -- Even simpler: `(t * ρ)^2 * s_max = (t * ρ^2) * (t * s_max) ≤ (1 / 10^13) * (7 * log n) ≤ 1`!!
      have hη_smax_clean : η_bulk ^ 2 * (s_max : ℝ) ≤ 52 * Real.log (n : ℝ) := by
        have h1 : 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) ≤ Real.log (n : ℝ) := by
          have hrew2 : 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ)
              = 3 * 8400 ^ 2 * ((t * (ρ : ℝ) ^ 2) * (t * (s_max : ℝ))) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hrew2]
          have hmul := mul_le_mul htρ2_tiny htsmax_hi (by positivity) (by positivity)
          linarith only [hmul, hlogn_pos]
        linarith only [hη_smax, h1, hlogn]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have hm1 := mul_le_mul (show 1200 * (η_bulk ^ 2 * (s_max : ℝ)) ≤ 1200 * 52 * Real.log (n : ℝ) by linarith only [hη_smax_clean])
        hs_div_n' (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hts2 (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hlogk1_le hlogk1_pos.le (by positivity)
      have hcan : 1200 * 52 * Real.log (n : ℝ) * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            * (49 * (Real.log (n : ℝ)) ^ 2) * (2 * Real.log (n : ℝ))
          = 1200 * 52 * 81 * 49 * 2 * ((Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
        field_simp [hlogn_pos.ne']
      have hprod : (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
          have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
          have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h1, h2]
        have ha := mul_le_mul_of_nonneg_right hl3 (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (3 / 1000 - 1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      linarith only [hm3, hcan, hprod, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    -- Piece 6: `(s_max / (n' - 1)) * 46080 * t^2 * s_max^2 * h_def ≤ (1 / 200) * h_def`
    have hp6 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) ≤ (1 / 200 : ℝ) * h_def := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
          = (46080 * ((s_max : ℝ) / ((n' : ℝ) - 1)) * (t * (s_max : ℝ)) ^ 2) * h_def := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have h1 := mul_le_mul (show 46080 * ((s_max : ℝ) / ((n' : ℝ) - 1)) ≤ 46080 * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) by linarith only [hs_div_n'])
        hts2 (by positivity) (by positivity)
      have hcan : 46080 * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) * (49 * (Real.log (n : ℝ)) ^ 2)
          = 46080 * 81 * 49 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']
      have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        conv_rhs at ha => rw [hsp, Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine le_trans ha (one_div_le_one_div_of_le (by positivity) ?_)
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1 / 3 - 1 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      linarith only [h1, hcan, hprod]
    linarith only [hp1, hp2, hp34, hp5, hp6, hrpow_pos (-(1 / 20 : ℝ)),
      show ((s_max : ℝ) / ((n' : ℝ) - 1)) * (
            200001 * t ^ 2 * (n' : ℝ)
            + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
            + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
        = ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
              + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) by ring]
  -- Bound `k_top * deltaCTopVal ≤ (1 / 200) * h_def`!
  have hterm_ktop : (k_top : ℝ) * deltaCTopVal k s_max ρ t τ_tail ≤ (1 / 200 : ℝ) * h_def := by
    have hΔ_le : deltaCTopVal k s_max ρ t τ_tail ≤ (1 / 400 : ℝ) * (s_max : ℝ) := by
      unfold deltaCTopVal
      have hlog_le : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (s_max : ℝ)) + 3 ≤ (1 / 1000 : ℝ) * (s_max : ℝ) := by
        have h1 : Real.log (2 * Real.pi * (s_max : ℝ)) ≤ 2 * Real.sqrt (s_max : ℝ) + 5 := by
          have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (s_max : ℝ) by positivity)
          have h3 : Real.log (2 * Real.pi * (s_max : ℝ)) = Real.log (2 * Real.pi) + 2 * Real.log (Real.sqrt (s_max : ℝ)) := by
            rw [Real.log_mul (by positivity) hsmax_pos.ne']
            congr 1
            conv_lhs => rw [← Real.sq_sqrt hsmax_pos.le]
            rw [Real.log_pow]; push_cast; ring
          have h2pi : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          linarith only [h2, h3, h2pi, hpi4]
        have hs12 : (10 : ℝ) ^ 12 ≤ (s_max : ℝ) := by
          have hsq := pow_le_pow_left₀ (by positivity) hn001 2
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num), hsmax_ge_rpow,
            show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
        have hsq : Real.sqrt (s_max : ℝ) ≤ (s_max : ℝ) / 2000 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hs12]
        linarith only [h1, hsq, hs12]
      have h2t : 2 * t * (s_max : ℝ) ≤ (1 / 1000 : ℝ) * (s_max : ℝ) := by nlinarith only [ht1, hsmax_pos]
      have h600 : 600 * (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have h1 : (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 * t * (t * (ρ : ℝ) ^ 2) := by
          have := pow_le_pow_left₀ (by linarith only [hθ'_ge, ht0]) hθ'_le 2
          nlinarith only [this, sq_nonneg (ρ : ℝ)]
        have h2 : 600 * ((11 / 10 : ℝ) ^ 2 * t * (t * (ρ : ℝ) ^ 2)) ≤ 1 / 10000 := by
          nlinarith only [ht1, ht0, htρ2_tiny]
        nlinarith only [h1, h2, hsmax_pos]
      have h3M : 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have h1 : (ρ : ℝ) * (1 + (ρ : ℝ)) ≤ 2 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge1]
        have h2 : t ^ 3 * (2 * (ρ : ℝ) ^ 2) = 2 * t ^ 2 * (t * (ρ : ℝ) ^ 2) := by ring
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3000000 * t ^ 3 by positivity)
        have h4 : 3000000 * t ^ 3 * (2 * (ρ : ℝ) ^ 2) ≤ 1 / 10000 := by
          nlinarith only [h2, ht1, ht0, htρ2_tiny]
        rw [mul_assoc (3000000 * t ^ 3)]
        exact mul_le_mul_of_nonneg_right (le_trans h3 h4) hsmax_pos.le
      have h4τ : 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 2 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
          have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
          exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 2 ≤ 5 by norm_num)]) hk_pos.le
        have h1 := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
        linarith only [h1, hks5τ, hn90_le, hsR]
      linarith only [hlog_le, h2t, h600, h3M, h4τ]
    have hmul := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg k_top)
    linarith only [hmul, hktop_le]
  -- Bound the tail term `2 * 10^8 * k * √s_max * (k * (s_max^5 + 1) * τ_tail + exp1 + exp2) ≤ (1 / 32) * n^{-1/20}`!
  have hterm_tail :
      2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ)
        * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
          + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)))
        ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hexp1 : Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have harg : 90 * Real.log (n : ℝ) ≤ (1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2 := by
        dsimp only [δ_glob]
        rcases le_total (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) with hle | hle
        · rw [min_eq_left hle]
          have hsq : (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ^ 2 = 1 / (76800 * (ρ : ℝ)) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hsq]
          have hrew : (1 / 800000 : ℝ) * ((s_max : ℝ) / 20) * (1 / (76800 * (ρ : ℝ)))
              = ((s_max : ℝ) / (ρ : ℝ)) / (12288 * (10 : ℝ) ^ 8) := by ring
          rw [hrew, le_div_iff₀ (by positivity)]
          have hsp : (n : ℝ) ^ (11 / 100 : ℝ) = (n : ℝ) ^ (109 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hbig : (90 * 12288 * (10 : ℝ) ^ 8 : ℝ) ≤ (n : ℝ) ^ (109 / 1000 : ℝ) := by
            have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (109 / 1000 : ℝ) (by norm_num),
              show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
          nlinarith only [hsmax_div_ρ, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
        · rw [min_eq_right hle]
          have hsq : ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) ^ 2 = 1 / Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
            have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
            rw [h12, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
          rw [hsq]
          have hrew : (1 / 800000 : ℝ) * ((s_max : ℝ) / 20) * (1 / Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)))
              = Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) / (16 * (10 : ℝ) ^ 6 * Real.sqrt 1000) := by
            have h1 : Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)) = Real.sqrt 1000 * (Real.sqrt (ρ : ℝ) * Real.sqrt (s_max : ℝ)) := by
              rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hρ_pos.le]
            have h2 : Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) = Real.sqrt (s_max : ℝ) / Real.sqrt (ρ : ℝ) :=
              Real.sqrt_div hsmax_pos.le (ρ : ℝ)
            have h3 : (s_max : ℝ) = Real.sqrt (s_max : ℝ) * Real.sqrt (s_max : ℝ) := (Real.mul_self_sqrt hsmax_pos.le).symm
            rw [h1, h2]
            field_simp [(Real.sqrt_pos.mpr hρ_pos).ne', (Real.sqrt_pos.mpr hsmax_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1000)).ne']
            linarith only [h3, show (s_max : ℝ) = Real.sqrt (s_max : ℝ) ^ 2 by rw [Real.sq_sqrt hsmax_pos.le]]
          rw [hrew, le_div_iff₀ (by positivity)]
          have hsr_ge : (n : ℝ) ^ (11 / 200 : ℝ) ≤ Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            have h2 : ((n : ℝ) ^ (11 / 200 : ℝ)) ^ 2 = (n : ℝ) ^ (11 / 100 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            rw [h2]; exact hsmax_div_ρ
          have hsr1000 : Real.sqrt 1000 ≤ 32 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hsp : (n : ℝ) ^ (11 / 200 : ℝ) = (n : ℝ) ^ (54 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hbig : (90 * 16 * (10 : ℝ) ^ 6 * 32 : ℝ) ≤ (n : ℝ) ^ (54 / 1000 : ℝ) := by
            have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (54 / 1000 : ℝ) (by norm_num),
              show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
          have hmul := mul_le_mul_of_nonneg_left hsr1000 (show 0 ≤ 90 * Real.log (n : ℝ) * (16 * (10 : ℝ) ^ 6) by positivity)
          nlinarith only [hmul, hsr_ge, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
      linarith only [harg]
    have hexp2 : Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have harg : 90 * Real.log (n : ℝ) ≤ (1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20) := by
        have hrew : (1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)
            = ((s_max : ℝ) / (ρ : ℝ)) / (8 * (10 : ℝ) ^ 11) := by ring
        rw [hrew, le_div_iff₀ (by positivity)]
        have hsp : (n : ℝ) ^ (11 / 100 : ℝ) = (n : ℝ) ^ (109 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hbig : (90 * 8 * (10 : ℝ) ^ 11 : ℝ) ≤ (n : ℝ) ^ (109 / 1000 : ℝ) := by
          have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (109 / 1000 : ℝ) (by norm_num),
            show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
        nlinarith only [hsmax_div_ρ, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
      linarith only [harg]
    have hksr : (k : ℝ) * Real.sqrt (s_max : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hsr_n : Real.sqrt (s_max : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith only [hsmax_le_n, hn_ge1]
      have h1 := mul_le_mul hk_n hsr_n (Real.sqrt_nonneg _) hn_pos.le
      rw [Real.rpow_two]; linarith only [h1]
    have h1 := mul_le_mul (show 2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ) ≤ 2 * 10 ^ 8 * (n : ℝ) ^ (2 : ℝ) by linarith only [hksr])
      (show (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)) ≤ 6 * (n : ℝ) ^ (-(90 : ℝ)) by linarith only [hks5τ, hexp1, hexp2])
      (by positivity) (by positivity)
    have hsp : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(90 : ℝ)) = (n : ℝ) ^ (-(88 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h88 : (n : ℝ) ^ (-(88 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp2 : (n : ℝ) ^ (-(88 : ℝ)) = (n : ℝ) ^ (-(1759 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(1759 / 20 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1759 / 20 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      nlinarith only [hsp2, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith only [h1, hsp, h88, hrpow_pos (-(1 / 20 : ℝ)),
      show 2 * 10 ^ 8 * (n : ℝ) ^ (2 : ℝ) * (6 * (n : ℝ) ^ (-(90 : ℝ))) = 12 * 10 ^ 8 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(90 : ℝ))) by ring]
  -- Bound `610000 * t^2 * s_max * ρ`!
  have hterm_610k : 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hrew : 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ) = 610000 * (t * (s_max : ℝ)) * (t * (ρ : ℝ)) := by ring
    rw [hrew]
    have h1 := mul_le_mul (show 610000 * (t * (s_max : ℝ)) ≤ 610000 * 7 * Real.log (n : ℝ) by linarith only [htsmax_hi])
      htρ_le (by positivity) (by positivity)
    have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(13 / 200 : ℝ))).le
      have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(14 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(14 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (14 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      rw [hsp] at ha; nlinarith only [ha, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith only [h1, hprod, hrpow_pos (-(1 / 20 : ℝ)),
      show 610000 * 7 * Real.log (n : ℝ) * (650 * (n : ℝ) ^ (-(13 / 200 : ℝ)))
          = 610000 * 7 * 650 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ))) by ring]
  -- Combine ALL terms!
  linarith only [hterm_bracket, hterm_ktop, hterm_610k, ht_sr_s, ht_sr_sρ, htρ_le, hterm_tail, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]

/-! ### Part 4: Unconditional Engine 1 Region I Asymptotic Closure (`R_I ≤ 1 + 1 / log n`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional Engine 1 Region-I Asymptotic Closure (`R_I ≤ 1 + 1 / log n`):**
Uniformly across the typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `ε ∈ (0, 2)` and EVERY `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`, setting
`ρ_D := engine1Cutoff n ⌊s + t_cap⌋₊`, the Region I second-moment contribution of
`tameColorings n (K + 1) t_cap L2_cap` satisfies `R_I ≤ 1 + 1 / log n`! -/
theorem engine1_regionI_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)))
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
        let s : ℝ := (n : ℝ) / (k : ℝ)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        let ρ_D : ℕ := engine1Cutoff n (Nat.floor (s + t_cap))
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionI ρ_D)
          ≤ 1 + 1 / Real.log (n : ℝ) := by
  have hmain := engine1_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hlog2_rpow] with n hth hlogn hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M s t_cap L2_cap ρ_D
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_lo, hpM_hi, hk_lo, hk_hi, hqs_close, _, htcap_s, hEpos, _, _⟩ := hspec
  set N := n.choose 2
  set s_max := Nat.floor (s + t_cap)
  set A := tameColorings n k t_cap L2_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h1, hpM_pos, hpM_sm]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hk_le_n)
  have htcap_sq : t_cap ^ 2 ≤ 2 * s := by
    have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogk_ge, hlogn])) hqM_pos.le)
    rw [ht2, div_le_iff₀ hqM_pos]
    nlinarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn, hε2]
  have htcap_ge1 : 1 ≤ t_cap := by
    have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogk_ge, hlogn])) hqM_pos.le)
    have hq_sm : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
    have hsq1 : 1 ≤ t_cap ^ 2 := by rw [ht2, one_le_div hqM_pos]; nlinarith only [hlogk_ge, hlogn, hε0, hq_sm]
    nlinarith only [hsq1, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
  have hs_max_lo : s ≤ (s_max : ℝ) := by
    have hfl : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith [Nat.lt_floor_add_one (s + t_cap)]
    linarith only [hfl, htcap_ge1]
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := lt_of_lt_of_le hs_pos hs_max_lo
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have htcap_s' : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := htcap_s
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s'
    nlinarith only [h1, hlog3, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by
    have hfl : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    linarith only [hfl, ht_s10]
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  -- Profile invariance and `F₁ + F₂ ≤ N / 4`!
  have hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A) := by
    intro σ τ hcard
    simp only [A, tameColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> (intro ⟨h1, h2⟩; refine ⟨fun c => ?_, ?_⟩)
    · rw [← hcard c]; exact h1 c
    · simpa only [← hcard] using h2
    · rw [hcard c]; exact h1 c
    · simpa only [hcard] using h2
  have hF_le : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
    intro σ hσ; rw [card_monoEdges σ]; push_cast
    have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
        exact_mod_cast Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2])
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
  have hF_N16 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 16 := by
    intro σ hσ
    have hs_n : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
      have h1 : (s_max : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        nlinarith only [hs_max_le_n23, h10, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ),
          show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (10 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
      have hsp : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h32 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [h1, hsp, h32, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
    nlinarith only [hF_le σ hσ, hs_n, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ N := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by
      push_cast; linarith only [hF_N16 σ hσ, hF_N16 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ N - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ N := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by
        push_cast; linarith only [hF_N16 σ hσ, hM_N16, hN_pos])
    omega
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionI ρ_D) hM_lt.le hprof_inv hF_sum hmA hEpos ?_
  intro σ hσ τ₀ hτ₀
  set b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  dsimp only
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  have hF1_N16 := hF_N16 σ hσ
  have hF2_N16 := hF_N16 τ₀ hτ₀
  have hF4_N : 4 * (F₁ + F₂) ≤ N := by
    exact_mod_cast (show ((4 * (F₁ + F₂) : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N16, hF2_N16, hN_pos])
  have hM2_N : 2 * M ≤ N := by
    exact_mod_cast (show ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hM_N16, hN_pos])
  set M0 : ℕ := N - F₁ - F₂ + 0 + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  -- Step 1: Global tangent envelope at `c₀ = 0`!
  have hperm_le :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionI ρ_D σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0) / (n.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ 0
            * ((∑ π : Equiv.Perm (Fin n),
                if isRegionI ρ_D σ (fun v => τ₀ (π v)) then Real.exp (θ * (overlapBadEdges σ (fun v => τ₀ (π v)) : ℝ)) else 0)
              / (n.factorial : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (Nat.cast_nonneg _)
    split_ifs with hreg
    · have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        refine Finset.sum_congr rfl fun j _ => congrArg (fun x : ℕ => x.choose 2) ?_
        refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
        · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
        · intro u _ v _ h; exact π.injective h
        · intro w hw; refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; simpa using hw
      have htan := gnm_pair_ratio_le_tangent_envelope (n := n) (m := M) σ (fun v => τ₀ (π v))
        (by rw [hFτ_eq]; omega) (by rw [hFτ_eq]; omega) 0
      dsimp only at htan
      rw [hFτ_eq] at htan
      dsimp only [N, F₁, M0, θ]
      simpa only [Nat.cast_zero, sub_zero, mul_comm _ (Real.log _)] using htan
    · simp only [mul_zero, le_rfl]
  -- Bounds on `θ`: `p_M ≤ θ ≤ 2 * p_M` (hence `q_M / 2 ≤ θ ≤ 2 * q_M`)!
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hnat : 3 * N ≤ 4 * M0 := by dsimp only [M0]; omega
    have hR : 3 * (N : ℝ) ≤ 4 * (M0 : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hM0_le : (M0 : ℝ) ≤ (N : ℝ) + 1 := by
    have hnat : M0 ≤ N + 1 := by dsimp only [M0]; omega
    exact_mod_cast hnat
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - M by dsimp only [M0]; omega)
  have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
    dsimp only [θ]
    have hrew : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [M0]; omega)]; field_simp [hM0_pos.ne']
    rw [hrew, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
  have hMM0_le : (M : ℝ) / (M0 : ℝ) ≤ (4 / 3 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hM0_ge
    linarith only [h1, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hMM0_ge : (1 / 2 : ℝ) * p_M ≤ (M : ℝ) / (M0 : ℝ) := by
    have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hM0_le2N : (M0 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hM0_le, hN_ge, h1n2]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hM0_pos hM0_le2N
    linarith only [h1, show (M : ℝ) / (2 * (N : ℝ)) = (1 / 2 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hθ_lo : (1 / 2 : ℝ) * p_M ≤ θ := by
    rw [hθ_eq]
    have h1 := log_one_sub_le (show (M : ℝ) / (M0 : ℝ) < 1 by linarith only [hMM0_le, hpM_sm])
    linarith only [h1, hMM0_ge]
  have hθ_hi : θ ≤ 2 * p_M := by
    rw [hθ_eq]
    have hMM0_nn : 0 ≤ (M : ℝ) / (M0 : ℝ) := by positivity
    have h1 := le_log_one_sub_quad hMM0_nn (by linarith only [hMM0_le, hpM_sm])
    nlinarith only [h1, hMM0_le, hMM0_nn, hpM_sm, hpM_pos]
  -- Step 2: Apply `engine1_dp_single` (Case I: `n' = n`, `h_def = 0`, `k_top = 0`)!
  have hσ_hi : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max := fun i =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).2])
  have hτ_hi : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ₀).2.1 j)).2])
  have hdef_0 : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ i).card : ℝ)) ≤ ((n - n : ℕ) : ℝ) := by
    rw [Nat.sub_self, Nat.cast_zero]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => max_eq_left ?_)
    have h1 : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    have h2 : s - t_cap ≤ ((colorClassFinset σ i).card : ℝ) := by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).1]
    linarith only [h1, h2]
  have hktop_0 : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max)).card : ℝ)
      * ((s_max : ℝ) / 2) ≤ ((n - n : ℕ) : ℝ) := by
    have hempty : (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _
      have h1 : (9 / 10 : ℝ) * s ≤ ((colorClassFinset σ i).card : ℝ) := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).1, ht_s10]
      have hR : (s_max : ℝ) ≤ 4 * ((colorClassFinset σ i).card : ℝ) := by linarith only [h1, hs_max_hi, hs_pos]
      have hnat : s_max ≤ 4 * (colorClassFinset σ i).card := by exact_mod_cast hR
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_self, Nat.cast_zero]
  have hdp := engine1_dp_single (n := n) (n' := n) (k := k) (s_max := s_max) (t := θ) (t_cap := t_cap)
    hn (Nat.div_le_self n 2) le_rfl hk94 hk_le_n hlogn hn001 hlog2_le hk_lo hk_hi
    (by linarith only [hθ_lo, hpM_lo]) (by linarith only [hθ_hi, hpM_hi, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))])
    (by
      have hq_101 : q_M ≤ (101 / 100 : ℝ) * p_M := by
        dsimp only [q_M]
        have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
        nlinarith only [h1, hpM_pos, hpM_sm]
      have h1 : (49 / 100 : ℝ) * q_M ≤ θ := by nlinarith only [hθ_lo, hq_101, hpM_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
        linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn]
      linarith only [h2, hqs_ge, hlogn_pos])
    (by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hθ_hi (show 2 * p_M ≤ 2 * q_M by linarith only [hqM_ge_p])) hs_pos.le
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn])
    hs_max_lo hs_max_hi (Real.sqrt_nonneg _) htcap_sq σ τ₀ hσ_hi hτ_hi hdef_0 hktop_0
  dsimp only at hdp
  rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hdp
  -- Step 3: Apply `hypergeom_poisson_mgf_cancellation_sharp` at `c₀ = 0`!
  have hcancel := hypergeom_poisson_mgf_cancellation_sharp (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := 0)
    (by exact_mod_cast (show 0 < N by exact_mod_cast hN_pos)) hF4_N hM2_N (Nat.zero_le _) (Nat.zero_le _) (by rw [Nat.cast_zero]; positivity)
  dsimp only at hcancel
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ 0 := by
    unfold hypergeomOverlapRatio
    have h1 : 0 < ((N - F₁ - F₂ + 0).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : 0 < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : 0 < ((N - F₁).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : 0 < ((N - F₂).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hcomb : hypergeomOverlapRatio N M F₁ F₂ 0
      * Real.exp ((Real.exp θ - 1) * ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      ≤ Real.exp (1 / (2 * Real.log (n : ℝ))) := by
    rw [← Real.exp_log hR_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [lam]; rw [div_le_iff₀ hN_pos]
      have h1 := mul_le_mul (hF_le σ hσ) (hF_le τ₀ hτ₀) (Nat.cast_nonneg _) (by positivity)
      nlinarith only [h1, hN_ge, sq_nonneg (s_max : ℝ)]
    have hF12_div : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hn_pos]
      nlinarith only [hF_le σ hσ, hF_le τ₀ hτ₀, hN_ge, hsmax_pos, hn_pos]
    have hM_div_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
      have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
      linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
    have herr1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
          * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      have hsum_div : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) + p_M := by
        have : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) + p_M := by dsimp only [p_M]; ring
        linarith only [this, hF12_div]
      have hpartA : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
            = 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
        rw [hrew]
        have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
          linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
        have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1000 / (Real.log (n : ℝ)) ^ 3 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_le_n23 3
          have h2 : (10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
            rw [div_pow, mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num,
              show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
          rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
          linarith only [h1, h2, show 1000 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 by ring]
        have hmul := mul_le_mul (show 1280 * (p_M * (s_max : ℝ)) ≤ 5120 * Real.log (n : ℝ) by linarith only [hps_le])
          hs3 (by positivity) (by positivity)
        have hcan : 5120 * Real.log (n : ℝ) * (1000 / (Real.log (n : ℝ)) ^ 3)
            = 5120000 / (Real.log (n : ℝ)) ^ 2 := by field_simp [hlogn_pos.ne']; ring
        have hdiv_le : 5120000 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]; nlinarith only [hlogn]
        linarith only [hmul, hcan, hdiv_le]
      have hpartB : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
            = 320 * (p_M * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) := by ring
        rw [hrew]
        have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
          linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
        have hps2 : (p_M * (s_max : ℝ)) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hps_le 2; linarith only [this]
        have hsdiv : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
              = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
          exact hs_max_le_n23
        have hmul := mul_le_mul (show 320 * (p_M * (s_max : ℝ)) ^ 2 ≤ 5120 * (Real.log (n : ℝ)) ^ 2 by linarith only [hps2])
          hsdiv (by positivity) (by positivity)
        have hcan : 5120 * (Real.log (n : ℝ)) ^ 2 * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            = 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']; ring
        have hsmall : 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hl2 := mul_le_mul_of_nonneg_right hlog2_le (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          have hinv : (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
            rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have h2 := pow_le_pow_left₀ (by positivity) hn001 2
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 - 1 / 1000 by norm_num),
              show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
          rw [hsp] at hl2
          linarith only [hl2, hinv,
            show 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (16 * Real.log (n : ℝ))
                = 819200 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
        linarith only [hmul, hcan, hsmall]
      have hcomb_e1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
          ≤ 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M) := by
        have h1 := mul_le_mul (show 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 80 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have h2 := mul_le_mul h1 hF12_div (by positivity) (by positivity)
        exact mul_le_mul h2 hsum_div (by positivity) (by positivity)
      linarith only [hcomb_e1, hpartA, hpartB,
        show 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M)
            = 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
              + 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M by ring,
        show 1 / (16 * Real.log (n : ℝ)) + 1 / (16 * Real.log (n : ℝ)) = 1 / (8 * Real.log (n : ℝ)) by ring]
    have herr2 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((0 : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      simp only [Nat.cast_zero, zero_div, zero_add]
      have h1 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (1 / (N : ℝ)) ≤ 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) := by
        have ha := mul_le_mul (show 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 8 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 / (N : ℝ) by positivity)
        linarith only [hb, show 8 * p_M * (s_max : ℝ) ^ 2 * (1 / (N : ℝ)) = 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) by ring]
      have h2 : 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) ≤ 1 / (8 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hN_pos (by positivity)]
        have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have h1' := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
          linarith only [h1', (abs_le.mp hqs_close).2, hlogk_le, hlogn]
        have hs_le : (s_max : ℝ) ≤ (n : ℝ) := by
          have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
          have h23 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          nlinarith only [hs_max_le_n23, h10, h23, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ),
            show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (10 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
        have hmul : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := by
          have ha : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hps_le, hlogn_pos]
          exact mul_le_mul ha hs_le (Nat.cast_nonneg _) (by positivity)
        have hlog2_n : 256 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
          have hsp : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h999 : (1024 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hlog2_le, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        have hrew : 8 * p_M * (s_max : ℝ) ^ 2 * (8 * Real.log (n : ℝ)) = 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) := by ring
        nlinarith only [hmul, hlog2_n, hN_ge, hrew, hn_pos]
      exact le_trans h1 h2
    have h18_log : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / (4 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_rpow (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) by positivity)
      have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h49 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      linarith only [h1, hsp, h49,
        show (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * Real.log (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * Real.log (n : ℝ) by ring,
        show (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring]
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hcancel
    linarith only [hcancel, herr1, herr2, h18_log,
      show 1 / (8 * Real.log (n : ℝ)) + 1 / (8 * Real.log (n : ℝ)) + 1 / (4 * Real.log (n : ℝ)) = 1 / (2 * Real.log (n : ℝ)) by ring]
  have hexp_log : Real.exp (1 / (2 * Real.log (n : ℝ))) ≤ 1 + 1 / Real.log (n : ℝ) := by
    have hu : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
    have hq := exp_quad_upper_on_interval (u := 1 / (2 * Real.log (n : ℝ))) (by linarith only [hu])
    have hsq : 2 * (1 / (2 * Real.log (n : ℝ))) ^ 2 ≤ 1 / (2 * Real.log (n : ℝ)) := by
      have h1 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
      nlinarith only [h1, div_pos zero_lt_one (show 0 < 2 * Real.log (n : ℝ) by positivity)]
    linarith only [hq, hsq, show 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) by ring]
  exact le_trans hperm_le (le_trans (mul_le_mul_of_nonneg_left hdp hR_pos.le) (le_trans hcomb hexp_log))

end ChiGnpE2E
