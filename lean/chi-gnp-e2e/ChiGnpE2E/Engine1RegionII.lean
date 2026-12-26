module

public import ChiGnpE2E.Engine1ThresholdAndRegionI
public import ChiGnpE2E.RegionIIAsymptotics
public import Mathlib.Tactic

/-!
# Engine 1 Region II (`N_{0.25}` Cluster) Asymptotic Closure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 6B of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

Reuses the regime-independent Region II combinatorial and analytic machinery from
`ChiGnpE2E.RegionIIAsymptotics` (`gnm_regionII_le_of_oriented_sum`, `card_coloring_of_Hde_le`,
`regionII_col_energy_ge`, `regionII_H_off_sum_le`, `regionII_fixedH_subregion_IIA_le`,
`regionII_fixedH_subregion_IIB_le`) to prove:
- `regionII_oriented_sum_single_engine1`: uniform `≤ 4 * exp (3001 * s)` bound for every tame `σ`
  in the sparse Engine 1 regime `p_M ∈ [(1/2) n^{-2/3} (log n)^2, 2 n^{-0.14}]`.
- `regionII_asymptotic_engine1`: unconditional `R_II ≤ n^{-1/20}` uniformly across the typical
  edge window `[M_-, M_+]` for all `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`!
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1000000 in
/-- **Deterministic Single-Scale Oriented Region II Sum Bound in Engine 1 (`≤ 4 * exp (3001 * s)`):**
Instantiates `card_coloring_of_Hde_le`, `regionII_col_energy_ge`, `regionII_H_off_sum_le`,
`regionII_fixedH_subregion_IIA_le`, and `regionII_fixedH_subregion_IIB_le` on the sparse Engine 1
scale `n^{1/3} ≤ k ≤ n^{0.88}`, `p_M ∈ [(1/2) n^{-2/3} (log n)^2, 2 n^{-0.14}]`. -/
theorem regionII_oriented_sum_single_engine1 {n M k : ℕ} {t_cap L2_cap : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (_hp_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_gap : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap)
    (hL2_def : L2_cap = 2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
    (σ : Fin n → Fin k) (hσ : σ ∈ tameColorings n k t_cap L2_cap) :
    ∑ τ ∈ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ),
        gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n M (fun G => isProperMap G σ)
      ≤ 4 * Real.exp (3001 * ((n : ℝ) / (k : ℝ))) := by
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set A := tameColorings n k t_cap L2_cap
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  set r₁ : ℕ := max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2))
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hn14_tiny : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hp_sm : p_M ≤ 2 / (10 : ℝ) ^ 12 := by linarith only [hp_hi, hn14_tiny]
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hp_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hp_pos hqM_ge_p
  have hqM_le_2p : q_M ≤ p_M + p_M ^ 2 := by
    dsimp only [q_M]
    linarith only [le_log_one_sub_quad hp_pos.le (by linarith only [hp_sm])]
  have hqM_sm : q_M ≤ 3 / (10 : ℝ) ^ 12 := by nlinarith only [hqM_le_2p, hp_sm, hp_pos]
  -- Core scale bounds on `s`, `t_cap`, `r₁`, `s_max`, and `k^{-0.015}`:
  have hs_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_hi, hmul, hrpow_pos (12 / 100 : ℝ)]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ s := by
    exact le_trans hlog2_rpow (le_trans (hrpow_mono (1 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num)) hs_ge_rpow)
  have hs_ge7 : (10 : ℝ) ^ 7 ≤ s := by
    have h1 : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (12 / 100 : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity) hn001 2
      have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num),
        show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
    linarith only [h1, hs_ge_rpow]
  have hs_ge : (10 : ℝ) ^ 6 ≤ s := by linarith only [hs_ge7]
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hlogk_s : Real.log (k : ℝ) ≤ s / 1000 := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
    have hsp : (n : ℝ) ^ (12 / 100 : ℝ) = (n : ℝ) ^ (119 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h119 : (1000 : ℝ) ≤ (n : ℝ) ^ (119 / 1000 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (119 / 1000 : ℝ) (by norm_num)))
    nlinarith only [hlogk_le, h1, hsp, h119, hs_ge_rpow, hrpow_pos (1 / 1000 : ℝ)]
  have hqtcap_le2 : q_M * t_cap ≤ 2 := by linarith only [hqtcap_gap]
  have htcap_s : t_cap ≤ s / 10000 := by
    have hqs_ge : Real.log (k : ℝ) ≤ q_M * s := by
      dsimp only [q_M, p_M, s] at hqs_close ⊢; linarith only [(abs_le.mp hqs_close).1, hlogk_big]
    exact (mul_le_mul_iff_right₀ hqM_pos).mp (by nlinarith only [hqtcap_le2, hqs_ge, hlogk_big])
  have hr1_ge500 : 500 ≤ r₁ := le_max_left _ _
  have hr1_ub : (r₁ : ℝ) ≤ max (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) := by
    dsimp only [r₁]; push_cast
    exact max_le_max_left _ (Nat.ceil_lt_add_one (by positivity)).le
  have hr1_s : (r₁ : ℝ) ≤ s / 10000 := by
    have h1 : (500 : ℝ) ≤ s / 10000 := by linarith only [hs_ge7]
    have h2 : s / (Real.log (k : ℝ)) ^ 2 + 1 ≤ s / 10000 := by
      have hlog2 : (10 : ℝ) ^ 6 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk_big]
      have hdiv : s / (Real.log (k : ℝ)) ^ 2 ≤ s / (10 : ℝ) ^ 6 :=
        div_le_div_of_nonneg_left hs_pos.le (by positivity) hlog2
      linarith only [hdiv, hs_ge]
    exact le_trans hr1_ub (max_le h1 h2)
  have hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000 := by
    have h1 : q_M * 500 ≤ 1 / 1000 := by linarith only [hqM_sm]
    have h2 : q_M * (s / (Real.log (k : ℝ)) ^ 2 + 1) ≤ 1 / 1000 := by
      have hqs_ub : q_M * s ≤ 3 * Real.log (k : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_big]
      have hdiv : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 3 / Real.log (k : ℝ) := by
        have h := div_le_div_of_nonneg_right hqs_ub (sq_nonneg (Real.log (k : ℝ)))
        have hrw : 3 * Real.log (k : ℝ) / (Real.log (k : ℝ)) ^ 2 = 3 / Real.log (k : ℝ) := by
          field_simp [ne_of_gt hlogk_pos]
        linarith only [h, hrw]
      have h3log : 3 / Real.log (k : ℝ) ≤ 1 / 2000 := by
        rw [div_le_iff₀ hlogk_pos]; linarith only [hlogk_big]
      have hrew : q_M * (s / (Real.log (k : ℝ)) ^ 2 + 1) = q_M * s / (Real.log (k : ℝ)) ^ 2 + q_M := by ring
      linarith only [hrew, hdiv, h3log, hqM_sm]
    have hmax := mul_le_mul_of_nonneg_left hr1_ub hqM_pos.le
    rcases max_cases (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hmax; linarith only [hmax, h1]
    · rw [hm] at hmax; linarith only [hmax, h2]
  have hsmax_le : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by linarith only [hs_pos, htcap_nn])
  have hsmax_ge : s ≤ ((s_max + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one (s + t_cap), htcap_nn]
  have ha_tame : ∀ j : Fin k, |(a j : ℝ) - s| ≤ t_cap := (Finset.mem_filter.mp hσ).2.1
  have ha_l2 : ∑ j : Fin k, ((a j : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_M := by
    rw [← hL2_def]; exact (Finset.mem_filter.mp hσ).2.2
  have ha_le_smax : ∀ j : Fin k, a j ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp (ha_tame j)).2])
  have hk_neg_bound : ∀ α : ℝ, 0 < α → (k : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ) * α) := fun α hα => by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-α) = (n : ℝ) ^ (-(1 / 3 : ℝ) * α) := by
      rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk_lo (by linarith only [hα])
  have hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
    have h1 := hk_neg_bound (15 / 1000 : ℝ) (by norm_num)
    have h2 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (15 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) :=
      hrpow_mono _ _ (by norm_num)
    have h3 : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hn001
    linarith only [h1, h2, h3]
  have hr1_s_div : s / (r₁ : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
    have hr1_ge_ceil : s / (Real.log (k : ℝ)) ^ 2 ≤ (r₁ : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 500 _))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))]
    have h := (div_le_iff₀ (sq_pos_of_pos hlogk_pos)).mp hr1_ge_ceil
    linarith only [h]
  have hlog2k_rpow : (Real.log (k : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlogk_pos.le hlogk_le 2
    linarith only [h1, hlog2_rpow]
  have hbase_H : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) ≤ 6 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsm2 : (s_max : ℝ) ≤ 2 * s := by linarith only [hsmax_le, htcap_s]
      have hmul : Real.exp 1 * (s_max : ℝ) ≤ 6 * s := by nlinarith only [he3, hsm2, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 6 * s / (r₁ : ℝ) = 6 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(29 / 1000 : ℝ)) = (k : ℝ) ^ (-(9 / 1000 : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 6 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(9 / 1000 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (9 / 1000 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (9 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 1000 : ℝ)) = (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(9 / 1000 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(2 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_ratio : Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * s / (r₁ : ℝ) ≤ 3 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hmul : Real.exp 1 * s ≤ 3 * s := by nlinarith only [he3, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 3 * s / (r₁ : ℝ) = 3 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(5 / 100 : ℝ)) * (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 3 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(5 / 100 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (5 / 100 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (5 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 1000 : ℝ)) = (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(5 / 100 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(60 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_c_crush : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ) := by
    have h1 : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) := by
      have hs_le : s ≤ (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
        linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))).mp hr1_s_div]
      have h := mul_le_mul_of_nonneg_right hs_le (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
      linarith only [h, show (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))
        = (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) by ring]
    have h2 : (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ 1 := by
      have ha := hk_neg_bound (65 / 100 : ℝ) (by norm_num)
      have hb : (n : ℝ) ^ (-(1 / 3 : ℝ) * (65 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have hc := mul_le_mul hlog2k_rpow (le_trans ha hb) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have hd : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 1000 : ℝ)) = (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have he : (n : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
      linarith only [hc, hd, he]
    have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
    nlinarith only [h1, h2, hr1_nn, hlogk_big]
  -- Valid medium-matrix space `validH`:
  set validH : Finset (Fin k → Fin k → ℕ) :=
    Fintype.piFinset (fun i : Fin k => Fintype.piFinset (fun j : Fin k =>
      if i = j then {0} else ({0} ∪ Finset.Icc r₁ s_max)))
  set T := A.filter (isOptimalOriented (1 / 4 : ℝ) σ)
  have hFσ_le_N4 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 4 := by
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ 2 * s := by linarith only [(abs_le.mp (ha_tame c)).2, htcap_s]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_mul, htot] at h1; exact h1
    have hs_n : s ≤ (n : ℝ) / 16 := by
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
      dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk16
    nlinarith only [hsum, hs_n, hN_ge, hn_pos]
  have hM_le_NF : M ≤ N - (monoEdges σ).card := by
    have hM_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp hp_sm; linarith only [this, hN_pos]
    have hR : ((M + (monoEdges σ).card : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hM_N4, hFσ_le_N4, hN_pos]
    have hnat : M + (monoEdges σ).card ≤ N := by exact_mod_cast hR
    omega
  have hNF_pos : 1 ≤ N - (monoEdges σ).card := by
    have hR : (1 : ℝ) ≤ (N : ℝ) - ((monoEdges σ).card : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hFσ_le_N4, hN_ge, hnR]
    have hle : (monoEdges σ).card ≤ N := by omega
    have hcast : ((N - (monoEdges σ).card : ℕ) : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hle
    exact_mod_cast (by linarith only [hR, hcast] : (1 : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ))
  have hcond_le : ∀ τ ∈ T,
      let H := medMat r₁ σ τ
      let d := lightOut r₁ σ τ
      let e := lightIn r₁ σ τ
      gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * ∏ j : Fin k,
                (Real.exp (-q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                    - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
    intro τ hτ H d e
    obtain ⟨hτA, hopt⟩ := Finset.mem_filter.mp hτ
    have hc1 := gnmProb_cond_isProperMap_le (m := M) σ τ hM_le_NF hNF_pos
    have hbase_le : 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) ≤ Real.exp (-q_M) := by
      have h1m_pos : 0 < 1 - p_M := by linarith only [hp_sm]
      rw [show Real.exp (-q_M) = 1 - p_M by dsimp only [q_M]; rw [neg_neg, Real.exp_log h1m_pos]]
      have hdiv : p_M ≤ (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by exact_mod_cast hNF_pos) (by exact_mod_cast Nat.sub_le N _)
      linarith only [hdiv]
    have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hNF_pos)]; exact_mod_cast hM_le_NF
    have hpow_le : (1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ ((monoEdges τ).card - overlapBadEdges σ τ)
        ≤ Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
      calc
        _ ≤ (Real.exp (-q_M)) ^ ((monoEdges τ).card - overlapBadEdges σ τ) := pow_le_pow_left₀ hbase_nn hbase_le _
        _ = Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
              rw [← Real.exp_natCast_mul, mul_comm]
    refine le_trans (le_trans hc1 hpow_le) ?_
    rw [overlapMatrix_new_edges_eq σ τ]
    have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = (a j - matRowSum H j) - d j + matColSum H j + e j := fun j => by
      have hrow := row_decomp_med_light r₁ σ τ j
      have hcol := col_decomp_med_light r₁ σ τ j
      dsimp only [a, H, d, e] at *; omega
    have hcol_sum_ge :
        ∑ j : Fin k, (((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
            + (165 / 1000 : ℝ) * s * (matColSum H j : ℝ))
        ≤ ∑ j : Fin k, ((((colorClassFinset τ j).card : ℝ) ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge := regionII_col_energy_ge (r₁ := r₁) hσ hτA hopt (by linarith only [htcap_s, hs_pos]) j
      dsimp only at hge
      have hcast_e : ((e j + matColSum H j : ℕ) : ℝ) = (e j : ℝ) + (matColSum H j : ℝ) := by push_cast; rfl
      rw [hcast_e, ← hb_eq j]
      simpa only [H, d, e, s] using hge
    have hsum_H : ∑ j : Fin k, (matColSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matColSum; push_cast; exact Finset.sum_comm
    have hsum_Hrow : ∑ j : Fin k, (matRowSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matRowSum; push_cast; rfl
    have hrhs_exp :
        (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
          * ∏ j : Fin k,
              (Real.exp (-q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                  - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
        = Real.exp (-(329 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ))
            - q_M * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)) := by
      simp_rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_sum]
      rw [← Real.exp_add]
      congr 1
      rw [Finset.sum_add_distrib]
      have h1 : ∑ x : Fin k, ∑ y : Fin k, Real.log (k : ℝ) * (-(29 / 1000 : ℝ) * (H x y : ℝ))
          = -(29 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        rw [hsum_H, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
          = -(300 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        have hpt : ∀ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
            = (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matColSum H j : ℝ)
              + (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matRowSum H j : ℝ) := fun j => by push_cast; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Hrow, ← hsum_H]; ring
      have h3 : ∑ j : Fin k, -q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
          = -q_M * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith only [h1, h2, h3]
    rw [hrhs_exp]
    refine Real.exp_le_exp.mpr ?_
    have hq_165 : (329 / 1000 : ℝ) * Real.log (k : ℝ) ≤ q_M * ((165 / 1000 : ℝ) * s) := by
      have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
      nlinarith only [hqs_ge, hlogk_big]
    have hsum_c_nn : 0 ≤ ∑ j : Fin k, (matColSum H j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hmul_c := mul_le_mul_of_nonneg_right hq_165 hsum_c_nn
    have hmul_q := mul_le_mul_of_nonneg_left hcol_sum_ge hqM_pos.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hmul_q
    linarith only [hmul_q, hmul_c,
      show q_M * ((165 / 1000 : ℝ) * s * ∑ j : Fin k, (matColSum H j : ℝ))
        = q_M * ((165 / 1000 : ℝ) * s) * ∑ j : Fin k, (matColSum H j : ℝ) by ring]
  have hmaps_H : ∀ τ ∈ T, medMat r₁ σ τ ∈ validH := by
    intro τ hτ
    refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
    dsimp only [medMat]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Icc]
      by_cases hge : r₁ ≤ overlapMatrix σ τ i j
      · right
        have h1 : (if r₁ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = overlapMatrix σ τ i j :=
          ite_eq_left_iff.mpr fun hn => absurd hge hn
        rw [h1]
        refine ⟨hge, ?_⟩
        have hle_a : overlapMatrix σ τ i j ≤ a i := by
          dsimp only [a]; rw [← sum_overlapMatrix_col σ τ i]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact le_trans hle_a (ha_le_smax i)
      · left; simp only [hge, ↓reduceIte]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_H]
  have hH_fiber : ∀ H ∈ validH,
      ∑ τ ∈ T.filter (fun τ => medMat r₁ σ τ = H),
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * (2 * Real.exp (3001 * s)) := by
    intro H hH
    set TH := T.filter (fun τ => medMat r₁ σ τ = H)
    by_cases hne : TH.Nonempty
    · obtain ⟨τ₀, hτ₀⟩ := hne
      have hH_eq₀ : medMat r₁ σ τ₀ = H := (Finset.mem_filter.mp hτ₀).2
      have hH_le : ∀ i : Fin k, matRowSum H i ≤ a i := fun i => by
        rw [← hH_eq₀]; have := row_decomp_med_light r₁ σ τ₀ i; dsimp only [a]; omega
      have hc_dich : ∀ j : Fin k, matColSum H j = 0 ∨ r₁ ≤ matColSum H j := fun j => by
        by_cases h0 : matColSum H j = 0
        · left; exact h0
        · right
          have hex : ∃ i : Fin k, H i j ≠ 0 := by
            by_contra hall; push Not at hall
            exact h0 (Finset.sum_eq_zero fun i _ => hall i)
          rcases hex with ⟨i, hi⟩
          have hmem := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hH i) j
          have hge_r1 : r₁ ≤ H i j := by
            by_cases hij : i = j
            · subst hij; simp at hmem; exact absurd hmem hi
            · simp only [hij, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmem
              rcases hmem with h0' | hIcc
              · exact absurd h0' hi
              · exact hIcc.1
          unfold matColSum
          exact le_trans hge_r1 (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hmaps_M : ∀ τ ∈ TH, (∑ i : Fin k, lightOut r₁ σ τ i) ∈ Finset.range (n / 4 + 1) := by
        intro τ hτ
        have hopt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have hmov_le : (movedVertices σ τ 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := hopt.1
        have hsum_le : ∑ i : Fin k, lightOut r₁ σ τ i ≤ movedVertices σ τ 1 := sum_lightOut_le_movedVertices r₁ σ τ
        have h4le : 4 * (∑ i : Fin k, lightOut r₁ σ τ i) ≤ n := by
          have hR : 4 * ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (n : ℝ) := by
            have h1 : ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by exact_mod_cast hsum_le
            linarith only [h1, hmov_le]
          exact_mod_cast hR
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
      set a'' : Fin k → ℕ := fun j => a j - matRowSum H j
      have hM_fib : ∀ M_mov ∈ Finset.range (n / 4 + 1),
          ∑ τ ∈ TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov),
              gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
                / gnmProb n M (fun G => isProperMap G σ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                * ((M_mov.factorial : ℝ)
                    * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                        Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                          (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
                          (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                          (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
                        ∏ j : Fin k,
                          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                            * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
        intro M_mov _
        set THM := TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov)
        set validDE := (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
            (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
            (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
            (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))
        have hmaps_de : ∀ τ ∈ THM, (lightOut r₁ σ τ, lightIn r₁ σ τ) ∈ validDE := by
          intro τ hτ
          obtain ⟨hτTH, hM_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          obtain ⟨hτA, _⟩ := Finset.mem_filter.mp hτT
          have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j := fun j => by
            have hrow := row_decomp_med_light r₁ σ τ j
            have hcol := col_decomp_med_light r₁ σ τ j
            rw [hH_eq] at hrow hcol; dsimp only [a'', a] at *; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩,
            hM_eq, (sum_lightOut_eq_sum_lightIn r₁ σ τ).symm.trans hM_eq, fun j => ?_, ?_⟩
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hrow := row_decomp_med_light r₁ σ τ j; rw [hH_eq] at hrow; dsimp only [a'', a]; omega
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hcol := col_decomp_med_light r₁ σ τ j
            have hb_le : (colorClassFinset τ j).card ≤ s_max :=
              Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτA).2.1 j)).2])
            exact le_trans (by omega : lightIn r₁ σ τ j ≤ (colorClassFinset τ j).card) hb_le
          · rw [← hb_eq j]; exact (Finset.mem_filter.mp hτA).2.1 j
          · simp_rw [← hb_eq]; rw [← hL2_def]; exact (Finset.mem_filter.mp hτA).2.2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_de, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun de hde => ?_
        obtain ⟨_, hdM, heM, _, _⟩ := Finset.mem_filter.mp hde
        set fib := THM.filter (fun τ => (lightOut r₁ σ τ, lightIn r₁ σ τ) = de)
        have hfib_sub : fib ⊆ (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = de.1 ∧ lightIn r₁ σ τ = de.2) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          have hH_eq : medMat r₁ σ τ = H := (Finset.mem_filter.mp (Finset.mem_filter.mp hτTHM).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_eq, congrArg Prod.fst hde_eq, congrArg Prod.snd hde_eq⟩
        have hcard_le : (fib.card : ℝ) * (∏ j : Fin k, ((de.2 j).factorial : ℝ))
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ) := by
          have hnat := le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfib_sub))
            (card_coloring_of_Hde_le (by omega) σ H de.1 de.2 hdM heM)
          exact_mod_cast hnat
        have hfac_pos : (0 : ℝ) < ∏ j : Fin k, ((de.2 j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcard_div : (fib.card : ℝ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                / (∏ j : Fin k, ((de.2 j).factorial : ℝ)) :=
          (le_div_iff₀ hfac_pos).mpr hcard_le
        have hpt_fib : ∀ τ ∈ fib,
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
              ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτTH, _⟩ := Finset.mem_filter.mp hτTHM
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          have h := hcond_le τ hτT; dsimp only at h
          have hd_eq : lightOut r₁ σ τ = de.1 := congrArg Prod.fst hde_eq
          have he_eq : lightIn r₁ σ τ = de.2 := congrArg Prod.snd hde_eq
          rw [hH_eq, hd_eq, he_eq] at h
          exact h
        calc
          ∑ τ ∈ fib, gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
              ≤ (fib.card : ℝ) * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
                refine le_trans (Finset.sum_le_sum hpt_fib) (le_of_eq ?_); simp [nsmul_eq_mul]
          _ ≤ ((∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                  * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                  / (∏ j : Fin k, ((de.2 j).factorial : ℝ)))
                * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_div (by positivity)
          _ = _ := by
                have hprod1 : (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                      * (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                    = ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)) := by
                  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
                have hprod2 : (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) / (∏ j : Fin k, ((de.2 j).factorial : ℝ))
                      * (∏ j : Fin k,
                          (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))))
                    = ∏ j : Fin k,
                        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                          * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
                  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun j _ => by ring
                rw [← hprod1, ← hprod2]; simp only [div_eq_mul_inv]; ring
      refine le_trans (Finset.sum_le_sum hM_fib) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      rw [Finset.sum_range_succ']
      let W_de : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
      have hM0_le :
          ((0 : ℕ).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de
          ≤ 1 := by
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        have hsub0 : ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
            Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
              (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
              (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
              (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
            ⊆ {((fun _ : Fin k => (0 : ℕ)), (fun _ : Fin k => (0 : ℕ)))} := by
          intro de hde
          obtain ⟨_, hd0, he0, _, _⟩ := Finset.mem_filter.mp hde
          rw [Finset.mem_singleton]
          exact Prod.ext (funext fun j => (Finset.sum_eq_zero_iff.mp hd0) j (Finset.mem_univ j))
            (funext fun j => (Finset.sum_eq_zero_iff.mp he0) j (Finset.mem_univ j))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hsub0 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity) ?_
        rw [Finset.sum_singleton]; dsimp only [W_de]
        refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one, Nat.cast_zero,
          mul_zero, Real.exp_zero, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ k by omega))
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hMpos_le : ∀ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ 2 * Real.exp (3000 * s) := by
        intro m hm
        have hm_le_n4 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have hm1 : m + 1 ≤ n / 4 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have h4 : 4 * (m + 1) ≤ n := by omega
          have hR : 4 * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
          linarith only [hR]
        rcases le_or_gt ((m + 1 : ℕ) : ℝ) (s * (k : ℝ) ^ (14 / 100 : ℝ)) with hIIA | hIIB
        · have hdrop :
              ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                  (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                  (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                  (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
              ⊆ (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                  Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                    (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                    (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap)) := by
            intro de hde; obtain ⟨h1, h2, h3, h4, _⟩ := Finset.mem_filter.mp hde
            exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
          have hle_drop := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hdrop fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (Nat.cast_nonneg (m + 1).factorial)
          exact le_trans hle_drop (regionII_fixedH_subregion_IIA_le hk94 hr1_ge500 (by omega) hqM_pos htcap_nn
            (by linarith only [hs_ge]) hlogk_big hqs_close hqtcap_le2 (by linarith only [hqr1_le]) htcap_s hr1_s
            hsmax_le hIIA hr1_ratio a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ) ha_tame
            ha_le_smax hc_dich hH_le hr1_c_crush)
        · have hB := regionII_fixedH_subregion_IIB_le hk94 hkn hr1_ge500 hqM_pos (by linarith only [hqM_sm]) htcap_nn
            hs_ge hk_015 hlogk_big hlogk_s hqs_close (by linarith only [hqtcap_le2]) hqr1_le htcap_s hr1_s
            hsmax_le hsmax_ge hIIB hm_le_n4 a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ)
            ha_tame ha_l2 ha_le_smax hH_le
          have h1n_le : 1 / (n : ℝ) ≤ 2 * Real.exp (3000 * s) := by
            have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
            have h2 : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity)
            linarith only [h1, h2]
          exact le_trans hB h1n_le
      have hsum_pos : ∑ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range (n / 4), (2 * Real.exp (3000 * s)) := Finset.sum_le_sum hMpos_le
          _ = ((n / 4 : ℕ) : ℝ) * (2 * Real.exp (3000 * s)) := by simp
          _ ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n 4) (by positivity)
      have hn_exp_s : (n : ℝ) + 1 ≤ Real.exp s := by
        have hlogn_s : Real.log ((n : ℝ) + 1) ≤ s := by
          have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [h2, hlog2, hs_ge_log2, hlogn]
        have hexp := Real.exp_le_exp.mpr hlogn_s
        rwa [Real.exp_log (by positivity)] at hexp
      have hfinal_M : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ 2 * Real.exp (3001 * s) := by
        have hexp1 : 1 ≤ 2 * Real.exp (3000 * s) := by
          have : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity); linarith only [this]
        have h1 : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ ((n : ℝ) + 1) * (2 * Real.exp (3000 * s)) := by
          linarith only [hexp1]
        have h2 := mul_le_mul_of_nonneg_right hn_exp_s (show 0 ≤ 2 * Real.exp (3000 * s) by positivity)
        have h3 : Real.exp s * (2 * Real.exp (3000 * s)) = 2 * Real.exp (3001 * s) := by
          rw [mul_comm (Real.exp s), mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [h1, h2, h3]
      dsimp only [W_de] at hM0_le hsum_pos
      linarith only [hM0_le, hsum_pos, hfinal_M]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  refine le_trans (Finset.sum_le_sum hH_fiber) ?_
  rw [← Finset.sum_mul]
  have hk_big : (4 : ℝ) ≤ (k : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((10 : ℝ) ^ 94) ^ (2 / 100 : ℝ) := by
      have : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
      exact le_trans this (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ 94 * (2 / 100) by norm_num))
        (by rw [Real.rpow_mul (by norm_num), show (10 : ℝ) ^ (94 : ℝ) = (10 : ℝ) ^ (94 : ℕ) from Real.rpow_natCast 10 94]))
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num))
  have hH_sum := regionII_H_off_sum_le (by omega) hr1_ge500 a ha_le_smax hbase_H hk_big
  dsimp only at hH_sum
  have hmul := mul_le_mul_of_nonneg_right hH_sum (show 0 ≤ 2 * Real.exp (3001 * s) by positivity)
  linarith only [hmul]

/-- **Unconditional Engine 1 Region-II Asymptotic Closure (`R_II ≤ n^{-1/20}`):**
Uniformly across the entire typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `ε ∈ (0, 2)` and EVERY `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`, the Region II (`N_{0.25}`)
second-moment contribution of `tameColorings n (K + 1) t_cap L2_cap` satisfies `R_II ≤ n^{-1/20}`! -/
theorem regionII_asymptotic_engine1 {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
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
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionII (1 / 4 : ℝ))
          ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine1_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hlog2_rpow] with n hth hlogn hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_lo, hpM_hi, hk_lo, hk_hi, hqs_close, hqtcap_gap, htcap_s,
    hEpos, _, hEtame_ge⟩ := hspec
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set A := tameColorings n k t_cap L2_cap
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hperm : ∀ σ ∈ A, ∀ π : Equiv.Perm (Fin k), (fun v => π (σ v)) ∈ A := by
    intro σ hσ π
    obtain ⟨_, hpt, hl2⟩ := Finset.mem_filter.mp hσ
    have hcard_eq : ∀ c : Fin k, (colorClassFinset (fun v => π (σ v)) c).card = (colorClassFinset σ (π.symm c)).card := by
      intro c; unfold colorClassFinset; congr 1; ext v; simp [Equiv.eq_symm_apply]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => by rw [hcard_eq c]; exact hpt (π.symm c), ?_⟩
    simp_rw [hcard_eq]
    rwa [Fintype.sum_equiv π.symm _ (fun c => (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) (fun _ => rfl)]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have htcap_s' : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := htcap_s
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s'
    nlinarith only [h1, hlog3, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
      have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s + t_cap) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ s + t_cap := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
    have hst_n : s + t_cap ≤ (n : ℝ) / 16 := by
      have hs_n32 : s ≤ (n : ℝ) / 32 := by
        dsimp only [s]; rw [div_le_iff₀ hk_pos]
        have hk32 : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 32 ≤ k by dsimp only [k, K, M_lo] at hk94 ⊢; omega)
        nlinarith only [hk32, hn_pos]
      linarith only [hs_n32, ht_s10, hs_pos]
    nlinarith only [hsum, hst_n, hN_ge, hn_pos]
  have hM_N4 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 4 := by
    have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hp_sm : p_M ≤ 2 / (10 : ℝ) ^ 6 := by linarith only [hpM_hi, hn14_sm]
    have := (div_le_iff₀ hN_pos).mp hp_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := by
    intro σ hσ τ hτ
    have h1 := hF_le_N8 σ hσ; have h2 := hF_le_N8 τ hτ
    have hR : (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [h1, h2, hN_pos]
    exact_mod_cast hR
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := by
    intro σ hσ
    have h1 := hF_le_N8 σ hσ
    have hR : (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [h1, hM_N4, hN_pos]
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by exact_mod_cast hR
    omega
  have hred := gnm_regionII_le_of_oriented_sum (n := n) (m := M) (k := k) (θ_near := 1 / 4)
    (B := 4 * Real.exp (3001 * s)) A hM_lt.le (by positivity) hperm hF_sum hmA hEpos
    (fun σ hσ => regionII_oriented_sum_single_engine1 hn hk94 hk_le_n hM1 hM_lt hk_lo hk_hi
      hlogn hn001 hlog2_le hpM_lo hpM_hi hqs_close hqtcap_gap (Real.sqrt_nonneg _) rfl σ hσ)
  refine le_trans hred ?_
  have hkE_le : (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
      ≤ Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) := by
    have hEq : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
        = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := rfl
    rw [hEq, div_le_iff₀ hEpos]
    have h1 : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (k.factorial : ℝ)
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
      have h := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hEtame_ge
      dsimp only [t_cap, L2_cap, q_M, p_M, k, K, M_lo] at h ⊢; exact h
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(1 / 4 : ℝ) * s * Real.log (k : ℝ))).le
    have hcan : Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (k.factorial : ℝ))
        = (k.factorial : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * s * Real.log (k : ℝ) + (1 / 4 : ℝ) * s * Real.log (k : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
    rw [hcan] at hmul; exact hmul
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hs_ge10 : 10 ≤ s := by
    have h1 : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hk_pos]
      have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hk_hi, hmul, Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)]
    have h2 : (10 : ℝ) ≤ (n : ℝ) ^ (12 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    linarith only [h1, h2]
  calc
    (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) * (4 * Real.exp (3001 * s))
        ≤ Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (4 * Real.exp (3001 * s)) :=
          mul_le_mul_of_nonneg_right hkE_le (by positivity)
    _ = 4 * Real.exp (3001 * s - (1 / 4 : ℝ) * s * Real.log (k : ℝ)) := by
          rw [mul_comm (Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ))), mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(1 / 20 : ℝ) * Real.log (n : ℝ)) := by
          have h4e : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [h2, hsq]
          refine le_trans (mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le) ?_
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hlogk_big : (3 : ℝ) * (10 : ℝ) ^ 11 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
          nlinarith only [hlogk_ge, hlogk_big, hs_ge10, hlogn]
    _ = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

end ChiGnpE2E
