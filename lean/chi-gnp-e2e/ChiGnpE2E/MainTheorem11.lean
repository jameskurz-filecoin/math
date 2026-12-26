module

public import ChiGnpE2E.Engine1RegionIII
import Mathlib.Tactic

/-!
# End-to-End Paper 13 — Unified Theorem 1.1(a) (`MainTheorem11`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Glues the sparse Engine 1 second-moment closure (`p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`,
`engine1_second_moment_asymptotic`) and the dense Engine 2 second-moment closure
(`p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, `engine2_second_moment_asymptotic`) across their
overlapping window `[n^{-0.15}, n^{-0.14}]` to prove unconditional end-to-end **Theorem 1.1(a)**
(explicit two-point concentration), fixed-`m` tame-coloring LLN, and quiet-planting TV contiguity
on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber` across the entire range
`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`:
- `unified_second_moment_asymptotic`: uniform `E[Y_tame(K + 1)²] / E[Y_tame(K + 1)]² ≤ 1 + 3 / log n`.
- `main_thm_1_1_gnp`: unconditional two-point concentration `χ(G(n, p(n))) ∈ {K, K + 1}` w.h.p.
- `main_thm_1_1_gnm`: unconditional two-point concentration `χ(G(n, m(n))) ∈ {K, K + 1}` w.h.p.
- `main_thm_1_1a_common_center`: simultaneous two-point concentration for BOTH `G(n, p(n))` and
  `G(n, ⌊p(n) C(n, 2)⌋)` at the single common upper-rounded window threshold `K(n, ⌈p N - r⌉, 1/ω)`.
- `main_lln_gnm`: unconditional fixed-`m` Law of Large Numbers `Y_tame / E[Y_tame] → 1` in probability.
- `main_quiet_planting_gnm`: unconditional quiet-planting total-variation contiguity in `G(n, m(n))`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-- **UNCONDITIONAL FULL-RANGE UNIFORM SECOND-MOMENT RATIO CLOSURE (`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`):**
Glues `engine1_second_moment_asymptotic` on `[n^{-2/3} (log n)^2, n^{-0.14}]` and
`engine2_second_moment_asymptotic` on `[n^{-0.15}, (2 - ε) / log n]` pointwise at every large `n`,
establishing uniformly over the entire typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
that `0 < E[Y_tame(K + 1)]` and `E[Y_tame(K + 1)²] / E[Y_tame(K + 1)]² ≤ 1 + 3 / Real.log n`! -/
theorem unified_second_moment_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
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
          ≤ 1 + 3 / Real.log (n : ℝ) := by
  let p₁ : ℕ → ℝ := fun n => min (p n) ((n : ℝ) ^ (-(14 / 100 : ℝ)))
  let p₂ : ℕ → ℝ := fun n => max (p n) ((n : ℝ) ^ (-(15 / 100 : ℝ)))
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hn14_ge : ∀ᶠ n : ℕ in atTop, (1 / (2 - ε)) ≤ (n : ℝ) ^ (149 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 149 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hp1_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p₁ n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog2_rpow] with n hn hlo hlog2r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    refine le_min hlo ?_
    have h1 := mul_le_mul_of_nonneg_left hlog2 (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
    rw [← Real.rpow_add hn_pos] at h1
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hp1_hi : ∀ᶠ n : ℕ in atTop, p₁ n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)) :=
    Eventually.of_forall fun _ => min_le_right _ _
  have hp2_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p₂ n :=
    Eventually.of_forall fun _ => le_max_right _ _
  have hp2_hi : ∀ᶠ n : ℕ in atTop, p₂ n ≤ (2 - ε) / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10, hp_hi, hlog_big, hlog2_rpow, hn14_ge] with n hn hhi hlog hlog2r h149
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlog]
    refine max_le hhi ?_
    rw [le_div_iff₀ hlog_pos]
    have h1 := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hn_pos (-(15 / 100 : ℝ))).le
    rw [← Real.rpow_add hn_pos, show -(15 / 100 : ℝ) + 1 / 1000 = -(149 / 1000 : ℝ) by norm_num] at h1
    have h1' : (n : ℝ) ^ (-(149 / 1000 : ℝ)) = 1 / (n : ℝ) ^ (149 / 1000 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    have h2 : 1 / (n : ℝ) ^ (149 / 1000 : ℝ) ≤ 2 - ε := by
      have h2m : 0 < 2 - ε := by linarith only [hε2]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hm := mul_le_mul_of_nonneg_left h149 h2m.le
      rwa [mul_one_div_cancel h2m.ne'] at hm
    linarith only [h1, h1', h2]
  have hsm1 := engine1_second_moment_asymptotic hε0 hε2 p₁ ω hp1_lo hp1_hi hω_top hω_ub
  have hsm2 := engine2_second_moment_asymptotic hε0 hε2 p₂ ω hp2_lo hp2_hi hω_top hω_ub
  filter_upwards [eventually_ge_atTop 10, hsm1, hsm2, hlog_big, hlog2_rpow] with n hn h1 h2 hlog hlog2r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
  by_cases hp_split : p n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ))
  · have hp1_eq : p₁ n = p n := min_eq_left hp_split
    dsimp only at h1 ⊢
    rw [hp1_eq] at h1
    exact h1
  · push Not at hp_split
    have hp2_ge : (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hp_split.le
    have hp2_eq : p₂ n = p n := max_eq_left hp2_ge
    dsimp only at h2 ⊢
    rw [hp2_eq] at h2
    intro M hM_le hM_win
    obtain ⟨hEpos, hrat⟩ := h2 M hM_le hM_win
    refine ⟨hEpos, le_trans hrat ?_⟩
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlog]
    have hn20_log : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have ha := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))).le
      have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hle1 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      linarith only [ha, hsp, hle1]
    linarith only [hn20_log, show 3 * (1 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) by ring]

/-- **UNCONDITIONAL FULL PAPER 13 THEOREM 1.1 IN `G(n, p)` ACROSS THE ENTIRE RANGE
`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`:**
Directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, for EVERY
`ε ∈ (0, 2)`, EVERY `p(n) ∈ [n^{-2/3} (log n)^2, (2 - ε) / log n]`, and EVERY diverging `ω(n) → ∞`
with `ω(n) ≤ log n`, the chromatic number `χ(G(n, p(n)))` is concentrated on the two consecutive
integers `{K, K + 1}` with probability tending to `1`, where
`K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)`. -/
theorem main_thm_1_1_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have hsm := unified_second_moment_asymptotic hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have hpos : 0 < (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
      have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
      positivity
    exact lt_of_lt_of_le hpos hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog)
    linarith only [hhi, h1]
  have hδ_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 / Real.log (n : ℝ) := by
    filter_upwards [hlog_big] with n hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    positivity
  have hδ_zero : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  refine main_two_point_gnp_of_window_sm p ω (fun n => 3 / Real.log (n : ℝ))
    hp0 hp1 hω_top hδ_nn hδ_zero ?_
  filter_upwards [hsm] with n hsm_n
  intro K M hM_le hM_win
  set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log ((K + 1 : ℕ) : ℝ) / q_M)
  set L2_cap : ℝ := 2 * ((K + 1 : ℕ) : ℝ) / q_M
  exact ⟨tameColorings n (K + 1) t_cap L2_cap, hsm_n M hM_le hM_win⟩

/-- **UNCONDITIONAL FULL PAPER 13 THEOREM 1.1 IN `G(n, m)` ACROSS THE ENTIRE RANGE
`n^{-2/3} (log n)^2 ≤ m(n) / C(n, 2) ≤ (2 - ε) / log n`:**
Directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, at the exact
fixed-`m` first-moment threshold `K := K_gnm n (m n) (1 / ω n)`, the chromatic number `χ(G(n, m(n)))`
is concentrated on `{K, K + 1}` with probability tending to `1`! -/
theorem main_thm_1_1_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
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
  have hsm := unified_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have hlo_lim : Tendsto (fun n : ℕ => 1 - 1 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10, hm_le, hm_lo, hm_hi, hsm, hlog_big,
      hω_top.eventually_ge_atTop (4 : ℝ)] with n hn hmn _ _ hsm_n hlog hω4
    set K_M := K_gnm n (m n) (1 / ω n)
    set K_lo := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hpn_eq : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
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
    have hlo_prob : 1 - 1 / ω n ≤ gnmProb n (m n) (fun G => (K_M : ℕ∞) ≤ G.chromaticNumber) :=
      gnmProb_chromaticNumber_ge_K_gnm (by omega) hmn (by positivity) ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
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
        (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n (m n) (fun G => G.chromaticNumber ≤ ((K_lo + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := m n) A hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
          / gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]
        linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring
      rw [heq]; exact le_trans hinv hpz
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

/-- **UNCONDITIONAL FULL-RANGE FIXED-`m` LAW OF LARGE NUMBERS FOR TAME COLORINGS:**
For every `ε ∈ (0, 2)`, `δ > 0`, and `m(n) / C(n, 2) ∈ [n^{-2/3} (log n)^2, (2 - ε) / log n]`,
`P_{G(n, m(n))}(|Y_tame(K_lo + 1) / E[Y_tame(K_lo + 1)] - 1| ≥ δ) → 0`! -/
theorem main_lln_gnm {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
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
  have hsm := unified_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hhi_lim : Tendsto (fun n : ℕ => (1 / δ ^ 2) * (3 / Real.log (n : ℝ))) atTop (nhds 0) := by
    have h3 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h4 := h3.const_mul (1 / δ ^ 2)
    rwa [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards with n; exact gnmProb_nonneg n (m n) _
  · filter_upwards [eventually_ge_atTop 10, hm_le, hsm, hω_top.eventually_ge_atTop (1 : ℝ)] with n hn hmn hsm_n hω1
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have hpn : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
      rw [hpn, sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω1]) (Real.sqrt_nonneg _)
    obtain ⟨hEpos, hrat⟩ := hsm_n (m n) hmn hwin_m
    have hch := gnmProb_chebyshev_ratio_lln hmn _ hEpos hδ
    exact le_trans hch (mul_le_mul_of_nonneg_left (by linarith only [hrat]) (by positivity))

/-- **UNCONDITIONAL FULL-RANGE QUIET-PLANTING TOTAL-VARIATION CONTIGUITY IN `G(n, m)`:**
Across the ENTIRE range `n^{-2/3} (log n)^2 ≤ m(n) / C(n, 2) ≤ (2 - ε) / log n`, the size-biased
planted tame-coloring law on `graphsWithEdges n (m n)` is asymptotically indistinguishable in total
variation from uniform `G(n, m(n))` (`TV(Q_planted, Unif(G(n, m(n)))) → 0`)! -/
theorem main_quiet_planting_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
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
  have hsm := unified_second_moment_asymptotic hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub
  have hhi_lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt (3 / Real.log (n : ℝ))) atTop (nhds 0) := by
    have h3 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (3 / Real.log (n : ℝ))) atTop (nhds 0) := by
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
      rwa [Real.sqrt_zero] at h4
    simpa using hsq.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · filter_upwards [eventually_ge_atTop 10, hm_le, hsm, hω_top.eventually_ge_atTop (1 : ℝ)] with n hn hmn hsm_n hω1
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n))
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have hpn : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
      rw [hpn, sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω1]) (Real.sqrt_nonneg _)
    obtain ⟨hEpos, hrat⟩ := hsm_n (m n) hmn hwin_m
    have htv := gnm_quiet_planting_tv_le_half_sqrt_sm hmn _ hEpos
    exact le_trans htv (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hrat])) (by norm_num))

/-- Upper-rounded lower edge-count window endpoint
`M_ceil n p ω := ⌈max 0 (p * C(n, 2) - ω * √(p(1-p) C(n, 2)))⌉₊`,
matching `min 𝓜 = ⌈p N - r⌉` whenever `p N ≥ r`. -/
noncomputable def M_ceil (n : ℕ) (p ω : ℝ) : ℕ :=
  Nat.ceil (max 0 (p * (n.choose 2 : ℝ) - ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ))))

/-- **UNCONDITIONAL COMMON-CENTER THEOREM 1.1(a) FOR BOTH `G(n, p)` AND `G(n, ⌊p C(n, 2)⌋)`:**
Directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, at the SINGLE
common first-moment threshold `K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)` evaluated at the
upper-rounded window minimum `C = ⌈max 0 (p N - r)⌉`, BOTH `χ(G(n, p(n)))` and
`χ(G(n, ⌊p(n) C(n, 2)⌋))` concentrate simultaneously on `{K, K + 1}` with probability tending to `1`. -/
theorem main_thm_1_1a_common_center {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) ∧
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnmProb n m (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have hsm := unified_second_moment_asymptotic hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have hpos : 0 < (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
      have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
      positivity
    exact lt_of_lt_of_le hpos hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog)
    linarith only [hhi, h1]
  have h1_sub : Tendsto (fun n : ℕ => 1 - 1 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  have hwindow_bound : ∀ᶠ n : ℕ in atTop,
      let K_C := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        1 - 1 / ω n - δ n / (1 + δ n)
          ≤ gnmProb n M (fun G =>
              G.chromaticNumber = (K_C : ℕ∞) ∨ G.chromaticNumber = ((K_C + 1 : ℕ) : ℕ∞)) := by
    filter_upwards [eventually_ge_atTop 10, hsm, hlog_big,
      hω_top.eventually_ge_atTop (4 : ℝ)] with n hn hsm_n hlog hω4
    dsimp only
    intro M hM_le hM_win
    set K_lo := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    set K_C := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
    set K_M := K_gnm n M (1 / ω n)
    have hMlo_le_C : M_minus n (p n) (ω n) ≤ M_ceil n (p n) (ω n) := Nat.floor_le_ceil _
    have hMC_le_M : M_ceil n (p n) (ω n) ≤ M := by
      unfold M_ceil
      refine Nat.ceil_le.mpr (max_le (Nat.cast_nonneg M) ?_)
      linarith only [(abs_le.mp hM_win).1]
    have hη1 : 1 / ω n ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
    have hK_lo_C : K_lo ≤ K_C := K_gnm_monotone_m (by omega) hMlo_le_C (le_trans hMC_le_M hM_le) hη1
    have hK_C_M : K_C ≤ K_M := K_gnm_monotone_m (by omega) hMC_le_M hM_le hη1
    have hlo_prob : 1 - 1 / ω n ≤ gnmProb n M (fun G => (K_C : ℕ∞) ≤ G.chromaticNumber) :=
      le_trans (gnmProb_chromaticNumber_ge_K_gnm (by omega) hM_le (by positivity) hη1)
        (gnmProb_mono n M fun G hG => le_trans (by exact_mod_cast hK_C_M) hG)
    obtain ⟨hEpos, hrat⟩ := hsm_n M hM_le hM_win
    set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    set q_M : ℝ := -Real.log (1 - p_M)
    set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log ((K_lo + 1 : ℕ) : ℝ) / q_M)
    set L2_cap : ℝ := 2 * ((K_lo + 1 : ℕ) : ℝ) / q_M
    set A := tameColorings n (K_lo + 1) t_cap L2_cap
    change 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) at hEpos
    change gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
        / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + δ n at hrat
    have hEX2_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hden_pos : (0 : ℝ) < ((n.choose 2).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le)
      have hsum0 : ∑ G ∈ graphsWithEdges n M, (coloringSubsetCount A G : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n M (fun G => G.chromaticNumber ≤ ((K_C + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := M) A hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
          / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]
        linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by
        field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring
      rw [heq]
      exact le_trans (le_trans hinv hpz)
        (gnmProb_mono n M fun G hG => le_trans hG (by exact_mod_cast (Nat.add_le_add_right hK_lo_C 1)))
    have hunion := gnmProb_union_le n M
      (fun G => ¬ (K_C : ℕ∞) ≤ G.chromaticNumber)
      (fun G => ¬ G.chromaticNumber ≤ ((K_C + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hM_le, gnmProb_compl hM_le] at hunion
    have hcompl := gnmProb_compl hM_le (fun G => G.chromaticNumber = (K_C : ℕ∞) ∨ G.chromaticNumber = ((K_C + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n M (fun G => ¬ (G.chromaticNumber = (K_C : ℕ∞) ∨ G.chromaticNumber = ((K_C + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n M (fun G => ¬ (K_C : ℕ∞) ≤ G.chromaticNumber ∨ ¬ G.chromaticNumber ≤ ((K_C + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n M fun G hnot => ?_
      by_contra hboth; push Not at hboth; apply hnot
      cases h : G.chromaticNumber with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_C + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_C ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_C + 1 := by exact_mod_cast hboth.2
        have hcases : a = K_C ∨ a = K_C + 1 := by omega
        rcases hcases with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  constructor
  · have hwin := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
    have hlo_lim : Tendsto
        (fun n : ℕ => (1 - 1 / ω n - δ n / (1 + δ n))
          * gnpProb n (p n) (fun G =>
              |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
                ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
        atTop (nhds 1) := by simpa using h1_sub.mul hwin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hwindow_bound] with n hp_pos hp_lt1 hwb
      set K_C := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      set W : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      rw [gnpProb_eq_sum_gnmProb n (p n) (fun G => G.chromaticNumber = (K_C : ℕ∞) ∨
            G.chromaticNumber = ((K_C + 1 : ℕ) : ℕ∞)),
          gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) :=
        gnpProb_nonneg hp_pos.le hp_lt1.le _
      by_cases hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      · have hind : gnmProb n M W = 1 := by
          rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
          refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
        rw [hind, mul_one]
        have hmul := mul_le_mul_of_nonneg_left (hwb M hM_le hMW) hwt_nn
        linarith only [hmul]
      · have hind : gnmProb n M W = 0 := by
          rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun G hG => ?_
          have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          have hnot : ¬ W G := by dsimp only [W]; rwa [hcard]
          simp [hnot]
        rw [hind, mul_zero, mul_zero]
        exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
    · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
      exact gnpProb_le_one hp_pos.le hp_lt1.le _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 10, hp0, hp1, hp_lo, hp_hi, hlog_big,
        hω_top.eventually_ge_atTop (4 : ℝ), hwindow_bound] with n hn hp_pos hp_lt1 hlo hhi hlog hω4 hwb
      set m := Nat.floor (p n * (n.choose 2 : ℝ))
      have hm_le : m ≤ n.choose 2 :=
        Nat.floor_le_of_le (by nlinarith only [hp_lt1, Nat.cast_nonneg (α := ℝ) (n.choose 2)])
      have hm_dev_le_one : |(m : ℝ) - p n * (n.choose 2 : ℝ)| ≤ 1 := by
        have hfl_le : (m : ℝ) ≤ p n * (n.choose 2 : ℝ) :=
          Nat.floor_le (mul_nonneg hp_pos.le (Nat.cast_nonneg _))
        have hlt_fl : p n * (n.choose 2 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        exact abs_le.mpr ⟨by linarith only [hlt_fl], by linarith only [hfl_le]⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hN_ge_n_nat : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have hmul : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        omega
      have hN_ge_n : (n : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hN_ge_n_nat
      have hp_le_half : p n ≤ 1 / 2 := by
        have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
          le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog)
        linarith only [hhi, h1]
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) := by
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hsp]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      have hvar_ge1 : 1 ≤ p n * (1 - p n) * (n.choose 2 : ℝ) := by
        have hlog_sq : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog]
        have hpn_ge : (100 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by
          have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ p n * (n.choose 2 : ℝ) := by
            have hnn : 0 ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by positivity
            calc
              (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ)
                  ≤ p n * (n : ℝ) := mul_le_mul_of_nonneg_right hlo hn_pos.le
              _ ≤ p n * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hN_ge_n hp_pos.le
          have h2 : (100 : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := by
            have h3 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ)
                = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by ring
            rw [h3]
            nlinarith only [hpow_ge1, hlog_sq]
          linarith only [h1, h2]
        nlinarith only [hpn_ge, hp_le_half]
      have hwin_m : |(m : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := Real.sqrt_le_sqrt hvar_ge1
        nlinarith only [hm_dev_le_one, hsqrt_ge1, hω4]
      exact hwb m hm_le hwin_m
    · filter_upwards [hp1] with n hp_lt1
      have hm_le : Nat.floor (p n * (n.choose 2 : ℝ)) ≤ n.choose 2 :=
        Nat.floor_le_of_le (by nlinarith only [hp_lt1, Nat.cast_nonneg (α := ℝ) (n.choose 2)])
      exact gnmProb_le_one hm_le _

end ChiGnpE2E
