module

public import ChiGnpE2E.Theorem11cAnd14bGnp
import Mathlib.Tactic

/-!
# Paper 13 — Theorem 1.1(c) (Logarithmic Densities) & Theorem 1.4(b) (Equitable `G(n, p)`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Completes the remaining three flagship `G(n, p)` almost-everywhere one-point concentration theorems:
1. **`main_thm_1_1c_gnp_ae_one_point_log`** (Theorem 1.1(c) for `p(n) = c / (log n)^α`,
   `α > 1, c > 0` or `α = 1, 0 < c < 2`): bad proportion `O(1 / log N₀)`.
2. **`main_thm_1_4b_equitable_gnp_ae_one_point_poly`** (Theorem 1.4(b) in `G(n, p)` for
   `p(n) = n^{-β}`, `0 < β < 2/3`): resolves equitable remainder oscillations via Regime A
   (`1/2 ≤ β < 2/3`) and Regime B (`0 < β < 1/2`), giving bad proportion `O_β(1 / log N₀)`.
3. **`main_thm_1_4b_equitable_gnp_ae_one_point_log`** (Theorem 1.4(b) in `G(n, p)` for
   `p(n) = c / (log n)^α`, `α > 1, c > 0` or `α = 1, 0 < c < 2`): resolves remainder oscillations
   via Regime C, giving bad proportion `O(1 / log s₀(N₀))` where `s₀(n) := n / K_eq(n, p(n))`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Elementary Helper Lemmas for `c / (log n)^α` and Binomial Coefficient Bounds -/

/-- `k.choose r ≤ 2 ^ k` for all `k, r : ℕ`. -/
lemma nat_choose_le_two_pow (k r : ℕ) : k.choose r ≤ 2 ^ k := by
  by_cases hr : r ≤ k
  · have hsum := Nat.sum_range_choose k
    have hmem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.single_le_sum (f := fun i => k.choose i) (fun _ _ => Nat.zero_le _) hmem) (le_of_eq hsum)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Asymptotic density bounds for `p(n) = c / (log n)^α` when `(1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2)`:
with `ε := if 1 < α then 1 else (2 - c) / 2`, we have `0 < ε < 2`, `p(n) ≥ n^{-2/3} (log n)^2`,
`p(n) ≤ (2 - ε) / log n`, and `n * p(n) ≥ 4` eventually! -/
lemma log_density_eventually_in_range {α c : ℝ}
    (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2)) :
    let p : ℕ → ℝ := fun n => c / (Real.log (n : ℝ)) ^ α
    let ε : ℝ := if 1 < α then 1 else (2 - c) / 2
    1 ≤ α ∧ 0 < c ∧ 0 < ε ∧ ε < 2 ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n) ∧
    (∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) * p n) := by
  intro p ε
  have hα1 : 1 ≤ α := by rcases hreg with ⟨h1, _⟩ | ⟨rfl, _, _⟩ <;> linarith
  have hc0 : 0 < c := by rcases hreg with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have hε_bounds : 0 < ε ∧ ε < 2 := by
    dsimp only [ε]; rcases hreg with ⟨h1, _⟩ | ⟨rfl, h1, h2⟩
    · simp only [h1, ↓reduceIte]; norm_num
    · have hnot : ¬ (1 < (1 : ℝ)) := lt_irrefl 1
      simp only [hnot, ↓reduceIte]; constructor <;> linarith
  have hpow_nat : ∃ m : ℕ, α + 2 ≤ (m : ℝ) := ⟨Nat.ceil (α + 2), Nat.le_ceil _⟩
  rcases hpow_nat with ⟨m, hm⟩
  have hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n := by
    have hlim := tendsto_log_pow_div_rpow_zero m (by norm_num : (0 : ℝ) < 2 / 3)
    filter_upwards [eventually_ge_atTop 10, tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ),
      hlim.eventually (Iic_mem_nhds hc0)] with n hn hlog1 hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
    have h1 : (Real.log (n : ℝ)) ^ m ≤ c * (n : ℝ) ^ (2 / 3 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hle
    have h2 : (Real.log (n : ℝ)) ^ (α + 2) ≤ (Real.log (n : ℝ)) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 hm
    have h3 : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ α = (Real.log (n : ℝ)) ^ (α + 2) := by
      rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
    have h4 : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ α ≤ c * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith only [h1, h2, h3]
    dsimp only [p]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos α), mul_assoc,
      Real.rpow_neg hn_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith only [h4, mul_comm ((n : ℝ) ^ (2 / 3 : ℝ)) c]
  have hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ) := by
    rcases hreg with ⟨hαgt, _⟩ | ⟨rfl, _, hc2⟩
    · have hε_eq : ε = 1 := by dsimp only [ε]; simp only [hαgt, ↓reduceIte]
      rw [hε_eq]
      have htop : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (α - 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith only [hαgt])).comp tendsto_log_nat_atTop
      filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ),
        htop.eventually_ge_atTop c] with n hlog1 hge
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
      dsimp only [p]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos α) hlog_pos]
      have hsp : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (α - 1) = (Real.log (n : ℝ)) ^ α := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hge hlog_pos.le
      norm_num; linarith only [hmul, hsp, mul_comm c (Real.log (n : ℝ))]
    · have hε_eq : ε = (2 - c) / 2 := by
        dsimp only [ε]; have hnot : ¬ (1 < (1 : ℝ)) := lt_irrefl 1; simp only [hnot, ↓reduceIte]
      rw [hε_eq]
      filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ)] with n hlog1
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
      dsimp only [p]; rw [Real.rpow_one]
      exact div_le_div_of_nonneg_right (by linarith only [hc2]) hlog_pos.le
  have hnp4 : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) * p n := by
    filter_upwards [eventually_ge_atTop 1000, tendsto_log_nat_atTop.eventually_ge_atTop (2 : ℝ), hp_lo] with n hn hlog2 hlo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    have hsp : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hlo hn_pos.le
    have hrew : (n : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) = (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [← mul_assoc, hsp]
    have hl4 : (4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog2]
    nlinarith only [h1, hrew, hn13, hl4]
  exact ⟨hα1, hc0, hε_bounds.1, hε_bounds.2, hp_lo, hp_hi, hnp4⟩

/-! ### Part 2: Theorem 1.1(c) for Logarithmic Densities `p(n) = c / (log n)^α` -/

set_option maxHeartbeats 800000 in
/-- **THEOREM 1.1(c) (LOGARITHMIC DENSITIES `p(n) = c / (log n)^α`):**
For fixed `α > 1, c > 0` or `α = 1, 0 < c < 2`, and `ω(n) → ∞` with `ω(n) ≤ log n` and
`ω(n) * √(p(n)) → 0` (e.g. `ω(n) = min(log log n, p(n)^{-1/4})`), there exists a natural-density-1
set `S ⊆ ℕ` with exceptional proportion `O(1 / log N₀)` on `[1, N₀]` along which
`P_{G(n, p(n))}(χ(G) = K(n, p(n))) → 1`! -/
theorem main_thm_1_1c_gnp_ae_one_point_log {α c : ℝ}
    (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2))
    (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log (n : ℝ)) ^ α)) atTop (nhds 0)) :
    let p : ℕ → ℝ := fun n => c / (Real.log (n : ℝ)) ^ α
    ∃ S : Set ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S →
        1 - δ ≤ gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
        (((Finset.Icc 1 N₀).filter (fun n => n ∉ S)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (N₀ : ℝ)) := by
  intro p
  obtain ⟨hα1, hc0, hε0, hε2, hp_lo, hp_hi, hnp4⟩ := log_density_eventually_in_range hreg
  set ε : ℝ := if 1 < α then 1 else (2 - c) / 2
  set S := goodSetGnpChi p ω
  have hred := gnp_one_point_reduction hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hωp_zero
  refine ⟨S, hred.1, ?_⟩
  have hlog_req : ∀ᶠ n : ℕ in atTop,
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (max (100 : ℝ) (100 * α + 2000)) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      10000 ≤ n ∧
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (max (100 : ℝ) (100 * α + 2000)) ≤ Real.log (n : ℝ) ∧
      (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n ∧
      p n ≤ (2 - ε) / Real.log (n : ℝ) ∧ 4 ≤ (n : ℝ) * p n ∧
      4 ≤ ω n ∧ ω n ≤ Real.log (n : ℝ) ∧ ω n * Real.sqrt (p n) ≤ 1 / 100 ∧
      (n ∉ S →
        let k := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
         Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 10000, hlog_req,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 : ℝ) ^ 6),
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hp_lo, hp_hi, hnp4, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hred.2.1] with
      n hn hlog hn001 hlog2r hlo hhi hnp hω4 hωhi hωp hbad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact ⟨hn, hlog, hn001, (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r, hlo, hhi, hnp, hω4, hωhi, hωp, hbad⟩
  rw [Filter.eventually_atTop] at hall_ev
  rcases hall_ev with ⟨M₀, hM₀⟩
  refine ⟨100000, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max ((M₀ + 2) ^ 2) 100000, fun N₀ hN₀ => ?_⟩
  have hM₀_lt : M₀ < Nat.sqrt N₀ := by
    have h1 : (M₀ + 2) ^ 2 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have h2 : M₀ + 2 ≤ Nat.sqrt N₀ := (Nat.le_sqrt).mpr (by nlinarith only [h1])
    omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN₀; omega)
  have hlogN₀_ge : (10 : ℝ) ^ 12 ≤ Real.log (N₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (hM₀ N₀ (by have h1 := le_trans (le_max_left _ _) hN₀; nlinarith only [h1])).2.1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by linarith only [hlogN₀_ge]
  have hdyad := dyadic_bad_count_le (B := fun n => n ∉ S) (N₀ := N₀) (m_lo := Nat.sqrt N₀)
    (C := 40000) (G := Real.log (N₀ : ℝ)) (by norm_num) hlogN₀_pos ?_
  · have hsq_le : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) / Real.log (N₀ : ℝ) := by
      have hsq : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN₀_pos.le, sq]; exact_mod_cast Nat.sqrt_le N₀
      have hlog_sq : Real.log (N₀ : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        have ha : Real.log (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hN₀_pos] at h; linarith
        have hb : 4 ≤ (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (N₀ : ℝ) := by norm_num; exact_mod_cast (show 256 ≤ N₀ by have := le_trans (le_max_right _ _) hN₀; omega)
          have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        have hsp : (N₀ : ℝ) ^ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N₀ : ℝ) := by
          rw [← Real.rpow_add hN₀_pos, Real.sqrt_eq_rpow]; norm_num
        nlinarith only [ha, hb, hsp, Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ)]
      rw [le_div_iff₀ hlogN₀_pos]
      have h1 := mul_le_mul hsq hlog_sq hlogN₀_pos.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hN₀_pos.le] at h1
    rw [div_le_iff₀ hN₀_pos]
    have hcoeff : 80001 * (N₀ : ℝ) / Real.log (N₀ : ℝ) ≤ 100000 / Real.log (N₀ : ℝ) * (N₀ : ℝ) := by
      rw [show 100000 / Real.log (N₀ : ℝ) * (N₀ : ℝ) = 100000 * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hN₀_pos]) hlogN₀_pos.le
    linarith only [hdyad, hsq_le, hcoeff,
      show (N₀ : ℝ) / Real.log (N₀ : ℝ) + 2 * 40000 * (N₀ : ℝ) / Real.log (N₀ : ℝ) = 80001 * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
  · intro a b ha_gt hab hb_le hb2a
    have ha_ge : M₀ ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloga_req := (hM₀ a ha_ge).2.1
    have hloga_ge : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hloga_req
    have hloga_α : 100 * α + 2000 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hloga_req
    have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hloga_ge]
    have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
    have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
    have hlogb_le2a : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
      have h1 : Real.log (b : ℝ) ≤ Real.log (2 * (a : ℝ)) := Real.log_le_log hb_pos (by exact_mod_cast hb2a)
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogN₀_le3a : Real.log (N₀ : ℝ) ≤ 3 * Real.log (a : ℝ) := by
      have hN₀_le_a2 : (N₀ : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : N₀ < (Nat.sqrt N₀ + 1) ^ 2 := Nat.lt_succ_sqrt' N₀
        exact_mod_cast (show N₀ ≤ a ^ 2 by nlinarith only [hnat, ha_gt])
      have h1 := Real.log_le_log hN₀_pos hN₀_le_a2
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hloga_pos]
    set q_b : ℝ := -Real.log (1 - p b)
    have hpb_pos : 0 < p b := div_pos hc0 (Real.rpow_pos_of_pos hlogb_pos α)
    have hpb_le14 : p b ≤ 1 / 4 := by
      have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
      have h2 : (2 - ε) / Real.log (b : ℝ) ≤ 2 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le
      have h3 : 2 / Real.log (b : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogb_pos (by norm_num)]; linarith only [hloga_ge, hlogb_ge]
      linarith only [h1, h2, h3]
    have hqb_pos : 0 < q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14]), hpb_pos]
    set K_max : ℕ := Nat.ceil (4 * (b : ℝ) * q_b / Real.log (a : ℝ))
    set s_max : ℝ := 12 * Real.log (b : ℝ) / q_b
    have hsmax_pos : 0 < s_max := by dsimp only [s_max]; positivity
    have hqn_mono_step : ∀ x, a ≤ x → x < b →
        (x : ℝ) * (-Real.log (1 - p x)) ≤ ((x + 1 : ℕ) : ℝ) * (-Real.log (1 - p (x + 1))) := by
      intro x hxa hxb
      have hxM : M₀ ≤ x := le_trans ha_ge hxa
      obtain ⟨hx10, hlogx_req, _, _, _, hxhi, hxnp, _, _, _, _⟩ := hM₀ x hxM
      have hlogx12 : (10 : ℝ) ^ 12 ≤ Real.log (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogx_req
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith only [hlogx12]
      have hlogx_ge : max 100 (4 * α) ≤ Real.log (x : ℝ) := by
        have ha1 := le_trans (le_max_right _ _) hlogx_req
        exact max_le (le_trans (le_max_left _ _) ha1) (by have := le_trans (le_max_right _ _) ha1; linarith)
      have hpx4 : p x ≤ 1 / 4 := by
        have h1 : (2 - ε) / Real.log (x : ℝ) ≤ 2 / Real.log (x : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogx_pos.le
        have h2 : 2 / Real.log (x : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogx_pos (by norm_num)]; linarith only [hlogx12]
        linarith only [hxhi, h1, h2]
      exact (log_seq_step_bounds hα1 hc0 hx10 hlogx_ge hpx4 hxnp).2.2.2
    have hn_prop : ∀ n ∈ Finset.Icc a b,
        let k := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        1 ≤ k ∧ k ≤ K_max ∧ (n : ℝ) / (k : ℝ) ≤ s_max ∧
        |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ) := by
      intro n hn_mem
      have hnb := Finset.mem_Icc.mp hn_mem
      have ha_n : M₀ ≤ n := le_trans ha_ge hnb.1
      obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n ha_n
      have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
      dsimp only at hloc
      obtain ⟨_, _, _, _, _, hK1, hK_Keq, _, _, hK_qs, _, hKeq_ub, hsK_ub, _⟩ := hloc
      have hnq_le_bq : (n : ℝ) * (-Real.log (1 - p n)) ≤ (b : ℝ) * q_b := by
        have haux : ∀ y, n ≤ y → y ≤ b → (n : ℝ) * (-Real.log (1 - p n)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
          intro y hny hyb
          induction y, hny using Nat.le_induction with
          | base => exact le_rfl
          | succ y hny' ih => exact le_trans (ih (by omega)) (hqn_mono_step y (by omega) (by omega))
        exact haux b hnb.2 le_rfl
      have hloga_le_n : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hnb.1)
      have hlogn_le_b : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hnb.2)
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hloga_pos hloga_le_n
      have hqp_ge_qb : q_b ≤ -Real.log (1 - p n) := by
        have hpb_le_pn : p b ≤ p n := by
          dsimp only [p]
          exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogn_pos α)
            (Real.rpow_le_rpow hlogn_pos.le hlogn_le_b (by linarith only [hα1]))
        have hpn4 : p n ≤ 1 / 4 := by
          have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
          have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hloga_ge, hloga_le_n]
          linarith only [hphi, h1, h2]
        dsimp only [q_b]; linarith [Real.log_le_log (show 0 < 1 - p n by linarith only [hpn4]) (by linarith only [hpb_le_pn] : 1 - p n ≤ 1 - p b)]
      have hk_le_Kmax : K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) ≤ K_max := by
        have h1 : (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) :=
          le_trans (by exact_mod_cast hK_Keq)
            (le_trans hKeq_ub (div_le_div₀ (by positivity) (by linarith only [hnq_le_bq]) hloga_pos hloga_le_n))
        have h2 : (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ (K_max : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hs_le_smax : (n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ s_max := by
        dsimp only [s_max]
        have h1 : 6 * Real.log (n : ℝ) / (-Real.log (1 - p n)) ≤ 6 * Real.log (b : ℝ) / q_b :=
          div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb
        have hpos : 0 < Real.log (b : ℝ) / q_b := div_pos hlogb_pos hqb_pos
        linarith only [hsK_ub, h1, hpos, show 12 * Real.log (b : ℝ) / q_b = 6 * Real.log (b : ℝ) / q_b + 6 * (Real.log (b : ℝ) / q_b) by ring]
      have hqs_a := le_trans hK_qs (div_le_div_of_nonneg_left (by norm_num) hloga_pos hloga_le_n)
      exact ⟨hK1, hk_le_Kmax, hs_le_smax, hqs_a⟩
    set B_blk := (Finset.Icc a b).filter (fun n => n ∉ S)
    have hpart : B_blk.card ≤ ∑ k ∈ Finset.Icc 1 K_max,
        (B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card := by
      have hsub : B_blk ⊆ (Finset.Icc 1 K_max).biUnion (fun k => B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)) := by
        intro n hn
        have hp := hn_prop n (Finset.mem_filter.mp hn).1
        exact Finset.mem_biUnion.mpr ⟨K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
          Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hfiber : ∀ k ∈ Finset.Icc 1 K_max,
        ((B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ 100 * s_max / Real.log (a : ℝ) := by
      intro k hk_mem
      set S_k := B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
      by_cases hne : S_k.Nonempty
      · set n₁ := S_k.min' hne
        set n₂ := S_k.max' hne
        have hn1_mem := Finset.min'_mem S_k hne
        have hn2_mem := Finset.max'_mem S_k hne
        have hn1_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1_mem).1).1
        have hn2_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2_mem).1).1
        have hn12 : n₁ ≤ n₂ := Finset.min'_le S_k n₂ hn2_mem
        have hk_eq1 : K_gnm n₁ (M_ceil n₁ (p n₁) (ω n₁)) (1 / ω n₁) = k := (Finset.mem_filter.mp hn1_mem).2
        have hk_eq2 : K_gnm n₂ (M_ceil n₂ (p n₂) (ω n₂)) (1 / ω n₂) = k := (Finset.mem_filter.mp hn2_mem).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hqs_Icc : ∀ n, n₁ ≤ n → n ≤ n₂ →
            |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
              ≤ 215 / Real.log (a : ℝ) := by
          refine qs_close_on_Icc_of_endpoint_close (p := p) (a := a) (n₁ := n₁) (n₂ := n₂) (k := k)
            (hM₀ a ha_ge).1 hloga_ge hn1_ab.1 hn12 hk1 ?_ ?_ ?_ ?_
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have hlogn_ge : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM₀ n hnM).2.1
            have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge]
            have h1 := (hM₀ n hnM).2.2.2.2.2.1
            have h2 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h3 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn_ge]
            exact ⟨div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α), by linarith only [h1, h2, h3]⟩
          · intro n hn1 hn2; exact hqn_mono_step n (le_trans hn1_ab.1 hn1) (lt_of_lt_of_le hn2 hn2_ab.2)
          · have h := (hn_prop n₁ (Finset.mem_Icc.mpr hn1_ab)).2.2.2; rwa [hk_eq1] at h
          · have h := (hn_prop n₂ (Finset.mem_Icc.mpr hn2_ab)).2.2.2; rwa [hk_eq2] at h
        have hk_bounds1 : (n₁ : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧ k ≤ n₁ := by
          have hn1M : M₀ ≤ n₁ := le_trans ha_ge hn1_ab.1
          obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n₁ hn1M
          have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          dsimp only at hloc; rw [hk_eq1] at hloc
          exact ⟨hloc.2.2.2.2.1, le_trans hloc.2.2.2.2.2.2.1 hloc.2.2.2.2.2.2.2.1⟩
        have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (a : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h1; rwa [Real.log_rpow ha_pos] at this
        let f : ℕ → ℝ := fun n => Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k)
        have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
          intro n hn
          have hn_B := (Finset.mem_filter.mp hn).1
          have hkn_eq : K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
          have hn_ab := (Finset.mem_filter.mp hn_B).1
          have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2.2 (Finset.mem_filter.mp hn_B).2
          dsimp only at hbad; rw [hkn_eq] at hbad
          have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
          · dsimp only [f]; linarith only [hbad.1, hs_le, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
          · dsimp only [f]; linarith only [hbad.2, hs_le]
        have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → f (n + 1) ≤ f n - (1 / 6 : ℝ) * Real.log (a : ℝ) := by
          intro n hn1 hn2
          have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
          have hn1M : M₀ ≤ n + 1 := by omega
          obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, hnp, hω4, hωhi, hωp, _⟩ := hM₀ n hnM
          obtain ⟨hn1_10, hlogn1_req, hn1_001, hlog2_1, hplo1, hphi1, _, hω4_1, hωhi_1, hωp_1, _⟩ := hM₀ (n + 1) hn1M
          have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_req
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
          have hlogn1_12 : (10 : ℝ) ^ 12 ≤ Real.log ((n + 1 : ℕ) : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn1_req
          have hloc_n := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          have hloc_n1 := gnp_threshold_m0_bounds hε0 hε2 hn1_10 (le_trans (le_max_left _ _) hlogn1_req) hn1_001 hlog2_1 hplo1 hphi1 hω4_1 hωhi_1 hωp_1
          dsimp only at hloc_n hloc_n1
          set m := Nat.floor (p n * (n.choose 2 : ℝ))
          set m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
          have hpn4 : p n ≤ 1 / 4 := by
            have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h1, h2]
          have hlogn_ge : max 100 (4 * α) ≤ Real.log (n : ℝ) := by
            have ha1 := le_trans (le_max_right _ _) hlogn_req
            exact max_le (le_trans (le_max_left _ _) ha1) (by have := le_trans (le_max_right _ _) ha1; linarith)
          have hlogseq := log_seq_step_bounds hα1 hc0 hn10 hlogn_ge hpn4 hnp
          dsimp only at hlogseq
          have hqs1_cl : |(-Real.log (1 - (m₁ : ℝ) / ((n + 1).choose 2 : ℝ))) * (((n + 1 : ℕ) : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc (n + 1) (by omega) hn2) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hqs_cl : |(-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc n hn1 hn2.le) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hm_close : (m₁ : ℝ) ≤ 2 * (m : ℝ) := by
            have hm1_le : (m₁ : ℝ) ≤ p (n + 1) * ((n + 1).choose 2 : ℝ) := Nat.floor_le (by positivity)
            have hp1_le : p (n + 1) ≤ p n := by
              dsimp only [p]
              exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogn_pos α)
                (Real.rpow_le_rpow hlogn_pos.le (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)) (by linarith only [hα1]))
            have hN1_le : ((n + 1).choose 2 : ℝ) ≤ (3 / 2 : ℝ) * (n.choose 2 : ℝ) := by
              rw [choose_two_cast, choose_two_cast]; push_cast
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              nlinarith only [hnR]
            have hm_ge : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (m : ℝ) := by
              have hlt := Nat.sub_one_lt_floor (p n * (n.choose 2 : ℝ))
              have hpN : (10 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by
                have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                  rw [choose_two_cast]
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith only [hnR]
                have hnp1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith only [hN_ge, hnR]
                have hpn_pos : 0 < p n := div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)
                have h1 := mul_le_mul_of_nonneg_left hnp1 hpn_pos.le
                have h2 : (4 : ℝ) ≤ p n * (n : ℝ) := by linarith only [hnp, mul_comm (n : ℝ) (p n)]
                have hN_ge2 : 4 * (n : ℝ) ≤ (n.choose 2 : ℝ) := by
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith only [hN_ge, hnR]
                have h3 := mul_le_mul_of_nonneg_left hN_ge2 hpn_pos.le
                linarith only [h3, h2, show p n * (4 * (n : ℝ)) = 4 * (p n * (n : ℝ)) by ring]
              linarith only [hlt, hpN]
            have h1 := mul_le_mul hp1_le hN1_le (by positivity) (by positivity)
            nlinarith only [hm1_le, h1, hm_ge]
          have hstep := Z_all_gnm_succ_n_le hε0 hε2 hn10 hk1 (le_trans hk_bounds1.2 hn1)
            hloc_n.1 hlogseq.2.2.1 hloc_n1.2.1 (le_trans (le_max_left _ _) hlogn_req) hn001
            hloc_n1.2.2.1 hloc_n1.2.2.2.1 hloc_n.2.2.2.1 hqs1_cl hm_close
          dsimp only at hstep
          have hZ_pos_both : 0 < Z_all_gnm n m k ∧ 0 < Z_all_gnm (n + 1) m₁ k := by
            have hFm_le : ∀ j mj : ℕ, 10000 ≤ j → k ≤ j → (j : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) →
                (mj : ℝ) / (j.choose 2 : ℝ) ≤ 1 / 4 → equitableMonoPairs j k + mj ≤ j.choose 2 := by
              intro j mj hj10 hkj hkj_lo hpmj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hN_ge : (j : ℝ) ^ 2 / 4 ≤ (j.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
                nlinarith only [hjR]
              have hN_pos : (0 : ℝ) < (j.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := j) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha : (20 : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ j by omega)
                  have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
                linarith only [h1, hkj_lo]
              have hs_le : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / 10 := div_le_div_of_nonneg_left hj_pos.le (by norm_num) hk10
              have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
              have hF_le : (equitableMonoPairs j k : ℝ) ≤ (j.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hjR, hN_ge, hj_pos]
              have hm_le : (mj : ℝ) ≤ (j.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpmj]
              exact_mod_cast (show ((equitableMonoPairs j k + mj : ℕ) : ℝ) ≤ (j.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
            have hn1_pos' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
            have hk_n : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have ha := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n ≤ 2 * n₁ by omega) : (n : ℝ) ≤ 2 * (n₁ : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
              have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [ha, h2, hk_bounds1.1, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
            have hk_n1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have ha := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n₁ by omega) : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n₁ : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
              have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [ha, h2, hk_bounds1.1, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
            have hpm_4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n.2.2.2.1
              have h2 : (2 - ε / 2) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
              have h3 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
              linarith only [h1, h2, h3]
            have hpm1_4 : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n1.2.2.2.1
              have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hlogn1_12]
              have h2 : (2 - ε / 2) / Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 / Real.log ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn1_pos.le
              have h3 : 2 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn1_pos (by norm_num)]; linarith only [hlogn1_12]
              linarith only [h1, h2, h3]
            exact ⟨(Z_eq_and_all_gnm_pos hk1 (hFm_le n m hn10 (le_trans hk_bounds1.2 hn1) hk_n hpm_4)).2,
              (Z_eq_and_all_gnm_pos hk1 (hFm_le (n + 1) m₁ hn1_10 (by omega) hk_n1 hpm1_4)).2⟩
          have hlog_step := Real.log_le_log hZ_pos_both.2 hstep
          rw [Real.log_mul (Real.exp_pos _).ne' hZ_pos_both.1.ne', Real.log_exp] at hlog_step
          set s : ℝ := (n : ℝ) / (k : ℝ)
          set q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
          have hpn_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p n := by
            have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have hs_ge2 : 2 ≤ s := by
            have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
              have h1 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) :=
                le_trans hpn_le (le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le))
              have hnn : 0 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by positivity
              have hhalf : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 := le_trans h1 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
              have hq := le_log_one_sub_quad hnn hhalf
              have hsq : ((m : ℝ) / (n.choose 2 : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                have ha := pow_le_pow_left₀ hnn h1 2
                have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
                exact le_trans ha hb
              dsimp only [q_n]; linarith only [hq, hsq, h1, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
            have hqs_ge : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ q_n * s := by linarith only [(abs_le.mp hqs_cl).1, hlogk_ge3, hloga_ge]
            have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqn_le3 (by positivity : 0 ≤ s))
            have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ 3 * s / Real.log (n : ℝ))
            nlinarith only [h2, hloga_ge, hlogn12]
          have hps_le : p n * s ≤ 3 * Real.log (n : ℝ) := by
            have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1s : (1 / (n.choose 2 : ℝ)) * s ≤ 1 := by
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have h1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN_ge, hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [h1, hnR]
              rw [one_div_mul_eq_div, div_le_one hN_pos]
              exact le_trans (div_le_self (by positivity) (by exact_mod_cast hk1)) h1
            have hm := mul_le_mul_of_nonneg_right (le_trans hpn_ge hqn_ge) (by positivity : 0 ≤ s)
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (le_trans hk_bounds1.2 hn1))
            linarith only [hm, h1s, (abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hps_le_n : p n * s ≤ (n : ℝ) := by
            have hlogn_le : 3 * Real.log (n : ℝ) ≤ (n : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 10 by positivity)
              rw [Real.log_div (by positivity) (by norm_num)] at h
              have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              linarith only [h, hl10, hnR]
            linarith only [hps_le, hlogn_le]
          have hγ1 : α / (2 * Real.log (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have := le_trans (le_max_right _ _) hlogn_ge; linarith
          have hcancel := edge_increment_partial_cancel (n := n) (m := m) (m₁ := m₁) (p_val := p n) (s := s)
            (γ := α / (2 * Real.log (n : ℝ))) (by omega) hlogseq.2.2.1 (div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)).le
            (by linarith only [hpn4]) hpn_le (by positivity) hγ1 hs_ge2
            (div_le_self (by positivity) (by exact_mod_cast hk1)) hps_le_n hlogseq.2.1
          have hα_term : (α / (2 * Real.log (n : ℝ))) * (p n * s) ≤ 2 * α := by
            have h1 := mul_le_mul_of_nonneg_left hps_le (show 0 ≤ α / (2 * Real.log (n : ℝ)) by positivity)
            have hrw : α / (2 * Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) = (3 / 2 : ℝ) * α := by field_simp [hlogn_pos.ne']
            linarith only [h1, hrw, hα1]
          have hdrift : Real.log (k : ℝ) - q_n * s + ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80
              ≤ -(1 / 6 : ℝ) * Real.log (a : ℝ) := by
            linarith only [hcancel, hα_term, (abs_le.mp hqs_cl).1, hlogk_ge3, hloga_α, hα1]
          dsimp only [f]; linarith only [hlog_step, hdrift]
        have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := 0)
          (lo := -s_max) (hi := 2 * s_max) (D := (1 / 6 : ℝ) * Real.log (a : ℝ)) (R_step := 0)
          hk1 (by omega) (by positivity) le_rfl (by linarith only [hsmax_pos]) (by simp; positivity)
          (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) (fun n h1 h2 _ => hstep_drop n h1 h2)
        have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
        have h1_le : (1 : ℝ) ≤ s_max / Real.log (a : ℝ) := by
          rw [one_le_div hloga_pos]
          have hqb_le : q_b ≤ 3 / Real.log (b : ℝ) := by
            have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
            have h2 : p b ≤ 2 / Real.log (b : ℝ) := le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le)
            have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
            have hp2 : p b ^ 2 ≤ 1 / Real.log (b : ℝ) := by
              have ha := pow_le_pow_left₀ hpb_pos.le h2 2
              have hb : (2 / Real.log (b : ℝ)) ^ 2 ≤ 1 / Real.log (b : ℝ) := by
                rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogb_pos) hlogb_pos]; nlinarith only [hloga_ge, hlogb_ge]
              exact le_trans ha hb
            dsimp only [q_b]; linarith only [hq, h2, hp2, show 2 / Real.log (b : ℝ) + 1 / Real.log (b : ℝ) = 3 / Real.log (b : ℝ) by ring]
          have hs_big : 4 * (Real.log (b : ℝ)) ^ 2 ≤ s_max := by
            dsimp only [s_max]; rw [le_div_iff₀ hqb_pos]
            have h1 := mul_le_mul_of_nonneg_left hqb_le (show 0 ≤ 4 * (Real.log (b : ℝ)) ^ 2 by positivity)
            have hrw : 4 * (Real.log (b : ℝ)) ^ 2 * (3 / Real.log (b : ℝ)) = 12 * Real.log (b : ℝ) := by field_simp [hlogb_pos.ne']; ring
            linarith only [h1, hrw]
          nlinarith only [hs_big, hlogb_ge, hloga_ge]
        have hrew : 4 * (2 * s_max - -s_max + ((0 : ℕ) : ℝ) * 0) / ((1 / 6 : ℝ) * Real.log (a : ℝ)) + ((0 : ℕ) : ℝ)
            = 72 * s_max / Real.log (a : ℝ) := by push_cast; field_simp [hloga_pos.ne']; ring
        have h72 : 72 * s_max / Real.log (a : ℝ) + s_max / Real.log (a : ℝ) = 73 * s_max / Real.log (a : ℝ) := by ring
        have h100 : 73 * s_max / Real.log (a : ℝ) ≤ 100 * s_max / Real.log (a : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hsmax_pos]) hloga_pos.le
        linarith only [hS_le, hcnt, hrew, h1_le, h72, h100]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum : (B_blk.card : ℝ) ≤ (K_max : ℝ) * (100 * s_max / Real.log (a : ℝ)) := by
      have h1 : (B_blk.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K_max,
          ((B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ) := by exact_mod_cast hpart
      have h2 := Finset.sum_le_sum hfiber
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have hKmax_smax : (K_max : ℝ) * s_max ≤ 120 * (b : ℝ) := by
      have hK_lt : (K_max : ℝ) ≤ 5 * (b : ℝ) * q_b / Real.log (a : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) by positivity)
        have hge1 : 1 ≤ (b : ℝ) * q_b / Real.log (a : ℝ) := by
          rw [one_le_div hloga_pos]
          have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
          have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.1
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hbp : (b : ℝ) ^ (1 / 3 : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have hm := mul_le_mul_of_nonneg_left hplo_b hb_pos.le
            have hsp : (b : ℝ) * (b : ℝ) ^ (-(2 / 3 : ℝ)) = (b : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
              rw [← Real.rpow_add hb_pos]; norm_num
            rwa [← mul_assoc, hsp] at hm
          have h1b : (1 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hb_ge1 (by norm_num)
          have hlogb_sq : Real.log (a : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb_ge, hloga_ge]
          have hbp_ge : (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have h1 := mul_le_mul_of_nonneg_right h1b (sq_nonneg (Real.log (b : ℝ)))
            linarith only [hbp, h1]
          have hbq : (b : ℝ) * p b ≤ (b : ℝ) * q_b := mul_le_mul_of_nonneg_left hqb_ge hb_pos.le
          linarith only [hlogb_sq, hbp_ge, hbq]
        linarith only [hlt, hge1, show 4 * (b : ℝ) * q_b / Real.log (a : ℝ) + (b : ℝ) * q_b / Real.log (a : ℝ) = 5 * (b : ℝ) * q_b / Real.log (a : ℝ) by ring]
      have hprod : (5 * (b : ℝ) * q_b / Real.log (a : ℝ)) * s_max ≤ 120 * (b : ℝ) := by
        dsimp only [s_max]
        have hrw : 5 * (b : ℝ) * q_b / Real.log (a : ℝ) * (12 * Real.log (b : ℝ) / q_b)
            = 60 * (b : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by field_simp [hqb_pos.ne', hloga_pos.ne']; ring
        rw [hrw]
        have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := (div_le_iff₀ hloga_pos).mpr hlogb_le2a
        nlinarith only [hrat, hb_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hK_lt hsmax_pos.le) hprod
    have hfin : (K_max : ℝ) * (100 * s_max / Real.log (a : ℝ)) ≤ 40000 * (b : ℝ) / Real.log (N₀ : ℝ) := by
      have hrw1 : (K_max : ℝ) * (100 * s_max / Real.log (a : ℝ)) = 100 * ((K_max : ℝ) * s_max) / Real.log (a : ℝ) := by ring
      rw [hrw1]
      have h1 : 100 * ((K_max : ℝ) * s_max) / Real.log (a : ℝ) ≤ 12000 * (b : ℝ) / Real.log (a : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hKmax_smax]) hloga_pos.le
      have h2 : 12000 * (b : ℝ) / Real.log (a : ℝ) ≤ 36000 * (b : ℝ) / Real.log (N₀ : ℝ) := by
        rw [div_le_div_iff₀ hloga_pos hlogN₀_pos]
        have hm := mul_le_mul_of_nonneg_left hlogN₀_le3a (show 0 ≤ 12000 * (b : ℝ) by positivity)
        linarith only [hm, show 36000 * (b : ℝ) * Real.log (a : ℝ) = 12000 * (b : ℝ) * (3 * Real.log (a : ℝ)) by ring]
      exact le_trans h1 (le_trans h2 (div_le_div_of_nonneg_right (by linarith only [hb_pos]) hlogN₀_pos.le))
    exact le_trans hsum hfin

/-! ### Part 3: Theorem 1.4(b) in `G(n, p)` for Polynomial Densities `p(n) = n^{-β}` (Regimes A & B) -/

set_option maxHeartbeats 1200000 in
/-- **THEOREM 1.4(b) IN `G(n, p)` (POLYNOMIAL DENSITIES `p(n) = n^{-β}`, `0 < β < 2/3`):**
Resolves equitable remainder oscillations via Regime A (`1/2 ≤ β < 2/3`) and Regime B
(`0 < β < 1/2`), producing a natural-density-1 set `S_eq ⊆ ℕ` with exceptional proportion
`O_β(1 / log N₀)` on `[1, N₀]` along which `P_{G(n, n^{-β})}(χ_eq(G) = K_eq(n, p(n))) → 1`! -/
theorem main_thm_1_4b_equitable_gnp_ae_one_point_poly {β : ℝ} (hβ0 : 0 < β) (hβhi : β < 2 / 3)
    (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    let p : ℕ → ℝ := fun n => (n : ℝ) ^ (-β)
    ∃ S_eq : Set ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S_eq →
        1 - δ ≤ gnpProb n (p n) (fun G =>
          equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
        (((Finset.Icc 1 N₀).filter (fun n => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (N₀ : ℝ)) := by
  intro p
  set S_eq := goodSetGnpEq p ω
  have hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n := by
    have hlim := tendsto_log_pow_div_rpow_zero 2 (show 0 < (2 / 3 : ℝ) - β by linarith only [hβhi])
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((2 / 3 : ℝ) - β) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hle
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
    rwa [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + ((2 / 3 : ℝ) - β) = -β by ring] at hmul
  have hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ 1 / Real.log (n : ℝ) := by
    have hlim := tendsto_log_pow_div_rpow_zero 1 hβ0
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    simp only [pow_one] at hle
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ β := (div_le_one (Real.rpow_pos_of_pos hn_pos β)).mp hle
    dsimp only [p]; rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le hlog_pos h1
  have hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (p n)) atTop (nhds 0) := by
    have hlim := tendsto_log_pow_div_rpow_zero 1 (show 0 < β / 2 by positivity)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 2, hω_top.eventually_ge_atTop (0 : ℝ), hω_ub] with n hn hω0 hωhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : Real.sqrt (p n) = ((n : ℝ) ^ (β / 2))⁻¹ := by
      dsimp only [p]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, show -β * (1 / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg hn_pos.le]
    rw [Real.norm_of_nonneg (mul_nonneg hω0 (Real.sqrt_nonneg _)), hsq, pow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hωhi (Real.rpow_pos_of_pos hn_pos _).le
  have hred := gnp_one_point_reduction (ε := 1) (by norm_num) (by norm_num) p ω hp_lo
    (by filter_upwards [hp_hi] with n hn; rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω_top hω_ub hωp_zero
  refine ⟨S_eq, hred.2.2.1, ?_⟩
  have hβsq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
  have hlog_β : ∀ᶠ n : ℕ in atTop,
      max ((10 : ℝ) ^ 12) (10000 / β ^ 2) ≤ Real.log (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (β ^ 2 / 4) / 1000 ∧
      (1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (1000 : ℝ) ≤ (n : ℝ) ^ (β ^ 2 / 4) := by
    have hlim1 := tendsto_log_pow_div_rpow_zero 2 (show 0 < β ^ 2 / 4 by positivity)
    filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop (max ((10 : ℝ) ^ 12) (10000 / β ^ 2)),
      hlim1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ),
      ((tendsto_rpow_atTop (show 0 < β ^ 2 / 4 by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ),
      eventually_ge_atTop 10] with n hlog h1 h2 h3 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (β ^ 2 / 4))).mp h1
    refine ⟨hlog, by linarith only [hr, show (1 / 1000 : ℝ) * (n : ℝ) ^ (β ^ 2 / 4) = (n : ℝ) ^ (β ^ 2 / 4) / 1000 by ring], h2, h3⟩
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      10000 ≤ n ∧ max ((10 : ℝ) ^ 12) (10000 / β ^ 2) ≤ Real.log (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (β ^ 2 / 4) / 1000 ∧
      (1000 : ℝ) ≤ (n : ℝ) ^ (β ^ 2 / 4) ∧
      (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n ∧
      p n ≤ 1 / Real.log (n : ℝ) ∧ 4 ≤ ω n ∧ ω n ≤ Real.log (n : ℝ) ∧
      ω n * Real.sqrt (p n) ≤ 1 / 100 ∧
      (n ∉ S_eq →
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
         Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 10000, hlog_β,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 : ℝ) ^ 6),
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hp_lo, hp_hi, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hred.2.2.2] with
      n hn hlb hn001 hlog2r hlo hhi hω4 hωhi hωp hbad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact ⟨hn, hlb.1, hlb.2.1, hlb.2.2.2, hn001, (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r, hlo, hhi, hω4, hωhi, hωp, hbad⟩
  rw [Filter.eventually_atTop] at hall_ev
  rcases hall_ev with ⟨M₀, hM₀⟩
  set C_β : ℝ := 500000 / ((1 - β) * β ^ 2)
  have h1mβ : 0 < 1 - β := by linarith only [hβhi]
  have hCβ_pos : 0 < C_β := by dsimp only [C_β]; positivity
  refine ⟨C_β, hCβ_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max ((M₀ + 2) ^ 2) 100000, fun N₀ hN₀ => ?_⟩
  have hM₀_lt : M₀ < Nat.sqrt N₀ := by
    have h1 : (M₀ + 2) ^ 2 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have h2 : M₀ + 2 ≤ Nat.sqrt N₀ := (Nat.le_sqrt).mpr (by nlinarith only [h1])
    omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN₀; omega)
  have hlogN₀_ge : (10 : ℝ) ^ 12 ≤ Real.log (N₀ : ℝ) :=
    le_trans (le_max_left _ _) (hM₀ N₀ (by have h1 := le_trans (le_max_left _ _) hN₀; nlinarith only [h1])).2.1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by linarith only [hlogN₀_ge]
  have hdyad := dyadic_bad_count_le (B := fun n => n ∉ S_eq) (N₀ := N₀) (m_lo := Nat.sqrt N₀)
    (C := 200000 / ((1 - β) * β ^ 2)) (G := Real.log (N₀ : ℝ)) (by positivity) hlogN₀_pos ?_
  · have hsq_le : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) / Real.log (N₀ : ℝ) := by
      have hsq : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN₀_pos.le, sq]; exact_mod_cast Nat.sqrt_le N₀
      have hlog_sq : Real.log (N₀ : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        have ha : Real.log (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hN₀_pos] at h; linarith
        have hb : 4 ≤ (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (N₀ : ℝ) := by norm_num; exact_mod_cast (show 256 ≤ N₀ by have := le_trans (le_max_right _ _) hN₀; omega)
          have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        have hsp : (N₀ : ℝ) ^ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N₀ : ℝ) := by
          rw [← Real.rpow_add hN₀_pos, Real.sqrt_eq_rpow]; norm_num
        nlinarith only [ha, hb, hsp, Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ)]
      rw [le_div_iff₀ hlogN₀_pos]
      have h1 := mul_le_mul hsq hlog_sq hlogN₀_pos.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hN₀_pos.le] at h1
    rw [div_le_iff₀ hN₀_pos]
    have h1le : 1 ≤ 100000 / ((1 - β) * β ^ 2) := by
      rw [one_le_div (by positivity)]
      have hβ1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβhi]
      nlinarith only [hβ0, hβhi, hβ1]
    have hcoeff : (2 * (200000 / ((1 - β) * β ^ 2)) + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ)
        ≤ C_β / Real.log (N₀ : ℝ) * (N₀ : ℝ) := by
      dsimp only [C_β]
      rw [show 500000 / ((1 - β) * β ^ 2) / Real.log (N₀ : ℝ) * (N₀ : ℝ) = (500000 / ((1 - β) * β ^ 2)) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [h1le, show 2 * (200000 / ((1 - β) * β ^ 2)) + 100000 / ((1 - β) * β ^ 2) = 500000 / ((1 - β) * β ^ 2) by ring]) hN₀_pos.le) hlogN₀_pos.le
    linarith only [hdyad, hsq_le, hcoeff,
      show (N₀ : ℝ) / Real.log (N₀ : ℝ) + 2 * (200000 / ((1 - β) * β ^ 2)) * (N₀ : ℝ) / Real.log (N₀ : ℝ)
        = (2 * (200000 / ((1 - β) * β ^ 2)) + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
  · intro a b ha_gt hab hb_le hb2a
    have ha_ge : M₀ ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloga_max := (hM₀ a ha_ge).2.1
    have hloga_ge : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ) := le_trans (le_max_left _ _) hloga_max
    have hloga_β : 10000 / β ^ 2 ≤ Real.log (a : ℝ) := le_trans (le_max_right _ _) hloga_max
    have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hloga_ge]
    have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
    have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
    have hlogb_le2a : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
      have h1 : Real.log (b : ℝ) ≤ Real.log (2 * (a : ℝ)) := Real.log_le_log hb_pos (by exact_mod_cast hb2a)
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogN₀_le3a : Real.log (N₀ : ℝ) ≤ 3 * Real.log (a : ℝ) := by
      have hN₀_le_a2 : (N₀ : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : N₀ < (Nat.sqrt N₀ + 1) ^ 2 := Nat.lt_succ_sqrt' N₀
        exact_mod_cast (show N₀ ≤ a ^ 2 by nlinarith only [hnat, ha_gt])
      have h1 := Real.log_le_log hN₀_pos hN₀_le_a2
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hloga_pos]
    set q_b : ℝ := -Real.log (1 - p b)
    have hpb_pos : 0 < p b := Real.rpow_pos_of_pos hb_pos (-β)
    have hpb_le14 : p b ≤ 1 / 4 := by
      have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.2.2.1
      have h2 : 1 / Real.log (b : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogb_pos (by norm_num)]; linarith only [hloga_ge, hlogb_ge]
      linarith only [h1, h2]
    have hqb_pos : 0 < q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14]), hpb_pos]
    set K_max : ℕ := Nat.ceil (4 * (b : ℝ) * q_b / Real.log (a : ℝ))
    set s_max : ℝ := 12 * Real.log (b : ℝ) / q_b
    have hsmax_pos : 0 < s_max := by dsimp only [s_max]; positivity
    have hqn_mono : ∀ x, a ≤ x → x < b → (x : ℝ) * (-Real.log (1 - p x)) ≤ ((x + 1 : ℕ) : ℝ) * (-Real.log (1 - p (x + 1))) := by
      intro x hxa hxb
      have hxM : M₀ ≤ x := le_trans ha_ge hxa
      have hxlog : (10 : ℝ) ^ 12 ≤ Real.log (x : ℝ) := le_trans (le_max_left _ _) (hM₀ x hxM).2.1
      have hpx4 : p x ≤ 1 / 4 := by
        have h1 := (hM₀ x hxM).2.2.2.2.2.2.2.1
        have h2 : 1 / Real.log (x : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hxlog]) (by norm_num)]; linarith only [hxlog]
        linarith only [h1, h2]
      exact (poly_seq_step_bounds hβ0 hβhi (hM₀ x hxM).1 hpx4).2.2.2
    have hn_prop : ∀ n ∈ Finset.Icc a b,
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        1 ≤ k ∧ k ≤ K_max ∧ (n : ℝ) / (k : ℝ) ≤ s_max ∧
        |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ) := by
      intro n hn_mem
      have hnb := Finset.mem_Icc.mp hn_mem
      have ha_n : M₀ ≤ n := le_trans ha_ge hnb.1
      obtain ⟨hn10, hlogn_max, _, _, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n ha_n
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_max
      have hloc := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
        (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
      dsimp only at hloc
      obtain ⟨_, _, _, _, _, hK1, hK_Keq, _, _, _, hKeq_qs, hKeq_ub, hsK_ub, _⟩ := hloc
      have hKeq1 : 1 ≤ K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) := le_trans hK1 hK_Keq
      have hnq_le_bq : (n : ℝ) * (-Real.log (1 - p n)) ≤ (b : ℝ) * q_b := by
        have haux : ∀ y, n ≤ y → y ≤ b → (n : ℝ) * (-Real.log (1 - p n)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
          intro y hny hyb
          induction y, hny using Nat.le_induction with
          | base => exact le_rfl
          | succ y hny' ih => exact le_trans (ih (by omega)) (hqn_mono y (by omega) (by omega))
        exact haux b hnb.2 le_rfl
      have hqp_ge_qb : q_b ≤ -Real.log (1 - p n) := by
        have hpb_le_pn : p b ≤ p n := by
          dsimp only [p]; rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnb.2) hβ0.le)
        have hpn4 : p n ≤ 1 / 4 := by
          have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn12]) (by norm_num)]; linarith only [hlogn12]
          linarith only [hphi, h2]
        dsimp only [q_b]; linarith [Real.log_le_log (show 0 < 1 - p n by linarith only [hpn4]) (by linarith only [hpb_le_pn] : 1 - p n ≤ 1 - p b)]
      have hloga_le_n : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hnb.1)
      have hlogn_le_b : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hnb.2)
      have hk_le_Kmax : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) ≤ K_max := by
        have h1 : (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) :=
          le_trans hKeq_ub (div_le_div₀ (by positivity) (by linarith only [hnq_le_bq]) hloga_pos hloga_le_n)
        have h2 : (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ (K_max : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hs_le_smax : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ s_max := by
        dsimp only [s_max]
        have h1 : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ)
            ≤ (n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_Keq)
        have h2 : 6 * Real.log (n : ℝ) / (-Real.log (1 - p n)) ≤ 6 * Real.log (b : ℝ) / q_b :=
          div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb
        have hpos : 0 < Real.log (b : ℝ) / q_b := div_pos hlogb_pos hqb_pos
        linarith only [h1, hsK_ub, h2, hpos, show 12 * Real.log (b : ℝ) / q_b = 6 * Real.log (b : ℝ) / q_b + 6 * (Real.log (b : ℝ) / q_b) by ring]
      have hqs_a := le_trans hKeq_qs (div_le_div_of_nonneg_left (by norm_num) hloga_pos hloga_le_n)
      exact ⟨hKeq1, hk_le_Kmax, hs_le_smax, hqs_a⟩
    set B_blk := (Finset.Icc a b).filter (fun n => n ∉ S_eq)
    have hpart : B_blk.card ≤ ∑ k ∈ Finset.Icc 1 K_max,
        (B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card := by
      have hsub : B_blk ⊆ (Finset.Icc 1 K_max).biUnion (fun k => B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)) := by
        intro n hn
        have hp := hn_prop n (Finset.mem_filter.mp hn).1
        exact Finset.mem_biUnion.mpr ⟨K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
          Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- Bound every fiber `S_k` by `500 * s_max / ((1 - β) * β^2 * log a)` via Regime A (`β ≥ 1/2`) or Regime B (`β < 1/2`)!
    have hfiber : ∀ k ∈ Finset.Icc 1 K_max,
        ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ 500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
      intro k hk_mem
      set S_k := B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
      by_cases hne : S_k.Nonempty
      · set n₁ := S_k.min' hne
        set n₂ := S_k.max' hne
        have hn1_mem := Finset.min'_mem S_k hne
        have hn2_mem := Finset.max'_mem S_k hne
        have hn1_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1_mem).1).1
        have hn2_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2_mem).1).1
        have hn12 : n₁ ≤ n₂ := Finset.min'_le S_k n₂ hn2_mem
        have hk_eq1 : K_eq_gnm n₁ (M_ceil n₁ (p n₁) (ω n₁)) (1 / ω n₁) = k := (Finset.mem_filter.mp hn1_mem).2
        have hk_eq2 : K_eq_gnm n₂ (M_ceil n₂ (p n₂) (ω n₂)) (1 / ω n₂) = k := (Finset.mem_filter.mp hn2_mem).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hqs_Icc : ∀ n, n₁ ≤ n → n ≤ n₂ →
            |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
              ≤ 215 / Real.log (a : ℝ) := by
          refine qs_close_on_Icc_of_endpoint_close (p := p) (a := a) (n₁ := n₁) (n₂ := n₂) (k := k)
            (hM₀ a ha_ge).1 hloga_ge hn1_ab.1 hn12 hk1 ?_ ?_ ?_ ?_
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ n hnM).1; omega)
            have hxlog : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) (hM₀ n hnM).2.1
            have h1 := (hM₀ n hnM).2.2.2.2.2.2.2.1
            have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hxlog]) (by norm_num)]; linarith only [hxlog]
            exact ⟨Real.rpow_pos_of_pos hn_pos' (-β), by linarith only [h1, h2]⟩
          · intro n hn1 hn2; exact hqn_mono n (le_trans hn1_ab.1 hn1) (lt_of_lt_of_le hn2 hn2_ab.2)
          · have h := (hn_prop n₁ (Finset.mem_Icc.mpr hn1_ab)).2.2.2; rwa [hk_eq1] at h
          · have h := (hn_prop n₂ (Finset.mem_Icc.mpr hn2_ab)).2.2.2; rwa [hk_eq2] at h
        have hk_bounds1 : (n₁ : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧ k ≤ n₁ := by
          have hn1M : M₀ ≤ n₁ := le_trans ha_ge hn1_ab.1
          obtain ⟨hn10, hlogn_max, _, _, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n₁ hn1M
          have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n₁ : ℝ) := le_trans (le_max_left _ _) hlogn_max
          have hloc := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
            (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
          dsimp only at hloc; rw [hk_eq1] at hloc
          exact ⟨le_trans hloc.2.2.2.2.1 (by exact_mod_cast hloc.2.2.2.2.2.2.1), hloc.2.2.2.2.2.2.2.1⟩
        have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (a : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h1; rwa [Real.log_rpow ha_pos] at this
        have hqb_le3 : q_b ≤ 3 / Real.log (b : ℝ) := by
          have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.2.2.1
          have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
          have hp2 : p b ^ 2 ≤ p b := by nlinarith only [hpb_pos, hpb_le14]
          have h23 : 2 / Real.log (b : ℝ) ≤ 3 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogb_pos.le
          dsimp only [q_b]; linarith only [hq, hp2, h1, h23, show 2 * (1 / Real.log (b : ℝ)) = 2 / Real.log (b : ℝ) by ring]
        have hsmax_big : 4 * (b : ℝ) ^ β * Real.log (b : ℝ) ≤ s_max := by
          dsimp only [s_max]
          have hqb_le_2pb : q_b ≤ 2 * p b := by
            have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
            have hp2 : p b ^ 2 ≤ p b := by nlinarith only [hpb_pos, hpb_le14]
            dsimp only [q_b]; linarith only [hq, hp2]
          rw [le_div_iff₀ hqb_pos]
          have h1 := mul_le_mul_of_nonneg_left hqb_le_2pb (show 0 ≤ 4 * (b : ℝ) ^ β * Real.log (b : ℝ) by positivity)
          have hinv : (b : ℝ) ^ β * p b = 1 := by
            dsimp only [p]; rw [Real.rpow_neg hb_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hb_pos β).ne']
          have hrw : 4 * (b : ℝ) ^ β * Real.log (b : ℝ) * (2 * p b) = 8 * Real.log (b : ℝ) := by
            calc 4 * (b : ℝ) ^ β * Real.log (b : ℝ) * (2 * p b) = 8 * ((b : ℝ) ^ β * p b) * Real.log (b : ℝ) := by ring
              _ = 8 * Real.log (b : ℝ) := by rw [hinv, mul_one]
          linarith only [h1, hrw, hlogb_pos]
        have hk_ub_b : (k : ℝ) ≤ (b : ℝ) ^ (1 - β) := by
          have hk_Kmax : (k : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk_mem).2
          have hqb_le_2pb : q_b ≤ 2 * p b := by
            have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
            have hp2 : p b ^ 2 ≤ p b := by nlinarith only [hpb_pos, hpb_le14]
            dsimp only [q_b]; linarith only [hq, hp2]
          have hK_lt : (K_max : ℝ) < 4 * (b : ℝ) * q_b / Real.log (a : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hbp : (b : ℝ) * p b = (b : ℝ) ^ (1 - β) := by
            dsimp only [p]; conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
            rw [← Real.rpow_add hb_pos, sub_eq_add_neg]
          have h1 : 4 * (b : ℝ) * q_b / Real.log (a : ℝ) ≤ (1 / 2 : ℝ) * (b : ℝ) ^ (1 - β) := by
            rw [div_le_iff₀ hloga_pos]
            have h2 : 4 * (b : ℝ) * q_b ≤ 8 * (b : ℝ) ^ (1 - β) := by
              have hm := mul_le_mul_of_nonneg_left hqb_le_2pb (show 0 ≤ 4 * (b : ℝ) by positivity)
              linarith only [hm, hbp, show 4 * (b : ℝ) * (2 * p b) = 8 * ((b : ℝ) * p b) by ring]
            nlinarith only [h2, hloga_ge, Real.rpow_pos_of_pos hb_pos (1 - β)]
          have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (b : ℝ) ^ (1 - β) := by
            have hb13 : (10 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) := by
              have h1' : (10 : ℝ) ^ (3 : ℕ) ≤ (b : ℝ) := by norm_num; exact_mod_cast (show 1000 ≤ b by have := (hM₀ a ha_ge).1; omega)
              have h2' := Real.rpow_le_rpow (by norm_num) h1' (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2'; norm_num at h2'; exact h2'
            have hge : (b : ℝ) ^ (1 / 3 : ℝ) ≤ (b : ℝ) ^ (1 - β) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by linarith only [hβhi])
            linarith only [hb13, hge]
          linarith only [hk_Kmax, hK_lt, h1, h2]
        have h1_le_rat : (1 : ℝ) ≤ s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
          rw [one_le_div (by positivity)]
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) hβ0.le
          have hβ_le : (1 - β) * β ^ 2 ≤ 1 := by
            have hβ1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβhi]
            nlinarith only [hβ0, hβhi, hβ1]
          nlinarith only [hsmax_big, hb_ge1, hlogb_ge, hloga_pos, hβ_le]
        -- Common helper for each step `n ∈ [n₁, n₂)`: gives `Z_eq > 0` at `n, n+1` + hypergeometric hypotheses + edge cancel!
        have hstep_prep : ∀ n, n₁ ≤ n → n < n₂ →
            let m := Nat.floor (p n * (n.choose 2 : ℝ))
            let m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
            let s : ℝ := (n : ℝ) / (k : ℝ)
            let q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
            0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k ∧
            10000 ≤ n ∧ (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) ∧ (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
            k ≤ n ∧ 1 ≤ m ∧ m ≤ m₁ ∧ m₁ < (n + 1).choose 2 ∧
            (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) ∧
            (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
            q_n * s ≤ 7 * Real.log (n : ℝ) ∧
            |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 ∧
            ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) ≤ β * Real.log (k : ℝ) + 5 := by
          intro n hn1 hn2
          have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
          have hn1M : M₀ ≤ n + 1 := by omega
          obtain ⟨hn10, hlogn_max, _, _, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n hnM
          obtain ⟨hn1_10, hlogn1_max, _, _, hn1_001, hlog2_1, hplo1, hphi1, hω4_1, hωhi_1, hωp_1, _⟩ := hM₀ (n + 1) hn1M
          have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_max
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
          have hlogn1_12 : (10 : ℝ) ^ 12 ≤ Real.log ((n + 1 : ℕ) : ℝ) := le_trans (le_max_left _ _) hlogn1_max
          have hloc_n := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
            (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
          have hloc_n1 := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn1_10
            (by rw [one_pow, div_one, max_self]; exact hlogn1_12) hn1_001 hlog2_1 hplo1 (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4_1 hωhi_1 hωp_1
          dsimp only at hloc_n hloc_n1
          set m := Nat.floor (p n * (n.choose 2 : ℝ))
          set m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
          set s : ℝ := (n : ℝ) / (k : ℝ)
          set q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
          have hpn4 : p n ≤ 1 / 4 := by
            have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h2]
          have hpoly := poly_seq_step_bounds hβ0 hβhi hn10 hpn4
          dsimp only at hpoly
          have hqs_cl : |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc n hn1 hn2.le) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hkn_le : k ≤ n := le_trans hk_bounds1.2 hn1
          have hpm_le2 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) :=
            le_trans hloc_n.2.2.2.1 (div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le)
          have hpn_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p n := by
            have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have hqs_le7 : q_n * s ≤ 7 * Real.log (n : ℝ) := by
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            linarith only [(abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hloc_n.2.2.1 hqn_ge) (by positivity : 0 ≤ s)) hqs_le7
            have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos']; norm_num
            have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s * (k : ℝ)
                = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by dsimp only [s]; field_simp [hk_pos.ne']
            rw [hrew, hsp] at h2
            have h3 : 14 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos' _).le
            nlinarith only [h2, h3, hlogn_pos]
          have hZ_pos : 0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k := by
            have hFm_le : ∀ j mj : ℕ, 10000 ≤ j → k ≤ j → (j : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) →
                (mj : ℝ) / (j.choose 2 : ℝ) ≤ 1 / 4 → equitableMonoPairs j k + mj ≤ j.choose 2 := by
              intro j mj hj10 hkj hkj_lo hpmj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hN_ge : (j : ℝ) ^ 2 / 4 ≤ (j.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
                nlinarith only [hjR]
              have hN_pos : (0 : ℝ) < (j.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := j) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha : (20 : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ j by omega)
                  have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
                linarith only [h1, hkj_lo]
              have hs_le : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / 10 := div_le_div_of_nonneg_left hj_pos.le (by norm_num) hk10
              have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
              have hF_le : (equitableMonoPairs j k : ℝ) ≤ (j.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hjR, hN_ge, hj_pos]
              have hm_le : (mj : ℝ) ≤ (j.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpmj]
              exact_mod_cast (show ((equitableMonoPairs j k + mj : ℕ) : ℝ) ≤ (j.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
            have hn1_pos' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
            have hk_n1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have ha := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n₁ by omega) : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n₁ : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
              have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [ha, h2, hk_bounds1.1, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
            have hpm_4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := le_trans hpn_le hpn4
            have hpm1_4 : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n1.2.2.2.1
              have h2 : (2 - 1 / 2 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn1_12]) (by norm_num)]; linarith only [hlogn1_12]
              linarith only [h1, h2]
            exact ⟨(Z_eq_and_all_gnm_pos hk1 (hFm_le n m hn10 hkn_le (by linarith only [hk_ge_n13, Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ)) (1 / 3 : ℝ)]) hpm_4)).1,
              (Z_eq_and_all_gnm_pos hk1 (hFm_le (n + 1) m₁ hn1_10 (by omega) hk_n1 hpm1_4)).1⟩
          have hs_ge2 : 2 ≤ s := by
            have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
              have hnn : 0 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by positivity
              have hhalf : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 := le_trans hpn_le (by linarith only [hpn4])
              have hq := le_log_one_sub_quad hnn hhalf
              have hsq : ((m : ℝ) / (n.choose 2 : ℝ)) ^ 2 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by nlinarith only [hnn, hhalf]
              have h23 : 2 / Real.log (n : ℝ) ≤ 3 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
              dsimp only [q_n]; linarith only [hq, hsq, le_trans hpn_le hphi, h23, show 2 * (1 / Real.log (n : ℝ)) = 2 / Real.log (n : ℝ) by ring]
            have hqs_ge : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ q_n * s := by linarith only [(abs_le.mp hqs_cl).1, hlogk_ge3, hloga_ge]
            have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqn_le3 (by positivity : 0 ≤ s))
            have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ 3 * s / Real.log (n : ℝ))
            nlinarith only [h2, hloga_ge, hlogn12]
          have hps_le : p n * s ≤ 2 * Real.log (k : ℝ) + 2 := by
            have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1s : (1 / (n.choose 2 : ℝ)) * s ≤ 1 := by
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have h1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN_ge, hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [h1, hnR]
              rw [one_div_mul_eq_div, div_le_one hN_pos]
              exact le_trans (div_le_self (by positivity) (by exact_mod_cast hk1)) h1
            have hm := mul_le_mul_of_nonneg_right (le_trans hpn_ge hqn_ge) (by positivity : 0 ≤ s)
            linarith only [hm, h1s, (abs_le.mp hqs_cl).2]
          have hps_le_n : p n * s ≤ (n : ℝ) := by
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            have hlogn_le : 2 * Real.log (n : ℝ) + 2 ≤ (n : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 10 by positivity)
              rw [Real.log_div (by positivity) (by norm_num)] at h
              have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              linarith only [h, hl10, hnR]
            linarith only [hps_le, hlk, hlogn_le]
          have hcancel := edge_increment_partial_cancel (n := n) (m := m) (m₁ := m₁) (p_val := p n) (s := s) (γ := β / 2)
            (by omega) hpoly.2.2.1 (Real.rpow_pos_of_pos (by positivity) (-β)).le (by linarith only [hpn4])
            hpn_le (by linarith only [hβ0]) (by linarith only [hβhi]) hs_ge2
            (div_le_self (by positivity) (by exact_mod_cast hk1)) hps_le_n hpoly.2.1
          have hcancel' : ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) ≤ β * Real.log (k : ℝ) + 5 := by
            have hβt : (β / 2) * (p n * s) ≤ β * Real.log (k : ℝ) + 1 := by nlinarith only [hps_le, hβ0, hβhi]
            linarith only [hcancel, hβt]
          exact ⟨hZ_pos.1, hZ_pos.2, hn10, hlogn12, hn001, hkn_le, hloc_n.1, hpoly.2.2.1, hloc_n1.2.1,
            hpm_le2, hk_ge_n13, hqs_le7, hqs_cl, hcancel'⟩
        by_cases hβ_half : 1 / 2 ≤ β
        · -- **REGIME A (`1/2 ≤ β < 2/3`):** use `h_eq(n) := log(Z_eq_gnm n (m0 n) k / C(k, n % k))`!
          let f : ℕ → ℝ := fun n => Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k / ((k.choose (n % k) : ℕ) : ℝ))
          have hk_le_smax : (k : ℝ) * Real.log 2 ≤ s_max := by
            have h1mb_le_b : (b : ℝ) ^ (1 - β) ≤ (b : ℝ) ^ β :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by linarith only [hβ_half])
            have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have hlogb1 : 1 ≤ Real.log (b : ℝ) := by linarith only [hloga_ge, hlogb_ge]
            have h1 : (k : ℝ) * Real.log 2 ≤ (b : ℝ) ^ β := by nlinarith only [hk_ub_b, h1mb_le_b, hl2, hk_pos]
            nlinarith only [h1, hsmax_big, hlogb1, Real.rpow_pos_of_pos hb_pos β]
          have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -2 * s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
            intro n hn
            have hn_B := (Finset.mem_filter.mp hn).1
            have hkn_eq : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
            have hn_ab := (Finset.mem_filter.mp hn_B).1
            have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2.2.2 (Finset.mem_filter.mp hn_B).2
            dsimp only at hbad; rw [hkn_eq] at hbad
            have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
            have hch_pos : (0 : ℝ) < ((k.choose (n % k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.mod_lt n hk1).le)
            have hch_ge1 : (1 : ℝ) ≤ ((k.choose (n % k) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.mod_lt n hk1).le
            have hch_le : ((k.choose (n % k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_choose_le_two_pow k (n % k)
            have hlog_ch_nn : 0 ≤ Real.log ((k.choose (n % k) : ℕ) : ℝ) := Real.log_nonneg hch_ge1
            have hlog_ch_ub : Real.log ((k.choose (n % k) : ℕ) : ℝ) ≤ s_max := by
              have h1 := Real.log_le_log hch_pos hch_le
              rw [Real.log_pow] at h1; linarith only [h1, hk_le_smax]
            have hZpos : 0 < Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k := by
              by_contra hnp; push Not at hnp
              have h0 := le_antisymm hnp (Z_eq_gnm_nonneg _ _ _)
              have hbad1 := hbad.1; rw [h0, Real.log_zero] at hbad1
              -- Actually use `n₁ ≤ n ≤ n₂`:
              -- If `n < n₂`, `hstep_prep n` gives `0 < Z_eq_gnm`; if `n = n₂` and `n₁ < n₂`, `hstep_prep (n₂ - 1)` gives `0 < Z_eq_gnm n₂`;
              -- even simpler: `hbad` gives `-(n/k) ≤ 0` which isn't a contradiction, so just prove `Z_eq_gnm > 0` directly from `hloc_n`!
              have hnM : M₀ ≤ n := le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1
              have hn10 := (hM₀ n hnM).1
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := n) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (a : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha' : (20 : ℝ) ^ (3 : ℕ) ≤ (a : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ a by have := (hM₀ a ha_ge).1; omega)
                  have hb' := Real.rpow_le_rpow (by norm_num) ha' (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb'; norm_num at hb'; exact hb'
                have h2 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
                  le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
                linarith only [h1, h2]
              have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              have hs_le' : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 10 := div_le_div_of_nonneg_left hn_pos'.le (by norm_num) hk10
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have hF_le : (equitableMonoPairs n k : ℝ) ≤ (n.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le', hnR, hN_ge, hn_pos']
              have hpn4 : p n ≤ 1 / 4 := by
                have hxlog : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) (hM₀ n hnM).2.1
                have h1 := (hM₀ n hnM).2.2.2.2.2.2.2.1
                have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hxlog]) (by norm_num)]; linarith only [hxlog]
                linarith only [h1, h2]
              have hm_le : (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) ≤ (n.choose 2 : ℝ) / 4 :=
                le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hpn4, hN_pos])
              have hFm : equitableMonoPairs n k + Nat.floor (p n * (n.choose 2 : ℝ)) ≤ n.choose 2 := by
                exact_mod_cast (show ((equitableMonoPairs n k + Nat.floor (p n * (n.choose 2 : ℝ)) : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
              have hpos' := (Z_eq_and_all_gnm_pos hk1 hFm).1
              linarith only [h0, hpos']
            have hf_eq : f n = Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) - Real.log ((k.choose (n % k) : ℕ) : ℝ) := by
              dsimp only [f]; exact Real.log_div hZpos.ne' hch_pos.ne'
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
            · linarith only [hf_eq, hbad.1, hs_le, hlog_ch_ub, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
            · linarith only [hf_eq, hbad.2, hs_le, hlog_ch_nn]
          have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → f (n + 1) ≤ f n - ((1 - β) / 6) * Real.log (a : ℝ) := by
            intro n hn1 hn2
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prep n hn1 hn2
            have hstep := Z_eq_gnm_div_choose_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7
            dsimp only at hstep
            have hch0 : (0 : ℝ) < ((k.choose (n % k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.mod_lt n hk1).le)
            have hch1 : (0 : ℝ) < ((k.choose ((n + 1) % k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.mod_lt (n + 1) hk1).le)
            have hlog_step := Real.log_le_log (div_pos hZ1 hch1) hstep
            rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hZ0 hch0).ne', Real.log_exp] at hlog_step
            have h90 : (90 : ℝ) ≤ ((1 - β) / 2) * Real.log (k : ℝ) := by
              have h1mβ3 : (1 / 3 : ℝ) ≤ 1 - β := by linarith only [hβhi]
              nlinarith only [h1mβ3, hlogk_ge3, hloga_ge]
            have h1mβ_k : ((1 - β) / 6) * Real.log (a : ℝ) ≤ ((1 - β) / 2) * Real.log (k : ℝ) := by
              nlinarith only [hlogk_ge3, hβhi]
            dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, h90, h1mβ_k]
          have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := 0)
            (lo := -2 * s_max) (hi := 2 * s_max) (D := ((1 - β) / 6) * Real.log (a : ℝ)) (R_step := 0)
            hk1 (by omega) (by positivity) le_rfl (by linarith only [hsmax_pos]) (by simp; positivity)
            (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) (fun n h1 h2 _ => hstep_drop n h1 h2)
          have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -2 * s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hS_sub
          have hrew : 4 * (2 * s_max - -2 * s_max + ((0 : ℕ) : ℝ) * 0) / (((1 - β) / 6) * Real.log (a : ℝ)) + ((0 : ℕ) : ℝ)
              = 96 * s_max / ((1 - β) * Real.log (a : ℝ)) := by push_cast; field_simp [h1mβ.ne', hloga_pos.ne']; ring
          have hβ_fac : 96 * s_max / ((1 - β) * Real.log (a : ℝ)) ≤ 96 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
            have hβ1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβhi]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have hm := mul_le_mul_of_nonneg_left hβ1 h1mβ.le
            have hm2 := mul_le_mul_of_nonneg_right hm hloga_pos.le
            linarith only [hm2, show (1 - β) * 1 * Real.log (a : ℝ) = (1 - β) * Real.log (a : ℝ) by ring]
          have h97 : 96 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) + s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
              = 97 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by ring
          have h500 : 97 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) ≤ 500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith only [hsmax_pos]) (by positivity)
          linarith only [hS_le, hcnt, hrew, hβ_fac, h1_le_rat, h97, h500]
        · -- **REGIME B (`0 < β < 1/2`):** use `f n := log(Z_eq_gnm n (m0 n) k)` with `r₁ := ⌈k^{β + β^2/4}⌉₊`!
          push Not at hβ_half
          let f : ℕ → ℝ := fun n => Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k)
          set r₁ : ℕ := Nat.ceil ((k : ℝ) ^ (β + β ^ 2 / 4))
          have hexp_lt : β + β ^ 2 / 4 < 1 := by nlinarith only [hβ0, hβ_half]
          have hpow_le_b : (k : ℝ) ^ (β + β ^ 2 / 4) ≤ (b : ℝ) ^ (β - β ^ 2 / 2) := by
            have h1 : (k : ℝ) ^ (β + β ^ 2 / 4) ≤ ((b : ℝ) ^ (1 - β)) ^ (β + β ^ 2 / 4) :=
              Real.rpow_le_rpow hk_pos.le hk_ub_b (by positivity)
            rw [← Real.rpow_mul hb_pos.le] at h1
            have hexp : (1 - β) * (β + β ^ 2 / 4) ≤ β - β ^ 2 / 2 := by nlinarith only [hβ0, hβ_half]
            exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) hexp)
          have hr1_le_smax : (r₁ : ℝ) * (2 * Real.log (b : ℝ)) ≤ s_max := by
            have hr1_lt : (r₁ : ℝ) ≤ (b : ℝ) ^ (β - β ^ 2 / 2) + 1 := by
              have h := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hk_pos (β + β ^ 2 / 4)).le
              linarith only [h, hpow_le_b]
            have h1 : (b : ℝ) ^ (β - β ^ 2 / 2) * (2 * Real.log (b : ℝ)) ≤ 2 * (b : ℝ) ^ β := by
              have hlog_b := (hM₀ b (le_trans ha_ge hab)).2.2.1
              have hlog_b1 : Real.log (b : ℝ) ≤ (b : ℝ) ^ (β ^ 2 / 4) := by
                have hlogb1 : 1 ≤ Real.log (b : ℝ) := by linarith only [hloga_ge, hlogb_ge]
                nlinarith only [hlog_b, hlogb1]
              have hsp : (b : ℝ) ^ (β - β ^ 2 / 2) * (b : ℝ) ^ (β ^ 2 / 4) = (b : ℝ) ^ (β - β ^ 2 / 4) := by
                rw [← Real.rpow_add hb_pos]; congr 1; ring
              have hle : (b : ℝ) ^ (β - β ^ 2 / 4) ≤ (b : ℝ) ^ β :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by nlinarith only [hβ0])
              have hm := mul_le_mul_of_nonneg_left hlog_b1 (Real.rpow_pos_of_pos hb_pos (β - β ^ 2 / 2)).le
              nlinarith only [hm, hsp, hle]
            have h2 : 2 * Real.log (b : ℝ) ≤ 2 * (b : ℝ) ^ β * Real.log (b : ℝ) := by
              have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) hβ0.le
              nlinarith only [hb1, hlogb_pos]
            have hlogb1 : 1 ≤ Real.log (b : ℝ) := by linarith only [hloga_ge, hlogb_ge]
            have h3 : (r₁ : ℝ) * (2 * Real.log (b : ℝ)) ≤ 2 * (b : ℝ) ^ β + 2 * Real.log (b : ℝ) := by
              have hm := mul_le_mul_of_nonneg_right hr1_lt (by positivity : 0 ≤ 2 * Real.log (b : ℝ))
              linarith only [hm, h1]
            nlinarith only [h3, h2, hsmax_big, hlogb1, Real.rpow_pos_of_pos hb_pos β]
          have hr1_le_rat : (r₁ : ℝ) ≤ s_max / Real.log (a : ℝ) := by
            rw [le_div_iff₀ hloga_pos]
            have h1 := mul_le_mul_of_nonneg_left (show Real.log (a : ℝ) ≤ 2 * Real.log (b : ℝ) by linarith only [hlogb_ge, hloga_pos]) (Nat.cast_nonneg (α := ℝ) r₁)
            linarith only [h1, hr1_le_smax]
          have h2r1_le_k : 2 * r₁ ≤ k := by
            have hk_ge_a13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
              le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
            have hk_ge1000 : (1000 : ℝ) ≤ (k : ℝ) := by
              have ha' : (1000 : ℝ) ≤ (a : ℝ) ^ (1 / 3 : ℝ) := by
                have h1 : (1000 : ℝ) ≤ (a : ℝ) ^ (1 / 1000 : ℝ) := le_trans (by norm_num) (hM₀ a ha_ge).2.2.2.2.1
                exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ a by omega)) (by norm_num))
              linarith only [ha', hk_ge_a13]
            have hexp_gap : 1 - (β + β ^ 2 / 4) ≥ 1 / 4 := by nlinarith only [hβ0, hβ_half]
            have hk14 : (4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
              have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) := by
                calc (4 : ℝ) ^ (4 : ℕ) = 256 := by norm_num
                  _ ≤ (k : ℝ) := by linarith only [hk_ge1000]
              have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
            have hpow_le : (k : ℝ) ^ (β + β ^ 2 / 4) * 4 ≤ (k : ℝ) := by
              have h1 : (k : ℝ) ^ (β + β ^ 2 / 4) * (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hk_pos]
                exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith only [hexp_gap])
              rw [Real.rpow_one] at h1
              have h2 := mul_le_mul_of_nonneg_left hk14 (Real.rpow_pos_of_pos hk_pos (β + β ^ 2 / 4)).le
              linarith only [h1, h2]
            have hr1_lt : (r₁ : ℝ) < (k : ℝ) ^ (β + β ^ 2 / 4) + 1 := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hk_pos _).le
            exact_mod_cast (show (2 * r₁ : ℝ) ≤ (k : ℝ) by linarith only [hr1_lt, hpow_le, hk_ge1000])
          have hdrift_dom : 2 * ((r₁ : ℝ) * (2 * Real.log (b : ℝ))) ≤ ((k - r₁ : ℕ) : ℝ) * ((β ^ 2 / 24) * Real.log (a : ℝ)) := by
            -- Directly from `r₁ ≤ 2 * k^{β + β^2/4} ≤ 2 * k^{3/4}` and `k^{1/4} ≥ a^{1/12} ≥ 1000 / β^2`:
            have hkr_ge : (k : ℝ) / 2 ≤ ((k - r₁ : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : r₁ ≤ k)]
              have h2r : 2 * (r₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2r1_le_k
              linarith only [h2r]
            have hk_ge_a13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
              le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
            have hr1_le_2pow : (r₁ : ℝ) ≤ 2 * (k : ℝ) ^ (β + β ^ 2 / 4) := by
              have hlt := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hk_pos (β + β ^ 2 / 4)).le
              have hge1 : 1 ≤ (k : ℝ) ^ (β + β ^ 2 / 4) := Real.one_le_rpow (by exact_mod_cast hk1) (by positivity)
              linarith only [hlt, hge1]
            have hexp_gap : (1 / 4 : ℝ) ≤ 1 - (β + β ^ 2 / 4) := by nlinarith only [hβ0, hβ_half]
            have hk14_ge : 1000 / β ^ 2 ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
              have ha_112 : (a : ℝ) ^ (1 / 12 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
                have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos ha_pos _).le hk_ge_a13 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
                rw [← Real.rpow_mul ha_pos.le] at h; norm_num at h; exact h
              -- From `10000 / β^2 ≤ log a ≤ a^{1/1000} ≤ a^{1/12}`!
              have hloga_le : Real.log (a : ℝ) ≤ (a : ℝ) ^ (1 / 1000 : ℝ) := by
                have hl2 := (hM₀ a ha_ge).2.2.2.2.2.1
                nlinarith only [hl2, hloga_ge]
              have ha_mono : (a : ℝ) ^ (1 / 1000 : ℝ) ≤ (a : ℝ) ^ (1 / 12 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ a by omega)) (by norm_num)
              have h1000 : 1000 / β ^ 2 ≤ 10000 / β ^ 2 := div_le_div_of_nonneg_right (by norm_num) hβsq_pos.le
              linarith only [h1000, hloga_β, hloga_le, ha_mono, ha_112]
            have hpow_k : (k : ℝ) ^ (β + β ^ 2 / 4) * (1000 / β ^ 2) ≤ (k : ℝ) := by
              have h1 : (k : ℝ) ^ (β + β ^ 2 / 4) * (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hk_pos]
                exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith only [hexp_gap])
              rw [Real.rpow_one] at h1
              have h2 := mul_le_mul_of_nonneg_left hk14_ge (Real.rpow_pos_of_pos hk_pos (β + β ^ 2 / 4)).le
              linarith only [h1, h2]
            have h1 : (r₁ : ℝ) * (2 * Real.log (b : ℝ)) ≤ (k : ℝ) * (β ^ 2 / 100) * Real.log (a : ℝ) := by
              have ha : (r₁ : ℝ) * (1000 / β ^ 2) ≤ 2 * (k : ℝ) := by
                have hm := mul_le_mul_of_nonneg_right hr1_le_2pow (show 0 ≤ 1000 / β ^ 2 by positivity)
                linarith only [hm, hpow_k, show 2 * (k : ℝ) ^ (β + β ^ 2 / 4) * (1000 / β ^ 2) = 2 * ((k : ℝ) ^ (β + β ^ 2 / 4) * (1000 / β ^ 2)) by ring]
              have hb : (r₁ : ℝ) ≤ (k : ℝ) * (β ^ 2 / 500) := by
                have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤ β ^ 2 / 1000 by positivity)
                have hrw1 : (r₁ : ℝ) * (1000 / β ^ 2) * (β ^ 2 / 1000) = (r₁ : ℝ) := by field_simp [hβsq_pos.ne']
                have hrw2 : 2 * (k : ℝ) * (β ^ 2 / 1000) = (k : ℝ) * (β ^ 2 / 500) := by ring
                linarith only [hm, hrw1, hrw2]
              have hc := mul_le_mul hb (show 2 * Real.log (b : ℝ) ≤ 4 * Real.log (a : ℝ) by linarith only [hlogb_le2a]) (by positivity) (by positivity)
              have hd : (k : ℝ) * (β ^ 2 / 500) * (4 * Real.log (a : ℝ)) ≤ (k : ℝ) * (β ^ 2 / 100) * Real.log (a : ℝ) := by
                have hnn : 0 ≤ (k : ℝ) * β ^ 2 * Real.log (a : ℝ) := by positivity
                linarith only [hnn, show (k : ℝ) * (β ^ 2 / 500) * (4 * Real.log (a : ℝ)) = (4 / 500 : ℝ) * ((k : ℝ) * β ^ 2 * Real.log (a : ℝ)) by ring,
                  show (k : ℝ) * (β ^ 2 / 100) * Real.log (a : ℝ) = (1 / 100 : ℝ) * ((k : ℝ) * β ^ 2 * Real.log (a : ℝ)) by ring]
              exact le_trans hc hd
            have h2 : (k : ℝ) / 2 * ((β ^ 2 / 24) * Real.log (a : ℝ)) ≤ ((k - r₁ : ℕ) : ℝ) * ((β ^ 2 / 24) * Real.log (a : ℝ)) :=
              mul_le_mul_of_nonneg_right hkr_ge (by positivity)
            have hnn : 0 ≤ (k : ℝ) * β ^ 2 * Real.log (a : ℝ) := by positivity
            linarith only [h1, h2, hnn,
              show (k : ℝ) / 2 * ((β ^ 2 / 24) * Real.log (a : ℝ)) = (1 / 48 : ℝ) * ((k : ℝ) * β ^ 2 * Real.log (a : ℝ)) by ring,
              show 2 * ((k : ℝ) * (β ^ 2 / 100) * Real.log (a : ℝ)) = (1 / 50 : ℝ) * ((k : ℝ) * β ^ 2 * Real.log (a : ℝ)) by ring]
          have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
            intro n hn
            have hn_B := (Finset.mem_filter.mp hn).1
            have hkn_eq : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
            have hn_ab := (Finset.mem_filter.mp hn_B).1
            have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2.2.2 (Finset.mem_filter.mp hn_B).2
            dsimp only at hbad; rw [hkn_eq] at hbad
            have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
            · dsimp only [f]; linarith only [hbad.1, hs_le, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
            · dsimp only [f]; linarith only [hbad.2, hs_le]
          have hstep_rise : ∀ n, n₁ ≤ n → n < n₂ → n % k < r₁ → f (n + 1) ≤ f n + 2 * Real.log (b : ℝ) := by
            intro n hn1 hn2 hlt_r1
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prep n hn1 hn2
            have hlast : n % k + 1 < k := by omega
            have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
            have hlog_step := Real.log_le_log hZ1 hstep
            rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
            have hlogr_nn : 0 ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n % k + 1 by omega))
            have hlk_b : Real.log (k : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (le_trans hkn_le (le_trans hn2.le hn2_ab.2)))
            dsimp only [f]; nlinarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_nn, hlk_b, hβ0, hβ_half, hloga_ge, hlogb_ge]
          have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → r₁ ≤ n % k → f (n + 1) ≤ f n - (β ^ 2 / 24) * Real.log (a : ℝ) := by
            intro n hn1 hn2 hge_r1
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prep n hn1 hn2
            have hmod_lt : n % k < k := Nat.mod_lt n hk1
            by_cases hlast : n % k + 1 < k
            · have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
              have hlog_step := Real.log_le_log hZ1 hstep
              rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
              have hlogr_ge : (β + β ^ 2 / 4) * Real.log (k : ℝ) ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := by
                have h1 : (k : ℝ) ^ (β + β ^ 2 / 4) ≤ ((n % k + 1 : ℕ) : ℝ) :=
                  le_trans (Nat.le_ceil _) (by exact_mod_cast (show r₁ ≤ n % k + 1 by omega))
                have h2 := Real.log_le_log (Real.rpow_pos_of_pos hk_pos _) h1
                rwa [Real.log_rpow hk_pos] at h2
              have h90 : (90 : ℝ) ≤ (β ^ 2 / 8) * Real.log (k : ℝ) := by
                have h1 := (div_le_iff₀ hβsq_pos).mp hloga_β
                nlinarith only [h1, hlogk_ge3, hβsq_pos]
              have hdrop_k : (β ^ 2 / 24) * Real.log (a : ℝ) ≤ (β ^ 2 / 8) * Real.log (k : ℝ) := by
                nlinarith only [hlogk_ge3, hβsq_pos]
              dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_ge, h90, hdrop_k]
            · have hreq : n % k + 1 = k := by omega
              have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).2 hreq
              have hlog_step := Real.log_le_log hZ1 hstep
              rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
              have h90 : (90 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) := by nlinarith only [hlogk_ge3, hloga_ge]
              have hβ2 : (β ^ 2 / 24) * Real.log (a : ℝ) ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) := by
                have hβ1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ_half]
                nlinarith only [hlogk_ge3, hβ1, hloga_pos]
              have h2mβ : (1 : ℝ) * Real.log (k : ℝ) ≤ (2 - β) * Real.log (k : ℝ) := by
                nlinarith only [hβ_half, hlogk_ge3, hloga_pos]
              dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, h90, hβ2, h2mβ]
          have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := r₁)
            (lo := -s_max) (hi := 2 * s_max) (D := (β ^ 2 / 24) * Real.log (a : ℝ)) (R_step := 2 * Real.log (b : ℝ))
            hk1 h2r1_le_k (by positivity) (by positivity) (by linarith only [hsmax_pos]) hdrift_dom
            hstep_rise hstep_drop
          have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hS_sub
          have hnum_le : 4 * (2 * s_max - -s_max + (r₁ : ℝ) * (2 * Real.log (b : ℝ))) / ((β ^ 2 / 24) * Real.log (a : ℝ))
              ≤ 384 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
            have h1 : 4 * (2 * s_max - -s_max + (r₁ : ℝ) * (2 * Real.log (b : ℝ))) ≤ 16 * s_max := by linarith only [hr1_le_smax]
            have h2 : 16 * s_max / ((β ^ 2 / 24) * Real.log (a : ℝ)) = 384 * s_max / (β ^ 2 * Real.log (a : ℝ)) := by
              field_simp [hβsq_pos.ne', hloga_pos.ne']; ring
            have h3 : 384 * s_max / (β ^ 2 * Real.log (a : ℝ)) ≤ 384 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              have h1m : 1 - β ≤ 1 := by linarith only [hβ0]
              have hm := mul_le_mul_of_nonneg_right h1m (show 0 ≤ β ^ 2 * Real.log (a : ℝ) by positivity)
              linarith only [hm, show (1 - β) * (β ^ 2 * Real.log (a : ℝ)) = (1 - β) * β ^ 2 * Real.log (a : ℝ) by ring]
            exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) (by linarith only [h2, h3])
          have hr1_le2 : (r₁ : ℝ) ≤ s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
            have hβ1 : (1 - β) * β ^ 2 ≤ 1 := by
              have hb2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ_half]
              nlinarith only [hβ0, hβ_half, hb2]
            refine le_trans hr1_le_rat (div_le_div_of_nonneg_left hsmax_pos.le (by positivity) ?_)
            nlinarith only [hβ1, hloga_pos]
          have h500 : 384 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) + s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
                + s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
              ≤ 500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by
            rw [show 384 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) + s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
                + s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) = 386 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) by ring]
            exact div_le_div_of_nonneg_right (by linarith only [hsmax_pos]) (by positivity)
          linarith only [hS_le, hcnt, hnum_le, hr1_le2, h1_le_rat, h500]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum : (B_blk.card : ℝ) ≤ (K_max : ℝ) * (500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ))) := by
      have h1 : (B_blk.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K_max,
          ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ) := by exact_mod_cast hpart
      have h2 := Finset.sum_le_sum hfiber
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have hKmax_smax : (K_max : ℝ) * s_max ≤ 120 * (b : ℝ) := by
      have hK_lt : (K_max : ℝ) ≤ 5 * (b : ℝ) * q_b / Real.log (a : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) by positivity)
        have hge1 : 1 ≤ (b : ℝ) * q_b / Real.log (a : ℝ) := by
          rw [one_le_div hloga_pos]
          have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
          have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.2.1
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hbp : (b : ℝ) ^ (1 / 3 : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have hm := mul_le_mul_of_nonneg_left hplo_b hb_pos.le
            have hsp : (b : ℝ) * (b : ℝ) ^ (-(2 / 3 : ℝ)) = (b : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
              rw [← Real.rpow_add hb_pos]; norm_num
            rwa [← mul_assoc, hsp] at hm
          have h1b : (1 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hb_ge1 (by norm_num)
          have hlogb_sq : Real.log (a : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb_ge, hloga_ge]
          have hbp_ge : (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have h1 := mul_le_mul_of_nonneg_right h1b (sq_nonneg (Real.log (b : ℝ)))
            linarith only [hbp, h1]
          have hbq : (b : ℝ) * p b ≤ (b : ℝ) * q_b := mul_le_mul_of_nonneg_left hqb_ge hb_pos.le
          linarith only [hlogb_sq, hbp_ge, hbq]
        linarith only [hlt, hge1, show 4 * (b : ℝ) * q_b / Real.log (a : ℝ) + (b : ℝ) * q_b / Real.log (a : ℝ) = 5 * (b : ℝ) * q_b / Real.log (a : ℝ) by ring]
      have hprod : (5 * (b : ℝ) * q_b / Real.log (a : ℝ)) * s_max ≤ 120 * (b : ℝ) := by
        dsimp only [s_max]
        have hrw : 5 * (b : ℝ) * q_b / Real.log (a : ℝ) * (12 * Real.log (b : ℝ) / q_b)
            = 60 * (b : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by field_simp [hqb_pos.ne', hloga_pos.ne']; ring
        rw [hrw]
        have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := (div_le_iff₀ hloga_pos).mpr hlogb_le2a
        nlinarith only [hrat, hb_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hK_lt hsmax_pos.le) hprod
    have hfin : (K_max : ℝ) * (500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)))
        ≤ 200000 / ((1 - β) * β ^ 2) * (b : ℝ) / Real.log (N₀ : ℝ) := by
      have hrw1 : (K_max : ℝ) * (500 * s_max / ((1 - β) * β ^ 2 * Real.log (a : ℝ)))
          = 500 * ((K_max : ℝ) * s_max) / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) := by ring
      rw [hrw1]
      have h1 : 500 * ((K_max : ℝ) * s_max) / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
          ≤ 60000 * (b : ℝ) / ((1 - β) * β ^ 2 * Real.log (a : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith only [hKmax_smax]) (by positivity)
      have h2 : 60000 * (b : ℝ) / ((1 - β) * β ^ 2 * Real.log (a : ℝ))
          ≤ 180000 * (b : ℝ) / ((1 - β) * β ^ 2 * Real.log (N₀ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hlogN₀_le3a (show 0 ≤ 60000 * (b : ℝ) * ((1 - β) * β ^ 2) by positivity)
        linarith only [hm, show 60000 * (b : ℝ) * ((1 - β) * β ^ 2 * Real.log (N₀ : ℝ)) = 60000 * (b : ℝ) * ((1 - β) * β ^ 2) * Real.log (N₀ : ℝ) by ring,
          show 180000 * (b : ℝ) * ((1 - β) * β ^ 2 * Real.log (a : ℝ)) = 60000 * (b : ℝ) * ((1 - β) * β ^ 2) * (3 * Real.log (a : ℝ)) by ring]
      have h3 : 180000 * (b : ℝ) / ((1 - β) * β ^ 2 * Real.log (N₀ : ℝ))
          ≤ 200000 / ((1 - β) * β ^ 2) * (b : ℝ) / Real.log (N₀ : ℝ) := by
        rw [show 200000 / ((1 - β) * β ^ 2) * (b : ℝ) / Real.log (N₀ : ℝ) = 200000 * (b : ℝ) / ((1 - β) * β ^ 2 * Real.log (N₀ : ℝ)) by
          field_simp [h1mβ.ne', hβsq_pos.ne', hlogN₀_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hb_pos]) (by positivity)
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hsum hfin

/-! ### Part 4: Theorem 1.4(b) in `G(n, p)` for Logarithmic Densities `p(n) = c / (log n)^α` (Regime C) -/

set_option maxHeartbeats 1000000 in
/-- **THEOREM 1.4(b) IN `G(n, p)` (LOGARITHMIC DENSITIES `p(n) = c / (log n)^α`, REGIME C):**
For fixed `α > 1, c > 0` or `α = 1, 0 < c < 2`, and `ω(n) → ∞` with `ω(n) ≤ log n` and
`ω(n) * √(p(n)) → 0`, there exists a natural-density-1 set `S_eq ⊆ ℕ` with exceptional proportion
`O(1 / log s₀(N₀))` on `[1, N₀]` (where `s₀(N₀) := ⌊N₀ / K_eq(N₀, p(N₀))⌋₊`) along which
`P_{G(n, p(n))}(χ_eq(G) = K_eq(n, p(n))) → 1`! -/
theorem main_thm_1_4b_equitable_gnp_ae_one_point_log {α c : ℝ}
    (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2))
    (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log (n : ℝ)) ^ α)) atTop (nhds 0)) :
    let p : ℕ → ℝ := fun n => c / (Real.log (n : ℝ)) ^ α
    ∃ S_eq : Set ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S_eq →
        1 - δ ≤ gnpProb n (p n) (fun G =>
          equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
        let s0_N₀ : ℕ := N₀ / K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀)
        (((Finset.Icc 1 N₀).filter (fun n => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (s0_N₀ : ℝ)) := by
  intro p
  obtain ⟨hα1, hc0, hε0, hε2, hp_lo, hp_hi, hnp4⟩ := log_density_eventually_in_range hreg
  set ε : ℝ := if 1 < α then 1 else (2 - c) / 2
  set S_eq := goodSetGnpEq p ω
  have hred := gnp_one_point_reduction hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hωp_zero
  refine ⟨S_eq, hred.2.2.1, ?_⟩
  -- Choose `L_req` large enough that `Real.log ((1/20) * (Real.log a)^2)` dominates `100 * α + 2000` and `100 * (α + 1) + 100`!
  set L_req : ℝ := max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2))
    (max (Real.exp (20 * α + 500)) (100 * α + 2000))
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      10000 ≤ n ∧ L_req ≤ Real.log (n : ℝ) ∧
      (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n ∧
      p n ≤ (2 - ε) / Real.log (n : ℝ) ∧ 4 ≤ (n : ℝ) * p n ∧
      4 ≤ ω n ∧ ω n ≤ Real.log (n : ℝ) ∧ ω n * Real.sqrt (p n) ≤ 1 / 100 ∧
      (n ∉ S_eq →
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
         Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 10000, tendsto_log_nat_atTop.eventually_ge_atTop L_req,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 : ℝ) ^ 6),
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hp_lo, hp_hi, hnp4, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hred.2.2.2] with
      n hn hlog hn001 hlog2r hlo hhi hnp hω4 hωhi hωp hbad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact ⟨hn, hlog, hn001, (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r, hlo, hhi, hnp, hω4, hωhi, hωp, hbad⟩
  rw [Filter.eventually_atTop] at hall_ev
  rcases hall_ev with ⟨M₀, hM₀⟩
  refine ⟨100000, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max ((M₀ + 2) ^ 2) 100000, fun N₀ hN₀ => ?_⟩
  dsimp only
  set s0_N₀ : ℕ := N₀ / K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀)
  have hM₀_lt : M₀ < Nat.sqrt N₀ := by
    have h1 : (M₀ + 2) ^ 2 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have h2 : M₀ + 2 ≤ Nat.sqrt N₀ := (Nat.le_sqrt).mpr (by nlinarith only [h1])
    omega
  have hN₀M : M₀ ≤ N₀ := by have h1 := le_trans (le_max_left _ _) hN₀; nlinarith only [h1]
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN₀; omega)
  obtain ⟨hN₀10, hlogN₀_req, hN₀001, hN₀log2, hN₀lo, hN₀hi, _, hN₀ω4, hN₀ωhi, hN₀ωp, _⟩ := hM₀ N₀ hN₀M
  have hlogN₀_ge : (10 : ℝ) ^ 12 ≤ Real.log (N₀ : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogN₀_req
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by linarith only [hlogN₀_ge]
  have hlocN₀ := gnp_threshold_m0_bounds hε0 hε2 hN₀10 (le_trans (le_max_left _ _) hlogN₀_req)
    hN₀001 hN₀log2 hN₀lo hN₀hi hN₀ω4 hN₀ωhi hN₀ωp
  dsimp only at hlocN₀
  have hs0_N₀_ge : (1 / 40 : ℝ) * (Real.log (N₀ : ℝ)) ^ 2 ≤ (s0_N₀ : ℝ) := by
    have hKeq1 : 1 ≤ K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) := le_trans hlocN₀.2.2.2.2.2.1 hlocN₀.2.2.2.2.2.2.1
    have hdiv := Nat.div_add_mod N₀ (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀))
    have hmod_lt : ((N₀ % K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℕ) : ℝ)
        < (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) := by exact_mod_cast Nat.mod_lt N₀ hKeq1
    have hR : (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) * (s0_N₀ : ℝ)
        + ((N₀ % K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℕ) : ℝ) = (N₀ : ℝ) := by exact_mod_cast hdiv
    have hKpos : (0 : ℝ) < (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) := Nat.cast_pos.mpr hKeq1
    have hs_diff : (N₀ : ℝ) / (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) - 1 ≤ (s0_N₀ : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hKpos]; nlinarith only [hR, hmod_lt]
    nlinarith only [hs_diff, hlocN₀.2.2.2.2.2.2.2.2.1, hlogN₀_ge]
  have hs0_N₀_le : (s0_N₀ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.div_le_self N₀ _
  have hs0_N₀_ub : (s0_N₀ : ℝ) ≤ 6 * Real.log (N₀ : ℝ) / (-Real.log (1 - p N₀)) := by
    have hKeq1 : 1 ≤ K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) := le_trans hlocN₀.2.2.2.2.2.1 hlocN₀.2.2.2.2.2.2.1
    have h1 : (s0_N₀ : ℝ) ≤ (N₀ : ℝ) / (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hKeq1)]
      exact_mod_cast Nat.div_mul_le_self N₀ _
    have h2 : (N₀ : ℝ) / (K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ)
        ≤ (N₀ : ℝ) / (K_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀) : ℝ) :=
      div_le_div_of_nonneg_left hN₀_pos.le (Nat.cast_pos.mpr hlocN₀.2.2.2.2.2.1) (by exact_mod_cast hlocN₀.2.2.2.2.2.2.1)
    exact le_trans h1 (le_trans h2 hlocN₀.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hlogs0_pos : 0 < Real.log (s0_N₀ : ℝ) := by
    refine Real.log_pos ?_; nlinarith only [hs0_N₀_ge, hlogN₀_ge]
  have hdyad := dyadic_bad_count_le (B := fun n => n ∉ S_eq) (N₀ := N₀) (m_lo := Nat.sqrt N₀)
    (C := 40000) (G := Real.log (s0_N₀ : ℝ)) (by norm_num) hlogs0_pos ?_
  · have hsq_le : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) := by
      have hsq : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN₀_pos.le, sq]; exact_mod_cast Nat.sqrt_le N₀
      have hlog_le : Real.log (s0_N₀ : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log (by nlinarith only [hs0_N₀_ge, hlogN₀_ge]) hs0_N₀_le
      have hlog_sq : Real.log (N₀ : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        have ha : Real.log (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hN₀_pos] at h; linarith
        have hb : 4 ≤ (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (N₀ : ℝ) := by norm_num; exact_mod_cast (show 256 ≤ N₀ by have := le_trans (le_max_right _ _) hN₀; omega)
          have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        have hsp : (N₀ : ℝ) ^ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N₀ : ℝ) := by
          rw [← Real.rpow_add hN₀_pos, Real.sqrt_eq_rpow]; norm_num
        nlinarith only [ha, hb, hsp, Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ)]
      rw [le_div_iff₀ hlogs0_pos]
      have h1 := mul_le_mul hsq (le_trans hlog_le hlog_sq) hlogs0_pos.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hN₀_pos.le] at h1
    rw [div_le_iff₀ hN₀_pos]
    have hcoeff : 80001 * (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) ≤ 100000 / Real.log (s0_N₀ : ℝ) * (N₀ : ℝ) := by
      rw [show 100000 / Real.log (s0_N₀ : ℝ) * (N₀ : ℝ) = 100000 * (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hN₀_pos]) hlogs0_pos.le
    linarith only [hdyad, hsq_le, hcoeff,
      show (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) + 2 * 40000 * (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) = 80001 * (N₀ : ℝ) / Real.log (s0_N₀ : ℝ) by ring]
  · intro a b ha_gt hab hb_le hb2a
    have ha_ge : M₀ ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloga_req := (hM₀ a ha_ge).2.1
    have hloga_ge : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hloga_req
    have hloga_exp : Real.exp (20 * α + 500) ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hloga_req
    have hloga_α : 100 * α + 2000 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hloga_req
    have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hloga_ge]
    have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
    have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
    have hlogb_le2a : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
      have h1 : Real.log (b : ℝ) ≤ Real.log (2 * (a : ℝ)) := Real.log_le_log hb_pos (by exact_mod_cast hb2a)
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogN₀_le3a : Real.log (N₀ : ℝ) ≤ 3 * Real.log (a : ℝ) := by
      have hN₀_le_a2 : (N₀ : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : N₀ < (Nat.sqrt N₀ + 1) ^ 2 := Nat.lt_succ_sqrt' N₀
        exact_mod_cast (show N₀ ≤ a ^ 2 by nlinarith only [hnat, ha_gt])
      have h1 := Real.log_le_log hN₀_pos hN₀_le_a2
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hloga_pos]
    set q_b : ℝ := -Real.log (1 - p b)
    have hpb_pos : 0 < p b := div_pos hc0 (Real.rpow_pos_of_pos hlogb_pos α)
    have hpb_le14 : p b ≤ 1 / 4 := by
      have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
      have h2 : (2 - ε) / Real.log (b : ℝ) ≤ 2 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le
      have h3 : 2 / Real.log (b : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogb_pos (by norm_num)]; linarith only [hloga_ge, hlogb_ge]
      linarith only [h1, h2, h3]
    have hqb_pos : 0 < q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14]), hpb_pos]
    set K_max : ℕ := Nat.ceil (4 * (b : ℝ) * q_b / Real.log (a : ℝ))
    set s_max : ℝ := 12 * Real.log (b : ℝ) / q_b
    have hsmax_pos : 0 < s_max := by dsimp only [s_max]; positivity
    -- Compare `Real.log s0_N₀` with `Real.log s_max`! Since `s0_N₀ ≤ 6 * log N₀ / q(p(N₀))` and `log N₀ ≤ 3 * log a`:
    have hlogs0_le : Real.log (s0_N₀ : ℝ) ≤ 2 * Real.log s_max := by
      have hqb_le_2pb : q_b ≤ 2 * p b := by
        have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
        have hp2 : p b ^ 2 ≤ p b := by nlinarith only [hpb_pos, hpb_le14]
        dsimp only [q_b]; linarith only [hq, hp2]
      have hqN₀_ge : p N₀ ≤ -Real.log (1 - p N₀) := by
        have hpN4 : p N₀ ≤ 1 / 4 := by
          have h2 : (2 - ε) / Real.log (N₀ : ℝ) ≤ 2 / Real.log (N₀ : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogN₀_pos.le
          have h3 : 2 / Real.log (N₀ : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogN₀_pos (by norm_num)]; linarith only [hlogN₀_ge]
          linarith only [hN₀hi, h2, h3]
        linarith only [log_one_sub_le (show p N₀ < 1 by linarith only [hpN4])]
      have hpN₀_pos : 0 < p N₀ := div_pos hc0 (Real.rpow_pos_of_pos hlogN₀_pos α)
      have hratio_p : p b / p N₀ ≤ (3 : ℝ) ^ α := by
        dsimp only [p]
        have hrw : (c / Real.log (b : ℝ) ^ α) / (c / Real.log (N₀ : ℝ) ^ α) = (Real.log (N₀ : ℝ) / Real.log (b : ℝ)) ^ α := by
          rw [Real.div_rpow hlogN₀_pos.le hlogb_pos.le]
          field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogb_pos α).ne', (Real.rpow_pos_of_pos hlogN₀_pos α).ne']
        rw [hrw]
        have h3 : Real.log (N₀ : ℝ) / Real.log (b : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hlogb_pos]; linarith only [hlogN₀_le3a, hlogb_ge]
        exact Real.rpow_le_rpow (by positivity) h3 (by linarith only [hα1])
      have hs0_le_mul : (s0_N₀ : ℝ) ≤ 3 * (3 : ℝ) ^ α * s_max := by
        have h1 : 6 * Real.log (N₀ : ℝ) / (-Real.log (1 - p N₀)) ≤ 6 * (3 * Real.log (b : ℝ)) / p N₀ :=
          div_le_div₀ (by positivity) (by linarith only [hlogN₀_le3a, hlogb_ge]) hpN₀_pos hqN₀_ge
        have h2 : 18 * Real.log (b : ℝ) / p N₀ ≤ 3 * (3 : ℝ) ^ α * (12 * Real.log (b : ℝ) / (2 * p b)) := by
          have heq : 3 * (3 : ℝ) ^ α * (12 * Real.log (b : ℝ) / (2 * p b)) = 18 * Real.log (b : ℝ) / p N₀ * ((3 : ℝ) ^ α / (p b / p N₀)) := by
            field_simp [hpb_pos.ne', hpN₀_pos.ne']; ring
          rw [heq]; have hge1 : 1 ≤ (3 : ℝ) ^ α / (p b / p N₀) := (one_le_div (by positivity)).mpr hratio_p
          have hnn : 0 ≤ 18 * Real.log (b : ℝ) / p N₀ := by positivity
          nlinarith only [hge1, hnn]
        have h3 : 12 * Real.log (b : ℝ) / (2 * p b) ≤ s_max := div_le_div_of_nonneg_left (by positivity) hqb_pos hqb_le_2pb
        have h4 : 3 * (3 : ℝ) ^ α * (12 * Real.log (b : ℝ) / (2 * p b)) ≤ 3 * (3 : ℝ) ^ α * s_max :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith only [hs0_N₀_ub, h1, h2, h4, show 6 * (3 * Real.log (b : ℝ)) / p N₀ = 18 * Real.log (b : ℝ) / p N₀ by ring]
      have hsmax_ge_exp : Real.exp (20 * α + 500) ≤ s_max := by
        have hqb_le3 : q_b ≤ 3 / Real.log (b : ℝ) := by
          have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
          have h2 : p b ≤ 2 / Real.log (b : ℝ) := le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le)
          have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
          have hp2 : p b ^ 2 ≤ 1 / Real.log (b : ℝ) := by
            have ha := pow_le_pow_left₀ hpb_pos.le h2 2
            have hb : (2 / Real.log (b : ℝ)) ^ 2 ≤ 1 / Real.log (b : ℝ) := by
              rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogb_pos) hlogb_pos]; nlinarith only [hloga_ge, hlogb_ge]
            exact le_trans ha hb
          dsimp only [q_b]; linarith only [hq, h2, hp2, show 2 / Real.log (b : ℝ) + 1 / Real.log (b : ℝ) = 3 / Real.log (b : ℝ) by ring]
        have hs_big : 4 * (Real.log (b : ℝ)) ^ 2 ≤ s_max := by
          dsimp only [s_max]; rw [le_div_iff₀ hqb_pos]
          have h1 := mul_le_mul_of_nonneg_left hqb_le3 (show 0 ≤ 4 * (Real.log (b : ℝ)) ^ 2 by positivity)
          have hrw : 4 * (Real.log (b : ℝ)) ^ 2 * (3 / Real.log (b : ℝ)) = 12 * Real.log (b : ℝ) := by field_simp [hlogb_pos.ne']; ring
          linarith only [h1, hrw]
        nlinarith only [hs_big, hlogb_ge, hloga_ge, hloga_exp]
      have hlog_smax_big : 20 * α + 500 ≤ Real.log s_max := by
        have h := Real.log_le_log (Real.exp_pos _) hsmax_ge_exp; rwa [Real.log_exp] at h
      have h1 := Real.log_le_log (by nlinarith only [hs0_N₀_ge, hlogN₀_ge]) hs0_le_mul
      rw [Real.log_mul (by positivity) hsmax_pos.ne', Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α).ne',
        Real.log_rpow (by norm_num)] at h1
      have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      nlinarith only [h1, hl3, hlog_smax_big, hα1]
    have hlog_smax_big : 20 * α + 500 ≤ Real.log s_max := by
      have hqb_le3 : q_b ≤ 3 / Real.log (b : ℝ) := by
        have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
        have h2 : p b ≤ 2 / Real.log (b : ℝ) := le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le)
        have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
        have hp2 : p b ^ 2 ≤ 1 / Real.log (b : ℝ) := by
          have ha := pow_le_pow_left₀ hpb_pos.le h2 2
          have hb : (2 / Real.log (b : ℝ)) ^ 2 ≤ 1 / Real.log (b : ℝ) := by
            rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogb_pos) hlogb_pos]; nlinarith only [hloga_ge, hlogb_ge]
          exact le_trans ha hb
        dsimp only [q_b]; linarith only [hq, h2, hp2, show 2 / Real.log (b : ℝ) + 1 / Real.log (b : ℝ) = 3 / Real.log (b : ℝ) by ring]
      have hs_big : 4 * (Real.log (b : ℝ)) ^ 2 ≤ s_max := by
        dsimp only [s_max]; rw [le_div_iff₀ hqb_pos]
        have h1 := mul_le_mul_of_nonneg_left hqb_le3 (show 0 ≤ 4 * (Real.log (b : ℝ)) ^ 2 by positivity)
        have hrw : 4 * (Real.log (b : ℝ)) ^ 2 * (3 / Real.log (b : ℝ)) = 12 * Real.log (b : ℝ) := by field_simp [hlogb_pos.ne']; ring
        linarith only [h1, hrw]
      have hs_exp : Real.exp (20 * α + 500) ≤ s_max := by nlinarith only [hs_big, hlogb_ge, hloga_ge, hloga_exp]
      have h := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at h
    have hlog_smax_pos : 0 < Real.log s_max := by linarith only [hlog_smax_big, hα1]
    have hqn_mono_step : ∀ x, a ≤ x → x < b →
        (x : ℝ) * (-Real.log (1 - p x)) ≤ ((x + 1 : ℕ) : ℝ) * (-Real.log (1 - p (x + 1))) := by
      intro x hxa hxb
      have hxM : M₀ ≤ x := le_trans ha_ge hxa
      obtain ⟨hx10, hlogx_req, _, _, _, hxhi, hxnp, _, _, _, _⟩ := hM₀ x hxM
      have hlogx12 : (10 : ℝ) ^ 12 ≤ Real.log (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogx_req
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith only [hlogx12]
      have hlogx_ge : max 100 (4 * α) ≤ Real.log (x : ℝ) := by
        have ha1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogx_req
        exact max_le (by linarith only [hlogx12]) (by linarith only [ha1, hα1])
      have hpx4 : p x ≤ 1 / 4 := by
        have h1 : (2 - ε) / Real.log (x : ℝ) ≤ 2 / Real.log (x : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogx_pos.le
        have h2 : 2 / Real.log (x : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogx_pos (by norm_num)]; linarith only [hlogx12]
        linarith only [hxhi, h1, h2]
      exact (log_seq_step_bounds hα1 hc0 hx10 hlogx_ge hpx4 hxnp).2.2.2
    have hn_prop : ∀ n ∈ Finset.Icc a b,
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        1 ≤ k ∧ k ≤ K_max ∧ (n : ℝ) / (k : ℝ) ≤ s_max ∧
        |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ) := by
      intro n hn_mem
      have hnb := Finset.mem_Icc.mp hn_mem
      have ha_n : M₀ ≤ n := le_trans ha_ge hnb.1
      obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n ha_n
      have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
      dsimp only at hloc
      obtain ⟨_, _, _, _, _, hK1, hK_Keq, _, _, _, hKeq_qs, hKeq_ub, hsK_ub, _⟩ := hloc
      have hKeq1 : 1 ≤ K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) := le_trans hK1 hK_Keq
      have hnq_le_bq : (n : ℝ) * (-Real.log (1 - p n)) ≤ (b : ℝ) * q_b := by
        have haux : ∀ y, n ≤ y → y ≤ b → (n : ℝ) * (-Real.log (1 - p n)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
          intro y hny hyb
          induction y, hny using Nat.le_induction with
          | base => exact le_rfl
          | succ y hny' ih => exact le_trans (ih (by omega)) (hqn_mono_step y (by omega) (by omega))
        exact haux b hnb.2 le_rfl
      have hloga_le_n : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hnb.1)
      have hlogn_le_b : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hnb.2)
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hloga_pos hloga_le_n
      have hqp_ge_qb : q_b ≤ -Real.log (1 - p n) := by
        have hpb_le_pn : p b ≤ p n := by
          dsimp only [p]
          exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogn_pos α)
            (Real.rpow_le_rpow hlogn_pos.le hlogn_le_b (by linarith only [hα1]))
        have hpn4 : p n ≤ 1 / 4 := by
          have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
          have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hloga_ge, hloga_le_n]
          linarith only [hphi, h1, h2]
        dsimp only [q_b]; linarith [Real.log_le_log (show 0 < 1 - p n by linarith only [hpn4]) (by linarith only [hpb_le_pn] : 1 - p n ≤ 1 - p b)]
      have hk_le_Kmax : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) ≤ K_max := by
        have h1 : (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) :=
          le_trans hKeq_ub (div_le_div₀ (by positivity) (by linarith only [hnq_le_bq]) hloga_pos hloga_le_n)
        have h2 : (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ (K_max : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hs_le_smax : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ s_max := by
        dsimp only [s_max]
        have h1 : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ)
            ≤ (n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_Keq)
        have h2 : 6 * Real.log (n : ℝ) / (-Real.log (1 - p n)) ≤ 6 * Real.log (b : ℝ) / q_b :=
          div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb
        have hpos : 0 < Real.log (b : ℝ) / q_b := div_pos hlogb_pos hqb_pos
        linarith only [h1, hsK_ub, h2, hpos, show 12 * Real.log (b : ℝ) / q_b = 6 * Real.log (b : ℝ) / q_b + 6 * (Real.log (b : ℝ) / q_b) by ring]
      have hqs_a := le_trans hKeq_qs (div_le_div_of_nonneg_left (by norm_num) hloga_pos hloga_le_n)
      exact ⟨hKeq1, hk_le_Kmax, hs_le_smax, hqs_a⟩
    set B_blk := (Finset.Icc a b).filter (fun n => n ∉ S_eq)
    have hpart : B_blk.card ≤ ∑ k ∈ Finset.Icc 1 K_max,
        (B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card := by
      have hsub : B_blk ⊆ (Finset.Icc 1 K_max).biUnion (fun k => B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)) := by
        intro n hn
        have hp := hn_prop n (Finset.mem_filter.mp hn).1
        exact Finset.mem_biUnion.mpr ⟨K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
          Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- Regime C fiber bound: `r₁ := ⌈√s_max⌉₊`, `R_step := 4 * α + 90`, `D := (1 / 4) * log s_max`!
    have hfiber : ∀ k ∈ Finset.Icc 1 K_max,
        ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ 100 * s_max / Real.log s_max := by
      intro k hk_mem
      set S_k := B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
      by_cases hne : S_k.Nonempty
      · set n₁ := S_k.min' hne
        set n₂ := S_k.max' hne
        have hn1_mem := Finset.min'_mem S_k hne
        have hn2_mem := Finset.max'_mem S_k hne
        have hn1_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1_mem).1).1
        have hn2_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2_mem).1).1
        have hn12 : n₁ ≤ n₂ := Finset.min'_le S_k n₂ hn2_mem
        have hk_eq1 : K_eq_gnm n₁ (M_ceil n₁ (p n₁) (ω n₁)) (1 / ω n₁) = k := (Finset.mem_filter.mp hn1_mem).2
        have hk_eq2 : K_eq_gnm n₂ (M_ceil n₂ (p n₂) (ω n₂)) (1 / ω n₂) = k := (Finset.mem_filter.mp hn2_mem).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hqs_Icc : ∀ n, n₁ ≤ n → n ≤ n₂ →
            |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
              ≤ 215 / Real.log (a : ℝ) := by
          refine qs_close_on_Icc_of_endpoint_close (p := p) (a := a) (n₁ := n₁) (n₂ := n₂) (k := k)
            (hM₀ a ha_ge).1 hloga_ge hn1_ab.1 hn12 hk1 ?_ ?_ ?_ ?_
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have hlogn_ge : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM₀ n hnM).2.1
            have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge]
            have h1 := (hM₀ n hnM).2.2.2.2.2.1
            have h2 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h3 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn_ge]
            exact ⟨div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α), by linarith only [h1, h2, h3]⟩
          · intro n hn1 hn2; exact hqn_mono_step n (le_trans hn1_ab.1 hn1) (lt_of_lt_of_le hn2 hn2_ab.2)
          · have h := (hn_prop n₁ (Finset.mem_Icc.mpr hn1_ab)).2.2.2; rwa [hk_eq1] at h
          · have h := (hn_prop n₂ (Finset.mem_Icc.mpr hn2_ab)).2.2.2; rwa [hk_eq2] at h
        have hk_bounds1 : (n₁ : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧ k ≤ n₁ := by
          have hn1M : M₀ ≤ n₁ := le_trans ha_ge hn1_ab.1
          obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n₁ hn1M
          have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          dsimp only at hloc; rw [hk_eq1] at hloc
          exact ⟨le_trans hloc.2.2.2.2.1 (by exact_mod_cast hloc.2.2.2.2.2.2.1), hloc.2.2.2.2.2.2.2.1⟩
        have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (a : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h1; rwa [Real.log_rpow ha_pos] at this
        -- Check `s_max ≤ 12 * b^{2/3} / log b` (actually from `p b ≥ b^{-2/3} (log b)^2`!):
        have hsmax_le_b23 : s_max ≤ 12 * (b : ℝ) ^ (2 / 3 : ℝ) / Real.log (b : ℝ) := by
          have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.1
          have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
          dsimp only [s_max]
          have h1 : 12 * Real.log (b : ℝ) / q_b ≤ 12 * Real.log (b : ℝ) / ((b : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (b : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hplo_b hqb_ge)
          refine le_trans h1 (le_of_eq ?_)
          rw [Real.rpow_neg hb_pos.le]
          field_simp [hlogb_pos.ne', (Real.rpow_pos_of_pos hb_pos (2 / 3 : ℝ)).ne']
        set r₁ : ℕ := Nat.ceil (Real.sqrt s_max)
        have hsmax_ge_sq : Real.exp (20 * α + 500) ≤ s_max := by
          have h := Real.exp_le_exp.mpr hlog_smax_big; rwa [Real.exp_log hsmax_pos] at h
        have hsqrt_ge : Real.exp (10 * α + 250) ≤ Real.sqrt s_max := by
          rw [Real.le_sqrt (Real.exp_pos _).le hsmax_pos.le, ← Real.exp_natCast_mul]
          refine le_trans (Real.exp_le_exp.mpr ?_) hsmax_ge_sq; push_cast; linarith
        have hr1_R_le : (r₁ : ℝ) * (4 * α + 90) ≤ s_max := by
          have h1 : (r₁ : ℝ) ≤ 2 * Real.sqrt s_max := by
            have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg s_max)
            have hge1 : 1 ≤ Real.sqrt s_max := le_trans (by linarith [Real.add_one_le_exp (10 * α + 250), hα1]) hsqrt_ge
            linarith only [hlt, hge1]
          have h2 : 2 * (4 * α + 90) ≤ Real.sqrt s_max := by
            have h3 : 2 * (4 * α + 90) ≤ (10 * α + 250) + 1 := by linarith only [hα1]
            exact le_trans h3 (le_trans (Real.add_one_le_exp (10 * α + 250)) hsqrt_ge)
          have h3 := mul_le_mul h1 (show (4 * α + 90 : ℝ) ≤ Real.sqrt s_max / 2 by linarith only [h2]) (by positivity) (by positivity)
          have hrw : 2 * Real.sqrt s_max * (Real.sqrt s_max / 2) = s_max := by
            rw [show 2 * Real.sqrt s_max * (Real.sqrt s_max / 2) = Real.sqrt s_max * Real.sqrt s_max by ring, Real.mul_self_sqrt hsmax_pos.le]
          linarith only [h3, hrw]
        have hr1_le_rat : (r₁ : ℝ) ≤ s_max / Real.log s_max := by
          rw [le_div_iff₀ hlog_smax_pos]
          have h1 : (r₁ : ℝ) ≤ 2 * Real.sqrt s_max := by
            have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg s_max)
            have hge1 : 1 ≤ Real.sqrt s_max := le_trans (by linarith [Real.add_one_le_exp (10 * α + 250), hα1]) hsqrt_ge
            linarith only [hlt, hge1]
          have hlog_sq : Real.log s_max ≤ Real.sqrt s_max / 2 := by
            have h := Real.log_le_sub_one_of_pos (show 0 < s_max ^ (1 / 4 : ℝ) by positivity)
            rw [Real.log_rpow hsmax_pos] at h
            have h4 : 8 ≤ s_max ^ (1 / 4 : ℝ) := by
              have ha : (8 : ℝ) ^ (4 : ℕ) ≤ s_max := by
                have h1' : (8 : ℝ) ^ (4 : ℕ) ≤ Real.exp 10 := by
                  have h2' := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num) 8
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2'
                  norm_num at h2'; linarith
                have h3' : Real.exp 10 ≤ Real.exp (20 * α + 500) := Real.exp_le_exp.mpr (by linarith only [hα1])
                linarith only [h1', h3', hsmax_ge_sq]
              have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 4 by norm_num)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
            have hsp : s_max ^ (1 / 4 : ℝ) * s_max ^ (1 / 4 : ℝ) = Real.sqrt s_max := by
              rw [← Real.rpow_add hsmax_pos, Real.sqrt_eq_rpow]; norm_num
            nlinarith only [h, h4, hsp, Real.rpow_pos_of_pos hsmax_pos (1 / 4 : ℝ)]
          have h2 := mul_le_mul h1 hlog_sq hlog_smax_pos.le (by positivity)
          have hrw : 2 * Real.sqrt s_max * (Real.sqrt s_max / 2) = s_max := by
            rw [show 2 * Real.sqrt s_max * (Real.sqrt s_max / 2) = Real.sqrt s_max * Real.sqrt s_max by ring, Real.mul_self_sqrt hsmax_pos.le]
          linarith only [h2, hrw]
        have hsqrt_le_k : Real.sqrt s_max ≤ (k : ℝ) / 100 := by
          have hk_ge_a13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have hb_le2a : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have h1 : s_max ≤ 24 * (a : ℝ) ^ (2 / 3 : ℝ) / Real.log (a : ℝ) := by
            have ha : (b : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (a : ℝ) ^ (2 / 3 : ℝ) := by
              have h := Real.rpow_le_rpow hb_pos.le hb_le2a (show (0 : ℝ) ≤ 2 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) ha_pos.le] at h
              have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [h, h2, Real.rpow_pos_of_pos ha_pos (2 / 3 : ℝ)]
            have hb' := div_le_div₀ (by positivity) (by linarith only [ha] : 12 * (b : ℝ) ^ (2 / 3 : ℝ) ≤ 24 * (a : ℝ) ^ (2 / 3 : ℝ)) hloga_pos hlogb_ge
            exact le_trans hsmax_le_b23 hb'
          have h2 : 24 * (a : ℝ) ^ (2 / 3 : ℝ) / Real.log (a : ℝ) ≤ ((a : ℝ) ^ (1 / 3 : ℝ) / 100) ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]
            norm_num; rw [div_le_div_iff₀ hloga_pos (by norm_num)]
            nlinarith only [hloga_ge, Real.rpow_pos_of_pos ha_pos (2 / 3 : ℝ)]
          have h3 : ((a : ℝ) ^ (1 / 3 : ℝ) / 100) ^ 2 ≤ ((k : ℝ) / 100) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hk_ge_a13 (by norm_num)) 2
          exact le_trans h1 (le_trans h2 h3)
        have h2r1_le_k : 2 * r₁ ≤ k := by
          have hr1_lt : (r₁ : ℝ) < Real.sqrt s_max + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
          have hge1 : 1 ≤ Real.sqrt s_max := le_trans (by linarith [Real.add_one_le_exp (10 * α + 250), hα1]) hsqrt_ge
          exact_mod_cast (show (2 * r₁ : ℝ) ≤ (k : ℝ) by linarith only [hr1_lt, hge1, hsqrt_le_k])
        have hdrift_dom : 2 * ((r₁ : ℝ) * (4 * α + 90)) ≤ ((k - r₁ : ℕ) : ℝ) * ((1 / 4 : ℝ) * Real.log s_max) := by
          have hkr_ge : (k : ℝ) / 2 ≤ ((k - r₁ : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : r₁ ≤ k)]
            have h2r : 2 * (r₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2r1_le_k
            linarith only [h2r]
          have hr1_le : (r₁ : ℝ) ≤ (k : ℝ) / 50 := by
            have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg s_max)
            have hge1 : 1 ≤ Real.sqrt s_max := le_trans (by linarith [Real.add_one_le_exp (10 * α + 250), hα1]) hsqrt_ge
            linarith only [hlt, hge1, hsqrt_le_k]
          have hα_le : 4 * α + 90 ≤ (1 / 4 : ℝ) * Real.log s_max := by linarith only [hlog_smax_big, hα1]
          have h1 := mul_le_mul hr1_le hα_le (by positivity) (by positivity)
          nlinarith only [h1, hkr_ge, hlog_smax_pos, hk_pos]
        let f : ℕ → ℝ := fun n => Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k)
        have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
          intro n hn
          have hn_B := (Finset.mem_filter.mp hn).1
          have hkn_eq : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
          have hn_ab := (Finset.mem_filter.mp hn_B).1
          have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2.2 (Finset.mem_filter.mp hn_B).2
          dsimp only at hbad; rw [hkn_eq] at hbad
          have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
          · dsimp only [f]; linarith only [hbad.1, hs_le, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
          · dsimp only [f]; linarith only [hbad.2, hs_le]
        -- Common step prep for Regime C:
        have hstep_prepC : ∀ n, n₁ ≤ n → n < n₂ →
            let m := Nat.floor (p n * (n.choose 2 : ℝ))
            let m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
            let s : ℝ := (n : ℝ) / (k : ℝ)
            let q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
            0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k ∧
            10000 ≤ n ∧ (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) ∧ (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
            k ≤ n ∧ 1 ≤ m ∧ m ≤ m₁ ∧ m₁ < (n + 1).choose 2 ∧
            (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) ∧
            (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
            q_n * s ≤ 7 * Real.log (n : ℝ) ∧
            |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 ∧
            ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) ≤ 2 * α + 4 := by
          intro n hn1 hn2
          have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
          have hn1M : M₀ ≤ n + 1 := by omega
          obtain ⟨hn10, hlogn_req, hn001, hlog2, hplo, hphi, hnp, hω4, hωhi, hωp, _⟩ := hM₀ n hnM
          obtain ⟨hn1_10, hlogn1_req, hn1_001, hlog2_1, hplo1, hphi1, _, hω4_1, hωhi_1, hωp_1, _⟩ := hM₀ (n + 1) hn1M
          have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_req
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
          have hlogn1_12 : (10 : ℝ) ^ 12 ≤ Real.log ((n + 1 : ℕ) : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn1_req
          have hloc_n := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          have hloc_n1 := gnp_threshold_m0_bounds hε0 hε2 hn1_10 (le_trans (le_max_left _ _) hlogn1_req) hn1_001 hlog2_1 hplo1 hphi1 hω4_1 hωhi_1 hωp_1
          dsimp only at hloc_n hloc_n1
          set m := Nat.floor (p n * (n.choose 2 : ℝ))
          set m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
          set s : ℝ := (n : ℝ) / (k : ℝ)
          set q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
          have hpn4 : p n ≤ 1 / 4 := by
            have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h1, h2]
          have hlogn_ge : max 100 (4 * α) ≤ Real.log (n : ℝ) := by
            have ha1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogn_req
            exact max_le (by linarith only [hlogn12]) (by linarith only [ha1, hα1])
          have hlogseq := log_seq_step_bounds hα1 hc0 hn10 hlogn_ge hpn4 hnp
          dsimp only at hlogseq
          have hqs_cl : |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc n hn1 hn2.le) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hkn_le : k ≤ n := le_trans hk_bounds1.2 hn1
          have hpm_le2 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) :=
            le_trans hloc_n.2.2.2.1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
          have hpn_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p n := by
            have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have hqs_le7 : q_n * s ≤ 7 * Real.log (n : ℝ) := by
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            linarith only [(abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hloc_n.2.2.1 hqn_ge) (by positivity : 0 ≤ s)) hqs_le7
            have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos']; norm_num
            have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s * (k : ℝ)
                = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by dsimp only [s]; field_simp [hk_pos.ne']
            rw [hrew, hsp] at h2
            have h3 : 14 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos' _).le
            nlinarith only [h2, h3, hlogn_pos]
          have hZ_pos : 0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k := by
            have hFm_le : ∀ j mj : ℕ, 10000 ≤ j → k ≤ j → (j : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) →
                (mj : ℝ) / (j.choose 2 : ℝ) ≤ 1 / 4 → equitableMonoPairs j k + mj ≤ j.choose 2 := by
              intro j mj hj10 hkj hkj_lo hpmj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hN_ge : (j : ℝ) ^ 2 / 4 ≤ (j.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
                nlinarith only [hjR]
              have hN_pos : (0 : ℝ) < (j.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := j) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha : (20 : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ j by omega)
                  have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
                linarith only [h1, hkj_lo]
              have hs_le : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / 10 := div_le_div_of_nonneg_left hj_pos.le (by norm_num) hk10
              have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
              have hF_le : (equitableMonoPairs j k : ℝ) ≤ (j.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hjR, hN_ge, hj_pos]
              have hm_le : (mj : ℝ) ≤ (j.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpmj]
              exact_mod_cast (show ((equitableMonoPairs j k + mj : ℕ) : ℝ) ≤ (j.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
            have hn1_pos' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
            have hk_n1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have ha := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n₁ by omega) : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n₁ : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
              have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [ha, h2, hk_bounds1.1, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
            have hpm_4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := le_trans hpn_le hpn4
            have hpm1_4 : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n1.2.2.2.1
              have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hlogn1_12]
              have h2 : (2 - ε / 2) / Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 / Real.log ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn1_pos.le
              have h3 : 2 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn1_pos (by norm_num)]; linarith only [hlogn1_12]
              linarith only [h1, h2, h3]
            exact ⟨(Z_eq_and_all_gnm_pos hk1 (hFm_le n m hn10 hkn_le (by linarith only [hk_ge_n13, Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ)) (1 / 3 : ℝ)]) hpm_4)).1,
              (Z_eq_and_all_gnm_pos hk1 (hFm_le (n + 1) m₁ hn1_10 (by omega) hk_n1 hpm1_4)).1⟩
          have hs_ge2 : 2 ≤ s := by
            have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
              have hnn : 0 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by positivity
              have hhalf : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 := le_trans hpn_le (by linarith only [hpn4])
              have hq := le_log_one_sub_quad hnn hhalf
              have hsq : ((m : ℝ) / (n.choose 2 : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                have ha := pow_le_pow_left₀ hnn hpm_le2 2
                have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
                exact le_trans ha hb
              dsimp only [q_n]; linarith only [hq, hsq, hpm_le2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
            have hqs_ge : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ q_n * s := by linarith only [(abs_le.mp hqs_cl).1, hlogk_ge3, hloga_ge]
            have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqn_le3 (by positivity : 0 ≤ s))
            have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ 3 * s / Real.log (n : ℝ))
            nlinarith only [h2, hloga_ge, hlogn12]
          have hps_le : p n * s ≤ 3 * Real.log (n : ℝ) := by
            have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1s : (1 / (n.choose 2 : ℝ)) * s ≤ 1 := by
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have h1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN_ge, hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [h1, hnR]
              rw [one_div_mul_eq_div, div_le_one hN_pos]
              exact le_trans (div_le_self (by positivity) (by exact_mod_cast hk1)) h1
            have hm := mul_le_mul_of_nonneg_right (le_trans hpn_ge hqn_ge) (by positivity : 0 ≤ s)
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            linarith only [hm, h1s, (abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hps_le_n : p n * s ≤ (n : ℝ) := by
            have hlogn_le : 3 * Real.log (n : ℝ) ≤ (n : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 10 by positivity)
              rw [Real.log_div (by positivity) (by norm_num)] at h
              have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              linarith only [h, hl10, hnR]
            linarith only [hps_le, hlogn_le]
          have hγ1 : α / (2 * Real.log (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have := le_trans (le_max_right _ _) hlogn_ge; linarith
          have hcancel := edge_increment_partial_cancel (n := n) (m := m) (m₁ := m₁) (p_val := p n) (s := s)
            (γ := α / (2 * Real.log (n : ℝ))) (by omega) hlogseq.2.2.1 (div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)).le
            (by linarith only [hpn4]) hpn_le (by positivity) hγ1 hs_ge2
            (div_le_self (by positivity) (by exact_mod_cast hk1)) hps_le_n hlogseq.2.1
          have hα_term : (α / (2 * Real.log (n : ℝ))) * (p n * s) ≤ 2 * α := by
            have h1 := mul_le_mul_of_nonneg_left hps_le (show 0 ≤ α / (2 * Real.log (n : ℝ)) by positivity)
            have hrw : α / (2 * Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) = (3 / 2 : ℝ) * α := by field_simp [hlogn_pos.ne']
            linarith only [h1, hrw, hα1]
          exact ⟨hZ_pos.1, hZ_pos.2, hn10, hlogn12, hn001, hkn_le, hloc_n.1, hlogseq.2.2.1, hloc_n1.2.1,
            hpm_le2, hk_ge_n13, hqs_le7, hqs_cl, by linarith only [hcancel, hα_term]⟩
        have hstep_rise : ∀ n, n₁ ≤ n → n < n₂ → n % k < r₁ → f (n + 1) ≤ f n + (4 * α + 90) := by
          intro n hn1 hn2 hlt_r1
          obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prepC n hn1 hn2
          have hlast : n % k + 1 < k := by omega
          have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
          have hlog_step := Real.log_le_log hZ1 hstep
          rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
          have hlogr_nn : 0 ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n % k + 1 by omega))
          dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_nn, hα1]
        have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → r₁ ≤ n % k → f (n + 1) ≤ f n - (1 / 4 : ℝ) * Real.log s_max := by
          intro n hn1 hn2 hge_r1
          obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prepC n hn1 hn2
          have hmod_lt : n % k < k := Nat.mod_lt n hk1
          by_cases hlast : n % k + 1 < k
          · have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
            have hlog_step := Real.log_le_log hZ1 hstep
            rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
            have hlogr_ge : (1 / 2 : ℝ) * Real.log s_max ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := by
              have h1 : Real.sqrt s_max ≤ ((n % k + 1 : ℕ) : ℝ) :=
                le_trans (Nat.le_ceil _) (by exact_mod_cast (show r₁ ≤ n % k + 1 by omega))
              have h2 := Real.log_le_log (Real.sqrt_pos.mpr hsmax_pos) h1
              rw [Real.log_sqrt hsmax_pos.le] at h2; linarith only [h2]
            dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_ge, hlog_smax_big, hα1]
          · have hreq : n % k + 1 = k := by omega
            have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).2 hreq
            have hlog_step := Real.log_le_log hZ1 hstep
            rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
            have hlog_smax_le2k : (1 / 4 : ℝ) * Real.log s_max ≤ Real.log (k : ℝ) := by
              have h1 := Real.log_le_log (Real.sqrt_pos.mpr hsmax_pos) (le_trans hsqrt_le_k (by linarith only [hk_pos] : (k : ℝ) / 100 ≤ (k : ℝ)))
              rw [Real.log_sqrt hsmax_pos.le] at h1; linarith only [h1, hlog_smax_pos]
            dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlog_smax_le2k, hlogk_ge3, hloga_α, hα1]
        have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := r₁)
          (lo := -s_max) (hi := 2 * s_max) (D := (1 / 4 : ℝ) * Real.log s_max) (R_step := 4 * α + 90)
          hk1 h2r1_le_k (by positivity) (by positivity) (by linarith only [hsmax_pos]) hdrift_dom
          hstep_rise hstep_drop
        have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
        have hnum_le : 4 * (2 * s_max - -s_max + (r₁ : ℝ) * (4 * α + 90)) / ((1 / 4 : ℝ) * Real.log s_max)
            ≤ 64 * s_max / Real.log s_max := by
          have h1 : 4 * (2 * s_max - -s_max + (r₁ : ℝ) * (4 * α + 90)) ≤ 16 * s_max := by linarith only [hr1_R_le]
          have h2 : 16 * s_max / ((1 / 4 : ℝ) * Real.log s_max) = 64 * s_max / Real.log s_max := by field_simp [hlog_smax_pos.ne']; ring
          exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) (le_of_eq h2)
        have h1_le : (1 : ℝ) ≤ s_max / Real.log s_max := by
          rw [one_le_div hlog_smax_pos]; exact Real.log_le_self hsmax_pos.le
        have h100 : 64 * s_max / Real.log s_max + s_max / Real.log s_max + s_max / Real.log s_max ≤ 100 * s_max / Real.log s_max := by
          rw [show 64 * s_max / Real.log s_max + s_max / Real.log s_max + s_max / Real.log s_max = 66 * s_max / Real.log s_max by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hsmax_pos]) hlog_smax_pos.le
        linarith only [hS_le, hcnt, hnum_le, hr1_le_rat, h1_le, h100]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum : (B_blk.card : ℝ) ≤ (K_max : ℝ) * (100 * s_max / Real.log s_max) := by
      have h1 : (B_blk.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K_max,
          ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ) := by exact_mod_cast hpart
      have h2 := Finset.sum_le_sum hfiber
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have hKmax_smax : (K_max : ℝ) * s_max ≤ 120 * (b : ℝ) := by
      have hK_lt : (K_max : ℝ) ≤ 5 * (b : ℝ) * q_b / Real.log (a : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) by positivity)
        have hge1 : 1 ≤ (b : ℝ) * q_b / Real.log (a : ℝ) := by
          rw [one_le_div hloga_pos]
          have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
          have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.1
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hbp : (b : ℝ) ^ (1 / 3 : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have hm := mul_le_mul_of_nonneg_left hplo_b hb_pos.le
            have hsp : (b : ℝ) * (b : ℝ) ^ (-(2 / 3 : ℝ)) = (b : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
              rw [← Real.rpow_add hb_pos]; norm_num
            rwa [← mul_assoc, hsp] at hm
          have h1b : (1 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hb_ge1 (by norm_num)
          have hlogb_sq : Real.log (a : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb_ge, hloga_ge]
          have hbp_ge : (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have h1 := mul_le_mul_of_nonneg_right h1b (sq_nonneg (Real.log (b : ℝ)))
            linarith only [hbp, h1]
          have hbq : (b : ℝ) * p b ≤ (b : ℝ) * q_b := mul_le_mul_of_nonneg_left hqb_ge hb_pos.le
          linarith only [hlogb_sq, hbp_ge, hbq]
        linarith only [hlt, hge1, show 4 * (b : ℝ) * q_b / Real.log (a : ℝ) + (b : ℝ) * q_b / Real.log (a : ℝ) = 5 * (b : ℝ) * q_b / Real.log (a : ℝ) by ring]
      have hprod : (5 * (b : ℝ) * q_b / Real.log (a : ℝ)) * s_max ≤ 120 * (b : ℝ) := by
        dsimp only [s_max]
        have hrw : 5 * (b : ℝ) * q_b / Real.log (a : ℝ) * (12 * Real.log (b : ℝ) / q_b)
            = 60 * (b : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by field_simp [hqb_pos.ne', hloga_pos.ne']; ring
        rw [hrw]
        have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := (div_le_iff₀ hloga_pos).mpr hlogb_le2a
        nlinarith only [hrat, hb_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hK_lt hsmax_pos.le) hprod
    have hfin : (K_max : ℝ) * (100 * s_max / Real.log s_max) ≤ 40000 * (b : ℝ) / Real.log (s0_N₀ : ℝ) := by
      have hrw1 : (K_max : ℝ) * (100 * s_max / Real.log s_max) = 100 * ((K_max : ℝ) * s_max) / Real.log s_max := by ring
      rw [hrw1]
      have h1 : 100 * ((K_max : ℝ) * s_max) / Real.log s_max ≤ 12000 * (b : ℝ) / Real.log s_max :=
        div_le_div_of_nonneg_right (by linarith only [hKmax_smax]) hlog_smax_pos.le
      have h2 : 12000 * (b : ℝ) / Real.log s_max ≤ 24000 * (b : ℝ) / Real.log (s0_N₀ : ℝ) := by
        rw [div_le_div_iff₀ hlog_smax_pos hlogs0_pos]
        have hm := mul_le_mul_of_nonneg_left hlogs0_le (show 0 ≤ 12000 * (b : ℝ) by positivity)
        linarith only [hm, show 24000 * (b : ℝ) * Real.log s_max = 12000 * (b : ℝ) * (2 * Real.log s_max) by ring]
      exact le_trans h1 (le_trans h2 (div_le_div_of_nonneg_right (by linarith only [hb_pos]) hlogs0_pos.le))
    exact le_trans hsum hfin

end ChiGnpE2E
