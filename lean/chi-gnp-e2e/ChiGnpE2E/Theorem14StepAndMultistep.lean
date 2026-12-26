module

public import ChiGnpE2E.Theorem14Equitable
public import ChiGnpE2E.GenericSecondMoment
import Mathlib.Tactic

/-!
# Paper 13 — Multi-Step `Z_all` Ratio Bounds and Zero-Stirling `STEP_eq` (Lemma 6.1)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Provides the two combinatorial/analytic engines required for Theorem 1.4(a),(c) and Lemma 6.2:
1. **Exact One-Shot Multi-Step Upper & Lower Bounds for `Z_all_gnm` (`Z_all_gnm_multistep_upper` and
   `Z_all_gnm_multistep_lower`):**
   Using the exact hypergeometric tangent bound `choose_sub_div_choose_le_zpow_tangent` at a single
   anchor point `x₀ = F_eq(k)` (resp. `x₁ = F_eq(k + d)`) and the exact tilted i.i.d. identity at a
   single `ν`, both the binomial factor `C(N - x, M) / C(N, M)` and `(n! / ν^n)` cancel identically
   between `k + d` and `k`, giving Stirling-free two-sided bounds on
   `log (Z_all_gnm n M (k + d) / Z_all_gnm n M k)` for ALL `d ≥ 1`!
2. **Unified Zero-Stirling Lower Bounds on `STEP_eq` (Lemma 6.1(1)–(3)):**
   - Exact combinatorial drop `equitableMonoPairs_drop_ge_s0`, `equitableMonoPairs_drop_lt_s0`,
     and exact cardinality ratio bounds `equitable_U_step_ge_s0`, `equitable_U_step_lt_s0`
     for `k' ≥ √n` (`n / k' ≤ k'`).
   - Exact `p`-free general step bound `zero_stirling_step_eq_ge_sqrt` for all `k' ≥ √n`.
   - Exact convexity step bound `zero_stirling_step_eq_lt_sqrt` for `k' < √n` (zero `log Γ`, zero
     Stirling, using `2 * k * F_k + k * n = n^2 + r * (k - r)` and `D(k') - D(k' + 1) ≥ s' - log(e s')`).
   - Very-small-`k'` exponential decay `Z_eq_gnm_small_k_le` for `1 ≤ k' < K_eq / 4`.
   - Geometric union bound `sum_Z_eq_gnm_lt_K_eq_le` proving `∑_{k'=1}^{K_eq - 1} Z_eq_gnm n M k' ≤ 2 * η`
     without invoking monotonicity of equitable colorability!
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: One-Shot Multi-Step Upper & Lower Bounds on `Z_all_gnm` -/

/-- Elementary Stirling-free upper bound on `tiltedWeight ν q a₀` at a mode `a₀`:
if `tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀` and `1 ≤ a₀`, then
`tiltedWeight ν q a₀ ≤ Real.exp (q * a₀ * (a₀ + 1) / 2 + a₀ + 1)`. -/
lemma tiltedWeight_mode_le_exp {ν q : ℝ} {a₀ : ℕ} (hν : 0 < ν) (ha₀ : 1 ≤ a₀)
    (hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀) :
    tiltedWeight ν q a₀ ≤ Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀
  have hν_le : ν ≤ ((a₀ : ℝ) + 1) * Real.exp (q * (a₀ : ℝ)) := by
    have hstep := log_tiltedWeight_step hν q a₀
    have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ + 1)) hmode_r
    have hlog_le : Real.log ν ≤ Real.log ((a₀ + 1 : ℕ) : ℝ) + q * (a₀ : ℝ) := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hν, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < ((a₀ + 1 : ℕ) : ℝ))] at hexp
    push_cast at hexp; exact hexp
  have hpow_fac : ((a₀ : ℝ) + 1) ^ a₀ / (a₀.factorial : ℝ) ≤ Real.exp ((a₀ : ℝ) + 1) := by
    have h1 : ((a₀ : ℝ) + 1) ^ a₀ = (a₀ : ℝ) ^ a₀ * (1 + 1 / (a₀ : ℝ)) ^ a₀ := by
      rw [← mul_pow]; congr 1; field_simp [ha₀_pos.ne']
    have h2 : (1 + 1 / (a₀ : ℝ)) ^ a₀ ≤ Real.exp 1 := by
      calc (1 + 1 / (a₀ : ℝ)) ^ a₀ ≤ (Real.exp (1 / (a₀ : ℝ))) ^ a₀ :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (a₀ : ℝ))]) a₀
        _ = Real.exp ((a₀ : ℝ) * (1 / (a₀ : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by congr 1; field_simp [ha₀_pos.ne']
    have h3 : (a₀ : ℝ) ^ a₀ / (a₀.factorial : ℝ) ≤ Real.exp (a₀ : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg ha₀_pos.le (a₀ + 1)
      have hmem : a₀ ∈ Finset.range (a₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self a₀)
      exact le_trans (Finset.single_le_sum (f := fun i => (a₀ : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ => by positivity) hmem) hsum
    rw [h1, mul_div_right_comm, Real.exp_add]
    exact mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
  unfold tiltedWeight
  have hpow_ν : ν ^ a₀ ≤ ((a₀ : ℝ) + 1) ^ a₀ * Real.exp (q * (a₀ : ℝ) ^ 2) := by
    calc ν ^ a₀ ≤ (((a₀ : ℝ) + 1) * Real.exp (q * (a₀ : ℝ))) ^ a₀ := pow_le_pow_left₀ hν.le hν_le a₀
      _ = ((a₀ : ℝ) + 1) ^ a₀ * (Real.exp (q * (a₀ : ℝ))) ^ a₀ := mul_pow _ _ _
      _ = ((a₀ : ℝ) + 1) ^ a₀ * Real.exp (q * (a₀ : ℝ) ^ 2) := by
          congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hch2 : (a₀.choose 2 : ℝ) = (a₀ : ℝ) * ((a₀ : ℝ) - 1) / 2 := by
    have hnat : 2 * a₀.choose 2 = a₀ * (a₀ - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a₀).two_dvd
    have hR : 2 * (a₀.choose 2 : ℝ) = (a₀ : ℝ) * ((a₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub ha₀] at hR; push_cast at hR; linarith
  calc ν ^ a₀ / (a₀.factorial : ℝ) * Real.exp (-q * (a₀.choose 2 : ℝ))
      ≤ (((a₀ : ℝ) + 1) ^ a₀ * Real.exp (q * (a₀ : ℝ) ^ 2)) / (a₀.factorial : ℝ) * Real.exp (-q * (a₀.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_ν (Nat.cast_nonneg _)) (Real.exp_pos _).le
    _ = (((a₀ : ℝ) + 1) ^ a₀ / (a₀.factorial : ℝ)) * Real.exp (q * (a₀ : ℝ) ^ 2 - q * (a₀.choose 2 : ℝ)) := by
        rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((a₀ : ℝ) + 1) * Real.exp (q * (a₀ : ℝ) ^ 2 - q * (a₀.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_fac (Real.exp_pos _).le
    _ = Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1) := by
        rw [← Real.exp_add, hch2]; congr 1; ring

/-- Elementary Stirling-free lower bound on `tiltedWeight ν q a₀` at a mode `a₀`:
if `tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀` and `1 ≤ a₀`, then
`Real.exp (q * a₀ * (a₀ - 1) / 2 + a₀) / (Real.exp 1 * a₀) ≤ tiltedWeight ν q a₀`. -/
lemma exp_div_le_tiltedWeight_mode {ν q : ℝ} {a₀ : ℕ} (hν : 0 < ν) (ha₀ : 1 ≤ a₀)
    (hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀) :
    Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1) / 2 + (a₀ : ℝ)) / (Real.exp 1 * (a₀ : ℝ))
      ≤ tiltedWeight ν q a₀ := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀
  have hν_ge : (a₀ : ℝ) * Real.exp (q * ((a₀ : ℝ) - 1)) ≤ ν := by
    have hstep := log_tiltedWeight_step hν q (a₀ - 1)
    rw [Nat.sub_add_cancel ha₀] at hstep
    have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ - 1)) hmode_l
    rw [Nat.cast_sub ha₀, Nat.cast_one] at hstep
    have hlog_ge : Real.log (a₀ : ℝ) + q * ((a₀ : ℝ) - 1) ≤ Real.log ν := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_add, Real.exp_log ha₀_pos, Real.exp_log hν] at hexp
  have hfac_ub : (a₀.factorial : ℝ) ≤ Real.exp 1 * (a₀ : ℝ) * ((a₀ : ℝ) / Real.exp 1) ^ a₀ :=
    factorial_le_e_mul_pow_div_e ha₀
  have hch2 : (a₀.choose 2 : ℝ) = (a₀ : ℝ) * ((a₀ : ℝ) - 1) / 2 := by
    have hnat : 2 * a₀.choose 2 = a₀ * (a₀ - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a₀).two_dvd
    have hR : 2 * (a₀.choose 2 : ℝ) = (a₀ : ℝ) * ((a₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub ha₀] at hR; push_cast at hR; linarith
  have hpow_ν : (a₀ : ℝ) ^ a₀ * Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1)) ≤ ν ^ a₀ := by
    calc (a₀ : ℝ) ^ a₀ * Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1))
        = (a₀ : ℝ) ^ a₀ * (Real.exp (q * ((a₀ : ℝ) - 1))) ^ a₀ := by
          congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring
      _ = ((a₀ : ℝ) * Real.exp (q * ((a₀ : ℝ) - 1))) ^ a₀ := (mul_pow _ _ _).symm
      _ ≤ ν ^ a₀ := pow_le_pow_left₀ (by positivity) hν_ge a₀
  have hpow_div : Real.exp (a₀ : ℝ) / (Real.exp 1 * (a₀ : ℝ)) ≤ (a₀ : ℝ) ^ a₀ / (a₀.factorial : ℝ) := by
    have h1 : (a₀ : ℝ) ^ a₀ / (Real.exp 1 * (a₀ : ℝ) * ((a₀ : ℝ) / Real.exp 1) ^ a₀)
        ≤ (a₀ : ℝ) ^ a₀ / (a₀.factorial : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg ha₀_pos.le a₀) (Nat.cast_pos.mpr (Nat.factorial_pos a₀)) hfac_ub
    refine le_trans (le_of_eq ?_) h1
    rw [div_pow, ← Real.exp_natCast_mul, mul_one]
    field_simp [ha₀_pos.ne', (Real.exp_pos 1).ne', (Real.exp_pos (a₀ : ℝ)).ne']
  unfold tiltedWeight
  calc Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1) / 2 + (a₀ : ℝ)) / (Real.exp 1 * (a₀ : ℝ))
      = (Real.exp (a₀ : ℝ) / (Real.exp 1 * (a₀ : ℝ)))
          * Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1) - q * (a₀.choose 2 : ℝ)) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, hch2]; congr 2; ring
    _ ≤ ((a₀ : ℝ) ^ a₀ / (a₀.factorial : ℝ))
          * Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1) - q * (a₀.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_div (Real.exp_pos _).le
    _ = ((a₀ : ℝ) ^ a₀ * Real.exp (q * (a₀ : ℝ) * ((a₀ : ℝ) - 1))) / (a₀.factorial : ℝ)
          * Real.exp (-q * (a₀.choose 2 : ℝ)) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc ((a₀ : ℝ) ^ a₀), ← Real.exp_add]
        congr 1; congr 1; congr 1; ring
    _ ≤ ν ^ a₀ / (a₀.factorial : ℝ) * Real.exp (-q * (a₀.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_ν (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- Exact helper: for any `n, M, k` and anchor `x₀` with `x₀ + M < N = n.choose 2`, setting
`p_e := M / (N - x₀)`, we have
`Z_all_gnm n M k ≤ (C(N - x₀, M) / C(N, M)) * (1 - p_e)^{-x₀} * (gnpExp n p_e Y_all(k) / k!)`
for EVERY `k ≥ 1` (even when `F(σ) < x₀` for some `σ`!). -/
lemma Z_all_gnm_le_tangent_gnp {n M k x₀ : ℕ}
    (hMN : M ≤ n.choose 2) (hxM : x₀ + M < n.choose 2) :
    let N := n.choose 2
    let p_e : ℝ := (M : ℝ) / ((N - x₀ : ℕ) : ℝ)
    Z_all_gnm n M k
      ≤ ((((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_e) ^ x₀)⁻¹
          * (gnpExp n p_e (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ)) := by
  intro N p_e
  have hN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN)
  have hNF_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x₀ by omega)
  have hp_lt1 : p_e < 1 := by
    dsimp only [p_e]; rw [div_lt_one hNF_pos]; exact_mod_cast (show M < N - x₀ by omega)
  have h1p_pos : 0 < 1 - p_e := by linarith
  have hch_pos : (0 : ℝ) < (((N - x₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring, gnpExp_card_coloring n k p_e]
  have hrw : ((((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_e) ^ x₀)⁻¹
        * ((∑ σ : Fin n → Fin k, (1 - p_e) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2) / (k.factorial : ℝ))
      = (∑ σ : Fin n → Fin k,
          ((((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ))
            * (((1 - p_e) ^ x₀)⁻¹ * (1 - p_e) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2))
          / (k.factorial : ℝ) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hrw]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
  set Fσ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
  have ht := choose_sub_div_choose_le_zpow_tangent (N := N) (m := M) (x₀ := x₀) hxM Fσ
  have hzpow : (1 - p_e) ^ ((Fσ : ℤ) - (x₀ : ℤ)) = ((1 - p_e) ^ x₀)⁻¹ * (1 - p_e) ^ Fσ := by
    rw [zpow_sub₀ h1p_pos.ne', zpow_natCast, zpow_natCast, div_eq_inv_mul]
  rw [hzpow] at ht
  have hmul := mul_le_mul_of_nonneg_left ht (div_nonneg hch_pos.le hN_pos.le)
  have hlhs : ((((N - x₀).choose M : ℕ) : ℝ) / (N.choose M : ℝ))
        * ((((N - Fσ).choose M : ℕ) : ℝ) / (((N - x₀).choose M : ℕ) : ℝ))
      = (((N - Fσ).choose M : ℕ) : ℝ) / (N.choose M : ℝ) := by
    field_simp [hch_pos.ne', hN_pos.ne']
  linarith only [hmul, hlhs]

/-- Exact quadratic identity for `equitableMonoPairs`:
`k * (2 * equitableMonoPairs n k + n) = n ^ 2 + (n % k) * (k - n % k)`. -/
lemma equitableMonoPairs_sq_identity {n k : ℕ} (hk1 : 1 ≤ k) :
    k * (2 * equitableMonoPairs n k + n) = n ^ 2 + (n % k) * (k - n % k) := by
  set b := n / k
  set r := n % k
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * b + r = n := by have := Nat.div_add_mod n k; omega
  have hkr : k - r + r = k := Nat.sub_add_cancel hr_lt.le
  have hch1 : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
  have hch2 : 2 * (b + 1).choose 2 = (b + 1) * b := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
    exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self b).two_dvd)
  have h2Fn : 2 * equitableMonoPairs n k + n = (k - r) * (b * b) + r * ((b + 1) * (b + 1)) := by
    unfold equitableMonoPairs
    change 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2) + n = _
    have h1 : 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2)
        = (k - r) * (b * (b - 1)) + r * ((b + 1) * b) := by
      have ha : 2 * ((k - r) * b.choose 2) = (k - r) * (2 * b.choose 2) := by ring
      have hb : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
      rw [mul_add, ha, hb, hch1, hch2]
    rw [h1]
    have hsum : (k - r) * b + r * (b + 1) = n := by
      calc (k - r) * b + r * (b + 1) = (k - r + r) * b + r := by ring
        _ = k * b + r := by rw [hkr]
        _ = n := hdiv
    rw [← hsum]
    cases b with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]; ring
  rw [h2Fn, ← hdiv]
  have h2 : (k - r) * (b * b) + r * ((b + 1) * (b + 1)) = k * b ^ 2 + 2 * r * b + r := by
    calc (k - r) * (b * b) + r * ((b + 1) * (b + 1))
        = (k - r + r) * b ^ 2 + 2 * r * b + r := by ring
      _ = k * b ^ 2 + 2 * r * b + r := by rw [hkr]
  rw [h2]
  have hmul_sub : r * (k - r) + r ^ 2 = k * r := by
    calc r * (k - r) + r ^ 2 = r * (k - r + r) := by ring
      _ = r * k := by rw [hkr]
      _ = k * r := mul_comm r k
  zify [hr_lt.le]; ring

/-- Simple upper bound `equitableMonoPairs n k ≤ n * (n / k + 1) / 2` in `ℝ`. -/
lemma equitableMonoPairs_le_ns_half {n k : ℕ} (hk1 : 1 ≤ k) :
    (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := by
  have hsq := equitableMonoPairs_sq_identity (n := n) hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hr_lt : n % k < k := Nat.mod_lt n hk1
  have hr_bd : ((n % k) * (k - n % k) : ℕ) ≤ k * n := by
    have h1 : n % k ≤ n := Nat.mod_le n k
    have h2 : k - n % k ≤ k := Nat.sub_le k (n % k)
    calc (n % k) * (k - n % k) ≤ n * k := Nat.mul_le_mul h1 h2
      _ = k * n := mul_comm n k
  have hnat : k * (2 * equitableMonoPairs n k) ≤ n ^ 2 + k * n := by
    have hmul : k * (2 * equitableMonoPairs n k) + k * n = n ^ 2 + (n % k) * (k - n % k) := by
      linarith [hsq, show k * (2 * equitableMonoPairs n k + n) = k * (2 * equitableMonoPairs n k) + k * n by ring]
    have hle1 : k * (2 * equitableMonoPairs n k) + k * n ≤ n ^ 2 + k * n := by linarith [hmul, hr_bd]
    exact le_trans (Nat.le_of_add_le_add_right hle1) (Nat.le_add_right _ _)
  have hR : (k : ℝ) * (2 * (equitableMonoPairs n k : ℝ)) ≤ (n : ℝ) ^ 2 + (k : ℝ) * (n : ℝ) := by exact_mod_cast hnat
  have hrew : (k : ℝ) * ((n : ℝ) * ((n : ℝ) / (k : ℝ) + 1)) = (n : ℝ) ^ 2 + (k : ℝ) * (n : ℝ) := by
    field_simp [hk_pos.ne']
  have hle : 2 * (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) :=
    le_of_mul_le_mul_left (by linarith only [hR, hrew]) hk_pos
  linarith

set_option maxHeartbeats 1200000 in
/-- Core reusable tilted-anchor comparison: given `n, M, k` in the threshold regime, at
`F_eq := equitableMonoPairs n k` and `p_eff := M / (N - F_eq)`, `q_eff := -log (1 - p_eff)`:
1. `Z_all_gnm n M k ≥ (Real.exp (-1) / 2) * (C(N - F_eq, M) / C(N, M)) * (1 - p_eff)^{-F_eq} * (Y_all_gnp(k; p_eff) / k!)`,
2. There exist `ν > 0` and mode `a₀ ≤ n` with `tiltedMean n ν q_eff = n / k`,
   `|a₀ - n / k| ≤ 240 / √q_eff`, `sumProb n k (tiltedPMF n ν q_eff) n ≥ 1 / (1000 * √k / √q_eff)`,
   and both mode inequalities `w(a₀ - 1) ≤ w(a₀)` and `w(a₀ + 1) ≤ w(a₀)`,
   and `σ₀ / 6 * w(a₀) ≤ tiltedZ n ν q_eff ≤ 12 * σ₀ * w(a₀)` (with `σ₀ = 1 / √q_eff`). -/
theorem Z_all_gnm_anchor_lower_and_tilted {n M k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 3 / Real.log (n : ℝ))
    (hqs_close : |-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100) :
    let N := n.choose 2
    let F_eq := equitableMonoPairs n k
    let p_eff : ℝ := (M : ℝ) / ((N - F_eq : ℕ) : ℝ)
    let q_eff : ℝ := -Real.log (1 - p_eff)
    let σ₀ : ℝ := 1 / Real.sqrt q_eff
    F_eq + M < N ∧ 0 < p_eff ∧ p_eff < 1 ∧ 0 < q_eff ∧ q_eff ≤ 1 / 10000 ∧
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
    (10 : ℕ) ^ 94 + 1 ≤ k ∧ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) ∧
    (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) ∧
    (F_eq : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 ∧
    q_eff ≤ -Real.log (1 - (M : ℝ) / (N : ℝ)) * (1 + 2 * (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / (N : ℝ)) ∧
    -Real.log (1 - (M : ℝ) / (N : ℝ)) ≤ q_eff ∧
    (Real.exp (-1) / 2) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
        * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ))
      ≤ Z_all_gnm n M k ∧
    ∃ ν : ℝ, ∃ a₀ : ℕ, 0 < ν ∧ 2 ≤ a₀ ∧ a₀ ≤ n ∧
      finMean n (tiltedPMF n ν q_eff) = (n : ℝ) / (k : ℝ) ∧
      |(a₀ : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 240 * σ₀ ∧
      100 ≤ σ₀ ∧ σ₀ ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      tiltedWeight ν q_eff (a₀ - 1) ≤ tiltedWeight ν q_eff a₀ ∧
      tiltedWeight ν q_eff (a₀ + 1) ≤ tiltedWeight ν q_eff a₀ ∧
      (1 / 6 : ℝ) * σ₀ * tiltedWeight ν q_eff a₀ ≤ tiltedZ n ν q_eff ∧
      tiltedZ n ν q_eff ≤ 12 * σ₀ * tiltedWeight ν q_eff a₀ ∧
      1 / (1000 * Real.sqrt (k : ℝ) * σ₀) ≤ sumProb n k (tiltedPMF n ν q_eff) n := by
  intro N F_eq p_eff q_eff σ₀
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have hnat : 2 * N = n * (n - 1) := by
      dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hR, hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 11 := by
    have h1 : 3 / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 11 := by
      rw [div_le_div_iff₀ hlogn_pos (by positivity)]; linarith only [hlogn12]
    exact le_trans hpM_hi h1
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_31log : q_M ≤ (31 / 10 : ℝ) / Real.log (n : ℝ) := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    have h2 : p_M + p_M ^ 2 ≤ (31 / 30 : ℝ) * p_M := by nlinarith only [hpM_sm, hpM_pos]
    have h3 : (31 / 30 : ℝ) * p_M ≤ (31 / 10 : ℝ) / Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 31 / 30)
      linarith [show (31 / 30 : ℝ) * (3 / Real.log (n : ℝ)) = (31 / 10 : ℝ) / Real.log (n : ℝ) by ring]
    linarith
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
    have hqs_le : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s ≤ q_M * s :=
      mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) hs_pos.le
    have h2 := le_trans h1 hqs_le
    have h3 := mul_le_mul_of_nonneg_right h2 hk_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) * (k : ℝ)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hk_pos.ne']
    rw [hrew, hsp] at h3
    have h4 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith only [h3, h4, hlogn_pos]
  have hk94 : (10 : ℕ) ^ 94 + 1 ≤ k := by
    have h1 : ((10 : ℝ) ^ 94 + 1) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by positivity) hn001 20
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (20 : ℕ) = (n : ℝ) ^ (20 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h4 : ((10 : ℝ) ^ 6) ^ (20 : ℕ) = (10 : ℝ) ^ 120 := by norm_num
      have h5 : (10 : ℝ) ^ 94 + 1 ≤ (10 : ℝ) ^ 120 := by norm_num
      linarith only [h2, h3, h4, h5, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (20 / 1000 : ℝ) ≤ 1 / 3 by norm_num)]
    exact_mod_cast le_trans h1 hk_lo
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hs_lo : (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hqs_ge : (65 / 100 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_31log hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * ((31 / 10 : ℝ) / Real.log (n : ℝ) * s) = (31 / 10 : ℝ) * s := by field_simp [hlogn_pos.ne']
    nlinarith only [h2, hrew]
  have hFeq_le : (F_eq : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := equitableMonoPairs_le_ns_half hk1
  have hFeq_N8 : (F_eq : ℝ) ≤ (N : ℝ) / 8 := by
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    nlinarith only [hFeq_le, hs_n, hN_ge, hn_pos, hnR]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hFM_lt_N : F_eq + M < N := by
    have hR : ((F_eq + M : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos]
    exact_mod_cast hR
  have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - F_eq : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : F_eq ≤ N)]; linarith only [hFeq_N8]
  have hNF_pos : (0 : ℝ) < ((N - F_eq : ℕ) : ℝ) := by linarith only [hNF_ge, hN_pos]
  have hp_eff_pos : 0 < p_eff := div_pos (Nat.cast_pos.mpr hM1) hNF_pos
  have hp_eff_ge : p_M ≤ p_eff :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNF_pos (by exact_mod_cast Nat.sub_le N F_eq)
  have hp_eff_le : p_eff ≤ (8 / 7 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
    linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hp_eff_sm : p_eff ≤ 1 / (10 : ℝ) ^ 10 := by linarith only [hp_eff_le, hpM_sm]
  have hq_eff_ge : p_eff ≤ q_eff := by dsimp only [q_eff]; linarith only [log_one_sub_le (show p_eff < 1 by linarith only [hp_eff_sm])]
  have hq_eff_pos : 0 < q_eff := lt_of_lt_of_le hp_eff_pos hq_eff_ge
  have hq_eff_sm : q_eff ≤ 1 / (18000 : ℝ) ^ 2 := by
    dsimp only [q_eff]; have h := le_log_one_sub_quad hp_eff_pos.le (by linarith only [hp_eff_sm]); nlinarith only [h, hp_eff_sm, hp_eff_pos]
  have hq_eff_sm4 : q_eff ≤ 1 / 10000 := by linarith only [hq_eff_sm]
  have hq_eff_ge_qM : q_M ≤ q_eff := by
    dsimp only [q_M, q_eff]; linarith [Real.log_le_log (by linarith only [hp_eff_sm] : 0 < 1 - p_eff) (by linarith only [hp_eff_ge] : 1 - p_eff ≤ 1 - p_M)]
  have hq_eff_le_close : q_eff ≤ q_M * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) := by
    have hdp : p_eff - p_M ≤ (8 / 7 : ℝ) * p_M * ((F_eq : ℝ) / (N : ℝ)) := by
      have heq : p_eff - p_M = p_eff * ((F_eq : ℝ) / (N : ℝ)) := by
        dsimp only [p_eff, p_M]
        rw [Nat.cast_sub (by omega : F_eq ≤ N)]
        have hsub_ne : (N : ℝ) - (F_eq : ℝ) ≠ 0 := by linarith only [hFeq_N8, hN_pos]
        field_simp [hN_pos.ne', hsub_ne]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hp_eff_le (by positivity)
    have hdq : q_eff - q_M ≤ 2 * (p_eff - p_M) := by
      dsimp only [q_eff, q_M]
      have h1 : (1 - p_M) / (1 - p_eff) = 1 + (p_eff - p_M) / (1 - p_eff) := by
        field_simp [show (1 - p_eff : ℝ) ≠ 0 by linarith only [hp_eff_sm]]; ring
      have h2 : Real.log ((1 - p_M) / (1 - p_eff)) = -Real.log (1 - p_eff) - (-Real.log (1 - p_M)) := by
        rw [Real.log_div (by linarith only [hpM_sm]) (by linarith only [hp_eff_sm])]; ring
      have h3 : Real.log (1 + (p_eff - p_M) / (1 - p_eff)) ≤ (p_eff - p_M) / (1 - p_eff) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (p_eff - p_M) / (1 - p_eff) by
          have : 0 ≤ p_eff - p_M := by linarith only [hp_eff_ge]
          have : 0 < 1 - p_eff := by linarith only [hp_eff_sm]
          positivity)]
      have h4 : (p_eff - p_M) / (1 - p_eff) ≤ 2 * (p_eff - p_M) := by
        rw [div_le_iff₀ (by linarith only [hp_eff_sm])]; nlinarith only [hp_eff_ge, hp_eff_sm]
      rw [h1] at h2
      linarith only [h2, h3, h4]
    have hF_bd : (F_eq : ℝ) / (N : ℝ) ≤ (n : ℝ) * (s + 1) / (2 * (N : ℝ)) := by
      have := div_le_div_of_nonneg_right hFeq_le hN_pos.le
      linarith [show (n : ℝ) * (s + 1) / 2 / (N : ℝ) = (n : ℝ) * (s + 1) / (2 * (N : ℝ)) by ring]
    have hstep1 : q_eff - q_M ≤ (16 / 7 : ℝ) * p_M * ((F_eq : ℝ) / (N : ℝ)) := by linarith only [hdq, hdp]
    have hstep2 : (16 / 7 : ℝ) * p_M * ((F_eq : ℝ) / (N : ℝ)) ≤ (8 / 7 : ℝ) * q_M * ((n : ℝ) * (s + 1) / (N : ℝ)) := by
      have ha : (16 / 7 : ℝ) * p_M ≤ (16 / 7 : ℝ) * q_M := by linarith only [hqM_ge_p]
      have hb := mul_le_mul ha hF_bd (by positivity) (by positivity)
      linarith only [hb, show (16 / 7 : ℝ) * q_M * ((n : ℝ) * (s + 1) / (2 * (N : ℝ)))
          = (8 / 7 : ℝ) * q_M * ((n : ℝ) * (s + 1) / (N : ℝ)) by ring]
    have hnn : 0 ≤ q_M * ((n : ℝ) * (s + 1) / (N : ℝ)) := by positivity
    linarith only [hstep1, hstep2, hnn,
      show q_M * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) = q_M + 2 * (q_M * ((n : ℝ) * (s + 1) / (N : ℝ))) by ring]
  -- Tilted model at `(p_eff, q_eff)`:
  have hs_lt_n : s < (n : ℝ) := by
    dsimp only [s]; rw [div_lt_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith only [hk2, hn_pos]
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq (M := n) (by omega) q_eff hs_pos hs_lt_n
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode n hν_pos hq_eff_pos.le
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q_eff := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_eff_pos.le]
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_eff_pos)]
    have hsq : Real.sqrt q_eff ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hσ₀_le_n13 : σ₀ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_eff := by
      have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have h2 := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      linarith only [h2, hpM_lo, hp_eff_ge, hq_eff_ge]
    have h2 : σ₀ ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [hσ₀_sq, div_le_iff₀ hq_eff_pos]
      have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrw]
      have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
    nlinarith only [h2, hσ₀_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hσ₀_le_n : σ₀ ≤ (n : ℝ) / 10000 := by
    have h3 : (10000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hσ₀_le_n13, h3, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hs_ge_sigma2 : 200 * σ₀ ^ 2 ≤ s := by
    rw [hσ₀_sq, show 200 * (1 / q_eff) = 200 / q_eff by ring, div_le_iff₀ hq_eff_pos]
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 : q_M * s ≤ q_eff * s := mul_le_mul_of_nonneg_right hq_eff_ge_qM hs_pos.le
    linarith only [hqs_ge, h1, hlogn12]
  have hs_le_n100 : s ≤ (n : ℝ) / 100 := by
    dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 100 ≤ k by omega))
  have hs_ub_int : s + 1 / 2 * (1 / Real.sqrt q_eff) ^ 2 ≤ (n : ℝ) := by
    have h1 : (1 / Real.sqrt q_eff) ^ 2 = σ₀ ^ 2 := rfl
    rw [h1]; linarith only [hs_le_n100, hs_ge_sigma2, hs_pos]
  obtain ⟨ha₀_lo, ha₀_hi⟩ := tilted_mode_interior_of_mean hν_pos hq_eff_pos hq_eff_sm ha₀_le hinc hdec
    (by rw [hν_mean]; exact hs_ge_sigma2) (by rw [hν_mean]; exact hs_ub_int)
  have ha₀_ge2 : 2 ≤ a₀ := by
    have : (2 : ℝ) ≤ (a₀ : ℝ) := by nlinarith only [ha₀_lo, hσ₀_ge100]
    exact_mod_cast this
  have hmp := tiltedPMF_moments_and_peak hν_pos hq_eff_pos hq_eff_sm4 ha₀_le hinc hdec ha₀_lo ha₀_hi
  obtain ⟨hZ_lo, hZ_hi, _, _, hmean_gap, _, _⟩ := hmp
  rw [hν_mean] at hmean_gap
  have ha₀_hi4 : a₀ + ⌊4 * (1 / Real.sqrt q_eff)⌋₊ ≤ n := by
    have ha₀_ub : (a₀ : ℝ) ≤ s + 240 * σ₀ := by linarith [(abs_le.mp hmean_gap).1]
    have hfl4 : (⌊4 * σ₀⌋₊ : ℝ) ≤ 4 * σ₀ := Nat.floor_le (by positivity)
    have hsum_le : ((a₀ + ⌊4 * σ₀⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [ha₀_ub, hfl4, hs_le_n100, hσ₀_le_n, hnR]
    exact_mod_cast hsum_le
  have hhigh : Real.sqrt (k : ℝ) * σ₀ * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
    have hσ_le_k : σ₀ ≤ (k : ℝ) := le_trans hσ₀_le_n13 hk_lo
    have h43 : (k : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ k := by
      have h1 : (1 + (1 / 3 : ℝ)) ^ k ≥ (k.choose 4 : ℝ) * (1 / 3 : ℝ) ^ 4 := by
        have hbin := add_pow (1 / 3 : ℝ) 1 k
        rw [add_comm] at hbin
        have hterm := Finset.single_le_sum (f := fun i => (1 / 3 : ℝ) ^ i * (1 : ℝ) ^ (k - i) * (k.choose i : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (show 4 < k + 1 by omega))
        simp only [one_pow, mul_one] at hterm hbin; rw [← hbin] at hterm; linarith
      have hch4 : (k : ℝ) ^ 4 / 192 ≤ (k.choose 4 : ℝ) := by
        have hdesc : k.choose 4 * 24 = k * (k - 1) * (k - 2) * (k - 3) := by
          have := Nat.descFactorial_eq_factorial_mul_choose k 4
          simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
        have hR : (k.choose 4 : ℝ) * 24 = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h1' : ((k.choose 4 * 24 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by exact_mod_cast hdesc
          push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 3 ≤ k by omega)] at h1'
          exact h1'
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        have h3' := mul_le_mul (le_refl (k : ℝ)) (show (k : ℝ) / 2 ≤ (k : ℝ) - 1 by linarith) (by positivity) hk_pos.le
        have h12 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_nonneg hk_pos.le (by linarith)
        have h4' := mul_le_mul h3' (show (k : ℝ) / 2 ≤ (k : ℝ) - 2 by linarith) (by positivity) h12
        have hb := mul_le_mul h4' (show (k : ℝ) / 2 ≤ (k : ℝ) - 3 by linarith) (by positivity) (mul_nonneg h12 (by linarith))
        linarith [show (k : ℝ) * ((k : ℝ) / 2) * ((k : ℝ) / 2) * ((k : ℝ) / 2) = (k : ℝ) ^ 4 / 8 by ring]
      rw [show (1 + (1 / 3 : ℝ)) = 4 / 3 by norm_num] at h1
      have hk10k : (192 * 81 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 192 * 81 ≤ k by omega)
      have hmul : (k : ℝ) ^ 3 * (192 * 81) ≤ (k : ℝ) ^ 4 := by nlinarith only [hk10k, pow_pos hk_pos 3]
      have hstep : (k : ℝ) ^ 4 / (192 * 81) ≤ (k.choose 4 : ℝ) * (1 / 3 : ℝ) ^ 4 := by
        rw [show (1 / 3 : ℝ) ^ 4 = 1 / 81 by norm_num]; linarith
      linarith
    have hinv : (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
    rw [hinv]
    have hprod : Real.sqrt (k : ℝ) * σ₀ ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul hsk_le hσ_le_k hσ₀_pos.le hk_pos.le; linarith [sq (k : ℝ)]
    have h1 := mul_le_mul hprod (inv_anti₀ (pow_pos hk_pos 3) h43) (by positivity) (by positivity)
    have h2 : (k : ℝ) ^ 2 * ((k : ℝ) ^ 3)⁻¹ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    have h3 : 1 / (k : ℝ) ≤ 1 / 1600 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1600 ≤ k by omega))
    linarith
  have hlclt_lo := tiltedPMF_lclt_lower (M := n) (k := k) (a₀ := a₀) (by omega) hν_pos hq_eff_pos hq_eff_sm4
    ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh (m := n)
    (by rw [hν_mean, show (k : ℝ) * s = (n : ℝ) by dsimp only [s]; field_simp [hk_pos.ne'], sub_self, abs_zero]; positivity)
  set t_cap_e : ℝ := Real.sqrt (3 * Real.log (k : ℝ) / q_eff)
  set L2_cap_e : ℝ := 2 * (k : ℝ) / q_eff
  set T := tameColorings n k t_cap_e L2_cap_e
  have hT_half : (1 / 2 : ℝ) * gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ≤ gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ)) := by
    have htcap_ge : 240 * σ₀ + 1 ≤ t_cap_e := by
      have hsq : (241 * σ₀) ^ 2 ≤ t_cap_e ^ 2 := by
        have h1 : t_cap_e ^ 2 = 3 * Real.log (k : ℝ) * σ₀ ^ 2 := by
          dsimp only [t_cap_e]; rw [Real.sq_sqrt (by positivity), hσ₀_sq]; ring
        rw [h1]; nlinarith only [show (241 : ℝ) ^ 2 ≤ 3 * Real.log (k : ℝ) by linarith only [hlogk_ge3, hlogn12], sq_pos_of_pos hσ₀_pos]
      nlinarith only [hsq, hσ₀_ge100, Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
    set u₀ : ℕ := Nat.floor (t_cap_e - 240 * σ₀)
    have hu₀_1 : 1 ≤ u₀ := Nat.le_floor (by push_cast; linarith only [htcap_ge])
    have hu₀_le : 240 * σ₀ + (u₀ : ℝ) ≤ t_cap_e := by
      have := Nat.floor_le (show 0 ≤ t_cap_e - 240 * σ₀ by linarith only [htcap_ge]); linarith
    have hu₀_ge : Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff) ≤ (u₀ : ℝ) := by
      have h1 : t_cap_e - 240 * σ₀ - 1 ≤ (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (t_cap_e - 240 * σ₀)]
      have h2 : 240 * σ₀ + 1 ≤ (1 / 20 : ℝ) * t_cap_e := by
        have hsq : (20 * (241 * σ₀)) ^ 2 ≤ t_cap_e ^ 2 := by
          have ha : t_cap_e ^ 2 = 3 * Real.log (k : ℝ) * σ₀ ^ 2 := by
            dsimp only [t_cap_e]; rw [Real.sq_sqrt (by positivity), hσ₀_sq]; ring
          rw [ha]; nlinarith only [show (4820 : ℝ) ^ 2 ≤ 3 * Real.log (k : ℝ) by linarith only [hlogk_ge3, hlogn12], sq_pos_of_pos hσ₀_pos]
        nlinarith only [hsq, hσ₀_ge100, Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
      have h3 : Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff) ≤ (19 / 20 : ℝ) * t_cap_e := by
        have hsq : (Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff)) ^ 2 ≤ ((19 / 20 : ℝ) * t_cap_e) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          have hnn : 0 ≤ Real.log (k : ℝ) / q_eff := by positivity
          have ha : (5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff = (5 / 2 : ℝ) * (Real.log (k : ℝ) / q_eff) := by ring
          have hb : (19 / 20 : ℝ) ^ 2 * (3 * Real.log (k : ℝ) / q_eff)
              = ((19 / 20 : ℝ) ^ 2 * 3) * (Real.log (k : ℝ) / q_eff) := by ring
          rw [ha, hb]; nlinarith only [hnn]
        nlinarith only [hsq, Real.sqrt_nonneg ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff), Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
      linarith
    have htcompl := tiltedPMF_tame_compl_prob_le (n := n) (k := k) (a₀ := a₀) (u₀ := u₀)
      (ν := ν) (q := q_eff) (t_cap := t_cap_e) (L2_cap := L2_cap_e)
      hk94 hν_pos hq_eff_pos hq_eff_sm4 ha₀_le hinc hdec ha₀_lo ha₀_hi4 hhigh hν_mean hu₀_1 hu₀_le le_rfl
    dsimp only at htcompl
    have hbad_le_half : (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
            (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
        ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)) / sumProb n k (tiltedPMF n ν q_eff) n ≤ 1 / 2 := by
      refine le_trans htcompl.2 ?_
      have hterm1 : 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ 1 / 4 := by
        have hu_ge100 : (100 : ℝ) ≤ (u₀ : ℝ) := by
          have hsq : (100 : ℝ) ^ 2 ≤ (u₀ : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu₀_ge 2
            rw [Real.sq_sqrt (by positivity)] at h1
            have := (le_div_iff₀ hq_eff_pos).mpr (show (100 : ℝ) ^ 2 * q_eff ≤ (5 / 2 : ℝ) * Real.log (k : ℝ) by linarith only [hq_eff_sm, hlogk_ge3, hlogn12])
            linarith
          nlinarith only [hsq, (Nat.cast_nonneg u₀ : (0 : ℝ) ≤ _)]
        have hqu : (12 / 10 : ℝ) * Real.log (k : ℝ) ≤ (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
          have hu1 : (99 / 100 : ℝ) * (u₀ : ℝ) ^ 2 ≤ (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by nlinarith only [hu_ge100]
          have hu2 : (5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff ≤ (u₀ : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu₀_ge 2; rwa [Real.sq_sqrt (by positivity)] at this
          have h3 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 99 / 100)) hu1) (by positivity : 0 ≤ q_eff / 2)
          have hrew : (q_eff / 2) * ((99 / 100 : ℝ) * ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff)) = (99 * 5 / 400 : ℝ) * Real.log (k : ℝ) := by field_simp [hq_eff_pos.ne']; ring
          rw [hrew] at h3
          linarith only [h3, hlogk_ge3, hlogn12, show (q_eff / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) = (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) by ring]
        have hexp : Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ (k : ℝ) ^ (-(12 / 10 : ℝ)) := by
          rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [hqu])
        have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ))
        have hsp : (k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ)) = (k : ℝ) ^ (-(2 / 10 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hk_pos]; norm_num
        have hk02 : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(2 / 10 : ℝ)) ≤ 1 / 4 := by
          rw [Real.rpow_neg hk_pos.le, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _) (by norm_num)]
          have hk_big : (16 * (10 : ℝ) ^ 10) ≤ ((10 : ℝ) ^ 94) ^ (2 / 10 : ℝ) := by
            rw [show ((10 : ℝ) ^ 94) = (10 : ℝ) ^ (94 : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num), show (94 : ℝ) * (2 / 10 : ℝ) = 188 / 10 by norm_num]
            calc (16 * (10 : ℝ) ^ 10) ≤ (10 : ℝ) ^ (12 : ℝ) := by norm_num
              _ ≤ (10 : ℝ) ^ (188 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have hle := Real.rpow_le_rpow (by positivity)
            (show ((10 : ℝ) ^ 94) ≤ (k : ℝ) by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num : (0 : ℝ) ≤ 2 / 10)
          linarith only [hk_big, hle]
        linarith only [h1, hsp, hk02, show 4 * (10 : ℝ) ^ 10 * (k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ))
            = 4 * (10 : ℝ) ^ 10 * ((k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ))) by ring]
      have hterm2 : 1000 * Real.sqrt (k : ℝ) * σ₀ * (92 / 100 : ℝ) ^ k ≤ 1 / 4 := by
        have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
        have h92 : (92 / 100 : ℝ) ^ k ≤ Real.exp (-(8 / 100 : ℝ) * (k : ℝ)) := by
          calc (92 / 100 : ℝ) ^ k ≤ (Real.exp (-(8 / 100 : ℝ))) ^ k :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(8 / 100 : ℝ))]) k
            _ = Real.exp (-(8 / 100 : ℝ) * (k : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
        have hexp_k : Real.exp ((8 / 100 : ℝ) * (k : ℝ)) ≥ ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (8 / 100 : ℝ) * (k : ℝ) by positivity) 4
          have h3 := Finset.single_le_sum (f := fun i => ((8 / 100 : ℝ) * (k : ℝ)) ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
          norm_num [Nat.factorial] at h3; linarith
        have hprod : Real.sqrt (k : ℝ) * σ₀ ≤ (k : ℝ) ^ 2 := by
          have := mul_le_mul hsk_le (le_trans hσ₀_le_n13 hk_lo) hσ₀_pos.le hk_pos.le; linarith [sq (k : ℝ)]
        have hstep1 : 1000 * Real.sqrt (k : ℝ) * σ₀ * (92 / 100 : ℝ) ^ k
            ≤ 1000 * (k : ℝ) ^ 2 / Real.exp ((8 / 100 : ℝ) * (k : ℝ)) := by
          conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg, show -((8 / 100 : ℝ) * (k : ℝ)) = -(8 / 100 : ℝ) * (k : ℝ) by ring]
          exact mul_le_mul (show 1000 * Real.sqrt (k : ℝ) * σ₀ ≤ 1000 * (k : ℝ) ^ 2 by nlinarith only [hprod])
            h92 (by positivity) (by positivity)
        have hstep2 : 1000 * (k : ℝ) ^ 2 / Real.exp ((8 / 100 : ℝ) * (k : ℝ)) ≤ 1 / 4 := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          have hk_huge : (10 : ℝ) ^ 10 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 10 ≤ k by omega)
          have h1 : 4000 * (k : ℝ) ^ 2 ≤ ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 := by
            rw [show ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 = (512 / 6000000 : ℝ) * (k : ℝ) ^ 3 by ring]
            nlinarith only [hk_huge, sq_pos_of_pos hk_pos]
          linarith only [h1, hexp_k]
        exact le_trans hstep1 hstep2
      linarith only [hterm1, hterm2]
    rw [gnpExp_card_coloring_eq_tilted (show p_eff < 1 by linarith only [hp_eff_sm]) hν_pos]
    have hT_eq : gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ))
        = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k
            * ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
                  (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
                ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ) := by
      rw [gnpExp_coloringSubsetCount p_eff]
      let prof : (Fin n → Fin k) → (Fin k → Fin (n + 1)) := fun σ c =>
        ⟨(colorClassFinset σ c).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (colorClassFinset σ c))⟩
      let S_good := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
          (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e))
      have hmaps : ∀ σ ∈ T, prof σ ∈ S_good := fun σ hσ => by
        obtain ⟨_, ht, hl2⟩ := Finset.mem_filter.mp hσ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_card_colorClassFinset σ, ht, hl2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      obtain ⟨_, hsum_α, ht_α, hl2_α⟩ := Finset.mem_filter.mp hα
      have hfib : T.filter (fun σ => prof σ = α) = mapsWithProfile (n := n) (fun c => (α c : ℕ)) := by
        ext σ; simp only [T, tameColorings, mapsWithProfile, Finset.mem_filter, Finset.mem_univ, true_and, prof]
        constructor
        · intro ⟨_, heq⟩ c; exact congrArg Fin.val (congrFun heq c)
        · intro hc
          exact ⟨⟨fun c => by rw [hc c]; exact ht_α c, by simp_rw [hc]; exact hl2_α⟩, funext fun c => Fin.ext (hc c)⟩
      rw [hfib]
      have hconst : ∑ σ ∈ mapsWithProfile (n := n) (fun c => (α c : ℕ)),
            (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
          = ((mapsWithProfile (n := n) (fun c => (α c : ℕ))).card : ℝ)
              * (1 - p_eff) ^ ∑ c : Fin k, (α c : ℕ).choose 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun σ hσ => by congr 1; exact Finset.sum_congr rfl fun c _ => by rw [(Finset.mem_filter.mp hσ).2 c]
      rw [hconst]
      have hmult : ((mapsWithProfile (n := n) (fun c => (α c : ℕ))).card : ℝ)
            * ∏ c : Fin k, (((α c : ℕ).factorial : ℝ)) = (n.factorial : ℝ) := by
        exact_mod_cast card_maps_with_profile_mul_prod_factorial (fun c => (α c : ℕ)) hsum_α
      have hprod_fac_pos : (0 : ℝ) < ∏ c : Fin k, (((α c : ℕ).factorial : ℝ)) :=
        Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [eq_div_of_mul_eq hprod_fac_pos.ne' hmult]
      have hpmf_prod : ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
          = ν ^ n / (∏ c : Fin k, (((α c : ℕ).factorial : ℝ)))
              * (1 - p_eff) ^ (∑ c : Fin k, (α c : ℕ).choose 2) / (tiltedZ n ν q_eff) ^ k := by
        have hpt : ∀ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
            = (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ)) * (1 - p_eff) ^ ((α c : ℕ).choose 2) / tiltedZ n ν q_eff := fun c => by
          unfold tiltedPMF tiltedWeight; simp only [Nat.le_of_lt_succ (α c).isLt, ↓reduceIte]
          congr 2; dsimp only [q_eff]
          rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp_eff_sm])]
        simp_rw [hpt]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_α,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpmf_prod]
      have hZ_ne : (tiltedZ n ν q_eff) ^ k ≠ 0 := (pow_pos (tiltedZ_pos n hν_pos q_eff) k).ne'
      have hν_ne : ν ^ n ≠ 0 := (pow_pos hν_pos n).ne'
      field_simp [hprod_fac_pos.ne', hZ_ne, hν_ne]
    rw [hT_eq]
    have hsplit : sumProb n k (tiltedPMF n ν q_eff) n
        = (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
              (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
                (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
              ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ))
          + (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
              (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
                (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
              ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)) := by
      unfold sumProb
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => (∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
        (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)]
      simp only [Finset.filter_filter]
    have hgood_ge : (1 / 2 : ℝ) * sumProb n k (tiltedPMF n ν q_eff) n
        ≤ ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
            (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
              (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
            ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ) := by
      have hsp_pos : 0 < sumProb n k (tiltedPMF n ν q_eff) n := lt_of_lt_of_le (by positivity) hlclt_lo
      have hbad := (div_le_iff₀ hsp_pos).mp hbad_le_half
      linarith only [hsplit, hbad]
    have hpref_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hν_pos.le n)) (pow_nonneg (tiltedZ_pos n hν_pos q_eff).le k)
    have hmul := mul_le_mul_of_nonneg_left hgood_ge hpref_nn
    linarith only [hmul, show (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * ((1 / 2 : ℝ) * sumProb n k (tiltedPMF n ν q_eff) n)
        = (1 / 2 : ℝ) * ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * sumProb n k (tiltedPMF n ν q_eff) n) by ring]
  have hgnm_ge : (Real.exp (-1) / 2) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
        * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ))
      ≤ Z_all_gnm n M k := by
    have hchN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
    have hchF_pos : (0 : ℝ) < (((N - F_eq).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1pF_pos : 0 < (1 - p_eff) ^ F_eq := pow_pos (by linarith only [hp_eff_sm]) F_eq
    have hZ_ge_T : Real.exp (-1) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
          * (gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ))
        ≤ Z_all_gnm n M k := by
      have hZ_ge : gnmExp n M (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n M k := by
        rw [Z_all_gnm_eq_div_factorial, gnmExp_coloringSubsetCount, gnmExp_card_coloring]
        exact div_le_div_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (Nat.cast_nonneg _)
      refine le_trans ?_ hZ_ge
      rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount p_eff]
      have hterm : ∀ σ ∈ T,
          Real.exp (-1) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
              * (1 - p_eff) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
            ≤ (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / (N.choose M : ℝ) := by
        intro σ hσ
        set Fσ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
        have hFσ_ge : F_eq ≤ Fσ := by
          have := equitableMonoPairs_le_card_monoEdges hk1 σ; rwa [card_monoEdges σ] at this
        set Δ := Fσ - F_eq
        have hΔ_le : (Δ : ℝ) ≤ (k : ℝ) / q_eff := by
          have hL2 := (Finset.mem_filter.mp hσ).2.2
          have h2Fσ : 2 * (Fσ : ℝ) = (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2) + (n : ℝ) * (s - 1) := by
            have h1 : 2 * (Fσ : ℝ) = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) := by
              have hnat : 2 * Fσ + n = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := by
                have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := sum_card_colorClassFinset σ
                calc 2 * Fσ + n = (∑ c : Fin k, 2 * (colorClassFinset σ c).card.choose 2) + ∑ c : Fin k, (colorClassFinset σ c).card := by rw [Finset.mul_sum, hsum]
                  _ = ∑ c : Fin k, (2 * (colorClassFinset σ c).card.choose 2 + (colorClassFinset σ c).card) := by rw [← Finset.sum_add_distrib]
                  _ = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := Finset.sum_congr rfl fun c _ => by
                        have hch : 2 * (colorClassFinset σ c).card.choose 2 = (colorClassFinset σ c).card * ((colorClassFinset σ c).card - 1) := by
                          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
                        rw [hch]; cases (colorClassFinset σ c).card with | zero => simp | succ m => simp; ring
              have hR : 2 * (Fσ : ℝ) + (n : ℝ) = ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
                have h' : ((2 * Fσ + n : ℕ) : ℝ) = ((∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card : ℕ) : ℝ) := by exact_mod_cast hnat
                push_cast at h'; simpa only [sq] using h'
              linarith
            have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
                = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
              have hsumR : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
              calc ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
                  = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2)
                      - 2 * s * (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) + (k : ℝ) * s ^ 2 := by
                    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    have hm : ∑ c : Fin k, 2 * ((colorClassFinset σ c).card : ℝ) * s = 2 * s * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                    rw [hm]
                _ = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
                    rw [hsumR, show (k : ℝ) * s ^ 2 = (n : ℝ) * s by dsimp only [s]; field_simp [hk_pos.ne']]; ring
            linarith
          have h2Feq_ge : (n : ℝ) * (s - 1) ≤ 2 * (F_eq : ℝ) := by
            have hsq := equitableMonoPairs_sq_identity (n := n) hk1
            have hnat : n ^ 2 ≤ k * (2 * F_eq + n) := by dsimp only [F_eq]; linarith [hsq, Nat.zero_le ((n % k) * (k - n % k))]
            have hR : (n : ℝ) ^ 2 ≤ (k : ℝ) * (2 * (F_eq : ℝ) + (n : ℝ)) := by exact_mod_cast hnat
            have hns : (n : ℝ) ^ 2 = (k : ℝ) * ((n : ℝ) * s) := by dsimp only [s]; field_simp [hk_pos.ne']
            have hle : (n : ℝ) * s ≤ 2 * (F_eq : ℝ) + (n : ℝ) := le_of_mul_le_mul_left (by linarith only [hR, hns]) hk_pos
            linarith
          have hΔR : (Δ : ℝ) = (Fσ : ℝ) - (F_eq : ℝ) := Nat.cast_sub hFσ_ge
          have hL2' : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_eff := hL2
          linarith only [hΔR, h2Fσ, h2Feq_ge, hL2', show (1 / 2 : ℝ) * (2 * (k : ℝ) / q_eff) = (k : ℝ) / q_eff by ring]
        have hΔ_small : (Δ : ℝ) ≤ (N : ℝ) / 8 := by
          have hk_q : (k : ℝ) / q_eff ≤ (n : ℝ) ^ 2 / 32 := by
            have h1 : (k : ℝ) / q_eff = (k : ℝ) * σ₀ ^ 2 := by rw [hσ₀_sq]; ring
            have h2 : (k : ℝ) * σ₀ ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
              have hσ2 : σ₀ ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
                have h := pow_le_pow_left₀ hσ₀_pos.le hσ₀_le_n13 2
                conv_rhs at h => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
                norm_num at h; exact h
              exact mul_le_mul (by exact_mod_cast hkn) hσ2 (sq_nonneg _) hn_pos.le
            have h3 : 32 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
              have h4 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
              have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
              nlinarith only [h4, hsp, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
            nlinarith only [h1, h2, h3, hn_pos]
          linarith only [hΔ_le, hk_q, hN_ge]
        have hFσM_lt : Fσ + M < N := by
          have hFσ_eq : Fσ = F_eq + Δ := (Nat.add_sub_cancel' hFσ_ge).symm
          have hR : ((Fσ + M : ℕ) : ℝ) < (N : ℝ) := by
            rw [hFσ_eq]; push_cast; linarith only [hFeq_N8, hΔ_small, hM_N8, hN_pos]
          exact_mod_cast hR
        have hlb := choose_sub_div_choose_ge_pow_eff (N := N - F_eq) (m := M) (F := Δ) (by omega) (by omega)
        have hsub_eq : N - F_eq - Δ = N - Fσ := by omega
        rw [hsub_eq] at hlb
        set p_eff' : ℝ := (M : ℝ) / ((N - Fσ : ℕ) : ℝ)
        have hNFs_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - Fσ : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : Fσ ≤ N), show Fσ = F_eq + Δ by omega]; push_cast; linarith only [hFeq_N8, hΔ_small]
        have hp'_pos : 0 < p_eff' := div_pos (Nat.cast_pos.mpr hM1) (by linarith only [hNFs_ge, hN_pos])
        have hp'_sm : p_eff' ≤ 2 * p_M := by
          have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hNFs_ge
          linarith only [h1, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring, hpM_pos]
        have hdiff_p : p_eff' - p_eff ≤ 2 * p_M * ((Δ : ℝ) / (N : ℝ)) := by
          have h1 : p_eff' - p_eff = (M : ℝ) * (Δ : ℝ) / (((N - Fσ : ℕ) : ℝ) * ((N - F_eq : ℕ) : ℝ)) := by
            dsimp only [p_eff', p_eff]
            have hA : ((N - F_eq : ℕ) : ℝ) - ((N - Fσ : ℕ) : ℝ) = (Δ : ℝ) := by
              rw [Nat.cast_sub (by omega : F_eq ≤ N), Nat.cast_sub (by omega : Fσ ≤ N), show Fσ = F_eq + Δ by omega]; push_cast; ring
            have hne1 : ((N - Fσ : ℕ) : ℝ) ≠ 0 := by linarith only [hNFs_ge, hN_pos]
            field_simp [hne1, hNF_pos.ne']; linarith
          rw [h1]
          have hden : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - Fσ : ℕ) : ℝ) * ((N - F_eq : ℕ) : ℝ) := by
            nlinarith only [hNFs_ge, hNF_ge, hN_pos]
          have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (M : ℝ) * (Δ : ℝ)) (by positivity : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ 2) hden
          linarith only [h2, show (M : ℝ) * (Δ : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2) = 2 * p_M * ((Δ : ℝ) / (N : ℝ)) by dsimp only [p_M]; field_simp [hN_pos.ne']]
        have hratio_pow : Real.exp (-1) * (1 - p_eff) ^ Δ ≤ (1 - p_eff') ^ Δ := by
          have hbase : Real.exp (-2 * (p_eff' - p_eff)) * (1 - p_eff) ≤ 1 - p_eff' := by
            have hdiv : (1 - p_eff') / (1 - p_eff) = 1 - (p_eff' - p_eff) / (1 - p_eff) := by
              field_simp [show (1 - p_eff : ℝ) ≠ 0 by linarith only [hp_eff_sm]]; ring
            have hge : Real.exp (-2 * (p_eff' - p_eff)) ≤ 1 - (p_eff' - p_eff) / (1 - p_eff) := by
              have hdp_nn : 0 ≤ p_eff' - p_eff := by
                dsimp only [p_eff', p_eff]
                exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith only [hNFs_ge, hN_pos]) (by exact_mod_cast Nat.sub_le_sub_left hFσ_ge N))
              have hu_le : (p_eff' - p_eff) / (1 - p_eff) ≤ 1 / 2 := by
                rw [div_le_iff₀ (by linarith only [hp_eff_sm])]; linarith only [hp'_sm, hpM_sm, hp_eff_pos]
              have hlog := le_log_one_sub_quad (div_nonneg hdp_nn (by linarith only [hp_eff_sm])) hu_le
              have hq_le : (p_eff' - p_eff) / (1 - p_eff) + ((p_eff' - p_eff) / (1 - p_eff)) ^ 2 ≤ 2 * (p_eff' - p_eff) := by
                have h1' : (p_eff' - p_eff) / (1 - p_eff) ≤ (11 / 10 : ℝ) * (p_eff' - p_eff) := by
                  rw [div_le_iff₀ (by linarith only [hp_eff_sm])]; nlinarith only [hp_eff_sm, hdp_nn]
                have hsq_le : ((p_eff' - p_eff) / (1 - p_eff)) ^ 2 ≤ (1 / 2 : ℝ) * ((p_eff' - p_eff) / (1 - p_eff)) :=
                  by nlinarith only [hu_le, div_nonneg hdp_nn (show 0 ≤ 1 - p_eff by linarith only [hp_eff_sm])]
                linarith only [h1', hsq_le, hdp_nn]
              have hle_log : -2 * (p_eff' - p_eff) ≤ Real.log (1 - (p_eff' - p_eff) / (1 - p_eff)) := by linarith only [hlog, hq_le]
              have := Real.exp_le_exp.mpr hle_log
              rwa [Real.exp_log (by linarith only [hu_le])] at this
            rw [← hdiv] at hge
            have := mul_le_mul_of_nonneg_right hge (show 0 ≤ 1 - p_eff by linarith only [hp_eff_sm])
            rwa [div_mul_cancel₀ _ (show 1 - p_eff ≠ 0 by linarith only [hp_eff_sm])] at this
          have hpow := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith only [hp_eff_sm])) hbase Δ
          rw [mul_pow, ← Real.exp_natCast_mul] at hpow
          refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith only [hp_eff_sm]) Δ)) hpow
          have hprod : 2 * (Δ : ℝ) * (p_eff' - p_eff) ≤ 1 := by
            have h1 : 2 * (Δ : ℝ) * (p_eff' - p_eff) ≤ 4 * p_M * ((Δ : ℝ) ^ 2 / (N : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hdiff_p (by positivity : 0 ≤ 2 * (Δ : ℝ))
              linarith only [this, show 2 * (Δ : ℝ) * (2 * p_M * ((Δ : ℝ) / (N : ℝ))) = 4 * p_M * ((Δ : ℝ) ^ 2 / (N : ℝ)) by ring]
            have h2 : (Δ : ℝ) ^ 2 ≤ ((k : ℝ) / q_eff) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_le 2
            have h3 : 4 * p_M * ((Δ : ℝ) ^ 2 / (N : ℝ)) ≤ 16 / (q_eff * s ^ 2) := by
              have h3a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hN_pos.le) (by positivity : 0 ≤ 4 * p_M)
              have h3b : 4 * p_M * (((k : ℝ) / q_eff) ^ 2 / (N : ℝ)) ≤ 4 * q_eff * (((k : ℝ) / q_eff) ^ 2 / ((n : ℝ) ^ 2 / 4)) := by
                refine mul_le_mul (by linarith only [hp_eff_ge, hq_eff_ge]) (div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge) (by positivity) (by positivity)
              have h3c : 4 * q_eff * (((k : ℝ) / q_eff) ^ 2 / ((n : ℝ) ^ 2 / 4)) = 16 / (q_eff * s ^ 2) := by
                dsimp only [s]; field_simp [hq_eff_pos.ne', hk_pos.ne', hn_pos.ne']; ring
              linarith only [h3a, h3b, h3c]
            have h4 : 16 / (q_eff * s ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hqs : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_eff * s := by
                have hqs_M : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
                exact le_trans hqs_M (mul_le_mul_of_nonneg_right hq_eff_ge_qM hs_pos.le)
              have hs1 : 100 ≤ s := by nlinarith only [hs_lo, hlogn12]
              nlinarith only [hqs, hs1, hlogn12]
            linarith only [h1, h3, h4]
          linarith only [hprod]
        have hstep := le_trans hratio_pow hlb
        have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hchF_pos.le hchN_pos.le)
        have hrhs : ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ))
              * ((((N - Fσ).choose M : ℕ) : ℝ) / (((N - F_eq).choose M : ℕ) : ℝ))
            = (((N - Fσ).choose M : ℕ) : ℝ) / (N.choose M : ℝ) := by
          field_simp [hchF_pos.ne', hN_pos.ne']
        have hlhs : ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * (Real.exp (-1) * (1 - p_eff) ^ Δ)
            = Real.exp (-1) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹ * (1 - p_eff) ^ Fσ := by
          have hpow : (1 - p_eff) ^ Fσ = (1 - p_eff) ^ F_eq * (1 - p_eff) ^ Δ := by
            rw [← pow_add, Nat.add_sub_cancel' hFσ_ge]
          rw [hpow]; field_simp [h1pF_pos.ne']
        dsimp only [N, F_eq, Fσ] at hmul hrhs hlhs ⊢
        rw [← hlhs, ← hrhs]; exact hmul
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum
      have := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k.factorial)
      simpa only [mul_div_assoc] using this
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_half (Nat.cast_nonneg k.factorial))
      (by positivity : 0 ≤ Real.exp (-1) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹)
    linarith only [hZ_ge_T, hmul,
      show Real.exp (-1) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
            * ((1 / 2 : ℝ) * gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ))
          = (Real.exp (-1) / 2) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
            * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ)) by ring]
  refine ⟨hFM_lt_N, hp_eff_pos, by linarith only [hp_eff_sm], hq_eff_pos, hq_eff_sm4, hk_lo, hk94, hlogk_ge3,
    hs_lo, hFeq_le, hq_eff_le_close, hq_eff_ge_qM, hgnm_ge,
    ν, a₀, hν_pos, ha₀_ge2, ha₀_le, hν_mean, by rwa [abs_sub_comm] at hmean_gap, hσ₀_ge100, hσ₀_le_n13, ?_, ?_, hZ_lo, hZ_hi, hlclt_lo⟩
  · have := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
  · exact hdec a₀ le_rfl (by omega)

set_option maxHeartbeats 1200000 in
/-- **ONE-SHOT MULTI-STEP UPPER BOUND ON `Z_all_gnm n M (k + d) / Z_all_gnm n M k`:**
Holds for EVERY `d ≥ 1` with `k + d ≤ n`! Zero Stirling, zero induction, zero envelope theorem:
`log (Z_all_gnm n M (k + d) / Z_all_gnm n M k) ≤ d * (1 + 20 / log k) * (n / k) * log k + 3 * log n`! -/
theorem Z_all_gnm_multistep_upper {n M k d : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hkdn : k + d ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 3 / Real.log (n : ℝ))
    (hqs_close : |-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100) :
    0 < Z_all_gnm n M k ∧ 0 < Z_all_gnm n M (k + d) ∧
    Real.log (Z_all_gnm n M (k + d) / Z_all_gnm n M k)
      ≤ (d : ℝ) * (1 + 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) + 3 * Real.log (n : ℝ) := by
  have hkn : k ≤ n := by omega
  have hanc := Z_all_gnm_anchor_lower_and_tilted hn hk1 hkn hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi hqs_close
  dsimp only at hanc
  obtain ⟨hFM_lt, hp_pos, hp_lt1, hq_pos, hq_sm, hk_lo, hk94, hlogk_ge3, hs_lo, hFeq_le, hq_le_close, hq_ge_qM,
    hgnm_ge, ν, a₀, hν_pos, ha₀_2, ha₀_le, hν_mean, hmean_gap, hσ₀_100, hσ₀_n13, hmode_l, hmode_r,
    hZ_lo, hZ_hi, hlclt_lo⟩ := hanc
  set N := n.choose 2
  set F_eq := equitableMonoPairs n k
  set p_eff : ℝ := (M : ℝ) / ((N - F_eq : ℕ) : ℝ)
  set q_eff : ℝ := -Real.log (1 - p_eff)
  set q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
  set σ₀ : ℝ := 1 / Real.sqrt q_eff
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hσ₀_pos : 0 < σ₀ := by linarith only [hσ₀_100]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have hnat : 2 * N = n * (n - 1) := by
      dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hR, hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hYgnp_pos : 0 < gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    rw [gnpExp_card_coloring_eq_tilted hp_lt1 hν_pos]
    have hsp_pos : 0 < sumProb n k (tiltedPMF n ν q_eff) n := lt_of_lt_of_le (by positivity) hlclt_lo
    have hZ_pos : 0 < tiltedZ n ν q_eff := tiltedZ_pos n hν_pos q_eff
    positivity
  have hpref_pos : 0 < ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹ := by
    have h1 : (0 : ℝ) < (((N - F_eq).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
    have h3 : 0 < (1 - p_eff) ^ F_eq := pow_pos (by linarith only [hp_lt1]) F_eq
    positivity
  have hgnm_lb_pos : 0 < (Real.exp (-1) / 2) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
      * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ)) := by
    have h1 : (Real.exp (-1) / 2) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
          * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ))
        = (Real.exp (-1) / 2) * (((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹)
          * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ)) := by ring
    rw [h1]
    exact mul_pos (mul_pos (by positivity) hpref_pos) (div_pos hYgnp_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  have hZk_pos : 0 < Z_all_gnm n M k := lt_of_lt_of_le hgnm_lb_pos hgnm_ge
  have hZkd_pos : 0 < Z_all_gnm n M (k + d) := by
    have hcard_pos : 0 < (equitableColorings n (k + d)).card := by
      have hnat := card_equitableColorings_mul_factorial (n := n) (k := k + d) (by omega)
      by_contra h0; push Not at h0
      have hc0 : (equitableColorings n (k + d)).card = 0 := Nat.le_zero.mp h0
      rw [hc0] at hnat; simp only [zero_mul] at hnat
      exact (Nat.mul_pos (Nat.factorial_pos (k + d)) (Nat.factorial_pos n)).ne' hnat.symm
    have hFeq_kd_M : equitableMonoPairs n (k + d) + M < N := by
      have h1 := equitableMonoPairs_le_ns_half (n := n) (k := k + d) (by omega)
      have hdiv : (n : ℝ) / ((k + d : ℕ) : ℝ) ≤ s := div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast (show k ≤ k + d by omega))
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      have hF8 : (equitableMonoPairs n (k + d) : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [h1, hdiv, hs_n, hN_ge, hn_pos, hnR]
      have hM8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
        have hp8 : (M : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
        linarith only [(div_le_iff₀ hN_pos).mp hp8]
      exact_mod_cast (show ((equitableMonoPairs n (k + d) + M : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF8, hM8, hN_pos])
    have hZeq_pos : 0 < Z_eq_gnm n M (k + d) := by
      rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount (by omega)]
      have h1 : (0 : ℝ) < ((equitableColorings n (k + d)).card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have h2 : (0 : ℝ) < (((N - equitableMonoPairs n (k + d)).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h3 : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
      have h4 : (0 : ℝ) < ((k + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    exact lt_of_lt_of_le hZeq_pos (Z_eq_gnm_le_Z_all_gnm n M (k + d))
  have hup_kd := Z_all_gnm_le_tangent_gnp (n := n) (M := M) (k := k + d) (x₀ := F_eq) hM_lt.le hFM_lt
  dsimp only at hup_kd
  have hratio_gnp : Z_all_gnm n M (k + d) / Z_all_gnm n M k
      ≤ (2 * Real.exp 1) * ((k.factorial : ℝ) / ((k + d).factorial : ℝ))
          * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin (k + d))) : ℝ))
              / gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))) := by
    have hYkd_nn : 0 ≤ gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin (k + d))) : ℝ)) := by
      rw [gnpExp_card_coloring n (k + d) p_eff]; exact Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith only [hp_lt1]) _
    have hup_nn : 0 ≤ ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p_eff) ^ F_eq)⁻¹
        * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin (k + d))) : ℝ)) / ((k + d).factorial : ℝ)) :=
      mul_nonneg hpref_pos.le (div_nonneg hYkd_nn (Nat.cast_nonneg _))
    have hdiv := div_le_div₀ hup_nn hup_kd hgnm_lb_pos hgnm_ge
    refine le_trans hdiv (le_of_eq ?_)
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    have hkd_ne : ((k + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos (k + d)).ne'
    have hchF_ne : (((N - F_eq).choose M : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have hchN_ne : (N.choose M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)).ne'
    have h1pF_ne : (1 - p_eff) ^ F_eq ≠ 0 := (pow_pos (by linarith only [hp_lt1]) F_eq).ne'
    dsimp only [N, F_eq, p_eff] at hYgnp_pos hchF_ne hchN_ne h1pF_ne ⊢
    rw [Real.exp_neg]; field_simp [hchF_ne, hchN_ne, h1pF_ne, hYgnp_pos.ne', hk_ne, hkd_ne, (Real.exp_pos 1).ne']
  rw [gnpExp_card_coloring_eq_tilted (k := k + d) hp_lt1 hν_pos,
      gnpExp_card_coloring_eq_tilted (k := k) hp_lt1 hν_pos] at hratio_gnp
  have hsum_le1 : sumProb n (k + d) (tiltedPMF n ν q_eff) n ≤ 1 := by
    unfold sumProb
    calc ∑ α ∈ (Finset.univ : Finset (Fin (k + d) → Fin (n + 1))).filter (fun α => ∑ c, (α c : ℕ) = n),
            ∏ c, tiltedPMF n ν q_eff (α c : ℕ)
        ≤ ∑ α : Fin (k + d) → Fin (n + 1), ∏ c, tiltedPMF n ν q_eff (α c : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
      _ = ∏ _c : Fin (k + d), ∑ a : Fin (n + 1), tiltedPMF n ν q_eff (a : ℕ) :=
          (Fintype.prod_sum fun (_ : Fin (k + d)) (a : Fin (n + 1)) => tiltedPMF n ν q_eff (a : ℕ)).symm
      _ = 1 := by
          have h1 : ∑ a : Fin (n + 1), tiltedPMF n ν q_eff (a : ℕ) = 1 := by
            rw [Fin.sum_univ_eq_sum_range]; exact tiltedPMF_sum_eq_one n hν_pos q_eff
          simp [h1]
  have hfac_ratio : (k.factorial : ℝ) / ((k + d).factorial : ℝ) ≤ (1 / (k : ℝ)) ^ d := by
    have hnat : ∀ j : ℕ, k.factorial * k ^ j ≤ (k + j).factorial := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, ← mul_assoc, show k + (j + 1) = (k + j) + 1 by omega, Nat.factorial_succ, mul_comm (k + j + 1)]
        exact Nat.mul_le_mul ih (by omega)
    rw [one_div, inv_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), ← div_eq_inv_mul,
      le_div_iff₀ (pow_pos hk_pos d)]
    exact_mod_cast hnat d
  have htilted_ratio : ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ (k + d) * sumProb n (k + d) (tiltedPMF n ν q_eff) n)
        / ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * sumProb n k (tiltedPMF n ν q_eff) n)
      ≤ (1000 * Real.sqrt (k : ℝ) * σ₀) * (tiltedZ n ν q_eff) ^ d := by
    have hC_pos : 0 < (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k :=
      mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hν_pos n)) (pow_pos (tiltedZ_pos n hν_pos q_eff) k)
    have hsp_pos : 0 < sumProb n k (tiltedPMF n ν q_eff) n := lt_of_lt_of_le (by positivity) hlclt_lo
    have hrew : ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ (k + d) * sumProb n (k + d) (tiltedPMF n ν q_eff) n)
          / ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * sumProb n k (tiltedPMF n ν q_eff) n)
        = (tiltedZ n ν q_eff) ^ d * (sumProb n (k + d) (tiltedPMF n ν q_eff) n / sumProb n k (tiltedPMF n ν q_eff) n) := by
      rw [pow_add]; field_simp [hC_pos.ne', hsp_pos.ne', (pow_pos (tiltedZ_pos n hν_pos q_eff) k).ne']
    rw [hrew]
    have hdiv : sumProb n (k + d) (tiltedPMF n ν q_eff) n / sumProb n k (tiltedPMF n ν q_eff) n ≤ 1000 * Real.sqrt (k : ℝ) * σ₀ := by
      have h1 := div_le_div₀ zero_le_one hsum_le1 (by positivity) hlclt_lo
      rwa [one_div_one_div] at h1
    have hmul := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (tiltedZ_pos n hν_pos q_eff).le d)
    linarith only [hmul]
  have hZ_ub : tiltedZ n ν q_eff ≤ 12 * σ₀ * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1) :=
    le_trans hZ_hi (mul_le_mul_of_nonneg_left (tiltedWeight_mode_le_exp hν_pos (by omega) hmode_r) (by positivity))
  have htot : Z_all_gnm n M (k + d) / Z_all_gnm n M k
      ≤ (2000 * Real.exp 1 * Real.sqrt (k : ℝ) * σ₀)
          * (12 * σ₀ / (k : ℝ) * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)) ^ d := by
    have hratio_nn : 0 ≤ ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ (k + d) * sumProb n (k + d) (tiltedPMF n ν q_eff) n)
          / ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * sumProb n k (tiltedPMF n ν q_eff) n) := by
      have hsp1_nn : 0 ≤ sumProb n (k + d) (tiltedPMF n ν q_eff) n :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
      have hsp2_pos : 0 < sumProb n k (tiltedPMF n ν q_eff) n := lt_of_lt_of_le (by positivity) hlclt_lo
      have hZ_pos := tiltedZ_pos n hν_pos q_eff
      positivity
    have h1 := le_trans hratio_gnp (mul_le_mul (mul_le_mul_of_nonneg_left hfac_ratio (by positivity)) htilted_ratio hratio_nn (by positivity))
    have h2 : (tiltedZ n ν q_eff) ^ d ≤ (12 * σ₀ * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (tiltedZ_pos n hν_pos q_eff).le hZ_ub d
    have h3 : (2 * Real.exp 1 * (1 / (k : ℝ)) ^ d) * (1000 * Real.sqrt (k : ℝ) * σ₀ * (tiltedZ n ν q_eff) ^ d)
        ≤ (2 * Real.exp 1 * (1 / (k : ℝ)) ^ d)
            * (1000 * Real.sqrt (k : ℝ) * σ₀ * (12 * σ₀ * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)) ^ d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    refine le_trans (le_trans h1 h3) (le_of_eq ?_)
    have hrew : (1 / (k : ℝ)) ^ d * (12 * σ₀ * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)) ^ d
        = (12 * σ₀ / (k : ℝ) * Real.exp (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [← hrew]; ring
  refine ⟨hZk_pos, hZkd_pos, ?_⟩
  have hlog := Real.log_le_log (div_pos hZkd_pos hZk_pos) htot
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hpref_log : Real.log (2000 * Real.exp 1 * Real.sqrt (k : ℝ) * σ₀) ≤ 3 * Real.log (n : ℝ) := by
    have h1 : 2000 * Real.exp 1 * Real.sqrt (k : ℝ) * σ₀ ≤ (n : ℝ) ^ (3 : ℕ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsk : Real.sqrt (k : ℝ) ≤ (n : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
        exact le_trans this (by exact_mod_cast hkn)
      have hσn : σ₀ ≤ (n : ℝ) := le_trans hσ₀_n13 (by
        calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
      have h6000 : 2000 * Real.exp 1 ≤ (n : ℝ) := by
        have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [he3, this]
      have ha := mul_le_mul h6000 hsk (Real.sqrt_nonneg _) hn_pos.le
      have hb := mul_le_mul ha hσn hσ₀_pos.le (by positivity)
      linarith only [hb, show (n : ℝ) * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 : ℕ) by ring]
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have hstep_log : Real.log (12 * σ₀ / (k : ℝ)) + (q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 + (a₀ : ℝ) + 1)
      ≤ (1 + 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) := by
    have hlog_12σk : Real.log (12 * σ₀ / (k : ℝ)) ≤ 3 := by
      have hle12 : 12 * σ₀ / (k : ℝ) ≤ 12 := by
        rw [div_le_iff₀ hk_pos]; have := le_trans hσ₀_n13 hk_lo; linarith only [this]
      have h12e3 : (12 : ℝ) ≤ Real.exp 3 := by
        have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h4 3
        rw [← Real.exp_natCast_mul] at h5; norm_num at h5; linarith
      have := Real.log_le_log (by positivity) (le_trans hle12 h12e3)
      rwa [Real.log_exp] at this
    -- Show `241 * σ₀ ≤ 2 * s / log k`!
    have h241σ : 241 * σ₀ ≤ 2 * s / Real.log (k : ℝ) := by
      have hqσ : q_eff * σ₀ ≤ 1 / 100 := by
        dsimp only [σ₀]
        have hrew : q_eff * (1 / Real.sqrt q_eff) = Real.sqrt q_eff := by
          rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne', Real.mul_self_sqrt hq_pos.le]
        rw [hrew]; rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      have hqs_ge : (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ q_eff * s := by
        have h1 : (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
        exact le_trans h1 (mul_le_mul_of_nonneg_right hq_ge_qM hs_pos.le)
      have h1 : 241 * (q_eff * σ₀) * Real.log (k : ℝ) ≤ 2 * (q_eff * s) := by nlinarith only [hqσ, hqs_ge, hlogk_pos]
      have h2 : q_eff * (241 * σ₀ * Real.log (k : ℝ)) ≤ q_eff * (2 * s) := by linarith only [h1]
      have h3 : 241 * σ₀ * Real.log (k : ℝ) ≤ 2 * s := le_of_mul_le_mul_left h2 hq_pos
      exact (le_div_iff₀ hlogk_pos).mpr h3
    have ha0_ub : (a₀ : ℝ) + 1 ≤ s * (1 + 2 / Real.log (k : ℝ)) := by
      have h1 : (a₀ : ℝ) + 1 ≤ s + 241 * σ₀ := by linarith only [(abs_le.mp hmean_gap).2, hσ₀_100]
      linarith only [h1, h241σ, show s * (1 + 2 / Real.log (k : ℝ)) = s + 2 * s / Real.log (k : ℝ) by ring]
    have ha0_sq : (a₀ : ℝ) * ((a₀ : ℝ) + 1) ≤ s ^ 2 * (1 + 5 / Real.log (k : ℝ)) := by
      have h1 : (a₀ : ℝ) * ((a₀ : ℝ) + 1) ≤ (s * (1 + 2 / Real.log (k : ℝ))) ^ 2 := by
        rw [sq]; exact mul_le_mul (by linarith only [ha0_ub]) ha0_ub (by positivity) (by positivity)
      have h2 : (1 + 2 / Real.log (k : ℝ)) ^ 2 ≤ 1 + 5 / Real.log (k : ℝ) := by
        have hlk4 : (4 : ℝ) ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
        have h4 : (2 / Real.log (k : ℝ)) ^ 2 ≤ 1 / Real.log (k : ℝ) := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogk_pos) hlogk_pos]; nlinarith only [hlk4, hlogk_pos]
        have hexp : (1 + 2 / Real.log (k : ℝ)) ^ 2 = 1 + 4 / Real.log (k : ℝ) + (2 / Real.log (k : ℝ)) ^ 2 := by ring
        linarith only [hexp, h4, show 1 + 4 / Real.log (k : ℝ) + 1 / Real.log (k : ℝ) = 1 + 5 / Real.log (k : ℝ) by ring]
      rw [mul_pow] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))
    have hqeff_s : q_eff * s ≤ 2 * Real.log (k : ℝ) * (1 + 2 / Real.log (k : ℝ)) := by
      have hfac : 2 * (n : ℝ) * (s + 1) / (N : ℝ) ≤ 1 / Real.log (k : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hlogk_pos]
        have h1 : (n : ℝ) * (s + 1) * Real.log (k : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by
          have hs1 : s + 1 ≤ 2 * s := by nlinarith only [hs_lo, hlogn12]
          have hlk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
          have h16log : 16 * Real.log (n : ℝ) ≤ (k : ℝ) := by
            have h1' : (16 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
              have hb : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
                have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
                rw [Real.log_rpow hn_pos] at h; linarith
              have hc : (96 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
                le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
              have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              nlinarith only [hb, hc, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
            exact le_trans h1' hk_lo
          have hrew : (n : ℝ) * (2 * s) * Real.log (k : ℝ) = 2 * ((n : ℝ) ^ 2 / (k : ℝ)) * Real.log (k : ℝ) := by
            dsimp only [s]; field_simp [hk_pos.ne']
          have h2 : (n : ℝ) * (s + 1) * Real.log (k : ℝ) ≤ (n : ℝ) * (2 * s) * Real.log (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hs1 hn_pos.le
            exact mul_le_mul_of_nonneg_right this hlogk_pos.le
          have h3 : 2 * ((n : ℝ) ^ 2 / (k : ℝ)) * Real.log (k : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by
            have h4 : 16 * Real.log (k : ℝ) ≤ (k : ℝ) := by linarith only [hlk_le, h16log]
            have h5 : 2 * Real.log (k : ℝ) / (k : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [h4]
            have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (n : ℝ))
            linarith only [h6, show 2 * Real.log (k : ℝ) / (k : ℝ) * (n : ℝ) ^ 2 = 2 * ((n : ℝ) ^ 2 / (k : ℝ)) * Real.log (k : ℝ) by ring,
              show 1 / 8 * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 8 by ring]
          linarith only [h2, hrew, h3]
        linarith only [h1, hN_ge]
      have hqM_s : q_M * s ≤ 2 * Real.log (k : ℝ) + 1 / 100 := by linarith only [(abs_le.mp hqs_close).2]
      have h1 := mul_le_mul_of_nonneg_right hq_le_close hs_pos.le
      have h2 : q_M * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) * s ≤ (2 * Real.log (k : ℝ) + 1 / 100) * (1 + 1 / Real.log (k : ℝ)) := by
        have hqM_nn : 0 ≤ q_M := by
          have : (M : ℝ) / (N : ℝ) < 1 := by
            have h1' : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hpM_hi, h1']
          dsimp only [q_M]; linarith only [log_one_sub_le this, show (0 : ℝ) ≤ (M : ℝ) / (N : ℝ) by positivity]
        have ha : q_M * s * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) ≤ (2 * Real.log (k : ℝ) + 1 / 100) * (1 + 1 / Real.log (k : ℝ)) :=
          mul_le_mul hqM_s (by linarith only [hfac]) (by positivity) (by positivity)
        linarith only [ha, show q_M * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) * s = q_M * s * (1 + 2 * (n : ℝ) * (s + 1) / (N : ℝ)) by ring]
      have h3 : (2 * Real.log (k : ℝ) + 1 / 100) * (1 + 1 / Real.log (k : ℝ)) ≤ 2 * Real.log (k : ℝ) * (1 + 2 / Real.log (k : ℝ)) := by
        have hr1 : (2 * Real.log (k : ℝ) + 1 / 100) * (1 + 1 / Real.log (k : ℝ))
            = 2 * Real.log (k : ℝ) + 2 + 1 / 100 + (1 / 100) / Real.log (k : ℝ) := by field_simp [hlogk_pos.ne']; ring
        have hr2 : 2 * Real.log (k : ℝ) * (1 + 2 / Real.log (k : ℝ)) = 2 * Real.log (k : ℝ) + 4 := by
          field_simp [hlogk_pos.ne']; ring
        have hsm : (1 / 100 : ℝ) / Real.log (k : ℝ) ≤ 1 := by rw [div_le_one hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
        linarith only [hr1, hr2, hsm]
      linarith only [h1, h2, h3]
    have hmain : q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) / 2 ≤ (1 + 10 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) := by
      have h1 : q_eff * ((a₀ : ℝ) * ((a₀ : ℝ) + 1)) ≤ q_eff * (s ^ 2 * (1 + 5 / Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_left ha0_sq hq_pos.le
      have h2 : q_eff * s * s * (1 + 5 / Real.log (k : ℝ))
          ≤ (2 * Real.log (k : ℝ) * (1 + 2 / Real.log (k : ℝ))) * s * (1 + 5 / Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqeff_s hs_pos.le) (by positivity)
      have h3 : (1 + 2 / Real.log (k : ℝ)) * (1 + 5 / Real.log (k : ℝ)) ≤ 1 + 10 / Real.log (k : ℝ) := by
        have hlk10 : (10 : ℝ) ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
        have h10 : 10 / (Real.log (k : ℝ)) ^ 2 ≤ 3 / Real.log (k : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogk_pos) hlogk_pos]; nlinarith only [hlk10, hlogk_pos]
        have hexp : (1 + 2 / Real.log (k : ℝ)) * (1 + 5 / Real.log (k : ℝ))
            = 1 + 7 / Real.log (k : ℝ) + 10 / (Real.log (k : ℝ)) ^ 2 := by ring
        linarith only [hexp, h10, show 1 + 7 / Real.log (k : ℝ) + 3 / Real.log (k : ℝ) = 1 + 10 / Real.log (k : ℝ) by ring]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.log (k : ℝ) * s by positivity)
      linarith only [h1, h2, h4,
        show q_eff * (a₀ : ℝ) * ((a₀ : ℝ) + 1) = q_eff * ((a₀ : ℝ) * ((a₀ : ℝ) + 1)) by ring,
        show q_eff * (s ^ 2 * (1 + 5 / Real.log (k : ℝ))) = q_eff * s * s * (1 + 5 / Real.log (k : ℝ)) by ring,
        show (2 * Real.log (k : ℝ) * (1 + 2 / Real.log (k : ℝ))) * s * (1 + 5 / Real.log (k : ℝ))
            = 2 * (Real.log (k : ℝ) * s * ((1 + 2 / Real.log (k : ℝ)) * (1 + 5 / Real.log (k : ℝ)))) by ring,
        show Real.log (k : ℝ) * s * (1 + 10 / Real.log (k : ℝ)) = (1 + 10 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) by ring]
    have ha0_le2s : (a₀ : ℝ) + 4 ≤ 3 * s := by
      have h1 : 2 / Real.log (k : ℝ) ≤ 1 := by rw [div_le_one hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
      have h2 : (a₀ : ℝ) + 1 ≤ 2 * s := by nlinarith only [ha0_ub, h1, hs_pos]
      have h3 : (3 : ℝ) ≤ s := by nlinarith only [hs_lo, hlogn12]
      linarith only [h2, h3]
    have hrew : (1 + 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ)
        = (1 + 10 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) + 10 * s := by
      field_simp [hlogk_pos.ne']; ring
    linarith only [hlog_12σk, hmain, ha0_le2s, hrew, hs_pos]
  have hd_mul := mul_le_mul_of_nonneg_left hstep_log (Nat.cast_nonneg d)
  linarith only [hlog, hpref_log, hd_mul,
    show (d : ℝ) * ((1 + 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ))
        = (d : ℝ) * (1 + 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) by ring]

set_option maxHeartbeats 1200000 in
/-- **ONE-SHOT MULTI-STEP LOWER BOUND ON `Z_all_gnm n M (k + d)` VS `Z_all_gnm n M k`:**
Exact symmetric counterpart of `Z_all_gnm_multistep_upper`, anchored at `k + d`:
`Z_all_gnm n M k * exp(d * (1 - 20 / log(k+d)) * (n / (k+d)) * log(k+d) - 3 * log n) ≤ Z_all_gnm n M (k + d)`! -/
theorem Z_all_gnm_multistep_lower {n M k d : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hkdn : k + d ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 3 / Real.log (n : ℝ))
    (hqs_close : |-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / ((k + d : ℕ) : ℝ))
        - 2 * Real.log ((k + d : ℕ) : ℝ)| ≤ 1 / 100) :
    0 < Z_all_gnm n M (k + d) ∧
    Z_all_gnm n M k * Real.exp ((d : ℝ) * (1 - 20 / Real.log ((k + d : ℕ) : ℝ))
        * ((n : ℝ) / ((k + d : ℕ) : ℝ)) * Real.log ((k + d : ℕ) : ℝ) - 3 * Real.log (n : ℝ))
      ≤ Z_all_gnm n M (k + d) := by
  set k₁ := k + d
  have hk1_1 : 1 ≤ k₁ := by omega
  have hanc := Z_all_gnm_anchor_lower_and_tilted hn hk1_1 hkdn hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi hqs_close
  dsimp only at hanc
  obtain ⟨hFM_lt, hp_pos, hp_lt1, hq_pos, hq_sm, hk_lo, hk94, hlogk_ge3, hs_lo, hFeq_le, hq_le_close, hq_ge_qM,
    hgnm_ge, ν, a₁, hν_pos, ha₁_2, ha₁_le, hν_mean, hmean_gap, hσ₁_100, hσ₁_n13, hmode_l, hmode_r,
    hZ_lo, hZ_hi, hlclt_lo⟩ := hanc
  set N := n.choose 2
  set F₁ := equitableMonoPairs n k₁
  set p₁ : ℝ := (M : ℝ) / ((N - F₁ : ℕ) : ℝ)
  set q₁ : ℝ := -Real.log (1 - p₁)
  set q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
  set σ₁ : ℝ := 1 / Real.sqrt q₁
  set s₁ : ℝ := (n : ℝ) / (k₁ : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk1_1
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hlogk_pos : 0 < Real.log (k₁ : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  have hs₁_pos : 0 < s₁ := div_pos hn_pos hk1_pos
  have hσ₁_pos : 0 < σ₁ := by linarith only [hσ₁_100]
  have hYgnp_k1_pos : 0 < gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ)) := by
    rw [gnpExp_card_coloring_eq_tilted hp_lt1 hν_pos]
    have hsp_pos : 0 < sumProb n k₁ (tiltedPMF n ν q₁) n := lt_of_lt_of_le (by positivity) hlclt_lo
    have hZ_pos : 0 < tiltedZ n ν q₁ := tiltedZ_pos n hν_pos q₁
    positivity
  have hYgnp_k_pos : 0 < gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    rw [gnpExp_card_coloring n k p₁]
    have hmem : (fun _ : Fin n => (⟨0, hk1⟩ : Fin k)) ∈ (Finset.univ : Finset (Fin n → Fin k)) := Finset.mem_univ _
    have ht_pos : 0 < (1 - p₁) ^ ∑ c : Fin k, (colorClassFinset (fun _ : Fin n => (⟨0, hk1⟩ : Fin k)) c).card.choose 2 :=
      pow_pos (by linarith only [hp_lt1]) _
    exact lt_of_lt_of_le ht_pos (Finset.single_le_sum
      (f := fun σ : Fin n → Fin k => (1 - p₁) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
      (fun _ _ => pow_nonneg (by linarith only [hp_lt1]) _) hmem)
  have hpref_pos : 0 < ((((N - F₁).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p₁) ^ F₁)⁻¹ := by
    have h1 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
    have h3 : 0 < (1 - p₁) ^ F₁ := pow_pos (by linarith only [hp_lt1]) F₁
    positivity
  have hgnm_lb_pos : 0 < (Real.exp (-1) / 2) * ((((N - F₁).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p₁) ^ F₁)⁻¹
      * (gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ)) / (k₁.factorial : ℝ)) := by
    have h1 : (Real.exp (-1) / 2) * ((((N - F₁).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p₁) ^ F₁)⁻¹
          * (gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ)) / (k₁.factorial : ℝ))
        = (Real.exp (-1) / 2) * (((((N - F₁).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * ((1 - p₁) ^ F₁)⁻¹)
          * (gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ)) / (k₁.factorial : ℝ)) := by ring
    rw [h1]
    exact mul_pos (mul_pos (by positivity) hpref_pos) (div_pos hYgnp_k1_pos (Nat.cast_pos.mpr (Nat.factorial_pos k₁)))
  have hZk1_pos : 0 < Z_all_gnm n M k₁ := lt_of_lt_of_le hgnm_lb_pos hgnm_ge
  refine ⟨hZk1_pos, ?_⟩
  have hup_k := Z_all_gnm_le_tangent_gnp (n := n) (M := M) (k := k) (x₀ := F₁) hM_lt.le hFM_lt
  dsimp only at hup_k
  -- Show `(Real.exp (-1) / 2) * (k! / k₁!) * (Y_gnp(k₁) / Y_gnp(k)) * Z_all(k) ≤ Z_all(k₁)`:
  set B : ℝ := (Real.exp (-1) / 2) * ((k.factorial : ℝ) / (k₁.factorial : ℝ))
      * (gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ))
          / gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_mul : Z_all_gnm n M k * B ≤ Z_all_gnm n M k₁ := by
    have h1 := mul_le_mul_of_nonneg_right hup_k hB_pos.le
    refine le_trans h1 (le_trans (le_of_eq ?_) hgnm_ge)
    dsimp only [B, N, F₁, p₁] at hYgnp_k_pos ⊢
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    have hk1_ne : (k₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k₁).ne'
    field_simp [hYgnp_k_pos.ne', hk_ne, hk1_ne]
  -- Lower bound `B`:
  have hZ_all_nn : 0 ≤ Z_all_gnm n M k := by
    rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  suffices hB_lb : Real.exp ((d : ℝ) * (1 - 20 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) - 3 * Real.log (n : ℝ)) ≤ B by
    exact le_trans (mul_le_mul_of_nonneg_left hB_lb hZ_all_nn) hB_mul
  have hfac_lb : (1 / (k₁ : ℝ)) ^ d ≤ (k.factorial : ℝ) / (k₁.factorial : ℝ) := by
    have hnat2 : ∀ j : ℕ, j ≤ d → (k + j).factorial ≤ k.factorial * k₁ ^ j := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [pow_succ, ← mul_assoc, show k + (j + 1) = (k + j) + 1 by omega, Nat.factorial_succ, mul_comm (k + j + 1)]
        exact Nat.mul_le_mul (ih (by omega)) (by omega)
    have hbd := hnat2 d le_rfl
    rw [one_div, inv_pow, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k₁)), inv_mul_le_iff₀ (pow_pos hk1_pos d)]
    exact_mod_cast (show k₁.factorial ≤ k₁ ^ d * k.factorial by linarith [mul_comm k.factorial (k₁ ^ d)])
  have hsum_k_le1 : sumProb n k (tiltedPMF n ν q₁) n ≤ 1 := by
    unfold sumProb
    calc ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α => ∑ c, (α c : ℕ) = n),
            ∏ c, tiltedPMF n ν q₁ (α c : ℕ)
        ≤ ∑ α : Fin k → Fin (n + 1), ∏ c, tiltedPMF n ν q₁ (α c : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q₁ _
      _ = ∏ _c : Fin k, ∑ a : Fin (n + 1), tiltedPMF n ν q₁ (a : ℕ) :=
          (Fintype.prod_sum fun (_ : Fin k) (a : Fin (n + 1)) => tiltedPMF n ν q₁ (a : ℕ)).symm
      _ = 1 := by
          have h1 : ∑ a : Fin (n + 1), tiltedPMF n ν q₁ (a : ℕ) = 1 := by
            rw [Fin.sum_univ_eq_sum_range]; exact tiltedPMF_sum_eq_one n hν_pos q₁
          simp [h1]
  have hY_ratio_lb : (1 / (1000 * Real.sqrt (k₁ : ℝ) * σ₁)) * (tiltedZ n ν q₁) ^ d
      ≤ gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k₁)) : ℝ))
          / gnpExp n p₁ (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    rw [gnpExp_card_coloring_eq_tilted (k := k₁) hp_lt1 hν_pos,
        gnpExp_card_coloring_eq_tilted (k := k) hp_lt1 hν_pos]
    have hsp_k_pos : 0 < sumProb n k (tiltedPMF n ν q₁) n := by
      have hC_pos : 0 < (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q₁) ^ k :=
        mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hν_pos n)) (pow_pos (tiltedZ_pos n hν_pos q₁) k)
      rw [gnpExp_card_coloring_eq_tilted (k := k) hp_lt1 hν_pos] at hYgnp_k_pos
      exact pos_of_mul_pos_right hYgnp_k_pos hC_pos.le
    have hrew : ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q₁) ^ k₁ * sumProb n k₁ (tiltedPMF n ν q₁) n)
          / ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q₁) ^ k * sumProb n k (tiltedPMF n ν q₁) n)
        = (tiltedZ n ν q₁) ^ d * (sumProb n k₁ (tiltedPMF n ν q₁) n / sumProb n k (tiltedPMF n ν q₁) n) := by
      have hC_pos : 0 < (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q₁) ^ k :=
        mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hν_pos n)) (pow_pos (tiltedZ_pos n hν_pos q₁) k)
      rw [show k₁ = k + d from rfl, pow_add]
      field_simp [hC_pos.ne', hsp_k_pos.ne', (pow_pos (tiltedZ_pos n hν_pos q₁) k).ne']
    rw [hrew]
    have hdiv : 1 / (1000 * Real.sqrt (k₁ : ℝ) * σ₁) ≤ sumProb n k₁ (tiltedPMF n ν q₁) n / sumProb n k (tiltedPMF n ν q₁) n :=
      le_trans hlclt_lo (le_div_iff₀ hsp_k_pos |>.mpr (by
        have hsp_nn : 0 ≤ sumProb n k₁ (tiltedPMF n ν q₁) n := le_trans (by positivity) hlclt_lo
        nlinarith only [hsum_k_le1, hsp_nn]))
    have hmul := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (tiltedZ_pos n hν_pos q₁).le d)
    linarith only [hmul]
  have hZ_lb : (σ₁ / (6 * Real.exp 1 * (a₁ : ℝ))) * Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ))
      ≤ tiltedZ n ν q₁ := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left (exp_div_le_tiltedWeight_mode hν_pos (by omega) hmode_l) (by positivity : 0 ≤ (1 / 6 : ℝ) * σ₁)) hZ_lo
    linarith only [h1,
      show (1 / 6 : ℝ) * σ₁ * (Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ)) / (Real.exp 1 * (a₁ : ℝ)))
          = (σ₁ / (6 * Real.exp 1 * (a₁ : ℝ))) * Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ)) by ring]
  -- Lower bound `(1 / k₁) * tiltedZ ≥ exp ((1 - 20 / log k₁) * s₁ * log k₁)`:
  have hstep_lb : Real.exp ((1 - 20 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ)) ≤ (1 / (k₁ : ℝ)) * tiltedZ n ν q₁ := by
    have h1 : (σ₁ / (6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ))) * Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ))
        ≤ (1 / (k₁ : ℝ)) * tiltedZ n ν q₁ := by
      have hm := mul_le_mul_of_nonneg_left hZ_lb (by positivity : 0 ≤ 1 / (k₁ : ℝ))
      linarith only [hm,
        show 1 / (k₁ : ℝ) * (σ₁ / (6 * Real.exp 1 * (a₁ : ℝ)) * Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ)))
            = (σ₁ / (6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ))) * Real.exp (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ)) by ring]
    refine le_trans ?_ h1
    have hcoef : Real.exp (-(2 * Real.log (n : ℝ))) ≤ σ₁ / (6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ)) := by
      have h6e : 6 * Real.exp 1 ≤ σ₁ := by linarith [Real.exp_one_lt_d9, hσ₁_100]
      have ha1n : (a₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha₁_le
      have hk1n : (k₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkdn
      have hprod : 6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ) ≤ σ₁ * (n : ℝ) ^ 2 := by
        have h1' : (a₁ : ℝ) * (k₁ : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [ha1n, hk1n, hn_pos, hk1_pos]
        have h2' := mul_le_mul h6e h1' (by positivity) hσ₁_pos.le
        linarith only [h2', show 6 * Real.exp 1 * ((a₁ : ℝ) * (k₁ : ℝ)) = 6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ) by ring]
      have hinv : 1 / (n : ℝ) ^ 2 ≤ σ₁ / (6 * Real.exp 1 * (a₁ : ℝ) * (k₁ : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]; linarith only [hprod]
      have hexp : Real.exp (-(2 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 2 := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
      rw [hexp]; exact hinv
    have hmul := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 + (a₁ : ℝ))).le
    rw [← Real.exp_add] at hmul
    refine le_trans (Real.exp_le_exp.mpr ?_) hmul
    -- Show `(1 - 20 / log k₁) * s₁ * log k₁ ≤ -2 log n + q₁ * a₁ * (a₁ - 1) / 2 + a₁`:
    have h241σ : 241 * σ₁ ≤ 2 * s₁ / Real.log (k₁ : ℝ) := by
      have hqσ : q₁ * σ₁ ≤ 1 / 100 := by
        dsimp only [σ₁]
        have hrew : q₁ * (1 / Real.sqrt q₁) = Real.sqrt q₁ := by
          rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne', Real.mul_self_sqrt hq_pos.le]
        rw [hrew, Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      have hqs_ge : (19 / 10 : ℝ) * Real.log (k₁ : ℝ) ≤ q₁ * s₁ := by
        have h1' : (19 / 10 : ℝ) * Real.log (k₁ : ℝ) ≤ q_M * s₁ := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
        exact le_trans h1' (mul_le_mul_of_nonneg_right hq_ge_qM hs₁_pos.le)
      have h1' : q₁ * (241 * σ₁ * Real.log (k₁ : ℝ)) ≤ q₁ * (2 * s₁) := by nlinarith only [hqσ, hqs_ge, hlogk_pos]
      exact (le_div_iff₀ hlogk_pos).mpr (le_of_mul_le_mul_left h1' hq_pos)
    have ha1_lb : s₁ * (1 - 2 / Real.log (k₁ : ℝ)) ≤ (a₁ : ℝ) - 1 := by
      have h1' : s₁ - 241 * σ₁ ≤ (a₁ : ℝ) - 1 := by linarith only [(abs_le.mp hmean_gap).1, hσ₁_100]
      linarith only [h1', h241σ, show s₁ * (1 - 2 / Real.log (k₁ : ℝ)) = s₁ - 2 * s₁ / Real.log (k₁ : ℝ) by ring]
    have ha1_nn : 0 ≤ 1 - 2 / Real.log (k₁ : ℝ) := by
      have : 2 / Real.log (k₁ : ℝ) ≤ 1 := by rw [div_le_one hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
      linarith
    have ha1_sq : s₁ ^ 2 * (1 - 4 / Real.log (k₁ : ℝ)) ≤ (a₁ : ℝ) * ((a₁ : ℝ) - 1) := by
      have h1' : (s₁ * (1 - 2 / Real.log (k₁ : ℝ))) ^ 2 ≤ (a₁ : ℝ) * ((a₁ : ℝ) - 1) := by
        rw [sq]; exact mul_le_mul (by linarith only [ha1_lb]) ha1_lb (by positivity) (by positivity)
      have h2' : 1 - 4 / Real.log (k₁ : ℝ) ≤ (1 - 2 / Real.log (k₁ : ℝ)) ^ 2 := by
        have hsq : 0 ≤ (2 / Real.log (k₁ : ℝ)) ^ 2 := sq_nonneg _
        linarith only [hsq, show (1 - 2 / Real.log (k₁ : ℝ)) ^ 2 = 1 - 4 / Real.log (k₁ : ℝ) + (2 / Real.log (k₁ : ℝ)) ^ 2 by ring]
      rw [mul_pow] at h1'
      exact le_trans (mul_le_mul_of_nonneg_left h2' (sq_nonneg s₁)) h1'
    have hq1s : 2 * Real.log (k₁ : ℝ) * (1 - 1 / Real.log (k₁ : ℝ)) ≤ q₁ * s₁ := by
      have h1' : 2 * Real.log (k₁ : ℝ) - 1 / 100 ≤ q_M * s₁ := by linarith only [(abs_le.mp hqs_close).1]
      have h2' : q_M * s₁ ≤ q₁ * s₁ := mul_le_mul_of_nonneg_right hq_ge_qM hs₁_pos.le
      have hrw : 2 * Real.log (k₁ : ℝ) * (1 - 1 / Real.log (k₁ : ℝ)) = 2 * Real.log (k₁ : ℝ) - 2 := by
        field_simp [hlogk_pos.ne']
      linarith only [h1', h2', hrw]
    have hmain : (1 - 6 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) ≤ q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) / 2 := by
      have h1' : q₁ * (s₁ ^ 2 * (1 - 4 / Real.log (k₁ : ℝ))) ≤ q₁ * ((a₁ : ℝ) * ((a₁ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left ha1_sq hq_pos.le
      have h4_nn : 0 ≤ 1 - 4 / Real.log (k₁ : ℝ) := by
        have : 4 / Real.log (k₁ : ℝ) ≤ 1 := by rw [div_le_one hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
        linarith
      have h2' : (2 * Real.log (k₁ : ℝ) * (1 - 1 / Real.log (k₁ : ℝ))) * s₁ * (1 - 4 / Real.log (k₁ : ℝ))
          ≤ q₁ * s₁ * s₁ * (1 - 4 / Real.log (k₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq1s hs₁_pos.le) h4_nn
      have h3' : 1 - 6 / Real.log (k₁ : ℝ) ≤ (1 - 1 / Real.log (k₁ : ℝ)) * (1 - 4 / Real.log (k₁ : ℝ)) := by
        have hnn : 0 ≤ 4 / (Real.log (k₁ : ℝ)) ^ 2 := by positivity
        have hexp : (1 - 1 / Real.log (k₁ : ℝ)) * (1 - 4 / Real.log (k₁ : ℝ))
            = 1 - 5 / Real.log (k₁ : ℝ) + 4 / (Real.log (k₁ : ℝ)) ^ 2 := by ring
        have hpos : 0 ≤ 1 / Real.log (k₁ : ℝ) := by positivity
        linarith only [hexp, hnn, hpos,
          show 1 - 5 / Real.log (k₁ : ℝ) - (1 - 6 / Real.log (k₁ : ℝ)) = 1 / Real.log (k₁ : ℝ) by ring]
      have h4' := mul_le_mul_of_nonneg_left h3' (show 0 ≤ Real.log (k₁ : ℝ) * s₁ by positivity)
      linarith only [h1', h2', h4',
        show q₁ * (a₁ : ℝ) * ((a₁ : ℝ) - 1) = q₁ * ((a₁ : ℝ) * ((a₁ : ℝ) - 1)) by ring,
        show q₁ * (s₁ ^ 2 * (1 - 4 / Real.log (k₁ : ℝ))) = q₁ * s₁ * s₁ * (1 - 4 / Real.log (k₁ : ℝ)) by ring,
        show (2 * Real.log (k₁ : ℝ) * (1 - 1 / Real.log (k₁ : ℝ))) * s₁ * (1 - 4 / Real.log (k₁ : ℝ))
            = 2 * (Real.log (k₁ : ℝ) * s₁ * ((1 - 1 / Real.log (k₁ : ℝ)) * (1 - 4 / Real.log (k₁ : ℝ)))) by ring,
        show Real.log (k₁ : ℝ) * s₁ * (1 - 6 / Real.log (k₁ : ℝ)) = (1 - 6 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) by ring]
    have ha1_ge_2logn : 2 * Real.log (n : ℝ) ≤ (a₁ : ℝ) := by
      have h1' : (1 / 2 : ℝ) * s₁ ≤ (a₁ : ℝ) := by
        have : 2 / Real.log (k₁ : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
        nlinarith only [ha1_lb, this, hs₁_pos]
      nlinarith only [h1', hs_lo, hlogn12]
    have hdiff : (1 - 20 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) ≤ (1 - 6 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) := by
      have : 0 ≤ (14 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) := by positivity
      linarith only [this,
        show (1 - 6 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) - (1 - 20 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ)
            = (14 / Real.log (k₁ : ℝ)) * s₁ * Real.log (k₁ : ℝ) by ring]
    linarith only [hdiff, hmain, ha1_ge_2logn]
  -- Combine prefactor `Real.exp (-1) / 2 * (1 / (1000 * √k₁ * σ₁)) ≥ Real.exp (-3 * log n)` with `hstep_lb ^ d`:
  have hpref_lb : Real.exp (-(3 * Real.log (n : ℝ))) ≤ (Real.exp (-1) / 2) * (1 / (1000 * Real.sqrt (k₁ : ℝ) * σ₁)) := by
    have h1 : 2000 * Real.exp 1 * Real.sqrt (k₁ : ℝ) * σ₁ ≤ (n : ℝ) ^ (3 : ℕ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsk : Real.sqrt (k₁ : ℝ) ≤ (n : ℝ) := by
        have : Real.sqrt (k₁ : ℝ) ≤ (k₁ : ℝ) := by
          have : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_1
          nlinarith [Real.sq_sqrt hk1_pos.le, Real.sqrt_nonneg (k₁ : ℝ)]
        exact le_trans this (by exact_mod_cast hkdn)
      have hσn : σ₁ ≤ (n : ℝ) := le_trans hσ₁_n13 (by
        calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
      have h6000 : 2000 * Real.exp 1 ≤ (n : ℝ) := by
        have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [he3, this]
      have ha := mul_le_mul h6000 hsk (Real.sqrt_nonneg _) hn_pos.le
      have hb := mul_le_mul ha hσn hσ₁_pos.le (by positivity)
      linarith only [hb, show (n : ℝ) * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 : ℕ) by ring]
    have hrew : Real.exp (-(3 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ (3 : ℕ) := by
      rw [Real.exp_neg, show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
    have hrew2 : (Real.exp (-1) / 2) * (1 / (1000 * Real.sqrt (k₁ : ℝ) * σ₁))
        = 1 / (2000 * Real.exp 1 * Real.sqrt (k₁ : ℝ) * σ₁) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr hk1_pos).ne', hσ₁_pos.ne']; ring
    rw [hrew, hrew2]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep_lb d
  rw [← Real.exp_natCast_mul, mul_pow] at hpow
  have hcomb := mul_le_mul hpref_lb hpow (by positivity) (by positivity)
  rw [← Real.exp_add] at hcomb
  refine le_trans (le_trans (le_of_eq ?_) hcomb) ?_
  · congr 1; ring
  · dsimp only [B]
    have hZ_nn : 0 ≤ (1 / (1000 * Real.sqrt (k₁ : ℝ) * σ₁)) * (tiltedZ n ν q₁) ^ d :=
      mul_nonneg (by positivity) (pow_nonneg (tiltedZ_pos n hν_pos q₁).le d)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hfac_lb (show 0 ≤ Real.exp (-1) / 2 by positivity)) hY_ratio_lb hZ_nn (by positivity)
    refine le_trans (le_of_eq ?_) h1; ring

/-! ### Part 2: Exact Zero-Stirling `STEP_eq` (Lemma 6.1(1)–(3)) & Geometric Union Bound -/

/-- Exact drop of `equitableMonoPairs` when `n / k ≤ n % k`:
`equitableMonoPairs n k - equitableMonoPairs n (k + 1) = (n / k + 1).choose 2`. -/
lemma equitableMonoPairs_drop_ge_s0 {n k : ℕ} (hk1 : 1 ≤ k) (hr : n / k ≤ n % k) :
    equitableMonoPairs n (k + 1) + (n / k + 1).choose 2 = equitableMonoPairs n k := by
  set s₀ := n / k
  set r := n % k
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have hdiv' : (k + 1) * s₀ + (r - s₀) = n := by
    have : (k + 1) * s₀ + (r - s₀) = k * s₀ + (s₀ + (r - s₀)) := by ring
    rw [this, Nat.add_sub_cancel' hr]; exact hdiv
  have hrem_lt : r - s₀ < k + 1 := lt_of_le_of_lt (Nat.sub_le r s₀) (Nat.lt_succ_of_lt hr_lt)
  have hq : n / (k + 1) = s₀ := by
    rw [← hdiv', Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt hrem_lt, add_zero]
  have hm : n % (k + 1) = r - s₀ := by
    rw [← hdiv', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  unfold equitableMonoPairs
  change (k + 1 - n % (k + 1)) * (n / (k + 1)).choose 2 + n % (k + 1) * (n / (k + 1) + 1).choose 2 + (s₀ + 1).choose 2
      = (k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2
  rw [hq, hm]
  have hch : (s₀ + 1).choose 2 = s₀.choose 2 + s₀ := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h2ch : 2 * (s₀.choose 2 : ℤ) = (s₀ : ℤ) * ((s₀ : ℤ) - 1) := by
    have h : 2 * s₀.choose 2 = s₀ * (s₀ - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self s₀).two_dvd
    cases h_s₀ : s₀ with
    | zero => simp
    | succ m =>
      rw [h_s₀] at h
      have hZ : 2 * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
  have hr' : s₀ ≤ r := hr
  have hle1 : r - s₀ ≤ k + 1 := hrem_lt.le
  zify [hr', hr_lt.le, hle1]
  rw [hch]; push_cast; linarith [h2ch]

/-- Exact drop of `equitableMonoPairs` when `n % k < n / k ≤ k` and `1 ≤ n / k`:
`equitableMonoPairs n k - equitableMonoPairs n (k + 1) = (n / k).choose 2 + n % k`. -/
lemma equitableMonoPairs_drop_lt_s0 {n k : ℕ} (hk1 : 1 ≤ k) (hs0 : 1 ≤ n / k) (hs0_le : n / k ≤ k)
    (hr : n % k < n / k) :
    equitableMonoPairs n (k + 1) + (n / k).choose 2 + n % k = equitableMonoPairs n k := by
  set s₀ := n / k
  set r := n % k
  set t := s₀ - 1 - r
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have ht_le : t ≤ k := by dsimp only [t]; omega
  have hr_le : r ≤ s₀ - 1 := by omega
  have hdiv' : (k + 1) * (s₀ - 1) + (k - t) = n := by
    zify [hs0, ht_le, hr_le] at hdiv ⊢
    dsimp only [t]; push_cast [Nat.cast_sub hs0, Nat.cast_sub hr_le]
    linarith
  have hq : n / (k + 1) = s₀ - 1 := by
    rw [← hdiv', Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega : k - t < k + 1), add_zero]
  have hm : n % (k + 1) = k - t := by
    rw [← hdiv', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - t < k + 1)]
  unfold equitableMonoPairs
  change (k + 1 - n % (k + 1)) * (n / (k + 1)).choose 2 + n % (k + 1) * (n / (k + 1) + 1).choose 2 + s₀.choose 2 + r
      = (k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2
  rw [hq, hm, Nat.sub_add_cancel hs0]
  have hch1 : (s₀ + 1).choose 2 = s₀.choose 2 + s₀ := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hch2 : s₀.choose 2 = (s₀ - 1).choose 2 + (s₀ - 1) := by
    have h1 := Nat.choose_succ_succ (s₀ - 1) 1
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hs0, Nat.choose_one_right] at h1
    change s₀.choose 2 = (s₀ - 1) + (s₀ - 1).choose 2 at h1; linarith
  have hsub_eq : k + 1 - (k - t) = t + 1 := by omega
  rw [hsub_eq]
  have h2ch : 2 * (((s₀ - 1).choose 2 : ℕ) : ℤ) = ((s₀ : ℤ) - 1) * ((s₀ : ℤ) - 2) := by
    have h : 2 * (s₀ - 1).choose 2 = (s₀ - 1) * (s₀ - 1 - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (s₀ - 1)).two_dvd
    rcases eq_or_lt_of_le hs0 with h1 | h2
    · rw [← h1]; simp
    · have hZ : 2 * (((s₀ - 1).choose 2 : ℕ) : ℤ) = ((s₀ - 1 : ℕ) : ℤ) * ((s₀ - 1 - 1 : ℕ) : ℤ) := by exact_mod_cast h
      rw [Nat.cast_sub hs0, Nat.cast_sub (by omega : 1 ≤ s₀ - 1), Nat.cast_sub hs0] at hZ
      push_cast at hZ ⊢; linarith
  have hs0' : 1 ≤ s₀ := hs0
  zify [hr_lt.le, ht_le, hs0', hr_le]
  rw [hch1, hch2]; dsimp only [t]
  push_cast [Nat.cast_sub hs0', Nat.cast_sub hr_le]
  linarith [h2ch]

/-- Helper: for any `a b : ℕ`, `(a + b).factorial ≤ a.factorial * (a + b) ^ b`. -/
lemma factorial_add_le_mul_pow (a b : ℕ) : (a + b).factorial ≤ a.factorial * (a + b) ^ b := by
  have hgen : ∀ j : ℕ, j ≤ b → (a + j).factorial ≤ a.factorial * (a + b) ^ j := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show a + (j + 1) = (a + j) + 1 by omega, Nat.factorial_succ, pow_succ, ← mul_assoc, mul_comm (a + j + 1)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact hgen b le_rfl

/-- Exact unordered equitable count `U_{k} := (equitableColorings n k).card / k!`:
Case 1 (`n / k ≤ n % k`): `((s₀ + 1) ^ s₀ / (k + 1) ^ (s₀ + 1)) * U_k ≤ U_{k+1}`. -/
lemma equitable_U_step_ge_s0 {n k : ℕ} (hk1 : 1 ≤ k) (hr : n / k ≤ n % k) :
    let s₀ := n / k
    ((s₀ + 1 : ℝ) ^ s₀ / ((k + 1 : ℕ) : ℝ) ^ (s₀ + 1))
        * (((equitableColorings n k).card : ℝ) / (k.factorial : ℝ))
      ≤ ((equitableColorings n (k + 1)).card : ℝ) / ((k + 1).factorial : ℝ) := by
  intro s₀
  set r := n % k
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have hdiv' : (k + 1) * s₀ + (r - s₀) = n := by
    have : (k + 1) * s₀ + (r - s₀) = k * s₀ + (s₀ + (r - s₀)) := by ring
    rw [this, Nat.add_sub_cancel' hr]; exact hdiv
  have hrem_lt : r - s₀ < k + 1 := lt_of_le_of_lt (Nat.sub_le r s₀) (Nat.lt_succ_of_lt hr_lt)
  have hq : n / (k + 1) = s₀ := by
    rw [← hdiv', Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt hrem_lt, add_zero]
  have hm : n % (k + 1) = r - s₀ := by
    rw [← hdiv', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hU_k := card_equitableColorings_mul_factorial (n := n) (k := k) hk1
  have hU_k1 := card_equitableColorings_mul_factorial (n := n) (k := k + 1) (by omega)
  rw [hq, hm] at hU_k1
  have hsub_eq : k + 1 - (r - s₀) = (k - r) + (s₀ + 1) := by
    have hr' : s₀ ≤ r := hr
    have hle1 : r - s₀ ≤ k + 1 := hrem_lt.le
    zify [hr', hr_lt.le, hle1]; ring
  rw [hsub_eq] at hU_k1
  -- Key `ℕ` inequality:
  -- `(s₀ + 1)^s₀ * D_{k+1} ≤ (k + 1)^(s₀ + 1) * D_k`, where `D_k = (k-r)! * r! * (s₀!)^{k-r} * ((s₀+1)!)^r`!
  have hD_ineq : (s₀ + 1) ^ s₀ * (((k - r) + (s₀ + 1)).factorial * (r - s₀).factorial
        * s₀.factorial ^ ((k - r) + (s₀ + 1)) * (s₀ + 1).factorial ^ (r - s₀))
      ≤ (k + 1) ^ (s₀ + 1) * ((k - r).factorial * r.factorial * s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r) := by
    have h1 : ((k - r) + (s₀ + 1)).factorial ≤ (k - r).factorial * (k + 1) ^ (s₀ + 1) :=
      le_trans (factorial_add_le_mul_pow (k - r) (s₀ + 1)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h2 : (r - s₀).factorial * s₀.factorial ≤ r.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hr
      have hc : 1 ≤ r.choose s₀ := Nat.choose_pos hr
      calc (r - s₀).factorial * s₀.factorial = 1 * (s₀.factorial * (r - s₀).factorial) := by ring
        _ ≤ r.choose s₀ * (s₀.factorial * (r - s₀).factorial) := Nat.mul_le_mul_right _ hc
        _ = r.factorial := by linarith
    have h3 : (s₀ + 1) ^ s₀ * s₀.factorial ^ s₀ = (s₀ + 1).factorial ^ s₀ := by
      rw [← mul_pow, Nat.factorial_succ]
    have h4 : s₀.factorial ^ ((k - r) + (s₀ + 1)) = s₀.factorial ^ (k - r) * s₀.factorial * s₀.factorial ^ s₀ := by
      rw [pow_add, pow_add, pow_one]; ring
    have h5 : (s₀ + 1).factorial ^ r = (s₀ + 1).factorial ^ (r - s₀) * (s₀ + 1).factorial ^ s₀ := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    rw [h4, h5]
    calc (s₀ + 1) ^ s₀ * (((k - r) + (s₀ + 1)).factorial * (r - s₀).factorial
            * (s₀.factorial ^ (k - r) * s₀.factorial * s₀.factorial ^ s₀) * (s₀ + 1).factorial ^ (r - s₀))
        = ((k - r) + (s₀ + 1)).factorial * ((r - s₀).factorial * s₀.factorial)
            * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ (r - s₀) * ((s₀ + 1) ^ s₀ * s₀.factorial ^ s₀)) := by ring
      _ = ((k - r) + (s₀ + 1)).factorial * ((r - s₀).factorial * s₀.factorial)
            * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ (r - s₀) * (s₀ + 1).factorial ^ s₀) := by rw [h3]
      _ ≤ ((k - r).factorial * (k + 1) ^ (s₀ + 1)) * r.factorial
            * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ (r - s₀) * (s₀ + 1).factorial ^ s₀) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
      _ = (k + 1) ^ (s₀ + 1) * ((k - r).factorial * r.factorial
            * s₀.factorial ^ (k - r) * ((s₀ + 1).factorial ^ (r - s₀) * (s₀ + 1).factorial ^ s₀)) := by ring
  -- Convert `hU_k`, `hU_k1`, `hD_ineq` to `ℝ`:
  set D_k : ℕ := (k - r).factorial * r.factorial * s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r
  set D_k1 : ℕ := ((k - r) + (s₀ + 1)).factorial * (r - s₀).factorial
      * s₀.factorial ^ ((k - r) + (s₀ + 1)) * (s₀ + 1).factorial ^ (r - s₀)
  have hDk_pos : (0 : ℝ) < (D_k : ℝ) := by dsimp only [D_k]; positivity
  have hDk1_pos : (0 : ℝ) < (D_k1 : ℝ) := by dsimp only [D_k1]; positivity
  have hUk_eq : ((equitableColorings n k).card : ℝ) / (k.factorial : ℝ) = (n.factorial : ℝ) / (D_k : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne') hDk_pos.ne']
    have hnat : (equitableColorings n k).card * D_k = k.factorial * n.factorial := by
      dsimp only [D_k, s₀, r]; rw [← hU_k]; ring
    have hR : ((equitableColorings n k).card : ℝ) * (D_k : ℝ) = (k.factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hUk1_eq : ((equitableColorings n (k + 1)).card : ℝ) / ((k + 1).factorial : ℝ) = (n.factorial : ℝ) / (D_k1 : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos (k + 1)).ne') hDk1_pos.ne']
    have hnat : (equitableColorings n (k + 1)).card * D_k1 = (k + 1).factorial * n.factorial := by
      dsimp only [D_k1]; rw [← hU_k1]; ring
    have hR : ((equitableColorings n (k + 1)).card : ℝ) * (D_k1 : ℝ) = ((k + 1).factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hUk_eq, hUk1_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hDk1_pos]
  have hDR : ((s₀ + 1 : ℝ) ^ s₀) * (D_k1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) ^ (s₀ + 1)) * (D_k : ℝ) := by exact_mod_cast hD_ineq
  have hmul := mul_le_mul_of_nonneg_right hDR (Nat.cast_nonneg n.factorial)
  linarith only [hmul,
    show (s₀ + 1 : ℝ) ^ s₀ * (n.factorial : ℝ) * (D_k1 : ℝ) = ((s₀ + 1 : ℝ) ^ s₀ * (D_k1 : ℝ)) * (n.factorial : ℝ) by ring,
    show (n.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (s₀ + 1) * (D_k : ℝ)) = (((k + 1 : ℕ) : ℝ) ^ (s₀ + 1) * (D_k : ℝ)) * (n.factorial : ℝ) by ring]

/-- Exact unordered equitable count `U_{k} := (equitableColorings n k).card / k!`:
Case 2 (`n % k < n / k ≤ k` and `1 ≤ n / k`): `((1 / s₀) * (s₀ / k) ^ (s₀ - 1)) * U_k ≤ U_{k+1}`. -/
lemma equitable_U_step_lt_s0 {n k : ℕ} (hk1 : 1 ≤ k) (hs0 : 1 ≤ n / k) (hs0_le : n / k ≤ k)
    (hr : n % k < n / k) :
    let s₀ := n / k
    ((1 / (s₀ : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1))
        * (((equitableColorings n k).card : ℝ) / (k.factorial : ℝ))
      ≤ ((equitableColorings n (k + 1)).card : ℝ) / ((k + 1).factorial : ℝ) := by
  intro s₀
  set r := n % k
  set t := s₀ - 1 - r
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have ht_le : t ≤ k := by dsimp only [t]; omega
  have hr_le : r ≤ s₀ - 1 := by omega
  have hdiv' : (k + 1) * (s₀ - 1) + (k - t) = n := by
    have hs0' : 1 ≤ s₀ := hs0
    zify [hs0', ht_le, hr_le] at hdiv ⊢
    dsimp only [t]; push_cast [Nat.cast_sub hs0', Nat.cast_sub hr_le]; linarith
  have hq : n / (k + 1) = s₀ - 1 := by
    rw [← hdiv', Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega : k - t < k + 1), add_zero]
  have hm : n % (k + 1) = k - t := by
    rw [← hdiv', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - t < k + 1)]
  have hU_k := card_equitableColorings_mul_factorial (n := n) (k := k) hk1
  have hU_k1 := card_equitableColorings_mul_factorial (n := n) (k := k + 1) (by omega)
  rw [hq, hm, Nat.sub_add_cancel hs0, show k + 1 - (k - t) = t + 1 by omega] at hU_k1
  set D_k : ℕ := (k - r).factorial * r.factorial * s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r
  set D_k1 : ℕ := (t + 1).factorial * (k - t).factorial * (s₀ - 1).factorial ^ (t + 1) * s₀.factorial ^ (k - t)
  -- First prove the sharper `ℕ` inequality: `s₀ ^ r * D_k1 ≤ s₀ * k ^ r * D_k`!
  -- Multiply both sides by `k.factorial * s₀ ^ (t + 1)`? Even cleaner, multiply by `s₀ ^ (s₀ - r)` directly!
  have hD_ineq : s₀ ^ r * D_k1 ≤ s₀ * k ^ r * D_k := by
    have ht_le_k : t ≤ k := by omega
    have h1 : (t + 1).factorial * (k - t).factorial ≤ s₀ * k.factorial := by
      have hc : 1 ≤ k.choose t := Nat.choose_pos ht_le_k
      have hch := Nat.choose_mul_factorial_mul_factorial ht_le_k
      have htf : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
      rw [htf, mul_assoc]
      calc (t + 1) * (t.factorial * (k - t).factorial)
          ≤ s₀ * (k.choose t * t.factorial * (k - t).factorial) :=
            Nat.mul_le_mul (by omega) (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hc)
        _ = s₀ * k.factorial := by rw [hch]
    have h2 : k.factorial ≤ (k - r).factorial * k ^ r := by
      have := factorial_add_le_mul_pow (k - r) r
      rwa [Nat.sub_add_cancel hr_lt.le] at this
    have h3 : s₀.factorial ≤ r.factorial * s₀ ^ (s₀ - r) := by
      have := factorial_add_le_mul_pow r (s₀ - r)
      rwa [Nat.add_sub_cancel' hr.le] at this
    have hfac_s0 : s₀.factorial = s₀ * (s₀ - 1).factorial := by
      have := Nat.factorial_succ (s₀ - 1); rwa [Nat.sub_add_cancel hs0] at this
    have h4 : (s₀ - 1).factorial ^ (t + 1) * s₀ ^ (t + 1) = s₀.factorial ^ (t + 1) := by
      rw [← mul_pow, mul_comm, ← hfac_s0]
    have h5 : s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r = s₀.factorial ^ k * (s₀ + 1) ^ r := by
      have hsucc : (s₀ + 1).factorial ^ r = (s₀ + 1) ^ r * s₀.factorial ^ r := by rw [Nat.factorial_succ, mul_pow]
      rw [hsucc, show s₀.factorial ^ (k - r) * ((s₀ + 1) ^ r * s₀.factorial ^ r)
          = (s₀.factorial ^ (k - r) * s₀.factorial ^ r) * (s₀ + 1) ^ r by ring,
        ← pow_add, Nat.sub_add_cancel hr_lt.le]
    have h6 : s₀.factorial ^ (t + 1) * s₀.factorial ^ (k - t) = s₀.factorial ^ k * s₀.factorial := by
      rw [← pow_add, show (t + 1) + (k - t) = k + 1 by omega, pow_succ]
    have hpow_sr : s₀ ^ r * s₀ ^ (s₀ - r) = s₀ ^ s₀ := by rw [← pow_add, Nat.add_sub_cancel' hr.le]
    have hpow_rt : s₀ ^ r * s₀ ^ (t + 1) = s₀ ^ s₀ := by rw [← pow_add, show r + (t + 1) = s₀ by omega]
    have hs0_pow_le : s₀ ^ r ≤ (s₀ + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ s₀) r
    -- Multiply desired inequality by `s₀ ^ (t + 1) > 0`:
    have hpos : 0 < s₀ ^ (t + 1) := pow_pos hs0 _
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    dsimp only [D_k, D_k1]
    rw [mul_assoc ((k - r).factorial * r.factorial), h5]
    calc s₀ ^ (t + 1) * (s₀ ^ r * ((t + 1).factorial * (k - t).factorial * (s₀ - 1).factorial ^ (t + 1) * s₀.factorial ^ (k - t)))
        = ((t + 1).factorial * (k - t).factorial) * s₀ ^ r
            * (((s₀ - 1).factorial ^ (t + 1) * s₀ ^ (t + 1)) * s₀.factorial ^ (k - t)) := by ring
      _ = ((t + 1).factorial * (k - t).factorial) * s₀ ^ r * (s₀.factorial ^ k * s₀.factorial) := by rw [h4, h6]
      _ ≤ (s₀ * k.factorial) * s₀ ^ r * (s₀.factorial ^ k * s₀.factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ ≤ (s₀ * ((k - r).factorial * k ^ r)) * s₀ ^ r * (s₀.factorial ^ k * (r.factorial * s₀ ^ (s₀ - r))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)) (Nat.mul_le_mul_left _ h3)
      _ = (s₀ ^ r * s₀ ^ (s₀ - r)) * (s₀ * k ^ r * ((k - r).factorial * r.factorial * s₀.factorial ^ k)) := by ring
      _ = s₀ ^ (t + 1) * (s₀ ^ r * (s₀ * k ^ r * ((k - r).factorial * r.factorial * s₀.factorial ^ k))) := by
          rw [hpow_sr, ← hpow_rt]; ring
      _ ≤ s₀ ^ (t + 1) * ((s₀ + 1) ^ r * (s₀ * k ^ r * ((k - r).factorial * r.factorial * s₀.factorial ^ k))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs0_pow_le)
      _ = s₀ ^ (t + 1) * (s₀ * k ^ r * ((k - r).factorial * r.factorial * (s₀.factorial ^ k * (s₀ + 1) ^ r))) := by ring
  have hDk_pos : (0 : ℝ) < (D_k : ℝ) := by dsimp only [D_k]; positivity
  have hDk1_pos : (0 : ℝ) < (D_k1 : ℝ) := by dsimp only [D_k1]; positivity
  have hUk_eq : ((equitableColorings n k).card : ℝ) / (k.factorial : ℝ) = (n.factorial : ℝ) / (D_k : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne') hDk_pos.ne']
    have hnat : (equitableColorings n k).card * D_k = k.factorial * n.factorial := by
      dsimp only [D_k, s₀, r]; rw [← hU_k]; ring
    have hR : ((equitableColorings n k).card : ℝ) * (D_k : ℝ) = (k.factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hUk1_eq : ((equitableColorings n (k + 1)).card : ℝ) / ((k + 1).factorial : ℝ) = (n.factorial : ℝ) / (D_k1 : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos (k + 1)).ne') hDk1_pos.ne']
    have hnat : (equitableColorings n (k + 1)).card * D_k1 = (k + 1).factorial * n.factorial := by
      dsimp only [D_k1]; rw [← hU_k1]; ring
    have hR : ((equitableColorings n (k + 1)).card : ℝ) * (D_k1 : ℝ) = ((k + 1).factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hs0_k_le1 : (s₀ : ℝ) / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hs0_le)
  have hpow_mono : ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1) ≤ ((s₀ : ℝ) / (k : ℝ)) ^ r :=
    pow_le_pow_of_le_one (by positivity) hs0_k_le1 (by omega)
  have hstep_r : (1 / (s₀ : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ r * ((n.factorial : ℝ) / (D_k : ℝ)) ≤ (n.factorial : ℝ) / (D_k1 : ℝ) := by
    have hDR : ((s₀ : ℝ) ^ r) * (D_k1 : ℝ) ≤ (s₀ : ℝ) * ((k : ℝ) ^ r) * (D_k : ℝ) := by exact_mod_cast hD_ineq
    have hmul := mul_le_mul_of_nonneg_right hDR (Nat.cast_nonneg n.factorial)
    rw [div_pow, div_mul_div_comm, one_mul, div_mul_div_comm, div_le_div_iff₀ (by positivity) hDk1_pos]
    linarith only [hmul,
      show (s₀ : ℝ) ^ r * (n.factorial : ℝ) * (D_k1 : ℝ) = ((s₀ : ℝ) ^ r * (D_k1 : ℝ)) * (n.factorial : ℝ) by ring,
      show (n.factorial : ℝ) * ((s₀ : ℝ) * (k : ℝ) ^ r * (D_k : ℝ)) = ((s₀ : ℝ) * (k : ℝ) ^ r * (D_k : ℝ)) * (n.factorial : ℝ) by ring]
  rw [hUk_eq, hUk1_eq]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_mono (by positivity)) (by positivity)) hstep_r

/-- Exact hypergeometric lower ratio for `F₁ ≤ F₀`:
`choose(N - F₀, M) * (1 - M / N) ^ (-((F₀ - F₁) : ℤ)) ≤ choose(N - F₁, M)` — equivalently
`choose(N - F₀, M) * Real.exp (q_M * (F₀ - F₁)) ≤ choose(N - F₁, M)`! -/
lemma choose_sub_ge_mul_exp_q {N M F₀ F₁ : ℕ} (hF : F₁ ≤ F₀) (hMN : M < N) (hFM : F₀ + M ≤ N) :
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
    (((N - F₀).choose M : ℕ) : ℝ) * Real.exp (q_M * ((F₀ - F₁ : ℕ) : ℝ))
      ≤ (((N - F₁).choose M : ℕ) : ℝ) := by
  intro q_M
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp_lt1 : (M : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
  have h1p_pos : 0 < 1 - (M : ℝ) / (N : ℝ) := by linarith
  by_cases hFeq : F₀ = F₁
  · subst hFeq; simp
  have hpow : (((N - F₀).choose M : ℕ) : ℝ) ≤ (((N - F₁).choose M : ℕ) : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ (F₀ - F₁) := by
    have hNF1_pos : 1 ≤ N - F₁ := by omega
    have hch1_pos : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ht := choose_sub_div_choose_le_pow (N := N - F₁) (m := M) (F := F₀ - F₁) (by omega) hNF1_pos
    rw [show N - F₁ - (F₀ - F₁) = N - F₀ by omega] at ht
    have hbase : 1 - (M : ℝ) / ((N - F₁ : ℕ) : ℝ) ≤ 1 - (M : ℝ) / (N : ℝ) := by
      have hpos : (0 : ℝ) < ((N - F₁ : ℕ) : ℝ) := by exact_mod_cast hNF1_pos
      have hle_den : ((N - F₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N F₁
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) M) hpos hle_den]
    have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((N - F₁ : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N - F₁ : ℕ) : ℝ) := by exact_mod_cast hNF1_pos
      rw [sub_nonneg, div_le_one hpos]; exact_mod_cast (show M ≤ N - F₁ by omega)
    have hle := le_trans ht (pow_le_pow_left₀ hbase_nn hbase (F₀ - F₁))
    have hmul := (div_le_iff₀ hch1_pos).mp hle
    linarith only [hmul]
  have hexp_eq : Real.exp (q_M * ((F₀ - F₁ : ℕ) : ℝ)) * (1 - (M : ℝ) / (N : ℝ)) ^ (F₀ - F₁) = 1 := by
    have h1 : (1 - (M : ℝ) / (N : ℝ)) ^ (F₀ - F₁) = Real.exp (-(q_M * ((F₀ - F₁ : ℕ) : ℝ))) := by
      dsimp only [q_M]
      conv_lhs => rw [← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
      congr 1; ring
    rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (q_M * ((F₀ - F₁ : ℕ) : ℝ))).le
  have hrhs : (((N - F₁).choose M : ℕ) : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ (F₀ - F₁) * Real.exp (q_M * ((F₀ - F₁ : ℕ) : ℝ))
      = (((N - F₁).choose M : ℕ) : ℝ) := by
    calc _ = (((N - F₁).choose M : ℕ) : ℝ) * (Real.exp (q_M * ((F₀ - F₁ : ℕ) : ℝ)) * (1 - (M : ℝ) / (N : ℝ)) ^ (F₀ - F₁)) := by ring
      _ = (((N - F₁).choose M : ℕ) : ℝ) := by rw [hexp_eq, mul_one]
  linarith only [hmul, hrhs]

/-- **LEMMA 6.1(2) (EXACT `p`-FREE ZERO-STIRLING `STEP_eq` FOR `k' ≥ √n`, i.e. `n / k' ≤ k'`):**
For EVERY `n ≥ 10`, `1 ≤ k' ≤ n` with `1 ≤ n / k' ≤ k'`, and `M < N = n.choose 2` with `F_{k'} + M ≤ N`:
writing `s₀ := n / k'`, `q_M := -Real.log (1 - M / N)`, and `ε_gap := max 0 (2 * log k' - q_M * (n / k'))`,
`Z_eq_gnm n M k' * Real.exp (s₀ * log s₀ - (1 / 2) * s₀ * ε_gap - 3 * log n) ≤ Z_eq_gnm n M (k' + 1)`! -/
theorem zero_stirling_step_eq_ge_sqrt {n M k' : ℕ}
    (hn : 10 ≤ n) (hk1 : 1 ≤ k') (hkn : k' ≤ n)
    (hs0_1 : 1 ≤ n / k') (hs0_le : n / k' ≤ k')
    (hMN : M < n.choose 2) (hFM : equitableMonoPairs n k' + M ≤ n.choose 2) :
    let s₀ := n / k'
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))
    let ε_gap : ℝ := max 0 (2 * Real.log (k' : ℝ) - q_M * ((n : ℝ) / (k' : ℝ)))
    Z_eq_gnm n M k' * Real.exp ((s₀ : ℝ) * Real.log (s₀ : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap - 3 * Real.log (n : ℝ))
      ≤ Z_eq_gnm n M (k' + 1) := by
  intro s₀ q_M ε_gap
  set N := n.choose 2
  set r := n % k'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk1
  have hs0_pos : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs0_1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN.le)
  have hqM_nn : 0 ≤ q_M := by
    have hp1 : (M : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
    dsimp only [q_M]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ (M : ℝ) / (N : ℝ) by positivity]
  have hq_lb : 2 * Real.log (k' : ℝ) - ε_gap ≤ q_M * ((n : ℝ) / (k' : ℝ)) := by
    dsimp only [ε_gap]; linarith [le_max_right (0 : ℝ) (2 * Real.log (k' : ℝ) - q_M * ((n : ℝ) / (k' : ℝ)))]
  have hε_nn : 0 ≤ ε_gap := le_max_left _ _
  have hnk_lt : (n : ℝ) / (k' : ℝ) ≤ (s₀ : ℝ) + 1 := by
    rw [div_le_iff₀ hk_pos]
    have hnat : n ≤ (s₀ + 1) * k' := by
      have h1 := Nat.div_add_mod n k'; have h2 := Nat.mod_lt n hk1; dsimp only [s₀]; nlinarith
    exact_mod_cast hnat
  have hq_s01 : 2 * Real.log (k' : ℝ) - ε_gap ≤ q_M * ((s₀ : ℝ) + 1) :=
    le_trans hq_lb (mul_le_mul_of_nonneg_left hnk_lt hqM_nn)
  rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
    gnmExp_equitableColoringCount hk1, gnmExp_equitableColoringCount (by omega)]
  have hrew_k : ((equitableColorings n k').card : ℝ) * (((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)
        / (k'.factorial : ℝ)
      = (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
          * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by ring
  have hrew_k1 : ((equitableColorings n (k' + 1)).card : ℝ) * (((N - equitableMonoPairs n (k' + 1)).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
        / ((k' + 1).factorial : ℝ)
      = (((equitableColorings n (k' + 1)).card : ℝ) / ((k' + 1).factorial : ℝ))
          * ((((N - equitableMonoPairs n (k' + 1)).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by ring
  dsimp only [N] at hrew_k hrew_k1
  rw [hrew_k, hrew_k1]
  have hlog_k1_le : Real.log ((k' + 1 : ℕ) : ℝ) ≤ Real.log (k' : ℝ) + 1 / (k' : ℝ) := by
    have h1 : Real.log (((k' + 1 : ℕ) : ℝ) / (k' : ℝ)) ≤ ((k' + 1 : ℕ) : ℝ) / (k' : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hk_pos.ne'] at h1
    have h2 : ((k' + 1 : ℕ) : ℝ) / (k' : ℝ) - 1 = 1 / (k' : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    linarith only [h1, h2]
  have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 2 ≤ (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2
      have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at this
  by_cases hr : s₀ ≤ r
  · -- Case 1: `s₀ ≤ r`!
    have hdrop := equitableMonoPairs_drop_ge_s0 hk1 hr
    have hU := equitable_U_step_ge_s0 hk1 hr
    have hch := choose_sub_ge_mul_exp_q (N := N) (M := M) (F₀ := equitableMonoPairs n k')
      (F₁ := equitableMonoPairs n (k' + 1)) (by omega) hMN hFM
    rw [show equitableMonoPairs n k' - equitableMonoPairs n (k' + 1) = (s₀ + 1).choose 2 from
      Nat.sub_eq_of_eq_add (by rw [add_comm]; exact hdrop.symm)] at hch
    have hch_div := div_le_div_of_nonneg_right hch hchN_pos.le
    rw [mul_div_right_comm] at hch_div
    have hmul := mul_le_mul hU hch_div (by positivity) (by positivity)
    refine le_trans ?_ hmul
    have hnn : 0 ≤ (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
        * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by positivity
    have hrew : (((s₀ + 1 : ℝ) ^ s₀ / ((k' + 1 : ℕ) : ℝ) ^ (s₀ + 1)) * (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ)))
          * (((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * Real.exp (q_M * (((s₀ + 1).choose 2 : ℕ) : ℝ)))
        = ((((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
            * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)))
          * (((s₀ + 1 : ℝ) ^ s₀ / ((k' + 1 : ℕ) : ℝ) ^ (s₀ + 1)) * Real.exp (q_M * (((s₀ + 1).choose 2 : ℕ) : ℝ))) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    have hlog_lhs : (s₀ : ℝ) * Real.log (s₀ : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap - 3 * Real.log (n : ℝ)
        ≤ Real.log (((s₀ + 1 : ℝ) ^ s₀ / ((k' + 1 : ℕ) : ℝ) ^ (s₀ + 1)) * Real.exp (q_M * (((s₀ + 1).choose 2 : ℕ) : ℝ))) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_exp]
      have hch2 : (((s₀ + 1).choose 2 : ℕ) : ℝ) = (s₀ : ℝ) * ((s₀ : ℝ) + 1) / 2 := by
        have hnat : 2 * (s₀ + 1).choose 2 = (s₀ + 1) * s₀ := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
          exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self s₀).two_dvd)
        have hR : 2 * (((s₀ + 1).choose 2 : ℕ) : ℝ) = ((s₀ + 1 : ℕ) : ℝ) * (s₀ : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      rw [hch2]
      have hq_term : (s₀ : ℝ) * Real.log (k' : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap
          ≤ q_M * ((s₀ : ℝ) * ((s₀ : ℝ) + 1) / 2) := by
        have hm := mul_le_mul_of_nonneg_left hq_s01 (show 0 ≤ (s₀ : ℝ) / 2 by positivity)
        linarith only [hm,
          show (s₀ : ℝ) / 2 * (2 * Real.log (k' : ℝ) - ε_gap) = (s₀ : ℝ) * Real.log (k' : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap by ring,
          show (s₀ : ℝ) / 2 * (q_M * ((s₀ : ℝ) + 1)) = q_M * ((s₀ : ℝ) * ((s₀ : ℝ) + 1) / 2) by ring]
      have hlog_s : (s₀ : ℝ) * Real.log (s₀ : ℝ) ≤ (s₀ : ℝ) * Real.log ((s₀ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hs0_pos (by linarith)) hs0_pos.le
      have hs0_k : (s₀ : ℝ) / (k' : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hs0_le)
      have hlog_k1n : Real.log ((k' + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
        have h1 : Real.log (k' : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
        have h2 : 1 / (k' : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hk1)
        linarith only [hlog_k1_le, h1, h2]
      have hsub_k1 : (((s₀ + 1 : ℕ) : ℝ)) * Real.log ((k' + 1 : ℕ) : ℝ)
          ≤ (s₀ : ℝ) * Real.log (k' : ℝ) + 1 + Real.log (n : ℝ) + 1 := by
        have hm := mul_le_mul_of_nonneg_left hlog_k1_le hs0_pos.le
        push_cast at hm hlog_k1n ⊢
        linarith only [hm, hs0_k, hlog_k1n, show (s₀ : ℝ) * (Real.log (k' : ℝ) + 1 / (k' : ℝ)) = (s₀ : ℝ) * Real.log (k' : ℝ) + (s₀ : ℝ) / (k' : ℝ) by ring]
      linarith only [hq_term, hlog_s, hsub_k1, hlogn_ge2]
    have := Real.exp_le_exp.mpr hlog_lhs
    rwa [Real.exp_log (by positivity)] at this
  · -- Case 2: `r < s₀ ≤ k'`!
    push Not at hr
    have hdrop := equitableMonoPairs_drop_lt_s0 hk1 hs0_1 hs0_le hr
    have hU := equitable_U_step_lt_s0 hk1 hs0_1 hs0_le hr
    have hch := choose_sub_ge_mul_exp_q (N := N) (M := M) (F₀ := equitableMonoPairs n k')
      (F₁ := equitableMonoPairs n (k' + 1)) (by omega) hMN hFM
    rw [show equitableMonoPairs n k' - equitableMonoPairs n (k' + 1) = s₀.choose 2 + r from
      Nat.sub_eq_of_eq_add (by dsimp only [s₀, r]; linarith [hdrop])] at hch
    have hch_div := div_le_div_of_nonneg_right hch hchN_pos.le
    rw [mul_div_right_comm] at hch_div
    have hmul := mul_le_mul hU hch_div (by positivity) (by positivity)
    refine le_trans ?_ hmul
    have hnn : 0 ≤ (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
        * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by positivity
    have hrew : ((1 / (s₀ : ℝ) * ((s₀ : ℝ) / (k' : ℝ)) ^ (s₀ - 1)) * (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ)))
          * (((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) * Real.exp (q_M * ((s₀.choose 2 + r : ℕ) : ℝ)))
        = ((((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
            * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)))
          * ((1 / (s₀ : ℝ) * ((s₀ : ℝ) / (k' : ℝ)) ^ (s₀ - 1)) * Real.exp (q_M * ((s₀.choose 2 + r : ℕ) : ℝ))) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    have hlog_lhs : (s₀ : ℝ) * Real.log (s₀ : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap - 3 * Real.log (n : ℝ)
        ≤ Real.log ((1 / (s₀ : ℝ) * ((s₀ : ℝ) / (k' : ℝ)) ^ (s₀ - 1)) * Real.exp (q_M * ((s₀.choose 2 + r : ℕ) : ℝ))) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),
        Real.log_div one_ne_zero hs0_pos.ne', Real.log_one, zero_sub,
        Real.log_pow, Real.log_div hs0_pos.ne' hk_pos.ne', Real.log_exp, Nat.cast_sub hs0_1, Nat.cast_one]
      have hch2 : ((s₀.choose 2 + r : ℕ) : ℝ) ≥ (s₀ : ℝ) * ((s₀ : ℝ) - 1) / 2 + (r : ℝ) := by
        have hnat : 2 * s₀.choose 2 = s₀ * (s₀ - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self s₀).two_dvd
        have hR : 2 * (s₀.choose 2 : ℝ) = (s₀ : ℝ) * ((s₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hs0_1] at hR; push_cast at hR ⊢; linarith
      -- Notice `s₀ * (s₀ - 1) / 2 + r ≥ ((s₀ - 1) / 2) * (n / k')`!
      -- Check: `(s₀ - 1) * (s₀ + r / k') = s₀ * (s₀ - 1) + r * (s₀ - 1) / k' ≤ s₀ * (s₀ - 1) + 2 * r` since `s₀ ≤ k'`!
      have hF_ge : ((s₀ : ℝ) - 1) / 2 * ((n : ℝ) / (k' : ℝ)) ≤ ((s₀.choose 2 + r : ℕ) : ℝ) := by
        have hnk : (n : ℝ) / (k' : ℝ) = (s₀ : ℝ) + (r : ℝ) / (k' : ℝ) := by
          have hdiv : (k' : ℝ) * (s₀ : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast (by have := Nat.div_add_mod n k'; omega)
          field_simp [hk_pos.ne']; linarith
        rw [hnk]
        have hrk : ((s₀ : ℝ) - 1) / 2 * ((r : ℝ) / (k' : ℝ)) ≤ (r : ℝ) := by
          have hs0k : ((s₀ : ℝ) - 1) / (k' : ℝ) ≤ 1 := by
            rw [div_le_one hk_pos]
            have hs0R : (s₀ : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hs0_le
            linarith
          have hm := mul_le_mul_of_nonneg_right hs0k (Nat.cast_nonneg r)
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith only [hm, hr_nn, show ((s₀ : ℝ) - 1) / 2 * ((r : ℝ) / (k' : ℝ)) = (((s₀ : ℝ) - 1) / (k' : ℝ) * (r : ℝ)) / 2 by ring]
        linarith only [hch2, hrk,
          show ((s₀ : ℝ) - 1) / 2 * ((s₀ : ℝ) + (r : ℝ) / (k' : ℝ)) = (s₀ : ℝ) * ((s₀ : ℝ) - 1) / 2 + ((s₀ : ℝ) - 1) / 2 * ((r : ℝ) / (k' : ℝ)) by ring]
      have hq_term : ((s₀ : ℝ) - 1) * Real.log (k' : ℝ) - (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap
          ≤ q_M * ((s₀.choose 2 + r : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hF_ge hqM_nn
        have hs0_ge1R : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs0_1
        have h2 := mul_le_mul_of_nonneg_left hq_lb (show 0 ≤ ((s₀ : ℝ) - 1) / 2 by linarith)
        have h3 : ((s₀ : ℝ) - 1) / 2 * ε_gap ≤ (1 / 2 : ℝ) * (s₀ : ℝ) * ε_gap := by nlinarith only [hε_nn]
        linarith only [h1, h2, h3,
          show ((s₀ : ℝ) - 1) / 2 * (2 * Real.log (k' : ℝ) - ε_gap) = ((s₀ : ℝ) - 1) * Real.log (k' : ℝ) - ((s₀ : ℝ) - 1) / 2 * ε_gap by ring,
          show ((s₀ : ℝ) - 1) / 2 * (q_M * ((n : ℝ) / (k' : ℝ))) = q_M * (((s₀ : ℝ) - 1) / 2 * ((n : ℝ) / (k' : ℝ))) by ring]
      have hlogs_le : Real.log (s₀ : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hs0_pos (by exact_mod_cast Nat.div_le_self n k')
      linarith only [hq_term, hlogs_le, hlogn_ge2]
    have := Real.exp_le_exp.mpr hlog_lhs
    rwa [Real.exp_log (by positivity)] at this

/-- Elementary factorial convexity bound for `a ≥ s'`:
`log (s'!) + (a - s') * log (s' + 1) ≤ log (a!)`. -/
lemma log_factorial_ge_linear {a s' : ℕ} (h : s' ≤ a) :
    Real.log (s'.factorial : ℝ) + ((a - s' : ℕ) : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ)
      ≤ Real.log (a.factorial : ℝ) := by
  have hnat : s'.factorial * (s' + 1) ^ (a - s') ≤ a.factorial := by
    have hgen : ∀ d : ℕ, s'.factorial * (s' + 1) ^ d ≤ (s' + d).factorial := fun d => by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ← mul_assoc, show s' + (d + 1) = (s' + d) + 1 by omega, Nat.factorial_succ, mul_comm (s' + d + 1)]
        exact Nat.mul_le_mul ih (Nat.add_le_add_right (Nat.le_add_right s' d) 1)
    simpa [Nat.add_sub_cancel' h] using hgen (a - s')
  have hR : (s'.factorial : ℝ) * ((s' + 1 : ℕ) : ℝ) ^ (a - s') ≤ (a.factorial : ℝ) := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hR
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog

/-- **LEMMA 6.1(3) (ZERO-STIRLING, ZERO-`log Γ` `STEP_eq` FOR `k' < √n`, i.e. `k' < n / k'`):**
Whenever `100 ≤ k'`, `k' < n / k'`, `20 * Real.log n ≤ n / (k' + 1)`, `M < N`, `F_{k'} + M ≤ N`, and
`q_M * (n / k') ≥ 2 * Real.log k' - 1`:
`Z_eq_gnm n M k' * Real.exp ((1 / 2) * (n / (k' + 1)) * Real.log k') ≤ Z_eq_gnm n M (k' + 1)`! -/
theorem zero_stirling_step_eq_lt_sqrt {n M k' : ℕ}
    (hn : 10000 ≤ n) (hk100 : 100 ≤ k') (hk_lt_s : k' < n / k')
    (hs'_log : 20 * Real.log (n : ℝ) ≤ (n / (k' + 1) : ℕ))
    (hMN : M < n.choose 2) (hFM : equitableMonoPairs n k' + M ≤ n.choose 2)
    (hqs_ge : 2 * Real.log (k' : ℝ) - 1 ≤ -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k' : ℝ))) :
    Z_eq_gnm n M k' * Real.exp ((1 / 2 : ℝ) * ((n / (k' + 1) : ℕ) : ℝ) * Real.log (k' : ℝ))
      ≤ Z_eq_gnm n M (k' + 1) := by
  set N := n.choose 2
  set q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
  set s₀ := n / k'
  set r := n % k'
  set s' := n / (k' + 1)
  set r' := n % (k' + 1)
  have hk1 : 1 ≤ k' := by omega
  have hr_lt : r < k' := Nat.mod_lt n hk1
  have hr'_lt : r' < k' + 1 := Nat.mod_lt n (by omega)
  have hkn : k' + 1 ≤ n := by
    have : k' * s₀ ≤ n := Nat.mul_div_le n k'
    nlinarith
  have hs'_ge_k : k' ≤ s' + 1 := by
    -- Since `k' + 1 ≤ s₀`, we have `k' * (k' + 1) ≤ k' * s₀ ≤ n`, hence `k' ≤ n / (k' + 1)`!
    have h1 : k' * (k' + 1) ≤ n := by
      have : k' * s₀ ≤ n := Nat.mul_div_le n k'
      nlinarith
    have h2 : k' ≤ s' := (Nat.le_div_iff_mul_le (by omega : 0 < k' + 1)).mpr h1
    omega
  have hs'_le_s0 : s' ≤ s₀ := Nat.div_le_div_left (Nat.le_succ k') (by omega)
  have hs'_pos : 1 ≤ s' := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk1
  have hs'_posR : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN.le)
  have hqM_nn : 0 ≤ q_M := by
    have hp1 : (M : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
    dsimp only [q_M]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ (M : ℝ) / (N : ℝ) by positivity]
  have hlogk_ge4 : (4 : ℝ) ≤ Real.log (k' : ℝ) := by
    have h1 : Real.exp 4 ≤ (k' : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2
      have hk100R : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk100
      linarith
    have := Real.log_le_log (Real.exp_pos 4) h1; rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- Step 1: Prove `U_{k'} ≤ U_{k' + 1}` using our 15-line convexity bound on `D(k') - D(k' + 1)`!
  have hU_le : ((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ)
      ≤ ((equitableColorings n (k' + 1)).card : ℝ) / ((k' + 1).factorial : ℝ) := by
    have hU_k := card_equitableColorings_mul_factorial (n := n) (k := k') hk1
    have hU_k1 := card_equitableColorings_mul_factorial (n := n) (k := k' + 1) (by omega)
    set D_k : ℕ := (k' - r).factorial * r.factorial * s₀.factorial ^ (k' - r) * (s₀ + 1).factorial ^ r
    set D_k1 : ℕ := (k' + 1 - r').factorial * r'.factorial * s'.factorial ^ (k' + 1 - r') * (s' + 1).factorial ^ r'
    have hDk_pos : (0 : ℝ) < (D_k : ℝ) := by dsimp only [D_k]; positivity
    have hDk1_pos : (0 : ℝ) < (D_k1 : ℝ) := by dsimp only [D_k1]; positivity
    have hUk_eq : ((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ) = (n.factorial : ℝ) / (D_k : ℝ) := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos k').ne') hDk_pos.ne']
      have hnat : (equitableColorings n k').card * D_k = k'.factorial * n.factorial := by
        dsimp only [D_k, s₀, r]; rw [← hU_k]; ring
      have hR : ((equitableColorings n k').card : ℝ) * (D_k : ℝ) = (k'.factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
      linarith
    have hUk1_eq : ((equitableColorings n (k' + 1)).card : ℝ) / ((k' + 1).factorial : ℝ) = (n.factorial : ℝ) / (D_k1 : ℝ) := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos (k' + 1)).ne') hDk1_pos.ne']
      have hnat : (equitableColorings n (k' + 1)).card * D_k1 = (k' + 1).factorial * n.factorial := by
        dsimp only [D_k1, s', r']; rw [← hU_k1]; ring
      have hR : ((equitableColorings n (k' + 1)).card : ℝ) * (D_k1 : ℝ) = ((k' + 1).factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hUk_eq, hUk1_eq]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDk1_pos ?_
    suffices hlogD : Real.log (D_k1 : ℝ) ≤ Real.log (D_k : ℝ) by
      have := Real.exp_le_exp.mpr hlogD
      rwa [Real.exp_log hDk1_pos, Real.exp_log hDk_pos] at this
    -- Rewrite `log D_k` and `log D_k1`:
    have hlog_Dk : Real.log (D_k : ℝ) = Real.log (((k' - r).factorial * r.factorial : ℕ) : ℝ)
        + ((k' - r : ℕ) : ℝ) * Real.log (s₀.factorial : ℝ) + (r : ℝ) * Real.log ((s₀ + 1).factorial : ℝ) := by
      dsimp only [D_k]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
    have hlog_Dk1 : Real.log (D_k1 : ℝ) = Real.log (((k' + 1 - r').factorial * r'.factorial : ℕ) : ℝ)
        + ((k' + 1 - r' : ℕ) : ℝ) * Real.log (s'.factorial : ℝ) + (r' : ℝ) * Real.log ((s' + 1).factorial : ℝ) := by
      dsimp only [D_k1]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
    -- Compare the inner class-factorial sums:
    have hinner : ((k' + 1 - r' : ℕ) : ℝ) * Real.log (s'.factorial : ℝ) + (r' : ℝ) * Real.log ((s' + 1).factorial : ℝ)
          + ((s' : ℝ) - Real.log (Real.exp 1 * (s' : ℝ)))
        ≤ ((k' - r : ℕ) : ℝ) * Real.log (s₀.factorial : ℝ) + (r : ℝ) * Real.log ((s₀ + 1).factorial : ℝ) := by
      have hA := log_factorial_ge_linear hs'_le_s0
      have hB := log_factorial_ge_linear (show s' ≤ s₀ + 1 by omega)
      have hmulA := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (k' - r))
      have hmulB := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg r)
      have hsum_k : ((k' - r : ℕ) : ℝ) + (r : ℝ) = (k' : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_lt.le
      have hsum_rem : ((k' - r : ℕ) : ℝ) * ((s₀ - s' : ℕ) : ℝ) + (r : ℝ) * ((s₀ + 1 - s' : ℕ) : ℝ)
          = (s' : ℝ) + (r' : ℝ) := by
        have hdiv1 : k' * s₀ + r = n := by have := Nat.div_add_mod n k'; omega
        have hdiv2 : (k' + 1) * s' + r' = n := by have := Nat.div_add_mod n (k' + 1); omega
        have hnat : (k' - r) * (s₀ - s') + r * (s₀ + 1 - s') = s' + r' := by
          zify [hr_lt.le, hs'_le_s0, show s' ≤ s₀ + 1 by omega] at hdiv1 hdiv2 ⊢; linarith
        exact_mod_cast hnat
      have hfac_succ : Real.log ((s' + 1).factorial : ℝ) = Real.log (s'.factorial : ℝ) + Real.log ((s' + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
      have hsum_k1 : ((k' + 1 - r' : ℕ) : ℝ) + (r' : ℝ) = (k' : ℝ) + 1 := by
        have : k' + 1 - r' + r' = k' + 1 := Nat.sub_add_cancel hr'_lt.le
        exact_mod_cast this
      -- And `log (s'!) ≤ s' * log (s' + 1) - s' + log (e * s')` from `factorial_le_e_mul_pow_div_e`!
      have hst : Real.log (s'.factorial : ℝ) ≤ (s' : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ) - (s' : ℝ) + Real.log (Real.exp 1 * (s' : ℝ)) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos s')) (factorial_le_e_mul_pow_div_e hs'_pos)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div hs'_posR.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        have h2 : (s' : ℝ) * Real.log (s' : ℝ) ≤ (s' : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hs'_posR (by push_cast; linarith)) hs'_posR.le
        linarith only [h1, h2]
      have hlhs_eq : ((k' + 1 - r' : ℕ) : ℝ) * Real.log (s'.factorial : ℝ) + (r' : ℝ) * Real.log ((s' + 1).factorial : ℝ)
          = ((k' : ℝ) + 1) * Real.log (s'.factorial : ℝ) + (r' : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ) := by
        rw [hfac_succ, mul_add, ← add_assoc, ← add_mul, hsum_k1]
      have hrhs_ge : (k' : ℝ) * Real.log (s'.factorial : ℝ) + ((s' : ℝ) + (r' : ℝ)) * Real.log ((s' + 1 : ℕ) : ℝ)
          ≤ ((k' - r : ℕ) : ℝ) * Real.log (s₀.factorial : ℝ) + (r : ℝ) * Real.log ((s₀ + 1).factorial : ℝ) := by
        have hadd := add_le_add hmulA hmulB
        rw [mul_add, mul_add] at hadd
        have hrew : ((k' - r : ℕ) : ℝ) * Real.log (s'.factorial : ℝ)
              + ((k' - r : ℕ) : ℝ) * (((s₀ - s' : ℕ) : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ))
              + ((r : ℝ) * Real.log (s'.factorial : ℝ)
              + (r : ℝ) * (((s₀ + 1 - s' : ℕ) : ℝ) * Real.log ((s' + 1 : ℕ) : ℝ)))
            = (k' : ℝ) * Real.log (s'.factorial : ℝ) + ((s' : ℝ) + (r' : ℝ)) * Real.log ((s' + 1 : ℕ) : ℝ) := by
          rw [← hsum_k, ← hsum_rem]; ring
        linarith only [hadd, hrew]
      rw [hlhs_eq]; linarith only [hrhs_ge, hst]
    -- Compare the outer factorials `log ((k'+1-r')! * r'!) - log ((k'-r)! * r!)`:
    -- Notice `(k'+1-r')! * r'! ≤ (k'+1)! = (k'+1) * k'!` and `k'! = (k'.choose r) * (k'-r)! * r! ≤ 2^{k'} * (k'-r)! * r!`!
    have houter : Real.log (((k' + 1 - r').factorial * r'.factorial : ℕ) : ℝ)
          - Real.log (((k' - r).factorial * r.factorial : ℕ) : ℝ)
        ≤ Real.log ((k' + 1 : ℕ) : ℝ) + (k' : ℝ) * Real.log 2 := by
      have h1 : (k' + 1 - r').factorial * r'.factorial ≤ (k' + 1).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial hr'_lt.le
        have hc : 1 ≤ (k' + 1).choose r' := Nat.choose_pos hr'_lt.le
        calc (k' + 1 - r').factorial * r'.factorial = 1 * (r'.factorial * (k' + 1 - r').factorial) := by ring
          _ ≤ (k' + 1).choose r' * (r'.factorial * (k' + 1 - r').factorial) := Nat.mul_le_mul_right _ hc
          _ = (k' + 1).factorial := by linarith
      have h2 : k'.factorial ≤ 2 ^ k' * ((k' - r).factorial * r.factorial) := by
        have hch := Nat.choose_mul_factorial_mul_factorial hr_lt.le
        have hc : k'.choose r ≤ 2 ^ k' := Nat.choose_le_two_pow k' r
        calc k'.factorial = k'.choose r * (r.factorial * (k' - r).factorial) := by linarith
          _ ≤ 2 ^ k' * (r.factorial * (k' - r).factorial) := Nat.mul_le_mul_right _ hc
          _ = 2 ^ k' * ((k' - r).factorial * r.factorial) := by ring
      have h3 : (k' + 1 - r').factorial * r'.factorial ≤ (k' + 1) * 2 ^ k' * ((k' - r).factorial * r.factorial) := by
        calc (k' + 1 - r').factorial * r'.factorial ≤ (k' + 1).factorial := h1
          _ = (k' + 1) * k'.factorial := Nat.factorial_succ k'
          _ ≤ (k' + 1) * (2 ^ k' * ((k' - r).factorial * r.factorial)) := Nat.mul_le_mul_left _ h2
          _ = (k' + 1) * 2 ^ k' * ((k' - r).factorial * r.factorial) := by ring
      have hR : (((k' + 1 - r').factorial * r'.factorial : ℕ) : ℝ)
          ≤ ((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k' * (((k' - r).factorial * r.factorial : ℕ) : ℝ) := by exact_mod_cast h3
      have hlog := Real.log_le_log (by positivity) hR
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      linarith
    -- Check `(s' : ℝ) - Real.log (e * s') ≥ Real.log (k' + 1) + k' * Real.log 2`!
    have hmargin : Real.log ((k' + 1 : ℕ) : ℝ) + (k' : ℝ) * Real.log 2 + Real.log (Real.exp 1 * (s' : ℝ)) ≤ (s' : ℝ) := by
      have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hlog_es' : Real.log (Real.exp 1 * (s' : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hs'_posR.ne', Real.log_exp]
        linarith [Real.log_le_log hs'_posR (by exact_mod_cast Nat.div_le_self n (k' + 1) : (s' : ℝ) ≤ (n : ℝ))]
      have hlog_k1 : Real.log ((k' + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hkn)
      have hk_le_s' : (k' : ℝ) ≤ (s' : ℝ) + 1 := by exact_mod_cast hs'_ge_k
      have hs'_ge100 : (100 : ℝ) ≤ (s' : ℝ) := by
        have : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk100
        have : (9 : ℝ) ≤ Real.log (n : ℝ) := by
          have h1 : Real.exp 9 ≤ (n : ℝ) := by
            have he28 : Real.exp 1 ≤ 2.75 := by linarith [Real.exp_one_lt_d9]
            have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he28 9
            rw [← Real.exp_natCast_mul] at h2; norm_num at h2
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have := Real.log_le_log (Real.exp_pos 9) h1; rwa [Real.log_exp] at this
        linarith only [hs'_log, this]
      have h2logn : 2 * Real.log (n : ℝ) + 1 ≤ (15 / 100 : ℝ) * (s' : ℝ) := by linarith only [hs'_log, hs'_ge100, hlogn_pos]
      nlinarith only [hlog2, hlog_es', hlog_k1, hk_le_s', hs'_ge100, h2logn]
    linarith only [hlog_Dk, hlog_Dk1, hinner, houter, hmargin]
  -- Step 2: Lower bound `F_{k'} - F_{k'+1}` via `equitableMonoPairs_sq_identity`:
  have hF_drop : (1 / 2 : ℝ) * ((s' : ℝ) * ((n : ℝ) / (k' : ℝ))) - (k' : ℝ) ≤ (equitableMonoPairs n k' : ℝ) - (equitableMonoPairs n (k' + 1) : ℝ) := by
    have hsq1 := equitableMonoPairs_sq_identity (n := n) hk1
    have hsq2 := equitableMonoPairs_sq_identity (n := n) (k := k' + 1) (by omega)
    have h1 : (n : ℝ) ^ 2 / (k' : ℝ) - (n : ℝ) ≤ 2 * (equitableMonoPairs n k' : ℝ) := by
      have hnat : n ^ 2 ≤ k' * (2 * equitableMonoPairs n k' + n) := by omega
      have hR : (n : ℝ) ^ 2 ≤ (k' : ℝ) * (2 * (equitableMonoPairs n k' : ℝ) + (n : ℝ)) := by exact_mod_cast hnat
      have hdiv := (div_le_iff₀ hk_pos).mpr (by linarith only [hR] : (n : ℝ) ^ 2 ≤ (2 * (equitableMonoPairs n k' : ℝ) + (n : ℝ)) * (k' : ℝ))
      linarith
    have h2 : 2 * (equitableMonoPairs n (k' + 1) : ℝ) ≤ (n : ℝ) ^ 2 / ((k' + 1 : ℕ) : ℝ) - (n : ℝ) + ((k' + 1 : ℕ) : ℝ) := by
      have hrem : r' * (k' + 1 - r') ≤ (k' + 1) * (k' + 1) := Nat.mul_le_mul hr'_lt.le (Nat.sub_le _ _)
      have hnat : (k' + 1) * (2 * equitableMonoPairs n (k' + 1) + n) ≤ n ^ 2 + (k' + 1) * (k' + 1) := by
        dsimp only [r'] at hrem; linarith [hsq2, hrem]
      have hR : ((k' + 1 : ℕ) : ℝ) * (2 * (equitableMonoPairs n (k' + 1) : ℝ) + (n : ℝ))
          ≤ (n : ℝ) ^ 2 + ((k' + 1 : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ))).mpr
        (by linarith only [hR] : (2 * (equitableMonoPairs n (k' + 1) : ℝ) + (n : ℝ)) * ((k' + 1 : ℕ) : ℝ)
          ≤ (n : ℝ) ^ 2 + ((k' + 1 : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ))
      have hrew : ((n : ℝ) ^ 2 + ((k' + 1 : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ)) / ((k' + 1 : ℕ) : ℝ)
          = (n : ℝ) ^ 2 / ((k' + 1 : ℕ) : ℝ) + ((k' + 1 : ℕ) : ℝ) := by field_simp [show ((k' + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      linarith only [hdiv, hrew]
    have hdiff : (n : ℝ) ^ 2 / (k' : ℝ) - (n : ℝ) ^ 2 / ((k' + 1 : ℕ) : ℝ)
        = ((n : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ((n : ℝ) / (k' : ℝ)) := by
      push_cast; field_simp [hk_pos.ne', show (k' : ℝ) + 1 ≠ 0 by positivity]; ring
    have hs'_le_div : (s' : ℝ) ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (k' + 1)
    have hmul := mul_le_mul_of_nonneg_right hs'_le_div (by positivity : 0 ≤ (n : ℝ) / (k' : ℝ))
    have hk1_le : ((k' + 1 : ℕ) : ℝ) ≤ 2 * (k' : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (k' : ℝ) by exact_mod_cast hk1]
    linarith only [h1, h2, hdiff, hmul, hk1_le]
  have hF_le : equitableMonoPairs n (k' + 1) ≤ equitableMonoPairs n k' := by
    have h1 : (k' : ℝ) ≤ (1 / 2 : ℝ) * ((s' : ℝ) * ((n : ℝ) / (k' : ℝ))) := by
      have ha : (k' : ℝ) ≤ (s' : ℝ) + 1 := by exact_mod_cast hs'_ge_k
      have hk100R : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk100
      have hs'10 : (10 : ℝ) ≤ (s' : ℝ) := by linarith
      have hb : (10 : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
        have h1' : (s' : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs'_le_s0
        have h2' : (s₀ : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k'
        linarith
      nlinarith only [ha, hb, hs'10]
    have h2 : (equitableMonoPairs n (k' + 1) : ℝ) ≤ (equitableMonoPairs n k' : ℝ) := by linarith only [hF_drop, h1]
    exact_mod_cast h2
  -- Step 3: Combine `hU_le` and `choose_sub_ge_mul_exp_q`!
  have hch := choose_sub_ge_mul_exp_q (N := N) (M := M) (F₀ := equitableMonoPairs n k')
    (F₁ := equitableMonoPairs n (k' + 1)) hF_le hMN hFM
  have hch_div := div_le_div_of_nonneg_right hch hchN_pos.le
  rw [mul_div_right_comm] at hch_div
  rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
    gnmExp_equitableColoringCount hk1, gnmExp_equitableColoringCount (by omega)]
  have hrew_k : ((equitableColorings n k').card : ℝ) * (((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)
        / (k'.factorial : ℝ)
      = (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ))
          * ((((N - equitableMonoPairs n k').choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by ring
  have hrew_k1 : ((equitableColorings n (k' + 1)).card : ℝ) * (((N - equitableMonoPairs n (k' + 1)).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
        / ((k' + 1).factorial : ℝ)
      = (((equitableColorings n (k' + 1)).card : ℝ) / ((k' + 1).factorial : ℝ))
          * ((((N - equitableMonoPairs n (k' + 1)).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by ring
  dsimp only [N] at hrew_k hrew_k1
  rw [hrew_k, hrew_k1]
  have hmul := mul_le_mul hU_le hch_div (by positivity) (by positivity)
  refine le_trans ?_ hmul
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
  rw [Nat.cast_sub hF_le]
  have h1 := mul_le_mul_of_nonneg_left hF_drop hqM_nn
  -- Note `q_M * ((1/2) * s' * (n/k') - k') = (1/2) * s' * (q_M * (n/k')) - q_M * k'`:
  -- Since `k' ≤ (n/k')` and `s' ≥ 99`, `k' ≤ (1/90) * s' * (n/k')`, so `(1/2) * s' * (n/k') - k' ≥ (4/9) * s' * (n/k')`!
  -- Wait: `(4/9) * (2 log k' - 1) ≥ (4/9) * (7/4 log k') = (7/9) log k' ≥ (1/2) log k'`!!
  have hk_small : (k' : ℝ) ≤ (1 / 20 : ℝ) * ((s' : ℝ) * ((n : ℝ) / (k' : ℝ))) := by
    have hnk_ge_k : (k' : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
      have : (s₀ : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k'
      have : (k' : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hk_lt_s.le
      linarith
    have hs'_ge20 : (20 : ℝ) ≤ (s' : ℝ) := by
      have : (k' : ℝ) ≤ (s' : ℝ) + 1 := by exact_mod_cast hs'_ge_k
      have : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk100
      linarith
    nlinarith only [hnk_ge_k, hs'_ge20, hk_pos]
  have hF_ge2 : (4 / 10 : ℝ) * ((s' : ℝ) * ((n : ℝ) / (k' : ℝ))) ≤ (equitableMonoPairs n k' : ℝ) - (equitableMonoPairs n (k' + 1) : ℝ) := by
    linarith only [hF_drop, hk_small]
  have h2 := mul_le_mul_of_nonneg_left hF_ge2 hqM_nn
  have h3 := mul_le_mul_of_nonneg_left hqs_ge (show 0 ≤ (4 / 10 : ℝ) * (s' : ℝ) by positivity)
  have h4 : (1 / 2 : ℝ) * (s' : ℝ) * Real.log (k' : ℝ) ≤ (4 / 10 : ℝ) * (s' : ℝ) * (2 * Real.log (k' : ℝ) - 1) := by
    nlinarith only [hlogk_ge4, hs'_posR]
  linarith only [h2, h3, h4,
    show q_M * ((4 / 10 : ℝ) * ((s' : ℝ) * ((n : ℝ) / (k' : ℝ)))) = (4 / 10 : ℝ) * (s' : ℝ) * (q_M * ((n : ℝ) / (k' : ℝ))) by ring]

/-- **VERY-SMALL-`k'` EXPONENTIAL DECAY (`Z_eq_gnm_small_k_le`):**
Whenever `1 ≤ k' ≤ n`, `M < N`, and `q_M * ((n / k') - 1) ≥ 4 * log n`:
`Z_eq_gnm n M k' ≤ Real.exp (-(n : ℝ) * Real.log (n : ℝ))`! -/
lemma Z_eq_gnm_small_k_le {n M k' : ℕ}
    (hn : 10 ≤ n) (hk1 : 1 ≤ k') (hkn : k' ≤ n) (hMN : M < n.choose 2)
    (hbig : 4 * Real.log (n : ℝ) ≤ -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k' : ℝ) - 1)) :
    Z_eq_gnm n M k' ≤ Real.exp (-(n : ℝ) * Real.log (n : ℝ)) := by
  set N := n.choose 2
  set F_eq := equitableMonoPairs n k'
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp1 : p_M < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
  have h1p_pos : 0 < 1 - p_M := by linarith
  have hqM_nn : 0 ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_M by positivity]
  rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
  have hcard_le : ((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ) ≤ (k' : ℝ) ^ n := by
    have h1 : (equitableColorings n k').card ≤ k' ^ n := by
      calc (equitableColorings n k').card ≤ Fintype.card (Fin n → Fin k') := Finset.card_le_univ _
        _ = k' ^ n := by simp
    have h2 : ((equitableColorings n k').card : ℝ) ≤ (k' : ℝ) ^ n := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (k'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k'
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h2, h3, pow_nonneg hk_pos.le n])
  have hprob_le : (((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ) ≤ Real.exp (-q_M * (F_eq : ℝ)) := by
    by_cases hM0 : M = 0
    · subst hM0; simp [q_M, p_M]
    by_cases hFM : F_eq + M ≤ N
    · have ht := choose_sub_div_choose_le_pow (N := N) (m := M) (F := F_eq) hMN.le (by omega)
      refine le_trans ht (le_of_eq ?_)
      dsimp only [q_M, p_M]
      conv_lhs => rw [← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
      congr 1; ring
    · have h0 : (N - F_eq).choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  have hFeq_ge : (n : ℝ) * ((n : ℝ) / (k' : ℝ) - 1) / 2 ≤ (F_eq : ℝ) := by
    have hsq := equitableMonoPairs_sq_identity (n := n) hk1
    have hnat : n ^ 2 ≤ k' * (2 * F_eq + n) := by dsimp only [F_eq]; linarith [hsq, Nat.zero_le ((n % k') * (k' - n % k'))]
    have hR : (n : ℝ) ^ 2 ≤ (k' : ℝ) * (2 * (F_eq : ℝ) + (n : ℝ)) := by exact_mod_cast hnat
    have hdiv := (div_le_iff₀ hk_pos).mpr (by linarith only [hR] : (n : ℝ) ^ 2 ≤ (2 * (F_eq : ℝ) + (n : ℝ)) * (k' : ℝ))
    have hrew : (n : ℝ) * ((n : ℝ) / (k' : ℝ) - 1) = (n : ℝ) ^ 2 / (k' : ℝ) - (n : ℝ) := by ring
    linarith only [hdiv, hrew]
  have hrew : ((equitableColorings n k').card : ℝ) * (((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ) / (k'.factorial : ℝ)
      = (((equitableColorings n k').card : ℝ) / (k'.factorial : ℝ)) * ((((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ)) := by ring
  dsimp only [N, F_eq] at hrew
  rw [hrew]
  have h1 := mul_le_mul hcard_le hprob_le (by positivity) (by positivity)
  have hkn_pow : (k' : ℝ) ^ n ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    have hle : (k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    calc (k' : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ hk_pos.le hle n
      _ = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
          conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_natCast_mul]
  refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hkn_pow (Real.exp_pos _).le) ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h2 := mul_le_mul_of_nonneg_left hFeq_ge hqM_nn
  have h3 := mul_le_mul_of_nonneg_left hbig (show 0 ≤ (n : ℝ) / 2 by positivity)
  linarith only [h2, h3,
    show q_M * ((n : ℝ) * ((n : ℝ) / (k' : ℝ) - 1) / 2) = (n : ℝ) / 2 * (q_M * ((n : ℝ) / (k' : ℝ) - 1)) by ring]

/-- **GEOMETRIC UNION BOUND FOR `Z_eq_gnm` OVER ALL `1 ≤ k' < K_eq` (ZERO MONOTONICITY NEEDED!):**
If every `k' ∈ [k_mid, K_eq - 1]` satisfies the geometric step `Z_eq(k') * Real.exp 10 ≤ Z_eq(k' + 1)`,
every `k' ∈ [1, k_mid)` satisfies `Z_eq(k') ≤ Real.exp (-(n : ℝ) * Real.log (n : ℝ))`,
and `Z_eq(K_eq - 1) < η` with `n * Real.exp (-n * log n) ≤ (1 / 2) * η`, then
`∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 * η`! -/
lemma sum_Z_eq_gnm_lt_K_eq_le {n M K_eq k_mid : ℕ} {η : ℝ}
    (hK_le_n : K_eq ≤ n) (hkmid_1 : 1 ≤ k_mid) (hkmid_le : k_mid ≤ K_eq) (hη_pos : 0 < η)
    (hsmall : ∀ k' : ℕ, 1 ≤ k' → k' < k_mid → Z_eq_gnm n M k' ≤ Real.exp (-(n : ℝ) * Real.log (n : ℝ)))
    (hstep : ∀ k' : ℕ, k_mid ≤ k' → k' + 1 < K_eq → Z_eq_gnm n M k' * Real.exp 10 ≤ Z_eq_gnm n M (k' + 1))
    (htop : 1 ≤ K_eq → Z_eq_gnm n M (K_eq - 1) ≤ η)
    (hsmall_tot : (n : ℝ) * Real.exp (-(n : ℝ) * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * η) :
    ∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 * η := by
  -- Split `[1, K_eq)` into `[1, k_mid)` and `[k_mid, K_eq)`:
  have hsplit : Finset.Ico 1 K_eq = Finset.Ico 1 k_mid ∪ Finset.Ico k_mid K_eq :=
    (Finset.Ico_union_Ico_eq_Ico hkmid_1 hkmid_le).symm
  have hdisj : Disjoint (Finset.Ico 1 k_mid) (Finset.Ico k_mid K_eq) :=
    Finset.Ico_disjoint_Ico_consecutive 1 k_mid K_eq
  rw [hsplit, Finset.sum_union hdisj]
  -- Part A: `[1, k_mid)`:
  have hA : ∑ k' ∈ Finset.Ico 1 k_mid, Z_eq_gnm n M k' ≤ (1 / 2 : ℝ) * η := by
    calc ∑ k' ∈ Finset.Ico 1 k_mid, Z_eq_gnm n M k'
        ≤ ∑ _k' ∈ Finset.Ico 1 k_mid, Real.exp (-(n : ℝ) * Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun k' hk' => hsmall k' (Finset.mem_Ico.mp hk').1 (Finset.mem_Ico.mp hk').2
      _ = ((k_mid - 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * Real.log (n : ℝ)) := by simp [Nat.card_Ico]
      _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show k_mid - 1 ≤ n by omega)) (Real.exp_pos _).le
      _ ≤ (1 / 2 : ℝ) * η := hsmall_tot
  -- Part B: `[k_mid, K_eq)` by backward geometric decay from `K_eq - 1`:
  have hB : ∑ k' ∈ Finset.Ico k_mid K_eq, Z_eq_gnm n M k' ≤ (3 / 2 : ℝ) * η := by
    by_cases hempty : k_mid = K_eq
    · rw [hempty, Finset.Ico_self, Finset.sum_empty]; linarith only [hη_pos]
    · have hK1 : 1 ≤ K_eq := by omega
      have hgeom : ∀ d : ℕ, d ≤ K_eq - 1 - k_mid →
          Z_eq_gnm n M (K_eq - 1 - d) ≤ Real.exp (-10 * (d : ℝ)) * Z_eq_gnm n M (K_eq - 1) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hst := hstep (K_eq - 1 - (d + 1)) (by omega) (by omega)
          rw [show K_eq - 1 - (d + 1) + 1 = K_eq - 1 - d by omega] at hst
          have h1 := le_trans hst (ih (by omega))
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-10)).le
          have hlhs : Z_eq_gnm n M (K_eq - 1 - (d + 1)) * Real.exp 10 * Real.exp (-10)
              = Z_eq_gnm n M (K_eq - 1 - (d + 1)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          have hrhs : Real.exp (-10 * (d : ℝ)) * Z_eq_gnm n M (K_eq - 1) * Real.exp (-10)
              = Real.exp (-10 * ((d + 1 : ℕ) : ℝ)) * Z_eq_gnm n M (K_eq - 1) := by
            push_cast; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
          linarith only [h2, hlhs, hrhs]
      have hsum_eq : ∑ k' ∈ Finset.Ico k_mid K_eq, Z_eq_gnm n M k'
          = ∑ d ∈ Finset.range (K_eq - k_mid), Z_eq_gnm n M (K_eq - 1 - d) := by
        refine Finset.sum_bij (fun k' _ => K_eq - 1 - k') ?_ ?_ ?_ ?_
        · intro k' hk'; rw [Finset.mem_Ico] at hk'; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro d hd; rw [Finset.mem_range] at hd
          exact ⟨K_eq - 1 - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k' hk'; rw [Finset.mem_Ico] at hk'; congr 1; omega
      rw [hsum_eq]
      have h1 : ∑ d ∈ Finset.range (K_eq - k_mid), Z_eq_gnm n M (K_eq - 1 - d)
          ≤ ∑ d ∈ Finset.range (K_eq - k_mid), (Real.exp (-10)) ^ d * η := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_range] at hd
        have hg := hgeom d (by omega)
        have hexp : Real.exp (-10 * (d : ℝ)) = (Real.exp (-10)) ^ d := by
          rw [← Real.exp_natCast_mul, mul_comm]
        rw [hexp] at hg
        exact le_trans hg (mul_le_mul_of_nonneg_left (htop hK1) (pow_nonneg (Real.exp_pos (-10)).le d))
      rw [← Finset.sum_mul] at h1
      have he10 : Real.exp (-10) ≤ 1 / 3 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (10 : ℝ)])
      have hgeo_sum : ∑ d ∈ Finset.range (K_eq - k_mid), (Real.exp (-10)) ^ d ≤ 3 / 2 := by
        calc ∑ d ∈ Finset.range (K_eq - k_mid), (Real.exp (-10)) ^ d
            ≤ ∑ d ∈ Finset.range (K_eq - k_mid), (1 / 3 : ℝ) ^ d :=
              Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (Real.exp_pos (-10)).le he10 d
          _ = ((1 / 3 : ℝ) ^ (K_eq - k_mid) - 1) / ((1 / 3 : ℝ) - 1) := geom_sum_eq (by norm_num) _
          _ ≤ 3 / 2 := by
              have hnn : 0 ≤ (1 / 3 : ℝ) ^ (K_eq - k_mid) := by positivity
              have heq : ((1 / 3 : ℝ) ^ (K_eq - k_mid) - 1) / ((1 / 3 : ℝ) - 1) = 3 / 2 - (3 / 2) * (1 / 3 : ℝ) ^ (K_eq - k_mid) := by ring
              linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hgeo_sum hη_pos.le)
  linarith only [hA, hB]

end ChiGnpE2E
