module

public import ChiGnpE2E.Theorem14EquitableMain
import Mathlib.Tactic

/-!
# Paper 13 — Theorem 1.1(b) & Theorem 1.4(b) in `G(n, m)` (`Theorem11bAnd14bGnm`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves almost-everywhere one-point concentration in `G(n, m')` across the full density interval
`I_n := [⌈ω₀(n) n^{4/3} (log n)^2⌉, ⌊((2 - ε) / log n) C(n, 2)⌋] ∩ ℤ` on native `SimpleGraph (Fin n)`:
1. **`main_thm_1_1b_gnm_ae_one_point` (Theorem 1.1(b)):**
   Explicit bad set `badSetGnm ε ω₀ ω n ⊆ gnmInterval ε ω₀ n` with:
   - `sup_{m' ∈ I_n \ B_n} P(χ(G(n, m')) ≠ K(n, m')) → 0`,
   - Global bad density `|B_n| / |I_n| ≤ (1 + o(1)) / log n`,
   - Uniform local subinterval bad density: for every `δ > 0`, eventually for all `[m₁, m₂] ⊆ I_n`
     with `m₂ - m₁ ≥ (10 / δ) * n * log n`, `|B_n ∩ [m₁, m₂]| / (m₂ - m₁) ≤ (1 + δ) / log K(n, m₁)`.
2. **`main_thm_1_4b_equitable_gnm_ae_one_point` (Theorem 1.4(b) in `G(n, m)`):**
   Explicit bad set `badSetEqGnm ε ω₀ ω n ⊆ gnmInterval ε ω₀ n` with:
   - `sup_{m' ∈ I_n \ B_n^eq} P(χ_eq(G(n, m')) ≠ K_eq(n, m')) → 0`,
   - Global bad density `|B_n^eq| / |I_n| ≤ (1 + o(1)) / log n`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Exact Unit-`m'` Drop & Tame Reverse-Drop Inequalities -/

/-- Exact one-edge step ratio for the hypergeometric proper-coloring probability:
for `F + m < N`, `C(N - F, m + 1) / C(N, m + 1) = (1 - F / (N - m)) * (C(N - F, m) / C(N, m))`. -/
lemma choose_sub_succ_div_eq {N F m : ℕ} (hFm : F + m < N) :
    (((N - F).choose (m + 1) : ℕ) : ℝ) / ((N.choose (m + 1) : ℕ) : ℝ)
      = (1 - (F : ℝ) / ((N - m : ℕ) : ℝ))
        * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
  have hmN : m + 1 ≤ N := by omega
  have h1 : (N - F).choose (m + 1) * (m + 1) = (N - F - m) * (N - F).choose m := by
    have := Nat.choose_succ_right_eq (N - F) m
    rw [mul_comm ((N - F).choose m)] at this; exact this
  have h2 : N.choose (m + 1) * (m + 1) = (N - m) * N.choose m := by
    have := Nat.choose_succ_right_eq N m
    rw [mul_comm (N.choose m)] at this; exact this
  have h1R : (((N - F).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      = ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) := by exact_mod_cast h1
  have h2R : ((N.choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      = ((N - m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ) := by exact_mod_cast h2
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
  have hchN_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchN1_pos : (0 : ℝ) < ((N.choose (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmN)
  have hsub : ((N - F - m : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - (F : ℝ) := by
    have : N - F - m = (N - m) - F := by omega
    rw [this, Nat.cast_sub (by omega : F ≤ N - m)]
  have hfrac : ((N - F - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) = 1 - (F : ℝ) / ((N - m : ℕ) : ℝ) := by
    rw [hsub]; field_simp [hNm_pos.ne']
  rw [← hfrac]
  have hmul : (((N - F).choose (m + 1) : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ)
      = ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) * ((N.choose (m + 1) : ℕ) : ℝ) := by
    have ha := congrArg (· * ((N.choose (m + 1) : ℕ) : ℝ)) h1R
    have hb := congrArg (· * (((N - F).choose (m + 1) : ℕ) : ℝ)) h2R
    nlinarith only [ha, hb, hm1_pos]
  field_simp [hchN1_pos.ne', hNm_pos.ne', hchN_pos.ne']
  linarith only [hmul]

/-- For any coloring `σ : Fin n → Fin k`, adding one edge shrinks its properness probability by
at least `exp (-equitableMonoPairs n k / C(n, 2))` whenever `equitableMonoPairs n k + m < C(n, 2)`. -/
lemma choose_sub_succ_div_le_exp {n k m F : ℕ} (hF_ge : equitableMonoPairs n k ≤ F) :
    (((n.choose 2 - F).choose (m + 1) : ℕ) : ℝ) / (((n.choose 2).choose (m + 1) : ℕ) : ℝ)
      ≤ Real.exp (-((equitableMonoPairs n k : ℝ) / (n.choose 2 : ℝ)))
        * ((((n.choose 2 - F).choose m : ℕ) : ℝ) / (((n.choose 2).choose m : ℕ) : ℝ)) := by
  set N := n.choose 2
  by_cases hlt : F + m < N
  · rw [choose_sub_succ_div_eq hlt]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
    have hNm_le : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N m
    have h1 : (equitableMonoPairs n k : ℝ) / (N : ℝ) ≤ (F : ℝ) / ((N - m : ℕ) : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hF_ge) hN_pos.le)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg F) hNm_pos hNm_le)
    have h2 : 1 - (equitableMonoPairs n k : ℝ) / (N : ℝ)
        ≤ Real.exp (-((equitableMonoPairs n k : ℝ) / (N : ℝ))) := by
      have := Real.add_one_le_exp (-((equitableMonoPairs n k : ℝ) / (N : ℝ)))
      linarith
    linarith
  · have hzero : (N - F).choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

/-- Lower bound on the equitable monochromatic-pair fraction:
`((n / k) - 1) / n ≤ equitableMonoPairs n k / C(n, 2)` for all `2 ≤ n` and `1 ≤ k ≤ n`. -/
lemma equitableMonoPairs_div_choose_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) ≤ (equitableMonoPairs n k : ℝ) / (n.choose 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hsq := equitableMonoPairs_sq_identity (n := n) hk1
  have hnat : n ^ 2 ≤ k * (2 * equitableMonoPairs n k + n) := by
    linarith [hsq, Nat.zero_le ((n % k) * (k - n % k))]
  have hR : (n : ℝ) ^ 2 ≤ (k : ℝ) * (2 * (equitableMonoPairs n k : ℝ) + (n : ℝ)) := by exact_mod_cast hnat
  have h2F : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) ≤ 2 * (equitableMonoPairs n k : ℝ) := by
    have h1 : (n : ℝ) ^ 2 / (k : ℝ) ≤ 2 * (equitableMonoPairs n k : ℝ) + (n : ℝ) :=
      (div_le_iff₀ hk_pos).mpr (by linarith only [hR])
    have hrew : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) = (n : ℝ) ^ 2 / (k : ℝ) - (n : ℝ) := by ring
    linarith only [h1, hrew]
  have h2N : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [choose_two_cast]; nlinarith only [hn_pos]
  rw [div_le_div_iff₀ hn_pos hN_pos]
  have hmul := mul_le_mul_of_nonneg_left h2F hn_pos.le
  nlinarith only [h2F, h2N, hn_pos, Nat.cast_nonneg (α := ℝ) (equitableMonoPairs n k)]

/-- Exact multi-edge drop for `Z_all_gnm` and `Z_eq_gnm`:
incrementing `m → m + d` drops both `Z_all_gnm` and `Z_eq_gnm` by at least
`exp (-d * ((n / k - 1) / n))`! -/
lemma Z_all_and_eq_gnm_add_m_le {n k m d : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hmd : equitableMonoPairs n k + (m + d) ≤ n.choose 2) :
    Z_all_gnm n (m + d) k ≤ Real.exp (-(d : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_all_gnm n m k ∧
    Z_eq_gnm n (m + d) k ≤ Real.exp (-(d : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_eq_gnm n m k := by
  have hstep : ∀ m' : ℕ, equitableMonoPairs n k + m' < n.choose 2 →
      Z_all_gnm n (m' + 1) k ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_all_gnm n m' k ∧
      Z_eq_gnm n (m' + 1) k ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_eq_gnm n m' k := by
    intro m' hm'
    have hfrac := equitableMonoPairs_div_choose_ge hn hk1
    have hexp_le : Real.exp (-((equitableMonoPairs n k : ℝ) / (n.choose 2 : ℝ)))
        ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hfrac])
    constructor
    · rw [Z_all_gnm_eq_div_factorial, Z_all_gnm_eq_div_factorial, gnmExp_card_coloring, gnmExp_card_coloring,
        ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg k.factorial)
      have hF_ge : equitableMonoPairs n k ≤ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := by
        rw [← card_monoEdges σ]; exact equitableMonoPairs_le_card_monoEdges hk1 σ
      exact le_trans (choose_sub_succ_div_le_exp hF_ge)
        (mul_le_mul_of_nonneg_right hexp_le (by positivity))
    · rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1,
        gnmExp_equitableColoringCount hk1, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k.factorial)
      rw [mul_div_assoc, mul_div_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (le_trans (choose_sub_succ_div_le_exp (n := n) (k := k) (m := m') le_rfl)
          (mul_le_mul_of_nonneg_right hexp_le (by positivity)))
        (Nat.cast_nonneg _)
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨hs1, hs2⟩ := hstep (m + d) (by omega)
    have hre : Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ)))
        * Real.exp (-(d : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ)))
        = Real.exp (-((d + 1 : ℕ) : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [show m + (d + 1) = (m + d) + 1 by omega]
    constructor
    · calc Z_all_gnm n (m + d + 1) k
          ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_all_gnm n (m + d) k := hs1
        _ ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ)))
            * (Real.exp (-(d : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_all_gnm n m k) :=
            mul_le_mul_of_nonneg_left ih1 (Real.exp_pos _).le
        _ = Real.exp (-((d + 1 : ℕ) : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_all_gnm n m k := by
            rw [← mul_assoc, hre]
    · calc Z_eq_gnm n (m + d + 1) k
          ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_eq_gnm n (m + d) k := hs2
        _ ≤ Real.exp (-(((n : ℝ) / (k : ℝ) - 1) / (n : ℝ)))
            * (Real.exp (-(d : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_eq_gnm n m k) :=
            mul_le_mul_of_nonneg_left ih2 (Real.exp_pos _).le
        _ = Real.exp (-((d + 1 : ℕ) : ℝ) * (((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))) * Z_eq_gnm n m k := by
            rw [← mul_assoc, hre]

/-- Exact multi-edge reverse-drop (lower bound) on any coloring subset `A`:
if every `σ ∈ A` has `(monoEdges σ).card ≤ F_max` and `F_max + (m + d) ≤ N`, then
`(1 - F_max / (N - (m + d))) ^ d * E_{G(n, m)}[Y_A] ≤ E_{G(n, m + d)}[Y_A]`. -/
lemma gnmExp_coloringSubsetCount_add_m_ge {n k m d F_max : ℕ}
    (A : Finset (Fin n → Fin k))
    (hF_le : ∀ σ ∈ A, ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 ≤ F_max)
    (hFmd : F_max + (m + d) ≤ n.choose 2) :
    (1 - (F_max : ℝ) / ((n.choose 2 - (m + d) : ℕ) : ℝ)) ^ d
        * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      ≤ gnmExp n (m + d) (fun G => (coloringSubsetCount A G : ℝ)) := by
  set N := n.choose 2
  have hbase_nn : 0 ≤ 1 - (F_max : ℝ) / ((N - (m + d) : ℕ) : ℝ) := by
    by_cases h0 : N - (m + d) = 0
    · have hF0 : F_max = 0 := by omega
      rw [hF0]; simp
    · have hpos : (0 : ℝ) < ((N - (m + d) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [sub_nonneg, div_le_one hpos]; exact_mod_cast (show F_max ≤ N - (m + d) by omega)
  suffices h : ∀ j : ℕ, j ≤ d →
      (1 - (F_max : ℝ) / ((N - (m + d) : ℕ) : ℝ)) ^ j
        * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      ≤ gnmExp n (m + j) (fun G => (coloringSubsetCount A G : ℝ)) from h d le_rfl
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hstep : (1 - (F_max : ℝ) / ((N - (m + d) : ℕ) : ℝ))
          * gnmExp n (m + j) (fun G => (coloringSubsetCount A G : ℝ))
        ≤ gnmExp n (m + j + 1) (fun G => (coloringSubsetCount A G : ℝ)) := by
      rw [gnmExp_coloringSubsetCount, gnmExp_coloringSubsetCount, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ => ?_
      set Fσ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
      have hFσ : Fσ ≤ F_max := hF_le σ hσ
      have hlt : Fσ + (m + j) < N := by omega
      rw [choose_sub_succ_div_eq hlt]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hNmj_pos : (0 : ℝ) < ((N - (m + j) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - (m + j) by omega)
      by_cases h0 : N - (m + d) = 0
      · have hF0 : F_max = 0 := by omega
        have hFs0 : Fσ = 0 := by omega
        rw [hF0, hFs0]; simp
      · have hNmd_pos : (0 : ℝ) < ((N - (m + d) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (Fσ : ℝ) / ((N - (m + j) : ℕ) : ℝ) ≤ (F_max : ℝ) / ((N - (m + d) : ℕ) : ℝ) :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hFσ) hNmj_pos.le)
            (div_le_div_of_nonneg_left (Nat.cast_nonneg F_max) hNmd_pos (by exact_mod_cast (show N - (m + d) ≤ N - (m + j) by omega)))
        linarith
    rw [show m + (j + 1) = m + j + 1 by omega, pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hprev hbase_nn) hstep

/-! ### Part 2: Reusable Tame-Mass Wrapper & Sharp One-Point Concentration Criteria -/

set_option maxHeartbeats 600000 in
/-- Clean single-scale wrapper around `engine1_tame_mass_single` under our standard unified
hypotheses (`threshold_qs_sharp_location` / `generic_subset_second_moment_unified_sharp`):
proves `gnmExp n M (tameColoringCount) ≥ (1 / 2) * gnmExp n M (card Coloring)`! -/
theorem tame_mass_half_of_qs_close {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n M k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) ∧
    (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
      / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ∧
    (1 / 2 : ℝ) * Z_all_gnm n M k
      ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
  intro p_M q_M t_cap L2_cap
  set N := n.choose 2
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_hi2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 12 :=
    le_trans hpM_hi2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h, hpM_sm, hpM_pos]
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    have hp2 : p_M ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have h1 : p_M ^ 2 ≤ (2 / (10 : ℝ) ^ 12) * (2 / Real.log (n : ℝ)) := by nlinarith only [hpM_sm, hpM_hi2, hpM_pos]
      have h2 : (4 / (10 : ℝ) ^ 12) / Real.log (n : ℝ) ≤ 1 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
      linarith only [h1, h2, show (2 / (10 : ℝ) ^ 12) * (2 / Real.log (n : ℝ)) = (4 / (10 : ℝ) ^ 12) / Real.log (n : ℝ) by ring]
    dsimp only [q_M]
    linarith only [h, hpM_hi2, hp2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  have hq_small : q_M ≤ 1 / (25000 : ℝ) ^ 2 := by
    have h1 : 3 / Real.log (n : ℝ) ≤ 3 / (10 : ℝ) ^ 12 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12
    linarith only [hqM_le_3log, h1]
  have hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
    have hqs_le : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s ≤ 3 * Real.log (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) hs_pos.le) hqs_le
    have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) * (k : ℝ)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hk_pos.ne']
    rw [hrew, hsp] at h2
    have h3 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith only [h2, h3, hlogn_pos]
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
  have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
    linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
  have hs_lo : 200 / q_M ≤ s := by
    rw [div_le_iff₀ hqM_pos]; linarith only [hqs_ge, hlogn12]
  have hs_hi : s ≤ (n : ℝ) / 100 := by
    dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 100 ≤ k by omega))
  have hσ_le_n13 : 1 / Real.sqrt q_M ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_M := by
      have hlog2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have h2 := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      linarith only [h2, hpM_lo, hqM_ge_p]
    have hsq : (1 / Real.sqrt q_M) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hqM_pos.le, div_le_iff₀ hqM_pos]
      have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrw]
      have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
    nlinarith only [hsq, show 0 < 1 / Real.sqrt q_M by positivity, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hσ_small : 1 / Real.sqrt q_M ≤ (n : ℝ) / 10000 := by
    have h1 : (10000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hσ_le_n13, h1, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hlogk_ge : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k : ℝ) := by
    have h1 : (10 : ℝ) ^ 10 / ε ^ 2 ≤ (1 / 3 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) := by
      rw [show (1 / 3 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) = ((10 : ℝ) ^ 12 / 3) / ε ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
    linarith only [h1, hlogn_ε, hlogk_ge3]
  have hsqrtk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
  have hσ_le_k : 1 / Real.sqrt q_M ≤ (k : ℝ) := le_trans hσ_le_n13 hk_lo
  have hk_pow_small : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
    have hlog_ge : 100 ≤ (ε / 32 : ℝ) * Real.log (k : ℝ) := by
      have h1 : (10 : ℝ) ^ 10 ≤ ε ^ 2 * Real.log (k : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlogk_ge]
      nlinarith only [h1, hε0, hε2]
    have hkp : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ Real.exp (-100) := by
      rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlog_ge])
    have he100 : Real.exp 100 ≥ (10 : ℝ) ^ 12 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 100
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith
    have he_inv : Real.exp (-100) ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) he100
    linarith only [mul_le_mul_of_nonneg_left (le_trans hkp he_inv) (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10)]
  have hhigh : Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have h43 : (k : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ k := by
      have hbin := add_pow (1 / 3 : ℝ) 1 k
      have hmem : 4 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun i => (1 / 3 : ℝ) ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
        (fun _ _ => by positivity) hmem
      have hge : (1 / 3 : ℝ) ^ 4 * (k.choose 4 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num]
        simpa using le_trans hterm (le_of_eq hbin.symm)
      have hch4 : (k : ℝ) ^ 3 ≤ (1 / 3 : ℝ) ^ 4 * (k.choose 4 : ℝ) := by
        have hnat : 24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
          have := Nat.descFactorial_eq_factorial_mul_choose k 4
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero, mul_one] at this
          linarith
        have hR : 24 * (k.choose 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h' : ((24 * k.choose 4 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at h'
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k)] at h'
          push_cast at h'; exact h'
        have hk10000 : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100000 ≤ k by omega)
        have hm1 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hk10000]
        have hm2 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 2 := by linarith only [hk10000]
        have hm3 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 3 := by linarith only [hk10000]
        have h12 : (81 / 100 : ℝ) * (k : ℝ) ^ 2 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
          have := mul_le_mul hm1 hm2 (by positivity) (by linarith only [hk10000])
          linarith only [this, show (9 / 10 : ℝ) * (k : ℝ) * ((9 / 10 : ℝ) * (k : ℝ)) = (81 / 100 : ℝ) * (k : ℝ) ^ 2 by ring]
        have hprod : (1 / 2 : ℝ) * (k : ℝ) ^ 3 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h12_nn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith only [hk10000]
          have := mul_le_mul h12 hm3 (by positivity) h12_nn
          have h729 : (1 / 2 : ℝ) * (k : ℝ) ^ 3 ≤ (729 / 1000 : ℝ) * (k : ℝ) ^ 3 := by
            have : 0 ≤ (k : ℝ) ^ 3 := pow_nonneg hk_pos.le 3; nlinarith only [this]
          linarith only [this, h729, show (81 / 100 : ℝ) * (k : ℝ) ^ 2 * ((9 / 10 : ℝ) * (k : ℝ)) = (729 / 1000 : ℝ) * (k : ℝ) ^ 3 by ring]
        have hprod2 : (1 / 2 : ℝ) * (k : ℝ) ^ 4 ≤ 24 * (k.choose 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hprod hk_pos.le
          linarith only [this, hR,
            show (k : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) ^ 3) = (1 / 2 : ℝ) * (k : ℝ) ^ 4 by ring,
            show (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) by ring]
        have hmul := mul_le_mul_of_nonneg_right (show (4000 : ℝ) ≤ (k : ℝ) by linarith only [hk10000]) (pow_nonneg hk_pos.le 3)
        linarith only [hprod2, hmul, show (4000 : ℝ) * (k : ℝ) ^ 3 = 4000 * (k : ℝ) ^ 3 by ring,
          show (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 by ring]
      exact le_trans hch4 hge
    have hprod : Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul hsqrtk_le hσ_le_k (by positivity) hk_pos.le; rwa [← sq] at this
    have hk1600 : (1600 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1600 ≤ k by omega)
    have h1 : (k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
      have hinv : (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
      rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (by norm_num) k) hk_pos, one_mul]
      linarith only [h43, show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
    exact le_trans (mul_le_mul_of_nonneg_right hprod (by positivity))
      (le_trans h1 (one_div_le_one_div_of_le (by norm_num) hk1600))
  have hl2_tail : 1000 * Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) * (92 / 100 : ℝ) ^ k
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hk_exp : (92 / 100 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 20) := by
      have h1 : (92 / 100 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      calc (92 / 100 : ℝ) ^ k ≤ (Real.exp (-(1 / 20 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
        _ = Real.exp ((k : ℝ) * (-(1 / 20 : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp (-(k : ℝ) / 20) := by congr 1; ring
    have hprod : 1000 * Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) ≤ 1000 * (k : ℝ) ^ 2 := by
      have := mul_le_mul hsqrtk_le hσ_le_k (by positivity) hk_pos.le
      rw [← sq] at this; nlinarith only [this]
    have hlogk_k : 4 * Real.log (k : ℝ) + 100 ≤ (k : ℝ) / 20 := by
      have h1 : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hk_pos] at h; linarith
      have h2 : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      have h3 : (1000 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have hk106 : (1000 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 1000 ^ 2 ≤ k by omega)
        nlinarith [h2, Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ)]
      nlinarith only [h1, h2, h3, hk_pos]
    have hbound : 1000 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 20) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≥ (k : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith only [hε2])
      have h2 : (k : ℝ) ^ (-1 : ℝ) = 1 / (k : ℝ) := by rw [Real.rpow_neg_one, inv_eq_one_div]
      suffices hs : 2000 * (k : ℝ) ^ 3 ≤ Real.exp ((k : ℝ) / 20) by
        rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
        have h3 : 1000 * (k : ℝ) ^ 2 / Real.exp ((k : ℝ) / 20) ≤ (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
          rw [show (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) by ring,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
          linarith only [hs, show 1000 * (k : ℝ) ^ 2 * (2 * (k : ℝ)) = 2000 * (k : ℝ) ^ 3 by ring]
        linarith only [h3, h1, h2]
      have h3 : 2000 * (k : ℝ) ^ 3 ≤ Real.exp (4 * Real.log (k : ℝ) + 100) := by
        rw [Real.exp_add, show 4 * Real.log (k : ℝ) = ((4 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hk_pos]
        have he100 : (2000 : ℝ) ≤ Real.exp 100 := by
          have h12 : (2 : ℝ) ^ (12 : ℕ) ≤ (Real.exp 1) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
          rw [← Real.exp_natCast_mul] at h12; norm_num at h12
          exact le_trans (by norm_num) (le_trans h12 (Real.exp_le_exp.mpr (by norm_num)))
        have hk4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
          have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [pow_nonneg hk_pos.le 3]
        nlinarith [pow_nonneg hk_pos.le 3]
      exact le_trans h3 (Real.exp_le_exp.mpr hlogk_k)
    exact le_trans (mul_le_mul hprod hk_exp (by positivity) (by positivity)) hbound
  have htm := engine1_tame_mass_single hε0 hε2 hn hk94 hkn hM1 hM_lt (by linarith only [hlogn12])
    hpM_hi2 hq_small hs_lo hs_hi hqs_ge hσ_small hlogk_ge hhigh hl2_tail hk_pow_small
  dsimp only at htm
  refine ⟨htm.1, htm.2, ?_⟩
  have h4k : 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by linarith only [hk_pow_small, Real.rpow_pos_of_pos hk_pos (-(ε / 32 : ℝ))]
  have hle := (div_le_iff₀ htm.1).mp (le_trans htm.2 h4k)
  rw [Z_all_gnm_eq_div_factorial]
  have hhalf : (1 / 2 : ℝ) * gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
    dsimp only [p_M, q_M, t_cap, L2_cap] at hle ⊢; linarith only [hle]
  have hdiv := div_le_div_of_nonneg_right hhalf (Nat.cast_nonneg k.factorial)
  rwa [mul_div_assoc] at hdiv

/-- **SHARP ONE-POINT CONCENTRATION CRITERION FOR `χ` IN `G(n, m')`:**
If `log (Z_all_gnm n m' K) ≥ (1 + 2 / √(log n)) * (n / K)` at `K = K_gnm n m' (1 / ω)`,
then `P_{G(n, m')}(χ(G) ≠ K) ≤ 1 / ω + 3 / log n`! -/
theorem gnm_one_point_chi_of_log_ge {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n m' : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n) (hm1 : 1 ≤ m') (hm_lt : m' < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (m' : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ))
    (hgood : (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_gnm n m' (1 / ω_val) : ℝ))
      ≤ Real.log (Z_all_gnm n m' (K_gnm n m' (1 / ω_val)))) :
    gnmProb n m' (fun G => G.chromaticNumber ≠ (K_gnm n m' (1 / ω_val) : ℕ∞))
      ≤ 1 / ω_val + 3 / Real.log (n : ℝ) := by
  set K := K_gnm n m' (1 / ω_val)
  set N := n.choose 2
  set p_M : ℝ := (m' : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (K : ℝ)
  set δ : ℝ := 1 / Real.sqrt (Real.log (n : ℝ))
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) hlogn_pos.le]; norm_num; linarith only [hlogn12]
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith only [hsqrt_ge]
  have hδ_pos : 0 < δ := div_pos zero_lt_one hsqrt_pos
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hsqrt_pos]; linarith only [hsqrt_ge]
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω_val := one_div_le_one_div_of_le (by linarith only [hω_lo]) hω_hi
  have hη_hi : 1 / ω_val ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpM_lo hpM_hi3 hη_lo hη_hi
  dsimp only at hloc
  obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, hK_qs, _⟩ := hloc
  have hK1 : 1 ≤ K := by omega
  have hKn : K ≤ n := le_trans hK_le_Keq hKeqn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s :=
    le_trans hs_eq_lo (div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast hK_le_Keq))
  have hqs_sharp : |q_M * s - 2 * Real.log (K : ℝ)| ≤ min (1 / 100 : ℝ) (δ / 40) := by
    refine le_trans hK_qs (le_min ?_ ?_)
    · rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn12]
    · dsimp only [δ]; rw [div_div, div_le_div_iff₀ hlogn_pos (by positivity), one_mul]
      have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hlogn_pos.le
      nlinarith only [hsqrt_ge, hsq]
  have hlogn_sharp : max ((10 : ℝ) ^ 12) (max ((10 : ℝ) ^ 12 / ε ^ 2) ((10 : ℝ) ^ 6 / δ)) ≤ Real.log (n : ℝ) := by
    refine max_le hlogn12 (max_le hlogn_ε ?_)
    have hrew : (10 : ℝ) ^ 6 / δ = (10 : ℝ) ^ 6 * Real.sqrt (Real.log (n : ℝ)) := by
      dsimp only [δ]; field_simp [hsqrt_pos.ne']
    rw [hrew]
    have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt hlogn_pos.le
    nlinarith only [hsqrt_ge, hsq]
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (K : ℝ) / q_M)
  set L2_cap : ℝ := 2 * (K : ℝ) / q_M
  set A := tameColorings n K t_cap L2_cap
  have htm := tame_mass_half_of_qs_close hε0 hε2 hn hK1 hKn hm1 hm_lt hlogn hn001 hpM_lo hpM_hi
    (le_trans hqs_sharp (min_le_left _ _))
  dsimp only at htm
  have hZall_ge : Real.exp ((1 + 2 * δ) * s) ≤ Z_all_gnm n m' K := by
    have hZpos : 0 < Z_all_gnm n m' K := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ω_val)
      (K_gnm_spec (by omega) hm_lt.le hη_hi).2.2.1
    rw [← Real.exp_log hZpos]; exact Real.exp_le_exp.mpr (by simpa only [δ, show 2 * (1 / Real.sqrt (Real.log (n : ℝ))) = 2 / Real.sqrt (Real.log (n : ℝ)) by ring] using hgood)
  have hδs_ge : 10 * Real.log (n : ℝ) ≤ δ * s := by
    dsimp only [δ]; rw [one_div_mul_eq_div, le_div_iff₀ hsqrt_pos]
    have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt hlogn_pos.le
    nlinarith only [hs_lo, hsqrt_ge, hsq, hlogn_pos]
  have hEZ_ge_exp : Real.exp ((1 + 2 * δ) * s - 1) ≤ gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)) / (K.factorial : ℝ) := by
    have h1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h2 : Real.exp ((1 + 2 * δ) * s - 1) = Real.exp (-1) * Real.exp ((1 + 2 * δ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact le_trans (mul_le_mul h1 hZall_ge (Real.exp_pos _).le (by norm_num)) htm.2.2
  have hEZ_ge1 : 1 ≤ gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)) / (K.factorial : ℝ) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp ((1 + 2 * δ) * s - 1) := Real.exp_le_exp.mpr (by nlinarith only [hs_lo, hlogn12, hδ_pos])
      _ ≤ _ := hEZ_ge_exp
  have hsm := generic_subset_second_moment_unified_sharp hε0 hε2 hδ_pos hδ_le1
    hn hK1 hKn hm1 hm_lt hlogn_sharp hn001 hlog2_rpow hpM_lo hpM_hi hqs_sharp
    (Real.sqrt_nonneg _) le_rfl (Finset.Subset.refl _) hEZ_ge1
  change 0 < gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)) ∧
    gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
      ≤ 1 + 2 / Real.log (n : ℝ)
        + ((K.factorial : ℝ) / gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)))
          * (4 * Real.exp ((1 + δ) * s)) at hsm
  have hR2_sm : ((K.factorial : ℝ) / gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)))
      * (4 * Real.exp ((1 + δ) * s)) ≤ 1 / Real.log (n : ℝ) := by
    have hinv : (K.factorial : ℝ) / gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ))
        ≤ Real.exp (-(1 + 2 * δ) * s + 1) := by
      have h1 : (gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)) / (K.factorial : ℝ))⁻¹
          ≤ (Real.exp ((1 + 2 * δ) * s - 1))⁻¹ := inv_anti₀ (Real.exp_pos _) hEZ_ge_exp
      rw [inv_div, ← Real.exp_neg] at h1
      simpa only [show -((1 + 2 * δ) * s - 1) = -(1 + 2 * δ) * s + 1 by ring] using h1
    have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp ((1 + δ) * s))
    have hcomb : Real.exp (-(1 + 2 * δ) * s + 1) * (4 * Real.exp ((1 + δ) * s))
        = 4 * Real.exp (-(δ * s) + 1) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hcomb] at hmul
    have h4exp : 4 * Real.exp (-(δ * s) + 1) ≤ 1 / Real.log (n : ℝ) := by
      have h1 : -(δ * s) + 1 ≤ -2 * Real.log (n : ℝ) := by linarith only [hδs_ge, hlogn12]
      have h2 : Real.exp (-(δ * s) + 1) ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (-2 * Real.log (n : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
        rw [show -2 * Real.log (n : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
          Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
      have h4 : 4 / (n : ℝ) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hlogn_pos, one_mul]
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hlog_le, hnR]
      linarith only [h2, h3, h4, show 4 * (1 / (n : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 by ring]
    exact le_trans hmul h4exp
  have hrat3 : gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
    linarith only [hsm.2, hR2_sm, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]
  -- Lower bound via `gnmProb_chromaticNumber_ge_K_gnm`, upper bound via Paley–Zygmund:
  have hlo := gnmProb_chromaticNumber_ge_K_gnm (by omega) hm_lt.le (by positivity) hη_hi
  have hEX2_pos : 0 < gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    have h1 := (div_le_iff₀ (pow_pos hsm.1 2)).mp hrat3
    by_contra hle; push Not at hle
    have h0 : gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ) ^ 2) = 0 :=
      le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    have hden_pos : (0 : ℝ) < ((n.choose 2).choose m' : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_lt.le)
    have hsum0 : ∑ G ∈ graphsWithEdges n m', (coloringSubsetCount A G : ℝ) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
    have hE0 : gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
      unfold gnmExp; rw [div_eq_zero_iff]; left
      exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
    linarith only [hsm.1, hE0]
  have hhi : 1 - 3 / Real.log (n : ℝ) ≤ gnmProb n m' (fun G => G.chromaticNumber ≤ (K : ℕ∞)) := by
    have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := m') A hEX2_pos
    have hinv : 1 / (1 + 3 / Real.log (n : ℝ))
        ≤ (gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
          / gnmExp n m' (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hEX2_pos, one_mul]
      linarith only [(div_le_iff₀ (pow_pos hsm.1 2)).mp hrat3]
    have hsub : 1 - 3 / Real.log (n : ℝ) ≤ 1 / (1 + 3 / Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ (3 / Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hnn]
    exact le_trans hsub (le_trans hinv hpz)
  have hunion := gnmProb_union_le n m'
    (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber) (fun G => ¬ G.chromaticNumber ≤ (K : ℕ∞))
  rw [gnmProb_compl hm_lt.le, gnmProb_compl hm_lt.le] at hunion
  have hmono : gnmProb n m' (fun G => G.chromaticNumber ≠ (K : ℕ∞))
      ≤ gnmProb n m' (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber ∨ ¬ G.chromaticNumber ≤ (K : ℕ∞)) :=
    gnmProb_mono n m' fun G hne => by
      by_contra h; push Not at h; exact hne (le_antisymm h.2 h.1)
  linarith only [hmono, hunion, hlo, hhi]

/-- Reusable single-`M` geometric lower-tail union bound for `Z_eq_gnm`:
`∑_{k'=1}^{K_eq(n, M, 1/ω) - 1} Z_eq_gnm n M k' ≤ 2 / ω` (with NO monotonicity assumption on `k`). -/
theorem sum_Z_eq_gnm_lt_K_eq_single {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε < 2)
    {n m' : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n) (hm1 : 1 ≤ m') (hm_lt : m' < n.choose 2)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (m' : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ)) :
    ∑ k' ∈ Finset.Ico 1 (K_eq_gnm n m' (1 / ω_val)), Z_eq_gnm n m' k' ≤ 2 / ω_val := by
  set K_eq := K_eq_gnm n m' (1 / ω_val)
  set N := n.choose 2
  set p_M : ℝ := (m' : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω_val := one_div_le_one_div_of_le (by linarith only [hω_lo]) hω_hi
  have hη_hi : 1 / ω_val ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpM_lo hpM_hi3 hη_lo hη_hi
  dsimp only at hloc
  obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, _, hKeq_qs⟩ := hloc
  have hKeq1 : 1 ≤ K_eq := by omega
  have hKeq94 : (10 : ℕ) ^ 94 + 1 ≤ K_eq := le_trans hK94 hK_le_Keq
  have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
  have hlogKeq_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K_eq : ℝ) := by
    have hKeq_R : (K_gnm n m' (1 / ω_val) : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast hK_le_Keq
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (le_trans hK_lo hKeq_R)
    rwa [Real.log_rpow hn_pos] at this
  set k_mid : ℕ := K_eq / 10
  have hkmid_1 : 1 ≤ k_mid := by omega
  have hkmid_le : k_mid ≤ K_eq := Nat.div_le_self K_eq 10
  have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hm_lt.le hη_hi
  rw [show 2 / ω_val = 2 * (1 / ω_val) by ring]
  refine sum_Z_eq_gnm_lt_K_eq_le hKeqn hkmid_1 hkmid_le (by positivity) ?_ ?_
    (fun _ => (hKeq_spec.2.2.2 (K_eq - 1) (by omega) (by omega)).le) ?_
  · intro k' hk'1 hk'lt
    refine Z_eq_gnm_small_k_le (by omega) hk'1 (by omega) hm_lt ?_
    have hqM_s : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K_eq : ℝ)) := by
      have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      linarith only [(abs_le.mp hKeq_qs).1, hlogKeq_ge3, h200, hlogn12]
    have hk'_le : (k' : ℝ) ≤ (K_eq : ℝ) / 10 := by
      have hR : 10 * (k' : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 10 * k' ≤ K_eq by omega)
      linarith only [hR]
    have hdiv : 10 * ((n : ℝ) / (K_eq : ℝ)) ≤ (n : ℝ) / (k' : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk'1)]
      have := mul_le_mul_of_nonneg_left hk'_le (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
      have hrw : (n : ℝ) / (K_eq : ℝ) * ((K_eq : ℝ) / 10) = (n : ℝ) / 10 := by field_simp [hKeq_pos.ne']
      linarith only [this, hrw]
    have hqM_pos : 0 < q_M := by
      have hp1 : p_M < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt)
      dsimp only [q_M]; linarith only [log_one_sub_le hp1, div_pos (Nat.cast_pos.mpr hm1) hN_pos]
    have hq1 : q_M ≤ 1 := by
      have h1 : p_M ≤ 1 / 10 :=
        le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have hp_nn : 0 ≤ p_M := by positivity
      dsimp only [q_M]; nlinarith only [le_log_one_sub_quad hp_nn (by linarith only [h1]), h1, hp_nn]
    have h1 := mul_le_mul_of_nonneg_left hdiv hqM_pos.le
    nlinarith only [h1, hqM_s, hq1, hlogn12]
  · intro k' hk'ge hk'lt
    have hk'1 : 1 ≤ k' := by omega
    have hk'n : k' ≤ n := by omega
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'1
    have hFeq_N8 : (equitableMonoPairs n k' : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 := equitableMonoPairs_le_ns_half (n := n) hk'1
      have hk'1000 : (1000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 1000 ≤ k' by omega)
      have hs_n : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk'1000
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [h1, hs_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (m' : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 : p_M ≤ 1 / 8 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      linarith only [(div_le_iff₀ hN_pos).mp h1]
    have hFM : equitableMonoPairs n k' + m' ≤ N :=
      by exact_mod_cast (show ((equitableMonoPairs n k' + m' : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hqM_nn : 0 ≤ q_M := by
      have hp1 : p_M < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt)
      dsimp only [q_M]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_M by positivity]
    have hqs_ge : 2 * Real.log (k' : ℝ) - 1 ≤ q_M * ((n : ℝ) / (k' : ℝ)) := by
      have h1 : q_M * ((n : ℝ) / (K_eq : ℝ)) ≤ q_M * ((n : ℝ) / (k' : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))) hqM_nn
      have h2 : Real.log (k' : ℝ) ≤ Real.log (K_eq : ℝ) := Real.log_le_log hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))
      have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      linarith only [h1, h2, (abs_le.mp hKeq_qs).1, h200]
    have hs0_ge_log2 : (1 / 25 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (K_eq : ℝ) ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) (by exact_mod_cast (show k' + 1 ≤ K_eq by omega))
      have h2 : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 < ((n / (k' + 1) : ℕ) : ℝ) := by
        have : n < (k' + 1) * (n / (k' + 1) + 1) := by have := Nat.div_add_mod n (k' + 1); have := Nat.mod_lt n (by omega : 0 < k' + 1); nlinarith
        have hR : (n : ℝ) < (((n / (k' + 1) : ℕ) : ℝ) + 1) * ((k' + 1 : ℕ) : ℝ) := by
          have hR' : (n : ℝ) < ((k' + 1 : ℕ) : ℝ) * (((n / (k' + 1) : ℕ) : ℝ) + 1) := by exact_mod_cast this
          linarith only [hR', mul_comm ((k' + 1 : ℕ) : ℝ) (((n / (k' + 1) : ℕ) : ℝ) + 1)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ))).mpr hR
        linarith only [this]
      nlinarith only [hs_eq_lo, h1, h2, hlogn12]
    by_cases hsq : n / k' ≤ k'
    · have hs0_1 : 1 ≤ n / k' := by
        have h1 : (n / (k' + 1) : ℕ) ≤ n / k' := Nat.div_le_div_left (Nat.le_succ k') (by omega)
        have h2 : (1 : ℝ) ≤ ((n / (k' + 1) : ℕ) : ℝ) := by nlinarith only [hs0_ge_log2, hlogn12]
        exact le_trans (by exact_mod_cast h2) h1
      have hst := zero_stirling_step_eq_ge_sqrt (by omega) hk'1 hk'n hs0_1 hsq hm_lt hFM
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n m' k')) hst
      have hε_le : max 0 (2 * Real.log (k' : ℝ) - q_M * ((n : ℝ) / (k' : ℝ))) ≤ 1 :=
        max_le zero_le_one (by linarith only [hqs_ge])
      have hs0_ge : (1 / 25 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n / k' : ℕ) : ℝ) :=
        le_trans hs0_ge_log2 (by exact_mod_cast Nat.div_le_div_left (Nat.le_succ k') (by omega))
      have hlogs0 : 2 ≤ Real.log ((n / k' : ℕ) : ℝ) := by
        have h1 : Real.exp 2 ≤ ((n / k' : ℕ) : ℝ) := by
          have : Real.exp 2 ≤ 10 := by
            have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2
            rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith
          nlinarith only [this, hs0_ge, hlogn12]
        have := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at this
      nlinarith only [hε_le, hs0_ge, hlogs0, hlogn12]
    · push Not at hsq
      have hst := zero_stirling_step_eq_lt_sqrt hn (by omega : 100 ≤ k') hsq
        (by nlinarith only [hs0_ge_log2, hlogn12]) hm_lt hFM hqs_ge
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n m' k')) hst
      have hlogk' : 1 ≤ Real.log (k' : ℝ) := by
        have hk100 : Real.exp 1 ≤ (k' : ℝ) := by
          have h100 : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 100 ≤ k' by omega)
          linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) hk100; rwa [Real.log_exp] at this
      nlinarith only [hs0_ge_log2, hlogk', hlogn12]
  · have h1 : Real.exp (-(n : ℝ) * Real.log (n : ℝ)) ≤ 1 / ((n : ℝ) ^ 2) := by
      rw [show (1 / (n : ℝ) ^ 2) = Real.exp (-2 * Real.log (n : ℝ)) by
        rw [show -2 * Real.log (n : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
          Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]]
      apply Real.exp_le_exp.mpr
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR, hlogn_pos]
    have h2 : (n : ℝ) * (1 / (n : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * (1 / ω_val) := by
      rw [show (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) by field_simp [hn_pos.ne'],
        show (1 / 2 : ℝ) * (1 / ω_val) = 1 / (2 * ω_val) by ring]
      apply one_div_le_one_div_of_le (by linarith only [hω_lo])
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
        rw [Real.log_sqrt hn_pos.le] at h; linarith
      have h4sq : 4 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hge : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast hn
        nlinarith only [hsq, hge]
      linarith only [hω_hi, hlog_sq, h4sq]
    exact le_trans (mul_le_mul_of_nonneg_left h1 hn_pos.le) h2

/-- **SHARP ONE-POINT CONCENTRATION CRITERION FOR `χ_eq` IN `G(n, m')`:**
If `log (Z_eq_gnm n m' K_eq) ≥ (1 + 2 / √(log n)) * (n / K_eq)` at `K_eq = K_eq_gnm n m' (1 / ω)`,
then `P_{G(n, m')}(χ_eq(G) ≠ K_eq) ≤ 2 / ω + 3 / log n`! -/
theorem gnm_one_point_eq_of_log_ge {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n m' : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n) (hm1 : 1 ≤ m') (hm_lt : m' < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (m' : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ))
    (hgood : (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_eq_gnm n m' (1 / ω_val) : ℝ))
      ≤ Real.log (Z_eq_gnm n m' (K_eq_gnm n m' (1 / ω_val)))) :
    gnmProb n m' (fun G => equitableChromaticNumber G ≠ (K_eq_gnm n m' (1 / ω_val) : ℕ∞))
      ≤ 2 / ω_val + 3 / Real.log (n : ℝ) := by
  set K_eq := K_eq_gnm n m' (1 / ω_val)
  set N := n.choose 2
  set p_M : ℝ := (m' : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s_eq : ℝ := (n : ℝ) / (K_eq : ℝ)
  set δ : ℝ := 1 / Real.sqrt (Real.log (n : ℝ))
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) hlogn_pos.le]; norm_num; linarith only [hlogn12]
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith only [hsqrt_ge]
  have hδ_pos : 0 < δ := div_pos zero_lt_one hsqrt_pos
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hsqrt_pos]; linarith only [hsqrt_ge]
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω_val := one_div_le_one_div_of_le (by linarith only [hω_lo]) hω_hi
  have hη_hi : 1 / ω_val ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpM_lo hpM_hi3 hη_lo hη_hi
  dsimp only at hloc
  obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, _, hKeq_qs⟩ := hloc
  have hKeq1 : 1 ≤ K_eq := by omega
  have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hqs_sharp : |q_M * s_eq - 2 * Real.log (K_eq : ℝ)| ≤ min (1 / 100 : ℝ) (δ / 40) := by
    refine le_trans hKeq_qs (le_min ?_ ?_)
    · rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn12]
    · dsimp only [δ]; rw [div_div, div_le_div_iff₀ hlogn_pos (by positivity), one_mul]
      have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hlogn_pos.le
      nlinarith only [hsqrt_ge, hsq]
  have hlogn_sharp : max ((10 : ℝ) ^ 12) (max ((10 : ℝ) ^ 12 / ε ^ 2) ((10 : ℝ) ^ 6 / δ)) ≤ Real.log (n : ℝ) := by
    refine max_le hlogn12 (max_le hlogn_ε ?_)
    have hrew : (10 : ℝ) ^ 6 / δ = (10 : ℝ) ^ 6 * Real.sqrt (Real.log (n : ℝ)) := by
      dsimp only [δ]; field_simp [hsqrt_pos.ne']
    rw [hrew]
    have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt hlogn_pos.le
    nlinarith only [hsqrt_ge, hsq]
  -- Part A: Lower bound `P(χ_eq < K_eq) ≤ 2 / ω_val` via `sum_Z_eq_gnm_lt_K_eq_single`!
  have hlo : 1 - 2 / ω_val ≤ gnmProb n m' (fun G => (K_eq : ℕ∞) ≤ equitableChromaticNumber G) := by
    have hsum_le := sum_Z_eq_gnm_lt_K_eq_single hε0 hε2 hn hm1 hm_lt hlogn12 hn001 hpM_lo hpM_hi hω_lo hω_hi
    have hge := gnmProb_equitableChromaticNumber_ge_of_sum (n := n) (m := m') (K := K_eq) (by omega) hm_lt.le
    linarith only [hge, hsum_le]
  -- Part B: Upper bound `P(χ_eq ≤ K_eq) ≥ 1 - 3 / log n` via `generic_subset_second_moment_unified_sharp`!
  have hhi : 1 - 3 / Real.log (n : ℝ) ≤ gnmProb n m' (fun G => equitableChromaticNumber G ≤ (K_eq : ℕ∞)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 11 :=
      le_trans hpM_hi3 (by rw [div_le_div_iff₀ hlogn_pos (by positivity)]; linarith only [hlogn12])
    have hqM_pos : 0 < q_M := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hm1) hN_pos)
      (by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])])
    have hqM_le1 : q_M ≤ 1 := by
      dsimp only [q_M, p_M]
      have h := le_log_one_sub_quad (div_nonneg (Nat.cast_nonneg m') hN_pos.le) (by linarith only [hpM_sm])
      have hpM_sm' : (m' : ℝ) / (N : ℝ) ≤ 1 / (10 : ℝ) ^ 11 := hpM_sm
      have hpM_nn : 0 ≤ (m' : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m') hN_pos.le
      nlinarith only [h, hpM_sm', hpM_nn]
    have hlogKeq_ge1 : (1 : ℝ) ≤ Real.log (K_eq : ℝ) := by
      have hKeq_R : (K_gnm n m' (1 / ω_val) : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast hK_le_Keq
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (le_trans hK_lo hKeq_R)
      rw [Real.log_rpow hn_pos] at h; linarith only [h, hlogn12]
    set t_eq : ℝ := 1 - 1 / (2 * (K_eq : ℝ))
    have ht_nn : 0 ≤ t_eq := by
      dsimp only [t_eq]; rw [sub_nonneg, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast hKeq1
      linarith only [this]
    have ht_le1 : t_eq ≤ 1 := by dsimp only [t_eq]; linarith only [show (0 : ℝ) ≤ 1 / (2 * (K_eq : ℝ)) by positivity]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((2 + ε / 4) * Real.log (K_eq : ℝ) / q_M) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rw [le_div_iff₀ hqM_pos]; nlinarith only [hqM_le1, hlogKeq_ge1, hε0]
    have ht_le : t_eq ≤ Real.sqrt ((2 + ε / 4) * Real.log (K_eq : ℝ) / q_M) := le_trans ht_le1 h1_le_sqrt
    have hA_eq : equitableColorings n K_eq = tameColorings n K_eq t_eq (K_eq : ℝ) :=
      equitableColorings_eq_tameColorings hKeq1
    have hA_sub : tameColorings n K_eq t_eq (K_eq : ℝ) ⊆ tameColorings n K_eq
        (Real.sqrt ((2 + ε / 4) * Real.log (K_eq : ℝ) / q_M)) (2 * (K_eq : ℝ) / q_M) := by
      intro σ hσ; rw [tameColorings, Finset.mem_filter] at hσ ⊢
      have hL2_le : (K_eq : ℝ) ≤ 2 * (K_eq : ℝ) / q_M := by rw [le_div_iff₀ hqM_pos]; nlinarith only [hqM_le1, hKeq_pos]
      exact ⟨hσ.1, fun c => le_trans (hσ.2.1 c) ht_le, le_trans hσ.2.2 hL2_le⟩
    have hZeq_ge : Real.exp ((1 + 2 * δ) * s_eq) ≤ Z_eq_gnm n m' K_eq := by
      have hZpos : 0 < Z_eq_gnm n m' K_eq := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ω_val)
        (K_eq_gnm_spec (by omega) hm_lt.le hη_hi).2.2.1
      rw [← Real.exp_log hZpos]
      apply Real.exp_le_exp.mpr
      have hrew : (1 + 2 * δ) * s_eq = (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_eq : ℝ)) := by
        dsimp only [δ, s_eq]; ring
      rw [hrew]; exact hgood
    have hEZ_eq : gnmExp n m' (fun G => (coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G : ℝ)) / (K_eq.factorial : ℝ)
        = Z_eq_gnm n m' K_eq := by
      rw [← hA_eq, Z_eq_gnm_eq_div_factorial]; rfl
    have hEZ_ge1 : 1 ≤ gnmExp n m' (fun G => (coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G : ℝ)) / (K_eq.factorial : ℝ) := by
      rw [hEZ_eq]
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((1 + 2 * δ) * s_eq) := Real.exp_le_exp.mpr (by nlinarith only [hs_eq_lo, hlogn12, hδ_pos])
        _ ≤ _ := hZeq_ge
    have hsm := generic_subset_second_moment_unified_sharp hε0 hε2 hδ_pos hδ_le1
      hn hKeq1 hKeqn hm1 hm_lt hlogn_sharp hn001 hlog2_rpow hpM_lo hpM_hi hqs_sharp
      ht_nn ht_le hA_sub hEZ_ge1
    dsimp only at hsm
    have hδs_ge : 10 * Real.log (n : ℝ) ≤ δ * s_eq := by
      dsimp only [δ]; rw [one_div_mul_eq_div, le_div_iff₀ hsqrt_pos]
      have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hlogn_pos.le
      nlinarith only [hs_eq_lo, hsqrt_ge, hsq, hlogn_pos]
    have hR2_sm : ((K_eq.factorial : ℝ) / gnmExp n m' (fun G => (coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G : ℝ)))
        * (4 * Real.exp ((1 + δ) * s_eq)) ≤ 1 / Real.log (n : ℝ) := by
      have hinv : (K_eq.factorial : ℝ) / gnmExp n m' (fun G => (coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G : ℝ))
          ≤ Real.exp (-(1 + 2 * δ) * s_eq) := by
        have h1 : (Z_eq_gnm n m' K_eq)⁻¹ ≤ (Real.exp ((1 + 2 * δ) * s_eq))⁻¹ := inv_anti₀ (Real.exp_pos _) hZeq_ge
        rw [← hEZ_eq, inv_div, ← Real.exp_neg] at h1
        simpa only [show -((1 + 2 * δ) * s_eq) = -(1 + 2 * δ) * s_eq by ring] using h1
      have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp ((1 + δ) * s_eq))
      have hcomb : Real.exp (-(1 + 2 * δ) * s_eq) * (4 * Real.exp ((1 + δ) * s_eq))
          = 4 * Real.exp (-(δ * s_eq)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hcomb] at hmul
      have h4exp : 4 * Real.exp (-(δ * s_eq)) ≤ 1 / Real.log (n : ℝ) := by
        have h1 : -(δ * s_eq) ≤ -2 * Real.log (n : ℝ) := by linarith only [hδs_ge, hlogn12]
        have h2 : Real.exp (-(δ * s_eq)) ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
        have h3 : Real.exp (-2 * Real.log (n : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
          rw [show -2 * Real.log (n : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
            Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
        have h4 : 4 / (n : ℝ) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hlogn_pos, one_mul]
          have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hlog_le, hnR]
        linarith only [h2, h3, h4, show 4 * (1 / (n : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 by ring]
      exact le_trans hmul h4exp
    have hrat3 : gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ) ^ 2)
        / (gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
      have heq_cnt : ∀ G : SimpleGraph (Fin n),
          coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G = equitableColoringCount G K_eq := fun G => by
        rw [← hA_eq]; rfl
      simp_rw [heq_cnt] at hsm hR2_sm
      linarith only [hsm.2, hR2_sm, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]
    have hEpos : 0 < gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ)) := by
      have heq_cnt : ∀ G : SimpleGraph (Fin n),
          coloringSubsetCount (tameColorings n K_eq t_eq (K_eq : ℝ)) G = equitableColoringCount G K_eq := fun G => by
        rw [← hA_eq]; rfl
      simp_rw [heq_cnt] at hsm; exact hsm.1
    have hEX2_pos : 0 < gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hden_pos : (0 : ℝ) < ((n.choose 2).choose m' : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_lt.le)
      have hsum0 : ∑ G ∈ graphsWithEdges n m', (equitableColoringCount G K_eq : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hpz := gnmProb_equitableChromaticNumber_le_of_second_moment (n := n) (m := m') hKeq1 hEX2_pos
    have hinv : 1 / (1 + 3 / Real.log (n : ℝ))
        ≤ (gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ))) ^ 2
          / gnmExp n m' (fun G => (equitableColoringCount G K_eq : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hEX2_pos, one_mul]
      linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat3]
    have hsub : 1 - 3 / Real.log (n : ℝ) ≤ 1 / (1 + 3 / Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ (3 / Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hnn]
    exact le_trans hsub (le_trans hinv hpz)
  have hunion := gnmProb_union_le n m'
    (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G) (fun G => ¬ equitableChromaticNumber G ≤ (K_eq : ℕ∞))
  rw [gnmProb_compl hm_lt.le, gnmProb_compl hm_lt.le] at hunion
  have hmono : gnmProb n m' (fun G => equitableChromaticNumber G ≠ (K_eq : ℕ∞))
      ≤ gnmProb n m' (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G ∨ ¬ equitableChromaticNumber G ≤ (K_eq : ℕ∞)) :=
    gnmProb_mono n m' fun G hne => by
      by_contra h; push Not at h; exact hne (le_antisymm h.2 h.1)
  linarith only [hmono, hunion, hlo, hhi]

/-! ### Part 3: Explicit Bad Sets, Block Counting, Interior Block Width, and Theorems 1.1(b) & 1.4(b) in `G(n, m)` -/

/-- The full edge-count interval `I_n := [⌈ω₀(n) n^{4/3} (log n)^2⌉, ⌊((2 - ε) / log n) C(n, 2)⌋] ∩ ℤ`. -/
noncomputable def gnmInterval (ε : ℝ) (ω₀ : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Icc (Nat.ceil (ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2))
    (Nat.floor (((2 - ε) / Real.log (n : ℝ)) * (n.choose 2 : ℝ)))

/-- Explicit bad edge-count set `B_n ⊆ I_n` for `χ(G(n, m'))` (Theorem 1.1(b)). -/
noncomputable def badSetGnm (ε : ℝ) (ω₀ ω : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (gnmInterval ε ω₀ n).filter fun m' =>
    let K := K_gnm n m' (1 / ω n)
    Real.log (Z_all_gnm n m' K) < (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K : ℝ))

/-- Explicit bad edge-count set `B_n^eq ⊆ I_n` for `χ_eq(G(n, m'))` (Theorem 1.4(b) in `G(n, m)`). -/
noncomputable def badSetEqGnm (ε : ℝ) (ω₀ ω : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (gnmInterval ε ω₀ n).filter fun m' =>
    let K_eq := K_eq_gnm n m' (1 / ω n)
    Real.log (Z_eq_gnm n m' K_eq) < (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_eq : ℝ))

/-- Every edge count `m' ∈ gnmInterval ε ω₀ n` satisfies the standard uniform density bounds
once `ω₀ n ≥ 1` and `n` is large. -/
lemma mem_gnmInterval_bounds {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {ω₀ : ℕ → ℝ} {n m' : ℕ}
    (hn : 10000 ≤ n) (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hω0_ge1 : 1 ≤ ω₀ n) (hm' : m' ∈ gnmInterval ε ω₀ n) :
    1 ≤ m' ∧ m' < n.choose 2 ∧
    (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) / (n.choose 2 : ℝ) ∧
    (m' : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log (n : ℝ) ∧
    (m' : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
  rw [gnmInterval, Finset.mem_Icc] at hm'
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
  have hm_loR : ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hm'.1)
  have hm_hiR : (m' : ℝ) ≤ ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) :=
    le_trans (by exact_mod_cast hm'.2) (Nat.floor_le (by positivity))
  have hm1 : 1 ≤ m' := by
    have h1 : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have hn43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have hl1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have ha : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) := by nlinarith only [hω0_ge1, hn43]
      nlinarith only [ha, hl1]
    exact_mod_cast le_trans h1 hm_loR
  have hp_hi : (m' : ℝ) / (N : ℝ) ≤ (2 - ε) / Real.log (n : ℝ) := (div_le_iff₀ hN_pos).mpr hm_hiR
  have hp_hi2 : (m' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) :=
    le_trans hp_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hm_lt : m' < N := by
    have h1 : (m' : ℝ) / (N : ℝ) < 1 := by
      have h2 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
      linarith only [hp_hi, h2]
    exact_mod_cast (div_lt_one hN_pos).mp h1
  have hp_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m' : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * (N : ℝ)
        ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by positivity)
      rw [show (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 2)
          = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at ha
      exact ha
    have h2 : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2
        ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hω0_ge1, show (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
    linarith only [h1, h2, hm_loR]
  exact ⟨hm1, hm_lt, hp_lo, hp_hi, hp_hi2⟩

/-- **PER-BLOCK BAD-COUNT BOUND (BOTH `χ` AND `χ_eq`, ZERO `STEP_eq` NEEDED!):**
For any `k`, any `S ⊆ gnmInterval ε ω₀ n` whose elements all share threshold `k` (either `K_gnm = k`
or `K_eq_gnm = k`) and satisfy `log Z(m', k) < (1 + 2 / √(log n)) * (n / k)` and `Z(m', k) ≥ 1 / ω_val`:
`|S| ≤ (1 + 6 / √(log n)) * n`! -/
lemma bad_block_card_le_of_drop {n k : ℕ} {ω_val : ℝ} {S : Finset ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (_hkn : k ≤ n)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ))
    (hS_sub : ∀ m' ∈ S, equitableMonoPairs n k + m' ≤ n.choose 2)
    (hS_hi : ∀ m' ∈ S, Real.log (Z_all_gnm n m' k) < (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hS_lo : ∀ m' ∈ S, 1 / ω_val ≤ Z_all_gnm n m' k) :
    (S.card : ℝ) ≤ (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
  by_cases hne : S.Nonempty
  · set m_lo := S.min' hne
    set m_hi := S.max' hne
    have hmlo_mem : m_lo ∈ S := Finset.min'_mem S hne
    have hmhi_mem : m_hi ∈ S := Finset.max'_mem S hne
    have hle : m_lo ≤ m_hi := Finset.min'_le S m_hi hmhi_mem
    have hcard_le : S.card ≤ m_hi - m_lo + 1 := by
      have hsub : S ⊆ Finset.Icc m_lo m_hi := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
      calc S.card ≤ (Finset.Icc m_lo m_hi).card := Finset.card_le_card hsub
        _ = m_hi - m_lo + 1 := by rw [Nat.card_Icc]; omega
    set d := m_hi - m_lo
    have hadd : m_lo + d = m_hi := Nat.add_sub_cancel' hle
    have hdrop := (Z_all_and_eq_gnm_add_m_le (n := n) (k := k) (m := m_lo) (d := d)
      (by omega) hk1 (by rw [hadd]; exact hS_sub m_hi hmhi_mem)).1
    rw [hadd] at hdrop
    have hZhi_pos : 0 < Z_all_gnm n m_hi k := lt_of_lt_of_le (by positivity) (hS_lo m_hi hmhi_mem)
    have hZlo_pos : 0 < Z_all_gnm n m_lo k := lt_of_lt_of_le (by positivity) (hS_lo m_lo hmlo_mem)
    have hlog_drop := Real.log_le_log hZhi_pos hdrop
    rw [Real.log_mul (Real.exp_pos _).ne' hZlo_pos.ne', Real.log_exp] at hlog_drop
    have hlog_hi : -Real.log ω_val ≤ Real.log (Z_all_gnm n m_hi k) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ω_val) (hS_lo m_hi hmhi_mem)
      rwa [one_div, Real.log_inv] at h1
    have hlog_lo := hS_hi m_lo hmlo_mem
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by positivity) hlogn_pos.le]; norm_num; linarith only [hlogn12]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith only [hsqrt_ge]
    set s : ℝ := (n : ℝ) / (k : ℝ)
    have hs_pos : 0 < s := div_pos hn_pos hk_pos
    have hd_ineq : (d : ℝ) * ((s - 1) / (n : ℝ)) ≤ (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * s + Real.log ω_val := by
      linarith only [hlog_drop, hlog_hi, hlog_lo]
    -- Multiply by `k` (note `k * ((s - 1) / n) = (1 - 1 / s) / 1 = (s - 1) / s`):
    have hmulk := mul_le_mul_of_nonneg_left hd_ineq hk_pos.le
    have hlhs : (k : ℝ) * ((d : ℝ) * ((s - 1) / (n : ℝ))) = (d : ℝ) * (1 - 1 / s) := by
      dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
    have hrhs1 : (k : ℝ) * ((1 + 2 / Real.sqrt (Real.log (n : ℝ))) * s) = (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      dsimp only [s]; field_simp [hk_pos.ne']
    have hlogω_le : (k : ℝ) * Real.log ω_val ≤ (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have h1 : Real.log ω_val ≤ Real.log (n : ℝ) := le_trans (Real.log_le_self (by linarith only [hω_lo])) hω_hi
      have h2 : Real.log ω_val ≤ s / Real.sqrt (Real.log (n : ℝ)) := by
        rw [le_div_iff₀ hsqrt_pos]
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
        have hsr : 20 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by nlinarith only [hsq, hsqrt_ge]
        have h1' : Real.log ω_val * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        have h2' : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hsr, hlogn_pos]
        exact le_trans h1' (le_trans h2' hs_lo)
      have h3 := mul_le_mul_of_nonneg_left h2 hk_pos.le
      have hrw : (k : ℝ) * (s / Real.sqrt (Real.log (n : ℝ))) = (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
        dsimp only [s]; field_simp [hk_pos.ne', hsqrt_pos.ne']
      linarith only [h3, hrw]
    have h1s_ge : 1 - 1 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 - 1 / s := by
      have h1 : 1 / s ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by
        apply one_div_le_one_div_of_le hsqrt_pos
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
        have hsr : Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hsq, hsqrt_ge, hlogn12]
        exact le_trans hsr hs_lo
      linarith only [h1]
    have hd_mul : (d : ℝ) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) ≤ (1 + 3 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have h1 : (d : ℝ) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) ≤ (d : ℝ) * (1 - 1 / s) :=
        mul_le_mul_of_nonneg_left h1s_ge (Nat.cast_nonneg d)
      linarith only [h1, hmulk, hlhs, hrhs1, hlogω_le,
        show (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) + (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)
          = (1 + 3 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) by ring]
    have hd_ub : (d : ℝ) ≤ (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have hden_pos : 0 < 1 - 1 / Real.sqrt (Real.log (n : ℝ)) := by
        have : 1 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith only [hsqrt_ge]
        linarith only [this]
      have hprod : (1 + 3 / Real.sqrt (Real.log (n : ℝ))) ≤ (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) := by
        have hsq : 5 / (Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hsqrt_pos) hsqrt_pos]; nlinarith only [hsqrt_ge, hsqrt_pos]
        have hexp : (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (1 - 1 / Real.sqrt (Real.log (n : ℝ)))
            = 1 + 4 / Real.sqrt (Real.log (n : ℝ)) - 5 / (Real.sqrt (Real.log (n : ℝ))) ^ 2 := by ring
        linarith only [hexp, hsq, show (1 + 3 / Real.sqrt (Real.log (n : ℝ))) + 1 / Real.sqrt (Real.log (n : ℝ)) = 1 + 4 / Real.sqrt (Real.log (n : ℝ)) by ring]
      nlinarith only [hd_mul, hprod, hden_pos, hn_pos]
    have h1_le : (1 : ℝ) ≤ (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hsqrt_pos]
      have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        nlinarith [Real.mul_self_sqrt hlogn_pos.le, hsqrt_ge]
      exact le_trans hsq (Real.log_le_self hn_pos.le)
    have hcardR : (S.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith only [hcardR, hd_ub, h1_le,
      show (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) + (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)
        = (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) by ring]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Identical per-block bad-count bound for `Z_eq_gnm`! -/
lemma bad_block_card_le_of_drop_eq {n k : ℕ} {ω_val : ℝ} {S : Finset ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (_hkn : k ≤ n)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ))
    (hS_sub : ∀ m' ∈ S, equitableMonoPairs n k + m' ≤ n.choose 2)
    (hS_hi : ∀ m' ∈ S, Real.log (Z_eq_gnm n m' k) < (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hS_lo : ∀ m' ∈ S, 1 / ω_val ≤ Z_eq_gnm n m' k) :
    (S.card : ℝ) ≤ (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
  by_cases hne : S.Nonempty
  · set m_lo := S.min' hne
    set m_hi := S.max' hne
    have hmlo_mem : m_lo ∈ S := Finset.min'_mem S hne
    have hmhi_mem : m_hi ∈ S := Finset.max'_mem S hne
    have hle : m_lo ≤ m_hi := Finset.min'_le S m_hi hmhi_mem
    have hcard_le : S.card ≤ m_hi - m_lo + 1 := by
      have hsub : S ⊆ Finset.Icc m_lo m_hi := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
      calc S.card ≤ (Finset.Icc m_lo m_hi).card := Finset.card_le_card hsub
        _ = m_hi - m_lo + 1 := by rw [Nat.card_Icc]; omega
    set d := m_hi - m_lo
    have hadd : m_lo + d = m_hi := Nat.add_sub_cancel' hle
    have hdrop := (Z_all_and_eq_gnm_add_m_le (n := n) (k := k) (m := m_lo) (d := d)
      (by omega) hk1 (by rw [hadd]; exact hS_sub m_hi hmhi_mem)).2
    rw [hadd] at hdrop
    have hZhi_pos : 0 < Z_eq_gnm n m_hi k := lt_of_lt_of_le (by positivity) (hS_lo m_hi hmhi_mem)
    have hZlo_pos : 0 < Z_eq_gnm n m_lo k := lt_of_lt_of_le (by positivity) (hS_lo m_lo hmlo_mem)
    have hlog_drop := Real.log_le_log hZhi_pos hdrop
    rw [Real.log_mul (Real.exp_pos _).ne' hZlo_pos.ne', Real.log_exp] at hlog_drop
    have hlog_hi : -Real.log ω_val ≤ Real.log (Z_eq_gnm n m_hi k) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ω_val) (hS_lo m_hi hmhi_mem)
      rwa [one_div, Real.log_inv] at h1
    have hlog_lo := hS_hi m_lo hmlo_mem
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by positivity) hlogn_pos.le]; norm_num; linarith only [hlogn12]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith only [hsqrt_ge]
    set s : ℝ := (n : ℝ) / (k : ℝ)
    have hs_pos : 0 < s := div_pos hn_pos hk_pos
    have hd_ineq : (d : ℝ) * ((s - 1) / (n : ℝ)) ≤ (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * s + Real.log ω_val := by
      linarith only [hlog_drop, hlog_hi, hlog_lo]
    have hmulk := mul_le_mul_of_nonneg_left hd_ineq hk_pos.le
    have hlhs : (k : ℝ) * ((d : ℝ) * ((s - 1) / (n : ℝ))) = (d : ℝ) * (1 - 1 / s) := by
      dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
    have hrhs1 : (k : ℝ) * ((1 + 2 / Real.sqrt (Real.log (n : ℝ))) * s) = (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      dsimp only [s]; field_simp [hk_pos.ne']
    have hlogω_le : (k : ℝ) * Real.log ω_val ≤ (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have h1 : Real.log ω_val ≤ Real.log (n : ℝ) := le_trans (Real.log_le_self (by linarith only [hω_lo])) hω_hi
      have h2 : Real.log ω_val ≤ s / Real.sqrt (Real.log (n : ℝ)) := by
        rw [le_div_iff₀ hsqrt_pos]
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
        have hsr : 20 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by nlinarith only [hsq, hsqrt_ge]
        have h1' : Real.log ω_val * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        have h2' : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hsr, hlogn_pos]
        exact le_trans h1' (le_trans h2' hs_lo)
      have h3 := mul_le_mul_of_nonneg_left h2 hk_pos.le
      have hrw : (k : ℝ) * (s / Real.sqrt (Real.log (n : ℝ))) = (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
        dsimp only [s]; field_simp [hk_pos.ne', hsqrt_pos.ne']
      linarith only [h3, hrw]
    have h1s_ge : 1 - 1 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 - 1 / s := by
      have h1 : 1 / s ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by
        apply one_div_le_one_div_of_le hsqrt_pos
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
        have hsr : Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hsq, hsqrt_ge, hlogn12]
        exact le_trans hsr hs_lo
      linarith only [h1]
    have hd_mul : (d : ℝ) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) ≤ (1 + 3 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have h1 : (d : ℝ) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) ≤ (d : ℝ) * (1 - 1 / s) :=
        mul_le_mul_of_nonneg_left h1s_ge (Nat.cast_nonneg d)
      linarith only [h1, hmulk, hlhs, hrhs1, hlogω_le,
        show (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) + (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)
          = (1 + 3 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) by ring]
    have hd_ub : (d : ℝ) ≤ (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      have hden_pos : 0 < 1 - 1 / Real.sqrt (Real.log (n : ℝ)) := by
        have : 1 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith only [hsqrt_ge]
        linarith only [this]
      have hprod : (1 + 3 / Real.sqrt (Real.log (n : ℝ))) ≤ (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (1 - 1 / Real.sqrt (Real.log (n : ℝ))) := by
        have hsq : 5 / (Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hsqrt_pos) hsqrt_pos]; nlinarith only [hsqrt_ge, hsqrt_pos]
        have hexp : (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (1 - 1 / Real.sqrt (Real.log (n : ℝ)))
            = 1 + 4 / Real.sqrt (Real.log (n : ℝ)) - 5 / (Real.sqrt (Real.log (n : ℝ))) ^ 2 := by ring
        linarith only [hexp, hsq, show (1 + 3 / Real.sqrt (Real.log (n : ℝ))) + 1 / Real.sqrt (Real.log (n : ℝ)) = 1 + 4 / Real.sqrt (Real.log (n : ℝ)) by ring]
      nlinarith only [hd_mul, hprod, hden_pos, hn_pos]
    have h1_le : (1 : ℝ) ≤ (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hsqrt_pos]
      have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        nlinarith [Real.mul_self_sqrt hlogn_pos.le, hsqrt_ge]
      exact le_trans hsq (Real.log_le_self hn_pos.le)
    have hcardR : (S.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith only [hcardR, hd_ub, h1_le,
      show (1 + 5 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) + (1 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)
        = (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) by ring]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **INTERIOR BLOCK WIDTH LOWER BOUND FOR `χ` IN `G(n, m')`:**
For any subinterval `[m₁, m₂] ⊆ gnmInterval ε ω₀ n` and any strictly interior integer
`k ∈ (K(n, m₁), K(n, m₂))`, the block `I_k := [m₁, m₂].filter (K(n, m') = k)` satisfies
`(1 - 100 / Real.log n) * n * Real.log k ≤ |I_k|`! -/
lemma interior_block_card_ge_chi {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {ω₀ : ℕ → ℝ} {n m₁ m₂ k : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hω0_ge1 : 1 ≤ ω₀ n) (hω_lo : 4 ≤ ω_val) (hω_hi : ω_val ≤ Real.log (n : ℝ))
    (hm₁ : m₁ ∈ gnmInterval ε ω₀ n) (hm₂ : m₂ ∈ gnmInterval ε ω₀ n) (hm12 : m₁ ≤ m₂)
    (hk_gt : K_gnm n m₁ (1 / ω_val) < k) (hk_lt : k < K_gnm n m₂ (1 / ω_val)) :
    (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ)
      ≤ (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' (1 / ω_val) = k)).card : ℝ) := by
  set N := n.choose 2
  set η : ℝ := 1 / ω_val
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lo : 1 / Real.log (n : ℝ) ≤ η := one_div_le_one_div_of_le (by linarith only [hω_lo]) hω_hi
  have hη_hi : η ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  -- Define `m_a := max {m' ∈ [m₁, m₂] : K(n, m') < k}` and `m_b := min {m' ∈ [m₁, m₂] : k < K(n, m')}`!
  set S_lt := (Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η < k)
  set S_gt := (Finset.Icc m₁ m₂).filter (fun m' => k < K_gnm n m' η)
  have hSlt_ne : S_lt.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm12⟩, hk_gt⟩⟩
  have hSgt_ne : S_gt.Nonempty := ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm12, le_rfl⟩, hk_lt⟩⟩
  set m_a := S_lt.max' hSlt_ne
  set m_b := S_gt.min' hSgt_ne
  have hma_mem : m_a ∈ S_lt := Finset.max'_mem S_lt hSlt_ne
  have hmb_mem : m_b ∈ S_gt := Finset.min'_mem S_gt hSgt_ne
  have hma_Icc : m_a ∈ Finset.Icc m₁ m₂ := (Finset.mem_filter.mp hma_mem).1
  have hmb_Icc : m_b ∈ Finset.Icc m₁ m₂ := (Finset.mem_filter.mp hmb_mem).1
  have hma_K : K_gnm n m_a η < k := (Finset.mem_filter.mp hma_mem).2
  have hmb_K : k < K_gnm n m_b η := (Finset.mem_filter.mp hmb_mem).2
  have hma_in : m_a ∈ gnmInterval ε ω₀ n := by
    rw [gnmInterval, Finset.mem_Icc] at hm₁ hm₂ ⊢; rw [Finset.mem_Icc] at hma_Icc; omega
  have hmb_in : m_b ∈ gnmInterval ε ω₀ n := by
    rw [gnmInterval, Finset.mem_Icc] at hm₁ hm₂ ⊢; rw [Finset.mem_Icc] at hmb_Icc; omega
  obtain ⟨hma1, hma_lt, hpma_lo, hpma_hi, hpma_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_ge1 hma_in
  obtain ⟨hmb1, hmb_lt, hpmb_lo, hpmb_hi, hpmb_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_ge1 hmb_in
  have hm_ab : m_a < m_b := by
    by_contra hle; push Not at hle
    have hmono := K_gnm_monotone_m (by omega) hle hma_lt.le hη_hi
    omega
  -- Every `m' ∈ Ioo m_a m_b` has `K(n, m') = k`!
  have hIoo_sub : Finset.Ioo m_a m_b ⊆ (Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k) := by
    intro m' hm'
    rw [Finset.mem_Ioo] at hm'
    rw [Finset.mem_Icc] at hma_Icc hmb_Icc
    have hm'_Icc : m' ∈ Finset.Icc m₁ m₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.mem_filter.mpr ⟨hm'_Icc, ?_⟩
    have hnot_lt : ¬ K_gnm n m' η < k := fun h => by
      have := Finset.le_max' S_lt m' (Finset.mem_filter.mpr ⟨hm'_Icc, h⟩); omega
    have hnot_gt : ¬ k < K_gnm n m' η := fun h => by
      have := Finset.min'_le S_gt m' (Finset.mem_filter.mpr ⟨hm'_Icc, h⟩); omega
    omega
  have hcard_ge : m_b - m_a - 1 ≤ ((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card := by
    calc m_b - m_a - 1 = (Finset.Ioo m_a m_b).card := (Nat.card_Ioo m_a m_b).symm
      _ ≤ _ := Finset.card_le_card hIoo_sub
  -- Now bound `m_b - m_a` from below via `Z_all_gnm_multistep_lower` at `m_a` + tame reverse-drop `m_a → m_b`!
  -- Notice: at `m_a`, `K(n, m_a) ≤ k - 1`, so `η ≤ Z_all_gnm n m_a (K(n, m_a))`!
  -- Wait: `m_a + 1` has `K(n, m_a + 1) ≥ k`, so `K(n, m_a)` is close to `k`! Even simpler: let `K_a := K_gnm n m_a η`.
  -- Since `K_a < k` and `m_a + 1 ≤ m_b`, we have `K_a ≤ k - 1`, and wait: could `k - K_a ≥ 2`?
  -- By `Z_all_gnm_multistep_lower` at `k_base = K_a` and `d = k - K_a ≥ 1`, we STILL get `Z_all(m_a, k) ≥ Z_all(m_a, K_a) * exp(d * (1 - 20/log k) * (n / k) * log k - 3 log n)`!
  -- Wait: we only need `|q_{m_a} * (n / k) - 2 * log k| ≤ 1 / 100` to apply `Z_all_gnm_multistep_lower` at `k`!
  -- Why is `|q_{m_a} * (n / k) - 2 * log k| ≤ 1 / 100`?
  -- Because `K_a = K(n, m_a) < k ≤ K(n, m_a + 1)` (Wait: `m_a + 1` satisfies `K(n, m_a + 1) ≥ k`, and `m_a + 1` has `p_{m_a+1} = p_{m_a} + 1/N`, so `K(n, m_a + 1)` and `K(n, m_a)` BOTH have `|q_{m_a} * (n / K) - 2 * log K| ≤ 300 / log n`!!).
  -- Let's check: `m_a + 1 ≤ m_b`, so `m_a + 1 ∈ gnmInterval ε ω₀ n`!
  have hma1_in : m_a + 1 ∈ gnmInterval ε ω₀ n := by
    rw [gnmInterval, Finset.mem_Icc] at hma_in hmb_in ⊢; omega
  have hK_ma1_ge : k ≤ K_gnm n (m_a + 1) η := by
    by_contra hlt; push Not at hlt
    rw [Finset.mem_Icc] at hma_Icc hmb_Icc
    have hmem : m_a + 1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
    have := Finset.le_max' S_lt (m_a + 1) hmem; omega
  obtain ⟨hma1_1, hma1_lt, hpma1_lo, hpma1_hi, hpma1_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_ge1 hma1_in
  have hpma_hi3 : (m_a : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpma_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hpma1_hi3 : ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpma1_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc_a := threshold_qs_sharp_location hn hma1 hma_lt hlogn12 hn001 hpma_lo hpma_hi3 hη_lo hη_hi
  have hloc_a1 := threshold_qs_sharp_location hn hma1_1 hma1_lt hlogn12 hn001 hpma1_lo hpma1_hi3 hη_lo hη_hi
  dsimp only at hloc_a hloc_a1
  set K_a := K_gnm n m_a η
  set K_a1 := K_gnm n (m_a + 1) η
  set q_a : ℝ := -Real.log (1 - (m_a : ℝ) / (N : ℝ))
  set q_a1 : ℝ := -Real.log (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ))
  have hKa1_le_n : K_a1 ≤ n := le_trans hloc_a1.2.2.1 hloc_a1.2.2.2.1
  have hkn : k ≤ n := le_trans hK_ma1_ge hKa1_le_n
  have hKa_1 : 1 ≤ K_a := by have := hloc_a.2.1; omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hKa_pos : (0 : ℝ) < (K_a : ℝ) := Nat.cast_pos.mpr hKa_1
  have hKa1_pos : (0 : ℝ) < (K_a1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lo_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hloc_a.1 (by exact_mod_cast hma_K.le)
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo_n13; rwa [Real.log_rpow hn_pos] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  -- Sandwiched `q_a * (n / k)` between `K_a` and `K_a1`:
  have hqa_le_qa1 : q_a ≤ q_a1 := by
    dsimp only [q_a, q_a1]
    have h1 : (m_a : ℝ) / (N : ℝ) ≤ ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m_a) hN_pos.le
    have h2 : 0 < 1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) := by
      have : ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hma1_lt)
      linarith
    linarith [Real.log_le_log h2 (by linarith only [h1] : 1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 - (m_a : ℝ) / (N : ℝ))]
  have hqa1_sub_qa : q_a1 - q_a ≤ 2 / (N : ℝ) := by
    dsimp only [q_a, q_a1]
    have hpa1_sm : ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 :=
      le_trans hpma1_hi3 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have h1 : 1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) ≥ 1 / 2 := by linarith only [hpa1_sm]
    have hdiff : (1 - (m_a : ℝ) / (N : ℝ)) / (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 + (1 / (N : ℝ)) / (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have hne : 1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) ≠ 0 := by linarith only [h1]
      have hnum : 1 - (m_a : ℝ) / (N : ℝ) = (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) + 1 / (N : ℝ) := by
        push_cast; ring
      rw [hnum, add_div, div_self hne]
    have hlog_eq : -Real.log (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) - (-Real.log (1 - (m_a : ℝ) / (N : ℝ)))
        = Real.log ((1 - (m_a : ℝ) / (N : ℝ)) / (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      rw [Real.log_div (by linarith only [h1, show (m_a : ℝ) / (N : ℝ) ≤ ((m_a + 1 : ℕ) : ℝ) / (N : ℝ) from div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m_a) hN_pos.le]) (by linarith only [h1])]; ring
    rw [hlog_eq, hdiff]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + (1 / (N : ℝ)) / (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) by positivity)
    have hfrac : (1 / (N : ℝ)) / (1 - ((m_a + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [h1]) hN_pos]; rw [one_div_mul_cancel hN_pos.ne']; linarith only [h1]
    linarith only [hle, hfrac]
  have hqa_pos : 0 < q_a := by
    dsimp only [q_a]
    have hp1 : (m_a : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hma_lt)
    linarith only [log_one_sub_le hp1, div_pos (Nat.cast_pos.mpr hma1) hN_pos]
  have hqs_k_close : |q_a * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hlo1 : q_a * ((n : ℝ) / (k : ℝ)) ≤ q_a * ((n : ℝ) / (K_a : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hKa_pos (by exact_mod_cast hma_K.le)) hqa_pos.le
    have hlo2 : 2 * Real.log (K_a : ℝ) ≤ 2 * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hKa_pos (by exact_mod_cast hma_K.le)) (by norm_num)
    have hhi1 : q_a1 * ((n : ℝ) / (K_a1 : ℝ)) ≤ q_a1 * ((n : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast hK_ma1_ge)) (by linarith only [hqa_pos, hqa_le_qa1])
    have hhi2 : 2 * Real.log (k : ℝ) ≤ 2 * Real.log (K_a1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hk_pos (by exact_mod_cast hK_ma1_ge)) (by norm_num)
    have hdiff_s : (q_a1 - q_a) * ((n : ℝ) / (k : ℝ)) ≤ 1 / 1000 := by
      have h1 : (q_a1 - q_a) * ((n : ℝ) / (k : ℝ)) ≤ (2 / (N : ℝ)) * (n : ℝ) := by
        have hnk : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast hk1)
        exact mul_le_mul hqa1_sub_qa hnk (by positivity) (by positivity)
      have h2 : (2 / (N : ℝ)) * (n : ℝ) ≤ 8 / (n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hn_pos]
      have h3 : 8 / (n : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      linarith only [h1, h2, h3]
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    have hKa_q := abs_le.mp hloc_a.2.2.2.2.2.1
    have hKa1_q := abs_le.mp hloc_a1.2.2.2.2.2.1
    rw [abs_le]; constructor
    · linarith only [hhi1, hhi2, hKa1_q.1, hdiff_s, h200]
    · linarith only [hlo1, hlo2, hKa_q.2, h200]
  -- Step 1: Lower bound `Z_all_gnm n m_a k` via `Z_all_gnm_multistep_lower` from `K_a` to `k = K_a + (k - K_a)`!
  set d_k := k - K_a
  have hdk1 : 1 ≤ d_k := by omega
  have hKa_add : K_a + d_k = k := Nat.add_sub_cancel' hma_K.le
  have hms := Z_all_gnm_multistep_lower hn hKa_1 hdk1 (by rw [hKa_add]; exact hkn) hma1 hma_lt hlogn12 hn001
    hpma_lo hpma_hi3 (by rw [hKa_add]; exact hqs_k_close)
  rw [hKa_add] at hms
  have hZa_ge : η ≤ Z_all_gnm n m_a K_a := (K_gnm_spec (by omega) hma_lt.le hη_hi).2.2.1
  have hZ_ma_k_ge : η * Real.exp ((1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ))
      ≤ Z_all_gnm n m_a k := by
    have hd1_R : (1 : ℝ) ≤ (d_k : ℝ) := by exact_mod_cast hdk1
    have h1 : (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)
        ≤ (d_k : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ) := by
      have hpos : 0 ≤ (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) := by
        have h20 : 20 / Real.log (k : ℝ) ≤ 1 := by rw [div_le_one hlogk_pos]; linarith only [hlogk_ge3, hlogn12]
        have : 0 ≤ 1 - 20 / Real.log (k : ℝ) := by linarith only [h20]
        positivity
      nlinarith only [hd1_R, hpos]
    have hZa_nn : 0 ≤ Z_all_gnm n m_a K_a := by
      rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul hZa_ge (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hZa_nn) hms.2
  -- Step 2: Reverse-drop `m_a → m_b` on `T := tameColorings n k t_cap L2_cap`!
  have htm := tame_mass_half_of_qs_close hε0 hε2 hn hk1 hkn hma1 hma_lt hlogn hn001 hpma_lo hpma_hi2 hqs_k_close
  dsimp only at htm
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_a)
  set L2_cap : ℝ := 2 * (k : ℝ) / q_a
  set T := tameColorings n k t_cap L2_cap
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s :=
    le_trans hloc_a1.2.2.2.2.1 (div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast le_trans hK_ma1_ge hloc_a1.2.2.1))
  set F_max : ℕ := Nat.ceil ((n : ℝ) * s / 2 + (k : ℝ) / q_a)
  have hF_le_T : ∀ σ ∈ T, ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 ≤ F_max := by
    intro σ hσ
    have hL2 := (Finset.mem_filter.mp hσ).2.2
    have h2F : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
        = (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2) + (n : ℝ) * (s - 1) := by
      have h1 : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
          = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) := by
        have hnat : 2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n
            = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := by
          have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := sum_card_colorClassFinset σ
          calc 2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n
              = (∑ c : Fin k, 2 * (colorClassFinset σ c).card.choose 2) + ∑ c : Fin k, (colorClassFinset σ c).card := by rw [Finset.mul_sum, hsum]
            _ = ∑ c : Fin k, (2 * (colorClassFinset σ c).card.choose 2 + (colorClassFinset σ c).card) := by rw [← Finset.sum_add_distrib]
            _ = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := Finset.sum_congr rfl fun c _ => by
                  have hch : 2 * (colorClassFinset σ c).card.choose 2 = (colorClassFinset σ c).card * ((colorClassFinset σ c).card - 1) := by
                    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
                  rw [hch]; cases (colorClassFinset σ c).card with | zero => simp | succ m => simp; ring
        have hR : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ) + (n : ℝ)
            = ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
          have h' : ((2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n : ℕ) : ℝ)
              = ((∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at h'; simp_rw [← sq] at h'; simpa only [Nat.cast_sum] using h'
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
    have hleR : ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * s / 2 + (k : ℝ) / q_a := by
      have hL2' : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_a := hL2
      linarith only [h2F, hL2', hn_pos, show 2 * (k : ℝ) / q_a = 2 * ((k : ℝ) / q_a) by ring]
    exact_mod_cast le_trans hleR (Nat.le_ceil ((n : ℝ) * s / 2 + (k : ℝ) / q_a))
  have hkq_le : (k : ℝ) / q_a ≤ (n : ℝ) * s / (Real.log (n : ℝ)) := by
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_a * s := by linarith only [(abs_le.mp hqs_k_close).1, hlogk_ge3, hlogn12]
    have h1 : (k : ℝ) / q_a = (n : ℝ) * s / (q_a * s ^ 2) := by dsimp only [s]; field_simp [hqa_pos.ne', hk_pos.ne', hn_pos.ne']
    rw [h1]
    refine div_le_div_of_nonneg_left (by positivity) hlogn_pos ?_
    have hsq : q_a * s ^ 2 = (q_a * s) * s := by ring
    rw [hsq]; nlinarith only [hqs_ge, hs_lo, hlogn12]
  have hFmax_le : (F_max : ℝ) ≤ (1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
    have h1 : (F_max : ℝ) < (n : ℝ) * s / 2 + (k : ℝ) / q_a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
      rw [one_div_mul_eq_div, one_le_div hlogn_pos]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hs_lo, hlogn12, hnR]
    linarith only [h1, hkq_le, h1_le,
      show (1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2)
        = (n : ℝ) * s / 2 + (n : ℝ) * s / Real.log (n : ℝ) + (1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) by ring]
  have hFmax_N8 : (F_max : ℝ) ≤ (N : ℝ) / 8 := by
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by
      have h1 : (1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
      exact le_trans h1 hk_lo_n13
    have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    have h3l : 3 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
    have hF_ns : (F_max : ℝ) ≤ (n : ℝ) * s := by
      have hns_nn : 0 ≤ (n : ℝ) * s / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right (show 1 + 3 / Real.log (n : ℝ) ≤ 2 by linarith only [h3l]) hns_nn
      linarith only [hFmax_le, h1]
    nlinarith only [hF_ns, hs_n, hN_ge, hn_pos]
  have hmb_N8 : (m_b : ℝ) ≤ (N : ℝ) / 8 := by
    have hp8 : (m_b : ℝ) / (N : ℝ) ≤ 1 / 8 :=
      le_trans hpmb_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
    linarith only [(div_le_iff₀ hN_pos).mp hp8]
  set d_m := m_b - m_a
  have hma_add : m_a + d_m = m_b := Nat.add_sub_cancel' hm_ab.le
  have hFmb : F_max + (m_a + d_m) ≤ N := by
    rw [hma_add]
    exact_mod_cast (show ((F_max + m_b : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFmax_N8, hmb_N8, hN_pos])
  have hrev := gnmExp_coloringSubsetCount_add_m_ge (n := n) (k := k) (m := m_a) (d := d_m) T hF_le_T hFmb
  rw [hma_add] at hrev
  have hZmb_ge : (1 / 2 : ℝ) * (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m * Z_all_gnm n m_a k ≤ Z_all_gnm n m_b k := by
    have h1 : gnmExp n m_b (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n m_b k := by
      rw [Z_all_gnm_eq_div_factorial, gnmExp_coloringSubsetCount, gnmExp_card_coloring]
      exact div_le_div_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (Nat.cast_nonneg _)
    have h2 : (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m
          * (gnmExp n m_a (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ))
        ≤ gnmExp n m_b (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hrev (Nat.cast_nonneg _)
    have hbase_nn : 0 ≤ 1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N - m_b : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m_b by omega)
      rw [sub_nonneg, div_le_one hpos]; exact_mod_cast (show F_max ≤ N - m_b by omega)
    have h3 : (1 / 2 : ℝ) * (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m * Z_all_gnm n m_a k
        ≤ (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m
          * (gnmExp n m_a (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ)) := by
      rw [show (1 / 2 : ℝ) * (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m * Z_all_gnm n m_a k
          = (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m * ((1 / 2 : ℝ) * Z_all_gnm n m_a k) by ring]
      exact mul_le_mul_of_nonneg_left htm.2.2 (pow_nonneg hbase_nn d_m)
    exact le_trans h3 (le_trans h2 h1)
  -- Upper bound `F_max / (N - m_b) ≤ (1 + 10 / log n) / k`:
  have hNmb_ge : (1 - 3 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ ((N - m_b : ℕ) : ℝ) := by
    have hN_lb : (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) = (N : ℝ) := by
      rw [choose_two_cast]; field_simp [hn_pos.ne']
    have hmb_ub : (m_b : ℝ) ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) := by
      have h1 : (m_b : ℝ) / (N : ℝ) ≤ 2 / Real.log (n : ℝ) :=
        le_trans hpmb_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
      exact (div_le_iff₀ hN_pos).mp h1
    have h1n_log : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos (Real.log_le_self hn_pos.le)
    rw [Nat.cast_sub hmb_lt.le]
    have h1 : (1 - 2 / Real.log (n : ℝ)) * (N : ℝ) ≤ (N : ℝ) - (m_b : ℝ) := by linarith only [hmb_ub]
    have h2 : (1 - 3 / Real.log (n : ℝ)) ≤ (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
      have hprod : 0 ≤ (2 / Real.log (n : ℝ)) * (1 / (n : ℝ)) := by positivity
      have hexp : (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / (n : ℝ))
          = 1 - 2 / Real.log (n : ℝ) - 1 / (n : ℝ) + (2 / Real.log (n : ℝ)) * (1 / (n : ℝ)) := by ring
      linarith only [hexp, h1n_log, hprod, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
    rw [← hN_lb] at h1 ⊢
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
    rw [mul_assoc] at h3; exact le_trans h3 h1
  have hfrac_ub : (F_max : ℝ) / ((N - m_b : ℕ) : ℝ) ≤ (1 + 10 / Real.log (n : ℝ)) / (k : ℝ) := by
    have hpos : 0 < (1 - 3 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
      have : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have : 0 < 1 - 3 / Real.log (n : ℝ) := by linarith only [this]
      positivity
    have h1 : (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)
        ≤ ((1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2)) / ((1 - 3 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2)) :=
      div_le_div₀ (by positivity) hFmax_le hpos hNmb_ge
    have hrew : ((1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2)) / ((1 - 3 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        = ((1 + 3 / Real.log (n : ℝ)) / (1 - 3 / Real.log (n : ℝ))) / (k : ℝ) := by
      dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne', show 1 - 3 / Real.log (n : ℝ) ≠ 0 by
        have : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
        linarith]
    rw [hrew] at h1
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ hk_pos.le)
    have hden_pos : 0 < 1 - 3 / Real.log (n : ℝ) := by
      have : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      linarith only [this]
    rw [div_le_iff₀ hden_pos]
    have h30 : 30 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
    have hexp : (1 + 10 / Real.log (n : ℝ)) * (1 - 3 / Real.log (n : ℝ))
        = 1 + 7 / Real.log (n : ℝ) - 30 / (Real.log (n : ℝ)) ^ 2 := by ring
    linarith only [hexp, h30, show (0 : ℝ) ≤ 3 / Real.log (n : ℝ) by positivity,
      show 1 + 3 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) + 3 / Real.log (n : ℝ) = 1 + 7 / Real.log (n : ℝ) by ring]
  have h1_sub_ge : Real.exp (-(1 + 12 / Real.log (n : ℝ)) / (k : ℝ)) ≤ 1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ) := by
    set u := (1 + 10 / Real.log (n : ℝ)) / (k : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hu_le : u ≤ 1 / 2 := by
      dsimp only [u]; rw [div_le_iff₀ hk_pos]
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
        have h1 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
        exact le_trans h1 hk_lo_n13
      linarith only [h10, hk10]
    have hquad := le_log_one_sub_quad hu_nn hu_le
    have hu2_le : u ^ 2 ≤ (2 / Real.log (n : ℝ)) / (k : ℝ) := by
      have hk_ge_log : 2 * Real.log (n : ℝ) ≤ (k : ℝ) := by
        have h1 : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have hb : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
            rw [Real.log_rpow hn_pos] at h; linarith
          have hc : (12 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
          have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hb, hc, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
        exact le_trans h1 hk_lo_n13
      have h10 : 1 + 10 / Real.log (n : ℝ) ≤ 2 := by
        have : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [this]
      have hu_le2 : u ≤ 2 / (k : ℝ) := div_le_div_of_nonneg_right h10 hk_pos.le
      have hsq : u ^ 2 ≤ (2 : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        calc u ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ hu_nn hu_le2 2
          _ = (2 : ℝ) ^ 2 / (k : ℝ) ^ 2 := div_pow _ _ _
      have h4 : (2 : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ (2 / Real.log (n : ℝ)) / (k : ℝ) := by
        rw [div_div, div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by positivity)]
        nlinarith only [hk_ge_log, hk_pos]
      exact le_trans hsq h4
    have hexp_le : Real.exp (-u - u ^ 2) ≤ 1 - u := by
      have := Real.exp_le_exp.mpr hquad
      rwa [Real.exp_log (by linarith only [hu_le])] at this
    have harg : -(1 + 12 / Real.log (n : ℝ)) / (k : ℝ) ≤ -u - u ^ 2 := by
      dsimp only [u]
      linarith only [hu2_le, show -(1 + 12 / Real.log (n : ℝ)) / (k : ℝ)
        = -((1 + 10 / Real.log (n : ℝ)) / (k : ℝ)) - (2 / Real.log (n : ℝ)) / (k : ℝ) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) (le_trans hexp_le (by linarith only [hfrac_ub]))
  -- Combine `Z_all(m_b, k) < η` (since `k < K(n, m_b)`) with `Z_all(m_b, k) ≥ (1/2) * exp(-d_m * (1 + 12/log n) / k) * Z_all(m_a, k)`:
  have hZmb_lt : Z_all_gnm n m_b k < η := (K_gnm_spec (by omega) hmb_lt.le hη_hi).2.2.2 k hk1 hmb_K
  have hpow_ge : Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)))
      ≤ (1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ)) ^ d_m := by
    calc Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)))
        = (Real.exp (-(1 + 12 / Real.log (n : ℝ)) / (k : ℝ))) ^ d_m := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1_sub_ge d_m
  have hcomb : (1 / 2 : ℝ) * Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)))
        * (η * Real.exp ((1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)))
      < η := by
    have hbase_nn : 0 ≤ 1 - (F_max : ℝ) / ((N - m_b : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N - m_b : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m_b by omega)
      rw [sub_nonneg, div_le_one hpos]; exact_mod_cast (show F_max ≤ N - m_b by omega)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)) hZ_ma_k_ge
      (by positivity) (mul_nonneg (by norm_num) (pow_nonneg hbase_nn d_m))
    exact lt_of_le_of_lt (le_trans h1 hZmb_ge) hZmb_lt
  have hcomb' : Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ))
        + (1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ))
      < 2 := by
    have h1 : Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ))
          + (1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)) * η
        < 2 * η := by
      have heq : (1 / 2 : ℝ) * Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)))
            * (η * Real.exp ((1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)))
          = (1 / 2 : ℝ) * (Real.exp (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ))
            + (1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)) * η) := by
        rw [show -(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ))
            + (1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)
          = (-(d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)))
            + ((1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)) by ring, Real.exp_add]; ring
      linarith only [hcomb, heq]
    exact lt_of_mul_lt_mul_right h1 hη_pos.le
  have hlog_ineq : (1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ) - Real.log 2
      ≤ (d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos _) hcomb'
    rw [Real.log_exp] at this; linarith only [this]
  -- Multiply by `k` and divide by `1 + 12 / log n`:
  have hmulk := mul_le_mul_of_nonneg_left hlog_ineq hk_pos.le
  have hrhs_k : (k : ℝ) * ((d_m : ℝ) * ((1 + 12 / Real.log (n : ℝ)) / (k : ℝ))) = (d_m : ℝ) * (1 + 12 / Real.log (n : ℝ)) := by
    field_simp [hk_pos.ne']
  have hlhs_k : (1 - 80 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ)
      ≤ (k : ℝ) * ((1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ) - 3 * Real.log (n : ℝ) - Real.log 2) := by
    have h20 : 20 / Real.log (k : ℝ) ≤ 60 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hlogk_pos hlogn_pos]; linarith only [hlogk_ge3]
    have h1 : (k : ℝ) * ((1 - 20 / Real.log (k : ℝ)) * s * Real.log (k : ℝ))
        = (1 - 20 / Real.log (k : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
    have h2 : (k : ℝ) * (3 * Real.log (n : ℝ) + Real.log 2) ≤ (20 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h3r : 3 * Real.log (n : ℝ) + Real.log 2 ≤ 4 * Real.log (n : ℝ) := by linarith only [hlog2, hlogn12]
      have hks : (k : ℝ) * (4 * Real.log (n : ℝ)) ≤ (20 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by
        have hks1 : (4 * Real.log (n : ℝ)) ≤ (20 / Real.log (n : ℝ)) * s * Real.log (k : ℝ) := by
          have ha : (20 / Real.log (n : ℝ)) * s ≥ Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hs_lo (show 0 ≤ 20 / Real.log (n : ℝ) by positivity)
            have hrw : (20 / Real.log (n : ℝ)) * ((1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) = Real.log (n : ℝ) := by field_simp [hlogn_pos.ne']
            linarith only [this, hrw]
          nlinarith only [ha, hlogk_ge3, hlogn12]
        have hm := mul_le_mul_of_nonneg_left hks1 hk_pos.le
        have hrw : (k : ℝ) * ((20 / Real.log (n : ℝ)) * s * Real.log (k : ℝ)) = (20 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by
          dsimp only [s]; field_simp [hk_pos.ne']
        linarith only [hm, hrw]
      nlinarith only [h3r, hks, hk_pos]
    have h3 : (1 - 60 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) ≤ (1 - 20 / Real.log (k : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 60 / Real.log (n : ℝ) ≤ 1 - 20 / Real.log (k : ℝ) by linarith only [h20]) (show 0 ≤ (n : ℝ) * Real.log (k : ℝ) by positivity)
      linarith only [this]
    linarith only [h1, h2, h3,
      show (1 - 60 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) - (20 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ)
        = (1 - 80 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) by ring]
  have hdm_ge : (1 - 95 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) ≤ (d_m : ℝ) := by
    have hprod : (1 - 95 / Real.log (n : ℝ)) * (1 + 12 / Real.log (n : ℝ)) ≤ 1 - 80 / Real.log (n : ℝ) := by
      have hexp : (1 - 95 / Real.log (n : ℝ)) * (1 + 12 / Real.log (n : ℝ))
          = 1 - 83 / Real.log (n : ℝ) - 1140 / (Real.log (n : ℝ)) ^ 2 := by ring
      have hnn : 0 ≤ 1140 / (Real.log (n : ℝ)) ^ 2 := by positivity
      have h3 : 0 ≤ 3 / Real.log (n : ℝ) := by positivity
      linarith only [hexp, hnn, h3, show 1 - 83 / Real.log (n : ℝ) + 3 / Real.log (n : ℝ) = 1 - 80 / Real.log (n : ℝ) by ring]
    have h1 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ (n : ℝ) * Real.log (k : ℝ) by positivity)
    have hpos12 : 0 < 1 + 12 / Real.log (n : ℝ) := by positivity
    nlinarith only [h1, hlhs_k, hmulk, hrhs_k, hpos12]
  have h1_le : (1 : ℝ) ≤ (5 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) := by
    have h1 : (5 / Real.log (n : ℝ)) * Real.log (k : ℝ) ≥ 5 / 3 := by
      have := mul_le_mul_of_nonneg_left hlogk_ge3 (show 0 ≤ 5 / Real.log (n : ℝ) by positivity)
      have hrw : (5 / Real.log (n : ℝ)) * ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 5 / 3 := by field_simp [hlogn_pos.ne']
      linarith only [this, hrw]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [h1, hnR]
  have hcardR : (d_m : ℝ) - 1 ≤ (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by
    have h1 : (m_b - m_a - 1 : ℕ) ≤ ((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card := hcard_ge
    have h1R : ((m_b - m_a - 1 : ℕ) : ℝ) ≤ (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by exact_mod_cast h1
    rw [show m_b - m_a = d_m from rfl] at h1R
    rw [Nat.cast_sub (show 1 ≤ d_m by omega)] at h1R; push_cast at h1R; exact h1R
  linarith only [hcardR, hdm_ge, h1_le,
    show (1 - 95 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) - (5 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ)
      = (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (k : ℝ) by ring]

/-- **THEOREM 1.1(b) — ALMOST-EVERYWHERE ONE-POINT CONCENTRATION IN `G(n, m')` (GLOBAL + LOCAL):**
For every `ε ∈ (0, 2)`, every `ω₀(n) → ∞` with `ω₀(n) * n^{-2/3} * (log n)^3 → 0`, and every
`ω(n) → ∞` with `ω(n) ≤ log n`, the explicit bad set `B_n := badSetGnm ε ω₀ ω n ⊆ I_n := gnmInterval ε ω₀ n`
satisfies:
1. Uniform one-point concentration outside `B_n`:
   `sSup { P(χ(G(n, m')) ≠ K(n, m')) : m' ∈ I_n \ B_n } → 0` as `n → ∞`,
2. Global bad-density upper bound: for every `δ > 0`, eventually `|B_n| / |I_n| ≤ (1 + δ) / log n`,
3. Uniform local subinterval bad-density upper bound: for every `δ > 0`, eventually for EVERY
   subinterval `[m₁, m₂] ⊆ I_n` with `m₂ - m₁ ≥ (10 / δ) * n * log n`,
   `|B_n ∩ [m₁, m₂]| / (m₂ - m₁) ≤ (1 + δ) / log K(n, m₁)`! -/
theorem main_thm_1_1b_gnm_ae_one_point {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (ω₀ ω : ℕ → ℝ)
    (hω0_top : Tendsto ω₀ atTop atTop)
    (hω0_small : Tendsto (fun n : ℕ => ω₀ n * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 3) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ => sSup {r : ℝ | ∃ m' ∈ gnmInterval ε ω₀ n \ badSetGnm ε ω₀ ω n,
        r = gnmProb n m' (fun G => G.chromaticNumber ≠ (K_gnm n m' (1 / ω n) : ℕ∞))})
      atTop (nhds 0) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((badSetGnm ε ω₀ ω n).card : ℝ) / ((gnmInterval ε ω₀ n).card : ℝ) ≤ (1 + δ) / Real.log (n : ℝ)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ m₁ ∈ gnmInterval ε ω₀ n, ∀ m₂ ∈ gnmInterval ε ω₀ n, m₁ ≤ m₂ →
        (10 / δ) * (n : ℝ) * Real.log (n : ℝ) ≤ ((m₂ - m₁ : ℕ) : ℝ) →
        (((badSetGnm ε ω₀ ω n) ∩ Finset.Icc m₁ m₂).card : ℝ) / ((m₂ - m₁ : ℕ) : ℝ)
          ≤ (1 + δ) / Real.log ((K_gnm n m₁ (1 / ω n) : ℕ) : ℝ)) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Uniform `sSup → 0`!
    have herr_lim : Tendsto (fun n : ℕ => 1 / ω n + 3 / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
      have h2 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim ?_ ?_
    · filter_upwards with n
      apply Real.sSup_nonneg; rintro r ⟨m', _, rfl⟩; exact gnmProb_nonneg n m' _
    · filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev,
        hω0_top.eventually_ge_atTop (1 : ℝ), hω_top.eventually_ge_atTop (4 : ℝ), hω_ub] with
        n hn hlog hn001 hlog2r hω0_1 hω4 hωhi
      have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
        (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp hlog2r
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
      apply Real.sSup_le ?_ (by positivity)
      rintro r ⟨m', hm', rfl⟩
      rw [Finset.mem_sdiff] at hm'
      have hgood : (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_gnm n m' (1 / ω n) : ℝ))
          ≤ Real.log (Z_all_gnm n m' (K_gnm n m' (1 / ω n))) := by
        by_contra hlt; push Not at hlt
        exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, hlt⟩)
      obtain ⟨hm1, hm_lt, hp_lo, _, hp_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'.1
      exact gnm_one_point_chi_of_log_ge hε0 hε2 hn hm1 hm_lt hlog hn001 hlog2 hp_lo hp_hi2 hω4 hωhi hgood
  · -- Part 2: Global bad density `|B_n| / |I_n| ≤ (1 + δ) / log n`!
    intro δ hδ
    set δ' := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
    have hδ'_leδ : δ' ≤ δ := min_le_left _ _
    have hsqrt_big : ∀ᶠ n : ℕ in atTop, 200 / δ' ≤ Real.sqrt (Real.log (n : ℝ)) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_nat_atTop).eventually_ge_atTop (200 / δ')
        |>.mono fun n h => by dsimp only [Function.comp_apply] at h; rwa [← Real.sqrt_eq_rpow] at h
    have hloglog_lim : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa [pow_one, one_mul, add_zero] using h
      exact h'.comp tendsto_log_nat_atTop
    have hconst_log : ∀ᶠ n : ℕ in atTop, 100 * (Real.log (10 / (2 - ε)) + 1000) / δ' ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hω0_top.eventually_ge_atTop (1 : ℝ),
      hω0_small.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 - ε) * δ' / 200)),
      hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hsqrt_big, hconst_log,
      hloglog_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ' / 100))] with
      n hn hlog hn001 hω0_1 hω0_sm hω4 hωhi hsqrt_b hclog hll
    have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set N := n.choose 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    set m_min := Nat.ceil (ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2)
    set m_max := Nat.floor (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ))
    have hbase_ge1 : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have hn43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have hl1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have ha : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) := by nlinarith only [hω0_1, hn43]
      nlinarith only [ha, hl1]
    have hm_min_lt : (m_min : ℝ) ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have h1 : (m_min : ℝ) ≤ 2 * (ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity)
        linarith only [this, hbase_ge1]
      have h2 : ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2
          ≤ ((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hm := mul_le_mul_of_nonneg_right hω0_sm.le (show 0 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) by positivity)
        have hrw : ω₀ n * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 3 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))
            = ω₀ n * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hlogn_pos.ne']
        rw [hrw, hsp] at hm; exact hm
      have h3 : 2 * (((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)))
          ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
        have h1' : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by linarith only [hN_ge]
        have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (2 - ε) * δ' / (100 * Real.log (n : ℝ)) by positivity)
        linarith only [hm,
          show (2 - ε) * δ' / (100 * Real.log (n : ℝ)) * (n : ℝ) ^ 2 = 2 * (((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) by ring,
          show (2 - ε) * δ' / (100 * Real.log (n : ℝ)) * (4 * (N : ℝ)) = (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) by ring]
      linarith only [h1, h2, h3]
    have h1_le_mmax : (1 : ℝ) ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (m_min : ℝ) := le_trans hbase_ge1 (Nat.le_ceil _)
      linarith only [h1, hm_min_lt]
    have hm_le : m_min ≤ m_max := by
      have h1 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (m_min : ℝ) ≤ (m_max : ℝ) := by
        have hpos : 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) := by positivity
        nlinarith only [hm_min_lt, h1_le_mmax, h1, hδ'_le1, hpos]
      exact_mod_cast h2
    have hm_max_in : m_max ∈ gnmInterval ε ω₀ n := Finset.mem_Icc.mpr ⟨hm_le, le_rfl⟩
    have hI_card : (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) ≤ ((gnmInterval ε ω₀ n).card : ℝ) := by
      rw [gnmInterval, Nat.card_Icc]
      have h1 : ((m_max + 1 - m_min : ℕ) : ℝ) = (m_max : ℝ) - (m_min : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : m_min ≤ m_max + 1), Nat.cast_add]; simp; ring
      rw [h1]
      have h2 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
      nlinarith only [h2, hm_min_lt, h1_le_mmax, show 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) by positivity]
    obtain ⟨hmmax1, hmmax_lt, hpmmax_lo, hpmmax_hi, hpmmax_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm_max_in
    set η : ℝ := 1 / ω n
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_lo : 1 / Real.log (n : ℝ) ≤ η := one_div_le_one_div_of_le (by linarith only [hω4]) hωhi
    have hη_hi : η ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
    set K_max := K_gnm n m_max η
    -- Partition `badSetGnm` by `k ∈ Icc 1 K_max`:
    have hbad_card : ((badSetGnm ε ω₀ ω n).card : ℝ) ≤ (K_max : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by
      have hpart : badSetGnm ε ω₀ ω n = (Finset.Icc 1 K_max).biUnion (fun k => (badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)) := by
        ext m'; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hm'
          have hm'_I : m' ∈ gnmInterval ε ω₀ n := (Finset.mem_filter.mp hm').1
          have hm'_le : m' ≤ m_max := (Finset.mem_Icc.mp hm'_I).2
          have hK_le : K_gnm n m' η ≤ K_max := K_gnm_monotone_m (by omega) hm'_le hmmax_lt.le hη_hi
          have hK_1 : 1 ≤ K_gnm n m' η := (K_gnm_spec (by omega) (le_trans hm'_le hmmax_lt.le) hη_hi).1
          exact ⟨K_gnm n m' η, ⟨hK_1, hK_le⟩, hm', rfl⟩
        · rintro ⟨_, _, hm', _⟩; exact hm'
      have hcard_le : (badSetGnm ε ω₀ ω n).card ≤ ∑ k ∈ Finset.Icc 1 K_max, ((badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
      have hcardR : ((badSetGnm ε ω₀ ω n).card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K_max, (((badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hcardR ?_
      have hterm : ∀ k ∈ Finset.Icc 1 K_max,
          (((badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)).card : ℝ)
            ≤ (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
        intro k hk
        set S := (badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)
        by_cases hne : S.Nonempty
        · obtain ⟨m₀, hm₀⟩ := hne
          have hm₀_bad := (Finset.mem_filter.mp hm₀).1
          have hm₀_K : K_gnm n m₀ η = k := (Finset.mem_filter.mp hm₀).2
          have hm₀_I := (Finset.mem_filter.mp hm₀_bad).1
          obtain ⟨hm01, hm0_lt, hpm0_lo, hpm0_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm₀_I
          have hloc0 := threshold_qs_sharp_location hn hm01 hm0_lt hlogn12 hn001 hpm0_lo
            (le_trans hpm0_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
          dsimp only at hloc0
          rw [hm₀_K] at hloc0
          have hkn : k ≤ n := le_trans hloc0.2.2.1 hloc0.2.2.2.1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) :=
            le_trans hloc0.2.2.2.2.1 (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hk1) (by exact_mod_cast hloc0.2.2.1))
          refine bad_block_card_le_of_drop hn hk1 hkn hlogn12 hs_lo hω4 hωhi ?_ ?_ ?_
          · intro m' hm'
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).1
            obtain ⟨_, hm'_lt, _, hpm'_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            have hFeq_N8 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 8 := by
              have h1 := equitableMonoPairs_le_ns_half (n := n) hk1
              have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by
                have ha : (1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
                  le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
                exact le_trans ha hloc0.1
              have hs_n : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith only [h1, hs_n, hnR, hN_ge, hn_pos]
            have hm'_N8 : (m' : ℝ) ≤ (N : ℝ) / 8 := by
              have hp8 : (m' : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpm'_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
              linarith only [(div_le_iff₀ hN_pos).mp hp8]
            exact_mod_cast (show ((equitableMonoPairs n k + m' : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hm'_N8, hN_pos])
          · intro m' hm'
            have hm'_K : K_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2
            dsimp only at hlt; rwa [hm'_K] at hlt
          · intro m' hm'
            have hm'_K : K_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).1
            obtain ⟨_, hm'_lt, _, _, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            rw [← hm'_K]; exact (K_gnm_spec (by omega) hm'_lt.le hη_hi).2.2.1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
      calc ∑ k ∈ Finset.Icc 1 K_max, (((badSetGnm ε ω₀ ω n).filter (fun m' => K_gnm n m' η = k)).card : ℝ)
          ≤ ∑ _k ∈ Finset.Icc 1 K_max, (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := Finset.sum_le_sum hterm
        _ = (K_max : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by simp [Nat.card_Icc]
    -- Upper bound `K_max` via `threshold_qs_sharp_location` at `m_max`:
    have hloc_max := threshold_qs_sharp_location hn hmmax1 hmmax_lt hlogn12 hn001 hpmmax_lo
      (le_trans hpmmax_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
    dsimp only at hloc_max
    set p_max : ℝ := (m_max : ℝ) / (N : ℝ)
    set q_max : ℝ := -Real.log (1 - p_max)
    have hKmax1 : 1 ≤ K_max := by have := hloc_max.2.1; omega
    have hKmax_n : K_max ≤ n := le_trans hloc_max.2.2.1 hloc_max.2.2.2.1
    have hKmax_pos : (0 : ℝ) < (K_max : ℝ) := Nat.cast_pos.mpr hKmax1
    have hlogKmax_ge : (1 - δ' / 10) * Real.log (n : ℝ) ≤ Real.log (K_max : ℝ) := by
      have hp_lo_max : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) ≤ p_max := by
        have h1 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (1 / 2 : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) ≤ (m_max : ℝ) := by
          have hpos : 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) := by positivity
          nlinarith only [h1, h1_le_mmax, hδ'_le1, hpos]
        dsimp only [p_max]; rw [le_div_iff₀ hN_pos]; linarith only [h2]
      have hq_ge_p : p_max ≤ q_max := by
        have hp1 : p_max < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hmmax_lt)
        dsimp only [q_max]; linarith only [log_one_sub_le hp1]
      have hqs_ub : q_max * ((n : ℝ) / (K_max : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have hlk : Real.log (K_max : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hKmax_pos (by exact_mod_cast hKmax_n)
        have h200 : 200 / Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by rw [div_le_iff₀ hlogn_pos]; nlinarith only [hlogn12]
        linarith only [(abs_le.mp hloc_max.2.2.2.2.2.1).2, hlk, h200]
      have hK_lb : ((2 - ε) / 10) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (K_max : ℝ) := by
        have h1 : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) / (K_max : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (le_trans hp_lo_max hq_ge_p) (by positivity)) hqs_ub
        have h2 := mul_le_mul_of_nonneg_right h1 hKmax_pos.le
        have hrew : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) / (K_max : ℝ)) * (K_max : ℝ)
            = ((2 - ε) / 2) * ((n : ℝ) / Real.log (n : ℝ)) := by field_simp [hKmax_pos.ne', hlogn_pos.ne']
        rw [hrew] at h2
        have h3 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 3 * Real.log (n : ℝ))
        have hrhs : 3 * Real.log (n : ℝ) * (K_max : ℝ) / (3 * Real.log (n : ℝ)) = (K_max : ℝ) := by field_simp [hlogn_pos.ne']
        have hlhs : ((2 - ε) / 2) * ((n : ℝ) / Real.log (n : ℝ)) / (3 * Real.log (n : ℝ))
            = ((2 - ε) / 6) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by field_simp [hlogn_pos.ne']; ring
        rw [hrhs, hlhs] at h3
        have h10 : ((2 - ε) / 10) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ ((2 - ε) / 6) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
          have : 0 < 2 - ε := by linarith only [hε2]
          nlinarith only [this, show (0 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by positivity]
        exact le_trans h10 h3
      have h2e_pos : 0 < 2 - ε := by linarith only [hε2]
      have hlog_lb := Real.log_le_log (by positivity) hK_lb
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div hn_pos.ne' (by positivity), Real.log_pow] at hlog_lb
      have hlog_c : Real.log ((2 - ε) / 10) = -Real.log (10 / (2 - ε)) := by
        rw [Real.log_div h2e_pos.ne' (by norm_num), Real.log_div (by norm_num) h2e_pos.ne']; ring
      rw [hlog_c] at hlog_lb
      have h1 : Real.log (10 / (2 - ε)) ≤ (δ' / 100) * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hδ'_pos).mp hclog; linarith only [this, hlogn12]
      have h2 : 2 * Real.log (Real.log (n : ℝ)) ≤ (2 * δ' / 100) * Real.log (n : ℝ) := by
        have := (div_lt_iff₀ hlogn_pos).mp hll; linarith only [this]
      push_cast at hlog_lb
      have h3 : (3 * δ' / 100) * Real.log (n : ℝ) ≤ (δ' / 10) * Real.log (n : ℝ) := by nlinarith only [hδ'_pos, hlogn_pos]
      linarith only [hlog_lb, h1, h2, h3,
        show (1 - δ' / 10) * Real.log (n : ℝ) = Real.log (n : ℝ) - (δ' / 10) * Real.log (n : ℝ) by ring,
        show (δ' / 100) * Real.log (n : ℝ) + (2 * δ' / 100) * Real.log (n : ℝ) = (3 * δ' / 100) * Real.log (n : ℝ) by ring]
    have hqmax_ub : q_max ≤ ((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100) := by
      have hp_sm : p_max ≤ 2 / Real.log (n : ℝ) := le_trans hpmmax_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
      have hp_nn : 0 ≤ p_max := by dsimp only [p_max]; positivity
      have hq_quad : q_max ≤ p_max + p_max ^ 2 := by
        dsimp only [q_max]; linarith only [le_log_one_sub_quad hp_nn (by
          have : 2 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
          linarith only [hp_sm, this])]
      have hp_le_d : p_max ≤ δ' / 100 := by
        have h1 : 2 / Real.log (n : ℝ) ≤ δ' / 100 := by
          rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
          have := (div_le_iff₀ hδ'_pos).mp hclog
          have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div (by linarith only [hε2])]; linarith only [hε0])
          linarith only [this, hlog_pos_c]
        exact le_trans hp_sm h1
      have h1 : p_max + p_max ^ 2 ≤ p_max * (1 + δ' / 100) := by nlinarith only [hp_le_d, hp_nn]
      have h2 := mul_le_mul_of_nonneg_right hpmmax_hi (show 0 ≤ 1 + δ' / 100 by positivity)
      exact le_trans hq_quad (le_trans h1 h2)
    have hKmax_ub : (K_max : ℝ) ≤ (n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)) := by
      have hden_pos : 0 < 2 * (1 - δ' / 8) * Real.log (n : ℝ) := by
        have : 0 < 1 - δ' / 8 := by linarith only [hδ'_le1]
        positivity
      rw [le_div_iff₀ hden_pos]
      have hqs_lb : 2 * (1 - δ' / 8) * Real.log (n : ℝ) ≤ q_max * ((n : ℝ) / (K_max : ℝ)) := by
        have h200 : 200 / Real.log (n : ℝ) ≤ (δ' / 20) * Real.log (n : ℝ) := by
          rw [div_le_iff₀ hlogn_pos]
          have := (div_le_iff₀ hδ'_pos).mp hclog
          have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div (by linarith only [hε2])]; linarith only [hε0])
          nlinarith only [this, hlog_pos_c, hlogn12]
        linarith only [(abs_le.mp hloc_max.2.2.2.2.2.1).1, hlogKmax_ge, h200]
      have hmul := mul_le_mul_of_nonneg_left hqs_lb hKmax_pos.le
      have hrw : (K_max : ℝ) * (q_max * ((n : ℝ) / (K_max : ℝ))) = (n : ℝ) * q_max := by field_simp [hKmax_pos.ne']
      rw [hrw] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_left hqmax_ub hn_pos.le)
    -- Divide `hbad_card` by `hI_card`:
    have hI_pos : 0 < (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have : 0 < 2 - ε := by linarith only [hε2]
      positivity
    have hnum_le : ((badSetGnm ε ω₀ ω n).card : ℝ)
        ≤ ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
          * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) :=
      le_trans hbad_card (mul_le_mul_of_nonneg_right hKmax_ub (by positivity))
    have h2e_pos : 0 < 2 - ε := by linarith only [hε2]
    have h1m8_pos : 0 < 1 - δ' / 8 := by linarith only [hδ'_le1]
    have hdiv := div_le_div₀ (by positivity) hnum_le hI_pos hI_card
    refine le_trans hdiv ?_
    have h6sqrt : 6 / Real.sqrt (Real.log (n : ℝ)) ≤ δ' / 20 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogn_pos) (by norm_num)]
      have := (div_le_iff₀ hδ'_pos).mp hsqrt_b; linarith only [this]
    have hN_lb : (1 - δ' / 100) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
      rw [choose_two_cast]
      have h1n : 1 / (n : ℝ) ≤ δ' / 100 := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
        have h2 := (div_le_iff₀ hδ'_pos).mp hclog
        have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div h2e_pos]; linarith only [hε0])
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        nlinarith only [h1, h2, hlog_pos_c, hδ'_pos]
      have hrew : (n : ℝ) * ((n : ℝ) - 1) / 2 = (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by field_simp [hn_pos.ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith only [h1n]) (by positivity)
    have hden_lb : (1 - δ' / 10) * (1 - δ' / 100) * (((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        ≤ (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have hm := mul_le_mul_of_nonneg_left hN_lb (show 0 ≤ (1 - δ' / 10) * ((2 - ε) / Real.log (n : ℝ)) by positivity)
      linarith only [hm]
    have h2 : ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
          * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
          / ((1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)))
        ≤ ((1 + δ' / 100) * (1 + δ' / 20) / ((1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100))) / Real.log (n : ℝ) := by
      have hpos_den : 0 < (1 - δ' / 10) * (1 - δ' / 100) * (((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2)) := by
        have h1 : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
        have h2 : 0 < 1 - δ' / 100 := by linarith only [hδ'_le1]
        positivity
      have hnum2 : ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
            * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
          ≤ ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
            * ((1 + δ' / 20) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [h6sqrt]) hn_pos.le) (by positivity)
      have hstep1 := div_le_div₀ (by positivity) hnum2 hpos_den hden_lb
      refine le_trans hstep1 (le_of_eq ?_)
      have hne2 : 1 - δ' / 8 ≠ 0 := h1m8_pos.ne'
      have hne3 : 1 - δ' / 10 ≠ 0 := by linarith only [hδ'_le1]
      have hne4 : 1 - δ' / 100 ≠ 0 := by linarith only [hδ'_le1]
      field_simp [hn_pos.ne', hlogn_pos.ne', h2e_pos.ne', hne2, hne3, hne4]
    refine le_trans h2 (div_le_div_of_nonneg_right ?_ hlogn_pos.le)
    have hden_pos : 0 < (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100) := by
      have h1 : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have h2 : 0 < 1 - δ' / 100 := by linarith only [hδ'_le1]
      positivity
    rw [div_le_iff₀ hden_pos]
    have hden_ge : 1 - (1 / 4 : ℝ) * δ' ≤ (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100) := by
      have h1 : (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100)
          = 1 - (235 / 1000 : ℝ) * δ' + (1475 / 100000 : ℝ) * δ' ^ 2 - (1 / 8000 : ℝ) * δ' ^ 3 := by ring
      have h3 : δ' ^ 3 ≤ δ' ^ 2 := by nlinarith only [hδ'_pos, hδ'_le1, sq_nonneg δ']
      nlinarith only [h1, h3, hδ'_pos, sq_nonneg δ']
    have hprod_le : (1 + δ' / 100) * (1 + δ' / 20) ≤ (1 + δ') * (1 - (1 / 4 : ℝ) * δ') := by
      nlinarith only [hδ'_pos, hδ'_le1, sq_nonneg δ']
    have hmono_δ : (1 + δ') * (1 - (1 / 4 : ℝ) * δ') ≤ (1 + δ) * ((1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100)) := by
      exact mul_le_mul (by linarith only [hδ'_leδ]) hden_ge (by linarith only [hδ'_le1]) (by linarith only [hδ])
    exact le_trans hprod_le hmono_δ
  · -- Part 3: Uniform local subinterval bad density `|B_n ∩ [m₁, m₂]| / (m₂ - m₁) ≤ (1 + δ) / log K(n, m₁)`!
    intro δ hδ
    set δ' := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
    have hδ'_leδ : δ' ≤ δ := min_le_left _ _
    have hsqrt_big : ∀ᶠ n : ℕ in atTop, 200 / δ' ≤ Real.sqrt (Real.log (n : ℝ)) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_nat_atTop).eventually_ge_atTop (200 / δ')
        |>.mono fun n h => by dsimp only [Function.comp_apply] at h; rwa [← Real.sqrt_eq_rpow] at h
    have hlog_δ : ∀ᶠ n : ℕ in atTop, 2000 / δ' ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
    have hn_δ : ∀ᶠ n : ℕ in atTop, Nat.ceil (200 * δ / δ') ≤ n := eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hω0_top.eventually_ge_atTop (1 : ℝ),
      hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hsqrt_big, hlog_δ, hn_δ] with
      n hn hlog hn001 hω0_1 hω4 hωhi hsqrt_b hlogδ hnδ
    intro m₁ hm₁ m₂ hm₂ hm12 hwidth
    have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set N := n.choose 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    set η : ℝ := 1 / ω n
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_lo : 1 / Real.log (n : ℝ) ≤ η := one_div_le_one_div_of_le (by linarith only [hω4]) hωhi
    have hη_hi : η ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
    obtain ⟨hm1_1, hm1_lt, hpm1_lo, hpm1_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm₁
    obtain ⟨hm2_1, hm2_lt, hpm2_lo, hpm2_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm₂
    set K₁ := K_gnm n m₁ η
    set K₂ := K_gnm n m₂ η
    have hK12 : K₁ ≤ K₂ := K_gnm_monotone_m (by omega) hm12 hm2_lt.le hη_hi
    have hloc1 := threshold_qs_sharp_location hn hm1_1 hm1_lt hlogn12 hn001 hpm1_lo
      (le_trans hpm1_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
    dsimp only at hloc1
    have hK1_1 : 1 ≤ K₁ := by have := hloc1.2.1; omega
    have hK1_n : K₁ ≤ n := le_trans hloc1.2.2.1 hloc1.2.2.2.1
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK1_1
    have hlogK1_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K₁ : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hloc1.1; rwa [Real.log_rpow hn_pos] at this
    have hlogK1_pos : 0 < Real.log (K₁ : ℝ) := by linarith only [hlogK1_ge3, hlogn12]
    have hlogK1_le : Real.log (K₁ : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK1_pos (by exact_mod_cast hK1_n)
    have hm12_pos : (0 : ℝ) < ((m₂ - m₁ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hwidth
    -- Upper bound `|B_n ∩ Icc m₁ m₂| ≤ (K₂ - K₁ + 1) * (1 + 6 / √(log n)) * n`:
    have hbad_loc : (((badSetGnm ε ω₀ ω n) ∩ Finset.Icc m₁ m₂).card : ℝ)
        ≤ ((K₂ - K₁ + 1 : ℕ) : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by
      set B_loc := (badSetGnm ε ω₀ ω n) ∩ Finset.Icc m₁ m₂
      have hpart : B_loc = (Finset.Icc K₁ K₂).biUnion (fun k => B_loc.filter (fun m' => K_gnm n m' η = k)) := by
        ext m'; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hm'
          have hm'_Icc := (Finset.mem_inter.mp hm').2
          rw [Finset.mem_Icc] at hm'_Icc
          have h1 : K₁ ≤ K_gnm n m' η := K_gnm_monotone_m (by omega) hm'_Icc.1 (le_trans hm'_Icc.2 hm2_lt.le) hη_hi
          have h2 : K_gnm n m' η ≤ K₂ := K_gnm_monotone_m (by omega) hm'_Icc.2 hm2_lt.le hη_hi
          exact ⟨K_gnm n m' η, ⟨h1, h2⟩, hm', rfl⟩
        · rintro ⟨_, _, hm', _⟩; exact hm'
      have hcard_le : B_loc.card ≤ ∑ k ∈ Finset.Icc K₁ K₂, (B_loc.filter (fun m' => K_gnm n m' η = k)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
      have hcardR : (B_loc.card : ℝ) ≤ ∑ k ∈ Finset.Icc K₁ K₂, ((B_loc.filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hcardR ?_
      have hterm : ∀ k ∈ Finset.Icc K₁ K₂,
          ((B_loc.filter (fun m' => K_gnm n m' η = k)).card : ℝ) ≤ (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
        intro k hk
        set S := B_loc.filter (fun m' => K_gnm n m' η = k)
        by_cases hne : S.Nonempty
        · obtain ⟨m₀, hm₀⟩ := hne
          have hm₀_B := (Finset.mem_filter.mp hm₀).1
          have hm₀_K : K_gnm n m₀ η = k := (Finset.mem_filter.mp hm₀).2
          have hm₀_I := (Finset.mem_filter.mp (Finset.mem_inter.mp hm₀_B).1).1
          obtain ⟨hm01, hm0_lt, hpm0_lo, hpm0_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm₀_I
          have hloc0 := threshold_qs_sharp_location hn hm01 hm0_lt hlogn12 hn001 hpm0_lo
            (le_trans hpm0_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
          dsimp only at hloc0; rw [hm₀_K] at hloc0
          have hk1 : 1 ≤ k := le_trans hK1_1 (Finset.mem_Icc.mp hk).1
          have hkn : k ≤ n := le_trans hloc0.2.2.1 hloc0.2.2.2.1
          have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) :=
            le_trans hloc0.2.2.2.2.1 (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hk1) (by exact_mod_cast hloc0.2.2.1))
          refine bad_block_card_le_of_drop hn hk1 hkn hlogn12 hs_lo hω4 hωhi ?_ ?_ ?_
          · intro m' hm'
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hm').1).1).1
            obtain ⟨_, _, _, hpm'_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            have hFeq_N8 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 8 := by
              have h1 := equitableMonoPairs_le_ns_half (n := n) hk1
              have hk1000 : (1000 : ℝ) ≤ (k : ℝ) :=
                le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hloc0.1
              have hs_n : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith only [h1, hs_n, hnR, hN_ge, hn_pos]
            have hm'_N8 : (m' : ℝ) ≤ (N : ℝ) / 8 := by
              have hp8 : (m' : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpm'_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
              linarith only [(div_le_iff₀ hN_pos).mp hp8]
            exact_mod_cast (show ((equitableMonoPairs n k + m' : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hm'_N8, hN_pos])
          · intro m' hm'
            have hm'_K : K_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hm').1).1).2
            dsimp only at hlt; rwa [hm'_K] at hlt
          · intro m' hm'
            have hm'_K : K_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hm').1).1).1
            obtain ⟨_, hm'_lt, _, _, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            rw [← hm'_K]; exact (K_gnm_spec (by omega) hm'_lt.le hη_hi).2.2.1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
      calc ∑ k ∈ Finset.Icc K₁ K₂, ((B_loc.filter (fun m' => K_gnm n m' η = k)).card : ℝ)
          ≤ ∑ _k ∈ Finset.Icc K₁ K₂, (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := Finset.sum_le_sum hterm
        _ = ((K₂ - K₁ + 1 : ℕ) : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            congr 1; exact_mod_cast (show K₂ + 1 - K₁ = K₂ - K₁ + 1 by omega)
    have h6sqrt : 6 / Real.sqrt (Real.log (n : ℝ)) ≤ δ' / 20 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogn_pos) (by norm_num)]
      have := (div_le_iff₀ hδ'_pos).mp hsqrt_b; linarith only [this]
    have h100log : 100 / Real.log (n : ℝ) ≤ δ' / 20 := by
      rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
      have := (div_le_iff₀ hδ'_pos).mp hlogδ; linarith only [this]
    -- Boundary term `2 * (1 + 6 / √(log n)) * n / (m₂ - m₁) ≤ (3 * δ / 10) / log K₁`:
    have hbdry : 2 * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) / ((m₂ - m₁ : ℕ) : ℝ) ≤ (3 * δ / 10) / Real.log (K₁ : ℝ) := by
      have h1 : 2 * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) ≤ 3 * (n : ℝ) := by nlinarith only [h6sqrt, hδ'_le1, hn_pos]
      have h2 : 3 * (n : ℝ) / ((m₂ - m₁ : ℕ) : ℝ) ≤ 3 * (n : ℝ) / ((10 / δ) * (n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hwidth
      have h3 : 3 * (n : ℝ) / ((10 / δ) * (n : ℝ) * Real.log (n : ℝ)) = (3 * δ / 10) / Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne', hδ.ne']
      have h4 : (3 * δ / 10) / Real.log (n : ℝ) ≤ (3 * δ / 10) / Real.log (K₁ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogK1_pos hlogK1_le
      exact le_trans (div_le_div_of_nonneg_right h1 hm12_pos.le) (le_trans h2 (by rw [h3]; exact h4))
    by_cases hsmall : K₂ ≤ K₁ + 1
    · have hle2 : ((K₂ - K₁ + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show K₂ - K₁ + 1 ≤ 2 by omega)
      have h1 := le_trans hbad_loc (mul_le_mul_of_nonneg_right hle2 (by positivity))
      have h2 := le_trans (div_le_div_of_nonneg_right h1 hm12_pos.le) hbdry
      exact le_trans h2 (div_le_div_of_nonneg_right (by linarith only [hδ]) hlogK1_pos.le)
    · push Not at hsmall
      -- Interior blocks `k ∈ Icc (K₁ + 1) (K₂ - 1)` are disjoint subsets of `Icc m₁ m₂`:
      have hdisj : ((Finset.Icc (K₁ + 1) (K₂ - 1)).biUnion (fun k => (Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k))).card
          = ∑ k ∈ Finset.Icc (K₁ + 1) (K₂ - 1), ((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card := by
        refine Finset.card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun x hxa hxb => ?_
        exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
      have hsub_Icc : (Finset.Icc (K₁ + 1) (K₂ - 1)).biUnion (fun k => (Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k))
          ⊆ Finset.Icc m₁ m₂ := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
      have hsum_le_Icc : ∑ k ∈ Finset.Icc (K₁ + 1) (K₂ - 1), (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card : ℝ)
          ≤ ((m₂ - m₁ : ℕ) : ℝ) + 1 := by
        have hnat : ∑ k ∈ Finset.Icc (K₁ + 1) (K₂ - 1), ((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card ≤ m₂ - m₁ + 1 := by
          rw [← hdisj]; exact le_trans (Finset.card_le_card hsub_Icc) (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hnat
      have hsum_ge : ((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (K₁ : ℝ))
          ≤ ∑ k ∈ Finset.Icc (K₁ + 1) (K₂ - 1), (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by
        have hterm : ∀ k ∈ Finset.Icc (K₁ + 1) (K₂ - 1),
            (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (K₁ : ℝ)
              ≤ (((Finset.Icc m₁ m₂).filter (fun m' => K_gnm n m' η = k)).card : ℝ) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have h1 := interior_block_card_ge_chi hε0 hε2 hn hlog hn001 hω0_1 hω4 hωhi hm₁ hm₂ hm12
            (by change K₁ < k; omega) (by change k < K₂; omega)
          have hlk : Real.log (K₁ : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hK1_pos (by exact_mod_cast (show K₁ ≤ k by omega))
          have hpos : 0 ≤ (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) := by
            have : 1 - 100 / Real.log (n : ℝ) ≥ 0 := by linarith only [h100log, hδ'_le1]
            positivity
          exact le_trans (mul_le_mul_of_nonneg_left hlk hpos) h1
        calc ((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (K₁ : ℝ))
            = ∑ _k ∈ Finset.Icc (K₁ + 1) (K₂ - 1), (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (K₁ : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; congr 1
              rw [Nat.card_Icc]; exact_mod_cast (show K₂ - K₁ - 1 = K₂ - 1 + 1 - (K₁ + 1) by omega)
          _ ≤ _ := Finset.sum_le_sum hterm
      have hint_ub : ((K₂ - K₁ - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (((m₂ - m₁ : ℕ) : ℝ) + 1) / ((1 - δ' / 20) * Real.log (K₁ : ℝ)) := by
        have hden_pos : 0 < (1 - δ' / 20) * Real.log (K₁ : ℝ) := by
          have : 0 < 1 - δ' / 20 := by linarith only [hδ'_le1]
          positivity
        rw [le_div_iff₀ hden_pos]
        have h1 : (1 - δ' / 20) * (n : ℝ) * Real.log (K₁ : ℝ) ≤ (1 - 100 / Real.log (n : ℝ)) * (n : ℝ) * Real.log (K₁ : ℝ) := by
          have := mul_le_mul_of_nonneg_right (show 1 - δ' / 20 ≤ 1 - 100 / Real.log (n : ℝ) by linarith only [h100log]) (show 0 ≤ (n : ℝ) * Real.log (K₁ : ℝ) by positivity)
          linarith only [this]
        have h2 := le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (K₂ - K₁ - 1))) (le_trans hsum_ge hsum_le_Icc)
        linarith only [h2,
          show ((K₂ - K₁ - 1 : ℕ) : ℝ) * (n : ℝ) * ((1 - δ' / 20) * Real.log (K₁ : ℝ))
            = ((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 - δ' / 20) * (n : ℝ) * Real.log (K₁ : ℝ)) by ring]
      have hsplit : ((K₂ - K₁ + 1 : ℕ) : ℝ) = ((K₂ - K₁ - 1 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show K₂ - K₁ + 1 = (K₂ - K₁ - 1) + 2 by omega)
      have h1_width : (1 : ℝ) ≤ (δ' / 20) * ((m₂ - m₁ : ℕ) : ℝ) := by
        have hn_ge : 200 * δ / δ' ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnδ)
        have h1 : 20 / δ' ≤ (10 / δ) * (n : ℝ) * Real.log (n : ℝ) := by
          have ha : (10 / δ) * (200 * δ / δ') = 2000 / δ' := by field_simp [hδ.ne', hδ'_pos.ne']; ring
          have hb := mul_le_mul_of_nonneg_left hn_ge (show 0 ≤ 10 / δ by positivity)
          have hc : (2000 / δ') * (1 : ℝ) ≤ ((10 / δ) * (n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul (by linarith only [ha, hb]) (by linarith only [hlogn12]) zero_le_one (by positivity)
          have hd : 20 / δ' ≤ 2000 / δ' := div_le_div_of_nonneg_right (by norm_num) hδ'_pos.le
          linarith only [hc, hd]
        have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hwidth) (show 0 ≤ δ' / 20 by positivity)
        have hlhs : (δ' / 20) * (20 / δ') = 1 := by field_simp [hδ'_pos.ne']
        linarith only [h2, hlhs]
      have hdiv_loc : (((badSetGnm ε ω₀ ω n) ∩ Finset.Icc m₁ m₂).card : ℝ) / ((m₂ - m₁ : ℕ) : ℝ)
          ≤ ((1 + δ' / 20) * (1 + δ' / 20) / (1 - δ' / 20)) / Real.log (K₁ : ℝ) + (3 * δ / 10) / Real.log (K₁ : ℝ) := by
        rw [hsplit, add_mul] at hbad_loc
        have h1 : (((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))) / ((m₂ - m₁ : ℕ) : ℝ)
            ≤ ((1 + δ' / 20) * (1 + δ' / 20) / (1 - δ' / 20)) / Real.log (K₁ : ℝ) := by
          have ha : ((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
              ≤ (1 + δ' / 20) * (((m₂ - m₁ : ℕ) : ℝ) + 1) / ((1 - δ' / 20) * Real.log (K₁ : ℝ)) := by
            have h1' : ((K₂ - K₁ - 1 : ℕ) : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
                = (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (((K₂ - K₁ - 1 : ℕ) : ℝ) * (n : ℝ)) := by ring
            rw [h1']
            have h2' := mul_le_mul (by linarith only [h6sqrt] : 1 + 6 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 + δ' / 20)
              hint_ub (by positivity) (by positivity)
            rwa [← mul_div_assoc] at h2'
          have hb : (((m₂ - m₁ : ℕ) : ℝ) + 1) ≤ (1 + δ' / 20) * ((m₂ - m₁ : ℕ) : ℝ) := by linarith only [h1_width]
          have hc : (1 + δ' / 20) * (((m₂ - m₁ : ℕ) : ℝ) + 1) / ((1 - δ' / 20) * Real.log (K₁ : ℝ))
              ≤ ((1 + δ' / 20) * (1 + δ' / 20) / (1 - δ' / 20)) / Real.log (K₁ : ℝ) * ((m₂ - m₁ : ℕ) : ℝ) := by
            have hden_pos : 0 < (1 - δ' / 20) * Real.log (K₁ : ℝ) := by
              have : 0 < 1 - δ' / 20 := by linarith only [hδ'_le1]
              positivity
            have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + δ' / 20)) hden_pos.le
            refine le_trans hm (le_of_eq ?_)
            field_simp [hlogK1_pos.ne', show 1 - δ' / 20 ≠ 0 by linarith only [hδ'_le1]]
          exact (div_le_iff₀ hm12_pos).mpr (le_trans ha hc)
        have h2 := div_le_div_of_nonneg_right hbad_loc hm12_pos.le
        rw [add_div] at h2
        linarith only [h2, h1, hbdry]
      refine le_trans hdiv_loc ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hlogK1_pos.le
      have hden_pos : 0 < 1 - δ' / 20 := by linarith only [hδ'_le1]
      have h1 : (1 + δ' / 20) * (1 + δ' / 20) / (1 - δ' / 20) ≤ 1 + 7 * δ' / 10 := by
        rw [div_le_iff₀ hden_pos]; nlinarith only [hδ'_pos, hδ'_le1, sq_nonneg δ']
      linarith only [h1, hδ'_leδ]

/-- **THEOREM 1.4(b) IN `G(n, m')` — ALMOST-EVERYWHERE ONE-POINT CONCENTRATION OF `χ_eq`:**
For every `ε ∈ (0, 2)`, every `ω₀(n) → ∞` with `ω₀(n) * n^{-2/3} * (log n)^3 → 0`, and every
`ω(n) → ∞` with `ω(n) ≤ log n`, the explicit bad set `B_n^eq := badSetEqGnm ε ω₀ ω n ⊆ I_n` satisfies:
1. Uniform one-point concentration outside `B_n^eq`:
   `sSup { P(χ_eq(G(n, m')) ≠ K_eq(n, m')) : m' ∈ I_n \ B_n^eq } → 0` as `n → ∞`,
2. Global bad-density upper bound: for every `δ > 0`, eventually `|B_n^eq| / |I_n| ≤ (1 + δ) / log n`! -/
theorem main_thm_1_4b_equitable_gnm_ae_one_point {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (ω₀ ω : ℕ → ℝ)
    (hω0_top : Tendsto ω₀ atTop atTop)
    (hω0_small : Tendsto (fun n : ℕ => ω₀ n * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 3) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ => sSup {r : ℝ | ∃ m' ∈ gnmInterval ε ω₀ n \ badSetEqGnm ε ω₀ ω n,
        r = gnmProb n m' (fun G => equitableChromaticNumber G ≠ (K_eq_gnm n m' (1 / ω n) : ℕ∞))})
      atTop (nhds 0) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((badSetEqGnm ε ω₀ ω n).card : ℝ) / ((gnmInterval ε ω₀ n).card : ℝ) ≤ (1 + δ) / Real.log (n : ℝ)) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  constructor
  · have herr_lim : Tendsto (fun n : ℕ => 2 / ω n + 3 / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
      have h2 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim ?_ ?_
    · filter_upwards with n
      apply Real.sSup_nonneg; rintro r ⟨m', _, rfl⟩; exact gnmProb_nonneg n m' _
    · filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev,
        hω0_top.eventually_ge_atTop (1 : ℝ), hω_top.eventually_ge_atTop (4 : ℝ), hω_ub] with
        n hn hlog hn001 hlog2r hω0_1 hω4 hωhi
      have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
        (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp hlog2r
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
      apply Real.sSup_le ?_ (by positivity)
      rintro r ⟨m', hm', rfl⟩
      rw [Finset.mem_sdiff] at hm'
      have hgood : (1 + 2 / Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / (K_eq_gnm n m' (1 / ω n) : ℝ))
          ≤ Real.log (Z_eq_gnm n m' (K_eq_gnm n m' (1 / ω n))) := by
        by_contra hlt; push Not at hlt
        exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, hlt⟩)
      obtain ⟨hm1, hm_lt, hp_lo, _, hp_hi2⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'.1
      exact gnm_one_point_eq_of_log_ge hε0 hε2 hn hm1 hm_lt hlog hn001 hlog2 hp_lo hp_hi2 hω4 hωhi hgood
  · intro δ hδ
    set δ' := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
    have hδ'_leδ : δ' ≤ δ := min_le_left _ _
    have hsqrt_big : ∀ᶠ n : ℕ in atTop, 200 / δ' ≤ Real.sqrt (Real.log (n : ℝ)) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_nat_atTop).eventually_ge_atTop (200 / δ')
        |>.mono fun n h => by dsimp only [Function.comp_apply] at h; rwa [← Real.sqrt_eq_rpow] at h
    have hloglog_lim : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa [pow_one, one_mul, add_zero] using h
      exact h'.comp tendsto_log_nat_atTop
    have hconst_log : ∀ᶠ n : ℕ in atTop, 100 * (Real.log (10 / (2 - ε)) + 1000) / δ' ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hω0_top.eventually_ge_atTop (1 : ℝ),
      hω0_small.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 - ε) * δ' / 200)),
      hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hsqrt_big, hconst_log,
      hloglog_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ' / 100))] with
      n hn hlog hn001 hω0_1 hω0_sm hω4 hωhi hsqrt_b hclog hll
    have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set N := n.choose 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    set m_min := Nat.ceil (ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2)
    set m_max := Nat.floor (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ))
    have hbase_ge1 : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have hn43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have hl1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have ha : (1 : ℝ) ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) := by nlinarith only [hω0_1, hn43]
      nlinarith only [ha, hl1]
    have hm_min_lt : (m_min : ℝ) ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have h1 : (m_min : ℝ) ≤ 2 * (ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity)
        linarith only [this, hbase_ge1]
      have h2 : ω₀ n * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2
          ≤ ((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hm := mul_le_mul_of_nonneg_right hω0_sm.le (show 0 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) by positivity)
        have hrw : ω₀ n * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 3 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))
            = ω₀ n * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hlogn_pos.ne']
        rw [hrw, hsp] at hm; exact hm
      have h3 : 2 * (((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)))
          ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
        have h1' : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by linarith only [hN_ge]
        have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (2 - ε) * δ' / (100 * Real.log (n : ℝ)) by positivity)
        linarith only [hm,
          show (2 - ε) * δ' / (100 * Real.log (n : ℝ)) * (n : ℝ) ^ 2 = 2 * (((2 - ε) * δ' / 200) * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) by ring,
          show (2 - ε) * δ' / (100 * Real.log (n : ℝ)) * (4 * (N : ℝ)) = (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) by ring]
      linarith only [h1, h2, h3]
    have h1_le_mmax : (1 : ℝ) ≤ (δ' / 25) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) :=
      le_trans (le_trans hbase_ge1 (Nat.le_ceil _)) hm_min_lt
    have hm_le : m_min ≤ m_max := by
      have h1 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (m_min : ℝ) ≤ (m_max : ℝ) := by
        have hpos : 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) := by positivity
        nlinarith only [hm_min_lt, h1_le_mmax, h1, hδ'_le1, hpos]
      exact_mod_cast h2
    have hm_max_in : m_max ∈ gnmInterval ε ω₀ n := Finset.mem_Icc.mpr ⟨hm_le, le_rfl⟩
    have hI_card : (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) ≤ ((gnmInterval ε ω₀ n).card : ℝ) := by
      rw [gnmInterval, Nat.card_Icc]
      have h1 : ((m_max + 1 - m_min : ℕ) : ℝ) = (m_max : ℝ) - (m_min : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : m_min ≤ m_max + 1), Nat.cast_add]; simp; ring
      rw [h1]
      have h2 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
      nlinarith only [h2, hm_min_lt, h1_le_mmax, show 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) by positivity]
    obtain ⟨hmmax1, hmmax_lt, hpmmax_lo, hpmmax_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm_max_in
    set η : ℝ := 1 / ω n
    have hη_lo : 1 / Real.log (n : ℝ) ≤ η := one_div_le_one_div_of_le (by linarith only [hω4]) hωhi
    have hη_hi : η ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
    set Keq_max := K_eq_gnm n m_max η
    have hbad_card : ((badSetEqGnm ε ω₀ ω n).card : ℝ) ≤ (Keq_max : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by
      have hpart : badSetEqGnm ε ω₀ ω n = (Finset.Icc 1 Keq_max).biUnion (fun k => (badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)) := by
        ext m'; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hm'
          have hm'_I : m' ∈ gnmInterval ε ω₀ n := (Finset.mem_filter.mp hm').1
          have hm'_le : m' ≤ m_max := (Finset.mem_Icc.mp hm'_I).2
          have hK_le : K_eq_gnm n m' η ≤ Keq_max := K_eq_gnm_monotone_m (by omega) hm'_le hmmax_lt.le hη_hi
          have hK_1 : 1 ≤ K_eq_gnm n m' η := (K_eq_gnm_spec (by omega) (le_trans hm'_le hmmax_lt.le) hη_hi).1
          exact ⟨K_eq_gnm n m' η, ⟨hK_1, hK_le⟩, hm', rfl⟩
        · rintro ⟨_, _, hm', _⟩; exact hm'
      have hcard_le : (badSetEqGnm ε ω₀ ω n).card ≤ ∑ k ∈ Finset.Icc 1 Keq_max, ((badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
      have hcardR : ((badSetEqGnm ε ω₀ ω n).card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 Keq_max, (((badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)).card : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hcardR ?_
      have hterm : ∀ k ∈ Finset.Icc 1 Keq_max,
          (((badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)).card : ℝ)
            ≤ (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := by
        intro k hk
        set S := (badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)
        by_cases hne : S.Nonempty
        · obtain ⟨m₀, hm₀⟩ := hne
          have hm₀_bad := (Finset.mem_filter.mp hm₀).1
          have hm₀_K : K_eq_gnm n m₀ η = k := (Finset.mem_filter.mp hm₀).2
          have hm₀_I := (Finset.mem_filter.mp hm₀_bad).1
          obtain ⟨hm01, hm0_lt, hpm0_lo, hpm0_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm₀_I
          have hloc0 := threshold_qs_sharp_location hn hm01 hm0_lt hlogn12 hn001 hpm0_lo
            (le_trans hpm0_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
          dsimp only at hloc0; rw [hm₀_K] at hloc0
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkn : k ≤ n := hloc0.2.2.2.1
          have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := hloc0.2.2.2.2.1
          refine bad_block_card_le_of_drop_eq hn hk1 hkn hlogn12 hs_lo hω4 hωhi ?_ ?_ ?_
          · intro m' hm'
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).1
            obtain ⟨_, _, _, hpm'_hi, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            have hFeq_N8 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 8 := by
              have h1 := equitableMonoPairs_le_ns_half (n := n) hk1
              have hk1000 : (1000 : ℝ) ≤ (k : ℝ) :=
                le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))))
                  (le_trans hloc0.1 (by exact_mod_cast hloc0.2.2.1))
              have hs_n : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith only [h1, hs_n, hnR, hN_ge, hn_pos]
            have hm'_N8 : (m' : ℝ) ≤ (N : ℝ) / 8 := by
              have hp8 : (m' : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpm'_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
              linarith only [(div_le_iff₀ hN_pos).mp hp8]
            exact_mod_cast (show ((equitableMonoPairs n k + m' : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hm'_N8, hN_pos])
          · intro m' hm'
            have hm'_K : K_eq_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2
            dsimp only at hlt; rwa [hm'_K] at hlt
          · intro m' hm'
            have hm'_K : K_eq_gnm n m' η = k := (Finset.mem_filter.mp hm').2
            have hm'_I := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).1
            obtain ⟨_, hm'_lt, _, _, _⟩ := mem_gnmInterval_bounds hε0 hε2 hn hlogn12 hω0_1 hm'_I
            rw [← hm'_K]; exact (K_eq_gnm_spec (by omega) hm'_lt.le hη_hi).2.2.1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
      calc ∑ k ∈ Finset.Icc 1 Keq_max, (((badSetEqGnm ε ω₀ ω n).filter (fun m' => K_eq_gnm n m' η = k)).card : ℝ)
          ≤ ∑ _k ∈ Finset.Icc 1 Keq_max, (1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ) := Finset.sum_le_sum hterm
        _ = (Keq_max : ℝ) * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) := by simp [Nat.card_Icc]
    -- Upper bound `Keq_max` directly from `threshold_qs_sharp_location` at `m_max`:
    have hloc_max := threshold_qs_sharp_location hn hmmax1 hmmax_lt hlogn12 hn001 hpmmax_lo
      (le_trans hpmmax_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
    dsimp only at hloc_max
    set p_max : ℝ := (m_max : ℝ) / (N : ℝ)
    set q_max : ℝ := -Real.log (1 - p_max)
    have hKeq1 : 1 ≤ Keq_max := by have := hloc_max.2.1; have := hloc_max.2.2.1; omega
    have hKeq_n : Keq_max ≤ n := hloc_max.2.2.2.1
    have hKeq_pos : (0 : ℝ) < (Keq_max : ℝ) := Nat.cast_pos.mpr hKeq1
    have hlogKeq_ge : (1 - δ' / 10) * Real.log (n : ℝ) ≤ Real.log (Keq_max : ℝ) := by
      have hp_lo_max : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) ≤ p_max := by
        have h1 : ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (1 / 2 : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) ≤ (m_max : ℝ) := by
          have hpos : 0 < ((2 - ε) / Real.log (n : ℝ)) * (N : ℝ) := by positivity
          nlinarith only [h1, h1_le_mmax, hδ'_le1, hpos]
        dsimp only [p_max]; rw [le_div_iff₀ hN_pos]; linarith only [h2]
      have hq_ge_p : p_max ≤ q_max := by
        have hp1 : p_max < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hmmax_lt)
        dsimp only [q_max]; linarith only [log_one_sub_le hp1]
      have hqs_ub : q_max * ((n : ℝ) / (Keq_max : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have hlk : Real.log (Keq_max : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hKeq_pos (by exact_mod_cast hKeq_n)
        have h200 : 200 / Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by rw [div_le_iff₀ hlogn_pos]; nlinarith only [hlogn12]
        linarith only [(abs_le.mp hloc_max.2.2.2.2.2.2).2, hlk, h200]
      have hK_lb : ((2 - ε) / 10) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (Keq_max : ℝ) := by
        have h1 : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) / (Keq_max : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (le_trans hp_lo_max hq_ge_p) (by positivity)) hqs_ub
        have h2 := mul_le_mul_of_nonneg_right h1 hKeq_pos.le
        have hrew : (1 / 2 : ℝ) * ((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) / (Keq_max : ℝ)) * (Keq_max : ℝ)
            = ((2 - ε) / 2) * ((n : ℝ) / Real.log (n : ℝ)) := by field_simp [hKeq_pos.ne', hlogn_pos.ne']
        rw [hrew] at h2
        have h3 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 3 * Real.log (n : ℝ))
        have hrhs : 3 * Real.log (n : ℝ) * (Keq_max : ℝ) / (3 * Real.log (n : ℝ)) = (Keq_max : ℝ) := by field_simp [hlogn_pos.ne']
        have hlhs : ((2 - ε) / 2) * ((n : ℝ) / Real.log (n : ℝ)) / (3 * Real.log (n : ℝ))
            = ((2 - ε) / 6) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by field_simp [hlogn_pos.ne']; ring
        rw [hrhs, hlhs] at h3
        have h10 : ((2 - ε) / 10) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ ((2 - ε) / 6) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
          have : 0 < 2 - ε := by linarith only [hε2]
          nlinarith only [this, show (0 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by positivity]
        exact le_trans h10 h3
      have h2e_pos : 0 < 2 - ε := by linarith only [hε2]
      have hlog_lb := Real.log_le_log (by positivity) hK_lb
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div hn_pos.ne' (by positivity), Real.log_pow] at hlog_lb
      have hlog_c : Real.log ((2 - ε) / 10) = -Real.log (10 / (2 - ε)) := by
        rw [Real.log_div h2e_pos.ne' (by norm_num), Real.log_div (by norm_num) h2e_pos.ne']; ring
      rw [hlog_c] at hlog_lb
      have h1 : Real.log (10 / (2 - ε)) ≤ (δ' / 100) * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hδ'_pos).mp hclog; linarith only [this, hlogn12]
      have h2 : 2 * Real.log (Real.log (n : ℝ)) ≤ (2 * δ' / 100) * Real.log (n : ℝ) := by
        have := (div_lt_iff₀ hlogn_pos).mp hll; linarith only [this]
      push_cast at hlog_lb
      have h3 : (3 * δ' / 100) * Real.log (n : ℝ) ≤ (δ' / 10) * Real.log (n : ℝ) := by nlinarith only [hδ'_pos, hlogn_pos]
      linarith only [hlog_lb, h1, h2, h3,
        show (1 - δ' / 10) * Real.log (n : ℝ) = Real.log (n : ℝ) - (δ' / 10) * Real.log (n : ℝ) by ring,
        show (δ' / 100) * Real.log (n : ℝ) + (2 * δ' / 100) * Real.log (n : ℝ) = (3 * δ' / 100) * Real.log (n : ℝ) by ring]
    have hqmax_ub : q_max ≤ ((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100) := by
      have hp_sm : p_max ≤ 2 / Real.log (n : ℝ) := le_trans hpmmax_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
      have hp_nn : 0 ≤ p_max := by dsimp only [p_max]; positivity
      have hq_quad : q_max ≤ p_max + p_max ^ 2 := by
        dsimp only [q_max]; linarith only [le_log_one_sub_quad hp_nn (by
          have : 2 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
          linarith only [hp_sm, this])]
      have hp_le_d : p_max ≤ δ' / 100 := by
        have h1 : 2 / Real.log (n : ℝ) ≤ δ' / 100 := by
          rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
          have := (div_le_iff₀ hδ'_pos).mp hclog
          have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div (by linarith only [hε2])]; linarith only [hε0])
          linarith only [this, hlog_pos_c]
        exact le_trans hp_sm h1
      have h1 : p_max + p_max ^ 2 ≤ p_max * (1 + δ' / 100) := by nlinarith only [hp_le_d, hp_nn]
      exact le_trans hq_quad (le_trans h1 (mul_le_mul_of_nonneg_right hpmmax_hi (show 0 ≤ 1 + δ' / 100 by positivity)))
    have hKeq_ub : (Keq_max : ℝ) ≤ (n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)) := by
      have hden_pos : 0 < 2 * (1 - δ' / 8) * Real.log (n : ℝ) := by
        have : 0 < 1 - δ' / 8 := by linarith only [hδ'_le1]
        positivity
      rw [le_div_iff₀ hden_pos]
      have hqs_lb : 2 * (1 - δ' / 8) * Real.log (n : ℝ) ≤ q_max * ((n : ℝ) / (Keq_max : ℝ)) := by
        have h200 : 200 / Real.log (n : ℝ) ≤ (δ' / 20) * Real.log (n : ℝ) := by
          rw [div_le_iff₀ hlogn_pos]
          have := (div_le_iff₀ hδ'_pos).mp hclog
          have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div (by linarith only [hε2])]; linarith only [hε0])
          nlinarith only [this, hlog_pos_c, hlogn12]
        linarith only [(abs_le.mp hloc_max.2.2.2.2.2.2).1, hlogKeq_ge, h200]
      have hmul := mul_le_mul_of_nonneg_left hqs_lb hKeq_pos.le
      have hrw : (Keq_max : ℝ) * (q_max * ((n : ℝ) / (Keq_max : ℝ))) = (n : ℝ) * q_max := by field_simp [hKeq_pos.ne']
      rw [hrw] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_left hqmax_ub hn_pos.le)
    have hI_pos : 0 < (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have : 0 < 2 - ε := by linarith only [hε2]
      positivity
    have hnum_le : ((badSetEqGnm ε ω₀ ω n).card : ℝ)
        ≤ ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
          * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ)) :=
      le_trans hbad_card (mul_le_mul_of_nonneg_right hKeq_ub (by positivity))
    have h2e_pos : 0 < 2 - ε := by linarith only [hε2]
    have h1m8_pos : 0 < 1 - δ' / 8 := by linarith only [hδ'_le1]
    have hdiv := div_le_div₀ (by positivity) hnum_le hI_pos hI_card
    refine le_trans hdiv ?_
    have h6sqrt : 6 / Real.sqrt (Real.log (n : ℝ)) ≤ δ' / 20 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogn_pos) (by norm_num)]
      have := (div_le_iff₀ hδ'_pos).mp hsqrt_b; linarith only [this]
    have hN_lb : (1 - δ' / 100) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
      rw [choose_two_cast]
      have h1n : 1 / (n : ℝ) ≤ δ' / 100 := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
        have h2 := (div_le_iff₀ hδ'_pos).mp hclog
        have hlog_pos_c : 0 ≤ Real.log (10 / (2 - ε)) := Real.log_nonneg (by rw [one_le_div h2e_pos]; linarith only [hε0])
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        nlinarith only [h1, h2, hlog_pos_c, hδ'_pos]
      have hrew : (n : ℝ) * ((n : ℝ) - 1) / 2 = (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by field_simp [hn_pos.ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith only [h1n]) (by positivity)
    have hden_lb : (1 - δ' / 10) * (1 - δ' / 100) * (((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        ≤ (1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)) := by
      have : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have hm := mul_le_mul_of_nonneg_left hN_lb (show 0 ≤ (1 - δ' / 10) * ((2 - ε) / Real.log (n : ℝ)) by positivity)
      linarith only [hm]
    have h2 : ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
          * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
          / ((1 - δ' / 10) * (((2 - ε) / Real.log (n : ℝ)) * (N : ℝ)))
        ≤ ((1 + δ' / 100) * (1 + δ' / 20) / ((1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100))) / Real.log (n : ℝ) := by
      have hpos_den : 0 < (1 - δ' / 10) * (1 - δ' / 100) * (((2 - ε) / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2)) := by
        have h1 : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
        have h2 : 0 < 1 - δ' / 100 := by linarith only [hδ'_le1]
        positivity
      have hnum2 : ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
            * ((1 + 6 / Real.sqrt (Real.log (n : ℝ))) * (n : ℝ))
          ≤ ((n : ℝ) * (((2 - ε) / Real.log (n : ℝ)) * (1 + δ' / 100)) / (2 * (1 - δ' / 8) * Real.log (n : ℝ)))
            * ((1 + δ' / 20) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [h6sqrt]) hn_pos.le) (by positivity)
      have hstep1 := div_le_div₀ (by positivity) hnum2 hpos_den hden_lb
      refine le_trans hstep1 (le_of_eq ?_)
      have hne2 : 1 - δ' / 8 ≠ 0 := h1m8_pos.ne'
      have hne3 : 1 - δ' / 10 ≠ 0 := by linarith only [hδ'_le1]
      have hne4 : 1 - δ' / 100 ≠ 0 := by linarith only [hδ'_le1]
      field_simp [hn_pos.ne', hlogn_pos.ne', h2e_pos.ne', hne2, hne3, hne4]
    refine le_trans h2 (div_le_div_of_nonneg_right ?_ hlogn_pos.le)
    have hden_pos : 0 < (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100) := by
      have h1 : 0 < 1 - δ' / 10 := by linarith only [hδ'_le1]
      have h2 : 0 < 1 - δ' / 100 := by linarith only [hδ'_le1]
      positivity
    rw [div_le_iff₀ hden_pos]
    have hden_ge : 1 - (1 / 4 : ℝ) * δ' ≤ (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100) := by
      have h1 : (1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100)
          = 1 - (235 / 1000 : ℝ) * δ' + (1475 / 100000 : ℝ) * δ' ^ 2 - (1 / 8000 : ℝ) * δ' ^ 3 := by ring
      have h3 : δ' ^ 3 ≤ δ' ^ 2 := by nlinarith only [hδ'_pos, hδ'_le1, sq_nonneg δ']
      nlinarith only [h1, h3, hδ'_pos, sq_nonneg δ']
    have hprod_le : (1 + δ' / 100) * (1 + δ' / 20) ≤ (1 + δ') * (1 - (1 / 4 : ℝ) * δ') := by
      nlinarith only [hδ'_pos, hδ'_le1, sq_nonneg δ']
    have hmono_δ : (1 + δ') * (1 - (1 / 4 : ℝ) * δ') ≤ (1 + δ) * ((1 - δ' / 8) * (1 - δ' / 10) * (1 - δ' / 100)) := by
      exact mul_le_mul (by linarith only [hδ'_leδ]) hden_ge (by linarith only [hδ'_le1]) (by linarith only [hδ])
    exact le_trans hprod_le hmono_δ

end ChiGnpE2E
