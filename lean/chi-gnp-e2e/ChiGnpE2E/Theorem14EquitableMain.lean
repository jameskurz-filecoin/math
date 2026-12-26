module

public import ChiGnpE2E.Theorem14StepAndMultistep
public import ChiGnpE2E.MainTheorem11
import Mathlib.Tactic

/-!
# Paper 13 — Theorem 1.4(a),(c) & Sharp Threshold Location (`Theorem14EquitableMain`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves:
1. **Stirling-free sharp threshold location (`threshold_qs_sharp_location`):**
   For EVERY `n ≥ 10000`, EVERY `M` with `(1/2) n^{-2/3} (log n)^2 ≤ M / C(n, 2) ≤ 3 / log n`,
   and EVERY `η ∈ [1 / log n, 1]`, locates BOTH `K := K_gnm n M η` and `K_eq := K_eq_gnm n M η`
   with sharp error `|q_M * (n / K) - 2 * log K| ≤ 200 / Real.log n` and
   `|q_M * (n / K_eq) - 2 * log K_eq| ≤ 200 / Real.log n` (usable directly by the sharp Region II
   second-moment engine for Theorems 1.1(b)–(c) and 1.4(b), as well as Lemma 6.2!).
2. **Lemma 6.2 (`K_eq_gnm_gap_bounds` & `K_eq_gnm_gap_asymptotic`):**
   - Full range: `0 ≤ K_eq(n, M) - K(n, M) ≤ ⌈2 * Δ_raw⌉ + 2 = o(K / log K)`.
   - Above `n^{-1/2} log n`: `(1 - δ) * Δ(n, M) ≤ K_eq(n, M) - K(n, M) ≤ (1 + δ) * Δ(n, M)`
     with `Δ(n, M) := (log (2 π / p) / (2 * log (n * p))) * (K(n, M)^2 / n) → ∞`.
3. **Uniform equitable second-moment closure (`equitable_second_moment_asymptotic`):**
   Applies `generic_subset_second_moment_unified_coarse` + `equitableColorings_eq_tameColorings`
   + Lemma 6.1 (`zero_stirling_step_eq_ge_sqrt` / `zero_stirling_step_eq_lt_sqrt`) across the entire
   typical edge window `M ∈ 𝓜`.
4. **Theorem 1.4(a) (`main_thm_1_4a_equitable_common_center`, `main_thm_1_4a_equitable_gnm`,
   `main_thm_1_4a_equitable_gnp`):**
   Unconditional explicit two-point concentration `χ_eq(G) ∈ {K_eq, K_eq + 1}` on native
   `SimpleGraph (Fin n)` and native `equitableChromaticNumber` for BOTH `G(n, p)` and `G(n, m)`!
5. **Theorem 1.4(c) (`main_thm_1_4c_separation_gnp_gnm`):**
   Exact three-point separation `χ_eq(G) - χ(G) ∈ {K_eq - K - 1, K_eq - K, K_eq - K + 1}` and
   two-sided diverging asymptotic gap `(1 + o(1)) * (log (2 π / p) / (2 * log (n * p))) * (K^2 / n) → ∞`
   in BOTH `G(n, p)` and `G(n, m)`!
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Elementary Bounds for `Z_eq_gnm`, `Z_all_gnm`, and Sharp Threshold Location -/

/-- Exact Stirling-free lower bound on `Z_eq_gnm n M k` (exact analogue of `Z_all_gnm_ge_equitable`
for equitable colorings): whenever `2 ≤ n`, `1 ≤ k ≤ n`, and `M + equitableMonoPairs n k < n.choose 2`:
`exp (n * (log k - q_eff * (n / k + 1) / 2) - k * (2 * log n + 5)) ≤ Z_eq_gnm n M k`. -/
theorem Z_eq_gnm_ge_equitable {n M k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hMF : M + equitableMonoPairs n k < n.choose 2) :
    let F_eq := equitableMonoPairs n k
    let p_eff : ℝ := (M : ℝ) / ((n.choose 2 - F_eq : ℕ) : ℝ)
    let q_eff : ℝ := -Real.log (1 - p_eff)
    Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q_eff * ((n : ℝ) / (k : ℝ) + 1) / 2)
        - (k : ℝ) * (2 * Real.log (n : ℝ) + 5))
      ≤ Z_eq_gnm n M k := by
  intro F_eq p_eff q_eff
  have hNF_pos : (0 : ℝ) < ((n.choose 2 - F_eq : ℕ) : ℝ) := by exact_mod_cast (show 0 < n.choose 2 - F_eq by omega)
  have hp1 : p_eff < 1 := by dsimp only [p_eff]; rw [div_lt_one hNF_pos]; exact_mod_cast (show M < n.choose 2 - F_eq by omega)
  have h1p_pos : 0 < 1 - p_eff := by linarith
  have hZ_ge : ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq / (k.factorial : ℝ) ≤ Z_eq_gnm n M k := by
    rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
    have hmul := mul_le_mul_of_nonneg_left
      (choose_sub_div_choose_ge_pow_eff (N := n.choose 2) (m := M) (F := F_eq) (by omega) (by omega))
      (Nat.cast_nonneg (equitableColorings n k).card)
    have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg k.factorial)
    rw [← mul_div_assoc] at hdiv
    exact hdiv
  -- Compare `(equitableColorings n k).card / k!` against `n! / (k! * ∏ (α c)!)`:
  set b := n / k
  set r := n % k
  have hb1 : 1 ≤ b := Nat.div_pos hkn hk1
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv_mod : k * b + r = n := by have := Nat.div_add_mod n k; omega
  let α : Fin k → ℕ := fun c => if (c : ℕ) < r then b + 1 else b
  have hα_sum : ∑ c : Fin k, α c = n := by
    have hsplit : ∑ c : Fin k, α c = (∑ c : Fin k, if (c : ℕ) < r then 1 else 0) + ∑ _c : Fin k, b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by dsimp only [α]; split_ifs <;> omega
    have hrcard : ∑ c : Fin k, (if (c : ℕ) < r then 1 else 0) = r := by
      rw [Finset.sum_boole]
      have hfilt : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => (c : ℕ) < r)).card = r := by
        trans (Finset.range r).card
        · refine Finset.card_bij (fun c _ => (c : ℕ)) (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
            (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, lt_trans (Finset.mem_range.mp hi) hr_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        · exact Finset.card_range r
      simpa using hfilt
    rw [hsplit, hrcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  let Fset := mapsWithProfile (n := n) α
  have hF_sub : Fset ⊆ equitableColorings n k := by
    intro σ hσ; rw [equitableColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    rw [(Finset.mem_filter.mp hσ).2 c]; dsimp only [α]; split_ifs <;> omega
  have hcard_ge : (Fset.card : ℝ) ≤ ((equitableColorings n k).card : ℝ) := by exact_mod_cast Finset.card_le_card hF_sub
  have hFeq_le : (F_eq : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := equitableMonoPairs_le_ns_half hk1
  have hmult : (Fset.card : ℝ) * ∏ c : Fin k, ((α c).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast card_maps_with_profile_mul_prod_factorial α hα_sum
  have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c).factorial : ℝ) :=
    Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hFcard : (Fset.card : ℝ) = (n.factorial : ℝ) / ∏ c : Fin k, ((α c).factorial : ℝ) :=
    eq_div_of_mul_eq hprod_pos.ne' hmult
  have hterm_pos : 0 < (Fset.card : ℝ) * (1 - p_eff) ^ F_eq / (k.factorial : ℝ) := by rw [hFcard]; positivity
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_ge (pow_nonneg h1p_pos.le F_eq)) (Nat.cast_nonneg _)) hZ_ge)
  rw [← Real.exp_log hterm_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [hFcard, Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'),
    Real.log_mul (by positivity) (pow_pos h1p_pos F_eq).ne',
    Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne') hprod_pos.ne',
    Real.log_prod fun c _ => Nat.cast_ne_zero.mpr (Nat.factorial_pos (α c)).ne',
    Real.log_pow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  -- Use `n! ≥ (n / e)^n` (from `n^n / n! ≤ exp n`), `k! ≤ k^k`, and `∏ (α c)! ≤ ∏ (e * (α c) * (α c / e)^(α c))`!
  have hlog_nfac : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hn_pos.le (n + 1)
      exact le_trans (Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))) hsum
    have h2 : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h1
    have hlog := Real.log_le_log (pow_pos hn_pos n) h2
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), Real.log_exp] at hlog
    linarith
  have hlog_kfac : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
    have h1 : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      exact le_trans (by exact_mod_cast hnat) (pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hkn) k)
    have := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) h1
    rwa [Real.log_pow] at this
  have hlog_α : ∀ c : Fin k, Real.log ((α c).factorial : ℝ)
      ≤ ((α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (α c : ℝ)) + (Real.log (n : ℝ) + 5) := by
    intro c
    have hα_pos : 1 ≤ α c := by dsimp only [α]; split_ifs <;> omega
    have hα_le_n : α c ≤ n := by
      have : α c ≤ ∑ j : Fin k, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      omega
    have hst := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos (α c))) (factorial_le_e_mul_pow_div_e hα_pos)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_ne_zero.mpr (by omega)),
      Real.log_exp, Real.log_pow, Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_pos 1).ne', Real.log_exp] at hst
    -- Bound `(α c) * log (α c) ≤ (α c) * log (n / k) + 2` (since `α c ≤ n / k + 1` ⇒ `log (α c / (n / k)) ≤ 1 / (n / k)`):
    have hα_le_s1 : (α c : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
      have hb_le : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
      dsimp only [α]; split_ifs <;> push_cast <;> linarith
    have hs_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
    have hlog_ratio : (α c : ℝ) * (Real.log (α c : ℝ) - Real.log ((n : ℝ) / (k : ℝ))) ≤ 2 := by
      have h1 : Real.log ((α c : ℝ) / ((n : ℝ) / (k : ℝ))) ≤ (α c : ℝ) / ((n : ℝ) / (k : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hα_pos) hs_pos)
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hs_pos.ne'] at h1
      have h2 : (α c : ℝ) / ((n : ℝ) / (k : ℝ)) - 1 ≤ 1 / ((n : ℝ) / (k : ℝ)) := by
        have := div_le_div_of_nonneg_right hα_le_s1 hs_pos.le
        rw [add_div, div_self hs_pos.ne'] at this; linarith
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (Nat.cast_nonneg (α c))
      have h4 : (α c : ℝ) * (1 / ((n : ℝ) / (k : ℝ))) ≤ 2 := by
        have hs1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
        have hα2 : (α c : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by linarith only [hα_le_s1, hs1]
        rw [mul_one_div, div_le_iff₀ hs_pos]; linarith only [hα2]
      linarith only [h3, h4]
    have hlog_αn : Real.log (α c : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hα_pos) (by exact_mod_cast hα_le_n)
    linarith only [hst, hlog_ratio, hlog_αn]
  have hsum_α : ∑ c : Fin k, Real.log ((α c).factorial : ℝ)
      ≤ ((n : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ)) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hlog_α c
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hsumR : ∑ c : Fin k, (α c : ℝ) = (n : ℝ) := by exact_mod_cast hα_sum
    rwa [hsumR] at h1
  have hq_nn : 0 ≤ q_eff := by dsimp only [q_eff]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_eff by dsimp only [p_eff]; positivity]
  have hqF : (F_eq : ℝ) * Real.log (1 - p_eff) = -q_eff * (F_eq : ℝ) := by dsimp only [q_eff]; ring
  have hqF_ge : -q_eff * ((n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2) ≤ -q_eff * (F_eq : ℝ) := by
    have := mul_le_mul_of_nonneg_left hFeq_le hq_nn; linarith
  rw [hqF]
  rw [Real.log_div hn_pos.ne' hk_pos.ne'] at hsum_α
  linarith only [hlog_nfac, hlog_kfac, hsum_α, hqF_ge]

/-- Elementary crude upper bound on `Z_all_gnm n M k`:
`Z_all_gnm n M k ≤ (k : ℝ) ^ n / ((k : ℝ) / Real.exp 1) ^ k * Real.exp (-q_M * n * (n / k - 1) / 2)`. -/
lemma Z_all_gnm_le_crude_exp {n M k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hMN : M < n.choose 2) :
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))
    Z_all_gnm n M k ≤ Real.exp ((n : ℝ) * Real.log (k : ℝ) - (k : ℝ) * (Real.log (k : ℝ) - 1)
        - q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) := by
  intro q_M
  set N := n.choose 2
  set F_eq := equitableMonoPairs n k
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp1 : p_M < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
  have h1p_pos : 0 < 1 - p_M := by linarith
  have hqM_nn : 0 ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_M by positivity]
  have hFeq_ge : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 ≤ (F_eq : ℝ) := by
    have hsq := equitableMonoPairs_sq_identity (n := n) hk1
    have hnat : n ^ 2 ≤ k * (2 * F_eq + n) := by
      dsimp only [F_eq]
      linarith [hsq, Nat.zero_le ((n % k) * (k - n % k))]
    have hR : (n : ℝ) ^ 2 ≤ (k : ℝ) * (2 * (F_eq : ℝ) + (n : ℝ)) := by exact_mod_cast hnat
    have hdiv := (div_le_iff₀ hk_pos).mpr (by linarith only [hR] : (n : ℝ) ^ 2 ≤ (2 * (F_eq : ℝ) + (n : ℝ)) * (k : ℝ))
    have hrew : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) = (n : ℝ) ^ 2 / (k : ℝ) - (n : ℝ) := by ring
    linarith only [hdiv, hrew]
  rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]
  have hsum_le : ∑ σ : Fin n → Fin k,
        (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
      ≤ (k : ℝ) ^ n * Real.exp (-q_M * (F_eq : ℝ)) := by
    calc ∑ σ : Fin n → Fin k,
          (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / (N.choose M : ℝ)
        ≤ ∑ _σ : Fin n → Fin k, Real.exp (-q_M * (F_eq : ℝ)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          set Fσ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
          have hge : F_eq ≤ Fσ := by have := equitableMonoPairs_le_card_monoEdges hk1 σ; rwa [card_monoEdges σ] at this
          have ht := choose_sub_div_choose_le_pow (N := N) (m := M) (F := Fσ) hMN.le (Nat.choose_pos (by omega))
          have hpow_le : (1 - p_M) ^ Fσ ≤ (1 - p_M) ^ F_eq := pow_le_pow_of_le_one h1p_pos.le (by linarith [show (0 : ℝ) ≤ p_M by positivity]) hge
          refine le_trans (le_trans ht hpow_le) (le_of_eq ?_)
          dsimp only [q_M, p_M]
          conv_lhs => rw [← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
          congr 1; ring
      _ = (k : ℝ) ^ n * Real.exp (-q_M * (F_eq : ℝ)) := by simp
  have hkfac_ge : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
      exact le_trans (Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))) hsum
    have h2 : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos (k : ℝ))]
    linarith only [h2, mul_comm (k.factorial : ℝ) (Real.exp (k : ℝ))]
  have hdiv : ((k : ℝ) ^ n * Real.exp (-q_M * (F_eq : ℝ))) / (k.factorial : ℝ)
      ≤ ((k : ℝ) ^ n * Real.exp (-q_M * (F_eq : ℝ))) / ((k : ℝ) / Real.exp 1) ^ k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hkfac_ge
  refine le_trans (le_trans (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)) hdiv) ?_
  have hrew : ((k : ℝ) ^ n * Real.exp (-q_M * (F_eq : ℝ))) / ((k : ℝ) / Real.exp 1) ^ k
      = Real.exp ((n : ℝ) * Real.log (k : ℝ) - (k : ℝ) * (Real.log (k : ℝ) - 1) - q_M * (F_eq : ℝ)) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hk_pos,
      mul_sub, mul_one, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hk_pos,
      div_pow, ← Real.exp_natCast_mul, mul_one, neg_mul, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', (pow_pos hk_pos k).ne']
  rw [hrew]
  refine Real.exp_le_exp.mpr ?_
  have hqF := mul_le_mul_of_nonneg_left hFeq_ge hqM_nn
  linarith only [hqF, show q_M * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) = q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 by ring]

set_option maxHeartbeats 800000 in
/-- **SHARP UNIFORM THRESHOLD LOCATION FOR BOTH `K_gnm` AND `K_eq_gnm`:**
Completely elementary and self-contained across the ENTIRE range `(1/2) n^{-2/3} (log n)^2 ≤ M / N ≤ 3 / log n`
and every `η ∈ [1 / log n, 1]`! Simultaneously proves for BOTH `K := K_gnm n M η` and `K_eq := K_eq_gnm n M η`:
- `n^{1/3} ≤ K ≤ K_eq ≤ n`, `10^94 + 1 ≤ K`, `(1/5) * (log n)^2 ≤ n / K_eq ≤ n / K`,
- `|q_M * (n / K) - 2 * log K| ≤ 200 / Real.log n`,
- `|q_M * (n / K_eq) - 2 * log K_eq| ≤ 200 / Real.log n`! -/
theorem threshold_qs_sharp_location {n M : ℕ} {η : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 3 / Real.log (n : ℝ))
    (hη_lo : 1 / Real.log (n : ℝ) ≤ η) (hη_hi : η ≤ 1) :
    let N := n.choose 2
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
    let K := K_gnm n M η
    let K_eq := K_eq_gnm n M η
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) ∧ (10 : ℕ) ^ 94 + 1 ≤ K ∧ K ≤ K_eq ∧ K_eq ≤ n ∧
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K_eq : ℝ) ∧
    |q_M * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 200 / Real.log (n : ℝ) ∧
    |q_M * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| ≤ 200 / Real.log (n : ℝ) := by
  intro N q_M K K_eq
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have hnat : 2 * N = n * (n - 1) := by
      dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hR, hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 11 := by
    have h1 : 3 / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 11 := by rw [div_le_div_iff₀ hlogn_pos (by positivity)]; linarith only [hlogn12]
    exact le_trans hpM_hi h1
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_31log : q_M ≤ (31 / 10 : ℝ) / Real.log (n : ℝ) := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    have h2 : p_M + p_M ^ 2 ≤ (31 / 30 : ℝ) * p_M := by nlinarith only [hpM_sm, hpM_pos]
    have h3 : (31 / 30 : ℝ) * p_M ≤ (31 / 10 : ℝ) / Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 31 / 30)
      linarith only [this, show (31 / 30 : ℝ) * (3 / Real.log (n : ℝ)) = (31 / 10 : ℝ) / Real.log (n : ℝ) by ring]
    linarith
  have hK_spec := K_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hK_le_Keq : K ≤ K_eq := K_gnm_le_K_eq_gnm (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hK1 : 1 ≤ K := hK_spec.1
  have hKn : K ≤ n := hK_spec.2.1
  have hKeq1 : 1 ≤ K_eq := hKeq_spec.1
  have hKeqn : K_eq ≤ n := hKeq_spec.2.1
  -- Step 1: Upper bound on `q_M * (n / k)` for ANY `k` with `1 / log n ≤ Z_all_gnm n M k` (applies to BOTH `K` and `K_eq`!):
  have hupper_qs : ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 / Real.log (n : ℝ) ≤ Z_all_gnm n M k →
      q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 4 / Real.log (n : ℝ) := by
    intro k hk1 hkn hZk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hcrude := Z_all_gnm_le_crude_exp (by omega : 2 ≤ n) hk1 hM_lt
    have hle := le_trans hZk hcrude
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_div one_ne_zero hlogn_pos.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
    -- Also show `k ≥ 3` so `log k - 1 ≥ 0`!
    have hk3 : 3 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      have hlogk_le1 : Real.log (k : ℝ) ≤ 1 := by
        have h1 := Real.log_le_log hk_pos hk_le2
        linarith [Real.log_two_lt_d9]
      have hnk_ge : (n : ℝ) / 2 ≤ (n : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left hn_pos.le hk_pos hk_le2
      have hq_nk : 10 ≤ q_M * ((n : ℝ) / (k : ℝ) - 1) := by
        have h1 : (n : ℝ) / 4 ≤ (n : ℝ) / (k : ℝ) - 1 := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnk_ge, hnR]
        have h2 := mul_le_mul (le_trans hpM_lo hqM_ge_p) h1 (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        have h3 : (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ q_M * ((n : ℝ) / (k : ℝ) - 1) := by
          rw [show (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / 4)
                = (1 / 8 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at h2
          exact h2
        have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        nlinarith only [h3, hn13, hlogn12]
      have hll : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
        have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_self hlogn_pos.le
        have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
        linarith
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have hn10k : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrewq : q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) = (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) := by ring
      nlinarith only [hlog, hk_le2, hlogk_le1, hlogk_nn, hq_nk, hll, hn10k, hrewq, hk_pos]
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
      have h1 : Real.exp 1 ≤ (k : ℝ) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    -- Note `k * (log k - 1) ≥ 0`, and `2 * log (log n) / n ≤ 1 / (10 * log n)`:
    have hll_n : 2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ (1 / 10 : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hlogn_pos]
      have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_self hlogn_pos.le
      have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
        rw [Real.log_rpow hn_pos] at h; linarith
      have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ 36 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_n 2
        conv_rhs at h1 => rw [mul_pow]; rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num at h1; linarith
      have hn23 : (1000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hll, hlog2_le, hn23, hsp, hlogn_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
    have h1 : q_M * ((n : ℝ) / (k : ℝ) - 1) ≤ 2 * Real.log (k : ℝ) + 2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
      have hkn_nn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ) - 1) := by nlinarith only [hk_pos, hlogk_ge1]
      have h2 : (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) ≤ (n : ℝ) * (2 * Real.log (k : ℝ)) + 2 * Real.log (Real.log (n : ℝ)) := by
        linarith only [hlog, hkn_nn, show q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 = (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) / 2 by ring]
      have hdiv := div_le_div_of_nonneg_right h2 hn_pos.le
      rw [mul_div_cancel_left₀ _ hn_pos.ne', add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      exact hdiv
    have hsum4 : (1 / 10 : ℝ) / Real.log (n : ℝ) + (31 / 10 : ℝ) / Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
      rw [show (1 / 10 : ℝ) / Real.log (n : ℝ) + (31 / 10 : ℝ) / Real.log (n : ℝ) = (32 / 10 : ℝ) / Real.log (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
    linarith only [h1, hll_n, hqM_le_31log, hsum4, show q_M * ((n : ℝ) / (k : ℝ) - 1) = q_M * ((n : ℝ) / (k : ℝ)) - q_M by ring]
  have hK_ub_qs := hupper_qs K hK1 hKn (le_trans hη_lo hK_spec.2.2.1)
  have hKeq_ub_qs := hupper_qs K_eq hKeq1 hKeqn (le_trans (le_trans hη_lo hKeq_spec.2.2.1) (Z_eq_gnm_le_Z_all_gnm n M K_eq))
  -- Step 2: From `hK_ub_qs`, immediately deduce `n^{1/3} ≤ K` and `10^94 + 1 ≤ K`!
  have hK_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have hqs_le : q_M * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
      have h4 : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      linarith only [hK_ub_qs, hlogK_le, h4, hlogn12]
    have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) (by positivity : 0 ≤ (n : ℝ) / (K : ℝ))) hqs_le
    have h2 := mul_le_mul_of_nonneg_right h1 hK_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (K : ℝ)) * (K : ℝ)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hK_pos.ne']
    rw [hrew, hsp] at h2
    have h4 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith only [h2, h4, hlogn_pos]
  have hK94 : (10 : ℕ) ^ 94 + 1 ≤ K := by
    have h1 : ((10 : ℝ) ^ 94 + 1) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by positivity) hn001 20
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (20 : ℕ) = (n : ℝ) ^ (20 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h4 : ((10 : ℝ) ^ 6) ^ (20 : ℕ) = (10 : ℝ) ^ 120 := by norm_num
      have h5 : (10 : ℝ) ^ 94 + 1 ≤ (10 : ℝ) ^ 120 := by norm_num
      linarith only [h2, h3, h4, h5, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (20 / 1000 : ℝ) ≤ 1 / 3 by norm_num)]
    exact_mod_cast le_trans h1 hK_lo
  -- Step 3: Upper bound `K_eq ≤ k_hi := ⌈4 * n * q_M / log n⌉` via `Z_eq_gnm_ge_equitable`, giving `n / K_eq ≥ (log n)^2 / 20`!
  set k_hi : ℕ := Nat.ceil (4 * (n : ℝ) * q_M / Real.log (n : ℝ))
  have hkhi_ge : 4 * (n : ℝ) * q_M / Real.log (n : ℝ) ≤ (k_hi : ℝ) := Nat.le_ceil _
  have hkhi_le : (k_hi : ℝ) ≤ 4 * (n : ℝ) * q_M / Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hkhi_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k_hi : ℝ) := by
    have h1 : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left (le_trans hpM_lo hqM_ge_p) (show 0 ≤ 4 * (n : ℝ) / Real.log (n : ℝ) by positivity)
      have hsp : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hrew1 : 4 * (n : ℝ) / Real.log (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
          = 2 * ((n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) * Real.log (n : ℝ) := by field_simp [hlogn_pos.ne']; ring
      have hrew2 : 4 * (n : ℝ) / Real.log (n : ℝ) * q_M = 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by ring
      rw [hrew1, hsp, hrew2] at ha
      exact ha
    have hlog1 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hlogn12]
    nlinarith only [hkhi_ge, h1, hlog1, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hkhi_1 : 1 ≤ k_hi := by
    have : (1 : ℝ) ≤ (k_hi : ℝ) := le_trans (Real.one_le_rpow hn_ge1 (by norm_num)) hkhi_ge_n13
    exact_mod_cast this
  have hkhi_le_n : k_hi ≤ n ∧ (k_hi : ℝ) ≤ 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have h1 : 4 * (n : ℝ) * q_M / Real.log (n : ℝ) ≤ (124 / 10 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hqM_le_31log (show 0 ≤ 4 * (n : ℝ) / Real.log (n : ℝ) by positivity)
      have hrew1 : 4 * (n : ℝ) / Real.log (n : ℝ) * q_M = 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by ring
      have hrew2 : 4 * (n : ℝ) / Real.log (n : ℝ) * ((31 / 10 : ℝ) / Real.log (n : ℝ)) = (124 / 10 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      linarith only [ha, hrew1, hrew2]
    have h2 : (1 : ℝ) ≤ (16 / 10 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogn_pos), one_mul]
      have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
        rw [Real.log_rpow hn_pos] at h; linarith
      have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ 36 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1' := pow_le_pow_left₀ hlogn_pos.le hlog_n 2
        conv_rhs at h1' => rw [mul_pow]; rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num at h1'; linarith
      have hn23 : (1000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hlog2_le, hn23, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
    have h3 : (k_hi : ℝ) ≤ 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      linarith only [hkhi_le, h1, h2, show (124 / 10 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + (16 / 10 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 = 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
    have h4 : 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
      have hlog2 : (14 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      nlinarith only [hlog2, hn_pos]
    exact ⟨by exact_mod_cast le_trans h3 h4, h3⟩
  have hKeq_le_khi : K_eq ≤ k_hi := by
    -- Show `1 ≤ Z_eq_gnm n M k_hi` via `Z_eq_gnm_ge_equitable`!
    have hkhi_pos : (0 : ℝ) < (k_hi : ℝ) := Nat.cast_pos.mpr hkhi_1
    have hFeq_le := equitableMonoPairs_le_ns_half (n := n) hkhi_1
    have hs_hi_le : (n : ℝ) / (k_hi : ℝ) ≤ Real.log (n : ℝ) / (4 * q_M) := by
      rw [div_le_div_iff₀ hkhi_pos (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hkhi_ge hlogn_pos.le
      rw [mul_div_cancel₀ _ hlogn_pos.ne'] at hm; linarith only [hm]
    have hFeq_N8 : (equitableMonoPairs n k_hi : ℝ) ≤ (N : ℝ) / 8 := by
      have hk1000 : (1000 : ℝ) ≤ (k_hi : ℝ) := le_trans (by norm_num) (le_trans hn001 (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hkhi_ge_n13))
      have hs_n : (n : ℝ) / (k_hi : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [hFeq_le, hs_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
    have hMF : M + equitableMonoPairs n k_hi < N := by
      exact_mod_cast (show ((M + equitableMonoPairs n k_hi : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hlb := Z_eq_gnm_ge_equitable (by omega : 2 ≤ n) hkhi_1 hkhi_le_n.1 hMF
    dsimp only at hlb
    set p_e : ℝ := (M : ℝ) / ((N - equitableMonoPairs n k_hi : ℕ) : ℝ)
    set q_e : ℝ := -Real.log (1 - p_e)
    have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - equitableMonoPairs n k_hi : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : equitableMonoPairs n k_hi ≤ N)]; linarith only [hFeq_N8]
    have hpe_le : p_e ≤ (8 / 7 : ℝ) * p_M := by
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
      linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
    have hpe_sm : p_e ≤ 1 / (10 : ℝ) ^ 10 := by linarith only [hpe_le, hpM_sm]
    have hqe_le : q_e ≤ (12 / 10 : ℝ) * q_M := by
      have h1 : q_e ≤ p_e + p_e ^ 2 := by
        dsimp only [q_e]; linarith only [le_log_one_sub_quad (show 0 ≤ p_e by dsimp only [p_e]; positivity) (by linarith only [hpe_sm])]
      have hpe_nn : 0 ≤ p_e := by dsimp only [p_e]; positivity
      nlinarith only [h1, hpe_le, hpe_sm, hpe_nn, hqM_ge_p]
    have hlog_khi : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k_hi : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hkhi_ge_n13; rwa [Real.log_rpow hn_pos] at this
    have hqe_term : q_e * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ (16 / 100 : ℝ) * Real.log (n : ℝ) := by
      have h1 : q_e * ((n : ℝ) / (k_hi : ℝ)) ≤ (3 / 10 : ℝ) * Real.log (n : ℝ) := by
        have ha := mul_le_mul hqe_le hs_hi_le (by positivity) (by positivity)
        have hrew : (12 / 10 : ℝ) * q_M * (Real.log (n : ℝ) / (4 * q_M)) = (3 / 10 : ℝ) * Real.log (n : ℝ) := by
          field_simp [hqM_pos.ne']; ring
        linarith only [ha, hrew]
      have h2 : q_e ≤ 1 := by linarith only [hqe_le, hqM_le_31log, show (31 / 10 : ℝ) / Real.log (n : ℝ) ≤ 1 / 2 by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]]
      linarith only [h1, h2, hlogn12]
    have hpen : (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hkhi_le_n.2 (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn12])
      have h2 : 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ) + 5) ≤ 42 * (n : ℝ) / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]
        have hlin : 14 * (2 * Real.log (n : ℝ) + 5) ≤ 42 * Real.log (n : ℝ) := by linarith only [hlogn12]
        have hnlog : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith only [hlin, hnlog]
      have h3 : 42 * (n : ℝ) / Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hlogn_pos]
        have hsq : (42 : ℝ) ≤ (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
        nlinarith only [hsq, hn_pos]
      linarith only [h1, h2, h3]
    have hexp_ge0 : 0 ≤ (n : ℝ) * (Real.log (k_hi : ℝ) - q_e * ((n : ℝ) / (k_hi : ℝ) + 1) / 2) - (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) := by
      nlinarith only [hlog_khi, hqe_term, hpen, hn_pos, hlogn12]
    have hZ1 : η ≤ Z_eq_gnm n M k_hi := le_trans hη_hi (le_trans (Real.one_le_exp hexp_ge0) hlb)
    by_contra hgt; push Not at hgt
    have := hKeq_spec.2.2.2 k_hi hkhi_1 hgt
    linarith only [this, hZ1]
  have hs_eq_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K_eq : ℝ) := by
    have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
    have hKeq_le : (K_eq : ℝ) ≤ 14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := le_trans (by exact_mod_cast hKeq_le_khi) hkhi_le_n.2
    rw [le_div_iff₀ hKeq_pos]
    have hm := mul_le_mul_of_nonneg_left hKeq_le (show 0 ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity)
    have hrew : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (14 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) = (14 / 20 : ℝ) * (n : ℝ) := by
      field_simp [(sq_pos_of_pos hlogn_pos).ne']
    linarith only [hm, hrew, hn_pos]
  -- Step 4: Lower bound on `q_M * (n / k)` for ANY `k` with `K ≤ k ≤ K_eq` and `Z_eq_gnm n M (k - 1) < 1`:
  have hlower_qs : ∀ k : ℕ, K ≤ k → k ≤ K_eq → Z_eq_gnm n M (k - 1) < 1 →
      2 * Real.log (k : ℝ) - 200 / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
    intro k hk_ge hk_le hZlt
    set km := k - 1
    have hk_big : (10 : ℕ) ^ 94 + 1 ≤ k := le_trans hK94 hk_ge
    have hkm1 : 1 ≤ km := by omega
    have hkmn : km ≤ n := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm_pos : (0 : ℝ) < (km : ℝ) := Nat.cast_pos.mpr hkm1
    have hFeq_le := equitableMonoPairs_le_ns_half (n := n) hkm1
    have hkm_ge1000 : (1000 : ℝ) ≤ (km : ℝ) := by exact_mod_cast (show 1000 ≤ km by omega)
    have hs_km_n : (n : ℝ) / (km : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hkm_ge1000
    have hFeq_N8 : (equitableMonoPairs n km : ℝ) ≤ (N : ℝ) / 8 := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [hFeq_le, hs_km_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
    have hMF : M + equitableMonoPairs n km < N := by
      exact_mod_cast (show ((M + equitableMonoPairs n km : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hlb := Z_eq_gnm_ge_equitable (by omega : 2 ≤ n) hkm1 hkmn hMF
    dsimp only at hlb
    set p_e : ℝ := (M : ℝ) / ((N - equitableMonoPairs n km : ℕ) : ℝ)
    set q_e : ℝ := -Real.log (1 - p_e)
    have hexp_lt1 : Real.exp ((n : ℝ) * (Real.log (km : ℝ) - q_e * ((n : ℝ) / (km : ℝ) + 1) / 2) - (km : ℝ) * (2 * Real.log (n : ℝ) + 5)) < 1 :=
      lt_of_le_of_lt hlb hZlt
    have hneg : (n : ℝ) * (Real.log (km : ℝ) - q_e * ((n : ℝ) / (km : ℝ) + 1) / 2) - (km : ℝ) * (2 * Real.log (n : ℝ) + 5) < 0 := by
      by_contra hge; push Not at hge; linarith [Real.one_le_exp hge]
    -- Divide by `n > 0`: `log km - (km / n) * (2 log n + 5) < q_e * (n / km + 1) / 2`!
    have hdiv_n : Real.log (km : ℝ) - ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5)
        < q_e * ((n : ℝ) / (km : ℝ) + 1) / 2 := by
      have h1 : (n : ℝ) * (Real.log (km : ℝ) - ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5))
          < (n : ℝ) * (q_e * ((n : ℝ) / (km : ℝ) + 1) / 2) := by
        have hrew : (n : ℝ) * (((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5)) = (km : ℝ) * (2 * Real.log (n : ℝ) + 5) := by
          field_simp [hn_pos.ne']
        linarith only [hneg, hrew]
      exact lt_of_mul_lt_mul_left h1 hn_pos.le
    -- Bound `(km / n) * (2 log n + 5) ≤ 60 / log n`!
    have hpen : ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5) ≤ 60 / Real.log (n : ℝ) := by
      have hkm_le_Keq : (km : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show km ≤ K_eq by omega)
      have hkm_div : (km : ℝ) / (n : ℝ) ≤ 20 / (Real.log (n : ℝ)) ^ 2 := by
        have h1 : (K_eq : ℝ) / (n : ℝ) ≤ 20 / (Real.log (n : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hlogn_pos)]
          have hm := (le_div_iff₀ (Nat.cast_pos.mpr hKeq1)).mp hs_eq_lo; linarith only [hm]
        exact le_trans (div_le_div_of_nonneg_right hkm_le_Keq hn_pos.le) h1
      have h2 := mul_le_mul_of_nonneg_right hkm_div (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn12])
      have h3 : 20 / (Real.log (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ) + 5) ≤ 60 / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      linarith only [h2, h3]
    -- Bound `log k - log km ≤ 1 / log n`!
    have hlog_km : Real.log (k : ℝ) - 1 / Real.log (n : ℝ) ≤ Real.log (km : ℝ) := by
      have h1 : Real.log ((k : ℝ) / (km : ℝ)) ≤ (k : ℝ) / (km : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hkm_pos)
      rw [Real.log_div hk_pos.ne' hkm_pos.ne'] at h1
      have h2 : (k : ℝ) / (km : ℝ) - 1 = 1 / (km : ℝ) := by
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        rw [this]; field_simp [hkm_pos.ne']; ring
      have h3 : 1 / (km : ℝ) ≤ 1 / Real.log (n : ℝ) := by
        refine one_div_le_one_div_of_le hlogn_pos ?_
        have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
          rw [Real.log_rpow hn_pos] at h; linarith
        have hn16 : (6 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hlog_n13 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith only [hlog_n, hn16, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
        have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_lo (by exact_mod_cast hk_ge)
        have hlog2 : Real.log (n : ℝ) + 1 ≤ (k : ℝ) := by
          have : (2 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
            have hn16' : (12 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
            nlinarith only [hlog_n, hn16', hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
          linarith only [this, hk_ge_n13, hlogn12]
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        linarith only [hlog2, this]
      linarith only [h1, h2, h3]
    -- Bound `q_e * (n / km + 1) ≤ q_M * (n / k) + 20 / log n`!
    have hqe_ub : q_e * ((n : ℝ) / (km : ℝ) + 1) ≤ q_M * ((n : ℝ) / (k : ℝ)) + 20 / Real.log (n : ℝ) := by
      have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - equitableMonoPairs n km : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : equitableMonoPairs n km ≤ N)]; linarith only [hFeq_N8]
      have hpe_le : p_e ≤ (8 / 7 : ℝ) * p_M := by
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
        linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
      have hpe_sm : p_e ≤ 1 / (10 : ℝ) ^ 10 := by linarith only [hpe_le, hpM_sm]
      have hpe_ge : p_M ≤ p_e := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith only [hNF_ge, hN_pos]) (by exact_mod_cast Nat.sub_le N _)
      have hdp : p_e - p_M ≤ (8 / 7 : ℝ) * p_M * ((equitableMonoPairs n km : ℝ) / (N : ℝ)) := by
        have heq : p_e - p_M = p_e * ((equitableMonoPairs n km : ℝ) / (N : ℝ)) := by
          dsimp only [p_e, p_M]
          rw [Nat.cast_sub (by omega : equitableMonoPairs n km ≤ N)]
          have hne : (N : ℝ) - (equitableMonoPairs n km : ℝ) ≠ 0 := by linarith only [hFeq_N8, hN_pos]
          field_simp [hN_pos.ne', hne]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hpe_le (by positivity)
      have hdq : q_e - q_M ≤ 2 * (p_e - p_M) := by
        dsimp only [q_e, q_M]
        have h1 : (1 - p_M) / (1 - p_e) = 1 + (p_e - p_M) / (1 - p_e) := by
          field_simp [show (1 - p_e : ℝ) ≠ 0 by linarith only [hpe_sm]]; ring
        have h2 : Real.log ((1 - p_M) / (1 - p_e)) = -Real.log (1 - p_e) - (-Real.log (1 - p_M)) := by
          rw [Real.log_div (by linarith only [hpM_sm]) (by linarith only [hpe_sm])]; ring
        have h3 : Real.log (1 + (p_e - p_M) / (1 - p_e)) ≤ (p_e - p_M) / (1 - p_e) := by
          have hpos : 0 < 1 + (p_e - p_M) / (1 - p_e) := by
            have h1' : 0 ≤ p_e - p_M := by linarith only [hpe_ge]
            have h2' : 0 < 1 - p_e := by linarith only [hpe_sm]
            positivity
          linarith only [Real.log_le_sub_one_of_pos hpos]
        have h4 : (p_e - p_M) / (1 - p_e) ≤ 2 * (p_e - p_M) := by
          rw [div_le_iff₀ (by linarith only [hpe_sm])]; nlinarith only [hpe_ge, hpe_sm]
        rw [h1] at h2
        linarith only [h2, h3, h4]
      have hF_N : (equitableMonoPairs n km : ℝ) / (N : ℝ) ≤ 4 / (km : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hkm_pos]
        have h1 : (n : ℝ) / (km : ℝ) + 1 ≤ 2 * ((n : ℝ) / (km : ℝ)) := by
          have hs1 : (1 : ℝ) ≤ (n : ℝ) / (km : ℝ) := (one_le_div hkm_pos).mpr (by exact_mod_cast hkmn)
          linarith only [hs1]
        have h2 : (equitableMonoPairs n km : ℝ) ≤ (n : ℝ) ^ 2 / (km : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1 hn_pos.le
          have hrw : (n : ℝ) * (2 * ((n : ℝ) / (km : ℝ))) / 2 = (n : ℝ) ^ 2 / (km : ℝ) := by ring
          linarith only [hFeq_le, this, hrw]
        have h3 := mul_le_mul_of_nonneg_right h2 hkm_pos.le
        rw [div_mul_cancel₀ _ hkm_pos.ne'] at h3
        linarith only [h3, hN_ge]
      have hqe_close : q_e ≤ q_M * (1 + 10 / (km : ℝ)) := by
        have h1 : q_e - q_M ≤ (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) :=
          le_trans hdq (le_trans (by linarith only [hdp]) (mul_le_mul_of_nonneg_left hF_N (by positivity)))
        have h2 : (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) ≤ q_M * (10 / (km : ℝ)) := by
          have ha : (64 / 7 : ℝ) * p_M ≤ 10 * q_M := by linarith only [hqM_ge_p, hpM_pos]
          have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 / (km : ℝ) by positivity)
          linarith only [hb, show (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) = (64 / 7 : ℝ) * p_M * (1 / (km : ℝ)) by ring,
            show q_M * (10 / (km : ℝ)) = 10 * q_M * (1 / (km : ℝ)) by ring]
        linarith only [h1, h2]
      have hnk_ratio : (n : ℝ) / (km : ℝ) = ((n : ℝ) / (k : ℝ)) * (1 + 1 / (km : ℝ)) := by
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        rw [this]; field_simp [hkm_pos.ne', show (km : ℝ) + 1 ≠ 0 by positivity]
      have hqM_nk : q_M * ((n : ℝ) / (k : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have h1 : q_M * ((n : ℝ) / (k : ℝ)) ≤ q_M * ((n : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hK1) (by exact_mod_cast hk_ge)) hqM_pos.le
        have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hK1) (by exact_mod_cast hKn)
        have h4 : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [h1, hK_ub_qs, hlogK_le, h4, hlogn12]
      have h12_km : 12 / (km : ℝ) * (3 * Real.log (n : ℝ)) ≤ 10 / Real.log (n : ℝ) := by
        have hlog_n12 : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 12 : ℝ))
          rw [Real.log_rpow hn_pos] at h; linarith
        have hlog2_16 : (Real.log (n : ℝ)) ^ 2 ≤ 144 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h1' := pow_le_pow_left₀ hlogn_pos.le hlog_n12 2
          conv_rhs at h1' => rw [mul_pow]; rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num at h1'; linarith
        have hn16 : (10000 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hkm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (km : ℝ) := by
          have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_lo (by exact_mod_cast hk_ge)
          have hk_eq : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
          have hn13_2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith only [hn16, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
          linarith only [hk_ge_n13, hn13_2, hk_eq]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hkm_pos hlogn_pos]
        nlinarith only [hlog2_16, hn16, hsp, hkm_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
      have hprod : (1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ)) ≤ 1 + 12 / (km : ℝ) := by
        have h1 : 10 / (km : ℝ) ^ 2 ≤ 1 / (km : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hkm_pos) hkm_pos]; nlinarith only [hkm_ge1000, hkm_pos]
        have hexp : (1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ)) = 1 + 11 / (km : ℝ) + 10 / (km : ℝ) ^ 2 := by ring
        linarith only [hexp, h1, show 11 / (km : ℝ) + 1 / (km : ℝ) = 12 / (km : ℝ) by ring]
      have hmain : q_e * ((n : ℝ) / (km : ℝ)) ≤ q_M * ((n : ℝ) / (k : ℝ)) + 10 / Real.log (n : ℝ) := by
        rw [hnk_ratio]
        have h1 := mul_le_mul_of_nonneg_right hqe_close (show 0 ≤ (n : ℝ) / (k : ℝ) * (1 + 1 / (km : ℝ)) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ q_M * ((n : ℝ) / (k : ℝ)) by positivity)
        have h3 := mul_le_mul_of_nonneg_left hqM_nk (show 0 ≤ 12 / (km : ℝ) by positivity)
        linarith only [h1, h2, h3, h12_km,
          show q_M * (1 + 10 / (km : ℝ)) * ((n : ℝ) / (k : ℝ) * (1 + 1 / (km : ℝ)))
              = q_M * ((n : ℝ) / (k : ℝ)) * ((1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ))) by ring,
          show q_M * ((n : ℝ) / (k : ℝ)) * (1 + 12 / (km : ℝ))
              = q_M * ((n : ℝ) / (k : ℝ)) + 12 / (km : ℝ) * (q_M * ((n : ℝ) / (k : ℝ))) by ring]
      have hqe_10 : q_e ≤ 10 / Real.log (n : ℝ) := by
        have h1 : 10 / (km : ℝ) ≤ 1 := by rw [div_le_one hkm_pos]; linarith only [hkm_ge1000]
        have h2 : q_e ≤ 2 * q_M := by nlinarith only [hqe_close, h1, hqM_pos]
        have h3 : 2 * ((31 / 10 : ℝ) / Real.log (n : ℝ)) ≤ 10 / Real.log (n : ℝ) := by
          rw [show 2 * ((31 / 10 : ℝ) / Real.log (n : ℝ)) = (62 / 10 : ℝ) / Real.log (n : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
        linarith only [h2, hqM_le_31log, h3]
      linarith only [hmain, hqe_10, show q_e * ((n : ℝ) / (km : ℝ) + 1) = q_e * ((n : ℝ) / (km : ℝ)) + q_e by ring,
        show 10 / Real.log (n : ℝ) + 10 / Real.log (n : ℝ) = 20 / Real.log (n : ℝ) by ring]
    have hsum200 : 2 * (60 / Real.log (n : ℝ)) + 2 * (1 / Real.log (n : ℝ)) + 20 / Real.log (n : ℝ) ≤ 200 / Real.log (n : ℝ) := by
      rw [show 2 * (60 / Real.log (n : ℝ)) + 2 * (1 / Real.log (n : ℝ)) + 20 / Real.log (n : ℝ) = 142 / Real.log (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
    linarith only [hdiv_n, hpen, hlog_km, hqe_ub, hsum200]
  have hK_lb_qs : 2 * Real.log (K : ℝ) - 200 / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
    refine hlower_qs K le_rfl hK_le_Keq ?_
    exact lt_of_le_of_lt (Z_eq_gnm_le_Z_all_gnm n M (K - 1))
      (lt_of_lt_of_le (hK_spec.2.2.2 (K - 1) (by omega) (by omega)) hη_hi)
  have hKeq_lb_qs : 2 * Real.log (K_eq : ℝ) - 200 / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K_eq : ℝ)) := by
    refine hlower_qs K_eq hK_le_Keq le_rfl ?_
    exact lt_of_lt_of_le (hKeq_spec.2.2.2 (K_eq - 1) (by omega) (by omega)) hη_hi
  have h4_le_200 : 4 / Real.log (n : ℝ) ≤ 200 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
  refine ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hK_lb_qs, hK_ub_qs, h4_le_200]
  · rw [abs_le]; constructor <;> linarith only [hKeq_lb_qs, hKeq_ub_qs, h4_le_200]

/-! ### Part 2: Lemma 6.2 (`K_eq_gnm_gap_bounds` & `K_eq_gnm_gap_asymptotic`) -/

set_option maxHeartbeats 1200000 in
/-- **LEMMA 6.2 (EXACT NON-ASYMPTOTIC TWO-SIDED BOUNDS ON `K_eq(n, M) - K(n, M)`):**
Across the ENTIRE density range `(1/2) n^{-2/3} (log n)^2 ≤ M / N ≤ 3 / log n` and `η ∈ [1 / log n, 1]`,
defining `Δ_raw := ((K : ℝ) / 2) * Real.log (1 / q_M) / (((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ))`
(so `Δ_raw = (1 + o(1)) * (log (2 π / p) / (2 * log (n * p))) * (K^2 / n)`):
1. **Upper bound (full range):**
   `K_eq ≤ K + ⌈(1 + 200000 / Real.log (1 / q_M)) * Δ_raw⌉₊ + 1` (valid even when `Δ_raw = o(1)`!),
   and in particular `K_eq - K ≤ K / (100 * Real.log K)` across the ENTIRE range!
2. **Lower bound (whenever `Δ_raw ≥ 2` and `10^7 / log (1 / q_M) ≤ δ_rel ≤ 1 / 4`):**
   `K + ⌊(1 - δ_rel) * Δ_raw⌋₊ ≤ K_eq`! -/
theorem K_eq_gnm_gap_bounds {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n M : ℕ} {η : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hη_lo : 1 / Real.log (n : ℝ) ≤ η) (hη_hi : η ≤ 1)
    (hlogq_big : (10 : ℝ) ^ 6 ≤ Real.log (1 / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))) :
    let N := n.choose 2
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
    let K := K_gnm n M η
    let K_eq := K_eq_gnm n M η
    let Δ_raw : ℝ := ((K : ℝ) / 2) * Real.log (1 / q_M) / (((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ))
    (K_eq : ℝ) - (K : ℝ) ≤ (1 + 200000 / Real.log (1 / q_M)) * Δ_raw + 2 ∧
    (∀ δ_rel : ℝ, 200000 / Real.log (1 / q_M) ≤ δ_rel → δ_rel ≤ 1 / 4 → 2 / δ_rel ≤ Δ_raw →
      (1 - δ_rel) * Δ_raw - 2 ≤ (K_eq : ℝ) - (K : ℝ)) := by
  intro N q_M K K_eq Δ_raw
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hpM_hi3 : (M : ℝ) / (n.choose 2 : ℝ) ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3 hη_lo hη_hi
  dsimp only at hloc
  obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, hK_qs, hKeq_qs⟩ := hloc
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set s := (n : ℝ) / (K : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hK1 : 1 ≤ K := by omega
  have hKn : K ≤ n := le_trans hK_le_Keq hKeqn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_lo; rwa [Real.log_rpow hn_pos] at this
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith only [hlogK_ge3, hlogn12]
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 11 := by
    have h1 : 3 / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 11 := by rw [div_le_div_iff₀ hlogn_pos (by positivity)]; linarith only [hlogn12]
    exact le_trans hpM_hi3 h1
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hs_pos : 0 < s := div_pos hn_pos hK_pos
  have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s :=
    le_trans hs_eq_lo (div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast hK_le_Keq))
  have hlogq_big' : (10 : ℝ) ^ 6 ≤ Real.log (1 / q_M) := hlogq_big
  have hlogq_pos : 0 < Real.log (1 / q_M) := by linarith only [hlogq_big']
  have hlogq_le_logn : Real.log (1 / q_M) ≤ Real.log (n : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_M := by
      have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have h2 := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      linarith only [h2, hpM_lo, hqM_ge_p]
    have h2 : 1 / q_M ≤ (n : ℝ) := by
      have h3 : 1 / q_M ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ hqM_pos]
        have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le
        have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
        linarith only [hm, hsp]
      exact le_trans h3 (by calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _)
    exact Real.log_le_log (by positivity) h2
  have hΔ_nn : 0 ≤ Δ_raw := by dsimp only [Δ_raw]; positivity
  -- Key size bound: `Δ_raw ≤ K / (100 * (log n)^2) * log (1 / q_M) ≤ K / (100 * log n)`!
  have hΔ_le_K : Δ_raw ≤ (K : ℝ) / ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    dsimp only [Δ_raw]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (K : ℝ) / 2 * Real.log (1 / q_M) * ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2)
        ≤ (K : ℝ) * (((1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) * ((1 / 3 : ℝ) * Real.log (n : ℝ))) := by
      have ha : Real.log (1 / q_M) * (1 / 80 : ℝ) ≤ (1 / 60 : ℝ) * Real.log (n : ℝ) := by linarith only [hlogq_le_logn, hlogn_pos]
      have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (K : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity)
      linarith only [hb,
        show (K : ℝ) / 2 * Real.log (1 / q_M) * ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2)
            = (Real.log (1 / q_M) * (1 / 80 : ℝ)) * ((K : ℝ) * (Real.log (n : ℝ)) ^ 2) by ring,
        show (K : ℝ) * (((1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) * ((1 / 3 : ℝ) * Real.log (n : ℝ)))
            = ((1 / 60 : ℝ) * Real.log (n : ℝ)) * ((K : ℝ) * (Real.log (n : ℝ)) ^ 2) by ring]
    have h2 : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ≤ s * Real.log (K : ℝ) :=
      mul_le_mul hs_lo hlogK_ge3 (by positivity) (by positivity)
    nlinarith only [h1, h2, hK_pos]
  -- Helper: for ANY `k' ∈ [K, K + ⌈2 * Δ_raw⌉₊ + 2]`, `|q_M * (n / k') - 2 * log k'| ≤ 1 / 100`!
  have hqs_band : ∀ d : ℕ, (d : ℝ) ≤ 2 * Δ_raw + 3 →
      K + d ≤ n ∧ |q_M * ((n : ℝ) / ((K + d : ℕ) : ℝ)) - 2 * Real.log ((K + d : ℕ) : ℝ)| ≤ 1 / 100 := by
    intro d hd
    have hd_small : (d : ℝ) ≤ (K : ℝ) / (100 * Real.log (n : ℝ)) := by
      have h1 : 2 * Δ_raw ≤ (80 : ℝ) * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        linarith only [hΔ_le_K, show (K : ℝ) / ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2) = 40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring,
          show 2 * (40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2) = (80 : ℝ) * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
      have h2 : (80 : ℝ) * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (K : ℝ) / (200 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]
        have hlin : (16000 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
        have hkl : 0 ≤ (K : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith only [hlin, hkl]
      have h3 : (3 : ℝ) ≤ (K : ℝ) / (200 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
          rw [Real.log_rpow hn_pos] at h; linarith
        have hn16 : (3600 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hlog_n, hn16, hsp, hK_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
      linarith only [hd, h1, h2, h3, show (K : ℝ) / (200 * Real.log (n : ℝ)) + (K : ℝ) / (200 * Real.log (n : ℝ)) = (K : ℝ) / (100 * Real.log (n : ℝ)) by ring]
    have hkd_n : K + d ≤ n := by
      have h1 : (K : ℝ) ≤ (n : ℝ) / 2 := by
        have h1' : (2 : ℝ) ≤ s := by nlinarith only [hs_lo, hlogn12]
        have := (le_div_iff₀ hK_pos).mp h1'; linarith
      have hd_le_K : (d : ℝ) ≤ (K : ℝ) := le_trans hd_small (div_le_self hK_pos.le (by linarith only [hlogn12]))
      exact_mod_cast (show ((K + d : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith only [h1, hd_le_K])
    refine ⟨hkd_n, ?_⟩
    have hkd_pos : (0 : ℝ) < ((K + d : ℕ) : ℝ) := by positivity
    have hdiff_qs : 0 ≤ q_M * s - q_M * ((n : ℝ) / ((K + d : ℕ) : ℝ)) ∧
        q_M * s - q_M * ((n : ℝ) / ((K + d : ℕ) : ℝ)) ≤ 1 / 1000 := by
      have heq : q_M * s - q_M * ((n : ℝ) / ((K + d : ℕ) : ℝ)) = (q_M * s) * ((d : ℝ) / ((K + d : ℕ) : ℝ)) := by
        dsimp only [s]; push_cast; field_simp [hK_pos.ne', show (K : ℝ) + (d : ℝ) ≠ 0 by positivity]; ring
      rw [heq]
      refine ⟨by positivity, ?_⟩
      have hqs_ub : q_M * s ≤ 3 * Real.log (n : ℝ) := by
        have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [(abs_le.mp hK_qs).2, hlogK_le, h200, hlogn12]
      have hd_K : (d : ℝ) / ((K + d : ℕ) : ℝ) ≤ 1 / (100 * Real.log (n : ℝ)) := by
        have h1 : (d : ℝ) / ((K + d : ℕ) : ℝ) ≤ (d : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) hK_pos (by exact_mod_cast (show K ≤ K + d by omega))
        have h2 : (d : ℝ) / (K : ℝ) ≤ 1 / (100 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ hK_pos (by positivity)]
          linarith only [(le_div_iff₀ (by positivity)).mp (show (d : ℝ) ≤ (K : ℝ) / (100 * Real.log (n : ℝ)) from hd_small)]
        -- Actually just divide `hd_small` by `K`:
        have h2' := div_le_div_of_nonneg_right hd_small hK_pos.le
        have hrew : (K : ℝ) / (100 * Real.log (n : ℝ)) / (K : ℝ) = 1 / (100 * Real.log (n : ℝ)) := by field_simp [hK_pos.ne']
        linarith only [h1, h2', hrew]
      -- Better: `3 * log n / (100 * log n) = 3 / 100` — wait, `3 / 100 > 1 / 100`!
      -- Use `Δ_raw ≤ K / ((1/40) * (log n)^2)`, so `d ≤ 80 * K / (log n)^2 + 3 ≤ K / (1000 * log n)`!
      have hd_K2 : (d : ℝ) / ((K + d : ℕ) : ℝ) ≤ 1 / (10000 * Real.log (n : ℝ)) := by
        have h1 : (d : ℝ) / ((K + d : ℕ) : ℝ) ≤ (d : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) hK_pos (by exact_mod_cast (show K ≤ K + d by omega))
        have h1a : 2 * Δ_raw ≤ 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          linarith only [hΔ_le_K, show (K : ℝ) / ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2) = 40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring,
            show 2 * (40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2) = 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
        have h2a : 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (K : ℝ) / (20000 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]
          have hlin : (1600000 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
          have hkl : 0 ≤ (K : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith only [hlin, hkl]
        have h3a : (3 : ℝ) ≤ (K : ℝ) / (20000 * Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
            rw [Real.log_rpow hn_pos] at h; linarith
          have hn16 : (360000 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hlog_n, hn16, hsp, hK_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
        have hd_sm2 : (d : ℝ) ≤ (K : ℝ) / (10000 * Real.log (n : ℝ)) := by
          linarith only [hd, h1a, h2a, h3a, show (K : ℝ) / (20000 * Real.log (n : ℝ)) + (K : ℝ) / (20000 * Real.log (n : ℝ)) = (K : ℝ) / (10000 * Real.log (n : ℝ)) by ring]
        have h2' := div_le_div_of_nonneg_right hd_sm2 hK_pos.le
        have hrew : (K : ℝ) / (10000 * Real.log (n : ℝ)) / (K : ℝ) = 1 / (10000 * Real.log (n : ℝ)) := by field_simp [hK_pos.ne']
        linarith only [h1, h2', hrew]
      have hm := mul_le_mul hqs_ub hd_K2 (by positivity) (by positivity)
      have hrew : 3 * Real.log (n : ℝ) * (1 / (10000 * Real.log (n : ℝ))) = 3 / 10000 := by field_simp [hlogn_pos.ne']
      linarith only [hm, hrew]
    have hdiff_log : 0 ≤ Real.log ((K + d : ℕ) : ℝ) - Real.log (K : ℝ) ∧ Real.log ((K + d : ℕ) : ℝ) - Real.log (K : ℝ) ≤ 1 / 1000 := by
      refine ⟨sub_nonneg.mpr (Real.log_le_log hK_pos (by exact_mod_cast (show K ≤ K + d by omega))), ?_⟩
      have h1 : Real.log (((K + d : ℕ) : ℝ) / (K : ℝ)) ≤ ((K + d : ℕ) : ℝ) / (K : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkd_pos hK_pos)
      rw [Real.log_div hkd_pos.ne' hK_pos.ne'] at h1
      have h2 : ((K + d : ℕ) : ℝ) / (K : ℝ) - 1 = (d : ℝ) / (K : ℝ) := by push_cast; field_simp [hK_pos.ne']; ring
      have h3 : (d : ℝ) / (K : ℝ) ≤ 1 / (100 * Real.log (n : ℝ)) := by
        have := div_le_div_of_nonneg_right hd_small hK_pos.le
        rwa [show (K : ℝ) / (100 * Real.log (n : ℝ)) / (K : ℝ) = 1 / (100 * Real.log (n : ℝ)) by field_simp [hK_pos.ne']] at this
      have h4 : 1 / (100 * Real.log (n : ℝ)) ≤ 1 / 1000 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn12]
      linarith only [h1, h2, h3, h4]
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hK_qs).1, (abs_le.mp hK_qs).2, hdiff_qs.1, hdiff_qs.2, hdiff_log.1, hdiff_log.2, h200]
  have hK_spec := K_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  constructor
  · -- PART 1: UPPER BOUND `K_eq - K ≤ (1 + 200000 / log (1 / q_M)) * Δ_raw + 2`!
    set d_hi : ℕ := Nat.ceil ((1 + 200000 / Real.log (1 / q_M)) * Δ_raw) + 1
    have hd_hi_1 : 1 ≤ d_hi := by omega
    have hd_hi_ge : (1 + 200000 / Real.log (1 / q_M)) * Δ_raw + 1 ≤ (d_hi : ℝ) := by
      dsimp only [d_hi]; push_cast; linarith [Nat.le_ceil ((1 + 200000 / Real.log (1 / q_M)) * Δ_raw)]
    have hd_hi_le : (d_hi : ℝ) ≤ (1 + 200000 / Real.log (1 / q_M)) * Δ_raw + 2 := by
      dsimp only [d_hi]; push_cast
      have := (Nat.ceil_lt_add_one (show 0 ≤ (1 + 200000 / Real.log (1 / q_M)) * Δ_raw by positivity)).le
      linarith
    have hd_hi_2 : (d_hi : ℝ) ≤ 2 * Δ_raw + 3 := by
      have h200 : 200000 / Real.log (1 / q_M) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith only [hlogq_big']
      nlinarith only [hd_hi_le, h200, hΔ_nn]
    obtain ⟨hkhi_n, hqs_hi⟩ := hqs_band d_hi hd_hi_2
    -- Prove `η ≤ Z_eq_gnm n M (K + d_hi)`, whence `K_eq ≤ K + d_hi`!
    suffices hZeq_ge : η ≤ Z_eq_gnm n M (K + d_hi) by
      have hle : K_eq ≤ K + d_hi := by
        by_contra hgt; push Not at hgt
        linarith [hKeq_spec.2.2.2 (K + d_hi) (by omega) hgt, hZeq_ge]
      have hR : (K_eq : ℝ) ≤ (K : ℝ) + (d_hi : ℝ) := by exact_mod_cast hle
      linarith only [hR, hd_hi_le]
    have hms := Z_all_gnm_multistep_lower hn hK1 hd_hi_1 hkhi_n hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3 hqs_hi
    have hrat := Z_all_div_Z_eq_gnm_bounds hε0 hε2 hn (by omega : 1 ≤ K + d_hi) hkhi_n hM1 hM_lt hlogn hn001 hlog2_rpow hpM_lo hpM_hi hqs_hi
    dsimp only at hrat
    obtain ⟨hZeq_pos, hZall_pos, hqeff_pos, _, hlog_rat_ub⟩ := hrat
    set q_eff : ℝ := -Real.log (1 - (M : ℝ) / ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ))
    have hq_ge : q_M ≤ q_eff := by
      have hFeq_le_N : equitableMonoPairs n (K + d_hi) + M < N := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) (k := K + d_hi) (by omega)
        have hdiv : (n : ℝ) / ((K + d_hi : ℕ) : ℝ) ≤ s := div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast (show K ≤ K + d_hi by omega))
        have hK1000 : (1000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1000 ≤ K by omega)
        have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hK1000
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
          have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
          have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hR, hnR]
        have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnR]
        have hF8 : (equitableMonoPairs n (K + d_hi) : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [h1, hdiv, hs_n, h1n, hN_ge, hn_pos]
        have hM8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        exact_mod_cast (show ((equitableMonoPairs n (K + d_hi) + M : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF8, hM8, hN_pos])
      have hNF_pos : (0 : ℝ) < ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - equitableMonoPairs n (K + d_hi) by omega)
      have hpe_ge : p_M ≤ (M : ℝ) / ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNF_pos (by exact_mod_cast Nat.sub_le N _)
      have hpe_lt1 : (M : ℝ) / ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ) < 1 :=
        (div_lt_one hNF_pos).mpr (by exact_mod_cast (show M < N - equitableMonoPairs n (K + d_hi) by omega))
      dsimp only [q_M, q_eff]
      have hlog_le := Real.log_le_log (show 0 < 1 - (M : ℝ) / ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ) by linarith only [hpe_lt1])
        (show 1 - (M : ℝ) / ((N - equitableMonoPairs n (K + d_hi) : ℕ) : ℝ) ≤ 1 - (M : ℝ) / (N : ℝ) by dsimp only [p_M] at hpe_ge; linarith only [hpe_ge])
      linarith only [hlog_le]
    have hlogq_le : Real.log (1 / q_eff) ≤ Real.log (1 / q_M) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hqM_pos hq_ge)
    -- Show `log (Z_all(K + d_hi) / Z_all(K)) ≥ log (Z_all(K + d_hi) / Z_eq(K + d_hi))`, which gives `Z_eq(K + d_hi) ≥ Z_all(K) ≥ η`!
    have hZall_K_ge : η ≤ Z_all_gnm n M K := hK_spec.2.2.1
    have hZall_K_pos : 0 < Z_all_gnm n M K := lt_of_lt_of_le (by positivity) (le_trans hη_lo hZall_K_ge)
    have hstep_ge : (d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ)
          - 3 * Real.log (n : ℝ)
        ≤ Real.log (Z_all_gnm n M (K + d_hi) / Z_all_gnm n M K) := by
      have h1 : Real.exp ((d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ)
            - 3 * Real.log (n : ℝ)) ≤ Z_all_gnm n M (K + d_hi) / Z_all_gnm n M K :=
        (le_div_iff₀ hZall_K_pos).mpr (by rw [mul_comm]; exact hms.2)
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    suffices hcmp : ((K + d_hi : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) + 70000 * ((K + d_hi : ℕ) : ℝ)
        ≤ (d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ)
            - 3 * Real.log (n : ℝ) by
      have hlog_eq : Real.log (Z_all_gnm n M (K + d_hi) / Z_eq_gnm n M (K + d_hi))
          ≤ Real.log (Z_all_gnm n M (K + d_hi) / Z_all_gnm n M K) := le_trans hlog_rat_ub (le_trans hcmp hstep_ge)
      have hdiv_le : Z_all_gnm n M (K + d_hi) / Z_eq_gnm n M (K + d_hi) ≤ Z_all_gnm n M (K + d_hi) / Z_all_gnm n M K := by
        have := Real.exp_le_exp.mpr hlog_eq
        rwa [Real.exp_log (div_pos hZall_pos hZeq_pos), Real.exp_log (div_pos hZall_pos hZall_K_pos)] at this
      have hZ_ge_K : Z_all_gnm n M K ≤ Z_eq_gnm n M (K + d_hi) := by
        rw [div_le_div_iff₀ hZeq_pos hZall_K_pos] at hdiv_le
        exact le_of_mul_le_mul_left hdiv_le hZall_pos
      exact le_trans hZall_K_ge hZ_ge_K
    -- Verify the arithmetic inequality `hcmp`:
    have hd_K_sm : (d_hi : ℝ) / (K : ℝ) ≤ 1 / (100 * Real.log (n : ℝ)) := by
      have h1 : 2 * Δ_raw ≤ 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        linarith only [hΔ_le_K, show (K : ℝ) / ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2) = 40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring,
          show 2 * (40 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2) = 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
      have h2 : 80 * (K : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (K : ℝ) / (200 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]
        have hlin : (16000 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
        have hkl : 0 ≤ (K : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith only [hlin, hkl]
      have h3 : (3 : ℝ) ≤ (K : ℝ) / (200 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
          rw [Real.log_rpow hn_pos] at h; linarith
        have hn16 : (3600 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hlog_n, hn16, hsp, hK_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
      have hd_sm : (d_hi : ℝ) ≤ (K : ℝ) / (100 * Real.log (n : ℝ)) := by
        linarith only [hd_hi_2, h1, h2, h3, show (K : ℝ) / (200 * Real.log (n : ℝ)) + (K : ℝ) / (200 * Real.log (n : ℝ)) = (K : ℝ) / (100 * Real.log (n : ℝ)) by ring]
      have := div_le_div_of_nonneg_right hd_sm hK_pos.le
      rwa [show (K : ℝ) / (100 * Real.log (n : ℝ)) / (K : ℝ) = 1 / (100 * Real.log (n : ℝ)) by field_simp [hK_pos.ne']] at this
    have hkd_le_K : ((K + d_hi : ℕ) : ℝ) ≤ (K : ℝ) * (1 + 1 / (100 * Real.log (n : ℝ))) := by
      have hm := (div_le_iff₀ hK_pos).mp hd_K_sm; push_cast; linarith only [hm, show (K : ℝ) * (1 + 1 / (100 * Real.log (n : ℝ))) = (K : ℝ) + 1 / (100 * Real.log (n : ℝ)) * (K : ℝ) by ring]
    have hlogkd_ge : Real.log (K : ℝ) ≤ Real.log ((K + d_hi : ℕ) : ℝ) :=
      Real.log_le_log hK_pos (by exact_mod_cast (show K ≤ K + d_hi by omega))
    have h20_le : 20 / Real.log ((K + d_hi : ℕ) : ℝ) ≤ 100 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le hlogK_pos hlogkd_ge) hlogn_pos]; linarith only [hlogK_ge3, hlogkd_ge, hlogn_pos]
    have hs_ratio : s * (1 - 1 / (100 * Real.log (n : ℝ))) ≤ (n : ℝ) / ((K + d_hi : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / ((K : ℝ) * (1 + 1 / (100 * Real.log (n : ℝ)))) ≤ (n : ℝ) / ((K + d_hi : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hkd_le_K
      have h2 : s * (1 - 1 / (100 * Real.log (n : ℝ))) ≤ (n : ℝ) / ((K : ℝ) * (1 + 1 / (100 * Real.log (n : ℝ)))) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [s]; field_simp [hK_pos.ne']
        have hnn : 0 ≤ (n : ℝ) * (1 / (100 * Real.log (n : ℝ))) ^ 2 := by positivity
        nlinarith only [hnn]
      exact le_trans h2 h1
    have hstep_base : (1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ))
        ≤ (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ) := by
      have h1 : 1 - 100 / Real.log (n : ℝ) ≤ 1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ) := by linarith only [h20_le]
      have h1_nn : 0 ≤ 1 - 100 / Real.log (n : ℝ) := by
        have : 100 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [this]
      have h2_nn : 0 ≤ 1 - 1 / (100 * Real.log (n : ℝ)) := by
        have : 1 / (100 * Real.log (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hlogn12]
        linarith only [this]
      have hm := mul_le_mul (mul_le_mul h1 hs_ratio (mul_nonneg hs_pos.le h2_nn) (by linarith only [h1, h1_nn])) hlogkd_ge hlogK_pos.le (mul_nonneg (by linarith only [h1, h1_nn]) (by positivity))
      have hprod : 1 - 200 / Real.log (n : ℝ) ≤ (1 - 100 / Real.log (n : ℝ)) * (1 - 1 / (100 * Real.log (n : ℝ))) := by
        have h1' : 1 / (100 * Real.log (n : ℝ)) ≤ 100 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hlogn_pos]; linarith only [hlogn12]
        have hnn : 0 ≤ (100 / Real.log (n : ℝ)) * (1 / (100 * Real.log (n : ℝ))) := by positivity
        linarith only [h1', hnn,
          show 100 / Real.log (n : ℝ) + 100 / Real.log (n : ℝ) = 200 / Real.log (n : ℝ) by ring,
          show (1 - 100 / Real.log (n : ℝ)) * (1 - 1 / (100 * Real.log (n : ℝ)))
              = 1 - 100 / Real.log (n : ℝ) - 1 / (100 * Real.log (n : ℝ)) + (100 / Real.log (n : ℝ)) * (1 / (100 * Real.log (n : ℝ))) by ring]
      have h3 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ s * Real.log (K : ℝ) by positivity)
      linarith only [hm, h3,
        show (1 - 100 / Real.log (n : ℝ)) * (s * (1 - 1 / (100 * Real.log (n : ℝ)))) * Real.log (K : ℝ)
            = ((1 - 100 / Real.log (n : ℝ)) * (1 - 1 / (100 * Real.log (n : ℝ)))) * (s * Real.log (K : ℝ)) by ring]
    have hΔ_eq : Δ_raw * (s * Real.log (K : ℝ)) = (K : ℝ) / 2 * Real.log (1 / q_M) := by
      dsimp only [Δ_raw, s]; field_simp [hs_pos.ne', hlogK_pos.ne', hK_pos.ne']
    -- RHS ≥ `((1 + 200000 / log(1/q_M)) * Δ_raw + 1) * (1 - 200 / log n) * (s * log K) - 3 * log n`:
    have hrhs_ge : (1 + 190000 / Real.log (1 / q_M)) * ((K : ℝ) / 2 * Real.log (1 / q_M)) + (1 / 2 : ℝ) * (s * Real.log (K : ℝ)) - 3 * Real.log (n : ℝ)
        ≤ (d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ) - 3 * Real.log (n : ℝ) := by
      have h200n_half : 200 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have hbase_nn : 0 ≤ (1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)) := by
        have : 0 ≤ 1 - 200 / Real.log (n : ℝ) := by linarith only [h200n_half]
        exact mul_nonneg this (mul_nonneg hs_pos.le hlogK_pos.le)
      have h1 := mul_le_mul hd_hi_ge hstep_base hbase_nn (by positivity)
      have h200n : 200 / Real.log (n : ℝ) ≤ 1000 / Real.log (1 / q_M) := by
        rw [div_le_div_iff₀ hlogn_pos hlogq_pos]; linarith only [hlogq_le_logn, hlogq_pos]
      have hprod : 1 + 190000 / Real.log (1 / q_M) ≤ (1 + 200000 / Real.log (1 / q_M)) * (1 - 200 / Real.log (n : ℝ)) := by
        have h1' : (1 + 200000 / Real.log (1 / q_M)) * (200 / Real.log (n : ℝ)) ≤ 2000 / Real.log (1 / q_M) := by
          have ha : 200000 / Real.log (1 / q_M) ≤ 1 := by rw [div_le_one hlogq_pos]; linarith only [hlogq_big']
          have hb : (1 + 200000 / Real.log (1 / q_M)) * (200 / Real.log (n : ℝ)) ≤ 2 * (1000 / Real.log (1 / q_M)) :=
            mul_le_mul (by linarith only [ha]) h200n (by positivity) (by norm_num)
          linarith only [hb, show 2 * (1000 / Real.log (1 / q_M)) = 2000 / Real.log (1 / q_M) by ring]
        have hdiff : 190000 / Real.log (1 / q_M) + 2000 / Real.log (1 / q_M) ≤ 200000 / Real.log (1 / q_M) := by
          rw [show 190000 / Real.log (1 / q_M) + 2000 / Real.log (1 / q_M) = 192000 / Real.log (1 / q_M) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hlogq_pos.le
        linarith only [h1', hdiff,
          show (1 + 200000 / Real.log (1 / q_M)) * (1 - 200 / Real.log (n : ℝ))
              = 1 + 200000 / Real.log (1 / q_M) - (1 + 200000 / Real.log (1 / q_M)) * (200 / Real.log (n : ℝ)) by ring]
      have h2 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ Δ_raw * (s * Real.log (K : ℝ)) by positivity)
      have h3 : (1 / 2 : ℝ) * (s * Real.log (K : ℝ)) ≤ (1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [h200n_half]) (mul_nonneg hs_pos.le hlogK_pos.le)
      have h1' : ((1 + 200000 / Real.log (1 / q_M)) * (1 - 200 / Real.log (n : ℝ))) * (Δ_raw * (s * Real.log (K : ℝ)))
            + (1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ))
          ≤ (d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ) := by
        linarith only [h1,
          show ((1 + 200000 / Real.log (1 / q_M)) * Δ_raw + 1) * ((1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)))
              = ((1 + 200000 / Real.log (1 / q_M)) * (1 - 200 / Real.log (n : ℝ))) * (Δ_raw * (s * Real.log (K : ℝ)))
                + (1 - 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)) by ring,
          show (d_hi : ℝ) * ((1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ))
              = (d_hi : ℝ) * (1 - 20 / Real.log ((K + d_hi : ℕ) : ℝ)) * ((n : ℝ) / ((K + d_hi : ℕ) : ℝ)) * Real.log ((K + d_hi : ℕ) : ℝ) by ring]
      rw [← hΔ_eq]
      linarith only [h1', h2, h3]
    -- LHS ≤ `((K + d_hi) / 2) * log (1 / q_M) + 70000 * (K + d_hi) ≤ (1 + 190000 / log(1/q_M)) * (K / 2 * log(1/q_M))`:
    have hlhs_le : ((K + d_hi : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) + 70000 * ((K + d_hi : ℕ) : ℝ)
        ≤ (1 + 190000 / Real.log (1 / q_M)) * ((K : ℝ) / 2 * Real.log (1 / q_M)) := by
      have h1 : ((K + d_hi : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) ≤ ((K + d_hi : ℕ) : ℝ) / 2 * Real.log (1 / q_M) :=
        mul_le_mul_of_nonneg_left hlogq_le (by positivity)
      have h2 : ((K + d_hi : ℕ) : ℝ) ≤ (1 + 1 / (100 * Real.log (n : ℝ))) * (K : ℝ) := by linarith only [hkd_le_K]
      have h3 : 1 / (100 * Real.log (n : ℝ)) ≤ 1 / Real.log (1 / q_M) := by
        rw [div_le_div_iff₀ (by positivity) hlogq_pos]; linarith only [hlogq_le_logn, hlogn12]
      have h4 : ((K + d_hi : ℕ) : ℝ) ≤ (1 + 1 / Real.log (1 / q_M)) * (K : ℝ) := by nlinarith only [h2, h3, hK_pos]
      have h5 : (1 + 1 / Real.log (1 / q_M)) * (K : ℝ) ≤ (11 / 10 : ℝ) * (K : ℝ) := by
        have : 1 / Real.log (1 / q_M) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith only [hlogq_big']
        nlinarith only [this, hK_pos]
      have hrew : (1 + 190000 / Real.log (1 / q_M)) * ((K : ℝ) / 2 * Real.log (1 / q_M))
          = (K : ℝ) / 2 * Real.log (1 / q_M) + 95000 * (K : ℝ) := by field_simp [hlogq_pos.ne']; ring
      have hrew2 : (1 + 1 / Real.log (1 / q_M)) * (K : ℝ) / 2 * Real.log (1 / q_M)
          = (K : ℝ) / 2 * Real.log (1 / q_M) + (1 / 2 : ℝ) * (K : ℝ) := by field_simp [hlogq_pos.ne']
      have ha : ((K + d_hi : ℕ) : ℝ) / 2 * Real.log (1 / q_M) ≤ (K : ℝ) / 2 * Real.log (1 / q_M) + (1 / 2 : ℝ) * (K : ℝ) := by
        have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 2)) hlogq_pos.le
        linarith only [this, hrew2]
      have hb : 70000 * ((K + d_hi : ℕ) : ℝ) ≤ 77000 * (K : ℝ) := by linarith only [h4, h5]
      linarith only [h1, ha, hb, hrew, hK_pos]
    have hextra : 3 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.log (K : ℝ)) := by
      have hs100 : (100 : ℝ) ≤ s := by nlinarith only [hs_lo, hlogn12]
      nlinarith only [hs100, hlogK_ge3, hlogn12]
    linarith only [hlhs_le, hrhs_ge, hextra]
  · -- PART 2: LOWER BOUND `(1 - δ_rel) * Δ_raw - 2 ≤ K_eq - K`!
    intro δ_rel hδ_lo hδ_hi hΔ_big
    set d_lo : ℕ := Nat.floor ((1 - δ_rel) * Δ_raw) - 1
    have hδ_pos : 0 < δ_rel := lt_of_lt_of_le (by positivity) hδ_lo
    have hd_lo_1 : 1 ≤ d_lo := by
      have h1 : (2 : ℝ) ≤ (1 - δ_rel) * Δ_raw := by
        have h2 : (8 : ℝ) ≤ Δ_raw := by
          have := (div_le_iff₀ hδ_pos).mp hΔ_big
          have : (2 : ℝ) ≤ 2 := le_rfl
          nlinarith only [hΔ_big, hδ_hi, hδ_pos, (div_le_iff₀ hδ_pos).mp hΔ_big]
        nlinarith only [h2, hδ_hi]
      have hfl : 2 ≤ Nat.floor ((1 - δ_rel) * Δ_raw) := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hd_lo_le : (d_lo : ℝ) ≤ (1 - δ_rel) * Δ_raw - 1 := by
      have h1 : (Nat.floor ((1 - δ_rel) * Δ_raw) : ℝ) ≤ (1 - δ_rel) * Δ_raw :=
        Nat.floor_le (by nlinarith only [hΔ_nn, hδ_hi])
      have h2 : 1 ≤ Nat.floor ((1 - δ_rel) * Δ_raw) := by omega
      dsimp only [d_lo]; rw [Nat.cast_sub h2, Nat.cast_one]; linarith
    have hd_lo_ge : (1 - δ_rel) * Δ_raw - 2 ≤ (d_lo : ℝ) := by
      have h1 : (1 - δ_rel) * Δ_raw - 1 < (Nat.floor ((1 - δ_rel) * Δ_raw) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 - δ_rel) * Δ_raw)]
      have h2 : 1 ≤ Nat.floor ((1 - δ_rel) * Δ_raw) := by omega
      dsimp only [d_lo]; rw [Nat.cast_sub h2, Nat.cast_one]; linarith
    -- Prove `Z_eq_gnm n M (K + d) < η` for EVERY `d ≤ d_lo`, whence `K + d_lo < K_eq`!
    suffices hall : ∀ d : ℕ, d ≤ d_lo → Z_eq_gnm n M (K + d) < η by
      have hlt : K + d_lo < K_eq := by
        by_contra hle; push Not at hle
        have hd_le : K_eq - K ≤ d_lo := by omega
        have h1 := hall (K_eq - K) hd_le
        rw [Nat.add_sub_cancel' hK_le_Keq] at h1
        linarith only [h1, hKeq_spec.2.2.1]
      have hR : ((K + d_lo : ℕ) : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast hlt.le
      push_cast at hR; linarith only [hR, hd_lo_ge]
    intro d hd
    have hK_qs_100 : |q_M * s - 2 * Real.log (K : ℝ)| ≤ 1 / 100 :=
      le_trans hK_qs (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have hd_2 : (d : ℝ) ≤ 2 * Δ_raw + 3 := by
      have : (d : ℝ) ≤ (d_lo : ℝ) := by exact_mod_cast hd
      nlinarith only [this, hd_lo_le, hΔ_nn, hδ_pos]
    obtain ⟨hkd_n, hqs_kd⟩ := hqs_band d hd_2
    -- Note `Z_all_gnm n M (K - 1) < η`! Compare `Z_all_gnm n M (K + d)` to `Z_all_gnm n M (K - 1)` via `d + 1` steps!
    -- Even cleaner: `Z_all_gnm n M (K + d)` vs `Z_all_gnm n M (K - 1)` has `d + 1 ≤ (1 - δ_rel) * Δ_raw` steps!!
    -- WAIT A SECOND!! CHECK THAT!!
    -- Since `K - 1` has `Z_all_gnm n M (K - 1) < η`, using `Z_all_gnm_multistep_upper` from `K - 1` to `(K - 1) + (d + 1) = K + d`
    -- gives `log (Z_all(K + d) / Z_all(K - 1)) ≤ (d + 1) * (1 + 20 / log (K - 1)) * (n / (K - 1)) * log (K - 1) + 3 * log n`
    -- where `d + 1 ≤ d_lo + 1 ≤ (1 - δ_rel) * Δ_raw`!!
    -- So we NEVER need an upper bound on `Z_all_gnm n M K`!!
    set Km := K - 1
    have hKm1 : 1 ≤ Km := by omega
    have hKm_add : Km + (d + 1) = K + d := by omega
    have hKm_qs : |q_M * ((n : ℝ) / (Km : ℝ)) - 2 * Real.log (Km : ℝ)| ≤ 1 / 100 := by
      have hKm_pos : (0 : ℝ) < (Km : ℝ) := Nat.cast_pos.mpr hKm1
      have hK_eq_Km : (K : ℝ) = (Km : ℝ) + 1 := by exact_mod_cast (show K = Km + 1 by omega)
      have h1 : 0 ≤ q_M * ((n : ℝ) / (Km : ℝ)) - q_M * s ∧ q_M * ((n : ℝ) / (Km : ℝ)) - q_M * s ≤ 1 / 1000 := by
        have heq : q_M * ((n : ℝ) / (Km : ℝ)) - q_M * s = (q_M * s) / (Km : ℝ) := by
          dsimp only [s]; rw [hK_eq_Km]; field_simp [hKm_pos.ne', show (Km : ℝ) + 1 ≠ 0 by positivity]; ring
        rw [heq]; refine ⟨by positivity, ?_⟩
        have hqs_ub : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hK_qs_100).2, hlogK_le, hlogn12]
        have hKm_big : 3000 * Real.log (n : ℝ) ≤ (Km : ℝ) := by
          have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
            rw [Real.log_rpow hn_pos] at h; linarith
          have hn16 : (36000 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h1' : 3000 * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith only [hlog_n, hn16, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
          linarith only [h1', hK_lo, hK_eq_Km]
        rw [div_le_div_iff₀ hKm_pos (by norm_num)]; linarith only [hqs_ub, hKm_big]
      have h2 : 0 ≤ Real.log (K : ℝ) - Real.log (Km : ℝ) ∧ Real.log (K : ℝ) - Real.log (Km : ℝ) ≤ 1 / 1000 := by
        refine ⟨sub_nonneg.mpr (Real.log_le_log hKm_pos (by linarith only [hK_eq_Km])), ?_⟩
        have ha : Real.log ((K : ℝ) / (Km : ℝ)) ≤ (K : ℝ) / (Km : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hK_pos hKm_pos)
        rw [Real.log_div hK_pos.ne' hKm_pos.ne'] at ha
        have hb : (K : ℝ) / (Km : ℝ) - 1 = 1 / (Km : ℝ) := by rw [hK_eq_Km]; field_simp [hKm_pos.ne']; ring
        have hc : 1 / (Km : ℝ) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1000 ≤ Km by omega))
        linarith only [ha, hb, hc]
      have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      rw [abs_le]; constructor <;> linarith only [(abs_le.mp hK_qs).1, (abs_le.mp hK_qs).2, h1.1, h1.2, h2.1, h2.2, h200]
    have hms := Z_all_gnm_multistep_upper hn hKm1 (by omega : 1 ≤ d + 1) (by omega : Km + (d + 1) ≤ n)
      hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3 hKm_qs
    rw [hKm_add] at hms
    obtain ⟨hZKm_pos, hZkd_pos, hlog_ms⟩ := hms
    have hrat := Z_all_div_Z_eq_gnm_bounds hε0 hε2 hn (by omega : 1 ≤ K + d) hkd_n hM1 hM_lt hlogn hn001 hlog2_rpow hpM_lo hpM_hi hqs_kd
    dsimp only at hrat
    obtain ⟨hZeq_pos, _, hqeff_pos, hlog_rat_lb, _⟩ := hrat
    set q_eff : ℝ := -Real.log (1 - (M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ))
    have hlogq_ge : Real.log (1 / q_M) - 1 ≤ Real.log (1 / q_eff) := by
      have hFeq_N8 : (equitableMonoPairs n (K + d) : ℝ) ≤ (N : ℝ) / 8 := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) (k := K + d) (by omega)
        have hdiv : (n : ℝ) / ((K + d : ℕ) : ℝ) ≤ s := div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast (show K ≤ K + d by omega))
        have hK1000 : (1000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1000 ≤ K by omega)
        have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hK1000
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
          have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
          have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hR, hnR]
        have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnR]
        nlinarith only [h1, hdiv, hs_n, h1n, hN_ge, hn_pos]
      have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ) := by
        have hFN_le : equitableMonoPairs n (K + d) ≤ N := by
          have : (equitableMonoPairs n (K + d) : ℝ) ≤ (N : ℝ) := by linarith only [hFeq_N8, hN_pos]
          exact_mod_cast this
        rw [Nat.cast_sub hFN_le]
        linarith only [hFeq_N8]
      have hpe_le : (M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ) ≤ (8 / 7 : ℝ) * p_M := by
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
        linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
      have hpe_sm : (M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ) ≤ 1 / (10 : ℝ) ^ 10 := by linarith only [hpe_le, hpM_sm]
      have hqe_le2 : q_eff ≤ 2 * q_M := by
        have hnn : 0 ≤ (M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ) := by positivity
        have h1 : q_eff ≤ (M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ) + ((M : ℝ) / ((N - equitableMonoPairs n (K + d) : ℕ) : ℝ)) ^ 2 := by
          dsimp only [q_eff]
          have := le_log_one_sub_quad hnn (by linarith only [hpe_sm])
          linarith only [this]
        nlinarith only [h1, hpe_le, hpe_sm, hnn, hqM_ge_p]
      have h1 : Real.log (1 / (2 * q_M)) ≤ Real.log (1 / q_eff) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hqeff_pos hqe_le2)
      have h2 : Real.log (1 / (2 * q_M)) = Real.log (1 / q_M) - Real.log 2 := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hqM_pos.ne', one_div, Real.log_inv]; ring
      linarith only [h1, h2, Real.log_two_lt_d9]
    -- Show `log (Z_all(K + d) / Z_all(Km)) ≤ log (Z_all(K + d) / Z_eq(K + d))`, which gives `Z_eq(K + d) ≤ Z_all(Km) < η`!
    suffices hcmp : ((d + 1 : ℕ) : ℝ) * (1 + 20 / Real.log (Km : ℝ)) * ((n : ℝ) / (Km : ℝ)) * Real.log (Km : ℝ) + 3 * Real.log (n : ℝ)
        ≤ ((K + d : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) - 4 * ((K + d : ℕ) : ℝ) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) by
      have hlog_le : Real.log (Z_all_gnm n M (K + d) / Z_all_gnm n M Km)
          ≤ Real.log (Z_all_gnm n M (K + d) / Z_eq_gnm n M (K + d)) := le_trans hlog_ms (le_trans hcmp hlog_rat_lb)
      have hdiv_le : Z_all_gnm n M (K + d) / Z_all_gnm n M Km ≤ Z_all_gnm n M (K + d) / Z_eq_gnm n M (K + d) := by
        have := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log (div_pos hZkd_pos hZKm_pos), Real.exp_log (div_pos hZkd_pos hZeq_pos)] at this
      have hZ_le_Km : Z_eq_gnm n M (K + d) ≤ Z_all_gnm n M Km := by
        rw [div_le_div_iff₀ hZKm_pos hZeq_pos] at hdiv_le
        exact le_of_mul_le_mul_left hdiv_le hZkd_pos
      exact lt_of_le_of_lt hZ_le_Km (hK_spec.2.2.2 Km hKm1 (by omega))
    -- Verify `hcmp`:
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (1 - δ_rel) * Δ_raw := by
      have : (d : ℝ) ≤ (d_lo : ℝ) := by exact_mod_cast hd
      push_cast; linarith only [this, hd_lo_le]
    have hKm_pos : (0 : ℝ) < (Km : ℝ) := Nat.cast_pos.mpr hKm1
    have hK_eq_Km : (K : ℝ) = (Km : ℝ) + 1 := by exact_mod_cast (show K = Km + 1 by omega)
    have hlogKm_le : Real.log (Km : ℝ) ≤ Real.log (K : ℝ) := Real.log_le_log hKm_pos (by linarith only [hK_eq_Km])
    have hlogKm_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Km : ℝ) := by
      have h1 : (K : ℝ) / 2 ≤ (Km : ℝ) := by
        have hK10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 10 ≤ K by omega)
        linarith only [hK_eq_Km, hK10]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hK_pos.ne' (by norm_num)] at h2
      linarith only [h2, hlogK_ge3, Real.log_two_lt_d9, hlogn12]
    have h20_Km : 20 / Real.log (Km : ℝ) ≤ 100 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [hlogKm_ge, hlogn12]) hlogn_pos]; linarith only [hlogKm_ge, hlogn_pos]
    have hnk_Km : (n : ℝ) / (Km : ℝ) ≤ s * (1 + 2 / (K : ℝ)) := by
      rw [show s * (1 + 2 / (K : ℝ)) = (n : ℝ) / (K : ℝ) * (1 + 2 / (K : ℝ)) from rfl]
      rw [div_le_iff₀ hKm_pos]
      have : (n : ℝ) / (K : ℝ) * (1 + 2 / (K : ℝ)) * (Km : ℝ)
          = (n : ℝ) * ((1 + 1 / (K : ℝ) - 2 / (K : ℝ) ^ 2)) := by
        rw [show (Km : ℝ) = (K : ℝ) - 1 by linarith only [hK_eq_Km]]; field_simp [hK_pos.ne']; ring
      rw [this]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
      have h1 : 2 / (K : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]; nlinarith only [hK2, hK_pos]
      nlinarith only [h1, hn_pos]
    have h2K_log : 2 / (K : ℝ) ≤ 1 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hK_pos hlogn_pos]
      have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
        rw [Real.log_rpow hn_pos] at h; linarith
      have hn16 : (12 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hlog_n, hn16, hsp, hK_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
    have hstep_ub : (1 + 20 / Real.log (Km : ℝ)) * ((n : ℝ) / (Km : ℝ)) * Real.log (Km : ℝ)
        ≤ (1 + 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)) := by
      have h1 : 1 + 20 / Real.log (Km : ℝ) ≤ 1 + 100 / Real.log (n : ℝ) := by linarith only [h20_Km]
      have h2 : (n : ℝ) / (Km : ℝ) ≤ s * (1 + 1 / Real.log (n : ℝ)) := by nlinarith only [hnk_Km, h2K_log, hs_pos]
      have hm := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hlogKm_le (by linarith only [hlogKm_ge, hlogn12]) (by positivity)
      have hprod : (1 + 100 / Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ)) ≤ 1 + 200 / Real.log (n : ℝ) := by
        have h1' : 100 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
        have hexp : (1 + 100 / Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ))
            = 1 + 101 / Real.log (n : ℝ) + 100 / (Real.log (n : ℝ)) ^ 2 := by ring
        have hpos : 0 ≤ 1 / Real.log (n : ℝ) := by positivity
        have hsum : 101 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) ≤ 200 / Real.log (n : ℝ) := by
          rw [show 101 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 102 / Real.log (n : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
        linarith only [hexp, h1', hsum]
      have h3 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ s * Real.log (K : ℝ) by positivity)
      linarith only [hm, h3,
        show (1 + 100 / Real.log (n : ℝ)) * (s * (1 + 1 / Real.log (n : ℝ))) * Real.log (K : ℝ)
            = ((1 + 100 / Real.log (n : ℝ)) * (1 + 1 / Real.log (n : ℝ))) * (s * Real.log (K : ℝ)) by ring]
    have hΔ_eq : Δ_raw * (s * Real.log (K : ℝ)) = (K : ℝ) / 2 * Real.log (1 / q_M) := by
      dsimp only [Δ_raw, s]; field_simp [hs_pos.ne', hlogK_pos.ne', hK_pos.ne']
    have hlhs_ub : ((d + 1 : ℕ) : ℝ) * (1 + 20 / Real.log (Km : ℝ)) * ((n : ℝ) / (Km : ℝ)) * Real.log (Km : ℝ)
        ≤ (1 - δ_rel / 2) * ((K : ℝ) / 2 * Real.log (1 / q_M)) := by
      have h1 := mul_le_mul hd1_le hstep_ub (by positivity) (by nlinarith only [hΔ_nn, hδ_hi])
      have h200n : 200 / Real.log (n : ℝ) ≤ δ_rel / 4 := by
        have ha : 200 / Real.log (n : ℝ) ≤ 200 / Real.log (1 / q_M) :=
          div_le_div_of_nonneg_left (by norm_num) hlogq_pos hlogq_le_logn
        have hb : 200 / Real.log (1 / q_M) ≤ (1 / 4 : ℝ) * (200000 / Real.log (1 / q_M)) := by
          rw [show (1 / 4 : ℝ) * (200000 / Real.log (1 / q_M)) = 50000 / Real.log (1 / q_M) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hlogq_pos.le
        linarith only [ha, hb, hδ_lo]
      have hprod : (1 - δ_rel) * (1 + 200 / Real.log (n : ℝ)) ≤ 1 - δ_rel / 2 := by nlinarith only [h200n, hδ_pos, hδ_hi]
      have h2 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ Δ_raw * (s * Real.log (K : ℝ)) by positivity)
      rw [← hΔ_eq]
      linarith only [h1, h2,
        show (1 - δ_rel) * Δ_raw * ((1 + 200 / Real.log (n : ℝ)) * (s * Real.log (K : ℝ)))
            = ((1 - δ_rel) * (1 + 200 / Real.log (n : ℝ))) * (Δ_raw * (s * Real.log (K : ℝ))) by ring,
        show ((d + 1 : ℕ) : ℝ) * ((1 + 20 / Real.log (Km : ℝ)) * ((n : ℝ) / (Km : ℝ)) * Real.log (Km : ℝ))
            = ((d + 1 : ℕ) : ℝ) * (1 + 20 / Real.log (Km : ℝ)) * ((n : ℝ) / (Km : ℝ)) * Real.log (Km : ℝ) by ring]
    -- Compare RHS ≥ `(1 - δ_rel / 4) * (K / 2 * log (1 / q_M))` and gap `(δ_rel / 4) * (K / 2 * log(1/q_M)) ≥ 3 * log n + log(10^6 * n)`!
    have hrhs_lb : (1 - δ_rel / 4) * ((K : ℝ) / 2 * Real.log (1 / q_M)) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ))
        ≤ ((K + d : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) - 4 * ((K + d : ℕ) : ℝ) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) := by
      have hkd_ge_K : (K : ℝ) ≤ ((K + d : ℕ) : ℝ) := by exact_mod_cast (show K ≤ K + d by omega)
      have hkd_le_2K : ((K + d : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
        have h1 : (d : ℝ) ≤ (K : ℝ) := by
          have : (d : ℝ) ≤ 2 * Δ_raw + 3 := hd_2
          have h2 : 2 * Δ_raw ≤ (K : ℝ) / 2 := by
            have ha : 80 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hlogn12]
            have hb : 2 * Δ_raw ≤ (80 / (Real.log (n : ℝ)) ^ 2) * (K : ℝ) := by
              linarith only [hΔ_le_K,
                show (K : ℝ) / ((1 / 40 : ℝ) * (Real.log (n : ℝ)) ^ 2) = (40 / (Real.log (n : ℝ)) ^ 2) * (K : ℝ) by ring,
                show 2 * ((40 / (Real.log (n : ℝ)) ^ 2) * (K : ℝ)) = (80 / (Real.log (n : ℝ)) ^ 2) * (K : ℝ) by ring]
            nlinarith only [ha, hb, hK_pos]
          have hK10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 10 ≤ K by omega)
          linarith only [this, h2, hK10]
        push_cast; linarith only [h1]
      have hlogq_ge' : 0 ≤ Real.log (1 / q_M) - 1 := by linarith only [hlogq_big']
      have h1 : (K : ℝ) / 2 * (Real.log (1 / q_M) - 1) ≤ ((K + d : ℕ) : ℝ) / 2 * Real.log (1 / q_eff) :=
        mul_le_mul (by linarith only [hkd_ge_K]) hlogq_ge hlogq_ge' (by positivity)
      have h2 : (1 / 2 : ℝ) * (K : ℝ) + 4 * ((K + d : ℕ) : ℝ) ≤ (δ_rel / 4) * ((K : ℝ) / 2 * Real.log (1 / q_M)) := by
        have h3 : (1 / 2 : ℝ) * (K : ℝ) + 4 * ((K + d : ℕ) : ℝ) ≤ 9 * (K : ℝ) := by linarith only [hkd_le_2K, hK_pos]
        have h4 : 72 ≤ δ_rel * Real.log (1 / q_M) := by linarith [(div_le_iff₀ hlogq_pos).mp hδ_lo]
        nlinarith only [h3, h4, hK_pos]
      linarith only [h1, h2]
    have hgap_logn : 3 * Real.log (n : ℝ) + Real.log ((10 : ℝ) ^ 6 * (n : ℝ))
        ≤ (δ_rel / 4) * ((K : ℝ) / 2 * Real.log (1 / q_M)) := by
      have h1 : Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by positivity) hn_pos.ne']
        have h106 : Real.log ((10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 6 := Real.log_le_self (by positivity)
        linarith only [h106, hlogn12]
      have h2 : 5 * Real.log (n : ℝ) ≤ (K : ℝ) := by
        have hlog_n : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
          rw [Real.log_rpow hn_pos] at h; linarith
        have hn16 : (30 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hlog_n, hn16, hsp, hK_lo, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
      have h3 : 8 ≤ δ_rel * Real.log (1 / q_M) := by linarith [(div_le_iff₀ hlogq_pos).mp hδ_lo]
      have hmul := mul_le_mul h2 h3 (by norm_num) hK_pos.le
      have hmul' : 40 * Real.log (n : ℝ) ≤ (K : ℝ) * (δ_rel * Real.log (1 / q_M)) := by
        linarith only [hmul, show 5 * Real.log (n : ℝ) * 8 = 40 * Real.log (n : ℝ) by ring]
      have hmul8 : 5 * Real.log (n : ℝ) ≤ (δ_rel / 4) * ((K : ℝ) / 2 * Real.log (1 / q_M)) := by
        have h4 := mul_le_mul_of_nonneg_left hmul' (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [show (1 / 8 : ℝ) * (40 * Real.log (n : ℝ)) = 5 * Real.log (n : ℝ) by ring,
            show (1 / 8 : ℝ) * ((K : ℝ) * (δ_rel * Real.log (1 / q_M))) = (δ_rel / 4) * ((K : ℝ) / 2 * Real.log (1 / q_M)) by ring] at h4
        exact h4
      exact le_trans (by linarith only [h1]) hmul8
    linarith only [hlhs_ub, hrhs_lb, hgap_logn]

/-! ### Part 3: Uniform Equitable Second-Moment Closure & Flagship Theorem 1.4(a),(c) -/

set_option maxHeartbeats 1200000 in
/-- **UNIFORM FULL-RANGE EQUITABLE SECOND-MOMENT RATIO & GEOMETRIC LOWER-TAIL CLOSURE:**
Across the ENTIRE range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n` and every `ω(n) → ∞`
with `ω(n) ≤ log n`, uniformly over the typical edge window `|M - p n * C(n, 2)| ≤ ω n * √(p n (1 - p n) C(n, 2))`,
for `M_lo := M_minus n (p n) (ω n)` and `K_eq := K_eq_gnm n M_lo (1 / ω n)` (AND also at `M_ceil`):
1. `∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω n` (geometric lower-tail union bound, NO monotonicity assumed!),
2. At `k := K_eq + 1`, `0 < E[Y_eq(k)]` and `E[Y_eq(k)^2] / E[Y_eq(k)]^2 ≤ 1 + 3 / Real.log n`! -/
theorem equitable_window_lower_and_second_moment {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
    ∀ᶠ n : ℕ in atTop,
      ∀ M_ref : ℕ, M_ref ≤ n.choose 2 →
        |(M_ref : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) + 1 →
        let K_eq := K_eq_gnm n M_ref (1 / ω n)
        let k := K_eq + 1
        (∀ M : ℕ, M_ref ≤ M → M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω n) ∧
          0 < gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) ∧
          gnmExp n M (fun G => (equitableColoringCount G k : ℝ) ^ 2)
            / (gnmExp n M (fun G => (equitableColoringCount G k : ℝ))) ^ 2
            ≤ 1 + 3 / Real.log (n : ℝ)) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hω4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ ω n := hω_top.eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_hi, hω4, hω_ub, hω_sqrtp, hlog_big, hn001_big, hlog2_rpow] with
    n hn hplo hphi hωlo hωhi hωsp hlogbig hn001 hlog2div
  intro M_ref hMref_le hMref_win K_eq k M hMref_M hM_le hM_win
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogbig
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogbig
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2div
  have hlog_le_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn12]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hR, hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR; nlinarith only [hR, hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_lt1 : p n < 1 := by
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 := by
      refine le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
    linarith only [hphi, h1]
  -- Window deviation bound: `ω n * √(p n * (1 - p n) * N) + 1 ≤ (1 / 100) * p n * N` and also `≤ (ε / 100) * (N / log n)`!
  have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 ≤ (1 / 1000 : ℝ) * (p n * (N : ℝ)) := by
    have hpN_ge : (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
      have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast] at hm
      rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (2 : ℝ) / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
      have hpos_t : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
      linarith only [hm, hpos_t]
    have hsq_le : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hp2 : 0 ≤ (p n) ^ 2 := sq_nonneg _
      nlinarith only [hp_pos, hN_pos, hp2]
    have hsqrt_big : 2000 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hn43 : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hn001 2
        conv_rhs at h1 => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num at h1
        have h1' : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by linarith only [h1]
        exact le_trans h1' (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      nlinarith only [hpN_ge, hn43, sq_pos_of_pos hlogn_pos]
    have h1 : ω n * Real.sqrt (p n * (N : ℝ)) ≤ (1 / 2000 : ℝ) * (p n * (N : ℝ)) := by
      have ha : ω n ≤ (1 / 2000 : ℝ) * Real.sqrt (p n * (N : ℝ)) := by linarith only [hωhi, hsqrt_big]
      have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p n * (N : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb; exact hb
    have h2 : (1 : ℝ) ≤ (1 / 2000 : ℝ) * (p n * (N : ℝ)) := by
      have : (2000 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by linarith only [hsqrt_big, hlogn12]
      nlinarith [Real.sq_sqrt (show 0 ≤ p n * (N : ℝ) by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hsq_le (by linarith only [hωlo] : 0 ≤ ω n)
    linarith only [h1, h2, h3]
  -- Deduce `p_{M_ref}` and `p_M` bounds:
  have hwindow_p : ∀ M' : ℕ, M' ≤ N →
      |(M' : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 →
      1 ≤ M' ∧ M' < N ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) ∧
      (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) ∧
      |(M' : ℝ) / (N : ℝ) - p n| ≤ (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) := by
    intro M' hM'le hM'w
    have hloM : (999 / 1000 : ℝ) * (p n * (N : ℝ)) ≤ (M' : ℝ) := by linarith only [(abs_le.mp hM'w).1, hwin_sm]
    have hhiM : (M' : ℝ) ≤ (1001 / 1000 : ℝ) * (p n * (N : ℝ)) := by linarith only [(abs_le.mp hM'w).2, hwin_sm]
    have hM'1 : 1 ≤ M' := by
      have : (1 : ℝ) ≤ (M' : ℝ) := by linarith only [hloM, hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
      exact_mod_cast this
    have hpM'_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; nlinarith only [hloM, hplo, hN_pos]
    have hpM'_hi : (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have h1 : (M' : ℝ) / (N : ℝ) ≤ (1001 / 1000 : ℝ) * p n := by rw [div_le_iff₀ hN_pos]; linarith only [hhiM]
      -- Better: `|(M' / N) - p n| ≤ (1 / 1000) * p n` is too loose if `ε < 2/1000`!
      -- Use `(ω n * √(p n * N) + 1) / N ≤ (ε / 4) / log n`!
      have hdev : (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hlogn_pos]
        have h1' : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 ≤ 2 * Real.log (n : ℝ) * (n : ℝ) := by
          have ha : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (n : ℝ) := by
            rw [Real.sqrt_le_iff]
            have hp1m : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_lt1]
            exact ⟨hn_pos.le, by nlinarith only [hp1m, hN_le, hN_pos]⟩
          have hb := mul_le_mul hωhi ha (Real.sqrt_nonneg _) hlogn_pos.le
          have hc : (1 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) := by nlinarith only [hlogn12, hn_ge1]
          linarith only [hb, hc]
        have h2' : 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ (ε / 2) * ((n : ℝ) ^ 2 / 4) := by
          have hε_lo : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
            have hsq : ((10 : ℝ) ^ 6 / Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 := by
              rw [div_pow, div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
              have ha := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hlogn_ε
              nlinarith only [ha, hlogn12]
            nlinarith only [hsq, hε0, hlogn_pos]
          have hlog3 : 16 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
            have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
              have h1'' := pow_le_pow_left₀ hlogn_pos.le hlog_le_rpow 3
              conv_rhs at h1'' => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              norm_num at h1''; exact h1''
            have hn3 : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
                _ = (n : ℝ) := Real.rpow_one _
            nlinarith only [hl3, hn3, hn_pos]
          have hmul := mul_le_mul_of_nonneg_right hε_lo (show 0 ≤ (n : ℝ) ^ 2 / 8 by positivity)
          have hrew : (10 : ℝ) ^ 6 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 8) = ((10 : ℝ) ^ 6 * (n : ℝ)) * (n : ℝ) / (8 * Real.log (n : ℝ)) := by ring
          have h4 : 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ ((10 : ℝ) ^ 6 * (n : ℝ)) * (n : ℝ) / (8 * Real.log (n : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith only [hlog3, hn_pos]
          linarith only [hmul, hrew, h4]
        nlinarith only [h1', h2', hN_ge, hlogn_pos, hε0]
      have hdiff : (M' : ℝ) / (N : ℝ) - p n ≤ (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
        linarith only [(abs_le.mp hM'w).2]
      linarith only [hdiff, hdev, hphi, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
    have hM'lt : M' < N := by
      have h1 : (M' : ℝ) / (N : ℝ) < 1 := by
        have h2 : (2 - ε / 2) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
          le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
        linarith only [hpM'_hi, h2]
      exact_mod_cast (div_lt_one hN_pos).mp h1
    have habs : |(M' : ℝ) / (N : ℝ) - p n| ≤ (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) := by
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hN_pos, add_mul, neg_mul, div_mul_cancel₀ _ hN_pos.ne']
        linarith only [(abs_le.mp hM'w).1]
      · rw [sub_le_iff_le_add, div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
        linarith only [(abs_le.mp hM'w).2]
    exact ⟨hM'1, hM'lt, hpM'_lo, hpM'_hi, habs⟩
  obtain ⟨hMref_1, hMref_lt, hpMref_lo, hpMref_hi, hpMref_abs⟩ := hwindow_p M_ref hMref_le hMref_win
  obtain ⟨hM_1, hM_lt, hpM_lo, hpM_hi, hpM_abs⟩ := hwindow_p M hM_le (by linarith only [hM_win])
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω n := one_div_le_one_div_of_le (by linarith only [hωlo]) hωhi
  have hη_hi : 1 / ω n ≤ 1 := (div_le_one (by linarith only [hωlo])).mpr (by linarith only [hωlo])
  have hloc_ref := threshold_qs_sharp_location hn hMref_1 hMref_lt hlogn12 hn001 hpMref_lo
    (le_trans hpMref_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
  dsimp only at hloc_ref
  obtain ⟨hKref_lo, hKref94, hK_le_Keq, hKeqn, hs_eq_lo, _, hKeq_qs_ref⟩ := hloc_ref
  set p_ref : ℝ := (M_ref : ℝ) / (N : ℝ)
  set q_ref : ℝ := -Real.log (1 - p_ref)
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  have hKeq1 : 1 ≤ K_eq := by omega
  have hKeq94 : (10 : ℕ) ^ 94 + 1 ≤ K_eq := le_trans hKref94 hK_le_Keq
  have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
  have hKeq_lo_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K_eq : ℝ) := le_trans hKref_lo (by exact_mod_cast hK_le_Keq)
  have hlogKeq_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K_eq : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hKeq_lo_n13; rwa [Real.log_rpow hn_pos] at this
  -- Part A: Geometric lower-tail union bound `∑_{k'=1}^{K_eq - 1} Z_eq_gnm n M k' ≤ 2 / ω n`!
  -- By monotonicity in `M`, `Z_eq_gnm n M k' ≤ Z_eq_gnm n M_ref k'`, so prove it at `M_ref`!
  have hsum_lower : ∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω n := by
    have hmono_sum : ∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ ∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M_ref k' :=
      Finset.sum_le_sum fun k' hk' => Z_eq_gnm_antitone_m (Finset.mem_Ico.mp hk').1 hMref_M hM_le
    refine le_trans hmono_sum ?_
    set k_mid : ℕ := K_eq / 10
    have hkmid_1 : 1 ≤ k_mid := by omega
    have hkmid_le : k_mid ≤ K_eq := Nat.div_le_self K_eq 10
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMref_lt.le hη_hi
    refine sum_Z_eq_gnm_lt_K_eq_le hKeqn hkmid_1 hkmid_le (by positivity) ?_ ?_ (fun _ => by rw [← one_div]; exact (hKeq_spec.2.2.2 (K_eq - 1) (by omega) (by omega)).le) ?_
    · -- `1 ≤ k' < k_mid`: apply `Z_eq_gnm_small_k_le`!
      intro k' hk'1 hk'lt
      refine Z_eq_gnm_small_k_le (by omega) hk'1 (by omega) hMref_lt ?_
      have hqref_s : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_ref * ((n : ℝ) / (K_eq : ℝ)) := by
        have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [(abs_le.mp hKeq_qs_ref).1, hlogKeq_ge3, h200, hlogn12]
      have hk'_le : (k' : ℝ) ≤ (K_eq : ℝ) / 10 := by
        have : 10 * k' ≤ K_eq := by omega
        have hR : 10 * (k' : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hdiv : 10 * ((n : ℝ) / (K_eq : ℝ)) ≤ (n : ℝ) / (k' : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk'1)]
        have := mul_le_mul_of_nonneg_left hk'_le (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
        have hrw : (n : ℝ) / (K_eq : ℝ) * ((K_eq : ℝ) / 10) = (n : ℝ) / 10 := by field_simp [hKeq_pos.ne']
        linarith only [this, hrw]
      have hqref_pos : 0 < q_ref := by
        have hp1 : p_ref < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)
        dsimp only [q_ref]; linarith only [log_one_sub_le hp1, div_pos (Nat.cast_pos.mpr hMref_1) hN_pos]
      have hq1 : q_ref ≤ 1 := by
        have h1 : p_ref ≤ 1 / 10 := by
          have : (2 - ε / 2) / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
          linarith only [hpMref_hi, this]
        have hp_nn : 0 ≤ p_ref := by positivity
        dsimp only [q_ref]; nlinarith only [le_log_one_sub_quad hp_nn (by linarith only [h1]), h1, hp_nn]
      have h1 := mul_le_mul_of_nonneg_left hdiv hqref_pos.le
      nlinarith only [h1, hqref_s, hq1, hlogn12]
    · -- `k_mid ≤ k'` and `k' + 1 < K_eq`: split on `n / k' ≤ k'` vs `k' < n / k'`!
      intro k' hk'ge hk'lt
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
      have hM_N8 : (M_ref : ℝ) ≤ (N : ℝ) / 8 := by
        have h1 : p_ref ≤ 1 / 8 := le_trans hpMref_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
        linarith only [(div_le_iff₀ hN_pos).mp h1]
      have hFM : equitableMonoPairs n k' + M_ref ≤ N := by
        exact_mod_cast (show ((equitableMonoPairs n k' + M_ref : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
      have hqref_nn : 0 ≤ q_ref := by
        have hp1 : p_ref < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)
        dsimp only [q_ref]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_ref by positivity]
      -- Since `k' < K_eq`, `q_ref * (n / k') ≥ q_ref * (n / K_eq) ≥ 2 * log K_eq - 1 ≥ 2 * log k' - 1`!
      have hqs_ge : 2 * Real.log (k' : ℝ) - 1 ≤ q_ref * ((n : ℝ) / (k' : ℝ)) := by
        have h1 : q_ref * ((n : ℝ) / (K_eq : ℝ)) ≤ q_ref * ((n : ℝ) / (k' : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))) hqref_nn
        have h2 : Real.log (k' : ℝ) ≤ Real.log (K_eq : ℝ) := Real.log_le_log hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))
        have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [h1, h2, (abs_le.mp hKeq_qs_ref).1, h200]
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
        have hst := zero_stirling_step_eq_ge_sqrt (by omega) hk'1 hk'n hs0_1 hsq hMref_lt hFM
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref k')) hst
        have hε_le : max 0 (2 * Real.log (k' : ℝ) - q_ref * ((n : ℝ) / (k' : ℝ))) ≤ 1 :=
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
          (by nlinarith only [hs0_ge_log2, hlogn12]) hMref_lt hFM hqs_ge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref k')) hst
        have hlogk' : 1 ≤ Real.log (k' : ℝ) := by
          have hk100 : Real.exp 1 ≤ (k' : ℝ) := by
            have h100 : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 100 ≤ k' by omega)
            linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) hk100; rwa [Real.log_exp] at this
        nlinarith only [hs0_ge_log2, hlogk', hlogn12]
    · -- `n * exp (-n * log n) ≤ (1 / 2) * (1 / ω n)`:
      have h1 : Real.exp ((n : ℝ) * Real.log (n : ℝ)) ≥ (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) := by
        have h2 : (n : ℝ) * Real.log (n : ℝ) ≥ 4 * Real.log (n : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hnR, hlogn_pos]
        have h3 : Real.exp (4 * Real.log (n : ℝ)) = (n : ℝ) ^ (4 : ℕ) := by
          rw [show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hn_pos]
        have h4 : (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (4 : ℕ) := by
          have hl : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hls := Real.log_le_self hn_pos.le
            have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10 ≤ n by omega)
            nlinarith only [hls, hn10]
          nlinarith only [hl, sq_pos_of_pos hn_pos]
        exact le_trans h4 (h3 ▸ Real.exp_le_exp.mpr h2)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      have h2 : (n : ℝ) / Real.exp ((n : ℝ) * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have hrew : (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * (2 * Real.log (n : ℝ))) = (n : ℝ) ^ 2 := by
          field_simp [hlogn_pos.ne']
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) by positivity)
        have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
        linarith only [hm, hrew, hn2]
      rw [← one_div]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hη_lo (by norm_num))
  -- Part B: Lower bound `Z_eq_gnm n M k ≥ Real.exp (3 * (n / k))` via `STEP_eq` at `M_ref` + edge-window transfer `M_ref → M`!
  have hk_1 : 1 ≤ k := by omega
  have hk_n : k ≤ n := by
    have hKeq_le_n2 : (K_eq : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) / (K_eq : ℝ) := by nlinarith only [hs_eq_lo, hlogn12]
      have := (le_div_iff₀ hKeq_pos).mp this; linarith
    have hR : ((K_eq + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hKeq_le_n2, hnR]
    exact_mod_cast hR
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_1
  set s_k : ℝ := (n : ℝ) / (k : ℝ)
  have hs_k_lo : (1 / 25 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s_k := by
    have h2 : s_k = ((n : ℝ) / (K_eq : ℝ)) * ((K_eq : ℝ) / (k : ℝ)) := by dsimp only [s_k]; field_simp [hKeq_pos.ne', hk_pos.ne']
    have h1' : (10 / 11 : ℝ) ≤ (K_eq : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_pos]; dsimp only [k]; push_cast
      have hK10 : (10 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 10 ≤ K_eq by omega)
      linarith only [hK10]
    rw [h2]; nlinarith only [hs_eq_lo, h1', hlogn12]
  -- Step B1: At `M_ref`, `Z_eq_gnm n M_ref k ≥ (1 / ω n) * exp (3 * s_k + 2 * log n)` (from `STEP_eq` at `K_eq`)!
  have hZeq_ref_k : Real.exp (4 * s_k) ≤ Z_eq_gnm n M_ref k := by
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMref_lt.le hη_hi
    have hZ_Keq : 1 / ω n ≤ Z_eq_gnm n M_ref K_eq := hKeq_spec.2.2.1
    have hFeq_N8 : (equitableMonoPairs n K_eq : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 := equitableMonoPairs_le_ns_half (n := n) hKeq1
      have hK1000 : (1000 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 1000 ≤ K_eq by omega)
      have hs_n : (n : ℝ) / (K_eq : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hK1000
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [h1, hs_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M_ref : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 : p_ref ≤ 1 / 8 := le_trans hpMref_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      linarith only [(div_le_iff₀ hN_pos).mp h1]
    have hFM : equitableMonoPairs n K_eq + M_ref ≤ N := by
      exact_mod_cast (show ((equitableMonoPairs n K_eq + M_ref : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hstep_big : Z_eq_gnm n M_ref K_eq * Real.exp (5 * s_k) ≤ Z_eq_gnm n M_ref k := by
      have hs0_k : s_k - 1 < ((n / k : ℕ) : ℝ) := by
        have : n < k * (n / k + 1) := by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk_1; nlinarith
        have hR : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
          have hR' : (n : ℝ) < (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by exact_mod_cast this
          linarith only [hR', mul_comm (k : ℝ) (((n / k : ℕ) : ℝ) + 1)]
        linarith only [(div_lt_iff₀ hk_pos).mpr hR]
      have hs0_Keq : s_k - 1 ≤ ((n / K_eq : ℕ) : ℝ) :=
        le_trans hs0_k.le (by exact_mod_cast Nat.div_le_div_left (Nat.le_succ K_eq) hKeq1)
      have hs0_ge10 : (1 / 30 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n / k : ℕ) : ℝ) := by nlinarith only [hs0_k, hs_k_lo, hlogn12]
      by_cases hsq : n / K_eq ≤ K_eq
      · have hs0_1 : 1 ≤ n / K_eq := by
          have : (1 : ℝ) ≤ ((n / K_eq : ℕ) : ℝ) := by nlinarith only [hs0_Keq, hs_k_lo, hlogn12]
          exact_mod_cast this
        have hst := zero_stirling_step_eq_ge_sqrt (by omega) hKeq1 hKeqn hs0_1 hsq hMref_lt hFM
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref K_eq)) hst
        have hε_le : max 0 (2 * Real.log (K_eq : ℝ) - q_ref * ((n : ℝ) / (K_eq : ℝ))) ≤ 1 :=
          max_le zero_le_one (by
            have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
            linarith only [(abs_le.mp hKeq_qs_ref).1, h200])
        have hlogs0 : 12 ≤ Real.log ((n / K_eq : ℕ) : ℝ) := by
          have h1 : Real.exp 12 ≤ ((n / K_eq : ℕ) : ℝ) := by
            have he12 : Real.exp 12 ≤ (10 : ℝ) ^ 6 := by
              have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 12
              rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith
            nlinarith only [he12, hs0_Keq, hs_k_lo, hlogn12]
          have := Real.log_le_log (Real.exp_pos 12) h1; rwa [Real.log_exp] at this
        have hs0_ge_910 : (9 / 10 : ℝ) * s_k ≤ ((n / K_eq : ℕ) : ℝ) := by nlinarith only [hs0_Keq, hs_k_lo, hlogn12]
        have h3logn : 3 * Real.log (n : ℝ) ≤ s_k := by nlinarith only [hs_k_lo, hlogn12]
        nlinarith only [hε_le, hlogs0, hs0_ge_910, h3logn]
      · push Not at hsq
        have hqs_ge : 2 * Real.log (K_eq : ℝ) - 1 ≤ q_ref * ((n : ℝ) / (K_eq : ℝ)) := by
          have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          linarith only [(abs_le.mp hKeq_qs_ref).1, h200]
        have hst := zero_stirling_step_eq_lt_sqrt hn (by omega : 100 ≤ K_eq) hsq
          (by nlinarith only [hs0_ge10, hlogn12]) hMref_lt hFM hqs_ge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref K_eq)) hst
        have hs0_ge_910 : (9 / 10 : ℝ) * s_k ≤ ((n / k : ℕ) : ℝ) := by nlinarith only [hs0_k, hs_k_lo, hlogn12]
        nlinarith only [hlogKeq_ge3, hs0_ge_910, hlogn12]
    have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hη_lo hZ_Keq) (Real.exp_pos _).le) hstep_big
    refine le_trans ?_ h1
    rw [one_div_mul_eq_div, le_div_iff₀ hlogn_pos]
    have hlog_le_exp : Real.log (n : ℝ) ≤ Real.exp s_k :=
      le_trans (Real.log_le_self hn_pos.le |> fun _ => le_rfl)
        (le_trans (by nlinarith only [hs_k_lo, hlogn12] : Real.log (n : ℝ) ≤ s_k + 1) (Real.add_one_le_exp s_k))
    have hm := mul_le_mul_of_nonneg_left hlog_le_exp (Real.exp_pos (4 * s_k)).le
    rw [← Real.exp_add, show 4 * s_k + s_k = 5 * s_k by ring] at hm
    exact hm
  -- Step B2: Transfer `M_ref → M` via `choose_sub_div_choose_window_ratio_ge` (`M - M_ref ≤ 2 * ω * √(p * N) + 1`, drop `≤ s_k`!):
  have hZeq_M_k : Real.exp (3 * s_k) ≤ Z_eq_gnm n M k := by
    have hFeq_le : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * (s_k + 1) / 2 := equitableMonoPairs_le_ns_half (n := n) hk_1
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
    have hs_n : s_k ≤ (n : ℝ) / 1000 := by dsimp only [s_k]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hnR]
    have hF8 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hFeq_le, hs_n, h1n, hN_ge, hn_pos]
    have hM8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 : p_M ≤ 1 / 8 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      linarith only [(div_le_iff₀ hN_pos).mp h1]
    have hFM : equitableMonoPairs n k + M ≤ N := by
      exact_mod_cast (show ((equitableMonoPairs n k + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF8, hM8, hN_pos])
    have hwin := choose_sub_div_choose_window_ratio_ge (N := N) (F := equitableMonoPairs n k) hMref_M hFM hM_lt
    have htransfer : (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_ref) * Z_eq_gnm n M_ref k
        ≤ Z_eq_gnm n M k := by
      rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk_1, gnmExp_equitableColoringCount hk_1]
      have hmul := mul_le_mul_of_nonneg_left hwin (Nat.cast_nonneg (equitableColorings n k).card)
      have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg k.factorial)
      dsimp only [N] at hdiv ⊢
      linarith only [hdiv,
        show (1 - (equitableMonoPairs n k : ℝ) / ((n.choose 2 - M : ℕ) : ℝ)) ^ (M - M_ref)
              * (((equitableColorings n k).card : ℝ) * (((n.choose 2 - equitableMonoPairs n k).choose M_ref : ℕ) : ℝ) / ((n.choose 2).choose M_ref : ℝ) / (k.factorial : ℝ))
            = ((equitableColorings n k).card : ℝ)
              * ((1 - (equitableMonoPairs n k : ℝ) / ((n.choose 2 - M : ℕ) : ℝ)) ^ (M - M_ref)
                  * ((((n.choose 2 - equitableMonoPairs n k).choose M_ref : ℕ) : ℝ) / ((n.choose 2).choose M_ref : ℝ))) / (k.factorial : ℝ) by ring,
        show ((equitableColorings n k).card : ℝ) * ((((n.choose 2 - equitableMonoPairs n k).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ)) / (k.factorial : ℝ)
            = ((equitableColorings n k).card : ℝ) * (((n.choose 2 - equitableMonoPairs n k).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ) / (k.factorial : ℝ) by ring]
    -- Show `Real.exp (-s_k) ≤ (1 - F_eq / (N - M)) ^ (M - M_ref)`!
    have hdrop_lb : Real.exp (-s_k) ≤ (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_ref) := by
      have hNM_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_le]; linarith only [hM8]
      have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNM_ge, hN_pos]
      have hx_le : (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNM_pos (by norm_num)]; linarith only [hF8, hNM_ge, hN_pos]
      have hbase : Real.exp (-2 * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)))
          ≤ 1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) := by
        have hlog := le_log_one_sub_quad (show 0 ≤ (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) by positivity) hx_le
        have h1 : -2 * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ))
            ≤ Real.log (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) := by nlinarith only [hlog, hx_le, show 0 ≤ (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) by positivity]
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (by linarith only [hx_le])] at this
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase (M - M_ref)
      rw [← Real.exp_natCast_mul] at hpow
      refine le_trans (Real.exp_le_exp.mpr ?_) hpow
      -- Bound `2 * (M - M_ref) * (F_eq / (N - M)) ≤ s_k`:
      have hMdiff : ((M - M_ref : ℕ) : ℝ) ≤ 3 * ω n * Real.sqrt (p n * (N : ℝ)) := by
        rw [Nat.cast_sub hMref_M]
        have h1 : (M : ℝ) - (M_ref : ℝ) ≤ 2 * ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 := by
          linarith only [(abs_le.mp hM_win).2, (abs_le.mp hMref_win).1]
        have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          have hp2 : 0 ≤ (p n) ^ 2 := sq_nonneg _
          nlinarith only [hp_pos, hN_pos, hp2]
        have h1le : (1 : ℝ) ≤ ω n * Real.sqrt (p n * (N : ℝ)) := by
          have hpN1 : (1 : ℝ) ≤ p n * (N : ℝ) := by linarith only [hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
          have : (1 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; exact hpN1
          nlinarith only [this, hωlo]
        have hm := mul_le_mul_of_nonneg_left hsq (by linarith only [hωlo] : 0 ≤ ω n)
        linarith only [h1, hm, h1le]
      have hF_NM : (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) ≤ 4 * s_k / (n : ℝ) := by
        have h1' : (equitableMonoPairs n k : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) * s_k := by
          have : s_k + 1 ≤ (6 / 5 : ℝ) * s_k := by nlinarith only [hs_k_lo, hlogn12]
          nlinarith only [hFeq_le, this, hn_pos]
        rw [div_le_div_iff₀ hNM_pos hn_pos]
        nlinarith only [h1', hNM_ge, hN_ge, hs_k_lo, hlogn12]
      have hprod : 2 * ((M - M_ref : ℕ) : ℝ) * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ≤ s_k := by
        have ha := mul_le_mul hMdiff hF_NM (by positivity) (by positivity)
        have hsqN : Real.sqrt (p n * (N : ℝ)) ≤ Real.sqrt (p n) * (n : ℝ) := by
          rw [Real.sqrt_mul hp_pos.le]
          have : Real.sqrt (N : ℝ) ≤ (n : ℝ) := by rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, hN_le⟩
          exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        have h1 : 2 * (3 * ω n * Real.sqrt (p n * (N : ℝ))) * (4 * s_k / (n : ℝ))
            ≤ 24 * (ω n * Real.sqrt (p n)) * s_k := by
          have hb := mul_le_mul_of_nonneg_left hsqN (show 0 ≤ 2 * (3 * ω n) by linarith only [hωlo])
          have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * s_k / (n : ℝ) by positivity)
          have hrew : 2 * (3 * ω n) * (Real.sqrt (p n) * (n : ℝ)) * (4 * s_k / (n : ℝ))
              = 24 * (ω n * Real.sqrt (p n)) * s_k := by field_simp [hn_pos.ne']; ring
          linarith only [hc, hrew,
            show 2 * (3 * ω n * Real.sqrt (p n * (N : ℝ))) * (4 * s_k / (n : ℝ))
                = 2 * (3 * ω n) * Real.sqrt (p n * (N : ℝ)) * (4 * s_k / (n : ℝ)) by ring]
        nlinarith only [ha, h1, hωsp, hs_k_lo, hlogn12]
      linarith only [hprod]
    have hmul := mul_le_mul hdrop_lb hZeq_ref_k (Real.exp_pos _).le (pow_nonneg (by
      have hNM_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_le]; linarith only [hM8]
      have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNM_ge, hN_pos]
      have hx : (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNM_pos (by norm_num)]; linarith only [hF8, hNM_ge, hN_pos]
      linarith only [hx]) _)
    rw [← Real.exp_add] at hmul
    refine le_trans (le_trans (le_of_eq ?_) hmul) htransfer
    congr 1; ring
  -- Part C: Apply `generic_subset_second_moment_unified_coarse` directly to `equitableColorings n k`!
  have hqs_M_k : |q_M * s_k - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hq_diff : |q_M - q_ref| * s_k ≤ 1 / 1000 := by
      have hp_diff : |p_M - p_ref| ≤ 2 * (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) := by
        have h1 : |p_M - p_ref| ≤ |p_M - p n| + |p_ref - p n| := by
          have := abs_sub_le p_M (p n) p_ref; rwa [abs_sub_comm (p n) p_ref] at this
        linarith only [h1, hpM_abs, hpMref_abs,
          show (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ)
                + (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ)
              = 2 * (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) by ring]
      have hpM_sm : p_M ≤ 1 / 10 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have hpref_sm : p_ref ≤ 1 / 10 := le_trans hpMref_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have hq_lip : |q_M - q_ref| ≤ 2 * |p_M - p_ref| := by
        have h1 : ∀ a b : ℝ, a ≤ b → b ≤ 1 / 10 → 0 ≤ a → (-Real.log (1 - b)) - (-Real.log (1 - a)) ≤ 2 * (b - a) := by
          intro a b hab hb ha
          have heq : (1 - a) / (1 - b) = 1 + (b - a) / (1 - b) := by field_simp [show (1 - b : ℝ) ≠ 0 by linarith]; ring
          have h2 : Real.log ((1 - a) / (1 - b)) = (-Real.log (1 - b)) - (-Real.log (1 - a)) := by
            rw [Real.log_div (by linarith) (by linarith)]; ring
          have h3 : Real.log (1 + (b - a) / (1 - b)) ≤ (b - a) / (1 - b) := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (b - a) / (1 - b) by
              have : 0 ≤ b - a := by linarith
              have : 0 < 1 - b := by linarith
              positivity)]
          have h4 : (b - a) / (1 - b) ≤ 2 * (b - a) := by rw [div_le_iff₀ (by linarith)]; nlinarith
          rw [heq] at h2
          linarith only [h2, h3, h4]
        rcases le_total p_M p_ref with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hqle : q_M ≤ q_ref := by
            dsimp only [q_M, q_ref]
            have := Real.log_le_log (show 0 < 1 - p_ref by linarith only [hpref_sm]) (show 1 - p_ref ≤ 1 - p_M by linarith only [hle])
            linarith only [this]
          rw [abs_of_nonpos (sub_nonpos.mpr hqle), neg_sub]
          exact h1 p_M p_ref hle hpref_sm (by positivity)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hqle : q_ref ≤ q_M := by
            dsimp only [q_M, q_ref]
            have := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - p_ref by linarith only [hle])
            linarith only [this]
          rw [abs_of_nonneg (sub_nonneg.mpr hqle)]
          exact h1 p_ref p_M hle hpM_sm (by positivity)
      have hdev_n : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 ≤ (n : ℝ) := by
        have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n) * (n : ℝ) := by
          have ha : p n * (1 - p n) * (N : ℝ) ≤ p n * (n : ℝ) ^ 2 := by
            have h1mp : 1 - p n ≤ 1 := by linarith only [hp_pos]
            have h2 : p n * (1 - p n) ≤ p n := by nlinarith only [hp_pos, h1mp]
            nlinarith only [h2, hN_le, hN_pos, hp_pos]
          exact le_trans (Real.sqrt_le_sqrt ha) (by rw [Real.sqrt_mul hp_pos.le, Real.sqrt_sq hn_pos.le])
        have hm := mul_le_mul_of_nonneg_left hsq (by linarith only [hωlo] : 0 ≤ ω n)
        have h1 : ω n * (Real.sqrt (p n) * (n : ℝ)) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hωsp hn_pos.le
          linarith only [this, show ω n * (Real.sqrt (p n) * (n : ℝ)) = ω n * Real.sqrt (p n) * (n : ℝ) by ring]
        have hn100 : (1 : ℝ) ≤ (99 / 100 : ℝ) * (n : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnR]
        linarith only [hm, h1, hn100]
      have h1 : |q_M - q_ref| ≤ 16 / (n : ℝ) := by
        have ha : 2 * (ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1) / (N : ℝ) ≤ 8 / (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hdev_n, hN_ge, hn_pos]
        linarith only [hq_lip, hp_diff, ha, show 2 * (8 / (n : ℝ)) = 16 / (n : ℝ) by ring]
      have h2 : s_k ≤ (n : ℝ) / 16000 := by
        dsimp only [s_k]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 16000 ≤ k by omega))
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrew : 16 / (n : ℝ) * ((n : ℝ) / 16000) = 1 / 1000 := by field_simp [hn_pos.ne']; ring
      linarith only [hm, hrew]
    have hqref_diff : |q_ref * s_k - q_ref * ((n : ℝ) / (K_eq : ℝ))| ≤ 1 / 1000 := by
      have hle : s_k ≤ (n : ℝ) / (K_eq : ℝ) := div_le_div_of_nonneg_left hn_pos.le hKeq_pos (by exact_mod_cast (show K_eq ≤ k by omega))
      have hqref_nn : 0 ≤ q_ref := by
        have hp1 : p_ref < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)
        dsimp only [q_ref]; linarith only [log_one_sub_le hp1, show (0 : ℝ) ≤ p_ref by positivity]
      rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle hqref_nn)), neg_sub]
      have heq : q_ref * ((n : ℝ) / (K_eq : ℝ)) - q_ref * s_k = (q_ref * ((n : ℝ) / (K_eq : ℝ))) / (k : ℝ) := by
        dsimp only [s_k, k]; push_cast; field_simp [hKeq_pos.ne', show (K_eq : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [heq]
      have hqs_ub : q_ref * ((n : ℝ) / (K_eq : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have hlogK_le : Real.log (K_eq : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hKeq_pos (by exact_mod_cast hKeqn)
        have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        linarith only [(abs_le.mp hKeq_qs_ref).2, hlogK_le, h200, hlogn12]
      have hk_big : 3000 * Real.log (n : ℝ) ≤ (k : ℝ) := by
        have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hKeq_lo_n13 (by exact_mod_cast (show K_eq ≤ k by omega))
        have h2 : 3000 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have h3 : (3000 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [hn001]
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          nlinarith only [h3, hlog_le_rpow, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        exact le_trans h2 h1
      rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hqs_ub, hk_big]
    have hlog_diff : |2 * Real.log (k : ℝ) - 2 * Real.log (K_eq : ℝ)| ≤ 1 / 1000 := by
      have hle : Real.log (K_eq : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hKeq_pos (by exact_mod_cast (show K_eq ≤ k by omega))
      rw [abs_of_nonneg (by linarith only [hle])]
      have h1 : Real.log ((k : ℝ) / (K_eq : ℝ)) ≤ (k : ℝ) / (K_eq : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hKeq_pos)
      rw [Real.log_div hk_pos.ne' hKeq_pos.ne'] at h1
      have h2 : (k : ℝ) / (K_eq : ℝ) - 1 = 1 / (K_eq : ℝ) := by dsimp only [k]; push_cast; field_simp [hKeq_pos.ne']; ring
      have h3 : 2 / (K_eq : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hKeq_pos (by norm_num)]
        have hK2000 : (2000 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 2000 ≤ K_eq by omega)
        linarith only [hK2000]
      linarith only [h1, h2, h3, show 2 * (1 / (K_eq : ℝ)) = 2 / (K_eq : ℝ) by ring]
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    have htri : |q_M * s_k - 2 * Real.log (k : ℝ)|
        ≤ |q_M - q_ref| * s_k + |q_ref * s_k - q_ref * ((n : ℝ) / (K_eq : ℝ))|
          + |q_ref * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)|
          + |2 * Real.log (k : ℝ) - 2 * Real.log (K_eq : ℝ)| := by
      have hs_abs : |q_M * s_k - q_ref * s_k| = |q_M - q_ref| * s_k := by
        rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < s_k)]
      rw [← hs_abs]
      have hA := abs_sub_le (q_M * s_k) (q_ref * s_k) (2 * Real.log (k : ℝ))
      have hB := abs_sub_le (q_ref * s_k) (q_ref * ((n : ℝ) / (K_eq : ℝ))) (2 * Real.log (k : ℝ))
      have hC := abs_sub_le (q_ref * ((n : ℝ) / (K_eq : ℝ))) (2 * Real.log (K_eq : ℝ)) (2 * Real.log (k : ℝ))
      rw [abs_sub_comm (2 * Real.log (K_eq : ℝ)) (2 * Real.log (k : ℝ))] at hC
      linarith only [hA, hB, hC]
    linarith only [htri, hq_diff, hqref_diff, hKeq_qs_ref, h200, hlog_diff]
  have hqM_pos : 0 < q_M := by
    have hp1 : p_M < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hM_lt)
    dsimp only [q_M]; linarith only [log_one_sub_le hp1, div_pos (Nat.cast_pos.mpr hM_1) hN_pos]
  have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
    linarith only [hlogKeq_ge3, Real.log_le_log hKeq_pos (by exact_mod_cast (show K_eq ≤ k by omega) : (K_eq : ℝ) ≤ (k : ℝ)), hlogn12]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge1]
  have hA_eq := equitableColorings_eq_tameColorings (n := n) (k := k) hk_1
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
  set L2_cap : ℝ := 2 * (k : ℝ) / q_M
  have hEZ_ge : Real.exp (3 * s_k) ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k (1 - 1 / (2 * (k : ℝ))) (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) := by
    rw [← hA_eq]
    simpa only [Z_eq_gnm_eq_div_factorial, equitableColoringCount] using hZeq_M_k
  have hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k (1 - 1 / (2 * (k : ℝ))) (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) :=
    le_trans (Real.one_le_exp (by positivity)) hEZ_ge
  have htA_le : 1 - 1 / (2 * (k : ℝ)) ≤ t_cap := by
    have hsq : (1 : ℝ) ^ 2 ≤ t_cap ^ 2 := by
      dsimp only [t_cap]; rw [Real.sq_sqrt (by positivity), one_pow, one_le_div hqM_pos]
      have hqM_le : q_M ≤ 1 := by
        have h1 : p_M ≤ 1 / 10 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
        have hp_nn : 0 ≤ p_M := by positivity
        dsimp only [q_M]; nlinarith only [le_log_one_sub_quad hp_nn (by linarith only [h1]), h1, hp_nn]
      nlinarith only [hqM_le, hlogk_ge1, hε0]
    have ht1 : 1 ≤ t_cap := by nlinarith only [hsq, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith only [ht1, this]
  have hA_sub : tameColorings n k (1 - 1 / (2 * (k : ℝ))) (k : ℝ) ⊆ tameColorings n k t_cap L2_cap := by
    intro σ hσ
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => le_trans (h1 c) htA_le, le_trans h2 ?_⟩
    dsimp only [L2_cap]
    have hqM_le : q_M ≤ 1 := by
      have h1 : p_M ≤ 1 / 10 := le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have hp_nn : 0 ≤ p_M := by positivity
      dsimp only [q_M]; nlinarith only [le_log_one_sub_quad hp_nn (by linarith only [h1]), h1, hp_nn]
    rw [le_div_iff₀ hqM_pos]; nlinarith only [hqM_le, hk_pos]
  have htA_nn : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
    have h1 : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_1
      linarith only [hk1R]
    linarith only [h1]
  have hsm := generic_subset_second_moment_unified_coarse hε0 hε2 hn hk_1 hk_n hM_1 hM_lt hlogbig hn001 hlog2_le
    hpM_lo hpM_hi hqs_M_k htA_nn htA_le hA_sub hEZ_ge1
  rw [← hA_eq] at hsm
  have hsm' : 0 < gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) ∧
      gnmExp n M (fun G => (equitableColoringCount G k : ℝ) ^ 2)
        / (gnmExp n M (fun G => (equitableColoringCount G k : ℝ))) ^ 2
        ≤ 1 + 2 / Real.log (n : ℝ)
          + ((k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)))
            * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := hsm
  refine ⟨hsum_lower, hsm'.1, le_trans hsm'.2 ?_⟩
  -- Show `(k! / E[Y_eq]) * 4 * exp (2 * s_k) ≤ 1 / Real.log n`:
  have hinv_le : (k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) ≤ Real.exp (-3 * s_k) := by
    have h1 : Real.exp (3 * s_k) ≤ gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) / (k.factorial : ℝ) := by
      simpa only [Z_eq_gnm_eq_div_factorial, equitableColoringCount] using hZeq_M_k
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ hsm'.1 (Real.exp_pos _), one_mul]
    linarith only [(le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1]
  have hrem : (k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) * (4 * Real.exp (2 * s_k)) ≤ 1 / Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le (show 0 ≤ 4 * Real.exp (2 * s_k) by positivity)
    have h2 : Real.exp (-3 * s_k) * (4 * Real.exp (2 * s_k)) = 4 / Real.exp s_k := by
      rw [mul_comm _ (4 * _), mul_assoc, ← Real.exp_add, show 2 * s_k + -3 * s_k = -s_k by ring, Real.exp_neg, ← div_eq_mul_inv]
    have h3 : 4 / Real.exp s_k ≤ 1 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) hlogn_pos, one_mul]
      exact le_trans (by nlinarith only [hs_k_lo, hlogn12] : 4 * Real.log (n : ℝ) ≤ s_k + 1) (Real.add_one_le_exp s_k)
    linarith only [h1, h2, h3]
  dsimp only [s_k] at hrem
  linarith only [hrem, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

/-- **UNCONDITIONAL THEOREM 1.4(a) (COMMON-CENTER TWO-POINT CONCENTRATION OF `χ_eq` IN BOTH `G(n, p)` AND `G(n, ⌊p C(n, 2)⌋)`):**
Directly on native Mathlib `SimpleGraph (Fin n)` and native `equitableChromaticNumber`, for every
`ε ∈ (0, 2)`, every `p(n) ∈ [n^{-2/3} (log n)^2, (2 - ε) / log n]`, and every `ω(n) → ∞` with
`ω(n) ≤ log n` and `ω(n) √p(n) ≤ 1/100` (in particular `ω(n) = min(ln ln n, p(n)^{-1/4})` from Paper 13),
at the SINGLE common first-moment threshold `K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)`,
BOTH `χ_eq(G(n, p(n)))` and `χ_eq(G(n, ⌊p(n) C(n, 2)⌋))` concentrate simultaneously on `{K_eq, K_eq + 1}`
with probability tending to `1`! -/
theorem main_thm_1_4a_equitable_common_center {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) ∧
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnmProb n m (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have heq_win := equitable_window_lower_and_second_moment hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hω_sqrtp
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlog]))
    linarith only [hhi, h1]
  have h1_sub : Tendsto (fun n : ℕ => 1 - 2 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  -- Uniform window lower bound on `gnmProb n M (χ_eq ∈ {K_eq, K_eq + 1})`:
  have hwin_prob : ∀ᶠ n : ℕ in atTop,
      let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        1 - 2 / ω n - δ n / (1 + δ n)
          ≤ gnmProb n M (fun G =>
              equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)) := by
    filter_upwards [eventually_ge_atTop 10000, heq_win, hp_lo, hp_hi, hlog_big,
      hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hω_sqrtp] with n hn heq_n hplo hphi hlog hω4 hωhi hωsp
    dsimp only
    intro M hM_le hM_win
    set N := n.choose 2
    set M_C := M_ceil n (p n) (ω n)
    set K_eq := K_eq_gnm n M_C (1 / ω n)
    have hMC_le_M : M_C ≤ M := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg M) (by linarith only [(abs_le.mp hM_win).1]))
    have hMC_le_N : M_C ≤ N := le_trans hMC_le_M hM_le
    have hMC_win : |(M_C : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 := by
      have hp_pos : 0 < p n := by
        have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
        exact lt_of_lt_of_le (by positivity) hplo
      have hp_lt1 : p n < 1 := by
        have : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 2 := by
          have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog])
          have h2 : 2 / Real.log (n : ℝ) ≤ 2 / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlog])
          linarith only [h1, h2]
        linarith only [hphi, this]
      have h1 : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (M_C : ℝ) :=
        le_trans (le_max_right 0 _) (Nat.le_ceil _)
      have h2 : (M_C : ℝ) ≤ max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) + 1 :=
        (Nat.ceil_lt_add_one (le_max_left 0 _)).le
      have h3 : max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) ≤ p n * (N : ℝ) :=
        max_le (by positivity) (by linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))])
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3, mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))]
    obtain ⟨hsum_lo, hEpos, hrat⟩ := heq_n M_C hMC_le_N hMC_win M hMC_le_M hM_le hM_win
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMC_le_N (show 1 / ω n ≤ 1 from (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    have hKeq_le_n1 : K_eq ≤ n + 1 := Nat.le_succ_of_le hKeq_spec.2.1
    have hlo_prob : 1 - 2 / ω n ≤ gnmProb n M (fun G => (K_eq : ℕ∞) ≤ equitableChromaticNumber G) :=
      le_trans (by linarith only [hsum_lo]) (gnmProb_equitableChromaticNumber_ge_of_sum hKeq_le_n1 hM_le)
    have hEX2_pos : 0 < gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hden_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le)
      have hsum0 : ∑ G ∈ graphsWithEdges n M, (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n M (fun G => equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_equitableChromaticNumber_le_of_second_moment (n := n) (m := M) (by omega : 1 ≤ K_eq + 1) hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2
          / gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]
        linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring
      rw [heq]; exact le_trans hinv hpz
    have hunion := gnmProb_union_le n M
      (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G)
      (fun G => ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hM_le, gnmProb_compl hM_le] at hunion
    have hcompl := gnmProb_compl hM_le (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n M (fun G => ¬ (equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n M (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G ∨ ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n M fun G hnot => ?_
      by_contra hboth; push Not at hboth; apply hnot
      cases h : equitableChromaticNumber G with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_eq + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_eq ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_eq + 1 := by exact_mod_cast hboth.2
        have hcases : a = K_eq ∨ a = K_eq + 1 := by omega
        rcases hcases with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  constructor
  · -- `G(n, p)` via edge-count conditioning!
    have hwin_gnp := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
    have hprod_lim : Tendsto (fun n : ℕ => (1 - 2 / ω n - δ n / (1 + δ n)) *
        gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
        atTop (nhds 1) := by simpa using h1_sub.mul hwin_gnp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hwin_prob] with n hp0n hp1n hwp
      set K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      set W : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      rw [gnpProb_eq_sum_gnmProb n (p n)
            (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)),
          gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) :=
        gnpProb_nonneg hp0n.le hp1n.le _
      by_cases hMw : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      · have hind : gnmProb n M W = 1 := by
          rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
          refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
        rw [hind, mul_one]
        have hmul := mul_le_mul_of_nonneg_left (hwp M hM_le hMw) hwt_nn
        linarith only [hmul]
      · have hind : gnmProb n M W = 0 := by
          rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun G hG => ?_
          have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          have hnot : ¬ W G := by dsimp only [W]; rwa [hcard]
          simp [hnot]
        rw [hind, mul_zero, mul_zero]
        exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
    · filter_upwards [hp0, hp1] with n hp0n hp1n
      exact gnpProb_le_one hp0n.le hp1n.le _
  · -- `G(n, ⌊p C(n, 2)⌋)` directly from `hwin_prob`!
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 10000, hp0, hp1, hp_lo, hp_hi, hlog_big, hω_top.eventually_ge_atTop (4 : ℝ), hwin_prob] with
        n hn hp0n hp1n hplo hphi hlog hω4 hwp
      set m := Nat.floor (p n * (n.choose 2 : ℝ))
      have hm_le : m ≤ n.choose 2 := Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])
      have hm_win : |(m : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
        have h1 : (m : ℝ) ≤ p n * (n.choose 2 : ℝ) := Nat.floor_le (by positivity)
        have h2 : p n * (n.choose 2 : ℝ) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
          have hnat : 2 * n.choose 2 = n * (n - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
          have hR : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hR, hnR]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num
          have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
          have h1mp : (1 / 2 : ℝ) ≤ 1 - p n := by
            have : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 2 := by
              have ha : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) :=
                div_le_div_of_nonneg_right (by linarith only [hε0]) hlog_pos.le
              have hb : 2 / Real.log (n : ℝ) ≤ 2 / 4 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlog])
              linarith only [ha, hb]
            linarith only [hphi, this]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
            have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
            rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast] at hm
            rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (2 : ℝ) / 4)
                = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
            exact hm
          have hn43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
          have hpN_big : (2 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by nlinarith only [hpN_ge, hn43, hlog]
          nlinarith only [hpN_big, h1mp, hp0n]
        rw [abs_le]; constructor <;> nlinarith only [h1, h2, hsq1, hω4]
      exact hwp m hm_le hm_win
    · filter_upwards [hp0, hp1] with n hp0n hp1n
      exact gnmProb_le_one (Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])) _

/-- **UNCONDITIONAL THEOREM 1.4(a) IN `G(n, m)` FOR ANY SEQUENCE `m(n)`:**
For every `ε ∈ (0, 2)`, every `m(n)` with `n^{-2/3} (log n)^2 ≤ m(n) / C(n, 2) ≤ (2 - ε) / log n`,
and every `ω(n) → ∞` with `ω(n) ≤ log n` and `ω(n) √(m(n) / C(n, 2)) ≤ 1 / 100`,
`χ_eq(G(n, m(n))) ∈ {K_eq, K_eq + 1}` whp at `K_eq := K_eq_gnm n (m n) (1 / ω n)`! -/
theorem main_thm_1_4a_equitable_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
    (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt ((m n : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / 100) :
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (m n) (1 / ω n)
        gnmProb n (m n) (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  let p : ℕ → ℝ := fun n => (m n : ℝ) / (n.choose 2 : ℝ)
  have heq_win := equitable_window_lower_and_second_moment hε0 hε2 p ω hm_lo hm_hi hω_top hω_ub hω_sqrtp
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h1_sub : Tendsto (fun n : ℕ => 1 - 2 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10000, hm_le, heq_win, hlog_big, hω_top.eventually_ge_atTop (4 : ℝ)] with
      n hn hmn heq_n hlog hω4
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpn_eq : p n * (n.choose 2 : ℝ) = (m n : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      rw [hpn_eq, sub_self, abs_zero]; exact mul_nonneg (by linarith only [hω4]) (Real.sqrt_nonneg _)
    set K_eq := K_eq_gnm n (m n) (1 / ω n)
    obtain ⟨hsum_lo, hEpos, hrat⟩ := heq_n (m n) hmn (by linarith only [hwin_m]) (m n) le_rfl hmn hwin_m
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hmn (show 1 / ω n ≤ 1 from (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    have hKeq_le_n1 : K_eq ≤ n + 1 := Nat.le_succ_of_le hKeq_spec.2.1
    have hlo_prob : 1 - 2 / ω n ≤ gnmProb n (m n) (fun G => (K_eq : ℕ∞) ≤ equitableChromaticNumber G) :=
      le_trans (by linarith only [hsum_lo]) (gnmProb_equitableChromaticNumber_ge_of_sum hKeq_le_n1 hmn)
    have hEX2_pos : 0 < gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hden_pos : (0 : ℝ) < ((n.choose 2).choose (m n) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
      have hsum0 : ∑ G ∈ graphsWithEdges n (m n), (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left
        exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n (m n) (fun G => equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_equitableChromaticNumber_le_of_second_moment (n := n) (m := m n) (by omega : 1 ≤ K_eq + 1) hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2
          / gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]
        linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring
      rw [heq]; exact le_trans hinv hpz
    have hunion := gnmProb_union_le n (m n)
      (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G)
      (fun G => ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hmn, gnmProb_compl hmn] at hunion
    have hcompl := gnmProb_compl hmn (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n (m n) (fun G => ¬ (equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n (m n) (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G ∨ ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n (m n) fun G hnot => ?_
      by_contra hboth; push Not at hboth; apply hnot
      cases h : equitableChromaticNumber G with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_eq + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_eq ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_eq + 1 := by exact_mod_cast hboth.2
        have hcases : a = K_eq ∨ a = K_eq + 1 := by omega
        rcases hcases with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  · filter_upwards [hm_le] with n hmn; exact gnmProb_le_one hmn _

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL THEOREM 1.4(c) (EXACT 3-POINT SEPARATION & TWO-SIDED DIVERGING ASYMPTOTIC GAP `χ_eq - χ`):**
Whenever `n^{-1/2} * log n ≪ p(n) ≤ (2 - ε) / log n` and `ω(n) → ∞` with `ω(n) ≤ log n` and
`ω(n) √p(n) ≤ 1 / 100`, setting `K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)`,
`K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)`, and
`Δ(n) := (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) * ((K : ℝ) ^ 2 / (n : ℝ))`:
1. `Δ(n) → ∞` (`Tendsto Δ atTop atTop`),
2. For every `δ > 0`, eventually `(1 - δ) * Δ(n) ≤ (K_eq : ℝ) - (K : ℝ) ≤ (1 + δ) * Δ(n)`,
3. **Exact 3-point separation + two-sided asymptotic gap in BOTH `G(n, p(n))` and `G(n, ⌊p(n) C(n, 2)⌋)`:**
   Whp simultaneously in both models, `equitableChromaticNumber G ∈ {K_eq, K_eq + 1}`,
   `G.chromaticNumber ∈ {K, K + 1}`, AND `(1 - δ) * Δ(n) ≤ (equitableChromaticNumber G).toNat - G.chromaticNumber.toNat ≤ (1 + δ) * Δ(n)`! -/
theorem main_thm_1_4c_separation_gnp_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_super : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
    let K : ℕ → ℕ := fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
    let K_eq : ℕ → ℕ := fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
    let Δ : ℕ → ℝ := fun n => (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) * ((K n : ℝ) ^ 2 / (n : ℝ))
    Tendsto Δ atTop atTop ∧
    (∀ δ : ℝ, 0 < δ →
      (∀ᶠ n : ℕ in atTop, (1 - δ) * Δ n ≤ (K_eq n : ℝ) - (K n : ℝ) ∧ (K_eq n : ℝ) - (K n : ℝ) ≤ (1 + δ) * Δ n) ∧
      Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
         (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
        (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧
        ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
         (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
        (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧
        ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n)) atTop (nhds 1)) := by
  intro K K_eq Δ
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hll_zero : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_log_log_div_log_zero
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n := by
    filter_upwards [eventually_ge_atTop 10, hp_super 1 zero_lt_one, hlog2_rpow, hlog_big] with n hn hsup hlog2r hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
      have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [h1, hlog]
      exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    have h1 := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
    rw [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + 1 / 6 = -(1 / 2 : ℝ) by norm_num] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hlog] : 0 ≤ Real.log (n : ℝ))
    linarith only [h2, hsup, show (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log (n : ℝ) * Real.log (n : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring,
      show 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) by ring]
  have h11a := main_thm_1_1a_common_center hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have h14a := main_thm_1_4a_equitable_common_center hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hω_sqrtp
  -- Helper: prove `Δ(n) → ∞` AND `Δ_raw(n) / Δ(n) → 1`!
  have hΔ_top : Tendsto Δ atTop atTop := by
    rw [tendsto_atTop]
    intro B
    set C : ℝ := max 1 (16 * Real.sqrt (max 1 B))
    have hn497_ev : ∀ᶠ n : ℕ in atTop, 32 * max 1 B ≤ (n : ℝ) ^ (497 / 1000 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 497 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10000, hp_super C (by positivity), hp_lo, hp_hi, hlog_big, hn001_big,
      hlog2_rpow, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hω_sqrtp, hn497_ev] with
      n hn hpsup hplo hphi hlog hn001 hlog2r hω4 hωhi hωsp hn_huge
    set N := n.choose 2
    set M_C := M_ceil n (p n) (ω n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hR, hnR]
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR; nlinarith only [hR, hn_pos]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
    have hp_sm : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
    have hp_lt1 : p n < 1 := by
      have : 2 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlog]
      linarith only [hp_sm, this]
    -- Show `p_MC ∈ [(1/2) p n, 2 p n]`:
    have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have hpN_ge : (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast] at hm
        rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (2 : ℝ) / 4)
              = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
        have hpos_t : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
        linarith only [hm, hpos_t]
      have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hp2 : 0 ≤ (p n) ^ 2 := sq_nonneg _
        nlinarith only [hp_pos, hN_pos, hp2]
      have hsb : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hn43 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        nlinarith only [hpN_ge, hn43, sq_pos_of_pos hlogn_pos]
      have h1 : ω n * Real.sqrt (p n * (N : ℝ)) ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have ha : ω n ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) := by linarith only [hωhi, hsb]
        have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb; exact hb
      have h2 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have : (8 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by linarith only [hsb, hlog]
        nlinarith [Real.sq_sqrt (show 0 ≤ p n * (N : ℝ) by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq (by linarith only [hω4] : 0 ≤ ω n), h1, h2]
    have hMC_lo : (3 / 4 : ℝ) * (p n * (N : ℝ)) ≤ (M_C : ℝ) := by
      have h1 : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (M_C : ℝ) := le_trans (le_max_right 0 _) (Nat.le_ceil _)
      linarith only [h1, hwin_sm]
    have hMC_hi : (M_C : ℝ) ≤ (5 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have h1 : (M_C : ℝ) ≤ max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) + 1 := (Nat.ceil_lt_add_one (le_max_left 0 _)).le
      have h2 : max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) ≤ p n * (N : ℝ) :=
        max_le (by positivity) (by linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))])
      linarith only [h1, h2, hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
    have hMC_1 : 1 ≤ M_C := by
      have : (1 : ℝ) ≤ (M_C : ℝ) := by linarith only [hMC_lo, hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
      exact_mod_cast this
    have hpMC_lo : (3 / 4 : ℝ) * p n ≤ (M_C : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hN_pos]; linarith only [hMC_lo]
    have hpMC_hi : (M_C : ℝ) / (N : ℝ) ≤ (5 / 4 : ℝ) * p n := by rw [div_le_iff₀ hN_pos]; linarith only [hMC_hi]
    have hMC_lt : M_C < N := by
      have : (M_C : ℝ) / (N : ℝ) < 1 := by
        have h1 : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) < 1 := by
          have h3 : 3 / Real.log (n : ℝ) < 1 := by rw [div_lt_one hlogn_pos]; linarith only [hlog]
          have h52 : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ≤ 3 / Real.log (n : ℝ) := by
            rw [show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = (5 / 2 : ℝ) / Real.log (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
          linarith only [h3, h52]
        linarith only [hpMC_hi, hp_sm, h1]
      exact_mod_cast (div_lt_one hN_pos).mp this
    have hpMC_lo_half : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M_C : ℝ) / (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hplo (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hpos : 0 ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by positivity
      linarith only [hpMC_lo, h1, hpos]
    have hloc := threshold_qs_sharp_location hn hMC_1 hMC_lt hlog hn001
      hpMC_lo_half
      (by linarith only [hpMC_hi, hp_sm, show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ≤ 3 / Real.log (n : ℝ) by rw [show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = (5 / 2 : ℝ) / Real.log (n : ℝ) by ring]; exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le])
      (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
      ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    dsimp only at hloc
    obtain ⟨hK_lo, _, _, hKn, _, hK_qs, _⟩ := hloc
    -- From `q_MC * (n / K) ≤ 2 * log K + 200 / log n ≤ 3 * log n`, we get `K ≥ (n * p n) / (4 * log n)`!
    have hK_ge : (n : ℝ) * p n / (4 * Real.log (n : ℝ)) ≤ (K n : ℝ) := by
      have hK_pos : (0 : ℝ) < (K n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hK_lo
      have hq_ge : (3 / 4 : ℝ) * p n ≤ -Real.log (1 - (M_C : ℝ) / (N : ℝ)) :=
        le_trans hpMC_lo (by linarith only [log_one_sub_le (show (M_C : ℝ) / (N : ℝ) < 1 by exact (div_lt_one hN_pos).mpr (by exact_mod_cast hMC_lt))])
      have hqs_ub : -Real.log (1 - (M_C : ℝ) / (N : ℝ)) * ((n : ℝ) / (K n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have hlogK_le : Real.log (K n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast le_trans (K_gnm_le_K_eq_gnm (by omega) hMC_lt.le ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))) hKn)
        have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlog]
        linarith only [(abs_le.mp hK_qs).2, hlogK_le, h200, hlog]
      have h1 : (3 / 4 : ℝ) * p n * ((n : ℝ) / (K n : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hq_ge (by positivity)) hqs_ub
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right h1 hK_pos.le
      have hrew : (3 / 4 : ℝ) * p n * ((n : ℝ) / (K n : ℝ)) * (K n : ℝ) = (3 / 4 : ℝ) * ((n : ℝ) * p n) := by field_simp [hK_pos.ne']
      linarith only [hm, hrew, hK_pos, hlogn_pos]
    have hK2_n : (n : ℝ) * (p n) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) ≤ (K n : ℝ) ^ 2 / (n : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
      have hdiv := div_le_div_of_nonneg_right hsq hn_pos.le
      refine le_trans (le_of_eq ?_) hdiv
      field_simp [hn_pos.ne', hlogn_pos.ne']; ring
    have hnp_gt1 : 1 < (n : ℝ) * p n := by
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * p n := by
        have hm := mul_le_mul_of_nonneg_left hpsup hn_pos.le
        have hsp : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
        have h2 : (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ C * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (n : ℝ) := by
          rw [hsp]
          have hpos : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith only [hC1, hpos]
        linarith only [hm, h2, show (n : ℝ) * (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ))
            = C * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (n : ℝ) by ring]
      have hn12 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [h1, hn12, hlog]
    have hlognp_pos : 0 < Real.log ((n : ℝ) * p n) := Real.log_pos hnp_gt1
    have hlognp_le : Real.log ((n : ℝ) * p n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by nlinarith only [hp_lt1, hn_pos])
    -- Split on `p n ≤ n^{-1/4}` vs `n^{-1/4} < p n`!
    dsimp only [Δ]
    by_cases hp_spl : p n ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))
    · have hlog2pi : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (2 * Real.pi / p n) := by
        have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.pi / p n := by
          rw [le_div_iff₀ hp_pos]
          have hm := mul_le_mul_of_nonneg_left hp_spl (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).le
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hm
          linarith [Real.pi_gt_three]
        have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) h1
        rwa [Real.log_rpow hn_pos] at this
      have hrat_ge : (1 / 8 : ℝ) ≤ Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hlog2pi, hlognp_le]
      have hC_sq : (n : ℝ) * (p n) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) ≥ C ^ 2 / 16 := by
        have hsq := pow_le_pow_left₀ (by positivity) hpsup 2
        have hm := mul_le_mul_of_nonneg_left hsq hn_pos.le
        have hsp : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
          conv_lhs => rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        have hrew : (n : ℝ) * (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ^ 2
            = C ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
          calc (n : ℝ) * (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ^ 2
              = C ^ 2 * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by ring
            _ = C ^ 2 * (Real.log (n : ℝ)) ^ 2 := by rw [hsp, mul_one]
        rw [hrew] at hm
        have hdiv := div_le_div_of_nonneg_right hm (show 0 ≤ 16 * (Real.log (n : ℝ)) ^ 2 by positivity)
        have hrew2 : C ^ 2 * (Real.log (n : ℝ)) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) = C ^ 2 / 16 := by
          field_simp [hlogn_pos.ne']
        linarith only [hdiv, hrew2]
      have hCB : 8 * B ≤ C ^ 2 / 16 := by
        have h1 : 16 * Real.sqrt (max 1 B) ≤ C := le_max_right _ _
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left 1 B))] at h2
        have h3 : B ≤ max 1 B := le_max_right _ _
        have h4 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
        linarith only [h2, h3, h4]
      have hm := mul_le_mul hrat_ge (le_trans hC_sq hK2_n) (by positivity) (by positivity)
      linarith only [hm, hCB]
    · push Not at hp_spl
      have hlog2pi : (1 : ℝ) ≤ Real.log (2 * Real.pi / p n) := by
        have h1 : Real.exp 1 ≤ 2 * Real.pi / p n := by
          rw [le_div_iff₀ hp_pos]
          have h2 : Real.exp 1 * p n ≤ 3 * (2 / Real.log (n : ℝ)) := by
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            exact mul_le_mul he3 hp_sm hp_pos.le (by norm_num)
          have h3 : 3 * (2 / Real.log (n : ℝ)) ≤ 2 * Real.pi := by
            have h6 : 6 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlog]
            have hrew : 3 * (2 / Real.log (n : ℝ)) = 6 / Real.log (n : ℝ) := by ring
            linarith [Real.pi_gt_three, h6, hrew]
          linarith only [h2, h3]
        have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
      have hrat_ge : 1 / (2 * Real.log (n : ℝ)) ≤ Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hlog2pi, hlognp_le, hlogn_pos, hlognp_pos]
      have hK2_big : (n : ℝ) ^ (1 / 2 : ℝ) / (16 * (Real.log (n : ℝ)) ^ 2) ≤ (K n : ℝ) ^ 2 / (n : ℝ) := by
        have hsq := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hp_spl.le 2
        have hm := mul_le_mul_of_nonneg_left hsq hn_pos.le
        have hsp : (n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hsp] at hm
        exact le_trans (div_le_div_of_nonneg_right hm (by positivity)) hK2_n
      have hprod := mul_le_mul hrat_ge hK2_big (by positivity) (by positivity)
      have hbig : B ≤ 1 / (2 * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) / (16 * (Real.log (n : ℝ)) ^ 2)) := by
        have hrew : 1 / (2 * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) / (16 * (Real.log (n : ℝ)) ^ 2))
            = (n : ℝ) ^ (1 / 2 : ℝ) / (32 * (Real.log (n : ℝ)) ^ 3) := by ring
        rw [hrew, le_div_iff₀ (by positivity)]
        have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
          have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
          have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [h1, hlog]
          have h3 := pow_le_pow_left₀ hlogn_pos.le h2 3
          conv_rhs at h3 => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num at h3; exact h3
        have hsp : (n : ℝ) ^ (497 / 1000 : ℝ) * (n : ℝ) ^ (3 / 1000 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hB_le : B ≤ max 1 B := le_max_right _ _
        have hmul := mul_le_mul hn_huge hlog3 (by positivity) (by positivity)
        rw [hsp] at hmul
        have hB32 : B * (32 * (Real.log (n : ℝ)) ^ 3) ≤ 32 * max 1 B * (Real.log (n : ℝ)) ^ 3 := by
          have := mul_le_mul_of_nonneg_right hB_le (show 0 ≤ 32 * (Real.log (n : ℝ)) ^ 3 by positivity)
          linarith only [this, show max 1 B * (32 * (Real.log (n : ℝ)) ^ 3) = 32 * max 1 B * (Real.log (n : ℝ)) ^ 3 by ring]
        linarith only [hB32, hmul]
      linarith only [hprod, hbig]
  -- Now prove the two-sided asymptotic gap & 3-point separation for every `δ > 0`!
  refine ⟨hΔ_top, fun δ hδ => ?_⟩
  have hgap_ev : ∀ᶠ n : ℕ in atTop,
      (1 - δ / 2) * Δ n ≤ (K_eq n : ℝ) - (K n : ℝ) ∧ (K_eq n : ℝ) - (K n : ℝ) ≤ (1 + δ / 2) * Δ n := by
    set δ' : ℝ := min (1 / 16) (δ / 16)
    have hδ'0 : 0 < δ' := by positivity
    have hδ'le : δ' ≤ 1 / 16 := min_le_left _ _
    have hδ'δ : δ' ≤ δ / 16 := min_le_right _ _
    have hloglog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 6) (10 ^ 6 / δ') ≤ Real.log (Real.log (n : ℝ)) :=
      hloglog_top.eventually_ge_atTop _
    have hll_sm : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ δ' / 20 :=
      hll_zero.eventually (Iic_mem_nhds (by positivity))
    have hΔ_big : ∀ᶠ n : ℕ in atTop, 100 / δ' ≤ Δ n := hΔ_top.eventually_ge_atTop _
    have hlog_big_ε : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10000, hp_super 1 zero_lt_one, hp_lo, hp_hi, hlog_big_ε, hn001_big,
      hlog2_rpow, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hω_sqrtp, hloglog_big, hll_sm, hΔ_big] with
      n hn hpsup hplo hphi hlogε hn001 hlog2r hω4 hωhi hωsp hllbig hllsm hΔbig
    have hlog : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogε
    have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogε
    set N := n.choose 2
    set M_C := M_ceil n (p n) (ω n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      have hnat : 2 * N = n * (n - 1) := by dsimp only [N]; rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hR : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hR; push_cast at hR
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hR, hnR]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
    have hp_sm : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
    have hp_lt1 : p n < 1 := by
      have : 2 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlog]
      linarith only [hp_sm, this]
    have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have hpN_ge : (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast] at hm
        rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (2 : ℝ) / 4)
              = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
        have hpos_t : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
        linarith only [hm, hpos_t]
      have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hp2 : 0 ≤ (p n) ^ 2 := sq_nonneg _
        nlinarith only [hp_pos, hN_pos, hp2]
      have hsb : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hn43 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        nlinarith only [hpN_ge, hn43, sq_pos_of_pos hlogn_pos]
      have h1 : ω n * Real.sqrt (p n * (N : ℝ)) ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have ha : ω n ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) := by linarith only [hωhi, hsb]
        have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb; exact hb
      have h2 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have : (8 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by linarith only [hsb, hlog]
        nlinarith [Real.sq_sqrt (show 0 ≤ p n * (N : ℝ) by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq (by linarith only [hω4] : 0 ≤ ω n), h1, h2]
    have hMC_lo : (3 / 4 : ℝ) * (p n * (N : ℝ)) ≤ (M_C : ℝ) := by
      have h1 : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (M_C : ℝ) := le_trans (le_max_right 0 _) (Nat.le_ceil _)
      linarith only [h1, hwin_sm]
    have hMC_hi : (M_C : ℝ) ≤ (5 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have h1 : (M_C : ℝ) ≤ max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) + 1 := (Nat.ceil_lt_add_one (le_max_left 0 _)).le
      have h2 : max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) ≤ p n * (N : ℝ) :=
        max_le (by positivity) (by linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))])
      linarith only [h1, h2, hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
    have hMC_1 : 1 ≤ M_C := by
      have : (1 : ℝ) ≤ (M_C : ℝ) := by linarith only [hMC_lo, hwin_sm, show (0 : ℝ) ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by positivity]
      exact_mod_cast this
    have hpMC_lo : (3 / 4 : ℝ) * p n ≤ (M_C : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hN_pos]; linarith only [hMC_lo]
    have hpMC_hi : (M_C : ℝ) / (N : ℝ) ≤ (5 / 4 : ℝ) * p n := by rw [div_le_iff₀ hN_pos]; linarith only [hMC_hi]
    have hMC_lt : M_C < N := by
      have : (M_C : ℝ) / (N : ℝ) < 1 := by
        have h1 : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) < 1 := by
          have h3 : 3 / Real.log (n : ℝ) < 1 := by rw [div_lt_one hlogn_pos]; linarith only [hlog]
          have h52 : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ≤ 3 / Real.log (n : ℝ) := by
            rw [show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = (5 / 2 : ℝ) / Real.log (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le
          linarith only [h3, h52]
        linarith only [hpMC_hi, hp_sm, h1]
      exact_mod_cast (div_lt_one hN_pos).mp this
    set p_MC : ℝ := (M_C : ℝ) / (N : ℝ)
    set q_MC : ℝ := -Real.log (1 - p_MC)
    have hqMC_lo : (3 / 4 : ℝ) * p n ≤ q_MC :=
      le_trans hpMC_lo (by dsimp only [q_MC]; linarith only [log_one_sub_le (show p_MC < 1 by exact (div_lt_one hN_pos).mpr (by exact_mod_cast hMC_lt))])
    have hqMC_hi : q_MC ≤ 2 * p n := by
      have h1 : p_MC ≤ 1 / 10 := by
        have : (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ≤ 1 / 10 := by
          rw [show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = (5 / 2 : ℝ) / Real.log (n : ℝ) by ring, div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlog]
        linarith only [hpMC_hi, hp_sm, this]
      have hp_nn : 0 ≤ p_MC := by positivity
      have h2 : q_MC ≤ p_MC + p_MC ^ 2 := by dsimp only [q_MC]; linarith only [le_log_one_sub_quad hp_nn (by linarith only [h1])]
      nlinarith only [h2, hpMC_hi, h1, hp_pos, hp_nn]
    have hqMC_pos : 0 < q_MC := lt_of_lt_of_le (by positivity) hqMC_lo
    have hlogq_ge : Real.log (Real.log (n : ℝ)) - 2 ≤ Real.log (1 / q_MC) := by
      have h1 : Real.log (n : ℝ) / 4 ≤ 1 / q_MC := by
        rw [div_le_div_iff₀ (by norm_num) hqMC_pos]
        have h2 : q_MC ≤ 4 / Real.log (n : ℝ) := by linarith only [hqMC_hi, hp_sm, show 2 * (2 / Real.log (n : ℝ)) = 4 / Real.log (n : ℝ) by ring]
        have h3 := mul_le_mul_of_nonneg_right h2 hlogn_pos.le
        rw [div_mul_cancel₀ _ hlogn_pos.ne'] at h3
        linarith only [h3, mul_comm q_MC (Real.log (n : ℝ))]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hlogn_pos.ne' (by norm_num)] at h2
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith only [h2, hlog4]
    have hlogq_big : (10 : ℝ) ^ 6 ≤ Real.log (1 / q_MC) := by
      have h1 : max ((10 : ℝ) ^ 6) (10 ^ 6 / δ') ≤ Real.log (Real.log (n : ℝ)) := hllbig
      have h2 : 8 * (10 : ℝ) ^ 6 ≤ Real.log (Real.log (n : ℝ)) := by
        have h3 : (10 : ℝ) ^ 6 ≤ Real.log (Real.log (n : ℝ)) * δ' := (div_le_iff₀ hδ'0).mp (le_trans (le_max_right _ _) h1)
        have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := le_trans (by positivity) (le_trans (le_max_left _ _) h1)
        nlinarith only [h3, hδ'le, hll_nn]
      linarith only [hlogq_ge, h2]
    have hpMC_hi_ε : (M_C : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have hMC_le_pN1 : (M_C : ℝ) ≤ p n * (N : ℝ) + 1 := by
        have h1 : (M_C : ℝ) ≤ max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) + 1 := (Nat.ceil_lt_add_one (le_max_left 0 _)).le
        have h2 : max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) ≤ p n * (N : ℝ) :=
          max_le (by positivity) (by linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))])
        linarith only [h1, h2]
      have h1N : 1 / (N : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hlogn_pos, one_mul]
        have hε_lo : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
          have hsq : ((10 : ℝ) ^ 6 / Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 := by
            rw [div_pow, div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
            have ha := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hlogn_ε
            nlinarith only [ha, hlog]
          nlinarith only [hsq, hε0, hlogn_pos]
        have hlog2_n : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := le_trans hlog2_le
          (by calc (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _)
        have hmul := mul_le_mul_of_nonneg_right hε_lo (show 0 ≤ (n : ℝ) ^ 2 / 8 by positivity)
        have hrew : (10 : ℝ) ^ 6 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 8) = ((10 : ℝ) ^ 6 / 8) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by ring
        have h3 : Real.log (n : ℝ) ≤ ((10 : ℝ) ^ 6 / 8) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
          rw [le_div_iff₀ hlogn_pos]; nlinarith only [hlog2_n, hn_ge1]
        nlinarith only [hmul, hrew, h3, hN_ge, hε0]
      have hdiv := div_le_div_of_nonneg_right hMC_le_pN1 hN_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
      linarith only [hdiv, hphi, h1N, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
    have hpMC_lo_half : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M_C : ℝ) / (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hplo (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hpos : 0 ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by positivity
      linarith only [hpMC_lo, h1, hpos]
    have hgap := K_eq_gnm_gap_bounds hε0 hε2 hn hMC_1 hMC_lt hlogε hn001 hlog2_le
      hpMC_lo_half
      hpMC_hi_ε
      (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
      ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
      hlogq_big
    dsimp only at hgap
    set Δ_raw : ℝ := ((K n : ℝ) / 2) * Real.log (1 / q_MC) / (((n : ℝ) / (K n : ℝ)) * Real.log (K n : ℝ))
    have hloc := threshold_qs_sharp_location hn hMC_1 hMC_lt hlog hn001
      hpMC_lo_half
      (by linarith only [hpMC_hi, hp_sm, show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ≤ 3 / Real.log (n : ℝ) by rw [show (5 / 4 : ℝ) * (2 / Real.log (n : ℝ)) = (5 / 2 : ℝ) / Real.log (n : ℝ) by ring]; exact div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le])
      (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
      ((div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    dsimp only at hloc
    obtain ⟨hK_lo, _, hK_le_Keq, hKeqn, _, hK_qs, _⟩ := hloc
    have hK_pos : (0 : ℝ) < (K n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hK_lo
    have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K n : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_lo; rwa [Real.log_rpow hn_pos] at this
    have hlogK_pos : 0 < Real.log (K n : ℝ) := by linarith only [hlogK_ge3, hlog]
    have hlogK_le : Real.log (K n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast le_trans hK_le_Keq hKeqn)
    have hnp_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * p n := by
      have hm := mul_le_mul_of_nonneg_left hpsup hn_pos.le
      have hsp : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog]
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by nlinarith only [hlog1, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
      rw [show (n : ℝ) * (1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) = ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (n : ℝ) by ring, hsp] at hm
      linarith only [hm, h2]
    have hlognp_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * p n) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hnp_ge; rwa [Real.log_rpow hn_pos] at this
    have hlognp_pos : 0 < Real.log ((n : ℝ) * p n) := by linarith only [hlognp_ge, hlog]
    have hlog2pi_ge : Real.log (Real.log (n : ℝ)) ≤ Real.log (2 * Real.pi / p n) := by
      have h1 : Real.log (n : ℝ) ≤ 2 * Real.pi / p n := by
        rw [le_div_iff₀ hp_pos]
        have h2 := mul_le_mul_of_nonneg_right hp_sm hlogn_pos.le
        rw [div_mul_cancel₀ _ hlogn_pos.ne'] at h2
        linarith [Real.pi_gt_three, h2, mul_comm (p n) (Real.log (n : ℝ))]
      exact Real.log_le_log hlogn_pos h1
    have hlog2pi_pos : 0 < Real.log (2 * Real.pi / p n) := lt_of_lt_of_le (by linarith only [hllbig, le_max_left ((10 : ℝ) ^ 6) (10 ^ 6 / δ')]) hlog2pi_ge
    -- Factor 1: `(1 - δ') * log(2π / p n) ≤ log(1 / q_MC) ≤ (1 + δ') * log(2π / p n)`!
    have hfac1 : (1 - δ') * Real.log (2 * Real.pi / p n) ≤ Real.log (1 / q_MC) ∧
        Real.log (1 / q_MC) ≤ (1 + δ') * Real.log (2 * Real.pi / p n) := by
      have hdiff : |Real.log (1 / q_MC) - Real.log (2 * Real.pi / p n)| ≤ 4 := by
        have hrew : Real.log (1 / q_MC) - Real.log (2 * Real.pi / p n) = Real.log (p n / (2 * Real.pi * q_MC)) := by
          rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [hqMC_pos.ne', hp_pos.ne', Real.pi_ne_zero]
        rw [hrew, abs_le]; constructor
        · have h1 : Real.exp (-4) ≤ p n / (2 * Real.pi * q_MC) := by
            rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 4) (by positivity)]
            have h2 : 2 * Real.pi * q_MC ≤ 4 * Real.pi * p n := by nlinarith only [hqMC_hi, Real.pi_pos]
            have h3 : 4 * Real.pi ≤ Real.exp 4 := by
              have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he27 4
              rw [← Real.exp_natCast_mul] at h4; norm_num at h4; linarith [Real.pi_lt_four]
            nlinarith only [h2, h3, hp_pos]
          have := Real.log_le_log (Real.exp_pos (-4)) h1; rwa [Real.log_exp] at this
        · have h1 : p n / (2 * Real.pi * q_MC) ≤ Real.exp 4 := by
            rw [div_le_iff₀ (by positivity)]
            have h2 : (3 / 2 : ℝ) * Real.pi * p n ≤ 2 * Real.pi * q_MC := by nlinarith only [hqMC_lo, Real.pi_pos]
            have h3 : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.pi * Real.exp 4 := by
              have : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
              nlinarith [Real.pi_gt_three]
            nlinarith only [h2, h3, hp_pos, Real.exp_pos 4]
          have := Real.log_le_log (by positivity) h1; rwa [Real.log_exp] at this
      have h4_le : 4 ≤ δ' * Real.log (2 * Real.pi / p n) := by
        have h1 : (10 : ℝ) ^ 6 ≤ δ' * Real.log (Real.log (n : ℝ)) := by linarith [(div_le_iff₀ hδ'0).mp (le_trans (le_max_right _ _) hllbig)]
        nlinarith only [h1, hlog2pi_ge, hδ'0]
      constructor <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2, h4_le]
    -- Factor 2: `(1 - δ') * log(n * p n) ≤ log(K n) ≤ (1 + δ') * log(n * p n)`!
    have hfac2 : (1 - δ') * Real.log ((n : ℝ) * p n) ≤ Real.log (K n : ℝ) ∧
        Real.log (K n : ℝ) ≤ (1 + δ') * Real.log ((n : ℝ) * p n) := by
      -- From `hK_qs : |q_MC * (n / K) - 2 * log K| ≤ 200 / log n`, `(1/2) * log n ≤ q_MC * (n / K) ≤ 3 * log n`,
      -- so `(n * p n) / (4 * log n) ≤ K n ≤ 4 * (n * p n) / log n`!
      have hK_lo_np : (n : ℝ) * p n / (4 * Real.log (n : ℝ)) ≤ (K n : ℝ) := by
        have hqs_ub : q_MC * ((n : ℝ) / (K n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
          have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlog]
          linarith only [(abs_le.mp hK_qs).2, hlogK_le, h200, hlog]
        have h1 : (3 / 4 : ℝ) * p n * ((n : ℝ) / (K n : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hqMC_lo (by positivity)) hqs_ub
        rw [div_le_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_right h1 hK_pos.le
        have hrew : (3 / 4 : ℝ) * p n * ((n : ℝ) / (K n : ℝ)) * (K n : ℝ) = (3 / 4 : ℝ) * ((n : ℝ) * p n) := by field_simp [hK_pos.ne']
        linarith only [hm, hrew, hK_pos, hlogn_pos]
      have hK_hi_np : (K n : ℝ) ≤ 4 * ((n : ℝ) * p n) := by
        have hqs_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_MC * ((n : ℝ) / (K n : ℝ)) := by
          have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlog]
          linarith only [(abs_le.mp hK_qs).1, hlogK_ge3, h200, hlog]
        have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 2 * p n * ((n : ℝ) / (K n : ℝ)) :=
          le_trans hqs_lb (mul_le_mul_of_nonneg_right hqMC_hi (by positivity))
        have hm := mul_le_mul_of_nonneg_right h1 hK_pos.le
        have hrew : 2 * p n * ((n : ℝ) / (K n : ℝ)) * (K n : ℝ) = 2 * ((n : ℝ) * p n) := by field_simp [hK_pos.ne']
        have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog]
        nlinarith only [hm, hrew, hlog1, hK_pos]
      have h1 := Real.log_le_log (by positivity) hK_lo_np
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hlogn_pos.ne'] at h1
      have h2 := Real.log_le_log hK_pos hK_hi_np
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog4 : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      have hll_bd : Real.log (Real.log (n : ℝ)) + 2 ≤ δ' * Real.log ((n : ℝ) * p n) := by
        have ha : Real.log (Real.log (n : ℝ)) ≤ (δ' / 20) * Real.log (n : ℝ) := (div_le_iff₀ hlogn_pos).mp hllsm
        have hb : (2 : ℝ) ≤ (δ' / 20) * Real.log (n : ℝ) := by
          have hc : (10 : ℝ) ^ 6 ≤ δ' * Real.log (Real.log (n : ℝ)) := by linarith [(div_le_iff₀ hδ'0).mp (le_trans (le_max_right _ _) hllbig)]
          have hd : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_self hlogn_pos.le
          nlinarith only [hc, hd, hδ'0]
        nlinarith only [ha, hb, hlognp_ge, hδ'0]
      have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith only [hlog])
      constructor <;> linarith only [h1, h2, hlog4, hll_bd, hll_nn]
    -- Combine Factor 1 and Factor 2: `(1 - 2 * δ') * Δ n ≤ Δ_raw ≤ (1 + 3 * δ') * Δ n`!
    have hΔ_raw_eq : Δ_raw = (Real.log (1 / q_MC) / (2 * Real.log (K n : ℝ))) * ((K n : ℝ) ^ 2 / (n : ℝ)) := by
      dsimp only [Δ_raw]; field_simp [hn_pos.ne', hK_pos.ne', hlogK_pos.ne']
    have hΔ_cmp : (1 - 2 * δ') * Δ n ≤ Δ_raw ∧ Δ_raw ≤ (1 + 3 * δ') * Δ n := by
      rw [hΔ_raw_eq]; dsimp only [Δ]
      have hK2_nn : 0 ≤ (K n : ℝ) ^ 2 / (n : ℝ) := by positivity
      constructor
      · have h1 : (1 - 2 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)))
            ≤ Real.log (1 / q_MC) / (2 * Real.log (K n : ℝ)) := by
          have ha : (1 - δ') / (1 + δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)))
              ≤ Real.log (1 / q_MC) / (2 * Real.log (K n : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1' := mul_le_mul hfac1.1 hfac2.2 hlogK_pos.le (by linarith only [hlogq_big])
            linarith only [h1',
              show (1 - δ') * Real.log (2 * Real.pi / p n) * (2 * Real.log (K n : ℝ))
                  = 2 * ((1 - δ') * Real.log (2 * Real.pi / p n) * Real.log (K n : ℝ)) by ring,
              show Real.log (1 / q_MC) * ((1 + δ') * (2 * Real.log ((n : ℝ) * p n)))
                  = 2 * (Real.log (1 / q_MC) * ((1 + δ') * Real.log ((n : ℝ) * p n))) by ring]
          have hb : 1 - 2 * δ' ≤ (1 - δ') / (1 + δ') := by
            rw [le_div_iff₀ (by linarith only [hδ'0])]; nlinarith only [hδ'0, hδ'le]
          exact le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ha
        have := mul_le_mul_of_nonneg_right h1 hK2_nn
        linarith only [this,
          show (1 - 2 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) * ((K n : ℝ) ^ 2 / (n : ℝ))
              = (1 - 2 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)) * ((K n : ℝ) ^ 2 / (n : ℝ))) by ring]
      · have h1 : Real.log (1 / q_MC) / (2 * Real.log (K n : ℝ))
            ≤ (1 + 3 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) := by
          have ha : Real.log (1 / q_MC) / (2 * Real.log (K n : ℝ))
              ≤ (1 + δ') / (1 - δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by nlinarith only [hlognp_pos, hδ'le])]
            have h1' := mul_le_mul hfac1.2 hfac2.1 (by nlinarith only [hlognp_pos, hδ'le]) (by positivity)
            linarith only [h1',
              show Real.log (1 / q_MC) * ((1 - δ') * (2 * Real.log ((n : ℝ) * p n)))
                  = 2 * (Real.log (1 / q_MC) * ((1 - δ') * Real.log ((n : ℝ) * p n))) by ring,
              show (1 + δ') * Real.log (2 * Real.pi / p n) * (2 * Real.log (K n : ℝ))
                  = 2 * ((1 + δ') * Real.log (2 * Real.pi / p n) * Real.log (K n : ℝ)) by ring]
          have hb : (1 + δ') / (1 - δ') ≤ 1 + 3 * δ' := by
            rw [div_le_iff₀ (by linarith only [hδ'le])]; nlinarith only [hδ'0, hδ'le]
          exact le_trans ha (mul_le_mul_of_nonneg_right hb (by positivity))
        have := mul_le_mul_of_nonneg_right h1 hK2_nn
        linarith only [this,
          show (1 + 3 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) * ((K n : ℝ) ^ 2 / (n : ℝ))
              = (1 + 3 * δ') * (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n)) * ((K n : ℝ) ^ 2 / (n : ℝ))) by ring]
    -- Apply `hgap.1` and `hgap.2` with `δ_rel := δ'`:
    have h200k : 200000 / Real.log (1 / q_MC) ≤ δ' := by
      have h1 : (10 : ℝ) ^ 6 ≤ δ' * Real.log (Real.log (n : ℝ)) := by linarith [(div_le_iff₀ hδ'0).mp (le_trans (le_max_right _ _) hllbig)]
      rw [div_le_iff₀ (by linarith only [hlogq_big])]
      nlinarith only [h1, hlogq_ge, hδ'0, hlogq_big]
    have hΔnn : 0 ≤ Δ n := by linarith only [hΔbig, show (0 : ℝ) < 100 / δ' by positivity]
    have hΔraw_big : 2 / δ' ≤ Δ_raw := by
      have h1 : (3 / 4 : ℝ) * Δ n ≤ Δ_raw := by nlinarith only [hΔ_cmp.1, hδ'le, hΔnn]
      have h2 : 2 / δ' ≤ (3 / 4 : ℝ) * (100 / δ') := by
        have : 0 < 1 / δ' := by positivity
        linarith only [this, show 2 / δ' = 2 * (1 / δ') by ring, show (3 / 4 : ℝ) * (100 / δ') = 75 * (1 / δ') by ring]
      nlinarith only [h1, h2, hΔbig]
    have hlb_raw : (1 - δ') * Δ_raw - 2 ≤ (K_eq n : ℝ) - (K n : ℝ) := hgap.2 δ' h200k (by linarith only [hδ'le]) hΔraw_big
    have hub_raw : (K_eq n : ℝ) - (K n : ℝ) ≤ (1 + 200000 / Real.log (1 / q_MC)) * Δ_raw + 2 := hgap.1
    have h2_le : (2 : ℝ) ≤ (δ' / 4) * Δ n := by
      have h1 : (100 : ℝ) ≤ δ' * Δ n := by linarith [(div_le_iff₀ hδ'0).mp hΔbig]
      linarith only [h1]
    constructor
    · -- Lower bound: `(1 - δ / 2) * Δ n ≤ (1 - δ') * Δ_raw - 2 ≤ K_eq - K`:
      have h1 : (1 - δ') * ((1 - 2 * δ') * Δ n) ≤ (1 - δ') * Δ_raw := mul_le_mul_of_nonneg_left hΔ_cmp.1 (by linarith only [hδ'le])
      have h2 : (1 - 4 * δ') * Δ n ≤ (1 - δ') * ((1 - 2 * δ') * Δ n) - 2 := by
        nlinarith only [h2_le, hδ'0, hδ'le, hΔnn]
      have h3 : (1 - δ / 2) * Δ n ≤ (1 - 4 * δ') * Δ n := by nlinarith only [hδ'δ, hΔnn, hδ'0]
      linarith only [hlb_raw, h1, h2, h3]
    · -- Upper bound: `K_eq - K ≤ (1 + δ') * Δ_raw + 2 ≤ (1 + δ / 2) * Δ n`:
      have h1 : (1 + 200000 / Real.log (1 / q_MC)) * Δ_raw ≤ (1 + δ') * ((1 + 3 * δ') * Δ n) :=
        mul_le_mul (by linarith only [h200k]) hΔ_cmp.2 (by linarith only [hΔraw_big, show (0 : ℝ) < 2 / δ' by positivity]) (by positivity)
      have h2 : (1 + δ') * ((1 + 3 * δ') * Δ n) + 2 ≤ (1 + δ / 2) * Δ n := by
        nlinarith only [h2_le, hδ'0, hδ'le, hδ'δ, hΔnn]
      linarith only [hub_raw, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hgap_ev, hΔ_top.eventually_ge_atTop (0 : ℝ)] with n hg hΔnn
    exact ⟨by nlinarith only [hg.1, hδ, hΔnn], by nlinarith only [hg.2, hδ, hΔnn]⟩
  · -- `G(n, p)`: union bound from `h11a.1` and `h14a.1` + `hgap_ev` + `Δ n ≥ 4 / δ`!
    have hlim : Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))
        + gnpProb n (p n) (fun G => G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)) - 1)
        atTop (nhds 1) := by
      have h := (h14a.1.add h11a.1).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h
    have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
      filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
      have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
      exact lt_of_lt_of_le (by positivity) hlo
    have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
      filter_upwards [hp_hi, hlog_big] with n hhi hlog
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlog]))
      linarith only [hhi, h1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hgap_ev, hΔ_top.eventually_ge_atTop (4 / δ)] with n hp0n hp1n hg hΔ4
      have hmono : gnpProb n (p n) (fun G =>
            (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
            (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
          ≤ gnpProb n (p n) (fun G =>
            ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
             (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
            (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧
            ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n) := by
        refine gnpProb_mono hp0n.le hp1n.le fun G ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, ?_, ?_⟩
        · have hdiff_ge : (K_eq n : ℝ) - (K n : ℝ) - 1 ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp only [ENat.toNat_natCast] <;> push_cast <;> linarith
          have h1_le : (1 : ℝ) ≤ (δ / 2) * Δ n := by
            have := (div_le_iff₀ hδ).mp hΔ4; linarith
          linarith only [hdiff_ge, hg.1, h1_le]
        · have hdiff_le : ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (K_eq n : ℝ) - (K n : ℝ) + 1 := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp only [ENat.toNat_natCast] <;> push_cast <;> linarith
          have h1_le : (1 : ℝ) ≤ (δ / 2) * Δ n := by
            have := (div_le_iff₀ hδ).mp hΔ4; linarith
          linarith only [hdiff_le, hg.2, h1_le]
      have hunion := gnpProb_union_le (n := n) hp0n.le hp1n.le
        (fun G => ¬ (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)))
        (fun G => ¬ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
      rw [gnpProb_compl (p n), gnpProb_compl (p n)] at hunion
      have hcompl := gnpProb_compl (n := n) (p n) (fun G =>
        (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
        (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
      have hdm : gnpProb n (p n) (fun G => ¬ ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
            (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))))
          ≤ gnpProb n (p n) (fun G => ¬ (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∨
            ¬ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) :=
        gnpProb_mono hp0n.le hp1n.le fun G h => not_and_or.mp h
      linarith only [hmono, hunion, hcompl, hdm]
    · filter_upwards [hp0, hp1] with n hp0n hp1n; exact gnpProb_le_one hp0n.le hp1n.le _
  · -- `G(n, ⌊p C(n, 2)⌋)`: identical union bound from `h11a.2` and `h14a.2`!
    have hlim : Tendsto (fun n : ℕ =>
        gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))
        + gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)) - 1)
        atTop (nhds 1) := by
      have h := (h14a.2.add h11a.2).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h
    have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
      filter_upwards [hp_hi, hlog_big] with n hhi hlog
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlog]))
      linarith only [hhi, h1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp1, hgap_ev, hΔ_top.eventually_ge_atTop (4 / δ)] with n hp1n hg hΔ4
      set m := Nat.floor (p n * (n.choose 2 : ℝ))
      have hm_le : m ≤ n.choose 2 := Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])
      have hmono : gnmProb n m (fun G =>
            (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
            (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
          ≤ gnmProb n m (fun G =>
            ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
             (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
            (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧
            ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n) := by
        refine gnmProb_mono n m fun G ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, ?_, ?_⟩
        · have hdiff_ge : (K_eq n : ℝ) - (K n : ℝ) - 1 ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp only [ENat.toNat_natCast] <;> push_cast <;> linarith
          have h1_le : (1 : ℝ) ≤ (δ / 2) * Δ n := by linarith [(div_le_iff₀ hδ).mp hΔ4]
          linarith only [hdiff_ge, hg.1, h1_le]
        · have hdiff_le : ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (K_eq n : ℝ) - (K n : ℝ) + 1 := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp only [ENat.toNat_natCast] <;> push_cast <;> linarith
          have h1_le : (1 : ℝ) ≤ (δ / 2) * Δ n := by linarith [(div_le_iff₀ hδ).mp hΔ4]
          linarith only [hdiff_le, hg.2, h1_le]
      have hunion := gnmProb_union_le n m
        (fun G => ¬ (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)))
        (fun G => ¬ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
      rw [gnmProb_compl hm_le, gnmProb_compl hm_le] at hunion
      have hcompl := gnmProb_compl hm_le (fun G =>
        (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
        (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞)))
      have hdm : gnmProb n m (fun G => ¬ ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧
            (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))))
          ≤ gnmProb n m (fun G => ¬ (equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∨
            ¬ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) :=
        gnmProb_mono n m fun G h => not_and_or.mp h
      linarith only [hmono, hunion, hcompl, hdm]
    · filter_upwards [hp1] with n hp1n
      exact gnmProb_le_one (Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])) _

end ChiGnpE2E
