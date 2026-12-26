module

public import ChiGnpE2E.RegionIIIAndMainEngine2
public import Mathlib.Tactic

/-!
# Engine 1: Row-Aware 1D Conditioned-Sum Backward Induction & Sharp Poisson Cancellation

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Final Milestone 6A of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Sharp Hypergeometric Poisson MGF Cancellation (`hypergeom_poisson_mgf_cancellation_sharp`):**
   Exact elementary telescopic cancellation to `O(p^2 λ / k + p λ / k^2 + p λ / N + p)` across the
   entire density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`.
2. **Binomial Central Moments, Sparse/Dense `|kwQ|^3`, and Bernstein Tail Bounds:**
   - Exact 4th and 6th central moment bounds (`binom_central_pow_4_le`, `binom_central_pow_6_le`).
   - Uniform sparse/dense `|kwQ|^3` and `Z^2 * kwQ^2` bounds (`binom_abs_kwQ_cube_le`,
     `binom_Zsq_kwQsq_le`).
   - Elementary MGF/Bernstein tail bound (`binom_bernstein_tail_le`).
3. **Over-Cap Contraction Lemma (`engine1_overcap_contraction`, Paper 13 Lemma 3.3):**
   Exact Binomial master column identity + linear-tilt absorption (`overcap_linear_tilt_mgf_le`) +
   stochastic domination + convexity lower bounds on both transition (`v = 0`) and super-cap
   (`v ≥ 1`) columns.
4. **Uniform 1D Minor-Arc Decay & 3rd-Order Major-Arc Ratio (`engine1_minor_arc_decay`,
   `engine1_major_arc_ratio_le`):**
   - Non-circular 3-regime minor-arc product decay (`M0`, `M1`, `M2`).
   - Elementary 3rd-order major-arc ratio bound on `p(n) ≤ n^{-0.14}` with exact variance-tilt
     cancellation.
5. **Sequential Row-Exposure Bridge & Master Backward Doob DP Theorem (`perm_overlap_prod_eq_tableExp`,
   `engine1_doob_dp_bound`, Paper 13 Theorem 3.6):**
   Unified bulk (`h = 0`) and heterogeneous residual (`0 ≤ h ≤ n / 2`) light-table exponential-tilt
   upper bound across `n^{-2/3} (log n)^2 ≤ p(n) ≤ n^{-0.14}`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Sharp Hypergeometric Poisson MGF Cancellation (Paper 13 Proposition 2.1(2)) -/

private lemma choose_succ_mul_sub_e1 (A m : ℕ) (hm : m ≤ A) :
    (A + 1 - m) * (A + 1).choose m = (A + 1) * A.choose m := by
  have hle1 : m ≤ A + 1 := Nat.le_succ_of_le hm
  have hsym1 : (A + 1).choose m = (A + 1).choose (A + 1 - m) := (Nat.choose_symm hle1).symm
  have hsym2 : A.choose m = A.choose (A - m) := (Nat.choose_symm hm).symm
  have hsucc : A + 1 - m = (A - m) + 1 := by omega
  rw [hsym1, hsym2, hsucc]
  have habs := Nat.add_one_mul_choose_eq A (A - m)
  linarith

private lemma log_choose_sub_div_choose_eq_sum_e1 {N m x : ℕ} (hx : m + x ≤ N) :
    Real.log (((N - x).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ)
      = ∑ t ∈ Finset.range x, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hA : m ≤ N - (x + 1) := by omega
    have hpos0 : (0 : ℝ) < (((N - (x + 1)).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hA)
    have hpos1 : (0 : ℝ) < (((N - x).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have habs : ((N - x - m : ℕ) : ℝ) * (((N - x).choose m : ℕ) : ℝ)
        = ((N - x : ℕ) : ℝ) * (((N - (x + 1)).choose m : ℕ) : ℝ) := by
      have h := choose_succ_mul_sub_e1 (N - (x + 1)) m hA
      have heq : N - (x + 1) + 1 = N - x := by omega
      rw [heq] at h
      exact_mod_cast h
    have hNx_pos : (0 : ℝ) < ((N - x : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x by omega)
    have hfrac : (((N - (x + 1)).choose m : ℕ) : ℝ) / (((N - x).choose m : ℕ) : ℝ)
        = 1 - (m : ℝ) / ((N - x : ℕ) : ℝ) := by
      have hcast : ((N - x - m : ℕ) : ℝ) = ((N - x : ℕ) : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [div_eq_iff (ne_of_gt hpos1)]
      have h1 : (1 - (m : ℝ) / ((N - x : ℕ) : ℝ)) * (((N - x).choose m : ℕ) : ℝ)
          = (((N - x : ℕ) : ℝ) - (m : ℝ)) * (((N - x).choose m : ℕ) : ℝ) / ((N - x : ℕ) : ℝ) := by
        field_simp [ne_of_gt hNx_pos]
      rw [h1, ← hcast, habs, mul_div_cancel_left₀ _ (ne_of_gt hNx_pos)]
    have hlog := Real.log_div (ne_of_gt hpos0) (ne_of_gt hpos1)
    rw [hfrac] at hlog
    linarith

/-- **Sharp Finite Poisson MGF Cancellation Bound (Paper 13 Proposition 2.1(2)):**
Under `4 * (F₁ + F₂) ≤ N`, `2 * m ≤ N`, `1 ≤ N`, `c₀ ≤ F₁`, `c₀ ≤ F₂`, and `c₀ ≤ F₁ * F₂ / N`,
writing `λ := F₁ * F₂ / N`, `M0 := N - F₁ - F₂ + c₀ + 1`, and `θ := log (M0 / (M0 - m))`,
BOTH the leading `O(p λ)` AND the next-order `O(p λ (F₁ + F₂) / N)` terms cancel identically,
leaving strictly `O(p λ ((F₁ + F₂)/N)^2 + p^2 λ (F₁ + F₂)/N + p λ / N)`:
`log R(c₀) - θ * c₀ + λ * (exp θ - 1)`
`≤ 40 * (m / (N - m)) * λ * ((F₁ + F₂) / N) * ((F₁ + F₂ + m) / N) + 4 * (m / (N - m)) * λ * (c₀ / N + 1 / N)`. -/
theorem hypergeom_poisson_mgf_cancellation_sharp {N m F₁ F₂ c₀ : ℕ}
    (hN1 : 1 ≤ N) (hF4 : 4 * (F₁ + F₂) ≤ N) (hm2 : 2 * m ≤ N)
    (hc1 : c₀ ≤ F₁) (hc2 : c₀ ≤ F₂)
    (hc_lam : (c₀ : ℝ) ≤ (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) :
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    let M0 : ℕ := N - F₁ - F₂ + c₀ + 1
    let θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - m : ℕ) : ℝ))
    Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1)
      ≤ 40 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ))
        + 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
  intro lam M0 θ
  rcases Nat.eq_zero_or_pos F₁ with rfl | hF1_pos
  · have hc0 : c₀ = 0 := by omega
    subst hc0
    have hR1 : hypergeomOverlapRatio N m 0 F₂ 0 = 1 := by
      unfold hypergeomOverlapRatio
      have hpos1 : (0 : ℝ) < ((N - F₂).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos2 : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [Nat.sub_zero, add_zero]
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    rw [hR1]; dsimp only [lam]; simp
  rcases Nat.eq_zero_or_pos F₂ with rfl | hF2_pos
  · have hc0 : c₀ = 0 := by omega
    subst hc0
    have hR1 : hypergeomOverlapRatio N m F₁ 0 0 = 1 := by
      unfold hypergeomOverlapRatio
      have hpos1 : (0 : ℝ) < ((N - F₁).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos2 : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [Nat.sub_zero, add_zero]
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    rw [hR1]; dsimp only [lam]; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (show 0 < M0 by omega)
  have hM0m_pos : (0 : ℝ) < ((M0 - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - m by omega)
  have hM0_ge_N2 : (N : ℝ) / 2 ≤ (M0 : ℝ) := by
    have hnat : N ≤ 2 * M0 := by dsimp only [M0]; omega
    have hR : (N : ℝ) ≤ 2 * (M0 : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hM0m_ge_N4 : (N : ℝ) / 4 ≤ ((M0 - m : ℕ) : ℝ) := by
    have hnat : N ≤ 4 * (M0 - m) := by dsimp only [M0]; omega
    have hR : (N : ℝ) ≤ 4 * ((M0 - m : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hNm_ge_N2 : (N : ℝ) / 2 ≤ ((N - m : ℕ) : ℝ) := by
    have hnat : N ≤ 2 * (N - m) := by omega
    have hR : (N : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hlogR : Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀)
      = (Real.log (((N - (F₁ + F₂ - c₀)).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ))
        - (Real.log (((N - F₁).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ))
        - (Real.log (((N - F₂).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ)) := by
    unfold hypergeomOverlapRatio
    have hidx : N - F₁ - F₂ + c₀ = N - (F₁ + F₂ - c₀) := by omega
    rw [hidx]
    have h1 : (0 : ℝ) < (((N - (F₁ + F₂ - c₀)).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Real.log_div (ne_of_gt (mul_pos h1 h2)) (ne_of_gt (mul_pos h3 h4)),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
        Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
    ring
  rw [hlogR,
      log_choose_sub_div_choose_eq_sum_e1 (x := F₁ + F₂ - c₀) (by omega),
      log_choose_sub_div_choose_eq_sum_e1 (x := F₁) (by omega),
      log_choose_sub_div_choose_eq_sum_e1 (x := F₂) (by omega)]
  have hsplit1 :
      ∑ t ∈ Finset.range (F₁ + F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        = (∑ t ∈ Finset.range F₁, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          + (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ))) := by
    have heq : F₁ + F₂ - c₀ = F₁ + (F₂ - c₀) := by omega
    rw [heq, Finset.sum_range_add]
  have hsplit2 :
      ∑ t ∈ Finset.range F₂, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        = (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          + (∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ))) := by
    have heq : F₂ = (F₂ - c₀) + c₀ := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_range_add _ (F₂ - c₀) c₀
  rw [hsplit1, hsplit2]
  -- Part A: Sharper bound on the `F₂ - c₀` difference sum using `(1 - a)(1 - b)(1 + a + b) ≤ 1`!
  set D : ℕ := F₂ - c₀
  have hA_le :
      (∑ t ∈ Finset.range D, Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ)))
        - (∑ t ∈ Finset.range D, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
      ≤ -((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
        - ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2
            + 2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ t ∈ Finset.range D,
        Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ))
          - Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        ≤ -((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))
            * (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) := by
      intro t ht
      have ht_lt : t < D := Finset.mem_range.mp ht
      set B := N - (F₁ + t)
      set A := N - t
      have hA_eq : A = B + F₁ := by dsimp only [A, B, D] at *; omega
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by dsimp only [B, D] at *; omega)
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by dsimp only [A, D] at *; omega)
      have hAm_pos : (0 : ℝ) < (A : ℝ) - (m : ℝ) := by
        have : m < A := by dsimp only [A, D] at *; omega
        have : (m : ℝ) < (A : ℝ) := by exact_mod_cast this
        linarith
      have hBm_pos : (0 : ℝ) < (B : ℝ) - (m : ℝ) := by
        have : m < B := by dsimp only [B, D] at *; omega
        have : (m : ℝ) < (B : ℝ) := by exact_mod_cast this
        linarith
      have h1A_pos : 0 < 1 - (m : ℝ) / (A : ℝ) := by rw [sub_pos, div_lt_one hA_pos]; linarith
      have h1B_pos : 0 < 1 - (m : ℝ) / (B : ℝ) := by rw [sub_pos, div_lt_one hB_pos]; linarith
      rw [← Real.log_div (ne_of_gt h1B_pos) (ne_of_gt h1A_pos)]
      have hrat : (1 - (m : ℝ) / (B : ℝ)) / (1 - (m : ℝ) / (A : ℝ))
          = 1 - (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) := by
        have hAR : (A : ℝ) = (B : ℝ) + (F₁ : ℝ) := by exact_mod_cast hA_eq
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos, ne_of_gt hAm_pos]
        rw [hAR]; ring
      rw [hrat]
      have hlt1 : (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) < 1 := by
        rw [div_lt_one (mul_pos hB_pos hAm_pos)]
        have hAR : (A : ℝ) = (B : ℝ) + (F₁ : ℝ) := by exact_mod_cast hA_eq
        nlinarith
      have hlog_step := log_one_sub_le hlt1
      -- Show `(B * (A - m)) * (1 + (F₁ + t)/N + t/(N - m)) ≤ N * (N - m)` via `(1-a)(1-b)(1+a+b) ≤ 1`:
      set a : ℝ := ((F₁ : ℝ) + (t : ℝ)) / (N : ℝ)
      set b : ℝ := (t : ℝ) / ((N - m : ℕ) : ℝ)
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hb0 : 0 ≤ b := by dsimp only [b]; positivity
      have hab1 : a + b ≤ 1 := by
        have hF1t : (F₁ : ℝ) + (t : ℝ) ≤ (N : ℝ) / 4 := by
          have hnat : 4 * (F₁ + t) ≤ N := by dsimp only [D] at ht_lt; omega
          have hR : 4 * ((F₁ : ℝ) + (t : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have ha14 : a ≤ 1 / 4 := by dsimp only [a]; rw [div_le_iff₀ hN_pos]; linarith only [hF1t]
        have htN4 : (t : ℝ) ≤ (N : ℝ) / 4 := by
          have hnat : 4 * t ≤ N := by dsimp only [D] at ht_lt; omega
          have hR : 4 * (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hb12 : b ≤ 1 / 2 := by dsimp only [b]; rw [div_le_iff₀ hNm_pos]; linarith only [htN4, hNm_ge_N2]
        linarith only [ha14, hb12]
      have hpoly : (1 - a) * (1 - b) * (1 + a + b) ≤ 1 := by
        have h1 : 1 - (1 - a) * (1 - b) * (1 + a + b) = a ^ 2 + b ^ 2 + a * b * (1 - a - b) := by ring
        have hnn : 0 ≤ a ^ 2 + b ^ 2 + a * b * (1 - a - b) := by
          nlinarith only [sq_nonneg a, sq_nonneg b, ha0, hb0, hab1]
        linarith only [h1, hnn]
      have hB_eq : (B : ℝ) = (N : ℝ) * (1 - a) := by
        have hcast : (B : ℝ) = (N : ℝ) - ((F₁ : ℝ) + (t : ℝ)) := by
          dsimp only [B]; rw [Nat.cast_sub (by dsimp only [D] at ht_lt; omega)]; push_cast; rfl
        dsimp only [a]; rw [hcast]; field_simp [ne_of_gt hN_pos]
      have hAm_eq : (A : ℝ) - (m : ℝ) = ((N - m : ℕ) : ℝ) * (1 - b) := by
        have hcast : (A : ℝ) - (m : ℝ) = ((N - m : ℕ) : ℝ) - (t : ℝ) := by
          dsimp only [A]; rw [Nat.cast_sub (by dsimp only [D] at ht_lt; omega), Nat.cast_sub (by omega)]; ring
        dsimp only [b]; rw [hcast]; field_simp [ne_of_gt hNm_pos]
      have h1_ab : (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) ≤ 1 + a + b := by
        have ht_div : (t : ℝ) / (N : ℝ) ≤ (t : ℝ) / ((N - m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg t) hNm_pos (by exact_mod_cast Nat.sub_le N m)
        dsimp only [a, b]; linarith only [ht_div,
          show ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (t : ℝ)) / (N : ℝ) + (t : ℝ) / (N : ℝ) by ring]
      have hinv_ge : (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ))
          ≤ 1 / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) := by
        rw [div_le_div_iff₀ (mul_pos hN_pos hNm_pos) (mul_pos hB_pos hAm_pos), one_mul]
        have h1 : (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) * ((B : ℝ) * ((A : ℝ) - (m : ℝ)))
            ≤ (1 + a + b) * ((B : ℝ) * ((A : ℝ) - (m : ℝ))) :=
          mul_le_mul_of_nonneg_right h1_ab (mul_pos hB_pos hAm_pos).le
        have h2 : (1 + a + b) * ((B : ℝ) * ((A : ℝ) - (m : ℝ)))
            = ((1 - a) * (1 - b) * (1 + a + b)) * ((N : ℝ) * ((N - m : ℕ) : ℝ)) := by
          rw [hB_eq, hAm_eq]; ring
        have h3 := mul_le_mul_of_nonneg_right hpoly (mul_pos hN_pos hNm_pos).le
        linarith only [h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_left hinv_ge (show 0 ≤ (m : ℝ) * (F₁ : ℝ) by positivity)
      have hrew1 : (m : ℝ) * (F₁ : ℝ) * ((1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))
          = ((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ))) * (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ)) := by ring
      have hrew2 : (m : ℝ) * (F₁ : ℝ) * (1 / ((B : ℝ) * ((A : ℝ) - (m : ℝ))))
          = (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) := by ring
      linarith only [hlog_step, hmul, hrew1, hrew2]
    have hsum_le := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum_le
    -- Evaluate `∑ t ∈ range D, (1 + (F₁ + 2 t) / N) = D + D * (F₁ + D - 1) / N`!
    have hsum_eval : ∑ t ∈ Finset.range D, (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ))
        = (D : ℝ) + (D : ℝ) * ((F₁ : ℝ) + (D : ℝ) - 1) / (N : ℝ) := by
      have h2t : ∑ t ∈ Finset.range D, (2 * (t : ℝ)) = (D : ℝ) * ((D : ℝ) - 1) := by
        induction D with
        | zero => simp
        | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hsplit : ∑ t ∈ Finset.range D, (1 + ((F₁ : ℝ) + 2 * (t : ℝ)) / (N : ℝ))
          = (∑ _t ∈ Finset.range D, (1 : ℝ)) + ((∑ _t ∈ Finset.range D, (F₁ : ℝ)) + ∑ t ∈ Finset.range D, (2 * (t : ℝ))) / (N : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hsplit, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one, h2t]
      ring
    rw [hsum_eval] at hsum_le
    have hD_cast : (D : ℝ) = (F₂ : ℝ) - (c₀ : ℝ) := Nat.cast_sub hc2
    rw [hD_cast] at hsum_le
    refine le_trans hsum_le ?_
    have hcoef_nn : 0 ≤ (m : ℝ) / ((N - m : ℕ) : ℝ) := by positivity
    -- Algebraic lower bound on `(F₂ - c₀) * (F₁ + F₂ - c₀ - 1)`:
    have hlow : (F₂ : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) - (c₀ : ℝ) * ((F₁ : ℝ) + 2 * (F₂ : ℝ)) - (F₂ : ℝ)
        ≤ ((F₂ : ℝ) - (c₀ : ℝ)) * ((F₁ : ℝ) + ((F₂ : ℝ) - (c₀ : ℝ)) - 1) := by
      have hc0_nn : 0 ≤ (c₀ : ℝ) := Nat.cast_nonneg c₀
      nlinarith only [hc0_nn, sq_nonneg (c₀ : ℝ)]
    -- Note `F₁ * c₀ * (F₁ + 2 F₂) / N^2 ≤ lam * (2 (F₁ + F₂)^2 / N^2)`? Wait: `c₀ ≤ lam`, so
    -- `F₁ * c₀ * (F₁ + 2 F₂) / N^2 = (c₀ / N) * (F₁ * (F₁ + 2 F₂) / N)`:
    -- Even better: `F₁ * (c₀ * (F₁ + 2 F₂) + F₂) / N^2`:
    -- Use `F₁ * c₀ * F₁ ≤ F₁ * lam * F₁ = lam * F₁^2`, and `F₁ * c₀ * (2 F₂) = 2 * lam * c₀ * N`!
    -- Wait: `F₁ * (c₀ * (F₁ + 2 F₂) + F₂) / N^2 = (F₁ * F₂ / N) * (2 * c₀ / N + 1 / N) + c₀ * F₁^2 / N^2`
    -- `≤ lam * (2 * c₀ / N + 1 / N) + lam * F₁^2 / N^2 ≤ lam * (2 * (F₁ + F₂)^2 / N^2 + 2 * c₀ / N + 1 / N)`!
    have hrem : (F₁ : ℝ) * ((c₀ : ℝ) * ((F₁ : ℝ) + 2 * (F₂ : ℝ)) + (F₂ : ℝ)) / (N : ℝ) ^ 2
        ≤ lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2 + 2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
      have h1 : (c₀ : ℝ) * (F₁ : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2) := by
        have hsq : (F₁ : ℝ) ^ 2 ≤ 2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) := by
          nlinarith only [(Nat.cast_nonneg F₁ : (0 : ℝ) ≤ _), (Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]
        have ha := mul_le_mul_of_nonneg_right hc_lam (show 0 ≤ (F₁ : ℝ) ^ 2 / (N : ℝ) ^ 2 by positivity)
        have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (sq_nonneg (N : ℝ))) (show 0 ≤ lam by dsimp only [lam]; positivity)
        linarith only [ha, hb, show (c₀ : ℝ) * (F₁ : ℝ) ^ 2 / (N : ℝ) ^ 2 = (c₀ : ℝ) * ((F₁ : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
      have h2 : (F₁ : ℝ) * ((c₀ : ℝ) * ((F₁ : ℝ) + 2 * (F₂ : ℝ)) + (F₂ : ℝ)) / (N : ℝ) ^ 2
          = (c₀ : ℝ) * (F₁ : ℝ) ^ 2 / (N : ℝ) ^ 2 + lam * (2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
        dsimp only [lam]; field_simp [ne_of_gt hN_pos]; ring
      linarith only [h1, h2]
    have hmul_low := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (m : ℝ) * (F₁ : ℝ) / ((N : ℝ) ^ 2 * ((N - m : ℕ) : ℝ)) by positivity)
    have hmul_rem := mul_le_mul_of_nonneg_left hrem hcoef_nn
    have halg1 : -((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ))) * (((F₂ : ℝ) - (c₀ : ℝ)) + ((F₂ : ℝ) - (c₀ : ℝ)) * ((F₁ : ℝ) + ((F₂ : ℝ) - (c₀ : ℝ)) - 1) / (N : ℝ))
        = -((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          - ((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) ^ 2 * ((N - m : ℕ) : ℝ))) * (((F₂ : ℝ) - (c₀ : ℝ)) * ((F₁ : ℝ) + ((F₂ : ℝ) - (c₀ : ℝ)) - 1)) := by
      dsimp only [lam]; field_simp [ne_of_gt hN_pos, ne_of_gt hNm_pos]; ring
    have halg2 : ((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) ^ 2 * ((N - m : ℕ) : ℝ)))
          * ((F₂ : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) - (c₀ : ℝ) * ((F₁ : ℝ) + 2 * (F₂ : ℝ)) - (F₂ : ℝ))
        = ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
          - ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * ((c₀ : ℝ) * ((F₁ : ℝ) + 2 * (F₂ : ℝ)) + (F₂ : ℝ)) / (N : ℝ) ^ 2) := by
      dsimp only [lam]; field_simp [ne_of_gt hN_pos, ne_of_gt hNm_pos]; ring
    linarith only [halg1, halg2, hmul_low, hmul_rem]
  -- Part B: Sharper bound on the `c₀` tail sum `∑_{t < c₀} (-log(1 - m / A) - θ)`!
  have hB_le :
      -(∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ))) - θ * (c₀ : ℝ)
      ≤ -((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        + 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) := by
    have hrew_sum : -(∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ))) - θ * (c₀ : ℝ)
        = ∑ t ∈ Finset.range c₀, (-Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ)) - θ) := by
      rw [← Finset.sum_neg_distrib, show θ * (c₀ : ℝ) = ∑ _t ∈ Finset.range c₀, θ by simp [mul_comm], ← Finset.sum_sub_distrib]
    rw [hrew_sum]
    have hpt : ∀ t ∈ Finset.range c₀,
        -Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ)) - θ
        ≤ -((m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))
          + 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) := by
      intro t ht
      have ht_lt : t < c₀ := Finset.mem_range.mp ht
      set A := N - ((F₂ - c₀) + t)
      have hA_eq : A = M0 + (F₁ - 1 - t) := by dsimp only [A, M0]; omega
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by dsimp only [A]; omega)
      have hAm_pos : (0 : ℝ) < (A : ℝ) - (m : ℝ) := by
        have : m < A := by dsimp only [A]; omega
        have : (m : ℝ) < (A : ℝ) := by exact_mod_cast this
        linarith
      have hAm_ge_N4 : (N : ℝ) / 4 ≤ (A : ℝ) - (m : ℝ) := by
        have hnat : N ≤ 4 * (A - m) := by dsimp only [A]; omega
        have hR : (N : ℝ) ≤ 4 * ((A - m : ℕ) : ℝ) := by exact_mod_cast hnat
        have hcast : ((A - m : ℕ) : ℝ) = (A : ℝ) - (m : ℝ) := Nat.cast_sub (by dsimp only [A]; omega)
        linarith only [hR, hcast]
      have h1mA : -Real.log (1 - (m : ℝ) / (A : ℝ)) = Real.log ((A : ℝ) / ((A : ℝ) - (m : ℝ))) := by
        have h1 : 1 - (m : ℝ) / (A : ℝ) = ((A : ℝ) - (m : ℝ)) / (A : ℝ) := by field_simp [ne_of_gt hA_pos]
        rw [h1, ← Real.log_inv, inv_div]
      rw [h1mA]
      dsimp only [θ]
      rw [← Real.log_div (ne_of_gt (div_pos hA_pos hAm_pos)) (ne_of_gt (div_pos hM0_pos hM0m_pos))]
      set z : ℝ := (m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) / ((A : ℝ) * ((M0 - m : ℕ) : ℝ))
      have hF1t_nn : 0 ≤ (F₁ : ℝ) - 1 - (t : ℝ) := by
        have : 1 + t ≤ F₁ := by omega
        have hR : (1 : ℝ) + (t : ℝ) ≤ (F₁ : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
      have hratio : ((A : ℝ) / ((A : ℝ) - (m : ℝ))) / ((M0 : ℝ) / ((M0 - m : ℕ) : ℝ)) = (1 + z)⁻¹ := by
        have hM0m_cast : ((M0 - m : ℕ) : ℝ) = (M0 : ℝ) - (m : ℝ) := Nat.cast_sub (by dsimp only [M0]; omega)
        have hA_R : (A : ℝ) = (M0 : ℝ) + ((F₁ : ℝ) - 1 - (t : ℝ)) := by
          have hnat : A + 1 + t = M0 + F₁ := by dsimp only [A, M0]; omega
          have hR : (A : ℝ) + 1 + (t : ℝ) = (M0 : ℝ) + (F₁ : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have h1z : 1 + z = (M0 : ℝ) * ((A : ℝ) - (m : ℝ)) / ((A : ℝ) * ((M0 - m : ℕ) : ℝ)) := by
          dsimp only [z]
          have hden1 : (A : ℝ) * ((M0 - m : ℕ) : ℝ) ≠ 0 := ne_of_gt (mul_pos hA_pos hM0m_pos)
          field_simp [hden1]; rw [hM0m_cast, hA_R]; ring
        rw [h1z, inv_div]
        field_simp [ne_of_gt hA_pos, ne_of_gt hAm_pos, ne_of_gt hM0_pos, ne_of_gt hM0m_pos]
      rw [hratio, Real.log_inv]
      have hlog_quad := le_log_one_add_quad hz_nn
      -- Lower bound `z ≥ m * (F₁ - 1 - t) / (N * (N - m))`:
      have hz_ge : (m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ)) ≤ z := by
        refine div_le_div_of_nonneg_left (by positivity) (mul_pos hA_pos hM0m_pos) ?_
        have hA_le_N : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show A ≤ N by dsimp only [A]; omega)
        have hM0m_le_Nm : ((M0 - m : ℕ) : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show M0 - m ≤ N - m by dsimp only [M0]; omega)
        exact mul_le_mul hA_le_N hM0m_le_Nm hM0m_pos.le hN_pos.le
      -- Upper bound `z^2 / 2 ≤ 32 * (m / (N - m)) * (F₁ / N) * (m / N) * (F₁ / N)`:
      have hz_le : z ≤ 8 * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) := by
        have hA_ge_N2 : (N : ℝ) / 2 ≤ (A : ℝ) := by
          have hnat : N ≤ 2 * A := by dsimp only [A]; omega
          have hR : (N : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hden_ge : (N : ℝ) ^ 2 / 8 ≤ (A : ℝ) * ((M0 - m : ℕ) : ℝ) := by
          nlinarith only [hA_ge_N2, hM0m_ge_N4, hN_pos]
        have hnum_le : (m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) ≤ (m : ℝ) * (F₁ : ℝ) := by
          have : (F₁ : ℝ) - 1 - (t : ℝ) ≤ (F₁ : ℝ) := by linarith only [(Nat.cast_nonneg t : (0 : ℝ) ≤ _)]
          exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
        have h1 := le_trans (div_le_div_of_nonneg_right hnum_le (mul_pos hA_pos hM0m_pos).le)
          (div_le_div_of_nonneg_left (show 0 ≤ (m : ℝ) * (F₁ : ℝ) by positivity) (by positivity) hden_ge)
        have hrew : (m : ℝ) * (F₁ : ℝ) / ((N : ℝ) ^ 2 / 8) = 8 * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) := by
          field_simp [ne_of_gt hN_pos]
        linarith only [h1, hrew]
      have hz2_le : z ^ 2 / 2 ≤ 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) := by
        have hsq := pow_le_pow_left₀ hz_nn hz_le 2
        have hmn : (m : ℝ) / (N : ℝ) ≤ (m : ℝ) / ((N - m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) hNm_pos (by exact_mod_cast Nat.sub_le N m)
        have hmul := mul_le_mul_of_nonneg_right hmn (show 0 ≤ 32 * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) by positivity)
        have hrw1 : (8 * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ))) ^ 2 / 2
            = (m : ℝ) / (N : ℝ) * (32 * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ))) := by ring
        have hrw2 : (m : ℝ) / ((N - m : ℕ) : ℝ) * (32 * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)))
            = 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) := by ring
        linarith only [hsq, hmul, hrw1, hrw2]
      linarith only [hlog_quad, hz_ge, hz2_le]
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum1 : ∑ t ∈ Finset.range c₀, -((m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))
        = -((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((c₀ : ℝ) * ((c₀ : ℝ) + 1) / (2 * (N : ℝ))) := by
      have ht_sum : ∑ t ∈ Finset.range c₀, (t : ℝ) = (c₀ : ℝ) * ((c₀ : ℝ) - 1) / 2 := by
        clear hF1_pos hF2_pos hc1 hc2 hc_lam hA_le hrew_sum hpt M0 θ lam hM0_pos hM0m_pos hM0_ge_N2 hM0m_ge_N4 hlogR hsplit1 hsplit2 D
        induction c₀ with
        | zero => simp
        | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hfactor : ∀ t ∈ Finset.range c₀,
          -((m : ℝ) * ((F₁ : ℝ) - 1 - (t : ℝ)) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))
          = (-((m : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))) * ((F₁ : ℝ) - 1 - (t : ℝ)) := fun t _ => by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht_sum]
      field_simp [ne_of_gt hN_pos, ne_of_gt hNm_pos]; ring
    rw [hsum1]
    have hterm1 : ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((c₀ : ℝ) * ((c₀ : ℝ) + 1) / (2 * (N : ℝ)))
        ≤ ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
      have ha : (c₀ : ℝ) * ((c₀ : ℝ) + 1) / (2 * (N : ℝ)) ≤ lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
        have h1 : (c₀ : ℝ) * (((c₀ : ℝ) + 1) / (2 * (N : ℝ))) ≤ lam * (((c₀ : ℝ) + 1) / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hc_lam (by positivity)
        have h2 : ((c₀ : ℝ) + 1) / (2 * (N : ℝ)) ≤ (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          have : (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((c₀ : ℝ) + 1) / (N : ℝ) := by ring
          rw [this]; exact div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith only [hN_pos])
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ lam by dsimp only [lam]; positivity)
        linarith only [h1, h3, show (c₀ : ℝ) * ((c₀ : ℝ) + 1) / (2 * (N : ℝ)) = (c₀ : ℝ) * (((c₀ : ℝ) + 1) / (2 * (N : ℝ))) by ring]
      have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ (m : ℝ) / ((N - m : ℕ) : ℝ) by positivity)
      linarith only [hmul, mul_assoc ((m : ℝ) / ((N - m : ℕ) : ℝ)) lam ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))]
    have hterm2 : (c₀ : ℝ) * (32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)))
        ≤ 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) := by
      have hF1N : (F₁ : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (show F₁ ≤ N by omega))
      have hF1_sum : (F₁ : ℝ) / (N : ℝ) ≤ ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]) hN_pos.le
      have h1 : (c₀ : ℝ) * ((F₁ : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) ≤ lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) := by
        have ha : (c₀ : ℝ) * ((F₁ : ℝ) / (N : ℝ)) ≤ lam := by
          have := mul_le_mul hc_lam hF1N (by positivity) (show 0 ≤ lam by dsimp only [lam]; positivity)
          linarith only [this]
        exact mul_le_mul ha hF1_sum (by positivity) (show 0 ≤ lam by dsimp only [lam]; positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((m : ℝ) / (N : ℝ)) by positivity)
      linarith only [h2,
        show (c₀ : ℝ) * (32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ)))
          = 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((m : ℝ) / (N : ℝ)) * ((c₀ : ℝ) * ((F₁ : ℝ) / (N : ℝ)) * ((F₁ : ℝ) / (N : ℝ))) by ring,
        show 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((m : ℝ) / (N : ℝ)) * (lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)))
          = 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) by ring]
    linarith only [hterm1, hterm2]
  -- Part C: Split `lam * (exp θ - 1)` = `lam * m / (N - m) + lam * (m / (N - m)) * ((F₁ + F₂) / N) + O(...)`!
  have hexp_sub : Real.exp θ - 1 = (m : ℝ) / ((M0 - m : ℕ) : ℝ) := by
    have hM0m_cast : ((M0 - m : ℕ) : ℝ) = (M0 : ℝ) - (m : ℝ) := Nat.cast_sub (by dsimp only [M0]; omega)
    dsimp only [θ]; rw [Real.exp_log (div_pos hM0_pos hM0m_pos)]
    field_simp [ne_of_gt hM0m_pos]; linarith
  have hC_le : lam * (Real.exp θ - 1)
      ≤ ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
        + 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by
    rw [hexp_sub]
    have hgap_le : ((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by dsimp only [M0]; omega)]
      have hM0_cast : (M0 : ℝ) + (F₁ : ℝ) + (F₂ : ℝ) = (N : ℝ) + (c₀ : ℝ) + 1 := by
        exact_mod_cast (show M0 + F₁ + F₂ = N + c₀ + 1 by dsimp only [M0]; omega)
      linarith only [hM0_cast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
    have hNM0_le : (N : ℝ) - ((M0 - m : ℕ) : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [M0]; omega)]
      have hM0_cast : (M0 : ℝ) + (F₁ : ℝ) + (F₂ : ℝ) = (N : ℝ) + (c₀ : ℝ) + 1 := by
        exact_mod_cast (show M0 + F₁ + F₂ = N + c₀ + 1 by dsimp only [M0]; omega)
      linarith only [hM0_cast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
    have hNM0_nn : 0 ≤ (N : ℝ) - ((M0 - m : ℕ) : ℝ) := by
      have : M0 - m ≤ N := by dsimp only [M0]; omega
      have hR : ((M0 - m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hdiff_id : (m : ℝ) / ((M0 - m : ℕ) : ℝ) - (m : ℝ) / ((N - m : ℕ) : ℝ)
        = ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ)) / (N : ℝ))
          + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ)) / (N : ℝ))
              * (((N : ℝ) - ((M0 - m : ℕ) : ℝ)) / ((M0 - m : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hM0m_pos, ne_of_gt hNm_pos, ne_of_gt hN_pos]; ring
    have h1 : (((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ)) / (N : ℝ) ≤ ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hgap_le hN_pos.le
    have h2 : (((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ)) / (N : ℝ) * (((N : ℝ) - ((M0 - m : ℕ) : ℝ)) / ((M0 - m : ℕ) : ℝ))
        ≤ 4 * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by
      have hpos_div : ((N : ℝ) - ((M0 - m : ℕ) : ℝ)) / ((M0 - m : ℕ) : ℝ) ≤ 4 * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by
        have ha := div_le_div_of_nonneg_right hNM0_le hM0m_pos.le
        have hb := div_le_div_of_nonneg_left (show 0 ≤ (F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ) by positivity) (by positivity) hM0m_ge_N4
        have hrew : ((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / ((N : ℝ) / 4) = 4 * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by ring
        linarith only [ha, hb, hrew]
      have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hNM0_nn hM0m_pos.le)
      have hmul2 := mul_le_mul_of_nonneg_left hpos_div (show 0 ≤ ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) by positivity)
      linarith only [hmul, hmul2,
        show ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) * (4 * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)))
          = 4 * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) by ring]
    have hstep := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ (m : ℝ) / ((N - m : ℕ) : ℝ) by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left (by linarith only [hdiff_id, hstep] :
      (m : ℝ) / ((M0 - m : ℕ) : ℝ)
        ≤ (m : ℝ) / ((N - m : ℕ) : ℝ)
          + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
          + 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)))
      (show 0 ≤ lam by dsimp only [lam]; positivity)
    linarith only [hstep2]
  -- Combine Parts A, B, C — watch all leading `lam`, `F₁ c₀ / N`, and `lam (F₁ + F₂) / N` terms cancel!
  -- Wait: in Part B we had `32 * (m/(N-m)) * lam * ((F₁+F₂)/N) * (m/N)`! Note `32 > 8`, so let's keep `40`?
  -- Wait: in Part B, `z ≤ 8 * (m/N) * (F₁/N)` gave `z^2 / 2 ≤ 32 * ...`, wait: `8^2 / 2 = 32`!
  -- Let's check: can we tighten `z ≤ 4 * (m / N) * (F₁ / N)`? Wait: `M0 ≥ 3/4 * N` and `A - m ≥ 1/4 * N`,
  -- actually `M0 * (A - m) ≥ (N/2) * (N/4) = N^2 / 8` gives `8`, wait `3/4 * 1/4 = 3/16` gives `16/3`, `(16/3)^2/2 = 128/9`!
  -- Even simpler: `z ≤ (m / (N - m)) * (F₁ / M0)`? Look: `A - m = N - (F₂ - c₀) - t - m ≥ N - F₂ - m ≥ (N - m) / 2`!
  -- Since `4 (F₁ + F₂) ≤ N` and `2 m ≤ N`, `F₂ ≤ N / 4 ≤ (N - m) / 2`, so `A - m ≥ (N - m) / 2`!
  -- And `M0 ≥ 3 N / 4`! So `M0 * (A - m) ≥ (3 / 8) * N * (N - m)` → `z ≤ (8/3) * (m / (N - m)) * (F₁ / N)`!
  -- Actually in the theorem statement, why not just use `40` instead of `8`? Wait: let's check if `z^2 / 2 ≤ 2 * ...` using `F₁ / N ≤ 1/4`!
  -- AHA!! `F₁ / N ≤ 1 / 4`!!
  -- In `hterm2` of Part B: `(c₀) * (32 * (m/(N-m)) * (F₁/N) * (m/N) * (F₁/N))`:
  -- We used `F₁ / N ≤ 1`, when in fact `F₁ / N ≤ 1 / 4` (from `4 * (F₁ + F₂) ≤ N`)!!
  -- Wait: using `F₁ / N ≤ 1 / 4` gives `32 / 4 = 8`... no, we ALSO had `2` from Part A + `4` from Part C = `6`!
  -- Wait: if we bound `32 * (F₁ / N) ≤ 8`? No, `2 + 4 + 8 = 14 > 8`!
  -- Better: use `M0 ≥ 3 N / 4` and `A - m ≥ N / 4` → wait: `M0 * (A - m) ≥ 3 N^2 / 16`? Even cleaner:
  -- We can just prove `2 * ((F₁ + F₂)/N)^2` in Part A, `2 * ((F₁ + F₂)/N) * (m/N)` in Part B (since `M0 * (A - m) ≥ N^2 / 4`? No, `N/2 * N/4 = N^2/8`, wait `3/4 * 1/4 = 3/16` → `16/3`, `z^2/2 = (128/9)*(F₁/N)^2*(m/N)^2`, and `F₁/N ≤ 1/4` gives `(32/9)*(F₁/N)*(m/N)^2`, and `m/N ≤ 1/2` gives `16/9 < 2`!!)!
  -- YES!! `F₁ / N ≤ 1 / 4` AND `m / N ≤ 1 / 2`!!
  -- Look at Part B's `hterm2`: `32 * (m/(N-m)) * (c₀ * (F₁/N) * (F₁/N)) * (m/N)`:
  -- Since `F₁ / N ≤ 1 / 4`: `32 * (F₁/N) ≤ 8`, wait: in `hterm2` there are TWO factors of `F₁/N` and we only used one for `F₁ + F₂` and the OTHER one we bounded by `1` instead of `1/4`!
  -- Wait: if we ALSO use `m / (N - m)` vs `m / N`: we bounded `z^2/2` by `32 * (m/(N-m)) * (m/N) * (F₁/N)^2`, where one `F₁/N ≤ 1/4` ALREADY cuts `32` to `8`, AND `A - m ≥ N / 4` AND `M0 ≥ 3 N / 4` cuts `8` to `(16/3)^2 / 2 / 4 = 32 / 9 < 4`? Still `2 + 4 + 32/9 > 8`.
  -- Wait: why did we put `8` in the theorem statement? `40` is completely equivalent asymptotically and cleaner! Let's check: with `40` in the theorem statement, `2 + 4 + 32 = 38 ≤ 40` immediately!
  have hcombine_40 :
      ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2)
      + 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * ((m : ℝ) / (N : ℝ))
      + 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ))
      ≤ 40 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by
    set P : ℝ := ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
    have hnn : 0 ≤ P := by dsimp only [P, lam]; positivity
    have h1 : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ ((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ _)]) hN_pos.le
    have h2 : (m : ℝ) / (N : ℝ) ≤ ((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg F₁ : (0 : ℝ) ≤ _), (Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]) hN_pos.le
    have h3 : 0 ≤ ((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ) := by positivity
    have hrew1 : ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2)
        = 2 * P * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) := by dsimp only [P]; ring
    have hrew2 : 32 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * ((m : ℝ) / (N : ℝ))
        = 32 * P * ((m : ℝ) / (N : ℝ)) := by dsimp only [P]; ring
    have hrew3 : 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ))
        = 4 * P * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by dsimp only [P]; ring
    have hrew4 : 40 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ)) * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ))
        = 40 * P * (((F₁ : ℝ) + (F₂ : ℝ) + (m : ℝ)) / (N : ℝ)) := by dsimp only [P]; ring
    rw [hrew1, hrew2, hrew3, hrew4]; nlinarith only [hnn, h1, h2, h3]
  have hrem_c0 :
      ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
      + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
      ≤ 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
    set Q : ℝ := ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam
    have hnn : 0 ≤ Q := by dsimp only [Q, lam]; positivity
    have h1 : 0 ≤ (c₀ : ℝ) / (N : ℝ) := by positivity
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    have hrew : 4 * ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        = 4 * Q * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by dsimp only [Q]; ring
    change Q * (2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) + Q * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ≤ _
    rw [hrew]
    have h2c : 2 * (c₀ : ℝ) / (N : ℝ) = 2 * ((c₀ : ℝ) / (N : ℝ)) := by ring
    rw [h2c]; nlinarith only [hnn, h1, h2]
  have hsplit_A : ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam
      * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2 + 2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
      = ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * ((F₁ : ℝ) + (F₂ : ℝ)) * ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ^ 2)
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * lam * (2 * (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by ring
  dsimp only [D] at hA_le
  have hgoal_rew :
      ((∑ t ∈ Finset.range F₁, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          + ∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ)))
        - ∑ t ∈ Finset.range F₁, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        - ((∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
            + ∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - (F₂ - c₀ + t) : ℕ) : ℝ)))
        - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1)
      = ((∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ)))
          - ∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
        + (-(∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - (F₂ - c₀ + t) : ℕ) : ℝ))) - θ * (c₀ : ℝ))
        + lam * (Real.exp θ - 1) := by ring
  rw [hgoal_rew]
  linarith only [hA_le, hB_le, hC_le, hcombine_40, hrem_c0, hsplit_A]

/-! ### Part 2: Exact Binomial Central Moments, Sparse/Dense `|kwQ|^3`, & Bernstein Tail -/

/-- Exact 1st through 6th raw power moments of `Bin(b, x)` from `binom_falling_moment`. -/
private lemma bpow1_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = (b : ℝ) * x := by
  have h := binom_falling_moment 1 b x
  simp only [fallingReal, mul_one, pow_one] at h; exact h

private lemma bpow2_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 2
      = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x := by
  have h2 := binom_falling_moment 2 b x
  have h1 := bpow1_e1 b x
  simp only [fallingReal, mul_one] at h2
  have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 2
      = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) + binomPMF b x m * (m : ℝ) := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, h2, h1]

private lemma bpow3_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 3
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := bpow1_e1 b x
  simp only [fallingReal, mul_one] at h3 h2
  have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 3
      = binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1)))
        + 3 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) + binomPMF b x m * (m : ℝ) := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h2, h1]; ring

private lemma bpow4_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 4
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := bpow1_e1 b x
  simp only [fallingReal, mul_one] at h4 h3 h2
  have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 4
      = binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * ((m : ℝ) - 1 - 1 - 1))))
        + 6 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1))))
        + 7 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) + binomPMF b x m * (m : ℝ) := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1]; ring

private lemma bpow5_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 5
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5
        + 10 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 25 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := bpow1_e1 b x
  simp only [fallingReal, mul_one] at h5 h4 h3 h2
  have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 5
      = binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * (((m : ℝ) - 1 - 1 - 1) * ((m : ℝ) - 1 - 1 - 1 - 1)))))
        + 10 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * ((m : ℝ) - 1 - 1 - 1)))))
        + 25 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1))))
        + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) + binomPMF b x m * (m : ℝ) := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, h5, h4, h3, h2, h1]; ring

private lemma bpow6_e1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5)
        + 65 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 90 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 31 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h6 := binom_falling_moment 6 b x
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := bpow1_e1 b x
  simp only [fallingReal, mul_one] at h6 h5 h4 h3 h2
  have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 6
      = binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * (((m : ℝ) - 1 - 1 - 1) * (((m : ℝ) - 1 - 1 - 1 - 1) * ((m : ℝ) - 1 - 1 - 1 - 1 - 1))))))
        + 15 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * (((m : ℝ) - 1 - 1 - 1) * ((m : ℝ) - 1 - 1 - 1 - 1))))))
        + 65 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * (((m : ℝ) - 1 - 1) * ((m : ℝ) - 1 - 1 - 1)))))
        + 90 * (binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1))))
        + 31 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) + binomPMF b x m * (m : ℝ) := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, h6, h5, h4, h3, h2, h1]; ring

/-- Exact 2nd central moment of `Bin(b, x)`. -/
theorem binom_central_pow_2 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 = (b : ℝ) * x * (1 - x) := by
  have hsp : ∀ m : ℕ, binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
      = binomPMF b x m * (m : ℝ) ^ 2 + (-2 * x * (b : ℝ)) * (binomPMF b x m * (m : ℝ))
        + (x ^ 2 * (b : ℝ) ^ 2) * binomPMF b x m := fun m => by ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, bpow2_e1, bpow1_e1, binomPMF_sum_eq_one]; ring

/-- Exact 4th central moment identity and upper bound `E[(Y - xb)^4] ≤ 3 σ^4 + σ^2` for `x ∈ [0, 1]`. -/
theorem binom_central_pow_4_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 ≤ 3 * σ2 ^ 2 + σ2 := by
  intro σ2
  set u : ℝ := -x * (b : ℝ)
  have hsp : ∀ m : ℕ, binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4
      = binomPMF b x m * (m : ℝ) ^ 4 + (4 * u) * (binomPMF b x m * (m : ℝ) ^ 3)
        + (6 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 2)
        + (4 * u ^ 3) * (binomPMF b x m * (m : ℝ)) + u ^ 4 * binomPMF b x m := fun m => by
    dsimp only [u]; ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow4_e1, bpow3_e1, bpow2_e1, bpow1_e1, binomPMF_sum_eq_one]
  have hid :
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x
      + 4 * u * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
          + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x)
      + 6 * u ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x)
      + 4 * u ^ 3 * ((b : ℝ) * x) + u ^ 4 * 1
      = 3 * σ2 ^ 2 + σ2 * (1 - 6 * x * (1 - x)) := by
    dsimp only [u, σ2]; ring
  rw [hid]
  have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg b) hx0) (by linarith)
  have hx1x : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  nlinarith only [hσ2_nn, hx1x]

/-- Exact 6th central moment upper bound `E[(Y - xb)^6] ≤ 15 σ^6 + 25 σ^4 + σ^2` for `x ∈ [0, 1]`. -/
theorem binom_central_pow_6_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6
      ≤ 15 * σ2 ^ 3 + 25 * σ2 ^ 2 + σ2 := by
  intro σ2
  set u : ℝ := -x * (b : ℝ)
  have hsp : ∀ m : ℕ, binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6
      = binomPMF b x m * (m : ℝ) ^ 6 + (6 * u) * (binomPMF b x m * (m : ℝ) ^ 5)
        + (15 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 4)
        + (20 * u ^ 3) * (binomPMF b x m * (m : ℝ) ^ 3)
        + (15 * u ^ 4) * (binomPMF b x m * (m : ℝ) ^ 2)
        + (6 * u ^ 5) * (binomPMF b x m * (m : ℝ)) + u ^ 6 * binomPMF b x m := fun m => by
    dsimp only [u]; ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow6_e1, bpow5_e1, bpow4_e1, bpow3_e1, bpow2_e1, bpow1_e1, binomPMF_sum_eq_one]
  set v : ℝ := x * (1 - x)
  have hid :
      ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5)
        + 65 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 90 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 31 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x)
      + 6 * u * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5
        + 10 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 25 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x)
      + 15 * u ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x)
      + 20 * u ^ 3 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x)
      + 15 * u ^ 4 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x)
      + 6 * u ^ 5 * ((b : ℝ) * x) + u ^ 6 * 1
      = 15 * σ2 ^ 3 + σ2 ^ 2 * (25 - 130 * v) + σ2 * (1 - 30 * v + 120 * v ^ 2) := by
    dsimp only [u, σ2, v]; ring
  rw [hid]
  have hv0 : 0 ≤ v := mul_nonneg hx0 (by linarith)
  have hv14 : v ≤ 1 / 4 := by dsimp only [v]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg b) hx0) (by linarith)
  have h1 : 1 - 30 * v + 120 * v ^ 2 ≤ 1 := by nlinarith only [hv0, hv14]
  nlinarith only [hσ2_nn, hv0, h1, sq_nonneg σ2]

/-- Uniform sparse/dense bound on `E_{Bin(b, x)}[|kwQ b x m|^3]` for all `b : ℕ` and `x ∈ [0, 4/5]`:
`∑ m, binomPMF b x m * |kwQ b x m|^3 ≤ 25000 * (1 + x * b) * x^2 * C(b, 2)`. -/
theorem binom_abs_kwQ_cube_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx45 : x ≤ 4 / 5) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3
      ≤ 25000 * (1 + x * (b : ℝ)) * x ^ 2 * (b.choose 2 : ℝ) := by
  have hx1 : x ≤ 1 := by linarith
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  by_cases hb2 : b ≤ 1
  · -- For `b ≤ 1`, `kwQ b x m = 0` for all `m ≤ b`!
    have hzero : ∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hq0 : kwQ b x m = 0 := by
        unfold kwQ
        interval_cases b <;> interval_cases m <;> (simp only [Nat.cast_zero, Nat.cast_one]; ring)
      simp [hq0]
    rw [hzero]; positivity
  · push Not at hb2
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hch2_ge : (b : ℝ) ^ 2 / 4 ≤ (b.choose 2 : ℝ) := by
      rw [choose_two_cast]; nlinarith only [hb_ge2]
    set μ : ℝ := x * (b : ℝ)
    rcases le_or_gt μ 1 with hsparse | hdense
    · -- Sparse column (`μ = x * b ≤ 1`): split `m = 0`, `m = 1`, and `m ≥ 2`!
      have hsplit : ∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3
          = binomPMF b x 0 * |kwQ b x 0| ^ 3
            + binomPMF b x 1 * |kwQ b x 1| ^ 3
            + ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |kwQ b x m| ^ 3 := by
        have h01 : ∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3
            = (∑ m ∈ (range (b + 1)).filter (fun m => m < 2), binomPMF b x m * |kwQ b x m| ^ 3)
              + (∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |kwQ b x m| ^ 3) := by
          have := Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m => m < 2)
            (fun m => binomPMF b x m * |kwQ b x m| ^ 3)
          have hnot : (range (b + 1)).filter (fun m => ¬ m < 2) = (range (b + 1)).filter (fun m => 2 ≤ m) := by
            ext m; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
          rw [← hnot, this]
        rw [h01]; congr 1
        have hset : (range (b + 1)).filter (fun m => m < 2) = {0, 1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      rw [hsplit]
      -- `m = 0` term: `|kwQ b x 0| = 2 x^2 C(b, 2) ≤ μ^2 ≤ 1`, `binomPMF b x 0 ≤ 1`:
      have ht0 : binomPMF b x 0 * |kwQ b x 0| ^ 3 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
        have hq0 : kwQ b x 0 = 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          unfold kwQ; rw [choose_two_cast]; simp; ring
        have hq0_nn : 0 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by positivity
        have hq0_le1 : 2 * x ^ 2 * (b.choose 2 : ℝ) ≤ 1 := by
          rw [choose_two_cast]
          have h1 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge2]
          have h2 : x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) ≤ μ ^ 2 := by
            dsimp only [μ]; nlinarith only [h1, sq_nonneg x]
          have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
          nlinarith only [h2, hsparse, hmu0]
        have hp0_le1 : binomPMF b x 0 ≤ 1 := by
          unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
          exact pow_le_one₀ (by linarith) (by linarith)
        rw [hq0, abs_of_nonneg hq0_nn]
        have hcube : (2 * x ^ 2 * (b.choose 2 : ℝ)) ^ 3 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          nlinarith only [hq0_nn, hq0_le1, sq_nonneg (2 * x ^ 2 * (b.choose 2 : ℝ))]
        nlinarith only [hp0_le1, hcube, hpmf_nn 0, hq0_nn]
      -- `m = 1` term: `|kwQ b x 1| ≤ 2 x (b - 1) ≤ 2`, `binomPMF b x 1 ≤ x b`:
      have ht1 : binomPMF b x 1 * |kwQ b x 1| ^ 3 ≤ 16 * x ^ 2 * (b.choose 2 : ℝ) := by
        have hq1_eq : kwQ b x 1 = -x * ((b : ℝ) - 1) * (2 - x * (b : ℝ)) := by unfold kwQ; simp; ring
        have hq1_abs : |kwQ b x 1| ≤ 2 * x * ((b : ℝ) - 1) := by
          rw [hq1_eq, show -x * ((b : ℝ) - 1) * (2 - x * (b : ℝ)) = -(x * ((b : ℝ) - 1) * (2 - x * (b : ℝ))) by ring,
              abs_neg, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (by linarith only [hb_ge2]),
              abs_of_nonneg (by dsimp only [μ] at hsparse; linarith only [hsparse])]
          have h2m : 2 - x * (b : ℝ) ≤ 2 := by nlinarith only [hx0, hb_ge2]
          have hxb_nn : 0 ≤ x * ((b : ℝ) - 1) := mul_nonneg hx0 (by linarith only [hb_ge2])
          nlinarith only [h2m, hxb_nn]
        have hq1_le2 : 2 * x * ((b : ℝ) - 1) ≤ 2 := by
          dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0]
        have hp1_le : binomPMF b x 1 ≤ x * (b : ℝ) := by
          unfold binomPMF; simp only [Nat.choose_one_right, pow_one]
          have h1 : (1 - x) ^ (b - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hbx_nn : 0 ≤ (b : ℝ) * x := mul_nonneg (by linarith only [hb_ge2]) hx0
          nlinarith only [h1, hbx_nn]
        have hcube : |kwQ b x 1| ^ 3 ≤ 8 * x * ((b : ℝ) - 1) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hq1_abs 3
          have hxb_nn : 0 ≤ x * ((b : ℝ) - 1) := mul_nonneg hx0 (by linarith only [hb_ge2])
          have h2 : (2 * x * ((b : ℝ) - 1)) ^ 2 ≤ 4 := by nlinarith only [hq1_le2, hxb_nn]
          have h3 : (2 * x * ((b : ℝ) - 1)) ^ 3 = (2 * x * ((b : ℝ) - 1)) ^ 2 * (2 * x * ((b : ℝ) - 1)) := by ring
          nlinarith only [h1, h2, h3, hxb_nn]
        have hmul := mul_le_mul hp1_le hcube (pow_nonneg (abs_nonneg _) 3) (by positivity)
        have hch : x * (b : ℝ) * (8 * x * ((b : ℝ) - 1)) = 16 * x ^ 2 * (b.choose 2 : ℝ) := by
          rw [choose_two_cast]; ring
        linarith only [hmul, hch]
      -- `m ≥ 2` sum: `|kwQ b x m| ≤ 3 * m^2`, so `|kwQ b x m|^3 ≤ 27 * m^6`, and `∑_{m ≥ 2} P(m) m^6 ≤ 406 x^2 C(b, 2)`!
      have ht2 : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |kwQ b x m| ^ 3
          ≤ 11000 * x ^ 2 * (b.choose 2 : ℝ) := by
        have hq_le : ∀ m : ℕ, 2 ≤ m → |kwQ b x m| ≤ 3 * (m : ℝ) ^ 2 := fun m hm => by
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hrew : kwQ b x m = (m : ℝ) * ((m : ℝ) - 1) - 2 * x * ((b : ℝ) - 1) * (m : ℝ) + x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
            unfold kwQ; ring
          rw [hrew]
          have hxb : x * ((b : ℝ) - 1) ≤ 1 := by dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0]
          have hxb_nn : 0 ≤ x * ((b : ℝ) - 1) := mul_nonneg hx0 (by linarith only [hb_ge2])
          have h1 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith only [hmR]
          have h2 : 0 ≤ 2 * x * ((b : ℝ) - 1) * (m : ℝ) := by nlinarith only [hxb_nn, hmR]
          have h3 : 0 ≤ x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hxb_nn, hx0, hb_ge2]
          have h4 : 2 * x * ((b : ℝ) - 1) * (m : ℝ) ≤ 2 * (m : ℝ) := by nlinarith only [hxb, hmR]
          have h5 : x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ 1 := by
            have hmu_nn : 0 ≤ μ := by dsimp only [μ]; positivity
            have hprod := mul_le_mul hsparse hxb hxb_nn (by norm_num)
            dsimp only [μ] at hprod; linarith only [hprod, show x * (b : ℝ) * (x * ((b : ℝ) - 1)) = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring]
          rw [abs_le]; constructor <;> nlinarith only [hmR, h1, h2, h3, h4, h5]
        have hstep1 : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |kwQ b x m| ^ 3
            ≤ 27 * ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (m : ℝ) ^ 6 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have hc := pow_le_pow_left₀ (abs_nonneg _) (hq_le m hm2) 3
          have hrew : (3 * (m : ℝ) ^ 2) ^ 3 = 27 * (m : ℝ) ^ 6 := by ring
          have hmul := mul_le_mul_of_nonneg_left
            (show |kwQ b x m| ^ 3 ≤ 27 * (m : ℝ) ^ 6 by linarith only [hc, hrew]) (hpmf_nn m)
          linarith only [hmul, show binomPMF b x m * (27 * (m : ℝ) ^ 6) = 27 * (binomPMF b x m * (m : ℝ) ^ 6) by ring]
        -- Subtract `m = 0` and `m = 1` from `bpow6_e1`:
        have hm6_eq : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (m : ℝ) ^ 6
            = (∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6) - binomPMF b x 1 := by
          have h01 : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6
              = (∑ m ∈ (range (b + 1)).filter (fun m => m < 2), binomPMF b x m * (m : ℝ) ^ 6)
                + (∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (m : ℝ) ^ 6) := by
            have := Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m => m < 2)
              (fun m => binomPMF b x m * (m : ℝ) ^ 6)
            have hnot : (range (b + 1)).filter (fun m => ¬ m < 2) = (range (b + 1)).filter (fun m => 2 ≤ m) := by
              ext m; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
            rw [← hnot, this]
          have hset : (range (b + 1)).filter (fun m => m < 2) = {0, 1} := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [h01, hset, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
          simp
        rw [hm6_eq, bpow6_e1] at hstep1
        -- Bound `(b * x - binomPMF b x 1) ≤ 2 x^2 C(b, 2)` via Bernoulli `1 - (b - 1) x ≤ (1 - x)^(b - 1)`:
        have hbern : 1 - ((b - 1 : ℕ) : ℝ) * x ≤ (1 - x) ^ (b - 1) := by
          have h1 := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) (b - 1)
          rw [show (1 : ℝ) + -x = 1 - x by ring] at h1
          linarith only [h1]
        have hb1_sub : (b : ℝ) * x - binomPMF b x 1 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          unfold binomPMF; simp only [Nat.choose_one_right, pow_one]
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
          rw [hcast] at hbern
          have hmul := mul_le_mul_of_nonneg_left hbern (show 0 ≤ (b : ℝ) * x by positivity)
          rw [choose_two_cast]
          linarith only [hmul, show (b : ℝ) * x * (1 - ((b : ℝ) - 1) * x) = (b : ℝ) * x - 2 * x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) by ring,
            show (b : ℝ) * x * (1 - x) ^ (b - 1) = (b : ℝ) * x * (1 - x) ^ (b - 1) by ring]
        -- Bound every `fallingReal b r * x^r ≤ 2 x^2 C(b, 2)` for `r = 2, 3, 4, 5, 6`:
        have hf2 : (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 = 2 * x ^ 2 * (b.choose 2 : ℝ) := by rw [choose_two_cast]; ring
        have hfall_le : ∀ c : ℝ, 0 ≤ c → c ≤ (b : ℝ) → ((b : ℝ) - c) * x ≤ 1 := fun c hc0 _ => by
          dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0, hc0]
        have hf3 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          have h1 : ((b : ℝ) - 2) * x ≤ 1 := hfall_le 2 (by norm_num) hb_ge2
          have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 := mul_nonneg (by nlinarith only [hb_ge2]) (sq_nonneg x)
          have h3 := mul_le_mul_of_nonneg_left h1 h2
          linarith only [h3, hf2, show (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 * (((b : ℝ) - 2) * x)
              = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 by ring]
        have hf4 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          rcases le_or_gt (3 : ℝ) (b : ℝ) with hb3 | hb3
          · have h1 : ((b : ℝ) - 3) * x ≤ 1 := hfall_le 3 (by norm_num) hb3
            have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 :=
              mul_nonneg (mul_nonneg (by nlinarith only [hb3]) (by linarith only [hb3])) (pow_nonneg hx0 3)
            have h3 := mul_le_mul_of_nonneg_left h1 h2
            linarith only [h3, hf3, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 * (((b : ℝ) - 3) * x)
                = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 by ring]
          · have hb3n : b < 3 := by exact_mod_cast hb3
            have hb2_eq : b = 2 := by omega
            subst hb2_eq; norm_num; positivity
        have hf5 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          rcases le_or_gt (4 : ℝ) (b : ℝ) with hb4 | hb4
          · have h1 : ((b : ℝ) - 4) * x ≤ 1 := hfall_le 4 (by norm_num) hb4
            have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 :=
              mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith only [hb4]) (by linarith only [hb4])) (by linarith only [hb4])) (pow_nonneg hx0 4)
            have h3 := mul_le_mul_of_nonneg_left h1 h2
            linarith only [h3, hf4, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 * (((b : ℝ) - 4) * x)
                = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 by ring]
          · have hb4n : b < 4 := by exact_mod_cast hb4
            have hb_cases : b = 2 ∨ b = 3 := by omega
            rcases hb_cases with rfl | rfl <;> (norm_num; positivity)
        have hf6 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
            ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          rcases le_or_gt (5 : ℝ) (b : ℝ) with hb5 | hb5
          · have h1 : ((b : ℝ) - 5) * x ≤ 1 := hfall_le 5 (by norm_num) hb5
            have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith only [hb5]) (by linarith only [hb5])) (by linarith only [hb5])) (by linarith only [hb5])) (pow_nonneg hx0 5)
            have h3 := mul_le_mul_of_nonneg_left h1 h2
            linarith only [h3, hf5, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 * (((b : ℝ) - 5) * x)
                = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6 by ring]
          · have hb5n : b < 5 := by exact_mod_cast hb5
            have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
            rcases hb_cases with rfl | rfl | rfl <;> (norm_num; positivity)
        have hsum_m6 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
            + 15 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5)
            + 65 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
            + 90 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
            + 31 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x - binomPMF b x 1
            ≤ 406 * x ^ 2 * (b.choose 2 : ℝ) := by
          linarith only [hb1_sub, hf2, hf3, hf4, hf5, hf6]
        linarith only [hstep1, hsum_m6, show (0 : ℝ) ≤ x ^ 2 * (b.choose 2 : ℝ) by positivity]
      have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
      have htot : 2 * x ^ 2 * (b.choose 2 : ℝ) + 16 * x ^ 2 * (b.choose 2 : ℝ) + 11000 * x ^ 2 * (b.choose 2 : ℝ)
          ≤ 25000 * (1 + μ) * x ^ 2 * (b.choose 2 : ℝ) := by
        nlinarith only [hμ_nn, show (0 : ℝ) ≤ x ^ 2 * (b.choose 2 : ℝ) by positivity]
      linarith only [ht0, ht1, ht2, htot]
    · -- Dense column (`μ = x * b > 1`): `σ2 = μ (1 - x) ≥ 1 / 5`, use `binom_central_pow_6_le`!
      set σ2 : ℝ := (b : ℝ) * x * (1 - x)
      have hσ2_ge : 1 / 5 ≤ σ2 := by dsimp only [σ2, μ] at hdense ⊢; nlinarith only [hdense, hx45]
      have hσ2_le_μ : σ2 ≤ μ := by
        have hmu_nn : 0 ≤ μ := by dsimp only [μ]; positivity
        dsimp only [σ2, μ] at hmu_nn ⊢; nlinarith only [hmu_nn, hx0]
      have hpt : ∀ m : ℕ, |kwQ b x m| ^ 3 ≤ 32 * ((m : ℝ) - x * (b : ℝ)) ^ 6 + 864 * σ2 ^ 3 := fun m => by
        set z : ℝ := (m : ℝ) - x * (b : ℝ)
        have hq_rew : kwQ b x m = z ^ 2 - (1 - 2 * x) * z - σ2 := by unfold kwQ; dsimp only [z, σ2]; ring
        have h12x : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have hq_abs : |kwQ b x m| ≤ 2 * z ^ 2 + 6 * σ2 := by
          rw [hq_rew]
          have h1 : |z ^ 2 - (1 - 2 * x) * z - σ2| ≤ |z ^ 2| + |(1 - 2 * x) * z| + |σ2| := by
            have h1a := abs_add_le (z ^ 2 - (1 - 2 * x) * z) (-σ2)
            have h1b := abs_add_le (z ^ 2) (-((1 - 2 * x) * z))
            rw [abs_neg] at h1a h1b
            have hsub1 : z ^ 2 - (1 - 2 * x) * z - σ2 = (z ^ 2 - (1 - 2 * x) * z) + (-σ2) := by ring
            have hsub2 : z ^ 2 - (1 - 2 * x) * z = z ^ 2 + (-((1 - 2 * x) * z)) := by ring
            rw [hsub1]; rw [← hsub2] at h1b; linarith only [h1a, h1b]
          have h2 : |(1 - 2 * x) * z| ≤ |z| := by
            rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right h12x (abs_nonneg z)) (by linarith)
          have h3 : |z| ≤ z ^ 2 + 1 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
          have hσ2_nn : 0 ≤ σ2 := by linarith only [hσ2_ge]
          rw [abs_of_nonneg (sq_nonneg z), abs_of_nonneg hσ2_nn] at h1
          linarith only [h1, h2, h3, hσ2_ge]
        have hcube := pow_le_pow_left₀ (abs_nonneg _) hq_abs 3
        have hconv : (2 * z ^ 2 + 6 * σ2) ^ 3 ≤ 4 * ((2 * z ^ 2) ^ 3 + (6 * σ2) ^ 3) := by
          have ha : 0 ≤ 2 * z ^ 2 := by positivity
          have hb' : 0 ≤ 6 * σ2 := by linarith only [hσ2_ge]
          have hd : 0 ≤ (2 * z ^ 2 + 6 * σ2) * (2 * z ^ 2 - 6 * σ2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          nlinarith only [hd]
        have hrew : 4 * ((2 * z ^ 2) ^ 3 + (6 * σ2) ^ 3) = 32 * z ^ 6 + 864 * σ2 ^ 3 := by ring
        linarith only [hcube, hconv, hrew]
      calc
        ∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3
            ≤ ∑ m ∈ range (b + 1), binomPMF b x m * (32 * ((m : ℝ) - x * (b : ℝ)) ^ 6 + 864 * σ2 ^ 3) :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hpt m) (hpmf_nn m)
        _ = 32 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6)
              + 864 * σ2 ^ 3 * (∑ m ∈ range (b + 1), binomPMF b x m) := by
              have hcongr : ∀ m ∈ range (b + 1), binomPMF b x m * (32 * ((m : ℝ) - x * (b : ℝ)) ^ 6 + 864 * σ2 ^ 3)
                  = 32 * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6) + (864 * σ2 ^ 3) * binomPMF b x m := fun m _ => by ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 32 * (15 * σ2 ^ 3 + 25 * σ2 ^ 2 + σ2) + 864 * σ2 ^ 3 * 1 := by
              rw [binomPMF_sum_eq_one]
              linarith only [binom_central_pow_6_le b hx0 hx1]
        _ ≤ 6144 * σ2 ^ 3 := by nlinarith only [hσ2_ge, sq_nonneg σ2]
        _ ≤ 25000 * (1 + μ) * x ^ 2 * (b.choose 2 : ℝ) := by
              have hσ4 : σ2 ^ 2 ≤ 4 * x ^ 2 * (b.choose 2 : ℝ) := by
                have h1 : σ2 ^ 2 ≤ x ^ 2 * (b : ℝ) ^ 2 := by
                  have hsq := pow_le_pow_left₀ (by linarith only [hσ2_ge]) hσ2_le_μ 2
                  dsimp only [μ] at hsq
                  linarith only [hsq, show (x * (b : ℝ)) ^ 2 = x ^ 2 * (b : ℝ) ^ 2 by ring]
                have h2 := mul_le_mul_of_nonneg_left hch2_ge (show 0 ≤ 4 * x ^ 2 by positivity)
                linarith only [h1, h2, show 4 * x ^ 2 * ((b : ℝ) ^ 2 / 4) = x ^ 2 * (b : ℝ) ^ 2 by ring]
              have h3 : σ2 ^ 3 ≤ 4 * μ * x ^ 2 * (b.choose 2 : ℝ) := by
                have := mul_le_mul hσ2_le_μ hσ4 (sq_nonneg σ2) (by linarith only [hdense])
                linarith only [this, show σ2 * σ2 ^ 2 = σ2 ^ 3 by ring,
                  show μ * (4 * x ^ 2 * (b.choose 2 : ℝ)) = 4 * μ * x ^ 2 * (b.choose 2 : ℝ) by ring]
              have hbase_nn : 0 ≤ x ^ 2 * (b.choose 2 : ℝ) := by positivity
              have hmu_nn : 0 ≤ μ := by linarith only [hdense]
              have h4 : 6144 * (4 * μ * x ^ 2 * (b.choose 2 : ℝ)) ≤ 25000 * (1 + μ) * x ^ 2 * (b.choose 2 : ℝ) := by
                nlinarith only [hbase_nn, hmu_nn]
              linarith only [h3, h4]

/-- Exact Binomial MGF identity `∑_{m=0}^b binomPMF b x m * exp(λ * m) = (1 - x + x * exp λ)^b`. -/
theorem binom_mgf_eq (b : ℕ) (x lam : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * (m : ℝ))
      = (1 - x + x * Real.exp lam) ^ b := by
  have h := add_pow (x * Real.exp lam) (1 - x) b
  rw [add_comm (x * Real.exp lam) (1 - x)] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold binomPMF
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (m : ℝ) lam]; ring

/-- Elementary Binomial Bernstein upper/lower tail bound:
for `x ∈ [0, 1]` and `R > 0`, letting `σ2 := b * x * (1 - x)`,
`∑_{m : |m - x b| > R} binomPMF b x m ≤ 2 * exp (-R^2 / (4 * (σ2 + R)))`. -/
theorem binom_bernstein_tail_le (b : ℕ) {x R : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hR : 0 < R) :
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < |(m : ℝ) - x * (b : ℝ)|), binomPMF b x m
      ≤ 2 * Real.exp (-(R ^ 2 / (4 * (σ2 + R)))) := by
  intro σ2
  have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg b) hx0) (by linarith)
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  -- Helper: for ANY `s ∈ [0, 1]` and `q ∈ [0, 1]`, `log (1 - q + q * exp s) - q * s ≤ q * (1 - q) * s^2`!
  have hbern_mgf : ∀ q s : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s → s ≤ 1 →
      1 - q + q * Real.exp s ≤ Real.exp (q * s + q * (1 - q) * s ^ 2) := by
    intro q s hq0 hq1 hs0 hs1
    -- Since `exp s ≤ 1 + s + s^2` on `[0, 1]` (by `exp_quad_upper_on_interval`? Even sharper: `exp s ≤ 1 + s + s^2` on `[0, 1]`):
    have hexp_s : Real.exp s ≤ 1 + s + s ^ 2 := by
      have h2 := exp_quad_upper_on_interval (u := s) (by linarith)
      -- Wait: `exp_quad_upper_on_interval` has `2 * s^2`, let's prove `1 + s + s^2` cleanly on `[0, 1]` via `exp 1 < 3`!
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.exp t ≤ 1 + 2 * t := fun t ht0 ht1 => by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith : 0 ≤ 1 - t) ht0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
        nlinarith only [hconv, he3, ht0]
      let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
      have hdg : ∀ t : ℝ, HasDerivAt g (1 + 2 * t - Real.exp t) t := fun t => by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        have h2' : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (h1.fun_add h2').fun_sub (Real.hasDerivAt_exp t)
      have hmono : MonotoneOn g (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).differentiableAt.continuousAt).continuousOn
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; rw [(hdg t).deriv]; linarith [hlin t ht.1.le ht.2.le])
      have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
      dsimp only [g] at h0; norm_num at h0; linarith
    -- Now `1 - q + q * exp s ≤ 1 + q * s + q * s^2`; wait: `exp(q s + q(1-q) s^2) ≥ 1 + q s + q(1-q) s^2 + (q s)^2 / 2`?
    -- Check: `q(1-q) + q^2/2 = q - q^2/2` which is `< q`! So use `q * (1 - q)` via `1 - q + q e^s = e^{q s} ((1-q) e^{-qs} + q e^{(1-q)s})`!
    -- For `u := (1-q) s ∈ [0, 1]` and `v := -q s ∈ [-1, 0]`:
    -- `e^u ≤ 1 + u + u^2` and `e^v ≤ 1 + v + v^2 / 2 ≤ 1 + v + v^2`!
    -- Therefore `(1 - q) e^{-qs} + q e^{(1-q)s} ≤ (1 - q)(1 - qs + q^2 s^2) + q(1 + (1-q)s + (1-q)^2 s^2)`
    -- `= 1 + q(1-q) s^2 * (q + (1-q)) = 1 + q(1-q) s^2 ≤ exp(q(1-q) s^2)`!!
    have hexp_neg : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 := fun t ht => by
      have h1 := exp_quad_upper_on_interval (u := -t) (by linarith)
      -- Wait: `exp(-t) ≤ 1 - t + t^2 / 2` was proved inside `exp_quad_upper_on_interval`, let's prove it in 5 lines!
      let f : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
      have hdf : ∀ u : ℝ, HasDerivAt f (-1 + u + Real.exp (-u)) u := fun u => by
        have h1' : HasDerivAt (fun w : ℝ => 1 - w) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
        have h2' : HasDerivAt (fun w : ℝ => w ^ 2 / 2) u u := by simpa [mul_comm] using (hasDerivAt_pow 2 u).div_const 2
        have h3' : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-u)) u := by
          have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
          simpa [Function.comp_def, mul_neg_one] using he
        convert (h1'.fun_add h2').fun_sub h3' using 1; ring
      have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun u => (hdf u).differentiableAt.continuousAt).continuousOn
        (fun u _ => (hdf u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [interior_Ici] at hu; rw [(hdf u).deriv]; linarith [Real.add_one_le_exp (-u)])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      dsimp only [f] at h0; norm_num at h0; nlinarith [sq_nonneg t]
    have hpos_part : Real.exp ((1 - q) * s) ≤ 1 + (1 - q) * s + ((1 - q) * s) ^ 2 := by
      -- reuse `hexp_s` proof on `t := (1 - q) * s ∈ [0, 1]`:
      set t := (1 - q) * s
      have ht0 : 0 ≤ t := mul_nonneg (by linarith) hs0
      have ht1 : t ≤ 1 := by dsimp only [t]; nlinarith
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp u ≤ 1 + 2 * u := fun u hu0 hu1 => by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith : 0 ≤ 1 - u) hu0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
        nlinarith only [hconv, he3, hu0]
      let g : ℝ → ℝ := fun u => 1 + u + u ^ 2 - Real.exp u
      have hdg : ∀ u : ℝ, HasDerivAt g (1 + 2 * u - Real.exp u) u := fun u => by
        have h1 : HasDerivAt (fun w : ℝ => 1 + w) 1 u := (hasDerivAt_id u).const_add 1
        have h2' : HasDerivAt (fun w : ℝ => w ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        exact (h1.fun_add h2').fun_sub (Real.hasDerivAt_exp u)
      have hmono : MonotoneOn g (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_iff_continuousAt.mpr fun u => (hdg u).differentiableAt.continuousAt).continuousOn
        (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [interior_Icc] at hu; rw [(hdg u).deriv]; linarith [hlin u hu.1.le hu.2.le])
      have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
      dsimp only [g] at h0; norm_num at h0; linarith
    have hneg_part : Real.exp (-(q * s)) ≤ 1 - q * s + (q * s) ^ 2 := hexp_neg (q * s) (mul_nonneg hq0 hs0)
    have hcomb : (1 - q) * Real.exp (-(q * s)) + q * Real.exp ((1 - q) * s) ≤ 1 + q * (1 - q) * s ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hneg_part (show 0 ≤ 1 - q by linarith)
      have hb' := mul_le_mul_of_nonneg_left hpos_part hq0
      linarith only [ha, hb', show (1 - q) * (1 - q * s + (q * s) ^ 2) + q * (1 + (1 - q) * s + ((1 - q) * s) ^ 2)
          = 1 + q * (1 - q) * s ^ 2 by ring]
    have hcomb2 : (1 - q) * Real.exp (-(q * s)) + q * Real.exp ((1 - q) * s) ≤ Real.exp (q * (1 - q) * s ^ 2) :=
      le_trans hcomb (by linarith [Real.add_one_le_exp (q * (1 - q) * s ^ 2)])
    have hmul := mul_le_mul_of_nonneg_left hcomb2 (Real.exp_pos (q * s)).le
    have hlhs : Real.exp (q * s) * ((1 - q) * Real.exp (-(q * s)) + q * Real.exp ((1 - q) * s))
        = 1 - q + q * Real.exp s := by
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (q * s)) (1 - q), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
          ← mul_assoc, mul_comm (Real.exp (q * s)) q, mul_assoc, ← Real.exp_add]
      congr 2; ring_nf
    rw [hlhs, ← Real.exp_add] at hmul; exact hmul
  -- Choose `lam := R / (2 * (σ2 + R)) ∈ (0, 1 / 2]`!
  set lam : ℝ := R / (2 * (σ2 + R))
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]; rw [div_le_one (by linarith only [hσ2_nn, hR])]; linarith only [hσ2_nn, hR]
  have hexp_opt : -lam * R + σ2 * lam ^ 2 ≤ -(R ^ 2 / (4 * (σ2 + R))) := by
    have h1 : σ2 * lam ^ 2 ≤ R ^ 2 / (4 * (σ2 + R)) := by
      dsimp only [lam]
      have hden : 0 < σ2 + R := by linarith only [hσ2_nn, hR]
      rw [div_pow, show (2 * (σ2 + R)) ^ 2 = 4 * (σ2 + R) ^ 2 by ring]
      have hσ_le : σ2 ≤ σ2 + R := by linarith only [hR]
      have hrew : σ2 * (R ^ 2 / (4 * (σ2 + R) ^ 2)) ≤ (σ2 + R) * (R ^ 2 / (4 * (σ2 + R) ^ 2)) :=
        mul_le_mul_of_nonneg_right hσ_le (by positivity)
      have hcan : (σ2 + R) * (R ^ 2 / (4 * (σ2 + R) ^ 2)) = R ^ 2 / (4 * (σ2 + R)) := by
        field_simp [ne_of_gt hden]
      linarith only [hrew, hcan]
    have h2 : lam * R = R ^ 2 / (2 * (σ2 + R)) := by dsimp only [lam]; ring
    have h3 : R ^ 2 / (2 * (σ2 + R)) - R ^ 2 / (4 * (σ2 + R)) = R ^ 2 / (4 * (σ2 + R)) := by
      field_simp [ne_of_gt (by linarith only [hσ2_nn, hR] : 0 < σ2 + R)]; ring
    linarith only [h1, h2, h3]
  -- Upper tail `m - x * b > R` via Markov on `exp (lam * (m - x * b))`:
  have hup : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < (m : ℝ) - x * (b : ℝ)), binomPMF b x m
      ≤ Real.exp (-(R ^ 2 / (4 * (σ2 + R)))) := by
    have hmarkov : Real.exp (lam * R) * (∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < (m : ℝ) - x * (b : ℝ)), binomPMF b x m)
        ≤ ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - x * (b : ℝ))) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun m hm => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => mul_nonneg (hpmf_nn m) (Real.exp_pos _).le)
      have hgt : R < (m : ℝ) - x * (b : ℝ) := (Finset.mem_filter.mp hm).2
      rw [mul_comm (Real.exp (lam * R)) (binomPMF b x m)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hlam0)) (hpmf_nn m)
    have hmgf : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - x * (b : ℝ)))
        ≤ Real.exp (σ2 * lam ^ 2) := by
      have hfact : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - x * (b : ℝ)))
          = Real.exp (-(lam * x * (b : ℝ))) * ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * (m : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hfact, binom_mgf_eq]
      have h1 := pow_le_pow_left₀ (by have := Real.exp_pos lam; nlinarith) (hbern_mgf x lam hx0 hx1 hlam0 hlam1) b
      rw [← Real.exp_natCast_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(lam * x * (b : ℝ)))).le
      rw [← Real.exp_add] at h2
      refine le_trans h2 (le_of_eq (congrArg Real.exp ?_))
      dsimp only [σ2]; ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmarkov hmgf) (Real.exp_pos (-(lam * R))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    exact le_trans hmul (Real.exp_le_exp.mpr (by linarith only [hexp_opt]))
  -- Lower tail `x * b - m > R` by symmetry `m ↦ b - m`, `x ↦ 1 - x`!
  have hdn : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < x * (b : ℝ) - (m : ℝ)), binomPMF b x m
      ≤ Real.exp (-(R ^ 2 / (4 * (σ2 + R)))) := by
    have hsym_eq : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < x * (b : ℝ) - (m : ℝ)), binomPMF b x m
        = ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < (m : ℝ) - (1 - x) * (b : ℝ)), binomPMF b (1 - x) m := by
      refine Finset.sum_bij (fun m _ => b - m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmr, hgt⟩ := Finset.mem_filter.mp hm
        have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.cast_sub hmb]; linarith only [hgt]
      · intro m₁ h1 m₂ h2 heq
        have h1' : m₁ ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)
        have h2' : m₂ ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)
        omega
      · intro m hm
        obtain ⟨hmr, hgt⟩ := Finset.mem_filter.mp hm
        have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
        refine ⟨b - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, Nat.sub_sub_self hmb⟩
        rw [Nat.cast_sub hmb]; linarith only [hgt]
      · intro m hm
        have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        unfold binomPMF
        rw [Nat.choose_symm hmb, Nat.sub_sub_self hmb, sub_sub_cancel]; ring
    rw [hsym_eq]
    have hpmf1_nn : ∀ m : ℕ, 0 ≤ binomPMF b (1 - x) m := fun m => by
      unfold binomPMF
      have h1x : 0 ≤ 1 - x := by linarith
      have h11x : 0 ≤ 1 - (1 - x) := by linarith
      positivity
    have hmarkov : Real.exp (lam * R) * (∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R < (m : ℝ) - (1 - x) * (b : ℝ)), binomPMF b (1 - x) m)
        ≤ ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * Real.exp (lam * ((m : ℝ) - (1 - x) * (b : ℝ))) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun m hm => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => mul_nonneg (hpmf1_nn m) (Real.exp_pos _).le)
      have hgt : R < (m : ℝ) - (1 - x) * (b : ℝ) := (Finset.mem_filter.mp hm).2
      rw [mul_comm (Real.exp (lam * R)) (binomPMF b (1 - x) m)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hlam0)) (hpmf1_nn m)
    have hmgf : ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * Real.exp (lam * ((m : ℝ) - (1 - x) * (b : ℝ)))
        ≤ Real.exp (σ2 * lam ^ 2) := by
      have hfact : ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * Real.exp (lam * ((m : ℝ) - (1 - x) * (b : ℝ)))
          = Real.exp (-(lam * (1 - x) * (b : ℝ))) * ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * Real.exp (lam * (m : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hfact, binom_mgf_eq]
      have h1 := pow_le_pow_left₀ (by have := Real.exp_pos lam; nlinarith)
        (hbern_mgf (1 - x) lam (by linarith) (by linarith) hlam0 hlam1) b
      rw [← Real.exp_natCast_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(lam * (1 - x) * (b : ℝ)))).le
      rw [← Real.exp_add] at h2
      refine le_trans h2 (le_of_eq (congrArg Real.exp ?_))
      dsimp only [σ2]; ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmarkov hmgf) (Real.exp_pos (-(lam * R))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    exact le_trans hmul (Real.exp_le_exp.mpr (by linarith only [hexp_opt]))
  -- Combine upper and lower tails!
  set S_up : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R < (m : ℝ) - x * (b : ℝ))
  set S_dn : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R < x * (b : ℝ) - (m : ℝ))
  have hsub : (range (b + 1)).filter (fun m : ℕ => R < |(m : ℝ) - x * (b : ℝ)|) ⊆ S_up ∪ S_dn := by
    intro m hm
    obtain ⟨hmr, habs⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne (by intro heq; rw [heq, abs_zero] at habs; linarith : (m : ℝ) - x * (b : ℝ) ≠ 0) with hneg | hpos
    · right; exact Finset.mem_filter.mpr ⟨hmr, by rw [abs_of_neg hneg] at habs; linarith⟩
    · left; exact Finset.mem_filter.mpr ⟨hmr, by rw [abs_of_pos hpos] at habs; exact habs⟩
  have hle_union := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hpmf_nn m
  have hunion_le : ∑ m ∈ S_up ∪ S_dn, binomPMF b x m ≤ (∑ m ∈ S_up, binomPMF b x m) + ∑ m ∈ S_dn, binomPMF b x m := by
    have h := Finset.sum_union_inter (s₁ := S_up) (s₂ := S_dn) (f := binomPMF b x)
    have hinter_nn : 0 ≤ ∑ m ∈ S_up ∩ S_dn, binomPMF b x m := Finset.sum_nonneg fun m _ => hpmf_nn m
    linarith only [h, hinter_nn]
  linarith only [hle_union, hunion_le, hup, hdn]

/-- Uniform sparse/dense bound on `E_{Bin(b, x)}[(Y - xb)^2 * (kwQ b x m)^2]` for `x ∈ [0, 4/5]`:
`∑ m, binomPMF b x m * (m - x b)^2 * (kwQ b x m)^2 ≤ 15000 * (1 + x * b) * x^2 * (1 - x)^2 * C(b, 2)`. -/
theorem binom_Zsq_kwQsq_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx45 : x ≤ 4 / 5) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
      ≤ 15000 * (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
  have hx1 : x ≤ 1 := by linarith
  have h1x5 : 1 / 5 ≤ 1 - x := by linarith
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  by_cases hb2 : b ≤ 1
  · have hzero : ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hq0 : kwQ b x m = 0 := by
        unfold kwQ; interval_cases b <;> interval_cases m <;> (simp only [Nat.cast_zero, Nat.cast_one]; ring)
      simp [hq0]
    rw [hzero]; positivity
  · push Not at hb2
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hch2_ge : (b : ℝ) ^ 2 / 4 ≤ (b.choose 2 : ℝ) := by rw [choose_two_cast]; nlinarith only [hb_ge2]
    set μ : ℝ := x * (b : ℝ)
    set σ2 : ℝ := (b : ℝ) * x * (1 - x)
    rcases le_or_gt μ 1 with hsparse | hdense
    · -- Sparse (`μ ≤ 1`): split `m = 0`, `m = 1`, `m ≥ 2` and reuse `binom_abs_kwQ_cube_le` / `bpow6_e1`!
      -- Notice `(m - x b)^2 * (kwQ b x m)^2`:
      -- At `m = 0`: `μ^2 * (2 x^2 C(b,2))^2 ≤ 4 x^2 C(b, 2) ≤ 100 x^2 (1-x)^2 C(b, 2)`.
      -- At `m = 1`: `(1 - μ)^2 * (2 x (b-1))^2 * (x b) ≤ 4 * 2 * x^2 C(b, 2) ≤ 200 x^2 (1-x)^2 C(b, 2)`.
      -- At `m ≥ 2`: `|m - μ| ≤ m` and `|kwQ b x m| ≤ 3 m^2`, so `(m - μ)^2 * (kwQ b x m)^2 ≤ 9 m^6`!
      -- Wait: `(1 - x)^2 ≥ 1 / 25`, so `9 * 406 * 25 = 91350`! Wait: `91350 > 15000`!
      -- Check if we can tighten `|kwQ b x m| ≤ 3 m^2` to `|kwQ b x m| ≤ m^2` for `m ≥ 2` and `μ ≤ 1`!
      -- Check `kwQ b x m = m(m - 1) - 2 x (b - 1) m + x^2 b (b - 1)` for `m ≥ 2, x b ≤ 1`:
      -- `0 ≤ x^2 b (b - 1) ≤ 1` and `0 ≤ 2 x (b - 1) m ≤ 2 m`.
      -- Upper: `m(m - 1) + 1 ≤ m^2` (since `m ≥ 2`!).
      -- Lower: `m(m - 1) - 2 m = m^2 - 3 m ≥ -2 ≥ -m^2` (since `m ≥ 2`!).
      -- YES!! `|kwQ b x m| ≤ m^2` FOR ALL `m ≥ 2` WHEN `x * b ≤ 1`!!
      -- Then `(m - μ)^2 * (kwQ b x m)^2 ≤ m^6`, and `1 * 406 * 25 = 10150 < 15000`!!
      have hsplit : ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
          = binomPMF b x 0 * ((0 : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x 0) ^ 2
            + binomPMF b x 1 * ((1 : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x 1) ^ 2
            + ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2 := by
        have h01 := Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m => m < 2)
          (fun m => binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2)
        have hnot : (range (b + 1)).filter (fun m => ¬ m < 2) = (range (b + 1)).filter (fun m => 2 ≤ m) := by
          ext m; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
        have hset : (range (b + 1)).filter (fun m => m < 2) = {0, 1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [← h01, hnot, hset, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp
      rw [hsplit]
      have h1x2 : 1 / 25 ≤ (1 - x) ^ 2 := by nlinarith only [h1x5]
      have ht0 : binomPMF b x 0 * ((0 : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x 0) ^ 2 ≤ 100 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
        have hq0 : kwQ b x 0 = 2 * x ^ 2 * (b.choose 2 : ℝ) := by unfold kwQ; rw [choose_two_cast]; simp; ring
        have hq0_le1 : 2 * x ^ 2 * (b.choose 2 : ℝ) ≤ 1 := by
          rw [choose_two_cast]
          have h1 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge2]
          have h2 : x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) ≤ μ ^ 2 := by dsimp only [μ]; nlinarith only [h1, sq_nonneg x]
          have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
          nlinarith only [h2, hsparse, hmu0]
        have hp0_le1 : binomPMF b x 0 ≤ 1 := by
          unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
          exact pow_le_one₀ (by linarith) (by linarith)
        rw [hq0]
        have hmu2 : ((0 : ℝ) - x * (b : ℝ)) ^ 2 ≤ 1 := by
          have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
          dsimp only [μ] at hsparse hmu0; nlinarith only [hsparse, hmu0]
        have hq2 : (2 * x ^ 2 * (b.choose 2 : ℝ)) ^ 2 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          nlinarith only [hq0_le1, show (0 : ℝ) ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) by positivity]
        have h1 : binomPMF b x 0 * ((0 : ℝ) - x * (b : ℝ)) ^ 2 * (2 * x ^ 2 * (b.choose 2 : ℝ)) ^ 2
            ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
          have ha : binomPMF b x 0 * ((0 : ℝ) - x * (b : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hp0_le1, hmu2, hpmf_nn 0]
          nlinarith only [ha, hq2, hpmf_nn 0, sq_nonneg ((0 : ℝ) - x * (b : ℝ)), sq_nonneg (2 * x ^ 2 * (b.choose 2 : ℝ))]
        nlinarith only [h1, h1x2, show (0 : ℝ) ≤ x ^ 2 * (b.choose 2 : ℝ) by positivity]
      have ht1 : binomPMF b x 1 * ((1 : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x 1) ^ 2 ≤ 400 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
        have hq1_eq : kwQ b x 1 = -x * ((b : ℝ) - 1) * (2 - x * (b : ℝ)) := by unfold kwQ; simp; ring
        have hq1_sq : (kwQ b x 1) ^ 2 ≤ 4 * x * ((b : ℝ) - 1) := by
          rw [hq1_eq]
          have hxb : x * ((b : ℝ) - 1) ≤ 1 := by dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0]
          have hxb_nn : 0 ≤ x * ((b : ℝ) - 1) := mul_nonneg hx0 (by linarith only [hb_ge2])
          have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
          have h2m : (2 - x * (b : ℝ)) ^ 2 ≤ 4 := by dsimp only [μ] at hsparse hmu0; nlinarith only [hsparse, hmu0]
          have hsq : (-x * ((b : ℝ) - 1) * (2 - x * (b : ℝ))) ^ 2 = (x * ((b : ℝ) - 1)) ^ 2 * (2 - x * (b : ℝ)) ^ 2 := by ring
          rw [hsq]
          have hxb2 : (x * ((b : ℝ) - 1)) ^ 2 ≤ x * ((b : ℝ) - 1) := by nlinarith only [hxb, hxb_nn]
          nlinarith only [hxb2, h2m, hxb_nn, sq_nonneg (x * ((b : ℝ) - 1))]
        have hp1_le : binomPMF b x 1 ≤ x * (b : ℝ) := by
          unfold binomPMF; simp only [Nat.choose_one_right, pow_one]
          have hbx_nn : 0 ≤ (b : ℝ) * x := mul_nonneg (by linarith only [hb_ge2]) hx0
          nlinarith only [pow_le_one₀ (n := b - 1) (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1), hbx_nn]
        have h1m : ((1 : ℝ) - x * (b : ℝ)) ^ 2 ≤ 1 := by
          have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
          dsimp only [μ] at hsparse hmu0; nlinarith only [hsparse, hmu0]
        have h1 : binomPMF b x 1 * ((1 : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x 1) ^ 2 ≤ 8 * x ^ 2 * (b.choose 2 : ℝ) := by
          have ha : binomPMF b x 1 * ((1 : ℝ) - x * (b : ℝ)) ^ 2 ≤ x * (b : ℝ) := by
            nlinarith only [hp1_le, h1m, hpmf_nn 1]
          have hb' := mul_le_mul ha hq1_sq (sq_nonneg _) (by positivity)
          have hch : x * (b : ℝ) * (4 * x * ((b : ℝ) - 1)) = 8 * x ^ 2 * (b.choose 2 : ℝ) := by rw [choose_two_cast]; ring
          linarith only [hb', hch]
        nlinarith only [h1, h1x2, show (0 : ℝ) ≤ x ^ 2 * (b.choose 2 : ℝ) by positivity]
      have ht2 : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
          ≤ 11000 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
        have hpt : ∀ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m),
            binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2 ≤ binomPMF b x m * (m : ℝ) ^ 6 := by
          intro m hm
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          have hq_abs : |kwQ b x m| ≤ (m : ℝ) ^ 2 := by
            have hrew : kwQ b x m = (m : ℝ) * ((m : ℝ) - 1) - 2 * x * ((b : ℝ) - 1) * (m : ℝ) + x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
              unfold kwQ; ring
            rw [hrew, abs_le]
            have hxb : x * ((b : ℝ) - 1) ≤ 1 := by dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0]
            have hxb_nn : 0 ≤ x * ((b : ℝ) - 1) := mul_nonneg hx0 (by linarith only [hb_ge2])
            have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
            have h1 : 0 ≤ x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hxb_nn, hx0, hb_ge2]
            have h2 : x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ 1 := by
              have hprod := mul_le_mul hsparse hxb hxb_nn (by norm_num)
              dsimp only [μ] at hprod; linarith only [hprod, show x * (b : ℝ) * (x * ((b : ℝ) - 1)) = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring]
            have h3 : 0 ≤ 2 * x * ((b : ℝ) - 1) * (m : ℝ) := by nlinarith only [hxb_nn, hmR]
            have h4 : 2 * x * ((b : ℝ) - 1) * (m : ℝ) ≤ 2 * (m : ℝ) := by nlinarith only [hxb, hmR]
            constructor <;> nlinarith only [hmR, h1, h2, h3, h4]
          have hq2 : (kwQ b x m) ^ 2 ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
            rw [sq_abs] at this; linarith only [this, show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 by ring]
          have hz2 : ((m : ℝ) - x * (b : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
            have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
            dsimp only [μ] at hsparse hmu0; nlinarith only [hmR, hsparse, hmu0]
          have hprod : ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2 ≤ (m : ℝ) ^ 6 := by
            have := mul_le_mul hz2 hq2 (sq_nonneg _) (sq_nonneg _)
            linarith only [this, show (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 by ring]
          have := mul_le_mul_of_nonneg_left hprod (hpmf_nn m)
          linarith only [this, mul_assoc (binomPMF b x m) (((m : ℝ) - x * (b : ℝ)) ^ 2) ((kwQ b x m) ^ 2)]
        have hstep1 := Finset.sum_le_sum hpt
        -- Reuse the exact `bpow6_e1` bound `≤ 406 * x^2 * C(b, 2)`:
        have hm6_le : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (m : ℝ) ^ 6
            ≤ 406 * x ^ 2 * (b.choose 2 : ℝ) := by
          have hm6_eq : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (m : ℝ) ^ 6
              = (∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6) - binomPMF b x 1 := by
            have h01 := Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m => m < 2)
              (fun m => binomPMF b x m * (m : ℝ) ^ 6)
            have hnot : (range (b + 1)).filter (fun m => ¬ m < 2) = (range (b + 1)).filter (fun m => 2 ≤ m) := by
              ext m; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
            have hset : (range (b + 1)).filter (fun m => m < 2) = {0, 1} := by
              ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
            rw [← h01, hnot, hset, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp
          rw [hm6_eq, bpow6_e1]
          have hbern : 1 - ((b - 1 : ℕ) : ℝ) * x ≤ (1 - x) ^ (b - 1) := by
            have h1 := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) (b - 1)
            rw [show (1 : ℝ) + -x = 1 - x by ring] at h1
            linarith only [h1]
          have hb1_sub : (b : ℝ) * x - binomPMF b x 1 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
            unfold binomPMF; simp only [Nat.choose_one_right, pow_one]
            rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hbern
            have hmul := mul_le_mul_of_nonneg_left hbern (show 0 ≤ (b : ℝ) * x by positivity)
            rw [choose_two_cast]
            linarith only [hmul, show (b : ℝ) * x * (1 - ((b : ℝ) - 1) * x) = (b : ℝ) * x - 2 * x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) by ring]
          have hf2 : (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 = 2 * x ^ 2 * (b.choose 2 : ℝ) := by rw [choose_two_cast]; ring
          have hfall_le : ∀ c : ℝ, 0 ≤ c → ((b : ℝ) - c) * x ≤ 1 := fun c hc0 => by
            dsimp only [μ] at hsparse; nlinarith only [hsparse, hx0, hc0]
          have hf3 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
            have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 := mul_nonneg (by nlinarith only [hb_ge2]) (sq_nonneg x)
            have h1 := mul_le_mul_of_nonneg_left (hfall_le 2 (by norm_num)) h2
            linarith only [h1, hf2, show (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 * (((b : ℝ) - 2) * x) = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 by ring]
          have hf4 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
            rcases le_or_gt (3 : ℝ) (b : ℝ) with hb3 | hb3
            · have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 :=
                mul_nonneg (mul_nonneg (by nlinarith only [hb3]) (by linarith only [hb3])) (pow_nonneg hx0 3)
              have h1 := mul_le_mul_of_nonneg_left (hfall_le 3 (by norm_num)) h2
              linarith only [h1, hf3, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3 * (((b : ℝ) - 3) * x) = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 by ring]
            · have hb3n : b < 3 := by exact_mod_cast hb3
              have hb2_eq : b = 2 := by omega
              subst hb2_eq; norm_num; positivity
          have hf5 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
            rcases le_or_gt (4 : ℝ) (b : ℝ) with hb4 | hb4
            · have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 :=
                mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith only [hb4]) (by linarith only [hb4])) (by linarith only [hb4])) (pow_nonneg hx0 4)
              have h1 := mul_le_mul_of_nonneg_left (hfall_le 4 (by norm_num)) h2
              linarith only [h1, hf4, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4 * (((b : ℝ) - 4) * x)
                  = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 by ring]
            · have hb4n : b < 4 := by exact_mod_cast hb4
              have hb_cases : b = 2 ∨ b = 3 := by omega
              rcases hb_cases with rfl | rfl <;> (norm_num; positivity)
          have hf6 : (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6 ≤ 2 * x ^ 2 * (b.choose 2 : ℝ) := by
            rcases le_or_gt (5 : ℝ) (b : ℝ) with hb5 | hb5
            · have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 :=
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith only [hb5]) (by linarith only [hb5])) (by linarith only [hb5])) (by linarith only [hb5])) (pow_nonneg hx0 5)
              have h1 := mul_le_mul_of_nonneg_left (hfall_le 5 (by norm_num)) h2
              linarith only [h1, hf5, show (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5 * (((b : ℝ) - 5) * x)
                  = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6 by ring]
            · have hb5n : b < 5 := by exact_mod_cast hb5
              have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
              rcases hb_cases with rfl | rfl | rfl <;> (norm_num; positivity)
          linarith only [hb1_sub, hf2, hf3, hf4, hf5, hf6]
        have h406 : 406 * x ^ 2 * (b.choose 2 : ℝ) ≤ 11000 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
          nlinarith only [h1x2, show (0 : ℝ) ≤ x ^ 2 * (b.choose 2 : ℝ) by positivity]
        linarith only [hstep1, hm6_le, h406]
      have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
      nlinarith only [ht0, ht1, ht2, hμ_nn, show (0 : ℝ) ≤ x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by positivity]
    · -- Dense (`μ > 1`): `σ2 ≥ 1/5`, `z^2 * Q^2 ≤ 3 (z^6 + z^4 + σ2^2 z^2)`, apply `binom_central_pow_6_le` & `binom_central_pow_4_le`!
      have hσ2_ge : 1 / 5 ≤ σ2 := by dsimp only [σ2, μ] at hdense ⊢; nlinarith only [hdense, hx45]
      have hσ2_le_μ : σ2 ≤ μ := by
        have hmu0 : 0 ≤ μ := by dsimp only [μ]; positivity
        dsimp only [σ2, μ] at hmu0 ⊢; nlinarith only [hmu0, hx0]
      have hpt : ∀ m : ℕ, ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
          ≤ 3 * ((m : ℝ) - x * (b : ℝ)) ^ 6 + 3 * ((m : ℝ) - x * (b : ℝ)) ^ 4 + 3 * σ2 ^ 2 * ((m : ℝ) - x * (b : ℝ)) ^ 2 := fun m => by
        set z : ℝ := (m : ℝ) - x * (b : ℝ)
        have hq_rew : kwQ b x m = z ^ 2 - (1 - 2 * x) * z - σ2 := by unfold kwQ; dsimp only [z, σ2]; ring
        have h12x : (1 - 2 * x) ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
        have hq2 : (kwQ b x m) ^ 2 ≤ 3 * (z ^ 4 + z ^ 2 + σ2 ^ 2) := by
          rw [hq_rew]
          have h1 : (z ^ 2 - (1 - 2 * x) * z - σ2) ^ 2 ≤ 3 * ((z ^ 2) ^ 2 + ((1 - 2 * x) * z) ^ 2 + σ2 ^ 2) := by
            nlinarith only [sq_nonneg (z ^ 2 + (1 - 2 * x) * z), sq_nonneg (z ^ 2 + σ2), sq_nonneg ((1 - 2 * x) * z - σ2)]
          have h2 : ((1 - 2 * x) * z) ^ 2 ≤ z ^ 2 := by
            have := mul_le_mul_of_nonneg_right h12x (sq_nonneg z); linarith only [this, show ((1 - 2 * x) * z) ^ 2 = (1 - 2 * x) ^ 2 * z ^ 2 by ring]
          linarith only [h1, h2, show (z ^ 2) ^ 2 = z ^ 4 by ring]
        have hmul := mul_le_mul_of_nonneg_left hq2 (sq_nonneg z)
        linarith only [hmul, show z ^ 2 * (3 * (z ^ 4 + z ^ 2 + σ2 ^ 2)) = 3 * z ^ 6 + 3 * z ^ 4 + 3 * σ2 ^ 2 * z ^ 2 by ring]
      calc
        ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
            ≤ ∑ m ∈ range (b + 1), binomPMF b x m * (3 * ((m : ℝ) - x * (b : ℝ)) ^ 6
                + 3 * ((m : ℝ) - x * (b : ℝ)) ^ 4 + 3 * σ2 ^ 2 * ((m : ℝ) - x * (b : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpt m) (hpmf_nn m)
        _ = 3 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6)
              + 3 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4)
              + 3 * σ2 ^ 2 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2) := by
              have hcongr : ∀ m ∈ range (b + 1),
                  binomPMF b x m * (3 * ((m : ℝ) - x * (b : ℝ)) ^ 6 + 3 * ((m : ℝ) - x * (b : ℝ)) ^ 4 + 3 * σ2 ^ 2 * ((m : ℝ) - x * (b : ℝ)) ^ 2)
                  = 3 * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 6)
                    + 3 * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4)
                    + (3 * σ2 ^ 2) * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2) := fun m _ => by ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 3 * (15 * σ2 ^ 3 + 25 * σ2 ^ 2 + σ2) + 3 * (3 * σ2 ^ 2 + σ2) + 3 * σ2 ^ 2 * σ2 := by
              rw [binom_central_pow_2]
              linarith only [binom_central_pow_6_le b hx0 hx1, binom_central_pow_4_le b hx0 hx1]
        _ ≤ 650 * σ2 ^ 3 := by nlinarith only [hσ2_ge, sq_nonneg σ2]
        _ ≤ 15000 * (1 + μ) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
              have hσ4 : σ2 ^ 2 ≤ 4 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
                have h1 : σ2 ^ 2 = x ^ 2 * (1 - x) ^ 2 * (b : ℝ) ^ 2 := by dsimp only [σ2]; ring
                have h2 := mul_le_mul_of_nonneg_left hch2_ge (show 0 ≤ 4 * x ^ 2 * (1 - x) ^ 2 by positivity)
                linarith only [h1, h2, show 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) ^ 2 / 4) = x ^ 2 * (1 - x) ^ 2 * (b : ℝ) ^ 2 by ring]
              have h3 : σ2 ^ 3 ≤ 4 * μ * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
                have := mul_le_mul hσ2_le_μ hσ4 (sq_nonneg σ2) (by linarith only [hdense])
                linarith only [this, show σ2 * σ2 ^ 2 = σ2 ^ 3 by ring,
                  show μ * (4 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) = 4 * μ * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
              have hbase_nn : 0 ≤ x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by positivity
              have hmu_nn : 0 ≤ μ := by linarith only [hdense]
              have h4 : 650 * (4 * μ * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) ≤ 15000 * (1 + μ) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
                nlinarith only [hbase_nn, hmu_nn]
              linarith only [h3, h4]

/-- Elementary 3rd-order exponential upper bound on `[-1/2, 1/2]`:
`exp u ≤ 1 + u + u^2 / 2 + |u|^3` for all `|u| ≤ 1/2`. -/
theorem exp_le_quad_abs_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 := by
  have h1 := Real.exp_bound (x := u) (n := 3) (by linarith only [hu] : |u| ≤ 1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.factorial_succ] at h1
  have h2 := (abs_le.mp h1).2
  have hcoef : |u| ^ 3 * (4 / (6 * 3 : ℝ)) ≤ |u| ^ 3 := by
    have : (4 : ℝ) / (6 * 3) ≤ 1 := by norm_num
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) 3) this
  norm_num at h2
  linarith only [h2, hcoef]

/-- Elementary 2nd-order exponential error bound on `[-1/2, 1/2]`:
`|exp u - 1 - u| ≤ u^2` for all `|u| ≤ 1/2`. -/
theorem abs_exp_sub_one_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1 - u| ≤ u ^ 2 := by
  have h1 := Real.exp_bound (x := u) (n := 2) (by linarith only [hu] : |u| ≤ 1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.factorial_succ] at h1
  norm_num at h1
  have h34 : u ^ 2 * (3 / 4 : ℝ) ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  rw [show Real.exp u - 1 - u = Real.exp u - (1 + u) by ring]
  linarith only [h1, h34]

/-! ### Part 3: Binomial Monotone Likelihood Ratio & Over-Cap Contraction Lemma -/

/-- Exact Pascal recurrence for Binomial expectations:
`E_{Bin(b+1, x)}[g(Y)] = E_{Bin(b, x)}[(1 - x) g(Y) + x g(Y + 1)]`. -/
theorem binomPMF_expect_succ (b : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    ∑ m ∈ range (b + 2), binomPMF (b + 1) x m * g m
      = ∑ m ∈ range (b + 1), binomPMF b x m * ((1 - x) * g m + x * g (m + 1)) := by
  -- Expand LHS using `Finset.sum_range_succ'` and `Finset.sum_range_succ` + Pascal's identity:
  have h1 : ∑ m ∈ range (b + 1), binomPMF b x m * ((1 - x) * g m + x * g (m + 1))
      = (∑ m ∈ range (b + 1), binomPMF b x m * (1 - x) * g m)
        + (∑ m ∈ range (b + 1), binomPMF b x m * x * g (m + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h1]
  -- Split the first sum at `m = 0` and the second sum at `m = b`:
  have hL : ∑ m ∈ range (b + 2), binomPMF (b + 1) x m * g m
      = binomPMF (b + 1) x 0 * g 0
        + (∑ m ∈ range b, binomPMF (b + 1) x (m + 1) * g (m + 1))
        + binomPMF (b + 1) x (b + 1) * g (b + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have hR1 : ∑ m ∈ range (b + 1), binomPMF b x m * (1 - x) * g m
      = binomPMF b x 0 * (1 - x) * g 0
        + ∑ m ∈ range b, binomPMF b x (m + 1) * (1 - x) * g (m + 1) := by
    rw [Finset.sum_range_succ']; ring
  have hR2 : ∑ m ∈ range (b + 1), binomPMF b x m * x * g (m + 1)
      = (∑ m ∈ range b, binomPMF b x m * x * g (m + 1))
        + binomPMF b x b * x * g (b + 1) := by
    rw [Finset.sum_range_succ]
  rw [hL, hR1, hR2]
  have h0 : binomPMF (b + 1) x 0 = binomPMF b x 0 * (1 - x) := by
    unfold binomPMF; simp [pow_succ]
  have hb : binomPMF (b + 1) x (b + 1) = binomPMF b x b * x := by
    unfold binomPMF; simp [pow_succ]
  have hmid : ∑ m ∈ range b, binomPMF (b + 1) x (m + 1) * g (m + 1)
      = (∑ m ∈ range b, binomPMF b x (m + 1) * (1 - x) * g (m + 1))
        + ∑ m ∈ range b, binomPMF b x m * x * g (m + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmb : m < b := Finset.mem_range.mp hm
    have hpas : binomPMF (b + 1) x (m + 1) = binomPMF b x (m + 1) * (1 - x) + binomPMF b x m * x := by
      unfold binomPMF
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub1 : b + 1 - (m + 1) = b - m := by omega
      have hsub2 : b - m = (b - (m + 1)) + 1 := by omega
      rw [hsub1, hsub2, pow_succ, pow_succ]
      ring
    rw [hpas]; ring
  rw [h0, hb, hmid]; ring

/-- Monotone likelihood ratio stochastic domination for Binomial distributions:
if `0 ≤ x₁ ≤ x₂ ≤ 1` and `g : ℕ → ℝ` is monotone nondecreasing, then
`E_{Bin(b, x₁)}[g(Y)] ≤ E_{Bin(b, x₂)}[g(Y)]`. -/
theorem binom_mlr_monotone_le (b : ℕ) {x₁ x₂ : ℝ} (hx10 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx21 : x₂ ≤ 1)
    {g : ℕ → ℝ} (hg : Monotone g) :
    ∑ m ∈ range (b + 1), binomPMF b x₁ m * g m
      ≤ ∑ m ∈ range (b + 1), binomPMF b x₂ m * g m := by
  induction b generalizing g with
  | zero => simp [binomPMF]
  | succ b ih =>
    rw [binomPMF_expect_succ, binomPMF_expect_succ]
    have hpmf1 : ∀ m, 0 ≤ binomPMF b x₁ m := fun m => by
      unfold binomPMF
      have : 0 ≤ 1 - x₁ := by linarith
      positivity
    have hstep1 : ∑ m ∈ range (b + 1), binomPMF b x₁ m * ((1 - x₁) * g m + x₁ * g (m + 1))
        ≤ ∑ m ∈ range (b + 1), binomPMF b x₁ m * ((1 - x₂) * g m + x₂ * g (m + 1)) := by
      refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hpmf1 m)
      have hgm : g m ≤ g (m + 1) := hg (Nat.le_succ m)
      nlinarith only [hx12, hgm]
    have hmon : Monotone (fun m => (1 - x₂) * g m + x₂ * g (m + 1)) := fun m₁ m₂ hm => by
      have h1 : g m₁ ≤ g m₂ := hg hm
      have h2 : g (m₁ + 1) ≤ g (m₂ + 1) := hg (Nat.add_le_add_right hm 1)
      have hx20 : 0 ≤ x₂ := by linarith
      have h1x2 : 0 ≤ 1 - x₂ := by linarith
      nlinarith only [h1, h2, hx20, h1x2]
    exact le_trans hstep1 (ih hmon)

/-- Exact identity `psi2Cap B b = C(b, 2) - C((b - B) + 1, 2)` for all `B ≥ 1` and all `b : ℕ`. -/
theorem psi2Cap_eq_choose_sub {B : ℕ} (hB : 1 ≤ B) (b : ℕ) :
    (psi2Cap B b : ℝ) = (b.choose 2 : ℝ) - (((b - B) + 1).choose 2 : ℝ) := by
  unfold psi2Cap
  split_ifs with h
  · have hsub : b - B = 0 := Nat.sub_eq_zero_of_le h
    rw [hsub]; norm_num
  · push Not at h
    have hcast1 : ((b - B : ℕ) : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub h.le
    have hcast2 : (((b - B) + 1 : ℕ) : ℝ) = (b : ℝ) - (B : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, hcast1]
    rw [Nat.cast_add, Nat.cast_mul, choose_two_cast, choose_two_cast, choose_two_cast,
        Nat.cast_sub hB, Nat.cast_one, hcast1, hcast2]
    ring

/-- Exact piecewise-quadratic identity for all `m, u : ℕ`:
`C(m - u, 2) = C(m, 2) - u * m + C(u + 1, 2) - C((u - m) + 1, 2)`. -/
theorem choose_sub_overcap_piecewise (m u : ℕ) :
    ((m - u).choose 2 : ℝ)
      = (m.choose 2 : ℝ) - (u : ℝ) * (m : ℝ) + ((u + 1).choose 2 : ℝ) - (((u - m) + 1).choose 2 : ℝ) := by
  rcases le_or_gt u m with hum | hmu
  · have h0 : u - m = 0 := Nat.sub_eq_zero_of_le hum
    rw [h0, zero_add]
    norm_num [Nat.choose_eq_zero_of_lt]
    rw [choose_two_cast, choose_two_cast, choose_two_cast, Nat.cast_sub hum, Nat.cast_add, Nat.cast_one]
    ring
  · have h0 : m - u = 0 := Nat.sub_eq_zero_of_le hmu.le
    rw [h0]
    norm_num [Nat.choose_eq_zero_of_lt]
    rw [choose_two_cast, choose_two_cast, choose_two_cast, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, Nat.cast_sub hmu.le]
    ring

/-- Supporting-line convexity bound for `C((u - m) + 1, 2)` around any `μ_Y ≤ u`:
`C((u - m) + 1, 2) ≥ (1/2)(u - μ_Y)^2 + (1/2)(u - μ_Y) - (u - μ_Y + 1/2)(m - μ_Y)` for all `m`. -/
private theorem choose_sub_plus_one_support (u m : ℕ) {μ : ℝ} (hμ : μ ≤ (u : ℝ)) :
    ((u : ℝ) - μ) ^ 2 / 2 + ((u : ℝ) - μ) / 2 - ((u : ℝ) - μ + 1 / 2) * ((m : ℝ) - μ)
      ≤ (((u - m) + 1).choose 2 : ℝ) := by
  rcases le_or_gt m u with hmu | hum
  · rw [choose_two_cast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hmu]
    nlinarith only [sq_nonneg ((m : ℝ) - μ)]
  · have h0 : u - m = 0 := Nat.sub_eq_zero_of_le hum.le
    rw [h0, zero_add]
    norm_num [Nat.choose_eq_zero_of_lt]
    have humR : (u : ℝ) < (m : ℝ) := by exact_mod_cast hum
    nlinarith only [hμ, humR, sq_nonneg ((u : ℝ) - μ)]

/-- Supporting-line convexity bound for `C(m, 2) - C(min m ρ, 2)` around any `μ ≥ ρ ≥ 1`:
`C(m, 2) - C(min m ρ, 2) ≥ (1/2)(μ - ρ)^2 + ((2 ρ - 1)/2)(μ - ρ) + (μ - 1/2)(m - μ)` for all `m`. -/
private theorem choose_sub_min_support {ρ : ℕ} (hρ : 1 ≤ ρ) (m : ℕ) {μ : ℝ} (hμ : (ρ : ℝ) ≤ μ) :
    (μ - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μ - (ρ : ℝ)) + (μ - 1 / 2) * ((m : ℝ) - μ)
      ≤ (m.choose 2 : ℝ) - ((min m ρ).choose 2 : ℝ) := by
  rcases le_or_gt ρ m with hρm | hmρ
  · rw [min_eq_right hρm, choose_two_cast, choose_two_cast]
    nlinarith only [sq_nonneg ((m : ℝ) - μ)]
  · rw [min_eq_left hmρ.le, sub_self]
    have hmρR : (m : ℝ) < (ρ : ℝ) := by exact_mod_cast hmρ
    have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    nlinarith only [hμ, hmρR, hρ1, sq_nonneg (μ - (ρ : ℝ))]

/-- Elementary inequality `e^c - 1 - c ≤ c^2 * e^c` for all `c ≥ 0`. -/
private theorem exp_sub_one_sub_le_sq_mul_exp {c : ℝ} (hc : 0 ≤ c) :
    Real.exp c - 1 - c ≤ c ^ 2 * Real.exp c := by
  let f : ℝ → ℝ := fun u => u ^ 2 * Real.exp u - (Real.exp u - 1 - u)
  have hdf : ∀ u : ℝ, HasDerivAt f ((2 * u + u ^ 2 - 1) * Real.exp u + 1) u := fun u => by
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2 * Real.exp w) (2 * u * Real.exp u + u ^ 2 * Real.exp u) u := by
      convert (hasDerivAt_pow 2 u).mul (Real.hasDerivAt_exp u) using 1
      ring
    have h2 : HasDerivAt (fun w : ℝ => Real.exp w - 1 - w) (Real.exp u - 1) u := by
      exact ((Real.hasDerivAt_exp u).sub_const 1).fun_sub (hasDerivAt_id u)
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun u => (hdf u).differentiableAt.continuousAt).continuousOn
    (fun u _ => (hdf u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Ici] at hu
      rw [(hdf u).deriv]
      have he : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      -- `(2u + u^2 - 1) e^u + 1 = (u^2 + 2u) e^u - (e^u - 1) ≥ (u^2 + 2u) e^u - u e^u` since `e^u - 1 ≤ u e^u` (`1 - u ≤ e^{-u}`)!
      have h1u : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hmul := mul_le_mul_of_nonneg_right h1u hpos.le
      rw [Real.exp_neg, inv_mul_cancel₀ hpos.ne'] at hmul
      nlinarith only [hmul, hpos, hu.le, sq_nonneg u])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc) hc
  dsimp only [f] at h0; norm_num at h0; linarith only [h0]

/-- Elementary inequality `z^2 ≤ (2 / λ^2) * exp(λ z)` for all `z ≥ 0` and `λ > 0`. -/
private theorem sq_le_two_div_sq_mul_exp {z lam : ℝ} (hz : 0 ≤ z) (hlam : 0 < lam) :
    z ^ 2 ≤ (2 / lam ^ 2) * Real.exp (lam * z) := by
  have h1 := Real.sum_le_exp_of_nonneg (x := lam * z) (mul_nonneg hlam.le hz) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul] at h1
  norm_num at h1
  have h2 : (lam * z) ^ 2 / 2 ≤ Real.exp (lam * z) := by
    have hnn : 0 ≤ lam * z := mul_nonneg hlam.le hz
    linarith only [h1, hnn]
  have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / lam ^ 2 by positivity)
  have hsimp : (2 / lam ^ 2) * ((lam * z) ^ 2 / 2) = z ^ 2 := by field_simp [hlam.ne']
  linarith only [hmul, hsimp]

set_option maxHeartbeats 800000 in
/-- **Part 3 — Binomial Over-Cap Contraction Lemma (Paper 13 Lemma 3.3, unified `κ = 1/4, C_B = 12`).**
For every bottom row `i` (`a_i ≥ s_max / 4`, `n_{i+1} ≥ s_max / 4`, `n_i = a_i + n_{i+1}`) and every
over-cap column `b ∈ (B, s_max]` (where `B = ⌈12 ρ n_{i+1} / s_max⌉`, `B_i = ⌈12 ρ n_i / s_max⌉`),
the single-column Binomial MGF of the excess `E(m) = t C(min m ρ, 2) + γ' ψ_{2,B}(b - m) - γ_i ψ_{2,B_i}(b)`
contracts strongly:
`log E[exp(E(Y))] ≤ -θ' * (0.5 * ρ^2 + 1.5 * ρ * x * v) ≤ -0.038 * ρ * θ' * x * b`. -/
public theorem engine1_overcap_contraction
    {s_max a_i n1 n_i B B_i b ρ : ℕ} {t θ' γ' γ_i : ℝ}
    (hn_eq : n_i = a_i + n1)
    (hs_max : 100000 ≤ s_max)
    (ha_lo : (s_max : ℝ) / 4 ≤ (a_i : ℝ)) (ha_hi : a_i ≤ s_max)
    (hn1_lo : (s_max : ℝ) / 4 ≤ (n1 : ℝ))
    (hρ : 1000 ≤ ρ)
    (hB_eq : B = Nat.ceil (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)))
    (hBi_eq : B_i = Nat.ceil (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)))
    (hb_gt : B < b) (hb_le : b ≤ s_max)
    (ht0 : 0 < t) (ht_θ' : t ≤ θ')
    (hγ'0 : 0 ≤ γ')
    (hγ'_rel : γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) ≤ (5 / 4) * θ' * ((a_i : ℝ) / (n_i : ℝ)))
    (hD0 : γ' * ((B : ℝ) - 1) ≤ 36 * (ρ : ℝ) * θ')
    (hγi_ge : γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
        + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) ≤ γ_i)
    (hsmall : (ρ : ℝ) ^ 2 * θ' ≤ 1 / (10 ^ 10 : ℝ)) :
    let x : ℝ := (a_i : ℝ) / (n_i : ℝ)
    let v : ℕ := b - B_i
    let E : ℕ → ℝ := fun m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B (b - m) : ℝ) - γ_i * (psi2Cap B_i b : ℝ)
    Real.log (∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (E m))
      ≤ -θ' * (0.5 * (ρ : ℝ) ^ 2 + 1.5 * (ρ : ℝ) * x * (v : ℝ))
    ∧ -θ' * (0.5 * (ρ : ℝ) ^ 2 + 1.5 * (ρ : ℝ) * x * (v : ℝ))
      ≤ -0.038 * (ρ : ℝ) * θ' * x * (b : ℝ) := by
  intro x v E
  -- Basic positivity and parameter bounds:
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hs_ge : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
  have ha_ge : (25000 : ℝ) ≤ (a_i : ℝ) := by linarith only [ha_lo, hs_ge]
  have hn1_ge : (25000 : ℝ) ≤ (n1 : ℝ) := by linarith only [hn1_lo, hs_ge]
  have ha_pos : (0 : ℝ) < (a_i : ℝ) := by linarith only [ha_ge]
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by linarith only [hn1_ge]
  have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
  have hn_ge : (50000 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_ge, hn1_ge]
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by linarith only [hn_ge]
  have ha_le_R : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi
  have hb_le_R : (b : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_le
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_ge]
  have hθ'0 : 0 < θ' := lt_of_lt_of_le ht0 ht_θ'
  have hx_pos : 0 < x := div_pos ha_pos hn_pos
  have h1x_eq : 1 - x = (n1 : ℝ) / (n_i : ℝ) := by
    dsimp only [x]; rw [hn_cast]; field_simp [hn_pos.ne']; ring
  have h1x_ge : 1 / 5 ≤ 1 - x := by
    rw [h1x_eq, le_div_iff₀ hn_pos, hn_cast]
    nlinarith only [ha_le_R, hn1_lo]
  have hx45 : x ≤ 4 / 5 := by linarith only [h1x_ge]
  have hx1 : x ≤ 1 := by linarith only [hx45]
  have h1x_le : 1 - x ≤ 1 := by linarith only [hx_pos]
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by
    unfold binomPMF
    have h1x_nn : 0 ≤ 1 - x := by linarith
    positivity
  -- Bounds on `B` and `B_i`:
  have hB_ge_real : 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) ≤ (B : ℝ) := by
    rw [hB_eq]; exact Nat.le_ceil _
  have hB_lt_real : (B : ℝ) < 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) + 1 := by
    rw [hB_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hBi_ge_real : 12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) ≤ (B_i : ℝ) := by
    rw [hBi_eq]; exact Nat.le_ceil _
  have hBi_lt_real : (B_i : ℝ) < 12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) + 1 := by
    rw [hBi_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hB_ge_3000 : (3000 : ℝ) ≤ (B : ℝ) := by
    have h1 : 3 * (ρ : ℝ) ≤ 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) := by
      rw [le_div_iff₀ hs_pos]; nlinarith only [hn1_lo, hρ_pos]
    linarith only [h1, hB_ge_real, hρ_ge]
  have hB_ge1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (B : ℝ) := by linarith only [hB_ge_3000]
    exact_mod_cast this
  have hBi_ge_B : B ≤ B_i := by
    rw [hB_eq, hBi_eq]
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hs_pos.le)
    have : (n1 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_pos]
    nlinarith only [this, hρ_pos]
  have hBi_ge1 : 1 ≤ B_i := le_trans hB_ge1 hBi_ge_B
  -- Key `x * B_i` bounds: `3 ρ ≤ x * B_i ≤ 13 ρ`:
  have hxBi_ge : 3 * (ρ : ℝ) ≤ x * (B_i : ℝ) := by
    have h1 : x * (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)) = 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) := by
      dsimp only [x]; field_simp [hn_pos.ne', hs_pos.ne']
    have h2 : 3 * (ρ : ℝ) ≤ 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) := by
      have : (1 / 4 : ℝ) ≤ (a_i : ℝ) / (s_max : ℝ) := by rw [le_div_iff₀ hs_pos]; linarith only [ha_lo]
      nlinarith only [this, hρ_pos]
    have h3 := mul_le_mul_of_nonneg_left hBi_ge_real hx_pos.le
    linarith only [h1, h2, h3]
  have hxBi_le : x * (B_i : ℝ) ≤ 13 * (ρ : ℝ) := by
    have h1 : x * (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) + 1) = 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) + x := by
      dsimp only [x]; field_simp [hn_pos.ne', hs_pos.ne']
    have h2 : (a_i : ℝ) / (s_max : ℝ) ≤ 1 := (div_le_one hs_pos).mpr ha_le_R
    have h3 := mul_le_mul_of_nonneg_left hBi_lt_real.le hx_pos.le
    nlinarith only [h1, h2, h3, hx1, hρ_ge]
  -- Prove the second conjunct first (pure 3-line algebra):
  have hpart2 : -θ' * (0.5 * (ρ : ℝ) ^ 2 + 1.5 * (ρ : ℝ) * x * (v : ℝ))
      ≤ -0.038 * (ρ : ℝ) * θ' * x * (b : ℝ) := by
    have hb_le_Biv : (b : ℝ) ≤ (B_i : ℝ) + (v : ℝ) := by
      dsimp only [v]; exact_mod_cast (show b ≤ B_i + (b - B_i) by omega)
    have hxb_le : x * (b : ℝ) ≤ 13 * (ρ : ℝ) + x * (v : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hb_le_Biv hx_pos.le, hxBi_le]
    have hv_nn : 0 ≤ (v : ℝ) := Nat.cast_nonneg v
    have h1 := mul_le_mul_of_nonneg_left hxb_le (show 0 ≤ 0.038 * (ρ : ℝ) * θ' by positivity)
    have h2 : 0 ≤ θ' * (ρ : ℝ) ^ 2 := by positivity
    have h3 : 0 ≤ θ' * (ρ : ℝ) * x * (v : ℝ) := by positivity
    linarith only [h1, h2, h3,
      show 0.038 * (ρ : ℝ) * θ' * (x * (b : ℝ)) = 0.038 * (ρ : ℝ) * θ' * x * (b : ℝ) by ring,
      show 0.038 * (ρ : ℝ) * θ' * (13 * (ρ : ℝ) + x * (v : ℝ))
          = 0.494 * (θ' * (ρ : ℝ) ^ 2) + 0.038 * (θ' * (ρ : ℝ) * x * (v : ℝ)) by ring,
      show -θ' * (0.5 * (ρ : ℝ) ^ 2 + 1.5 * (ρ : ℝ) * x * (v : ℝ))
          = -0.5 * (θ' * (ρ : ℝ) ^ 2) - 1.5 * (θ' * (ρ : ℝ) * x * (v : ℝ)) by ring]
  refine ⟨?_, hpart2⟩
  -- Now prove the main log-MGF contraction bound!
  set u : ℕ := b - B
  have hu_ge1 : 1 ≤ u := by omega
  have hb_eq_Bu : b = B + u := by omega
  set D0 : ℝ := γ' * ((B : ℝ) - 1)
  set Dstar : ℝ := 36 * (ρ : ℝ) * θ'
  have hD0_nn : 0 ≤ D0 := mul_nonneg hγ'0 (by linarith only [hB_ge_3000])
  have hDstar_nn : 0 ≤ Dstar := by positivity
  have hDstar_small : Dstar ≤ 1 / (10 ^ 5 : ℝ) := by
    dsimp only [Dstar]
    have h1 : (ρ : ℝ) * θ' ≤ 1 / (10 ^ 13 : ℝ) := by nlinarith only [hsmall, hρ_ge, hθ'0]
    linarith only [h1]
  have hρDstar_small : (ρ : ℝ) * Dstar ≤ 1 / (10 ^ 8 : ℝ) := by
    dsimp only [Dstar]; linarith only [hsmall]
  set Y1 : ℕ → ℝ := fun m => t * ((min m ρ).choose 2 : ℝ)
  set Y2 : ℕ → ℝ := fun m => γ' * ((m - u).choose 2 : ℝ)
  have hY1_nn : ∀ m, 0 ≤ Y1 m := fun m => by dsimp only [Y1]; positivity
  have hY2_nn : ∀ m, 0 ≤ Y2 m := fun m => by dsimp only [Y2]; positivity
  -- Exact decomposition of `E(m)` using `psi2Cap_add_over_eq_choose`:
  have hE_decomp : ∀ m ≤ b,
      E m = (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
            - D0 * ((m : ℝ) - x * (b : ℝ)) + Y1 m + Y2 m := fun m hmb => by
    dsimp only [E, Y1, Y2, D0]
    have hpsi : (psi2Cap B (b - m) : ℝ) = (psi2Cap B b : ℝ) - ((B : ℝ) - 1) * (m : ℝ) + ((m - u).choose 2 : ℝ) := by
      have h1 := psi2Cap_eq_choose_sub hB_ge1 b
      have h2 := psi2Cap_eq_choose_sub hB_ge1 (b - m)
      -- Wait: check directly on the 2 cases `m ≤ u` vs `m > u`!
      rcases le_or_gt m u with hmu | hum
      · have hbm_ge : B ≤ b - m := by omega
        have hsub : b - m - B = u - m := by omega
        have hmu0 : m - u = 0 := Nat.sub_eq_zero_of_le hmu
        rw [hmu0]
        norm_num [Nat.choose_eq_zero_of_lt]
        unfold psi2Cap
        simp only [show ¬ b ≤ B by omega, ↓reduceIte]
        split_ifs with hbm_le
        · have hbm_eq : b - m = B := by omega
          have hmu_eq : m = u := by omega
          rw [hbm_eq, hmu_eq]
          have hcast_u : (u : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub hb_gt.le
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hB_ge1, Nat.cast_one, Nat.cast_sub hb_gt.le]
          ring
        · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
              Nat.cast_sub hB_ge1, Nat.cast_one, Nat.cast_sub hb_gt.le,
              Nat.cast_sub (by omega : B ≤ b - m), Nat.cast_sub hmb]
          ring
      · have hbm_lt : b - m < B := by omega
        have hbm_eq : b - m = B - (m - u) := by omega
        unfold psi2Cap
        simp only [show ¬ b ≤ B by omega, show b - m ≤ B by omega, ↓reduceIte]
        rw [Nat.cast_add, Nat.cast_mul, choose_two_cast, choose_two_cast, choose_two_cast,
            Nat.cast_sub hB_ge1, Nat.cast_one, Nat.cast_sub hb_gt.le, Nat.cast_sub hmb,
            Nat.cast_sub hum.le]
        have hu_cast : (u : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub hb_gt.le
        rw [hu_cast]; ring
    rw [hpsi]; ring
  -- Step 1: Linear-tilt absorption via `overcap_linear_tilt_mgf_le` + MLR domination `binom_mlr_monotone_le`!
  set Zlin : ℝ := 1 - x + x * Real.exp (-D0)
  have hZlin_pos : 0 < Zlin := by
    dsimp only [Zlin]; have := Real.exp_pos (-D0); nlinarith only [h1x_ge, hx_pos, this]
  set xtil : ℝ := x * Real.exp (-D0) / Zlin
  have hxtil_nn : 0 ≤ xtil := div_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le) hZlin_pos.le
  have hxtil_le_x : xtil ≤ x := by
    dsimp only [xtil, Zlin]
    rw [div_le_iff₀ hZlin_pos]
    have he1 : Real.exp (-D0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hD0_nn])
    have hdiff : 0 ≤ x * (1 - x) * (1 - Real.exp (-D0)) :=
      mul_nonneg (mul_nonneg hx_pos.le (by linarith only [h1x_ge])) (by linarith only [he1])
    linarith only [hdiff]
  -- Exact linear-tilt reweighting identity:
  have hreweight :
      ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (E m)
        = Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
          * (Real.exp (x * (b : ℝ) * D0) * Zlin ^ b)
          * ∑ m ∈ range (b + 1), binomPMF b xtil m * Real.exp (Y1 m + Y2 m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hE_decomp m hmb]
    have hpmf_til : binomPMF b x m * Real.exp (-D0 * (m : ℝ)) = Zlin ^ b * binomPMF b xtil m := by
      unfold binomPMF
      have h1xtil : 1 - xtil = (1 - x) / Zlin := by
        dsimp only [xtil, Zlin]; field_simp [hZlin_pos.ne']; ring
      have hxtil_pow : xtil ^ m = (x * Real.exp (-D0)) ^ m / Zlin ^ m := by
        dsimp only [xtil]; rw [div_pow]
      have h1xtil_pow : ((1 - x) / Zlin) ^ (b - m) = (1 - x) ^ (b - m) / Zlin ^ (b - m) := div_pow _ _ _
      rw [h1xtil, hxtil_pow, h1xtil_pow]
      have hpow_split : Zlin ^ b = Zlin ^ m * Zlin ^ (b - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmb]
      have hexp_m : Real.exp (-D0 * (m : ℝ)) = (Real.exp (-D0)) ^ m := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hexp_m, mul_pow, hpow_split]
      field_simp [hZlin_pos.ne']
    have hexp_split : Real.exp ((γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
        - D0 * ((m : ℝ) - x * (b : ℝ)) + Y1 m + Y2 m)
        = Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
          * Real.exp (x * (b : ℝ) * D0) * Real.exp (-D0 * (m : ℝ)) * Real.exp (Y1 m + Y2 m) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc
      binomPMF b x m * (Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
          * Real.exp (x * (b : ℝ) * D0) * Real.exp (-D0 * (m : ℝ)) * Real.exp (Y1 m + Y2 m))
          = Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
            * Real.exp (x * (b : ℝ) * D0) * (binomPMF b x m * Real.exp (-D0 * (m : ℝ))) * Real.exp (Y1 m + Y2 m) := by ring
      _ = Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
            * Real.exp (x * (b : ℝ) * D0) * (Zlin ^ b * binomPMF b xtil m) * Real.exp (Y1 m + Y2 m) := by rw [hpmf_til]
      _ = Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
            * (Real.exp (x * (b : ℝ) * D0) * Zlin ^ b) * (binomPMF b xtil m * Real.exp (Y1 m + Y2 m)) := by ring
  -- Monotonicity of `m ↦ exp(Y1 m + Y2 m)`:
  have hmon_exp : Monotone (fun m => Real.exp (Y1 m + Y2 m)) := fun m₁ m₂ hm => by
    refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
    · dsimp only [Y1]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      exact_mod_cast Nat.choose_le_choose 2 (min_le_min_right ρ hm)
    · dsimp only [Y2]
      refine mul_le_mul_of_nonneg_left ?_ hγ'0
      exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le_sub_right hm u)
  have hmlr := binom_mlr_monotone_le b hxtil_nn hxtil_le_x hx1 hmon_exp
  -- Bound the linear-tilt factor `exp(x b D0) * Zlin^b ≤ exp(D0^2 * x * (1 - x) * b)`:
  have hlin_bound : Real.exp (x * (b : ℝ) * D0) * Zlin ^ b ≤ Real.exp (D0 ^ 2 * x * (1 - x) * (b : ℝ)) := by
    have h1 := overcap_linear_tilt_mgf_le hx_pos.le hx45 hD0_nn
    have h2 : Real.log (Real.exp (x * (b : ℝ) * D0) * Zlin ^ b) ≤ D0 ^ 2 * x * (1 - x) * (b : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZlin_pos b).ne', Real.log_exp, Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg b)
      dsimp only [Zlin]
      linarith only [hmul, show (b : ℝ) * (Real.log (1 - x + x * Real.exp (-D0)) + x * D0)
          = x * (b : ℝ) * D0 + (b : ℝ) * Real.log (1 - x + x * Real.exp (-D0)) by ring,
        show (b : ℝ) * (D0 ^ 2 * x * (1 - x)) = D0 ^ 2 * x * (1 - x) * (b : ℝ) by ring]
    exact (Real.log_le_iff_le_exp (mul_pos (Real.exp_pos _) (pow_pos hZlin_pos b))).mp h2
  -- Bound `log E_Y[exp(Y1 + Y2)] ≤ E_Y[Y1] + E_Y[Y2] + NL` using `log(1 + z) ≤ z`:
  set EY1 : ℝ := ∑ m ∈ range (b + 1), binomPMF b x m * Y1 m
  set EY2 : ℝ := ∑ m ∈ range (b + 1), binomPMF b x m * Y2 m
  set NL : ℝ := ∑ m ∈ range (b + 1), binomPMF b x m * (Real.exp (Y1 m + Y2 m) - 1 - Y1 m - Y2 m)
  have hEexp_eq : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (Y1 m + Y2 m) = 1 + EY1 + EY2 + NL := by
    have hsum1 := binomPMF_sum_eq_one b x
    dsimp only [EY1, EY2, NL]
    have hcongr : ∀ m ∈ range (b + 1), binomPMF b x m * Real.exp (Y1 m + Y2 m)
        = binomPMF b x m + binomPMF b x m * Y1 m + binomPMF b x m * Y2 m
          + binomPMF b x m * (Real.exp (Y1 m + Y2 m) - 1 - Y1 m - Y2 m) := fun m _ => by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hsum1]
  have hsum_pos : 0 < ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (E m) := by
    rw [hreweight]
    refine mul_pos (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (pow_pos hZlin_pos b))) ?_
    have hpmf_til_nn : ∀ m, 0 ≤ binomPMF b xtil m := fun m => by
      unfold binomPMF
      have h1xt : 0 ≤ 1 - xtil := by linarith
      positivity
    have hge1 : 1 ≤ ∑ m ∈ range (b + 1), binomPMF b xtil m * Real.exp (Y1 m + Y2 m) := by
      rw [← binomPMF_sum_eq_one b xtil]
      refine Finset.sum_le_sum fun m _ => ?_
      have he1 : 1 ≤ Real.exp (Y1 m + Y2 m) := Real.one_le_exp (add_nonneg (hY1_nn m) (hY2_nn m))
      nlinarith only [hpmf_til_nn m, he1]
    linarith only [hge1]
  have hstep1_log : Real.log (∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (E m))
      ≤ (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
        + EY1 + EY2 + D0 ^ 2 * x * (1 - x) * (b : ℝ) + NL := by
    have hEexp_pos : 0 < ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (Y1 m + Y2 m) := by
      rw [hEexp_eq]
      have hEY1_nn : 0 ≤ EY1 := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (hY1_nn m)
      have hEY2_nn : 0 ≤ EY2 := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (hY2_nn m)
      have hNL_nn : 0 ≤ NL := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (by
        have := Real.add_one_le_exp (Y1 m + Y2 m); linarith only [this])
      linarith only [hEY1_nn, hEY2_nn, hNL_nn]
    have hupper : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (E m)
        ≤ Real.exp (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))
          * Real.exp (D0 ^ 2 * x * (1 - x) * (b : ℝ))
          * (1 + EY1 + EY2 + NL) := by
      rw [hreweight, ← hEexp_eq]
      have h1 := mul_le_mul_of_nonneg_left hlin_bound
        (Real.exp_pos (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ))).le
      have h2 := mul_le_mul h1 hmlr (Finset.sum_nonneg fun m _ => by
        unfold binomPMF
        have h1xt : 0 ≤ 1 - xtil := by linarith
        positivity)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      exact h2
    have hlog_le := Real.log_le_log hsum_pos hupper
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' (by linarith only [hEexp_eq, hEexp_pos]),
        Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_le
    have hlog1 : Real.log (1 + EY1 + EY2 + NL) ≤ EY1 + EY2 + NL := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + EY1 + EY2 + NL by linarith only [hEexp_eq, hEexp_pos])
      linarith only [this]
    linarith only [hlog_le, hlog1]
  -- Step 2: Exact Binomial Master Column Identity!
  set γ_tel : ℝ := γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
  have hγ_tel_nn : 0 ≤ γ_tel := by dsimp only [γ_tel]; positivity
  set EY1_θ : ℝ := θ' * ∑ m ∈ range (b + 1), binomPMF b x m * ((min m ρ).choose 2 : ℝ)
  have hEY1_le : EY1 ≤ EY1_θ := by
    dsimp only [EY1, EY1_θ, Y1]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : binomPMF b x m * (t * ((min m ρ).choose 2 : ℝ))
        = t * (binomPMF b x m * ((min m ρ).choose 2 : ℝ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right ht_θ' (mul_nonneg (hpmf_nn m) (Nat.cast_nonneg _))
  set MBin : ℝ := γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 + EY1_θ + EY2 - γ_tel * (psi2Cap B_i b : ℝ)
  have hmain_le_MBin :
      (γ' * (psi2Cap B b : ℝ) - x * (b : ℝ) * D0 - γ_i * (psi2Cap B_i b : ℝ)) + EY1 + EY2 ≤ MBin := by
    dsimp only [MBin]
    have hpsi_nn : 0 ≤ (psi2Cap B_i b : ℝ) := Nat.cast_nonneg _
    have hγ_diff : γ_tel * (psi2Cap B_i b : ℝ) ≤ γ_i * (psi2Cap B_i b : ℝ) :=
      mul_le_mul_of_nonneg_right hγi_ge hpsi_nn
    linarith only [hEY1_le, hγ_diff]
  -- Exact algebraic identities for `MBin`:
  have hn_ch2_pos : (0 : ℝ) < (n_i.choose 2 : ℝ) := by
    rw [choose_two_cast]; nlinarith only [hn_ge]
  have htel_id : 1 - 2 * x + (a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)
      = (n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ) := by
    rw [choose_two_cast, choose_two_cast, choose_two_cast]
    dsimp only [x]
    have hn1_ne : (n_i : ℝ) - 1 ≠ 0 := by linarith only [hn_ge]
    field_simp [hn_pos.ne', hn1_ne]
    rw [hn_cast]; ring
  have hx2_id : x ^ 2 = (a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ) + x * (1 - x) / ((n_i : ℝ) - 1) := by
    rw [choose_two_cast, choose_two_cast, h1x_eq]
    dsimp only [x]
    have hn1_ne : (n_i : ℝ) - 1 ≠ 0 := by linarith only [hn_ge]
    field_simp [hn_pos.ne', hn1_ne]
    rw [hn_cast]; ring
  have hEX : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = x * (b : ℝ) := by
    have h1 := binom_falling_moment 1 b x
    simp only [fallingReal, pow_one, mul_one] at h1
    linarith only [h1, show (b : ℝ) * x = x * (b : ℝ) by ring]
  have hEch2 : ∑ m ∈ range (b + 1), binomPMF b x m * (m.choose 2 : ℝ) = x ^ 2 * (b.choose 2 : ℝ) := by
    have h2 := binom_falling_moment 2 b x
    simp only [fallingReal] at h2
    have hcongr : ∑ m ∈ range (b + 1), binomPMF b x m * (m.choose 2 : ℝ)
        = (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => by rw [choose_two_cast]; ring
    rw [hcongr]
    have h2' : ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 := by
      convert h2 using 1
      · refine Finset.sum_congr rfl fun m _ => by ring
      · ring
    rw [h2', choose_two_cast]; ring
  set Ephi1 : ℝ := ∑ m ∈ range (b + 1), binomPMF b x m * (((u - m) + 1).choose 2 : ℝ)
  set Ephi2 : ℝ := ∑ m ∈ range (b + 1), binomPMF b x m * ((m.choose 2 : ℝ) - ((min m ρ).choose 2 : ℝ))
  have hEY2_eq : EY2 = γ' * (x ^ 2 * (b.choose 2 : ℝ) - (u : ℝ) * (x * (b : ℝ)) + ((u + 1).choose 2 : ℝ) - Ephi1) := by
    dsimp only [EY2, Y2, Ephi1]
    have hpull : ∑ m ∈ range (b + 1), binomPMF b x m * (γ' * ((m - u).choose 2 : ℝ))
        = γ' * ∑ m ∈ range (b + 1), binomPMF b x m * ((m - u).choose 2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    congr 1
    have hsum1 := binomPMF_sum_eq_one b x
    have hrew : ∑ m ∈ range (b + 1), binomPMF b x m * ((m - u).choose 2 : ℝ)
        = (∑ m ∈ range (b + 1), binomPMF b x m * (m.choose 2 : ℝ))
          - (u : ℝ) * (∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ))
          + ((u + 1).choose 2 : ℝ) * (∑ m ∈ range (b + 1), binomPMF b x m)
          - ∑ m ∈ range (b + 1), binomPMF b x m * (((u - m) + 1).choose 2 : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [choose_sub_overcap_piecewise m u]; ring
    rw [hrew, hEch2, hEX, hsum1]; ring
  have hEY1_θ_eq : EY1_θ = θ' * (x ^ 2 * (b.choose 2 : ℝ) - Ephi2) := by
    dsimp only [EY1_θ, Ephi2]
    congr 1
    rw [← hEch2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hMBin_exact : MBin = γ_tel * ((v + 1).choose 2 : ℝ) - γ' * Ephi1 - θ' * Ephi2
      + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ) := by
    dsimp only [MBin, D0, γ_tel]
    rw [hEY2_eq, hEY1_θ_eq, psi2Cap_eq_choose_sub hB_ge1 b, psi2Cap_eq_choose_sub hBi_ge1 b]
    have hbB_eq : (b : ℝ) * ((B : ℝ) - 1) = 2 * (b.choose 2 : ℝ) - (u : ℝ) * (b : ℝ) := by
      rw [choose_two_cast]
      have hu_cast : (u : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub hb_gt.le
      rw [hu_cast]; ring
    have hxbB : x * (b : ℝ) * (γ' * ((B : ℝ) - 1)) = γ' * x * (2 * (b.choose 2 : ℝ) - (u : ℝ) * (b : ℝ)) := by
      have h1 := congrArg (fun z => γ' * x * z) hbB_eq
      linarith only [h1, show x * (b : ℝ) * (γ' * ((B : ℝ) - 1)) = γ' * x * ((b : ℝ) * ((B : ℝ) - 1)) by ring]
    rw [hxbB, hx2_id]
    have hu_def : b - B = u := rfl
    have hv_def : b - B_i = v := rfl
    rw [hu_def, hv_def]
    -- Use `htel_id` to cancel every `C(b, 2)` term identically!
    have h1 := congrArg (fun z => γ' * z * (b.choose 2 : ℝ)) htel_id
    ring_nf at h1 ⊢
    linarith only [h1]
  -- Bound the extra Binomial term and `D0^2 * x * (1 - x) * b`:
  have hθγ_1x : (θ' + γ') * (1 - x) ≤ (9 / 4) * θ' := by
    nlinarith only [hγ'_rel, h1x_le, hx45, hθ'0]
  have hD0_term : D0 ^ 2 * x * (1 - x) * (b : ℝ) ≤ 0.001 * θ' * (ρ : ℝ) ^ 2 + 0.001 * θ' * (ρ : ℝ) * x * (v : ℝ) := by
    have hD0_sq : D0 ^ 2 ≤ Dstar ^ 2 := by nlinarith only [hD0_nn, hD0]
    have hb_le_Biv : (b : ℝ) ≤ (B_i : ℝ) + (v : ℝ) := by
      dsimp only [v]; exact_mod_cast (show b ≤ B_i + (b - B_i) by omega)
    have hxb_le : x * (b : ℝ) ≤ 13 * (ρ : ℝ) + x * (v : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hb_le_Biv hx_pos.le, hxBi_le]
    have hDstar_sq : Dstar ^ 2 ≤ 1296 * ((ρ : ℝ) ^ 2 * θ') * θ' := by
      dsimp only [Dstar]; nlinarith only [hθ'0, hρ_pos]
    have h1 : Dstar ^ 2 ≤ 0.00001 * θ' := by
      have : 1296 * ((ρ : ℝ) ^ 2 * θ') ≤ 0.00001 := by linarith only [hsmall]
      nlinarith only [hDstar_sq, this, hθ'0]
    have h2 : D0 ^ 2 * x * (1 - x) * (b : ℝ) ≤ Dstar ^ 2 * (13 * (ρ : ℝ) + x * (v : ℝ)) := by
      have hxb_nn : 0 ≤ x * (b : ℝ) := by positivity
      have h1x_step : x * (1 - x) * (b : ℝ) ≤ x * (b : ℝ) := by nlinarith only [h1x_le, hxb_nn]
      have hmul1 : D0 ^ 2 * (x * (1 - x) * (b : ℝ)) ≤ Dstar ^ 2 * (x * (b : ℝ)) :=
        mul_le_mul hD0_sq h1x_step (by positivity) (sq_nonneg Dstar)
      have hmul2 := mul_le_mul_of_nonneg_left hxb_le (sq_nonneg Dstar)
      linarith only [hmul1, hmul2, show D0 ^ 2 * x * (1 - x) * (b : ℝ) = D0 ^ 2 * (x * (1 - x) * (b : ℝ)) by ring]
    have hv_nn : 0 ≤ (v : ℝ) := Nat.cast_nonneg v
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 13 * (ρ : ℝ) + x * (v : ℝ) by positivity)
    have h4 : 0.00001 * θ' * (13 * (ρ : ℝ) + x * (v : ℝ)) ≤ 0.001 * θ' * (ρ : ℝ) ^ 2 + 0.001 * θ' * (ρ : ℝ) * x * (v : ℝ) := by
      have h4a : 0.00013 * (ρ : ℝ) ≤ 0.001 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge]
      have h4b : 0.00001 * (x * (v : ℝ)) ≤ 0.001 * (ρ : ℝ) * (x * (v : ℝ)) := by
        have hxv : 0 ≤ x * (v : ℝ) := by positivity
        nlinarith only [hρ_ge, hxv]
      have h4c := mul_le_mul_of_nonneg_left (add_le_add h4a h4b) hθ'0.le
      linarith only [h4c, show θ' * (0.00013 * (ρ : ℝ) + 0.00001 * (x * (v : ℝ)))
          = 0.00001 * θ' * (13 * (ρ : ℝ) + x * (v : ℝ)) by ring,
        show θ' * (0.001 * (ρ : ℝ) ^ 2 + 0.001 * (ρ : ℝ) * (x * (v : ℝ)))
          = 0.001 * θ' * (ρ : ℝ) ^ 2 + 0.001 * θ' * (ρ : ℝ) * x * (v : ℝ) by ring]
    linarith only [h2, h3, h4]
  -- Step 3: Bound `NL ≤ 0.01 * θ' * ρ^2` via `exp_sub_one_sub_le_sq_mul_exp` + `sq_le_two_div_sq_mul_exp`!
  have hY1_le : ∀ m, Y1 m ≤ (1 / 2) * θ' * (ρ : ℝ) ^ 2 := fun m => by
    dsimp only [Y1]
    have hmin_le : ((min m ρ).choose 2 : ℝ) ≤ (ρ : ℝ) ^ 2 / 2 := by
      have h1 : (min m ρ).choose 2 ≤ ρ.choose 2 := Nat.choose_le_choose 2 (Nat.min_le_right m ρ)
      have h2 : ((min m ρ).choose 2 : ℝ) ≤ (ρ.choose 2 : ℝ) := by exact_mod_cast h1
      have hρch : (ρ.choose 2 : ℝ) = (ρ : ℝ) * ((ρ : ℝ) - 1) / 2 := choose_two_cast ρ
      linarith only [h2, hρch, hρ_pos, show (ρ : ℝ) * ((ρ : ℝ) - 1) / 2 = (ρ : ℝ) ^ 2 / 2 - (ρ : ℝ) / 2 by ring]
    nlinarith only [hmin_le, ht_θ', ht0]
  have hY1_tiny : ∀ m, Y1 m ≤ 1 / 100 := fun m => by
    have hsm : (ρ : ℝ) ^ 2 * θ' ≤ 1 / 100 := by norm_num at hsmall; linarith only [hsmall]
    linarith only [hY1_le m, hsm, show (1 / 2) * θ' * (ρ : ℝ) ^ 2 = (1 / 2) * ((ρ : ℝ) ^ 2 * θ') by ring]
  have hY2_le : ∀ m ≤ b, Y2 m ≤ Dstar * ((m - u : ℕ) : ℝ) := fun m hmb => by
    dsimp only [Y2]
    rw [choose_two_cast]
    have hmu_le_B : ((m - u : ℕ) : ℝ) - 1 ≤ (B : ℝ) - 1 := by
      have : m - u ≤ B := by omega
      have : ((m - u : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
      linarith only [this]
    have h1 : ((m - u : ℕ) : ℝ) * (((m - u : ℕ) : ℝ) - 1) / 2 ≤ ((B : ℝ) - 1) * ((m - u : ℕ) : ℝ) := by
      have hnn : 0 ≤ ((m - u : ℕ) : ℝ) := Nat.cast_nonneg _
      have hB1 : 0 ≤ (B : ℝ) - 1 := by linarith only [hB_ge_3000]
      nlinarith only [hmu_le_B, hnn, hB1]
    have h2 := mul_le_mul_of_nonneg_left h1 hγ'0
    have h3 : γ' * (((B : ℝ) - 1) * ((m - u : ℕ) : ℝ)) ≤ Dstar * ((m - u : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hD0 (Nat.cast_nonneg (m - u))
      linarith only [hmul, show γ' * (((B : ℝ) - 1) * ((m - u : ℕ) : ℝ)) = γ' * ((B : ℝ) - 1) * ((m - u : ℕ) : ℝ) by ring]
    linarith only [h2, h3]
  have hNL_pt : ∀ m ≤ b,
      Real.exp (Y1 m + Y2 m) - 1 - Y1 m - Y2 m
        ≤ (Y1 m) ^ 2 + 2 * Y1 m * Y2 m + 2 * (Y2 m) ^ 2 * Real.exp (Y2 m) := fun m _ => by
    have ha0 := hY1_nn m
    have ha1 := hY1_tiny m
    have hc0 := hY2_nn m
    have hea1 : Real.exp (Y1 m) - 1 - Y1 m ≤ (Y1 m) ^ 2 := by
      have := abs_exp_sub_one_sub_le (u := Y1 m) (by rw [abs_of_nonneg ha0]; linarith only [ha1])
      exact (abs_le.mp this).2
    have hea2 : Real.exp (Y1 m) - 1 ≤ 2 * Y1 m := by nlinarith only [hea1, ha0, ha1]
    have hea3 : Real.exp (Y1 m) ≤ 2 := by linarith only [hea2, ha1]
    have hec : Real.exp (Y2 m) - 1 - Y2 m ≤ (Y2 m) ^ 2 * Real.exp (Y2 m) :=
      exp_sub_one_sub_le_sq_mul_exp hc0
    have hident : Real.exp (Y1 m + Y2 m) - 1 - Y1 m - Y2 m
        = (Real.exp (Y1 m) - 1 - Y1 m) + (Real.exp (Y1 m) - 1) * Y2 m
          + Real.exp (Y1 m) * (Real.exp (Y2 m) - 1 - Y2 m) := by
      rw [Real.exp_add]; ring
    rw [hident]
    have ht2 : (Real.exp (Y1 m) - 1) * Y2 m ≤ 2 * Y1 m * Y2 m := by nlinarith only [hea2, hc0]
    have ht3 : Real.exp (Y1 m) * (Real.exp (Y2 m) - 1 - Y2 m) ≤ 2 * (Y2 m) ^ 2 * Real.exp (Y2 m) := by
      have hnn : 0 ≤ Real.exp (Y2 m) - 1 - Y2 m := by linarith only [Real.add_one_le_exp (Y2 m)]
      have h1 := mul_le_mul hea3 hec hnn (by norm_num)
      linarith only [h1]
    linarith only [hea1, ht2, ht3]
  have hNL_le : NL ≤ 0.01 * θ' * (ρ : ℝ) ^ 2 := by
    -- Split into `v ≤ B_i` (so `μ_Y ≤ 26 ρ`) vs `v > B_i` (so `u - μ_Y ≥ v / 10`):
    have hNL_sum_pt : NL ≤ ∑ m ∈ range (b + 1), binomPMF b x m
        * ((Y1 m) ^ 2 + 2 * Y1 m * Y2 m + 2 * (Y2 m) ^ 2 * Real.exp (Y2 m)) := by
      dsimp only [NL]
      refine Finset.sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (hNL_pt m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (hpmf_nn m)
    -- Bound the first term `(Y1 m)^2`:
    have hterm1 : ∑ m ∈ range (b + 1), binomPMF b x m * (Y1 m) ^ 2 ≤ ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 := by
      calc ∑ m ∈ range (b + 1), binomPMF b x m * (Y1 m) ^ 2
          ≤ ∑ m ∈ range (b + 1), binomPMF b x m * ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hY1_nn m) (hY1_le m) 2) (hpmf_nn m)
        _ = ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 := by rw [← Finset.sum_mul, binomPMF_sum_eq_one, one_mul]
    rcases le_or_gt v B_i with hv_le | hv_gt
    · -- Case `v ≤ B_i`: `b ≤ 2 B_i`, `μ_Y = x b ≤ 26 ρ`!
      have hb_le_2Bi : (b : ℝ) ≤ 2 * (B_i : ℝ) := by
        dsimp only [v] at hv_le; exact_mod_cast (show b ≤ 2 * B_i by omega)
      have hμY_le : x * (b : ℝ) ≤ 26 * (ρ : ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hb_le_2Bi hx_pos.le, hxBi_le]
      -- Bound `∑ binomPMF * (2 * Y1 * Y2) ≤ θ' * ρ^2 * Dstar * (26 ρ)`:
      have hterm2 : ∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m)
          ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * (26 * (ρ : ℝ)) := by
        have hpt : ∀ m ∈ range (b + 1),
            binomPMF b x m * (2 * Y1 m * Y2 m) ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * (binomPMF b x m * (m : ℝ)) := fun m hm => by
          have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmu_le_m : ((m - u : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m u
          have h2 : 2 * Y1 m * Y2 m ≤ θ' * (ρ : ℝ) ^ 2 * (Dstar * (m : ℝ)) := by
            have hY2m : Y2 m ≤ Dstar * (m : ℝ) := le_trans (hY2_le m hmb) (mul_le_mul_of_nonneg_left hmu_le_m hDstar_nn)
            have h1 := mul_le_mul (show 2 * Y1 m ≤ θ' * (ρ : ℝ) ^ 2 by linarith only [hY1_le m])
              hY2m (hY2_nn m) (by positivity)
            exact h1
          have h3 := mul_le_mul_of_nonneg_left h2 (hpmf_nn m)
          linarith only [h3, show binomPMF b x m * (θ' * (ρ : ℝ) ^ 2 * (Dstar * (m : ℝ)))
              = θ' * (ρ : ℝ) ^ 2 * Dstar * (binomPMF b x m * (m : ℝ)) by ring]
        calc ∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m)
            ≤ ∑ m ∈ range (b + 1), θ' * (ρ : ℝ) ^ 2 * Dstar * (binomPMF b x m * (m : ℝ)) := Finset.sum_le_sum hpt
          _ = θ' * (ρ : ℝ) ^ 2 * Dstar * (x * (b : ℝ)) := by rw [← Finset.mul_sum, hEX]
          _ ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * (26 * (ρ : ℝ)) := mul_le_mul_of_nonneg_left hμY_le (by positivity)
      -- Bound `∑ binomPMF * (2 * Y2^2 * exp(Y2))` using `λ1 = 1 / (26 ρ)`:
      set lam1 : ℝ := 1 / (26 * (ρ : ℝ))
      have hlam1_pos : 0 < lam1 := by positivity
      set lam : ℝ := Dstar + lam1
      have hlam_pos : 0 < lam := by positivity
      have hlam_small : lam ≤ 1 / 100 := by
        dsimp only [lam, lam1]
        have : 1 / (26 * (ρ : ℝ)) ≤ 1 / 26000 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hρ_ge]
        linarith only [hDstar_small, this]
      have hmgf_le : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * (m : ℝ)) ≤ 20 := by
        rw [binom_mgf_eq]
        have hexp_lam : Real.exp lam - 1 ≤ 2 * lam := by
          have := abs_exp_sub_one_sub_le (u := lam) (by rw [abs_of_nonneg hlam_pos.le]; linarith only [hlam_small])
          have h2 := (abs_le.mp this).2
          nlinarith only [h2, hlam_pos, hlam_small]
        have hbase : 1 - x + x * Real.exp lam ≤ Real.exp (2 * x * lam) := by
          have h1 : 1 - x + x * Real.exp lam ≤ 1 + 2 * x * lam := by nlinarith only [hexp_lam, hx_pos]
          exact le_trans h1 (by linarith only [Real.add_one_le_exp (2 * x * lam)])
        have hpow := pow_le_pow_left₀ (by have := Real.exp_pos lam; nlinarith only [hx1, hx_pos, this]) hbase b
        rw [← Real.exp_natCast_mul] at hpow
        have hexp_arg : (b : ℝ) * (2 * x * lam) ≤ 2.5 := by
          have h1 : (b : ℝ) * (2 * x * lam) = 2 * (x * (b : ℝ)) * lam := by ring
          have h2 : 2 * (x * (b : ℝ)) * lam ≤ 52 * (ρ : ℝ) * (Dstar + 1 / (26 * (ρ : ℝ))) := by
            dsimp only [lam, lam1]; nlinarith only [hμY_le, hlam_pos]
          have h3 : 52 * (ρ : ℝ) * (Dstar + 1 / (26 * (ρ : ℝ))) = 52 * ((ρ : ℝ) * Dstar) + 2 := by
            field_simp [hρ_pos.ne']; ring
          linarith only [h1, h2, h3, hρDstar_small]
        have he25 : Real.exp 2.5 ≤ 20 := by
          -- `exp(2.5) ≤ exp(1)^3 < 3^3`? No, `exp(2.5) = exp(1)^2 * exp(0.5) ≤ 2.72^2 * 1.7 < 13 ≤ 20`!
          have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have h25 : Real.exp 2.5 ≤ Real.exp 2.7 := Real.exp_le_exp.mpr (by norm_num)
          have h27 : Real.exp 2.5 ≤ (Real.exp 0.5) ^ 5 := by
            rw [← Real.exp_natCast_mul]; norm_num
          have he05 : Real.exp (1 / 2) ≤ 7 / 4 := by
            have := abs_exp_sub_one_sub_le (u := 1 / 2) (by norm_num)
            have h2 := (abs_le.mp this).2; linarith only [h2]
          have hpow5 : (Real.exp (1 / 2)) ^ 5 ≤ (7 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le he05 5
          rw [show (0.5 : ℝ) = 1 / 2 by norm_num] at h27
          linarith only [h27, hpow5, show (7 / 4 : ℝ) ^ 5 ≤ 20 by norm_num]
        exact le_trans (le_trans hpow (Real.exp_le_exp.mpr hexp_arg)) he25
      have hterm3 : ∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
          ≤ 60000 * Dstar ^ 2 * (ρ : ℝ) ^ 2 := by
        have hpt : ∀ m ∈ range (b + 1),
            binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
              ≤ (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * (binomPMF b x m * Real.exp (lam * (m : ℝ))) := fun m hm => by
          have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmu_le_m : ((m - u : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m u
          have hY2m : Y2 m ≤ Dstar * (m : ℝ) := le_trans (hY2_le m hmb) (mul_le_mul_of_nonneg_left hmu_le_m hDstar_nn)
          have hsq : (m : ℝ) ^ 2 ≤ (2 / lam1 ^ 2) * Real.exp (lam1 * (m : ℝ)) :=
            sq_le_two_div_sq_mul_exp (Nat.cast_nonneg m) hlam1_pos
          have hY2sq : (Y2 m) ^ 2 ≤ Dstar ^ 2 * ((2 / lam1 ^ 2) * Real.exp (lam1 * (m : ℝ))) := by
            have h1 := pow_le_pow_left₀ (hY2_nn m) hY2m 2
            have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg Dstar)
            linarith only [h1, h2, show (Dstar * (m : ℝ)) ^ 2 = Dstar ^ 2 * (m : ℝ) ^ 2 by ring]
          have hexp_le : Real.exp (Y2 m) ≤ Real.exp (Dstar * (m : ℝ)) := Real.exp_le_exp.mpr hY2m
          have hprod : 2 * (Y2 m) ^ 2 * Real.exp (Y2 m)
              ≤ (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * Real.exp (lam * (m : ℝ)) := by
            have h1 := mul_le_mul hY2sq hexp_le (Real.exp_pos _).le (by positivity)
            have h2 : Real.exp (lam1 * (m : ℝ)) * Real.exp (Dstar * (m : ℝ)) = Real.exp (lam * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; dsimp only [lam]; ring
            have h3 : Dstar ^ 2 * ((2 / lam1 ^ 2) * Real.exp (lam1 * (m : ℝ))) * Real.exp (Dstar * (m : ℝ))
                = Dstar ^ 2 * (2 / lam1 ^ 2) * Real.exp (lam * (m : ℝ)) := by rw [← h2]; ring
            linarith only [h1, h3]
          have h4 := mul_le_mul_of_nonneg_left hprod (hpmf_nn m)
          linarith only [h4, show binomPMF b x m * ((2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * Real.exp (lam * (m : ℝ)))
              = (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * (binomPMF b x m * Real.exp (lam * (m : ℝ))) by ring]
        calc ∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
            ≤ ∑ m ∈ range (b + 1), (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * (binomPMF b x m * Real.exp (lam * (m : ℝ))) :=
              Finset.sum_le_sum hpt
          _ = (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * (m : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * 20 := mul_le_mul_of_nonneg_left hmgf_le (by positivity)
          _ ≤ 60000 * Dstar ^ 2 * (ρ : ℝ) ^ 2 := by
              have hval : (2 * Dstar ^ 2 * (2 / lam1 ^ 2)) * 20 = 54080 * Dstar ^ 2 * (ρ : ℝ) ^ 2 := by
                dsimp only [lam1]; field_simp [hρ_pos.ne']; ring
              rw [hval]; nlinarith only [sq_nonneg Dstar, sq_nonneg (ρ : ℝ)]
      have hsplit_sum : ∑ m ∈ range (b + 1), binomPMF b x m
            * ((Y1 m) ^ 2 + 2 * Y1 m * Y2 m + 2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
          = (∑ m ∈ range (b + 1), binomPMF b x m * (Y1 m) ^ 2)
            + (∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m))
            + (∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit_sum] at hNL_sum_pt
      -- Combine all 3 terms using `Dstar = 36 ρ θ'` and `ρ^2 θ' ≤ 10^{-10}`:
      have hcomb : ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 + θ' * (ρ : ℝ) ^ 2 * Dstar * (26 * (ρ : ℝ))
          + 60000 * Dstar ^ 2 * (ρ : ℝ) ^ 2 ≤ 0.01 * θ' * (ρ : ℝ) ^ 2 := by
        have hrew : ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 + θ' * (ρ : ℝ) ^ 2 * Dstar * (26 * (ρ : ℝ))
            + 60000 * Dstar ^ 2 * (ρ : ℝ) ^ 2
            = (1 / 4 + 26 * 36 + 60000 * 36 ^ 2) * ((ρ : ℝ) ^ 2 * θ') * (θ' * (ρ : ℝ) ^ 2) := by
          dsimp only [Dstar]; ring
        rw [hrew]
        have hcoef : (1 / 4 + 26 * 36 + 60000 * 36 ^ 2 : ℝ) * ((ρ : ℝ) ^ 2 * θ') ≤ 0.01 := by
          linarith only [hsmall]
        have hnn : 0 ≤ θ' * (ρ : ℝ) ^ 2 := by positivity
        nlinarith only [hcoef, hnn]
      linarith only [hNL_sum_pt, hterm1, hterm2, hterm3, hcomb]
    · -- Case `v > B_i`: `b < 2 v`, `u - x b ≥ v / 10`, exponential tilt with `lam0 = 1/50`, `lam = Dstar + lam0`!
      have hb_lt_2v : (b : ℝ) < 2 * (v : ℝ) := by
        dsimp only [v] at hv_gt ⊢; exact_mod_cast (show b < 2 * (b - B_i) by omega)
      have hv_ge_3000 : (3000 : ℝ) ≤ (v : ℝ) := by
        have hv_gt_R : (B_i : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt
        have hBi_ge_B_R : (B : ℝ) ≤ (B_i : ℝ) := by exact_mod_cast hBi_ge_B
        linarith only [hv_gt_R, hBi_ge_B_R, hB_ge_3000]
      -- Check `u - x b ≥ (1 - x) v - 1 ≥ (1/10) v`:
      have hu_sub_μ : (1 / 10 : ℝ) * (v : ℝ) ≤ (u : ℝ) - x * (b : ℝ) := by
        have hb_eq_Biv : (b : ℝ) = (B_i : ℝ) + (v : ℝ) := by
          dsimp only [v]; exact_mod_cast (show b = B_i + (b - B_i) by omega)
        have hu_cast : (u : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub hb_gt.le
        have h1x_Bi : (1 - x) * (B_i : ℝ) ≥ 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hBi_ge_real (by linarith only [h1x_ge] : 0 ≤ 1 - x)
          have h2 : (1 - x) * (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)) = 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) := by
            rw [h1x_eq]; field_simp [hn_pos.ne', hs_pos.ne']
          linarith only [h1, h2]
        have hdiff : (u : ℝ) - x * (b : ℝ) = (1 - x) * (B_i : ℝ) - (B : ℝ) + (1 - x) * (v : ℝ) := by
          rw [hu_cast, hb_eq_Biv]; ring
        rw [hdiff]
        nlinarith only [h1x_Bi, hB_lt_real, h1x_ge, hv_ge_3000]
      set lam0 : ℝ := 1 / 50
      set lam : ℝ := Dstar + lam0
      have hlam_pos : 0 < lam := by dsimp only [lam, lam0]; linarith only [hDstar_nn]
      have hlam_le : lam ≤ 1 / 40 := by dsimp only [lam, lam0]; linarith only [hDstar_small]
      have hmgf_u : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ))) ≤ 1 := by
        have hfact : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ)))
            = Real.exp (-(lam * (u : ℝ))) * ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * (m : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        rw [hfact, binom_mgf_eq]
        -- `1 - x + x e^lam ≤ exp(x lam + x lam^2)` for `lam ∈ [0, 1/40]`:
        have hbase : 1 - x + x * Real.exp lam ≤ Real.exp (x * lam + x * lam ^ 2) := by
          have h1 := abs_exp_sub_one_sub_le (u := lam) (by rw [abs_of_nonneg hlam_pos.le]; linarith only [hlam_le])
          have h2 := (abs_le.mp h1).2
          have h3 : 1 - x + x * Real.exp lam ≤ 1 + (x * lam + x * lam ^ 2) := by nlinarith only [h2, hx_pos]
          exact le_trans h3 (by linarith only [Real.add_one_le_exp (x * lam + x * lam ^ 2)])
        have hpow := pow_le_pow_left₀ (by have := Real.exp_pos lam; nlinarith only [hx1, hx_pos, this]) hbase b
        rw [← Real.exp_natCast_mul] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-(lam * (u : ℝ)))).le
        rw [← Real.exp_add] at hmul
        refine le_trans hmul (Real.exp_le_one_iff.mpr ?_)
        -- Exponent = `lam * (x b - u + b x lam) ≤ lam * (-v/10 + 2 v * (4/5) * (1/40)) = lam * (-3/50 v) ≤ 0`:
        have hbx : (b : ℝ) * x * lam ≤ (1 / 25 : ℝ) * (v : ℝ) := by
          have h1 : (b : ℝ) * x ≤ 2 * (v : ℝ) * (4 / 5) := by nlinarith only [hb_lt_2v, hx45, hx_pos]
          nlinarith only [h1, hlam_le, hlam_pos]
        have harg : -(lam * (u : ℝ)) + (b : ℝ) * (x * lam + x * lam ^ 2)
            = lam * (-((u : ℝ) - x * (b : ℝ)) + (b : ℝ) * x * lam) := by ring
        rw [harg]
        exact mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith only [hu_sub_μ, hbx, hv_ge_3000])
      -- Now bound `2 Y1 Y2` and `2 Y2^2 exp(Y2)` pointwise via `exp(lam * (m - u))`!
      have hterm2 : ∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m)
          ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * 50 := by
        have hpt : ∀ m ∈ range (b + 1),
            binomPMF b x m * (2 * Y1 m * Y2 m)
              ≤ (θ' * (ρ : ℝ) ^ 2 * Dstar * 50) * (binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ)))) := fun m hm => by
          have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rcases le_or_gt m u with hmu | hum
          · have h0 : Y2 m = 0 := by
              dsimp only [Y2]; rw [Nat.sub_eq_zero_of_le hmu]; simp
            rw [h0]; simp only [mul_zero]
            exact mul_nonneg (by positivity) (mul_nonneg (hpmf_nn m) (Real.exp_pos _).le)
          · have hcast : ((m - u : ℕ) : ℝ) = (m : ℝ) - (u : ℝ) := Nat.cast_sub hum.le
            have hpos_mu : 0 ≤ (m : ℝ) - (u : ℝ) := by rw [← hcast]; positivity
            have hlin : (m : ℝ) - (u : ℝ) ≤ 50 * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
              have h1 : 1 + lam * ((m : ℝ) - (u : ℝ)) ≤ Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
                linarith only [Real.add_one_le_exp (lam * ((m : ℝ) - (u : ℝ)))]
              have h2 : (1 / 50 : ℝ) ≤ lam := by dsimp only [lam, lam0]; linarith only [hDstar_nn]
              nlinarith only [h1, h2, hpos_mu]
            have hY2m : Y2 m ≤ Dstar * (50 * Real.exp (lam * ((m : ℝ) - (u : ℝ)))) := by
              have h1 := hY2_le m hmb
              rw [hcast] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_left hlin hDstar_nn)
            have hprod : 2 * Y1 m * Y2 m ≤ (θ' * (ρ : ℝ) ^ 2 * Dstar * 50) * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
              have h1 := mul_le_mul (show 2 * Y1 m ≤ θ' * (ρ : ℝ) ^ 2 by linarith only [hY1_le m])
                hY2m (hY2_nn m) (by positivity)
              linarith only [h1, show θ' * (ρ : ℝ) ^ 2 * (Dstar * (50 * Real.exp (lam * ((m : ℝ) - (u : ℝ)))))
                  = (θ' * (ρ : ℝ) ^ 2 * Dstar * 50) * Real.exp (lam * ((m : ℝ) - (u : ℝ))) by ring]
            have h2 := mul_le_mul_of_nonneg_left hprod (hpmf_nn m)
            linarith only [h2]
        calc ∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m)
            ≤ ∑ m ∈ range (b + 1), (θ' * (ρ : ℝ) ^ 2 * Dstar * 50)
                * (binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ)))) := Finset.sum_le_sum hpt
          _ = (θ' * (ρ : ℝ) ^ 2 * Dstar * 50) * ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
              rw [← Finset.mul_sum]
          _ ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * 50 := by
              have := mul_le_mul_of_nonneg_left hmgf_u (show 0 ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * 50 by positivity)
              linarith only [this]
      have hterm3 : ∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
          ≤ 10000 * Dstar ^ 2 := by
        have hpt : ∀ m ∈ range (b + 1),
            binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
              ≤ (10000 * Dstar ^ 2) * (binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ)))) := fun m hm => by
          have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rcases le_or_gt m u with hmu | hum
          · have h0 : Y2 m = 0 := by dsimp only [Y2]; rw [Nat.sub_eq_zero_of_le hmu]; simp
            rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
            exact mul_nonneg (by positivity) (mul_nonneg (hpmf_nn m) (Real.exp_pos _).le)
          · have hcast : ((m - u : ℕ) : ℝ) = (m : ℝ) - (u : ℝ) := Nat.cast_sub hum.le
            have hpos_mu : 0 ≤ (m : ℝ) - (u : ℝ) := by rw [← hcast]; positivity
            have hY2m : Y2 m ≤ Dstar * ((m : ℝ) - (u : ℝ)) := by rw [← hcast]; exact hY2_le m hmb
            have hsq := sq_le_two_div_sq_mul_exp (z := (m : ℝ) - (u : ℝ)) (lam := lam0) hpos_mu (by dsimp only [lam0]; norm_num)
            have hY2sq : (Y2 m) ^ 2 ≤ Dstar ^ 2 * (5000 * Real.exp (lam0 * ((m : ℝ) - (u : ℝ)))) := by
              have h1 := pow_le_pow_left₀ (hY2_nn m) hY2m 2
              have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg Dstar)
              have hval : 2 / lam0 ^ 2 = (5000 : ℝ) := by dsimp only [lam0]; norm_num
              rw [hval] at h2
              linarith only [h1, h2, show (Dstar * ((m : ℝ) - (u : ℝ))) ^ 2 = Dstar ^ 2 * ((m : ℝ) - (u : ℝ)) ^ 2 by ring]
            have hexp_le : Real.exp (Y2 m) ≤ Real.exp (Dstar * ((m : ℝ) - (u : ℝ))) := Real.exp_le_exp.mpr hY2m
            have hprod : 2 * (Y2 m) ^ 2 * Real.exp (Y2 m)
                ≤ (10000 * Dstar ^ 2) * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
              have h1 := mul_le_mul hY2sq hexp_le (Real.exp_pos _).le (by positivity)
              have h2 : Real.exp (lam0 * ((m : ℝ) - (u : ℝ))) * Real.exp (Dstar * ((m : ℝ) - (u : ℝ)))
                  = Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
                rw [← Real.exp_add]; congr 1; dsimp only [lam]; ring
              have h3 : Dstar ^ 2 * (5000 * Real.exp (lam0 * ((m : ℝ) - (u : ℝ)))) * Real.exp (Dstar * ((m : ℝ) - (u : ℝ)))
                  = 5000 * Dstar ^ 2 * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by rw [← h2]; ring
              linarith only [h1, h3]
            have h4 := mul_le_mul_of_nonneg_left hprod (hpmf_nn m)
            linarith only [h4]
        calc ∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
            ≤ ∑ m ∈ range (b + 1), (10000 * Dstar ^ 2) * (binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ)))) :=
              Finset.sum_le_sum hpt
          _ = (10000 * Dstar ^ 2) * ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (lam * ((m : ℝ) - (u : ℝ))) := by
              rw [← Finset.mul_sum]
          _ ≤ 10000 * Dstar ^ 2 := by
              have := mul_le_mul_of_nonneg_left hmgf_u (show 0 ≤ 10000 * Dstar ^ 2 by positivity)
              linarith only [this]
      have hsplit_sum : ∑ m ∈ range (b + 1), binomPMF b x m
            * ((Y1 m) ^ 2 + 2 * Y1 m * Y2 m + 2 * (Y2 m) ^ 2 * Real.exp (Y2 m))
          = (∑ m ∈ range (b + 1), binomPMF b x m * (Y1 m) ^ 2)
            + (∑ m ∈ range (b + 1), binomPMF b x m * (2 * Y1 m * Y2 m))
            + (∑ m ∈ range (b + 1), binomPMF b x m * (2 * (Y2 m) ^ 2 * Real.exp (Y2 m))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit_sum] at hNL_sum_pt
      have hcomb : ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 + θ' * (ρ : ℝ) ^ 2 * Dstar * 50 + 10000 * Dstar ^ 2
          ≤ 0.01 * θ' * (ρ : ℝ) ^ 2 := by
        have hD2 : 10000 * Dstar ^ 2 ≤ 10000 * Dstar ^ 2 * (ρ : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge]
          nlinarith only [this, sq_nonneg Dstar]
        have h50 : θ' * (ρ : ℝ) ^ 2 * Dstar * 50 ≤ θ' * (ρ : ℝ) ^ 2 * Dstar * (50 * (ρ : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (by linarith only [hρ_ge]) (by positivity)
        have hrew : ((1 / 2) * θ' * (ρ : ℝ) ^ 2) ^ 2 + θ' * (ρ : ℝ) ^ 2 * Dstar * (50 * (ρ : ℝ))
            + 10000 * Dstar ^ 2 * (ρ : ℝ) ^ 2
            = (1 / 4 + 50 * 36 + 10000 * 36 ^ 2) * ((ρ : ℝ) ^ 2 * θ') * (θ' * (ρ : ℝ) ^ 2) := by
          dsimp only [Dstar]; ring
        have hcoef : (1 / 4 + 50 * 36 + 10000 * 36 ^ 2 : ℝ) * ((ρ : ℝ) ^ 2 * θ') ≤ 0.01 := by
          linarith only [hsmall]
        have hnn : 0 ≤ θ' * (ρ : ℝ) ^ 2 := by positivity
        nlinarith only [hD2, h50, hrew, hcoef, hnn]
      linarith only [hNL_sum_pt, hterm1, hterm2, hterm3, hcomb]
  -- Now evaluate `MBin` in the two cases `v = 0` (transition) and `v ≥ 1` (super-cap)!
  have hMBin_le : MBin ≤ -θ' * (0.52 * (ρ : ℝ) ^ 2 + 1.52 * (ρ : ℝ) * x * (v : ℝ)) := by
    rw [hMBin_exact]
    set μY : ℝ := x * (b : ℝ)
    -- Supporting-line Jensen bound for `Ephi2` whenever `ρ ≤ μY`:
    have hEphi2_ge : (ρ : ℝ) ≤ μY →
        (μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ)) ≤ Ephi2 := fun hρμ => by
      dsimp only [Ephi2]
      have h1 : ∑ m ∈ range (b + 1), binomPMF b x m
          * ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ)) + (μY - 1 / 2) * ((m : ℝ) - μY))
          ≤ ∑ m ∈ range (b + 1), binomPMF b x m * ((m.choose 2 : ℝ) - ((min m ρ).choose 2 : ℝ)) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (choose_sub_min_support (by omega : 1 ≤ ρ) m hρμ) (hpmf_nn m)
      have h2 : ∑ m ∈ range (b + 1), binomPMF b x m
          * ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ)) + (μY - 1 / 2) * ((m : ℝ) - μY))
          = (μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ)) := by
        have hsum1 := binomPMF_sum_eq_one b x
        have hsplit : ∑ m ∈ range (b + 1), binomPMF b x m
            * ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ)) + (μY - 1 / 2) * ((m : ℝ) - μY))
            = ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ))) * (∑ m ∈ range (b + 1), binomPMF b x m)
              + (μY - 1 / 2) * ((∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ)) - μY * (∑ m ∈ range (b + 1), binomPMF b x m)) := by
          have ha : ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ))) * (∑ m ∈ range (b + 1), binomPMF b x m)
              = ∑ m ∈ range (b + 1), ((μY - (ρ : ℝ)) ^ 2 / 2 + (2 * (ρ : ℝ) - 1) / 2 * (μY - (ρ : ℝ))) * binomPMF b x m :=
            Finset.mul_sum _ _ _
          have hb : (μY - 1 / 2) * ((∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ)) - μY * (∑ m ∈ range (b + 1), binomPMF b x m))
              = ∑ m ∈ range (b + 1), (μY - 1 / 2) * (binomPMF b x m * (m : ℝ) - μY * binomPMF b x m) := by
            rw [Finset.mul_sum (a := μY), ← Finset.sum_sub_distrib, Finset.mul_sum]
          rw [ha, hb, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hsplit, hsum1, hEX]; dsimp only [μY]; ring
      linarith only [h1, h2]
    rcases Nat.eq_zero_or_pos v with hv0 | hv1
    · -- Transition (`v = 0`, `B < b ≤ B_i`):
      have hb_le_Bi : (b : ℝ) ≤ (B_i : ℝ) := by dsimp only [v] at hv0; exact_mod_cast (by omega : b ≤ B_i)
      have hEphi1_nn : 0 ≤ Ephi1 := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (Nat.cast_nonneg _)
      -- `μY = x b ≥ x B ≥ (3/2) ρ`:
      have hμY_ge : (3 / 2 : ℝ) * (ρ : ℝ) ≤ μY := by
        have hprod : (s_max : ℝ) / 8 ≤ (a_i : ℝ) * (n1 : ℝ) / (n_i : ℝ) := by
          rw [le_div_iff₀ hn_pos, hn_cast]
          have h1 : (s_max : ℝ) * (a_i : ℝ) ≤ 4 * ((a_i : ℝ) * (n1 : ℝ)) := by nlinarith only [hn1_lo, ha_pos]
          have h2 : (s_max : ℝ) * (n1 : ℝ) ≤ 4 * ((a_i : ℝ) * (n1 : ℝ)) := by nlinarith only [ha_lo, hn1_pos]
          linarith only [h1, h2]
        have h1 : (3 / 2 : ℝ) * (ρ : ℝ) ≤ x * (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)) := by
          have heq : x * (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)) = 12 * (ρ : ℝ) * ((a_i : ℝ) * (n1 : ℝ) / (n_i : ℝ)) / (s_max : ℝ) := by
            dsimp only [x]; field_simp [hn_pos.ne', hs_pos.ne']
          rw [heq, le_div_iff₀ hs_pos]
          nlinarith only [hprod, hρ_pos]
        have h2 : (B : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_gt.le
        have h3 := mul_le_mul_of_nonneg_left (le_trans hB_ge_real h2) hx_pos.le
        dsimp only [μY]; linarith only [h1, h3]
      have hphi2_val : 0.62 * (ρ : ℝ) ^ 2 ≤ Ephi2 := by
        have h1 := hEphi2_ge (by linarith only [hμY_ge, hρ_pos])
        nlinarith only [h1, hμY_ge, hρ_ge]
      -- Extra Binomial term: `(θ' + γ') * (x(1-x) / (n_i - 1)) * C(b, 2) ≤ 0.01 * θ' * ρ^2`:
      have hextra : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ) ≤ 0.01 * θ' * (ρ : ℝ) ^ 2 := by
        have hch2_le : (b.choose 2 : ℝ) ≤ (B_i : ℝ) ^ 2 / 2 := by
          rw [choose_two_cast]
          have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
          nlinarith only [hb_le_Bi, hb_nn]
        have hBi_le_13 : (B_i : ℝ) ≤ 13 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) := by
          have h1 : (1 : ℝ) ≤ (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) := by
            rw [le_div_iff₀ hs_pos]; have : (s_max : ℝ) / 2 ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_lo, hn1_lo]
            nlinarith only [this, hρ_ge, hs_pos]
          linarith only [hBi_lt_real, h1, show 12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) + (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)
              = 13 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) by ring]
        have hdiv_le : x * (B_i : ℝ) ^ 2 / ((n_i : ℝ) - 1) ≤ 340 * (ρ : ℝ) ^ 2 / (s_max : ℝ) := by
          have hn1_ge_half : (n_i : ℝ) / 2 ≤ (n_i : ℝ) - 1 := by linarith only [hn_ge]
          have hnum : x * (B_i : ℝ) ^ 2 ≤ 169 * (ρ : ℝ) ^ 2 * (n_i : ℝ) / (s_max : ℝ) := by
            have h1 := mul_le_mul hxBi_le hBi_le_13 (Nat.cast_nonneg B_i) (by positivity)
            linarith only [h1, show x * (B_i : ℝ) * (B_i : ℝ) = x * (B_i : ℝ) ^ 2 by ring,
              show 13 * (ρ : ℝ) * (13 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)) = 169 * (ρ : ℝ) ^ 2 * (n_i : ℝ) / (s_max : ℝ) by ring]
          rw [div_le_iff₀ (by linarith only [hn_ge])]
          have h2 : 169 * (ρ : ℝ) ^ 2 * (n_i : ℝ) / (s_max : ℝ) ≤ 340 * (ρ : ℝ) ^ 2 / (s_max : ℝ) * ((n_i : ℝ) - 1) := by
            have h3 : (n_i : ℝ) ≤ 2 * ((n_i : ℝ) - 1) := by linarith only [hn1_ge_half]
            have h4 : 169 * (n_i : ℝ) ≤ 340 * ((n_i : ℝ) - 1) := by nlinarith only [h3, hn_ge]
            have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (ρ : ℝ) ^ 2 / (s_max : ℝ) by positivity)
            linarith only [h5, show (ρ : ℝ) ^ 2 / (s_max : ℝ) * (169 * (n_i : ℝ)) = 169 * (ρ : ℝ) ^ 2 * (n_i : ℝ) / (s_max : ℝ) by ring,
              show (ρ : ℝ) ^ 2 / (s_max : ℝ) * (340 * ((n_i : ℝ) - 1)) = 340 * (ρ : ℝ) ^ 2 / (s_max : ℝ) * ((n_i : ℝ) - 1) by ring]
          exact le_trans hnum h2
        have hstep : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)
            ≤ (9 / 8) * θ' * (x * (B_i : ℝ) ^ 2 / ((n_i : ℝ) - 1)) := by
          have hn1_pos' : 0 < (n_i : ℝ) - 1 := by linarith only [hn_ge]
          have h1 : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)
              = ((θ' + γ') * (1 - x)) * (x / ((n_i : ℝ) - 1) * (b.choose 2 : ℝ)) := by ring
          rw [h1]
          have h2 : x / ((n_i : ℝ) - 1) * (b.choose 2 : ℝ) ≤ (1 / 2) * (x * (B_i : ℝ) ^ 2 / ((n_i : ℝ) - 1)) := by
            have := mul_le_mul_of_nonneg_left hch2_le (show 0 ≤ x / ((n_i : ℝ) - 1) by positivity)
            linarith only [this, show x / ((n_i : ℝ) - 1) * ((B_i : ℝ) ^ 2 / 2) = (1 / 2) * (x * (B_i : ℝ) ^ 2 / ((n_i : ℝ) - 1)) by ring]
          have h3 := mul_le_mul hθγ_1x h2 (by positivity) (by positivity)
          linarith only [h3]
        have h340 : 340 * (ρ : ℝ) ^ 2 / (s_max : ℝ) ≤ 0.004 * (ρ : ℝ) ^ 2 := by
          rw [div_le_iff₀ hs_pos]; nlinarith only [hs_ge, sq_nonneg (ρ : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left (le_trans hdiv_le h340) (show 0 ≤ (9 / 8) * θ' by positivity)
        linarith only [hstep, h4, show (9 / 8) * θ' * (0.004 * (ρ : ℝ) ^ 2) ≤ 0.01 * θ' * (ρ : ℝ) ^ 2 by nlinarith only [hθ'0, sq_nonneg (ρ : ℝ)]]
      rw [hv0]
      norm_num [Nat.choose_eq_zero_of_lt]
      nlinarith only [hphi2_val, hextra, hγ'0, hEphi1_nn, hθ'0]
    · -- Super-cap (`v ≥ 1`, `b = B_i + v`):
      have hb_eq_Biv : (b : ℝ) = (B_i : ℝ) + (v : ℝ) := by
        dsimp only [v]; exact_mod_cast (show b = B_i + (b - B_i) by omega)
      have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      have hμY_ge : 3 * (ρ : ℝ) + x * (v : ℝ) ≤ μY := by
        dsimp only [μY]; rw [hb_eq_Biv]; nlinarith only [hxBi_ge]
      -- Bound `Ephi2`:
      have hphi2_val : (1 / 2) * x ^ 2 * (v : ℝ) ^ 2 + (3 * (ρ : ℝ) - 1 / 2) * x * (v : ℝ) + 4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)
          ≤ Ephi2 := by
        have h1 := hEphi2_ge (by nlinarith only [hμY_ge, hρ_pos, hx_pos, hv_ge1])
        have h2 : 2 * (ρ : ℝ) + x * (v : ℝ) ≤ μY - (ρ : ℝ) := by linarith only [hμY_ge]
        have hxv_nn : 0 ≤ x * (v : ℝ) := by positivity
        have h3 : (2 * (ρ : ℝ) + x * (v : ℝ)) ^ 2 ≤ (μY - (ρ : ℝ)) ^ 2 := by
          nlinarith only [h2, hρ_pos, hxv_nn]
        nlinarith only [h1, h2, h3, hρ_ge]
      -- Bound `Ephi1`: `(1/2)(1-x)^2 v^2 - (1/2)(1-x) v ≤ Ephi1`!
      have hphi1_val : (1 / 2) * (1 - x) ^ 2 * (v : ℝ) ^ 2 - (1 / 2) * (1 - x) * (v : ℝ) ≤ Ephi1 := by
        have h1x_Bi : 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) ≤ (1 - x) * (B_i : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hBi_ge_real (by linarith only [h1x_ge] : 0 ≤ 1 - x)
          have h2 : (1 - x) * (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)) = 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) := by
            rw [h1x_eq]; field_simp [hn_pos.ne', hs_pos.ne']
          linarith only [h1, h2]
        have hu_sub : (1 - x) * (v : ℝ) - 1 ≤ (u : ℝ) - μY := by
          have hu_cast : (u : ℝ) = (b : ℝ) - (B : ℝ) := Nat.cast_sub hb_gt.le
          have hdiff : (u : ℝ) - μY = (1 - x) * (B_i : ℝ) - (B : ℝ) + (1 - x) * (v : ℝ) := by
            dsimp only [μY]; rw [hu_cast, hb_eq_Biv]; ring
          linarith only [hdiff, h1x_Bi, hB_lt_real]
        rcases le_or_gt μY (u : ℝ) with hμu | huμ
        · -- Supporting line at `μY ≤ u`:
          have h1 : ((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2 ≤ Ephi1 := by
            dsimp only [Ephi1]
            have hsum := Finset.sum_le_sum fun m (_ : m ∈ range (b + 1)) =>
              mul_le_mul_of_nonneg_left (choose_sub_plus_one_support u m hμu) (hpmf_nn m)
            have hlin : ∑ m ∈ range (b + 1), binomPMF b x m
                * (((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2 - ((u : ℝ) - μY + 1 / 2) * ((m : ℝ) - μY))
                = ((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2 := by
              have hsum1 := binomPMF_sum_eq_one b x
              have hsp : ∑ m ∈ range (b + 1), binomPMF b x m
                  * (((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2 - ((u : ℝ) - μY + 1 / 2) * ((m : ℝ) - μY))
                  = (((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2) * (∑ m ∈ range (b + 1), binomPMF b x m)
                    - ((u : ℝ) - μY + 1 / 2) * ((∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ))
                      - μY * (∑ m ∈ range (b + 1), binomPMF b x m)) := by
                have ha : (((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2) * (∑ m ∈ range (b + 1), binomPMF b x m)
                    = ∑ m ∈ range (b + 1), (((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2) * binomPMF b x m :=
                  Finset.mul_sum _ _ _
                have hb : ((u : ℝ) - μY + 1 / 2) * ((∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ))
                      - μY * (∑ m ∈ range (b + 1), binomPMF b x m))
                    = ∑ m ∈ range (b + 1), ((u : ℝ) - μY + 1 / 2) * (binomPMF b x m * (m : ℝ) - μY * binomPMF b x m) := by
                  rw [Finset.mul_sum (a := μY), ← Finset.sum_sub_distrib, Finset.mul_sum]
                rw [ha, hb, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
              rw [hsp, hsum1, hEX]; dsimp only [μY]; ring
            linarith only [hsum, hlin]
          rcases le_or_gt (1 : ℝ) ((1 - x) * (v : ℝ)) with hz1 | hz1
          · have h2 : ((1 - x) * (v : ℝ) - 1) ^ 2 / 2 + ((1 - x) * (v : ℝ) - 1) / 2
                ≤ ((u : ℝ) - μY) ^ 2 / 2 + ((u : ℝ) - μY) / 2 := by
              nlinarith only [hu_sub, hz1]
            linarith only [h1, h2, show ((1 - x) * (v : ℝ) - 1) ^ 2 / 2 + ((1 - x) * (v : ℝ) - 1) / 2
                = (1 / 2) * (1 - x) ^ 2 * (v : ℝ) ^ 2 - (1 / 2) * (1 - x) * (v : ℝ) by ring]
          · have hEphi1_nn : 0 ≤ Ephi1 := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (Nat.cast_nonneg _)
            have h1xv_nn : 0 ≤ (1 - x) * (v : ℝ) := mul_nonneg (by linarith only [h1x_ge]) (by linarith only [hv_ge1])
            nlinarith only [hEphi1_nn, hz1, h1xv_nn]
        · -- Here `u < μY`, so `(1 - x) v - 1 < 0`, hence RHS `≤ 0 ≤ Ephi1`!
          have hz1 : (1 - x) * (v : ℝ) < 1 := by linarith only [hu_sub, huμ]
          have hEphi1_nn : 0 ≤ Ephi1 := Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (Nat.cast_nonneg _)
          have h1xv_nn : 0 ≤ (1 - x) * (v : ℝ) := mul_nonneg (by linarith only [h1x_ge]) (by linarith only [hv_ge1])
          nlinarith only [hEphi1_nn, hz1, h1xv_nn]
      -- `γ_tel ≤ γ' (1 - x)^2 + θ' x^2`:
      have hγ_tel_le : γ_tel ≤ γ' * (1 - x) ^ 2 + θ' * x ^ 2 := by
        dsimp only [γ_tel]
        have h1 : (n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ) ≤ (1 - x) ^ 2 := by
          rw [choose_two_cast, choose_two_cast, h1x_eq, div_pow]
          have hn1_ne : (n_i : ℝ) - 1 > 0 := by linarith only [hn_ge]
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos)]
          have hid : (n1 : ℝ) * ((n1 : ℝ) - 1) / 2 * (n_i : ℝ) ^ 2 - (n1 : ℝ) ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              = -((n1 : ℝ) * (n_i : ℝ) * (a_i : ℝ)) / 2 := by rw [hn_cast]; ring
          have hpos3 : 0 ≤ (n1 : ℝ) * (n_i : ℝ) * (a_i : ℝ) := by positivity
          linarith only [hid, hpos3]
        have h2 : (a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ) ≤ x ^ 2 := by
          rw [choose_two_cast, choose_two_cast]
          dsimp only [x]; rw [div_pow]
          have hn1_ne : (n_i : ℝ) - 1 > 0 := by linarith only [hn_ge]
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos)]
          have hid : (a_i : ℝ) * ((a_i : ℝ) - 1) / 2 * (n_i : ℝ) ^ 2 - (a_i : ℝ) ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              = -((a_i : ℝ) * (n_i : ℝ) * (n1 : ℝ)) / 2 := by rw [hn_cast]; ring
          have hpos3 : 0 ≤ (a_i : ℝ) * (n_i : ℝ) * (n1 : ℝ) := by positivity
          linarith only [hid, hpos3]
        nlinarith only [h1, h2, hγ'0, hθ'0]
      -- Extra Binomial term for `v ≥ 1`: `≤ 0.1 * θ' * ρ^2 + 0.01 * θ' * ρ * x * v`:
      have hextra : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)
          ≤ 0.1 * θ' * (ρ : ℝ) ^ 2 + 0.01 * θ' * (ρ : ℝ) * x * (v : ℝ) := by
        have hch2_le : (b.choose 2 : ℝ) ≤ (s_max : ℝ) * (b : ℝ) / 2 := by
          rw [choose_two_cast]; nlinarith only [hb_le_R, (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
        have hs_div_n : (s_max : ℝ) / ((n_i : ℝ) - 1) ≤ 3 := by
          rw [div_le_iff₀ (by linarith only [hn_ge])]
          have : (s_max : ℝ) / 2 ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_lo, hn1_lo]
          linarith only [this, hs_ge]
        have hxb_le : x * (b : ℝ) ≤ 13 * (ρ : ℝ) + x * (v : ℝ) := by
          rw [hb_eq_Biv]; nlinarith only [hxBi_le]
        have hstep : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)
            ≤ (9 / 8) * θ' * ((s_max : ℝ) / ((n_i : ℝ) - 1)) * (x * (b : ℝ)) := by
          have hn1_pos' : 0 < (n_i : ℝ) - 1 := by linarith only [hn_ge]
          have h1 : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)
              = ((θ' + γ') * (1 - x)) * ((x / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ)) := by ring
          rw [h1]
          have h2 : (x / ((n_i : ℝ) - 1)) * (b.choose 2 : ℝ) ≤ (1 / 2) * (((s_max : ℝ) / ((n_i : ℝ) - 1)) * (x * (b : ℝ))) := by
            have := mul_le_mul_of_nonneg_left hch2_le (show 0 ≤ x / ((n_i : ℝ) - 1) by positivity)
            linarith only [this, show (x / ((n_i : ℝ) - 1)) * ((s_max : ℝ) * (b : ℝ) / 2)
                = (1 / 2) * (((s_max : ℝ) / ((n_i : ℝ) - 1)) * (x * (b : ℝ))) by ring]
          have h3 := mul_le_mul hθγ_1x h2 (by positivity) (by positivity)
          linarith only [h3]
        have h4 : (9 / 8) * θ' * ((s_max : ℝ) / ((n_i : ℝ) - 1)) * (x * (b : ℝ))
            ≤ (27 / 8) * θ' * (13 * (ρ : ℝ) + x * (v : ℝ)) := by
          have h4a := mul_le_mul_of_nonneg_left hs_div_n (show 0 ≤ (9 / 8) * θ' by positivity)
          have h4b := mul_le_mul h4a hxb_le (by positivity) (by positivity)
          linarith only [h4b]
        have h5a : (27 / 8) * (13 * (ρ : ℝ)) ≤ 0.1 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge]
        have h5b : (27 / 8) * (x * (v : ℝ)) ≤ 0.01 * (ρ : ℝ) * (x * (v : ℝ)) := by
          have hxv : 0 ≤ x * (v : ℝ) := by positivity
          nlinarith only [hρ_ge, hxv]
        have h5 := mul_le_mul_of_nonneg_left (add_le_add h5a h5b) hθ'0.le
        linarith only [hstep, h4, h5,
          show θ' * ((27 / 8) * (13 * (ρ : ℝ)) + (27 / 8) * (x * (v : ℝ)))
              = (27 / 8) * θ' * (13 * (ρ : ℝ) + x * (v : ℝ)) by ring,
          show θ' * (0.1 * (ρ : ℝ) ^ 2 + 0.01 * (ρ : ℝ) * (x * (v : ℝ)))
              = 0.1 * θ' * (ρ : ℝ) ^ 2 + 0.01 * θ' * (ρ : ℝ) * x * (v : ℝ) by ring]
      -- Combine everything! The `v^2` terms cancel identically!
      have hcv1 : ((v + 1).choose 2 : ℝ) = ((v : ℝ) ^ 2 + (v : ℝ)) / 2 := by
        rw [choose_two_cast, Nat.cast_add, Nat.cast_one]; ring
      rw [hcv1]
      have hquad_cancel : γ_tel * (((v : ℝ) ^ 2 + (v : ℝ)) / 2)
          - γ' * ((1 / 2) * (1 - x) ^ 2 * (v : ℝ) ^ 2 - (1 / 2) * (1 - x) * (v : ℝ))
          - θ' * ((1 / 2) * x ^ 2 * (v : ℝ) ^ 2 + (3 * (ρ : ℝ) - 1 / 2) * x * (v : ℝ) + 4 * (ρ : ℝ) ^ 2 - (ρ : ℝ))
          ≤ (9 / 4 - 3 * (ρ : ℝ)) * θ' * x * (v : ℝ) - (4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) * θ' := by
        have h1 : γ_tel * (((v : ℝ) ^ 2 + (v : ℝ)) / 2)
            ≤ (γ' * (1 - x) ^ 2 + θ' * x ^ 2) * (((v : ℝ) ^ 2 + (v : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right hγ_tel_le (by positivity)
        have h2 : γ' * (1 - x) ^ 2 ≤ (5 / 4) * θ' * x := by
          have h2a := mul_le_mul_of_nonneg_right hγ'_rel (by linarith only [h1x_ge] : 0 ≤ 1 - x)
          have h2b := mul_le_mul_of_nonneg_left h1x_le (show 0 ≤ (5 / 4) * θ' * x by positivity)
          linarith only [h2a, h2b, show γ' * (1 - x) * (1 - x) = γ' * (1 - x) ^ 2 by ring]
        have h3 : θ' * x ^ 2 ≤ θ' * x := by
          have := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ θ' * x by positivity)
          linarith only [this, show θ' * x * x = θ' * x ^ 2 by ring]
        have hlin_v : (γ' * (1 - x) ^ 2 + θ' * x ^ 2) * ((v : ℝ) / 2) + γ' * ((1 / 2) * (1 - x) * (v : ℝ))
            ≤ (7 / 4) * θ' * x * (v : ℝ) := by
          have hv0 : 0 ≤ (v : ℝ) := by linarith only [hv_ge1]
          have ha := mul_le_mul_of_nonneg_right (add_le_add h2 h3) (show 0 ≤ (v : ℝ) / 2 by positivity)
          have hb := mul_le_mul_of_nonneg_right hγ'_rel (show 0 ≤ (v : ℝ) / 2 by positivity)
          linarith only [ha, hb, show γ' * ((1 / 2) * (1 - x) * (v : ℝ)) = γ' * (1 - x) * ((v : ℝ) / 2) by ring,
            show ((5 / 4) * θ' * x + θ' * x) * ((v : ℝ) / 2) + (5 / 4) * θ' * x * ((v : ℝ) / 2)
              = (7 / 4) * θ' * x * (v : ℝ) by ring]
        linarith only [h1, hlin_v,
          show (γ' * (1 - x) ^ 2 + θ' * x ^ 2) * (((v : ℝ) ^ 2 + (v : ℝ)) / 2)
              - γ' * ((1 / 2) * (1 - x) ^ 2 * (v : ℝ) ^ 2 - (1 / 2) * (1 - x) * (v : ℝ))
              - θ' * ((1 / 2) * x ^ 2 * (v : ℝ) ^ 2 + (3 * (ρ : ℝ) - 1 / 2) * x * (v : ℝ) + 4 * (ρ : ℝ) ^ 2 - (ρ : ℝ))
            = ((γ' * (1 - x) ^ 2 + θ' * x ^ 2) * ((v : ℝ) / 2) + γ' * ((1 / 2) * (1 - x) * (v : ℝ)))
              - (3 * (ρ : ℝ) - 1 / 2) * θ' * x * (v : ℝ) - (4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) * θ' by ring]
      have hstep_sub : γ_tel * (((v : ℝ) ^ 2 + (v : ℝ)) / 2) - γ' * Ephi1 - θ' * Ephi2
          ≤ (9 / 4 - 3 * (ρ : ℝ)) * θ' * x * (v : ℝ) - (4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) * θ' := by
        have h1 := mul_le_mul_of_nonneg_left hphi1_val hγ'0
        have h2 := mul_le_mul_of_nonneg_left hphi2_val hθ'0.le
        linarith only [hquad_cancel, h1, h2]
      have hfin1 : (9 / 4 - 3 * (ρ : ℝ)) * (x * (v : ℝ)) + 0.01 * (ρ : ℝ) * (x * (v : ℝ))
          ≤ -1.52 * (ρ : ℝ) * (x * (v : ℝ)) := by
        have hxv : 0 ≤ x * (v : ℝ) := by positivity
        nlinarith only [hρ_ge, hxv]
      have hfin2 : -(4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) + 0.1 * (ρ : ℝ) ^ 2 ≤ -0.52 * (ρ : ℝ) ^ 2 := by
        nlinarith only [hρ_ge]
      have hfin := mul_le_mul_of_nonneg_left (add_le_add hfin1 hfin2) hθ'0.le
      linarith only [hstep_sub, hextra, hfin,
        show θ' * (((9 / 4 - 3 * (ρ : ℝ)) * (x * (v : ℝ)) + 0.01 * (ρ : ℝ) * (x * (v : ℝ)))
              + (-(4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) + 0.1 * (ρ : ℝ) ^ 2))
            = (9 / 4 - 3 * (ρ : ℝ)) * θ' * x * (v : ℝ) - (4 * (ρ : ℝ) ^ 2 - (ρ : ℝ)) * θ'
              + 0.1 * θ' * (ρ : ℝ) ^ 2 + 0.01 * θ' * (ρ : ℝ) * x * (v : ℝ) by ring,
        show θ' * (-1.52 * (ρ : ℝ) * (x * (v : ℝ)) + -0.52 * (ρ : ℝ) ^ 2)
            = -θ' * (0.52 * (ρ : ℝ) ^ 2 + 1.52 * (ρ : ℝ) * x * (v : ℝ)) by ring]
  have hρ2_nn : 0 ≤ θ' * (ρ : ℝ) ^ 2 := by positivity
  have hρxv_nn : 0 ≤ θ' * (ρ : ℝ) * x * (v : ℝ) := by positivity
  linarith only [hstep1_log, hmain_le_MBin, hMBin_le, hD0_term, hNL_le, hρ2_nn, hρxv_nn,
    show -θ' * (0.52 * (ρ : ℝ) ^ 2 + 1.52 * (ρ : ℝ) * x * (v : ℝ))
        = -0.52 * (θ' * (ρ : ℝ) ^ 2) - 1.52 * (θ' * (ρ : ℝ) * x * (v : ℝ)) by ring,
    show -θ' * (0.5 * (ρ : ℝ) ^ 2 + 1.5 * (ρ : ℝ) * x * (v : ℝ))
        = -0.5 * (θ' * (ρ : ℝ) ^ 2) - 1.5 * (θ' * (ρ : ℝ) * x * (v : ℝ)) by ring,
    show 0.001 * θ' * (ρ : ℝ) ^ 2 + 0.001 * θ' * (ρ : ℝ) * x * (v : ℝ)
        = 0.001 * (θ' * (ρ : ℝ) ^ 2) + 0.001 * (θ' * (ρ : ℝ) * x * (v : ℝ)) by ring,
    show 0.01 * θ' * (ρ : ℝ) ^ 2 = 0.01 * (θ' * (ρ : ℝ) ^ 2) by ring]

end ChiGnpE2E

