module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-!
# Asymptotic Regular-Graph `SFR₂` Bound for $P \ge 18$ & Concave Covering Function $G$

Machine-checks the complete 8-line hand proof for regular graphs with
$P = N \gamma(H) / n \ge 18$, together with the exact analytic upper bounds for the
piecewise-linear covering function $G$:
- `coveringG`: piecewise-linear function with value `0` at `0` and slopes `1, 1/3, 1/3, 1/4, 1/5, …`
- `coveringG_nat_eq_harmonic`: exact identity $G(m) = H_m - \frac{1}{6}$ for all $m \ge 2$
- `coveringG_le_self`: $G(u) \le u$ for all $u \ge 0$
- `coveringG_le_one_add_log`: $G(u) \le 1 + \ln u$ for all $u \ge 1$
- `sfr2_largeP_core`: exact `SFR₂` single-term inequality for $P \ge 18$ under $P - W \le 1 + \ln U$
- `sfr2_largeP_of_coveringG`: exact `SFR₂` single-term inequality for $P \ge 18$ directly under
  Lemma 1's $P - W \le G(U)$
-/

@[expose] public section

namespace BHK2

open Finset

/-! ### 1. Concave Covering Function `G` -/

/-- Slope of the Lemma 1 covering function $G$ on $(j - 1, j]$ (`j ≥ 1`):
`1` for `j = 1`, `1/3` for `j = 2`, and `1/j` for `j ≥ 3`. -/
noncomputable def coveringGSlope (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else if j = 2 then 1 / 3
  else 1 / (j : ℝ)

/-- Harmonic number $H_m = \sum_{j=1}^m \frac{1}{j}$ as a real number. -/
noncomputable def harmonicReal (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- Piecewise-linear concave covering function $G : \mathbb{R} \to \mathbb{R}$,
with $G(0) = 0$ and slope `coveringGSlope j` on $(j - 1, j]$. -/
noncomputable def coveringG (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else
    let m : ℕ := Nat.floor u
    (∑ j ∈ Finset.range m, coveringGSlope (j + 1)) +
      (u - (m : ℝ)) * coveringGSlope (m + 1)

lemma coveringGSlope_pos {j : ℕ} (hj : 1 ≤ j) : 0 < coveringGSlope j := by
  unfold coveringGSlope
  have h0 : j ≠ 0 := by omega
  simp only [h0, ↓reduceIte]
  split_ifs <;> positivity

lemma coveringGSlope_le_one (j : ℕ) : coveringGSlope j ≤ 1 := by
  unfold coveringGSlope
  split_ifs with h0 h1 h2
  · norm_num
  · norm_num
  · norm_num
  · have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    exact div_le_one_of_le₀ hj (by linarith)

lemma coveringG_nat (m : ℕ) :
    coveringG (m : ℝ) = ∑ j ∈ Finset.range m, coveringGSlope (j + 1) := by
  unfold coveringG
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : ¬ ((m : ℝ) ≤ 0) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      linarith
    simp [hpos, Nat.floor_natCast]

lemma coveringG_zero : coveringG 0 = 0 := by
  simp [coveringG]

lemma coveringG_one : coveringG 1 = 1 := by
  have h := coveringG_nat 1
  simp [coveringGSlope] at h ⊢
  exact h

/-- **Exact Harmonic Identity for Lemma 1's Covering Function:**
For every integer $m \ge 2$, $G(m) = H_m - \frac{1}{6}$. -/
theorem coveringG_nat_eq_harmonic {m : ℕ} (hm : 2 ≤ m) :
    coveringG (m : ℝ) = harmonicReal m - 1 / 6 := by
  rw [coveringG_nat]
  induction m, hm using Nat.le_induction with
  | base =>
    simp [harmonicReal, Finset.sum_range_succ, coveringGSlope]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    unfold harmonicReal
    rw [Finset.sum_range_succ]
    have hslope : coveringGSlope (k + 1) = 1 / ((k + 1 : ℕ) : ℝ) := by
      unfold coveringGSlope
      have h0 : k + 1 ≠ 0 := by omega
      have h1 : k + 1 ≠ 1 := by omega
      have h2 : k + 1 ≠ 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte]
    rw [hslope]
    ring

/-- **Linear Upper Bound on Lemma 1's Covering Function:**
$G(u) \le u$ for all $u \ge 0$. -/
theorem coveringG_le_self {u : ℝ} (hu : 0 ≤ u) : coveringG u ≤ u := by
  unfold coveringG
  by_cases h0 : u ≤ 0
  · simp [h0, hu]
  · simp only [h0, ↓reduceIte]
    set m := Nat.floor u
    have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu
    have hfrac_nn : 0 ≤ u - (m : ℝ) := by linarith
    have hsum : ∑ j ∈ Finset.range m, coveringGSlope (j + 1) ≤ (m : ℝ) := by
      calc ∑ j ∈ Finset.range m, coveringGSlope (j + 1)
          ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => coveringGSlope_le_one (j + 1))
        _ = (m : ℝ) := by simp
    have htail : (u - (m : ℝ)) * coveringGSlope (m + 1) ≤ u - (m : ℝ) := by
      calc (u - (m : ℝ)) * coveringGSlope (m + 1)
          ≤ (u - (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left (coveringGSlope_le_one _) hfrac_nn
        _ = u - (m : ℝ) := mul_one _
    linarith

lemma coveringG_nat_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    coveringG (m : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [coveringG_one]
  | succ k hk ih =>
    rw [coveringG_nat, Finset.sum_range_succ, ← coveringG_nat]
    have hstep : coveringGSlope (k + 1) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiv_pos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
      have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [ne_of_gt hk1_pos]
          ring
        linarith
      have hslope_le : coveringGSlope (k + 1) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        unfold coveringGSlope
        have h0 : k + 1 ≠ 0 := by omega
        have h1' : k + 1 ≠ 1 := by omega
        simp only [h0, h1', ↓reduceIte]
        split_ifs with h2
        · have : k = 1 := by omega
          subst this; norm_num
        · exact le_rfl
      linarith
    linarith

/-- **Logarithmic Upper Bound on the Concave Covering Function $G$:**
For every real $u \ge 1$, $G(u) \le 1 + \ln u$. -/
theorem coveringG_le_one_add_log {u : ℝ} (hu : 1 ≤ u) :
    coveringG u ≤ 1 + Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hnot0 : ¬ (u ≤ 0) := by linarith
  set m : ℕ := Nat.floor u
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hu)
  have hm_le : (m : ℝ) ≤ u := Nat.floor_le (le_of_lt hu_pos)
  have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  set f : ℝ := u - (m : ℝ)
  have hf0 : 0 ≤ f := by linarith
  have hf1 : f ≤ 1 := by linarith
  have h1mf : 0 ≤ 1 - f := by linarith
  have hG_interp : coveringG u = (1 - f) * coveringG (m : ℝ) + f * coveringG ((m + 1 : ℕ) : ℝ) := by
    have hGm1 : coveringG ((m + 1 : ℕ) : ℝ) = coveringG (m : ℝ) + coveringGSlope (m + 1) := by
      rw [coveringG_nat, Finset.sum_range_succ, ← coveringG_nat]
    rw [hGm1]
    conv_lhs => unfold coveringG
    simp only [hnot0, ↓reduceIte]
    rw [coveringG_nat]
    dsimp only [m, f]
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hconc := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
    (Set.mem_Ioi.mpr hm_pos) (Set.mem_Ioi.mpr hm1_pos) h1mf hf0 (by ring)
  have hcomb : (1 - f) • (m : ℝ) + f • ((m + 1 : ℕ) : ℝ) = u := by
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, f]
    ring
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have h1 := coveringG_nat_le_one_add_log hm_ge1
  have h2 := coveringG_nat_le_one_add_log (show 1 ≤ m + 1 by omega)
  rw [hG_interp]
  nlinarith

/-! ### 2. Analytic Helper Bounds for the $P \ge 18$ Tail -/

private lemma bernoulli_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hstep : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hkx : 0 ≤ (k : ℝ) * x * x := by positivity
    nlinarith

private lemma exp_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_one_gt_27 : (27 / 10 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_nat_gt (n : ℕ) : (27 / 10 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_natCast_mul, mul_one]
  rw [h]
  exact pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27) n

private lemma exp_four_ge_30 : (30 : ℝ) ≤ Real.exp 4 := by
  have h1 : (27 / 10 : ℝ) ^ 4 ≤ Real.exp ((4 : ℕ) : ℝ) := exp_nat_gt 4
  have h2 : (30 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
  have h3 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h3] at h1
  linarith

private lemma exp_seven_ge_1046 : (1046 : ℝ) ≤ Real.exp 7 := by
  have h1 : (27 / 10 : ℝ) ^ 7 ≤ Real.exp ((7 : ℕ) : ℝ) := exp_nat_gt 7
  have h2 : (1046 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
  have h3 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h3] at h1
  linarith

private lemma exp_seventeen_ge_2e7 : (20000000 : ℝ) ≤ Real.exp 17 := by
  have h1 : (27 / 10 : ℝ) ^ 17 ≤ Real.exp ((17 : ℕ) : ℝ) := exp_nat_gt 17
  have h4 : (53 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
  have h16 : (53 : ℝ) ^ 4 ≤ ((27 / 10 : ℝ) ^ 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h4 4
  have h17 : (53 : ℝ) ^ 4 * (27 / 10 : ℝ) ≤ (27 / 10 : ℝ) ^ 17 := by
    have hpow : ((27 / 10 : ℝ) ^ 4) ^ 4 * (27 / 10 : ℝ) = (27 / 10 : ℝ) ^ 17 := by ring
    nlinarith
  have hnum : (20000000 : ℝ) ≤ (53 : ℝ) ^ 4 * (27 / 10 : ℝ) := by norm_num
  have hcast : ((17 : ℕ) : ℝ) = 17 := by norm_num
  rw [hcast] at h1
  linarith

/-- Unified core for the $P \ge 18$ tail, assuming `P - W ≤ U` and that
`P - W ≤ 1 + Real.log U` whenever `W < (5 / 9) * P`. -/
private lemma sfr2_largeP_unified
    {N P ω U o D : ℝ}
    (hP : 18 ≤ P)
    (hN_exp : Real.exp (P - 1) ≤ N)
    (hω0 : 0 ≤ ω)
    (hW_lt : N * ω < P)
    (ho0 : 0 ≤ o)
    (ho_deg : o ≤ ((N - 1) / 2) * ω)
    (hD_U : 2 * U / N ≤ D)
    (ho_U : o ≤ 1 - ω - U / N)
    (hU_ge : P - N * ω ≤ U)
    (hLog : N * ω < (5 / 9 : ℝ) * P → P - N * ω ≤ 1 + Real.log U) :
    let k : ℕ := Nat.floor (N / (10 * P))
    let r : ℝ := 3 / (5 * P)
    let c : ℝ := min (1 / 2 : ℝ) (r * N * ω)
    let s : ℝ := min (1 : ℝ) (2 * r * N * D)
    (P / N) * (1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k) ≤ ω := by
  intro k r c s
  set W : ℝ := N * ω
  set w : ℝ := W / P
  have hP_pos : 0 < P := by linarith
  have he17_num : (20000000 : ℝ) ≤ Real.exp 17 := exp_seventeen_ge_2e7
  set t : ℝ := P - 18
  have ht0 : 0 ≤ t := by linarith
  have hN_quad : 20000000 * (1 + t + t ^ 2 / 2) ≤ N := by
    have hsplit : Real.exp (P - 1) = Real.exp 17 * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have hqt : 1 + t + t ^ 2 / 2 ≤ Real.exp t := exp_ge_quad ht0
    have hqt_nn : 0 ≤ 1 + t + t ^ 2 / 2 := by positivity
    nlinarith
  have hN_pos : 0 < N := by nlinarith
  have hN_ge_22P2 : 22 * P ^ 2 ≤ N := by
    have hP_eq : P = 18 + t := by ring
    rw [hP_eq]
    nlinarith
  have hN_div_10P_ge : 110 ≤ N / (10 * P) := by
    rw [le_div_iff₀ (by positivity)]
    have hP_eq : P = 18 + t := by ring
    nlinarith
  have hk_le : (k : ℝ) ≤ N / (10 * P) := Nat.floor_le (by positivity)
  have hk_gt : N / (10 * P) - 1 < (k : ℝ) := Nat.sub_one_lt_floor (N / (10 * P))
  have hk_ge_11 : N / (11 * P) ≤ (k : ℝ) := by
    have h1 : N / (11 * P) ≤ N / (10 * P) - 1 := by
      have hdiff : N / (10 * P) - N / (11 * P) = N / (110 * P) := by
        field_simp [ne_of_gt hP_pos]; ring
      have hge1 : 1 ≤ N / (110 * P) := by
        rw [le_div_iff₀ (by positivity)]
        have : 110 * P ≤ 22 * P ^ 2 := by nlinarith
        linarith
      linarith
    linarith
  have hk_ge_2P : 2 * P ≤ (k : ℝ) := by
    have : 2 * P ≤ N / (11 * P) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hk_pos : 1 ≤ k := by
    have h1 : (1 : ℝ) < (k : ℝ) := by linarith
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at h1
    norm_num at h1
  -- Express target in terms of w = W / P
  have hw0 : 0 ≤ w := by positivity
  have hw_lt1 : w < 1 := by
    dsimp only [w]
    rw [div_lt_one hP_pos]
    exact hW_lt
  have hω_lt1 : ω < 1 := by
    have hP_lt_N : P < N := by nlinarith
    have : N * ω < N := by linarith
    nlinarith
  have hω_le1 : ω ≤ 1 := le_of_lt hω_lt1
  have hU_pos : 0 < U := by linarith
  have ho_le_1mω : o ≤ 1 - ω := by
    have : 0 ≤ U / N := by positivity
    linarith
  have ho_le1 : o ≤ 1 := by linarith
  have hok_nn : 0 ≤ o ^ k := pow_nonneg ho0 k
  have hok_le_1mωk : o ^ k ≤ (1 - ω) ^ k := pow_le_pow_left₀ ho0 ho_le_1mω k
  have hok_le1 : o ^ k ≤ 1 := pow_le_one₀ ho0 ho_le1
  have hbern : 1 - w / 10 ≤ (1 - ω) ^ k := by
    have hb := bernoulli_sub hω0 hω_le1 k
    have hkω : (k : ℝ) * ω ≤ w / 10 := by
      have h1 : (k : ℝ) * ω ≤ (N / (10 * P)) * ω :=
        mul_le_mul_of_nonneg_right hk_le hω0
      have h2 : (N / (10 * P)) * ω = w / 10 := by
        dsimp only [w, W]; field_simp [ne_of_gt hP_pos]
      linarith
    linarith
  have hc_eq : c = min (1 / 2 : ℝ) ((3 / 5 : ℝ) * w) := by
    dsimp only [c, r, w, W]
    congr 1
    field_simp [ne_of_gt hP_pos]
  have hc0 : 0 ≤ c := by rw [hc_eq]; exact le_min (by norm_num) (by positivity)
  have hc_le : c ≤ 1 / 2 := min_le_left _ _
  -- Reduce goal to B ≤ w
  suffices hB : 1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k ≤ w by
    have hω_eq : ω = (P / N) * w := by
      dsimp only [w, W]; field_simp [ne_of_gt hN_pos, ne_of_gt hP_pos]
    conv_rhs => rw [hω_eq]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  -- Case split on s < 1 vs s = 1
  by_cases hs : s < 1
  · -- Case 1: s < 1
    have hs_val : s = 2 * r * N * D := by
      dsimp only [s] at hs ⊢
      by_contra hne
      have hge : 1 ≤ 2 * r * N * D := by
        by_contra hlt; push Not at hlt
        exact hne (min_eq_right (le_of_lt hlt))
      have : min (1 : ℝ) (2 * r * N * D) = 1 := min_eq_left hge
      linarith
    have hs_half : (6 / 5 : ℝ) * (1 - w) ≤ s / 2 := by
      have hND : 2 * U ≤ N * D := by
        have := mul_le_mul_of_nonneg_left hD_U (le_of_lt hN_pos)
        have hcancel : N * (2 * U / N) = 2 * U := by field_simp [ne_of_gt hN_pos]
        linarith
      have hU_w : P * (1 - w) ≤ U := by
        have : P * (1 - w) = P - W := by dsimp only [w]; field_simp [ne_of_gt hP_pos]
        linarith
      rw [hs_val]
      have hrND : 2 * r * N * D / 2 = 3 * (N * D) / (5 * P) := by
        dsimp only [r]; field_simp [ne_of_gt hP_pos]
      rw [hrND]
      have h1 : (6 / 5 : ℝ) * (1 - w) = 3 * (2 * (P * (1 - w))) / (5 * P) := by
        field_simp [ne_of_gt hP_pos]; ring
      rw [h1]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have h1mB : (s / 2) * (1 - ω) ^ k ≤
        (1 - ω) ^ k * (1 - c) - (1 - s / 2 - c) * o ^ k := by
      by_cases hsign : 0 ≤ 1 - s / 2 - c
      · have hmul : (1 - s / 2 - c) * o ^ k ≤ (1 - s / 2 - c) * (1 - ω) ^ k :=
          mul_le_mul_of_nonneg_left hok_le_1mωk hsign
        linarith
      · push Not at hsign
        have hneg : (1 - s / 2 - c) * o ^ k ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsign) hok_nn
        have h1mωk_nn : 0 ≤ (1 - ω) ^ k := pow_nonneg (by linarith) k
        have hsc : s / 2 ≤ 1 - c := by linarith
        nlinarith
    have h1mw_nn : 0 ≤ 1 - w := by linarith
    have hbern9 : (9 / 10 : ℝ) ≤ (1 - ω) ^ k := by linarith
    have hprod : 1 - w ≤ (s / 2) * (1 - ω) ^ k := by nlinarith
    linarith
  · -- Case 2: s = 1
    have hs1 : s = 1 := le_antisymm (min_le_left _ _) (le_of_not_gt hs)
    rw [hs1]
    have hB_upper : 1 - (1 - ω) ^ k * (1 - c) + (1 - 1 / 2 - c) * o ^ k ≤
        w / 10 + c + (1 / 2 - c) * o ^ k := by
      have h1mc : 0 ≤ 1 - c := by linarith
      have hmul : (1 - w / 10) * (1 - c) ≤ (1 - ω) ^ k * (1 - c) :=
        mul_le_mul_of_nonneg_right hbern h1mc
      nlinarith
    by_cases hw59 : 5 / 9 ≤ w
    · -- Subcases 2a & 2b combined: w ≥ 5/9
      have hhalfmc : 0 ≤ 1 / 2 - c := by linarith
      have hterm : (1 / 2 - c) * o ^ k ≤ 1 / 2 - c := by
        calc (1 / 2 - c) * o ^ k ≤ (1 / 2 - c) * 1 := mul_le_mul_of_nonneg_left hok_le1 hhalfmc
          _ = 1 / 2 - c := mul_one _
      linarith
    · push Not at hw59
      have hc_val : c = (3 / 5 : ℝ) * w := by
        rw [hc_eq]
        exact min_eq_right (by linarith)
      have hneed : (1 / 2 : ℝ) * o ^ k ≤ (3 / 10 : ℝ) * w →
          w / 10 + c + (1 / 2 - c) * o ^ k ≤ w := by
        intro h
        rw [hc_val]
        nlinarith
      apply le_trans hB_upper (hneed _)
      by_cases hW1 : 1 ≤ W
      · -- Subcase 2c: w < 5/9 and W ≥ 1
        have hW_lt59 : W < (5 / 9 : ℝ) * P := by
          have : w * P < (5 / 9 : ℝ) * P := mul_lt_mul_of_pos_right hw59 hP_pos
          have hwP : w * P = W := div_mul_cancel₀ W (ne_of_gt hP_pos)
          linarith
        have hlogU := hLog hW_lt59
        have hU_exp : Real.exp ((4 / 9 : ℝ) * P - 1) ≤ U := by
          have hle : (4 / 9 : ℝ) * P - 1 ≤ Real.log U := by linarith
          calc Real.exp ((4 / 9 : ℝ) * P - 1)
              ≤ Real.exp (Real.log U) := Real.exp_le_exp.mpr hle
            _ = U := Real.exp_log hU_pos
        have ho_exp : o ≤ Real.exp (-(U / N)) := by
          have h1 := Real.add_one_le_exp (-(U / N))
          linarith
        have hok_exp : o ^ k ≤ Real.exp (-((k : ℝ) * U / N)) := by
          calc o ^ k
              ≤ (Real.exp (-(U / N))) ^ k := pow_le_pow_left₀ ho0 ho_exp k
            _ = Real.exp ((k : ℝ) * -(U / N)) := (Real.exp_natCast_mul k (-(U / N))).symm
            _ = Real.exp (-((k : ℝ) * U / N)) := by congr 1; ring
        have hlog30 : Real.log (5 * P / 3) ≤ 4 + t / 18 := by
          have hsplit : 5 * P / 3 = 30 * (P / 18) := by ring
          rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
          have h30 : Real.log 30 ≤ 4 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            exact exp_four_ge_30
          have hP18 : Real.log (P / 18) ≤ P / 18 - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have ht18 : P / 18 - 1 = t / 18 := by dsimp only [t]; ring
          linarith
        have hkUN_ge : 4 + t / 18 ≤ (k : ℝ) * U / N := by
          have he7 : (1046 : ℝ) ≤ Real.exp 7 := exp_seven_ge_1046
          have hU_quad : 1046 * (1 + (4 / 9 : ℝ) * t + ((4 / 9 : ℝ) * t) ^ 2 / 2) ≤ U := by
            have hsplit : Real.exp ((4 / 9 : ℝ) * P - 1) =
                Real.exp 7 * Real.exp ((4 / 9 : ℝ) * t) := by
              rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
            have hqt : 1 + (4 / 9 : ℝ) * t + ((4 / 9 : ℝ) * t) ^ 2 / 2 ≤
                Real.exp ((4 / 9 : ℝ) * t) := exp_ge_quad (by positivity)
            have hqt_nn : 0 ≤ 1 + (4 / 9 : ℝ) * t + ((4 / 9 : ℝ) * t) ^ 2 / 2 := by positivity
            rw [hsplit] at hU_exp
            have hmul : 1046 * (1 + (4 / 9 : ℝ) * t + ((4 / 9 : ℝ) * t) ^ 2 / 2) ≤
                Real.exp 7 * Real.exp ((4 / 9 : ℝ) * t) :=
              mul_le_mul he7 hqt hqt_nn (le_of_lt (Real.exp_pos 7))
            exact le_trans hmul hU_exp
          have hstep1 : U / (11 * P) ≤ (k : ℝ) * U / N := by
            have h1 : (N / (11 * P)) * U ≤ (k : ℝ) * U :=
              mul_le_mul_of_nonneg_right hk_ge_11 (le_of_lt hU_pos)
            have h2 : (N / (11 * P)) * U / N = U / (11 * P) := by
              field_simp [ne_of_gt hN_pos, ne_of_gt hP_pos]
            calc U / (11 * P)
                = (N / (11 * P)) * U / N := h2.symm
              _ ≤ (k : ℝ) * U / N := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
          have hstep2 : 4 + t / 18 ≤ U / (11 * P) := by
            rw [le_div_iff₀ (by positivity)]
            have hP_eq : P = 18 + t := by ring
            rw [hP_eq]
            nlinarith only [hU_quad, ht0]
          linarith only [hstep1, hstep2]
        have hok_le_35P : o ^ k ≤ 3 / (5 * P) := by
          calc o ^ k
              ≤ Real.exp (-((k : ℝ) * U / N)) := hok_exp
            _ ≤ Real.exp (-Real.log (5 * P / 3)) :=
                Real.exp_le_exp.mpr (by linarith only [hlog30, hkUN_ge])
            _ = (5 * P / 3)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = 3 / (5 * P) := by field_simp [ne_of_gt hP_pos]
        have h310w : 3 / (10 * P) ≤ (3 / 10 : ℝ) * w := by
          dsimp only [w]
          have : 3 / (10 * P) = (3 / 10 : ℝ) * (1 / P) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW1 (le_of_lt hP_pos))
            (by norm_num)
        have hhalf_eq : (1 / 2 : ℝ) * (3 / (5 * P)) = 3 / (10 * P) := by ring
        linarith only [hok_le_35P, h310w, hhalf_eq]
      · -- Subcase 2d: w < 5/9 and W < 1
        push Not at hW1
        have ho_le_halfW : o ≤ W / 2 := by
          have h1 : ((N - 1) / 2) * ω ≤ (N / 2) * ω := by linarith only [hω0]
          have h2 : (N / 2) * ω = W / 2 := by dsimp only [W]; ring
          linarith only [ho_deg, h1, h2]
        have hok_pow : o ^ k ≤ (1 / 2 : ℝ) ^ k * W := by
          have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          conv_lhs => rw [hk_eq, pow_succ]
          conv_rhs => rw [hk_eq, pow_succ]
          have hpow : o ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
            pow_le_pow_left₀ ho0 (by linarith only [ho_le_halfW, hW1]) (k - 1)
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
          have hmul : o ^ (k - 1) * o ≤ (1 / 2 : ℝ) ^ (k - 1) * (W / 2) :=
            mul_le_mul hpow ho_le_halfW ho0 hpow_nn
          have hrhs_eq : (1 / 2 : ℝ) ^ (k - 1) * (W / 2) = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) * W := by
            ring
          linarith only [hmul, hrhs_eq]
        have h2k_ge : (5 * P / 3 : ℝ) ≤ (2 : ℝ) ^ k := by
          have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := k))
          linarith only [hnat, hk_ge_2P, hP_pos]
        have hhalfk_le : (1 / 2 : ℝ) ^ k ≤ 3 / (5 * P) := by
          rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [h2k_ge]
        have hW_nn : 0 ≤ W := by positivity
        have h1 : (1 / 2 : ℝ) ^ k * W ≤ (3 / (5 * P)) * W :=
          mul_le_mul_of_nonneg_right hhalfk_le hW_nn
        have h2 : (1 / 2 : ℝ) * ((3 / (5 * P)) * W) = (3 / 10 : ℝ) * w := by
          dsimp only [w]; field_simp [ne_of_gt hP_pos]; ring
        linarith only [hok_pow, h1, h2]

/-- **Asymptotic Regular-Graph `SFR₂` Bound for $P \ge 18$ (Logarithmic Form):**
Given $N \ge 6$, $P \ge 18$, $N \ge e^{P-1}$, $k = \lfloor N / (10 P) \rfloor$, $r = 3 / (5 P)$,
and any row parameters $(\omega, U, o, D)$ with $0 \le N\omega < P$, $0 < U$, $0 \le o$,
$2 - D \le N\omega$, $o \le \frac{N-1}{2}\omega$, $D \ge 2 U / N$, $o \le 1 - \omega - U / N$,
and $P - N\omega \le 1 + \ln U$, the exact single-term `SFR₂` inequality holds:
$$\frac{P}{N}\bigl(1 - (1 - \omega)^k (1 - c) + (1 - s/2 - c) o^k\bigr) \le \omega,$$
where $c = \min(\tfrac{1}{2}, r N \omega)$ and $s = \min(1, 2 r N D)$. -/
theorem sfr2_largeP_core
    {N P ω U o D : ℝ}
    (_hN : 6 ≤ N) (hP : 18 ≤ P) (hN_exp : Real.exp (P - 1) ≤ N)
    (hω0 : 0 ≤ ω) (hW_lt : N * ω < P)
    (hU_pos : 0 < U) (ho0 : 0 ≤ o)
    (_hL1 : 2 - D ≤ N * ω)
    (ho_deg : o ≤ ((N - 1) / 2) * ω)
    (hD_U : 2 * U / N ≤ D)
    (ho_U : o ≤ 1 - ω - U / N)
    (hLog : P - N * ω ≤ 1 + Real.log U) :
    let k : ℕ := Nat.floor (N / (10 * P))
    let r : ℝ := 3 / (5 * P)
    let c : ℝ := min (1 / 2 : ℝ) (r * N * ω)
    let s : ℝ := min (1 : ℝ) (2 * r * N * D)
    (P / N) * (1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k) ≤ ω := by
  have hU_ge : P - N * ω ≤ U := by
    have := Real.log_le_sub_one_of_pos hU_pos
    linarith
  exact sfr2_largeP_unified hP hN_exp hω0 hW_lt ho0 ho_deg hD_U ho_U hU_ge (fun _ => hLog)

/-- **Asymptotic Regular-Graph `SFR₂` Bound directly from $G(U)$:**
Under the exact Lemma 1 covering inequality $P - N\omega \le G(U)$ (for any $U \ge 0$),
the single-term `SFR₂` inequality holds unconditionally for all $P \ge 18$ and $N \ge e^{P-1}$. -/
theorem sfr2_largeP_of_coveringG
    {N P ω U o D : ℝ}
    (_hN : 6 ≤ N) (hP : 18 ≤ P) (hN_exp : Real.exp (P - 1) ≤ N)
    (hω0 : 0 ≤ ω) (hW_lt : N * ω < P)
    (hU0 : 0 ≤ U) (ho0 : 0 ≤ o)
    (_hL1 : 2 - D ≤ N * ω)
    (ho_deg : o ≤ ((N - 1) / 2) * ω)
    (hD_U : 2 * U / N ≤ D)
    (ho_U : o ≤ 1 - ω - U / N)
    (hG : P - N * ω ≤ coveringG U) :
    let k : ℕ := Nat.floor (N / (10 * P))
    let r : ℝ := 3 / (5 * P)
    let c : ℝ := min (1 / 2 : ℝ) (r * N * ω)
    let s : ℝ := min (1 : ℝ) (2 * r * N * D)
    (P / N) * (1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k) ≤ ω := by
  have hU_ge : P - N * ω ≤ U := le_trans hG (coveringG_le_self hU0)
  have hLog : N * ω < (5 / 9 : ℝ) * P → P - N * ω ≤ 1 + Real.log U := by
    intro hlt
    have hU1 : 1 ≤ U := by linarith
    exact le_trans hG (coveringG_le_one_add_log hU1)
  exact sfr2_largeP_unified hP hN_exp hω0 hW_lt ho0 ho_deg hD_U ho_U hU_ge hLog

end BHK2
