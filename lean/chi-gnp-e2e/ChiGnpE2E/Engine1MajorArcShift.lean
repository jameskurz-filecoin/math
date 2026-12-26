module

public import ChiGnpE2E.Engine1MajorArcCore

/-!
# Engine 1: Single-Column Variance Shift, Piece-I Stripped CF, `α*` Existence, & Summed Variance Shift

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Modular continuation of `ChiGnpE2E.Engine1MajorArcCore`:
1. `tiltedCol_var_shift_of_setup`: exact Krawtchouk–Walsh variance shift
   `|(σ̃2 - σ2W) - 4 * h * x^2 * (1 - x)^2 * C(b, 2)| ≤ ...`.
2. `tiltedCol_stripCF_diff_le`: zero-`Complex.log` 3rd-order Gaussian-stripped CF perturbation (Piece I).
3. `exists_engine1_alpha_star`: IVT existence of `α* ∈ [-2 t μ_i, 2 t μ_i]` with `∑_j μ̃_j(α*) = a_i`.
4. `engine1_variance_shift_le`: summed variance shift `Σ̃_i - Σ_i`, `|√(Σ_i/Σ̃_i) - 1|`,
   and exact `-(1/2) log(Σ̃_i / Σ_i)` cancellation.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real Complex MeasureTheory

namespace ChiGnpE2E

/-! ### Part 1: Single-Column Variance Shift (`tiltedCol_var_shift_of_setup`) -/

set_option maxHeartbeats 400000 in
/-- Single-column variance shift bound from `Engine1ColSetup`. -/
public theorem tiltedCol_var_shift_of_setup {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail : ℝ}
    (S : Engine1ColSetup b x t h δ_lin α R_star M_A μ_i τ_tail) :
    let p := tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α
    let μ_til : ℝ := ∑ m ∈ range (b + 1), p m * (m : ℝ)
    let σ2_til : ℝ := ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 2
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    let σ2W : ℝ := (b : ℝ) * S.x_til * (1 - S.x_til)
    |(σ2_til - σ2W) - 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)|
      ≤ 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 1000 * t ^ 2 * μ_i ^ 2 * σ2
        + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail := by
  intro p μ_til σ2_til σ2 σ2W
  have hx1 : x < 1 := by linarith [S.hx45]
  have h1x_pos : 0 < 1 - x := by linarith
  have h1xt_pos : 0 < 1 - S.x_til := by linarith [S.hxt1]
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; have := S.hx0; positivity
  have hσ2W_nn : 0 ≤ σ2W := by dsimp only [σ2W]; have := S.hxt0; positivity
  have hσ2_le_μ : σ2 ≤ μ_i := by
    dsimp only [σ2]
    have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg S.hx0.le (Nat.cast_nonneg b)
    nlinarith only [S.hμ_ge, hxb, S.hx0, hx1]
  have hσ2W_le : σ2W ≤ (121 / 100 : ℝ) * σ2 := by
    have h1 := mul_le_mul_of_nonneg_left S.hxt1xt_le (Nat.cast_nonneg b)
    dsimp only [σ2W, σ2]; linarith only [h1]
  have hσ2W_le_μ : σ2W ≤ (121 / 100 : ℝ) * μ_i := by linarith only [hσ2W_le, hσ2_le_μ]
  have hC2_le_μ2 : x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ μ_i ^ 2 := by
    rw [choose_two_cast]
    have hb2 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 := by nlinarith only [S.hb_ge1]
    have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
    have h2 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
      have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg S.hx0.le (Nat.cast_nonneg b)
      nlinarith only [S.hμ_ge, hxb, S.hx0, hx1]
    have h3 := pow_le_pow_left₀ (by have := S.hx0; positivity) h2 2
    linarith only [h1, h3, show (x * (1 - x) * (b : ℝ)) ^ 2 = x ^ 2 * (1 - x) ^ 2 * (b : ℝ) ^ 2 by ring]
  set S_core : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
  set S_tail : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|)
  have hsplit_fn : ∀ f : ℕ → ℝ, ∑ m ∈ range (b + 1), f m = (∑ m ∈ S_core, f m) + (∑ m ∈ S_tail, f m) := fun f => by
    have h1 := (Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star) f).symm
    have h2 : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star) = S_tail := by
      ext m; simp [S_tail, not_le]
    rw [h1, h2]
  have hpmf_W_nn : ∀ m, 0 ≤ binomPMF b S.x_til m := fun m => by unfold binomPMF; have := S.hxt0; positivity
  have hp_nn : ∀ m, 0 ≤ p m := fun m => tiltedColPMF_nonneg b S.hx0 hx1 _ α m
  have hp_sum : ∑ m ∈ range (b + 1), p m = 1 := tiltedColPMF_sum_eq_one b S.hx0 hx1 _ α
  have hZ_W_pos : 0 < S.Z_W := by linarith only [S.hZW_half]
  have hinv_le : 1 / S.Z_W ≤ 2 := by rw [div_le_iff₀ hZ_W_pos]; linarith only [S.hZW_half]
  have hZW1 : |S.Z_W - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [S.hZW_half, S.hZW_two]
  have hz_b : ∀ m ∈ range (b + 1), |(m : ℝ) - S.x_til * (b : ℝ)| ≤ (b : ℝ) := fun m hm => by
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_le]; constructor <;> nlinarith only [hmb, S.hxt0, S.hxt1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), S.hb_ge1]
  have hz2_b : ∀ m ∈ range (b + 1), ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 ≤ (b : ℝ) ^ 2 := fun m hm => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_b m hm) 2
  -- Bias-variance identity: `σ2_til - σ2W = ∑ (p - W) Z_W^2 - Δμ^2`.
  set Δμ : ℝ := μ_til - S.x_til * (b : ℝ)
  have hbias_var : σ2_til - σ2W
      = (∑ m ∈ range (b + 1), (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - Δμ ^ 2 := by
    have h1 : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 = σ2_til + Δμ ^ 2 := by
      have hsp : ∀ m : ℕ, p m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
          = p m * ((m : ℝ) - μ_til) ^ 2 + (2 * Δμ) * (p m * (m : ℝ))
            - (2 * Δμ * μ_til) * p m + Δμ ^ 2 * p m := fun m => by dsimp only [Δμ]; ring
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
      change σ2_til + 2 * Δμ * μ_til - 2 * Δμ * μ_til * 1 + Δμ ^ 2 * 1 = σ2_til + Δμ ^ 2
      ring
    have h2 : ∑ m ∈ range (b + 1), (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
        = (∑ m ∈ range (b + 1), p m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - σ2W := by
      have hsp : ∀ m : ℕ, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
          = p m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 - binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 :=
        fun m => by ring
      simp_rw [hsp, Finset.sum_sub_distrib, binom_central_pow_2]; dsimp only [σ2W]
    linarith only [h1, h2]
  -- Bound `Δμ^2 ≤ |Δμ|` using `tiltedCol_mean_shift_of_setup`.
  have hΔμ_bd : |Δμ| ≤ 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
      + 500 * t ^ 2 * μ_i ^ 2 * σ2 + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail :=
    tiltedCol_mean_shift_of_setup S
  have hΔμ_le1 : |Δμ| ≤ 1 := by
    have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [S.hμ_nn]), Real.sqrt_nonneg (1 + μ_i), S.hμ_nn]
    have ha : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ 1 / 10 := by
      have h1 : t ^ 2 * (1 + μ_i) * μ_i ^ 2 ≤ (1 / 10000 : ℝ) * (1 / 10000 : ℝ) + (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
        have hp1 := mul_le_mul S.ht1 S.htμ2 (by have := S.ht0; positivity) (by norm_num)
        have hp2 := mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
        linarith only [hp1, hp2, show t ^ 2 * (1 + μ_i) * μ_i ^ 2 = t * (t * μ_i ^ 2) + (t * μ_i) * (t * μ_i ^ 2) by ring]
      have h2 := mul_le_mul hsr hC2_le_μ2 (by positivity) (by linarith only [S.hμ_nn])
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 5000 * t ^ 2 by positivity)
      linarith only [h1, h3,
        show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))) by ring,
        show 5000 * t ^ 2 * ((1 + μ_i) * μ_i ^ 2) = 5000 * (t ^ 2 * (1 + μ_i) * μ_i ^ 2) by ring]
    have hb' : 500 * t ^ 2 * μ_i ^ 2 * σ2 ≤ 1 / 10 := by
      have h1 := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ 500 * t ^ 2 * μ_i ^ 2 by positivity)
      have h2 := mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
      linarith only [h1, h2,
        show 500 * t ^ 2 * μ_i ^ 2 * μ_i = 500 * ((t * μ_i) * (t * μ_i ^ 2)) by ring]
    have hc' : 30 * ((b : ℝ) ^ 3 + 1) * τ_tail ≤ 1 / 10 := by
      have hb34 : (b : ℝ) ^ 3 + 1 ≤ 2 * ((b : ℝ) ^ 4 + 1) := by
        nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb34 (by norm_num : (0 : ℝ) ≤ 30)) S.hτ_nn
      linarith only [h1, S.hτ_small]
    linarith only [hΔμ_bd, ha, hb', hc']
  have hΔμ_sq : Δμ ^ 2 ≤ 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
      + 500 * t ^ 2 * μ_i ^ 2 * σ2 + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
    have hsq_le : Δμ ^ 2 ≤ |Δμ| := by
      rw [← sq_abs]; nlinarith only [hΔμ_le1, abs_nonneg Δμ]
    have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [S.hμ_nn]), Real.sqrt_nonneg (1 + μ_i), S.hμ_nn]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr (show 0 ≤ x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by positivity))
      (show 0 ≤ 5000 * t ^ 2 by positivity)
    linarith only [hsq_le, hΔμ_bd, h1,
      show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))) by ring,
      show 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          = 5000 * t ^ 2 * ((1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))) by ring]
  -- Split `∑ (p - W) Z_W^2` into `S_core + S_tail`.
  have hp_sub_W_core : ∀ m ∈ S_core,
      p m - binomPMF b S.x_til m
        = (1 / S.Z_W) * (binomPMF b S.x_til m * S.H m + binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m)
            - (S.Z_W - 1) * binomPMF b S.x_til m) := fun m hm => by
    dsimp only [p]; rw [S.hp_core m hm]; field_simp [hZ_W_pos.ne']; ring
  have htail_v : |∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
      ≤ 3 * (b : ℝ) ^ 2 * τ_tail := by
    calc |∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
        ≤ ∑ m ∈ S_tail, |(p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S_tail, (p m + binomPMF b S.x_til m) * (b : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ((m : ℝ) - S.x_til * (b : ℝ)))]
          have hpm : |p m - binomPMF b S.x_til m| ≤ p m + binomPMF b S.x_til m := by
            rw [abs_le]; constructor <;> linarith only [hp_nn m, hpmf_W_nn m]
          exact mul_le_mul hpm (hz2_b m (Finset.mem_filter.mp hm).1) (sq_nonneg _) (add_nonneg (hp_nn m) (hpmf_W_nn m))
      _ = (b : ℝ) ^ 2 * ((∑ m ∈ S_tail, p m) + (∑ m ∈ S_tail, binomPMF b S.x_til m)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, mul_comm]
      _ ≤ 3 * (b : ℝ) ^ 2 * τ_tail := by nlinarith only [S.htail_p, S.htail_W, sq_nonneg (b : ℝ)]
  -- Core expansion: `E_W[H Z_W^2] = 4 h x_til^2 (1 - x_til)^2 C(b, 2) + L (1 - 2 x_til) σ2W`.
  set M_W : ℝ := 4 * h * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ)
  set M_0 : ℝ := 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
  have hHZ2_all : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
      = M_W + S.L * (1 - 2 * S.x_til) * σ2W := by
    have hsp : ∀ m : ℕ, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
        = h * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 * kwQ b S.x_til m)
          + S.L * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 3) := fun m => by rw [S.hH_eq m]; ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binom_cov_Ysq_Q_exact, ← choose_two_cast, binom_central_pow_3]
    dsimp only [M_W, σ2W]; ring
  have hcore_id : (∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - M_0
      = (M_W - M_0) + (1 / S.Z_W - 1) * M_W
        + (1 / S.Z_W) * (S.L * (1 - 2 * S.x_til) * σ2W
            - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
            + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
            - (S.Z_W - 1) * σ2W
            + (S.Z_W - 1) * (∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)) := by
    have h1 : ∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
        = (1 / S.Z_W) * ((∑ m ∈ S_core, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
            + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
            - (S.Z_W - 1) * (∑ m ∈ S_core, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)) := by
      have hcongr : ∀ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
          = (1 / S.Z_W) * (binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
              + binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
              - (S.Z_W - 1) * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)) := fun m hm => by
        rw [hp_sub_W_core m hm]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hHZ2_core : ∑ m ∈ S_core, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
        = M_W + S.L * (1 - 2 * S.x_til) * σ2W
          - ∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 := by
      have hsp := hsplit_fn (fun m => binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      rw [hHZ2_all] at hsp; linarith only [hsp]
    have hZ2_core : ∑ m ∈ S_core, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
        = σ2W - ∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 := by
      have hsp := hsplit_fn (fun m => binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      rw [binom_central_pow_2] at hsp; linarith only [hsp]
    rw [h1, hHZ2_core, hZ2_core]; ring
  -- Bound each piece cleanly.
  have hMW_diff : |M_W - M_0| ≤ 200 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
    have hfac : M_W - M_0 = 4 * h * (b.choose 2 : ℝ) * (S.x_til * (1 - S.x_til) + x * (1 - x))
        * ((S.x_til - x) * (1 - x - S.x_til)) := by dsimp only [M_W, M_0]; ring
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_four, abs_of_pos S.hh0,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by have := S.hx0; have := S.hxt0; positivity)]
    have hsum_x : S.x_til * (1 - S.x_til) + x * (1 - x) ≤ (221 / 100 : ℝ) * (x * (1 - x)) := by
      linarith only [S.hxt1xt_le]
    have h1xx : |1 - x - S.x_til| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [S.hx0, hx1, S.hxt0, S.hxt1]
    have hprod1 : |S.x_til - x| * |1 - x - S.x_til| ≤ 12 * t * μ_i * x * (1 - x) := by
      have := mul_le_mul S.hxt_diff h1xx (abs_nonneg _) (by have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity)
      linarith only [this]
    have hprod2 := mul_le_mul hsum_x hprod1 (by have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity) (by have := S.hx0; positivity)
    have h4h : 4 * h * (b.choose 2 : ℝ) ≤ 6 * t * (b.choose 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show 4 * h ≤ 6 * t by linarith only [S.hh_le]) (Nat.cast_nonneg (b.choose 2))
      linarith only [this]
    have hprod3 := mul_le_mul h4h hprod2 (by have := S.hxt0; have := S.hx0; have := S.ht0; have := S.hμ_nn; positivity) (by have := S.ht0; positivity)
    have hnn : 0 ≤ t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.ht0; have := S.hμ_nn; positivity
    linarith only [hprod3, hnn,
      show 6 * t * (b.choose 2 : ℝ) * ((221 / 100 : ℝ) * (x * (1 - x)) * (12 * t * μ_i * x * (1 - x)))
          = (15912 / 100 : ℝ) * (t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring,
      show 200 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          = 200 * (t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
  have hMW_le : M_W ≤ 9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
    have hsqx : S.x_til ^ 2 * (1 - S.x_til) ^ 2 ≤ (3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2) := by
      have h1' := pow_le_pow_left₀ (by have := S.hxt0; positivity) S.hxt1xt_le 2
      rw [mul_pow, mul_pow, mul_pow] at h1'
      have hnn : 0 ≤ x ^ 2 * (1 - x) ^ 2 := by positivity
      nlinarith only [h1', hnn]
    have h4h : 4 * h ≤ 6 * t := by linarith only [S.hh_le]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul h4h hsqx (by positivity) (by have := S.ht0; positivity))
      (Nat.cast_nonneg (b.choose 2))
    dsimp only [M_W]
    linarith only [hm,
      show 4 * h * (S.x_til ^ 2 * (1 - S.x_til) ^ 2) * (b.choose 2 : ℝ)
          = 4 * h * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ) by ring,
      show 6 * t * ((3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2)) * (b.choose 2 : ℝ)
          = 9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
  have hεH_le_tμ : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2 ≤ 35 * t ^ 2 * μ_i ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hC2_le_μ2 (show 0 ≤ 30 * t ^ 2 by positivity)
    have h2 : 4000 * t ^ 4 * μ_i ^ 4 * σ2 ≤ 5 * t ^ 2 * μ_i ^ 2 := by
      have h2a := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ 4000 * t ^ 4 * μ_i ^ 4 by positivity)
      have h2b : t ^ 2 * μ_i ^ 3 ≤ (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
        rw [show t ^ 2 * μ_i ^ 3 = (t * μ_i) * (t * μ_i ^ 2) by ring]
        exact mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
      have h2c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2b (by norm_num : (0 : ℝ) ≤ 4000))
        (show 0 ≤ t ^ 2 * μ_i ^ 2 by positivity)
      have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 := by positivity
      linarith only [h2a, h2c, hnn,
        show 4000 * t ^ 4 * μ_i ^ 4 * μ_i = 4000 * (t ^ 2 * μ_i ^ 3) * (t ^ 2 * μ_i ^ 2) by ring]
    linarith only [S.hEW_H2, h1, h2,
      show 30 * t ^ 2 * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
          = 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
  have hZW_MW : |(1 / S.Z_W - 1) * M_W|
      ≤ 10 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + ((b : ℝ) ^ 2 + 1) * τ_tail := by
    have h1 : |1 / S.Z_W - 1| ≤ 2 * |S.Z_W - 1| := by
      rw [show (1 / S.Z_W - 1 : ℝ) = -(S.Z_W - 1) / S.Z_W by field_simp [hZ_W_pos.ne']; ring, abs_div, abs_neg,
          abs_of_pos hZ_W_pos, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    have hZW_crude : |S.Z_W - 1| ≤ 70 * t ^ 2 * μ_i ^ 2 + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
      linarith only [S.hZW_diff, hεH_le_tμ]
    have hMW_nn : 0 ≤ M_W := by dsimp only [M_W]; have := S.hh0; positivity
    rw [abs_mul, abs_of_nonneg hMW_nn]
    have h1' : |1 / S.Z_W - 1| ≤ 2 * (70 * t ^ 2 * μ_i ^ 2 + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail) := by
      linarith only [h1, hZW_crude]
    have hm := mul_le_mul h1' hMW_le hMW_nn (by have := S.hτ_nn; positivity)
    have h1a : 140 * t ^ 2 * μ_i ^ 2 * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
        ≤ 10 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.htμ (by norm_num : (0 : ℝ) ≤ 1260))
        (show 0 ≤ t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by have := S.hμ_nn; positivity)
      have hnn : 0 ≤ t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.hμ_nn; positivity
      linarith only [h1', hnn,
        show 140 * t ^ 2 * μ_i ^ 2 * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
            = 1260 * (t * μ_i) * (t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
    have h1b : 16 * ((b : ℝ) ^ 2 + 1) * τ_tail * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
        ≤ ((b : ℝ) ^ 2 + 1) * τ_tail := by
      have h2' : 9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ 9 / 10000 := by
        have := mul_le_mul_of_nonneg_left hC2_le_μ2 (show 0 ≤ 9 * t by have := S.ht0; positivity)
        linarith only [this, S.htμ2,
          show 9 * t * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) = 9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
      have h3' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 16 * ((b : ℝ) ^ 2 + 1) * τ_tail by have := S.hτ_nn; positivity)
      have hnn : 0 ≤ ((b : ℝ) ^ 2 + 1) * τ_tail := by have := S.hτ_nn; positivity
      linarith only [h3', hnn]
    linarith only [hm, h1a, h1b,
      show (2 * (70 * t ^ 2 * μ_i ^ 2 + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail)) * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
          = 140 * t ^ 2 * μ_i ^ 2 * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
            + 16 * ((b : ℝ) ^ 2 + 1) * τ_tail * (9 * t * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
  have hLσ : |S.L * (1 - 2 * S.x_til) * σ2W| ≤ 45 * t ^ 2 * μ_i ^ 2 * σ2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hσ2W_nn]
    have h12 : |1 - 2 * S.x_til| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [S.hxt0, S.hxt1]
    have h1 := mul_le_mul S.hL_abs h12 (abs_nonneg _) (by have := S.ht0; have := S.hμ_nn; positivity)
    have h2 := mul_le_mul (by linarith only [h1] : |S.L| * |1 - 2 * S.x_til| ≤ 36 * t ^ 2 * μ_i ^ 2) hσ2W_le hσ2W_nn
      (by have := S.ht0; have := S.hμ_nn; positivity)
    have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
    linarith only [h2, hnn,
      show 36 * t ^ 2 * μ_i ^ 2 * ((121 / 100 : ℝ) * σ2) = (4356 / 100 : ℝ) * (t ^ 2 * μ_i ^ 2 * σ2) by ring,
      show 45 * t ^ 2 * μ_i ^ 2 * σ2 = 45 * (t ^ 2 * μ_i ^ 2 * σ2) by ring]
  have hZWσ : |(S.Z_W - 1) * σ2W|
      ≤ 80 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 10 * t ^ 2 * μ_i ^ 2 * σ2 + 20 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
    rw [abs_mul, abs_of_nonneg hσ2W_nn]
    have h1 := mul_le_mul_of_nonneg_right S.hZW_diff hσ2W_nn
    have h2a : 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2) * σ2W
        ≤ 80 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 10 * t ^ 2 * μ_i ^ 2 * σ2 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.hEW_H2 zero_le_two) hσ2W_nn
      have hp1 := mul_le_mul_of_nonneg_left hσ2W_le_μ
        (show 0 ≤ 60 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by positivity)
      have hp2 : 8000 * t ^ 4 * μ_i ^ 4 * σ2 * σ2W ≤ 10 * t ^ 2 * μ_i ^ 2 * σ2 := by
        have ha := mul_le_mul_of_nonneg_left hσ2W_le_μ (show 0 ≤ 8000 * t ^ 4 * μ_i ^ 4 * σ2 by positivity)
        have hb' : t ^ 2 * μ_i ^ 3 ≤ (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
          rw [show t ^ 2 * μ_i ^ 3 = (t * μ_i) * (t * μ_i ^ 2) by ring]
          exact mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
        have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 10000))
          (show 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 by positivity)
        have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
        have hnn2 : 0 ≤ t ^ 4 * μ_i ^ 5 * σ2 := by have := S.hμ_nn; positivity
        linarith only [ha, hc', hnn, hnn2,
          show 8000 * t ^ 4 * μ_i ^ 4 * σ2 * ((121 / 100 : ℝ) * μ_i) = 9680 * (t ^ 4 * μ_i ^ 5 * σ2) by ring,
          show 10000 * (t ^ 2 * μ_i ^ 3) * (t ^ 2 * μ_i ^ 2 * σ2) = 10000 * (t ^ 4 * μ_i ^ 5 * σ2) by ring]
      have hnn : 0 ≤ t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.hμ_nn; positivity
      linarith only [hm, hp1, hp2, hnn,
        show 2 * (30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 4000 * t ^ 4 * μ_i ^ 4 * σ2) * σ2W
            = 60 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) * σ2W + 8000 * t ^ 4 * μ_i ^ 4 * σ2 * σ2W by ring,
        show 60 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) * ((121 / 100 : ℝ) * μ_i)
            = (7260 / 100 : ℝ) * (t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring,
        show 80 * t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = 80 * (t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
    have h2b : 8 * ((b : ℝ) ^ 2 + 1) * τ_tail * σ2W ≤ 20 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
      have hσb : σ2W ≤ (b : ℝ) := by
        dsimp only [σ2W]
        have hx1x : S.x_til * (1 - S.x_til) ≤ 1 := by nlinarith only [S.hxt0, S.hxt1]
        nlinarith only [hx1x, S.hb_ge1]
      have hm := mul_le_mul_of_nonneg_left hσb (show 0 ≤ 8 * ((b : ℝ) ^ 2 + 1) * τ_tail by have := S.hτ_nn; positivity)
      have hb3 : 8 * ((b : ℝ) ^ 2 + 1) * (b : ℝ) ≤ 20 * ((b : ℝ) ^ 3 + 1) := by
        nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1)]
      have hm2 := mul_le_mul_of_nonneg_right hb3 S.hτ_nn
      linarith only [hm, hm2, show 8 * ((b : ℝ) ^ 2 + 1) * τ_tail * (b : ℝ) = 8 * ((b : ℝ) ^ 2 + 1) * (b : ℝ) * τ_tail by ring]
    linarith only [h1, h2a, h2b,
      show (2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2) + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail) * σ2W
          = 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2) * σ2W
            + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail * σ2W by ring]
  have htHZ2 : |∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
      ≤ ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) * τ_tail := by
    calc |∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
        ≤ ∑ m ∈ S_tail, |binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S_tail, binomPMF b S.x_til m * ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hpmf_W_nn m), abs_of_nonneg (sq_nonneg ((m : ℝ) - S.x_til * (b : ℝ))), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hpmf_W_nn m)
          have hm' := mul_le_mul (S.hH_all_bd m (Finset.mem_filter.mp hm).1) (hz2_b m (Finset.mem_filter.mp hm).1)
            (sq_nonneg _) (by positivity)
          linarith only [hm', show ((b : ℝ) ^ 2 + (b : ℝ)) * (b : ℝ) ^ 2 = (b : ℝ) ^ 4 + (b : ℝ) ^ 3 by ring]
      _ = ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) * ∑ m ∈ S_tail, binomPMF b S.x_til m := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) * τ_tail := mul_le_mul_of_nonneg_left S.htail_W (by positivity)
  have htZ2 : |(S.Z_W - 1) * ∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
      ≤ (b : ℝ) ^ 2 * τ_tail := by
    have htailZ2 : |∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2| ≤ (b : ℝ) ^ 2 * τ_tail := by
      calc |∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
          ≤ ∑ m ∈ S_tail, |binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_tail, binomPMF b S.x_til m * (b : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hpmf_W_nn m), abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hz2_b m (Finset.mem_filter.mp hm).1) (hpmf_W_nn m)
        _ = (b : ℝ) ^ 2 * ∑ m ∈ S_tail, binomPMF b S.x_til m := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (b : ℝ) ^ 2 * τ_tail := mul_le_mul_of_nonneg_left S.htail_W (by positivity)
    rw [abs_mul]
    have := mul_le_mul hZW1 htailZ2 (abs_nonneg _) zero_le_one
    linarith only [this]
  have hrem_v : |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
      ≤ 130000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 10 * t ^ 2 * μ_i ^ 2 * σ2 := by
    have h1 : |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
        ≤ 2 * h ^ 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 * (kwQ b S.x_til m) ^ 2)
          + 2 * S.L ^ 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4) := by
      calc |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2|
          ≤ ∑ m ∈ S_core, |binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_core, binomPMF b S.x_til m * (S.H m) ^ 2 * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hpmf_W_nn m), abs_of_nonneg (sq_nonneg ((m : ℝ) - S.x_til * (b : ℝ)))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (by linarith only [S.hH_core_abs m hm])) (hpmf_W_nn m))
              (sq_nonneg _)
        _ ≤ ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2 * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
              mul_nonneg (mul_nonneg (hpmf_W_nn m) (sq_nonneg _)) (sq_nonneg _)
        _ ≤ ∑ m ∈ range (b + 1), (2 * h ^ 2 * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 * (kwQ b S.x_til m) ^ 2)
              + 2 * S.L ^ 2 * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hsq : (S.H m) ^ 2 ≤ 2 * (h * kwQ b S.x_til m) ^ 2 + 2 * (S.L * ((m : ℝ) - S.x_til * (b : ℝ))) ^ 2 := by
              rw [S.hH_eq m]
              nlinarith only [sq_nonneg (h * kwQ b S.x_til m - S.L * ((m : ℝ) - S.x_til * (b : ℝ)))]
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (hpmf_W_nn m)) (sq_nonneg ((m : ℝ) - S.x_til * (b : ℝ)))
            linarith only [hm,
              show binomPMF b S.x_til m * (2 * (h * kwQ b S.x_til m) ^ 2 + 2 * (S.L * ((m : ℝ) - S.x_til * (b : ℝ))) ^ 2)
                    * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2
                = 2 * h ^ 2 * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 * (kwQ b S.x_til m) ^ 2)
                  + 2 * S.L ^ 2 * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4) by ring]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hq_bd := binom_Zsq_kwQsq_le_all b S.hxt0.le S.hxt1.le
    have hz4 := binom_central_pow_4_le b S.hxt0.le S.hxt1.le
    have hpa : 2 * h ^ 2 * (15000 * (1 + S.x_til * (b : ℝ)) * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ))
        ≤ 130000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
      have hh2 : 2 * h ^ 2 ≤ (9 / 2 : ℝ) * t ^ 2 := by nlinarith only [S.hh0, S.hh_le]
      have hsqx : S.x_til ^ 2 * (1 - S.x_til) ^ 2 ≤ (3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2) := by
        have h1' := pow_le_pow_left₀ (by have := S.hxt0; positivity) S.hxt1xt_le 2
        rw [mul_pow, mul_pow, mul_pow] at h1'
        have hnn : 0 ≤ x ^ 2 * (1 - x) ^ 2 := by positivity
        nlinarith only [h1', hnn]
      have h1μ : 1 + S.x_til * (b : ℝ) ≤ (11 / 10 : ℝ) * (1 + μ_i) := by linarith only [S.hxt_b_le, S.hμ_nn]
      have hprod1 := mul_le_mul h1μ hsqx (by positivity) (by linarith only [S.hμ_nn])
      have hprod2 := mul_le_mul hh2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 15000))
        (Nat.cast_nonneg (b.choose 2))) (by have := S.hxt0; have := S.hμ_nn; positivity) (by positivity)
      have hnn : 0 ≤ t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.hμ_nn; positivity
      linarith only [hprod2, hnn,
        show 2 * h ^ 2 * (15000 * (1 + S.x_til * (b : ℝ)) * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ))
            = 2 * h ^ 2 * (15000 * ((1 + S.x_til * (b : ℝ)) * (S.x_til ^ 2 * (1 - S.x_til) ^ 2)) * (b.choose 2 : ℝ)) by ring,
        show (9 / 2 : ℝ) * t ^ 2 * (15000 * ((11 / 10 : ℝ) * (1 + μ_i) * ((3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2))) * (b.choose 2 : ℝ))
            = (111375 : ℝ) * (t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring,
        show 130000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = 130000 * (t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
    have hpb : 2 * S.L ^ 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4)
        ≤ 10 * t ^ 2 * μ_i ^ 2 * σ2 := by
      have hz4_le : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4
          ≤ 5 * (1 + μ_i) * σ2 := by
        dsimp only at hz4
        have h3 : 3 * σ2W ^ 2 + σ2W = (3 * σ2W + 1) * σ2W := by ring
        have h3b : 3 * σ2W + 1 ≤ 4 * (1 + μ_i) := by linarith only [hσ2W_le_μ, S.hμ_nn]
        have hm := mul_le_mul h3b hσ2W_le hσ2W_nn (by linarith only [S.hμ_nn])
        have hnn : 0 ≤ (1 + μ_i) * σ2 := by have := S.hμ_nn; positivity
        dsimp only [σ2W] at h3 hm
        linarith only [hz4, h3, hm, hnn,
          show 4 * (1 + μ_i) * ((121 / 100 : ℝ) * σ2) = (484 / 100 : ℝ) * ((1 + μ_i) * σ2) by ring,
          show 5 * (1 + μ_i) * σ2 = 5 * ((1 + μ_i) * σ2) by ring]
      have hL2 : S.L ^ 2 ≤ 1296 * t ^ 4 * μ_i ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg S.L) S.hL_abs 2; rw [sq_abs] at this
        linarith only [this, show (36 * t ^ 2 * μ_i ^ 2) ^ 2 = 1296 * t ^ 4 * μ_i ^ 4 by ring]
      have ht2μ3 : t ^ 2 * μ_i ^ 2 * (1 + μ_i) ≤ 1 / 500000 := by
        have ha : t ^ 2 * μ_i ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          rw [show t ^ 2 * μ_i ^ 2 = (t * μ_i) ^ 2 by ring]
          exact pow_le_pow_left₀ (by have := S.ht0; have := S.hμ_nn; positivity) S.htμ 2
        have hb' : t ^ 2 * μ_i ^ 3 ≤ (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
          rw [show t ^ 2 * μ_i ^ 3 = (t * μ_i) * (t * μ_i ^ 2) by ring]
          exact mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
        linarith only [ha, hb', show t ^ 2 * μ_i ^ 2 * (1 + μ_i) = t ^ 2 * μ_i ^ 2 + t ^ 2 * μ_i ^ 3 by ring]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL2 zero_le_two) hz4_le
        (Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_W_nn m) (by positivity)) (by positivity)
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2μ3 (by norm_num : (0 : ℝ) ≤ 12960))
        (show 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 by positivity)
      have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
      linarith only [hm, h3', hnn,
        show 2 * (1296 * t ^ 4 * μ_i ^ 4) * (5 * (1 + μ_i) * σ2)
            = 12960 * (t ^ 2 * μ_i ^ 2 * (1 + μ_i)) * (t ^ 2 * μ_i ^ 2 * σ2) by ring]
    have hm1 := mul_le_mul_of_nonneg_left hq_bd (show 0 ≤ 2 * h ^ 2 by positivity)
    linarith only [h1, hm1, hpa, hpb]
  -- Combine all pieces via triangle inequality!
  have hrew_tot : (σ2_til - σ2W) - M_0
      = ((∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - M_0)
        + (∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - Δμ ^ 2 := by
    rw [hbias_var, hsplit_fn]; ring
  have hcore_abs : |(∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - M_0|
      ≤ 290000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 200 * t ^ 2 * μ_i ^ 2 * σ2
        + (2 * ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) + 40 * ((b : ℝ) ^ 3 + 1) + 2 * (b : ℝ) ^ 2 + ((b : ℝ) ^ 2 + 1)) * τ_tail := by
    rw [hcore_id]
    set B := S.L * (1 - 2 * S.x_til) * σ2W
      - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      - (S.Z_W - 1) * σ2W
      + (S.Z_W - 1) * (∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
    have hB : |B| ≤ 130080 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 65 * t ^ 2 * μ_i ^ 2 * σ2
        + (((b : ℝ) ^ 4 + (b : ℝ) ^ 3) + 20 * ((b : ℝ) ^ 3 + 1) + (b : ℝ) ^ 2) * τ_tail := by
      dsimp only [B]
      have ht1 := abs_add_le (S.L * (1 - 2 * S.x_til) * σ2W
        - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
        + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
        - (S.Z_W - 1) * σ2W) ((S.Z_W - 1) * (∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2))
      have ht2 := abs_sub (S.L * (1 - 2 * S.x_til) * σ2W
        - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
        + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2))
        ((S.Z_W - 1) * σ2W)
      have ht3 := abs_add_le (S.L * (1 - 2 * S.x_til) * σ2W
        - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2))
        (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      have ht4 := abs_sub (S.L * (1 - 2 * S.x_til) * σ2W)
        (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
      have hμ_le : t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          ≤ t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
        have hnn : 0 ≤ t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by positivity
        nlinarith only [hnn]
      linarith only [ht1, ht2, ht3, ht4, hLσ, htHZ2, hrem_v, hZWσ, htZ2, hμ_le]
    have htri1 := abs_add_le ((M_W - M_0) + (1 / S.Z_W - 1) * M_W) ((1 / S.Z_W) * B)
    have htri2 := abs_add_le (M_W - M_0) ((1 / S.Z_W - 1) * M_W)
    rw [abs_mul, abs_of_pos (div_pos one_pos hZ_W_pos)] at htri1
    have hmB := mul_le_mul hinv_le hB (abs_nonneg _) (by norm_num)
    have hμ_le : t ^ 2 * μ_i * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        ≤ t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
      have hnn : 0 ≤ t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by positivity
      nlinarith only [hnn]
    have hnn1 : 0 ≤ t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.hμ_nn; positivity
    have hnn2 : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
    linarith only [htri1, htri2, hmB, hMW_diff, hZW_MW, hμ_le, hnn1, hnn2]
  rw [hrew_tot]
  have htri1 := abs_sub (((∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - M_0)
      + (∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)) (Δμ ^ 2)
  have htri2 := abs_add_le ((∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) - M_0)
      (∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2)
  rw [abs_of_nonneg (sq_nonneg Δμ)] at htri1
  have hb_poly : (2 * ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) + 40 * ((b : ℝ) ^ 3 + 1) + 2 * (b : ℝ) ^ 2 + ((b : ℝ) ^ 2 + 1))
      + 3 * (b : ℝ) ^ 2 + 30 * ((b : ℝ) ^ 3 + 1) ≤ 200 * ((b : ℝ) ^ 4 + 1) := by
    have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 4 + 1 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) ^ 2 - 1)]
    have hb3 : (b : ℝ) ^ 3 ≤ (b : ℝ) ^ 4 + 1 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), hb2]
    nlinarith only [hb2, hb3, S.hb_ge1]
  have hτ_comb := mul_le_mul_of_nonneg_right hb_poly S.hτ_nn
  have hnn1 : 0 ≤ t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by have := S.hμ_nn; positivity
  have hnn2 : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
  linarith only [htri1, htri2, hcore_abs, htail_v, hΔμ_sq, hτ_comb, hnn1, hnn2]

/-- Crude single-column variance difference `|σ̃2 - σ2W| ≤ 10 t μ_i σ2 + 200 (b^4 + 1) τ_tail`
when `t * (1 + μ_i) ≤ 1 / 100000`. -/
public theorem tiltedCol_var_abs_diff_of_setup {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail : ℝ}
    (S : Engine1ColSetup b x t h δ_lin α R_star M_A μ_i τ_tail)
    (ht1μ : t * (1 + μ_i) ≤ 1 / 100000) :
    let p := tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α
    let μ_til : ℝ := ∑ m ∈ range (b + 1), p m * (m : ℝ)
    let σ2_til : ℝ := ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 2
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    let σ2W : ℝ := (b : ℝ) * S.x_til * (1 - S.x_til)
    |σ2_til - σ2W| ≤ 10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail := by
  intro p μ_til σ2_til σ2 σ2W
  have hv := tiltedCol_var_shift_of_setup S
  dsimp only at hv
  have hx1 : x < 1 := by linarith [S.hx45]
  have hC2_le : x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * μ_i * σ2 := by
    rw [choose_two_cast]
    have hb2 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 / 2 := by nlinarith only [S.hb_ge1]
    have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
    have hxb1 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
      have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg S.hx0.le (Nat.cast_nonneg b)
      nlinarith only [S.hμ_ge, hxb, S.hx0, hx1]
    have h2 := mul_le_mul_of_nonneg_right hxb1 (show 0 ≤ (1 / 2 : ℝ) * σ2 by dsimp only [σ2]; have := S.hx0; positivity)
    dsimp only [σ2] at h2 ⊢
    linarith only [h1, h2,
      show x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) ^ 2 / 2) = x * (1 - x) * (b : ℝ) * ((1 / 2 : ℝ) * ((b : ℝ) * x * (1 - x))) by ring,
      show μ_i * ((1 / 2 : ℝ) * ((b : ℝ) * x * (1 - x))) = (1 / 2 : ℝ) * μ_i * ((b : ℝ) * x * (1 - x)) by ring]
  have hmain : 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ 3 * t * μ_i * σ2 := by
    have hm := mul_le_mul (show 4 * h ≤ 6 * t by linarith only [S.hh_le]) hC2_le (by positivity) (by have := S.ht0; positivity)
    linarith only [hm,
      show 4 * h * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) = 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring,
      show 6 * t * ((1 / 2 : ℝ) * μ_i * σ2) = 3 * t * μ_i * σ2 by ring]
  have herr1 : 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ 2 * t * μ_i * σ2 := by
    have h1 := mul_le_mul_of_nonneg_left hC2_le (show 0 ≤ 300000 * t ^ 2 * (1 + μ_i) by have := S.hμ_nn; positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1μ (by norm_num : (0 : ℝ) ≤ 150000))
      (show 0 ≤ t * μ_i * σ2 by dsimp only [σ2]; have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity)
    have hnn : 0 ≤ t * μ_i * σ2 := by dsimp only [σ2]; have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity
    linarith only [h1, h2, hnn,
      show 300000 * t ^ 2 * (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
          = 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring,
      show 300000 * t ^ 2 * (1 + μ_i) * ((1 / 2 : ℝ) * μ_i * σ2)
          = 150000 * (t * (1 + μ_i)) * (t * μ_i * σ2) by ring]
  have herr2 : 1000 * t ^ 2 * μ_i ^ 2 * σ2 ≤ t * μ_i * σ2 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.htμ (by norm_num : (0 : ℝ) ≤ 1000))
      (show 0 ≤ t * μ_i * σ2 by dsimp only [σ2]; have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity)
    linarith only [h1, show 1000 * (t * μ_i) * (t * μ_i * σ2) = 1000 * t ^ 2 * μ_i ^ 2 * σ2 by ring]
  have htri := abs_add_le ((σ2_til - σ2W) - 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
      (4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
  have hsub : ((σ2_til - σ2W) - 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
      + 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) = σ2_til - σ2W := by ring
  rw [hsub, abs_of_nonneg (show 0 ≤ 4 * h * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by have := S.hh0; positivity)] at htri
  have hnn : 0 ≤ t * μ_i * σ2 := by dsimp only [σ2]; have := S.ht0; have := S.hμ_nn; have := S.hx0; positivity
  linarith only [htri, hv, hmain, herr1, herr2, hnn]

/-! ### Part 2: Zero-`Complex.log` Single-Column Stripped CF Perturbation (Piece I) -/

/-- Elementary MVT bound for `g(u) = (1 - u) * exp u` (`g'(u) = -u * exp u`) on `[0, 1/4]`. -/
private lemma abs_one_sub_mul_exp_diff_le {u₁ u₂ : ℝ} (h10 : 0 ≤ u₁) (h1 : u₁ ≤ 1 / 4)
    (h20 : 0 ≤ u₂) (h2 : u₂ ≤ 1 / 4) :
    |(1 - u₁) * Real.exp u₁ - (1 - u₂) * Real.exp u₂|
      ≤ 2 * max u₁ u₂ * |u₁ - u₂| := by
  let g : ℝ → ℝ := fun u => (1 - u) * Real.exp u
  have hg : ∀ u, HasDerivAt g (-u * Real.exp u) u := fun u => by
    have h1' : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2' := h1'.mul (Real.hasDerivAt_exp u)
    convert h2' using 1; ring
  have hbd : ∀ u ∈ Set.Icc (min u₁ u₂) (max u₁ u₂), ‖-u * Real.exp u‖ ≤ 2 * max u₁ u₂ := fun u hu => by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos u)]
    have hu0 : 0 ≤ u := le_trans (le_min h10 h20) hu.1
    have hu_le : u ≤ max u₁ u₂ := hu.2
    have hu14 : u ≤ 1 / 4 := le_trans hu_le (max_le h1 h2)
    have heu : Real.exp u ≤ 2 := by
      have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := u) (by rw [abs_of_nonneg hu0]; linarith only [hu14]))).2
      nlinarith only [h, hu0, hu14]
    rw [abs_of_nonneg hu0]
    have hm := mul_le_mul hu_le heu (Real.exp_pos _).le (le_trans hu0 hu_le)
    linarith only [hm]
  have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun u => -u * Real.exp u) (s := Set.Icc (min u₁ u₂) (max u₁ u₂))
    (fun u _ => (hg u).hasDerivWithinAt) hbd (convex_Icc _ _)
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
  exact hLip

set_option maxHeartbeats 800000 in
/-- **Piece I (Zero-`Complex.log` 3rd-order Gaussian-stripped CF perturbation):**
For a single Engine 1 tilted column under `S : Engine1ColSetup`, `t * (1 + μ_i) ≤ 1 / 100000`,
and `σ2 * θ^2 ≤ 1 / 20`, `‖φ̃(θ) exp(σ̃2 θ^2 / 2) - (bernStripCF x̃ θ)^b‖` is bounded cleanly by
`50000 t μ_i (1 + √μ_i) σ2 |θ|^3 + 40 t μ_i^2 σ2 θ^4 + 5000 (b^5 + 1) τ_tail (|θ|^3 + θ^4)`. -/
public theorem tiltedCol_stripCF_diff_le {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail θ : ℝ}
    (S : Engine1ColSetup b x t h δ_lin α R_star M_A μ_i τ_tail)
    (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (hσθ : (b : ℝ) * x * (1 - x) * θ ^ 2 ≤ 1 / 20)
    (hθ14 : |θ| ≤ 1 / 4) :
    let p := tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α
    let μ_til : ℝ := ∑ m ∈ range (b + 1), p m * (m : ℝ)
    let σ2_til : ℝ := ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 2
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    ‖colCharFnCent b p μ_til θ * Complex.exp ((σ2_til * θ ^ 2 / 2 : ℝ) : ℂ)
        - (bernStripCF S.x_til θ) ^ b‖
      ≤ 50000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3
        + 40 * t * μ_i ^ 2 * σ2 * θ ^ 4
        + 10000 * ((b : ℝ) ^ 5 + 1) * τ_tail * (|θ| ^ 3 + θ ^ 4) := by
  intro p μ_til σ2_til σ2
  have hx1 : x < 1 := by linarith [S.hx45]
  have h1x_pos : 0 < 1 - x := by linarith
  have h1xt_pos : 0 < 1 - S.x_til := by linarith [S.hxt1]
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; have := S.hx0; positivity
  set σ2W : ℝ := (b : ℝ) * S.x_til * (1 - S.x_til)
  have hσ2W_nn : 0 ≤ σ2W := by dsimp only [σ2W]; have := S.hxt0; positivity
  have hσ2_le_μ : σ2 ≤ μ_i := by
    dsimp only [σ2]; have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg S.hx0.le (Nat.cast_nonneg b)
    nlinarith only [S.hμ_ge, hxb, S.hx0, hx1]
  have hσ2_le_b : σ2 ≤ (b : ℝ) := by
    dsimp only [σ2]; have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [S.hx0, hx1]
    nlinarith only [hx1x, S.hb_ge1]
  have hσ2W_le : σ2W ≤ (121 / 100 : ℝ) * σ2 := by
    have h1 := mul_le_mul_of_nonneg_left S.hxt1xt_le (Nat.cast_nonneg b)
    dsimp only [σ2W, σ2]; linarith only [h1]
  have hpmf_W_nn : ∀ m, 0 ≤ binomPMF b S.x_til m := fun m => by unfold binomPMF; have := S.hxt0; positivity
  have hp_nn : ∀ m, 0 ≤ p m := fun m => tiltedColPMF_nonneg b S.hx0 hx1 _ α m
  have hp_sum : ∑ m ∈ range (b + 1), p m = 1 := tiltedColPMF_sum_eq_one b S.hx0 hx1 _ α
  have hZ_W_pos : 0 < S.Z_W := by linarith only [S.hZW_half]
  have hinv_le : 1 / S.Z_W ≤ 2 := by rw [div_le_iff₀ hZ_W_pos]; linarith only [S.hZW_half]
  have hσ2_til_nn : 0 ≤ σ2_til := Finset.sum_nonneg fun m _ => mul_nonneg (hp_nn m) (sq_nonneg _)
  have hvar_diff : |σ2_til - σ2W| ≤ 10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail :=
    tiltedCol_var_abs_diff_of_setup S ht1μ
  have hσ2_til_le : σ2_til ≤ (3 / 2 : ℝ) * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail := by
    have ht10 : 10 * t * μ_i * σ2 ≤ (1 / 100 : ℝ) * σ2 := by
      have := mul_le_mul_of_nonneg_right (show 10 * t * μ_i ≤ 1 / 100 by linarith only [S.htμ]) hσ2_nn
      linarith only [this]
    linarith only [(abs_le.mp hvar_diff).2, hσ2W_le, ht10, hσ2_nn]
  -- Bounds on `u_p = σ2_til * θ^2 / 2` and `u_W = σ2W * θ^2 / 2`.
  set u_p : ℝ := σ2_til * θ ^ 2 / 2
  set u_W : ℝ := σ2W * θ ^ 2 / 2
  have hθ2_le : θ ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (abs_nonneg θ) hθ14 2; rw [sq_abs] at this; linarith only [this]
  have huW_nn : 0 ≤ u_W := by dsimp only [u_W]; positivity
  have hup_nn : 0 ≤ u_p := by dsimp only [u_p]; positivity
  have huW_le : u_W ≤ 1 / 20 := by
    dsimp only [u_W]
    have hm := mul_le_mul_of_nonneg_right hσ2W_le (sq_nonneg θ)
    dsimp only [σ2] at hm
    nlinarith only [hm, hσθ]
  have hup_le : u_p ≤ 1 / 10 := by
    dsimp only [u_p]
    have hm := mul_le_mul_of_nonneg_right hσ2_til_le (sq_nonneg θ)
    have hτθ : 200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2 ≤ 1 / 100 := by
      have := mul_le_mul (show 200 * ((b : ℝ) ^ 4 + 1) * τ_tail ≤ 200 / 100000 by linarith only [S.hτ_small])
        hθ2_le (sq_nonneg θ) (by norm_num)
      linarith only [this]
    dsimp only [σ2] at hm
    have hrew : ((3 / 2 : ℝ) * ((b : ℝ) * x * (1 - x)) + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2
        = (3 / 2 : ℝ) * ((b : ℝ) * x * (1 - x) * θ ^ 2) + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2 := by ring
    linarith only [hm, hrew, hσθ, hτθ]
  have heW_le : Real.exp u_W ≤ 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := u_W) (by rw [abs_of_nonneg huW_nn]; linarith only [huW_le]))).2
    nlinarith only [h, huW_nn, huW_le]
  -- Exact Taylor-3 decompositions of `φ_p` and `φ_W`.
  set φ_p : ℂ := colCharFnCent b p μ_til θ
  set φ_W : ℂ := colCharFnCent b (binomPMF b S.x_til) (S.x_til * (b : ℝ)) θ
  set Rem_p : ℂ := ∑ m ∈ range (b + 1), (p m : ℂ) * g3Rem θ ((m : ℝ) - μ_til)
  set Rem_W : ℂ := ∑ m ∈ range (b + 1), (binomPMF b S.x_til m : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))
  have hφW_eq_pow : (bernStripCF S.x_til θ) ^ b = φ_W * Complex.exp (u_W : ℂ) := by
    unfold bernStripCF
    rw [mul_pow, ← binomCentCF_eq_pow b S.x_til θ, ← Complex.exp_natCast_mul]
    have h2 : (b : ℂ) * (((1 / 2 * S.x_til * (1 - S.x_til) * θ ^ 2 : ℝ) : ℂ)) = (u_W : ℂ) := by
      dsimp only [u_W, σ2W]; push_cast; ring
    rw [h2]
  have hφp_decomp : φ_p = ((1 - u_p : ℝ) : ℂ) + Rem_p := by
    have hsum1 : ∑ m ∈ range (b + 1), (p m : ℂ) = 1 := by exact_mod_cast hp_sum
    have hsum_z : ∑ m ∈ range (b + 1), (p m : ℂ) * (((m : ℝ) - μ_til : ℝ) : ℂ) = 0 := by
      have hR : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) = 0 := by
        have hsp : ∀ m : ℕ, p m * ((m : ℝ) - μ_til) = p m * (m : ℝ) - μ_til * p m := fun m => by ring
        simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]; dsimp only [μ_til]; ring
      exact_mod_cast hR
    have hsum_z2 : ∑ m ∈ range (b + 1), (p m : ℂ) * (((m : ℝ) - μ_til : ℝ) : ℂ) ^ 2 = (σ2_til : ℂ) := by
      exact_mod_cast (rfl : σ2_til = σ2_til)
    have hterm : ∀ m ∈ range (b + 1),
        (p m : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (((m : ℝ) - μ_til : ℝ) : ℂ))
          = (p m : ℂ) + (Complex.I * (θ : ℂ)) * ((p m : ℂ) * (((m : ℝ) - μ_til : ℝ) : ℂ))
            + (-(θ : ℂ) ^ 2 / 2) * ((p m : ℂ) * (((m : ℝ) - μ_til : ℝ) : ℂ) ^ 2)
            + (p m : ℂ) * g3Rem θ ((m : ℝ) - μ_til) := fun m _ => by
      unfold g3Rem; ring
    dsimp only [φ_p, Rem_p]; unfold colCharFnCent
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum_z, hsum_z2]
    dsimp only [u_p]; push_cast; ring
  have hφW_decomp : φ_W = ((1 - u_W : ℝ) : ℂ) + Rem_W := by
    have hsum1 : ∑ m ∈ range (b + 1), (binomPMF b S.x_til m : ℂ) = 1 := by exact_mod_cast binomPMF_sum_eq_one b S.x_til
    have hsum_z : ∑ m ∈ range (b + 1), (binomPMF b S.x_til m : ℂ) * (((m : ℝ) - S.x_til * (b : ℝ) : ℝ) : ℂ) = 0 := by
      have hR : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) = 0 := by
        have h1 := binom_falling_moment 1 b S.x_til; simp only [fallingReal, pow_one, mul_one] at h1
        have hsp : ∀ m : ℕ, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))
            = binomPMF b S.x_til m * (m : ℝ) - (S.x_til * (b : ℝ)) * binomPMF b S.x_til m := fun m => by ring
        simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, binomPMF_sum_eq_one]; ring
      exact_mod_cast hR
    have hsum_z2 : ∑ m ∈ range (b + 1), (binomPMF b S.x_til m : ℂ) * (((m : ℝ) - S.x_til * (b : ℝ) : ℝ) : ℂ) ^ 2 = (σ2W : ℂ) := by
      exact_mod_cast binom_central_pow_2 b S.x_til
    have hterm : ∀ m ∈ range (b + 1),
        (binomPMF b S.x_til m : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (((m : ℝ) - S.x_til * (b : ℝ) : ℝ) : ℂ))
          = (binomPMF b S.x_til m : ℂ) + (Complex.I * (θ : ℂ)) * ((binomPMF b S.x_til m : ℂ) * (((m : ℝ) - S.x_til * (b : ℝ) : ℝ) : ℂ))
            + (-(θ : ℂ) ^ 2 / 2) * ((binomPMF b S.x_til m : ℂ) * (((m : ℝ) - S.x_til * (b : ℝ) : ℝ) : ℂ) ^ 2)
            + (binomPMF b S.x_til m : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)) := fun m _ => by
      unfold g3Rem; ring
    dsimp only [φ_W, Rem_W]; unfold colCharFnCent
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum_z, hsum_z2]
    dsimp only [u_W]; push_cast; ring
  -- Master exact splitting (ZERO `Complex.log`!).
  have hmaster : φ_p * Complex.exp (u_p : ℂ) - (bernStripCF S.x_til θ) ^ b
      = ((((1 - u_p) * Real.exp u_p - (1 - u_W) * Real.exp u_W : ℝ) : ℂ))
        + (Rem_p - Rem_W) * Complex.exp (u_W : ℂ)
        + Rem_p * (((Real.exp u_p - Real.exp u_W : ℝ) : ℂ)) := by
    rw [hφW_eq_pow, hφp_decomp, hφW_decomp]
    push_cast [Complex.ofReal_exp]; ring
  -- Term A: `|(1 - u_p) exp u_p - (1 - u_W) exp u_W|`.
  have hTermA : |(1 - u_p) * Real.exp u_p - (1 - u_W) * Real.exp u_W|
      ≤ 20 * t * μ_i ^ 2 * σ2 * θ ^ 4 + 500 * ((b : ℝ) ^ 5 + 1) * τ_tail * θ ^ 4 := by
    have h1 := abs_one_sub_mul_exp_diff_le hup_nn (by linarith only [hup_le]) huW_nn (by linarith only [huW_le])
    have hmax : max u_p u_W ≤ (2 * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 / 2 := by
      refine max_le ?_ ?_
      · dsimp only [u_p]
        have hm := mul_le_mul_of_nonneg_right (show σ2_til ≤ 2 * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail by linarith only [hσ2_til_le, hσ2_nn]) (sq_nonneg θ)
        linarith only [hm]
      · dsimp only [u_W]
        have hm := mul_le_mul_of_nonneg_right (show σ2W ≤ 2 * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail by have := S.hτ_nn; linarith only [hσ2W_le, hσ2_nn, (show 0 ≤ 200 * ((b : ℝ) ^ 4 + 1) * τ_tail by positivity)]) (sq_nonneg θ)
        linarith only [hm]
    have hdiff : |u_p - u_W| ≤ (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 / 2 := by
      dsimp only [u_p, u_W]
      rw [show σ2_til * θ ^ 2 / 2 - σ2W * θ ^ 2 / 2 = (σ2_til - σ2W) * (θ ^ 2 / 2) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2)]
      have hm := mul_le_mul_of_nonneg_right hvar_diff (by positivity : 0 ≤ θ ^ 2 / 2)
      linarith only [hm]
    have h2 : 2 * max u_p u_W * |u_p - u_W|
        ≤ (σ2 + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail) * (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 4 := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hmax zero_le_two) hdiff (abs_nonneg _)
        (by have := S.hτ_nn; positivity)
      linarith only [hm,
        show 2 * ((2 * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 / 2)
              * ((10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 / 2)
            = (σ2 + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail) * (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 4 by ring]
    have hcoeff : (σ2 + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail) * (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail)
        ≤ 20 * t * μ_i ^ 2 * σ2 + 500 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
      have hp1 : σ2 * (10 * t * μ_i * σ2) ≤ 10 * t * μ_i ^ 2 * σ2 := by
        have := mul_le_mul_of_nonneg_right hσ2_le_μ (show 0 ≤ 10 * t * μ_i * σ2 by have := S.ht0; have := S.hμ_nn; positivity)
        linarith only [this, show μ_i * (10 * t * μ_i * σ2) = 10 * t * μ_i ^ 2 * σ2 by ring]
      have hp2 : σ2 * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail) ≤ 400 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
        have h1' := mul_le_mul_of_nonneg_right hσ2_le_b (show 0 ≤ 200 * ((b : ℝ) ^ 4 + 1) * τ_tail by have := S.hτ_nn; positivity)
        have hb5 : (b : ℝ) * ((b : ℝ) ^ 4 + 1) ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
          have hb15 : (b : ℝ) ≤ (b : ℝ) ^ 5 + 1 := by
            have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
            nlinarith only [hb4, S.hb_ge1]
          linarith only [hb15, show (b : ℝ) * ((b : ℝ) ^ 4 + 1) = (b : ℝ) ^ 5 + (b : ℝ) by ring]
        have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb5 (by norm_num : (0 : ℝ) ≤ 200)) S.hτ_nn
        linarith only [h1', h2', show (b : ℝ) * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail) = 200 * ((b : ℝ) * ((b : ℝ) ^ 4 + 1)) * τ_tail by ring]
      have hp3 : 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * (10 * t * μ_i * σ2) ≤ 20 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
        have h2' : 10 * t * μ_i * σ2 ≤ (1 / 100 : ℝ) * (b : ℝ) := by
          have ha := mul_le_mul (show 10 * t * μ_i ≤ 1 / 100 by linarith only [S.htμ]) hσ2_le_b hσ2_nn (by norm_num)
          linarith only [ha]
        have h3' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 100 * ((b : ℝ) ^ 4 + 1) * τ_tail by have := S.hτ_nn; positivity)
        have hb5 : (b : ℝ) * ((b : ℝ) ^ 4 + 1) ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
          have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
          have hb15 : (b : ℝ) ≤ (b : ℝ) ^ 5 + 1 := by nlinarith only [hb4, S.hb_ge1]
          linarith only [hb15, show (b : ℝ) * ((b : ℝ) ^ 4 + 1) = (b : ℝ) ^ 5 + (b : ℝ) by ring]
        have h4' := mul_le_mul_of_nonneg_right hb5 S.hτ_nn
        have hnn : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail := by have := S.hτ_nn; positivity
        linarith only [h3', h4', hnn,
          show 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * ((1 / 100 : ℝ) * (b : ℝ)) = (b : ℝ) * ((b : ℝ) ^ 4 + 1) * τ_tail by ring]
      have hp4 : 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail)
          ≤ 20 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
        have h1' : 200 * ((b : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 10 := by linarith only [S.hτ_small]
        have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 100 * ((b : ℝ) ^ 4 + 1) * τ_tail by have := S.hτ_nn; positivity)
        have hb45 : (b : ℝ) ^ 4 + 1 ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
          have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
          nlinarith only [hb4, S.hb_ge1]
        have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb45 (by norm_num : (0 : ℝ) ≤ 10)) S.hτ_nn
        linarith only [h2', h3',
          show 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * (1 / 10 : ℝ) = 10 * ((b : ℝ) ^ 4 + 1) * τ_tail by ring]
      have hnn1 : 0 ≤ t * μ_i ^ 2 * σ2 := by have := S.ht0; positivity
      have hnn2 : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail := by have := S.hτ_nn; positivity
      linarith only [hp1, hp2, hp3, hp4, hnn1, hnn2,
        show (σ2 + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail) * (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail)
            = σ2 * (10 * t * μ_i * σ2) + σ2 * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail)
              + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * (10 * t * μ_i * σ2)
              + 100 * ((b : ℝ) ^ 4 + 1) * τ_tail * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail) by ring]
    have h3 := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ θ ^ 4 by positivity)
    linarith only [h1, h2, h3,
      show (20 * t * μ_i ^ 2 * σ2 + 500 * ((b : ℝ) ^ 5 + 1) * τ_tail) * θ ^ 4
          = 20 * t * μ_i ^ 2 * σ2 * θ ^ 4 + 500 * ((b : ℝ) ^ 5 + 1) * τ_tail * θ ^ 4 by ring]
  -- Helper polynomial bounds for `b ≥ 1`.
  have hb45 : (b : ℝ) ^ 4 + 1 ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
    have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
    nlinarith only [hb4, S.hb_ge1]
  have hb35 : (b : ℝ) ^ 3 + 1 ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
    have hb3 : 0 ≤ (b : ℝ) ^ 3 := by positivity
    have hb34 : (b : ℝ) ^ 3 ≤ (b : ℝ) ^ 4 := by nlinarith only [hb3, S.hb_ge1]
    linarith only [hb34, hb45]
  have hb_mul4 : (b : ℝ) * ((b : ℝ) ^ 4 + 1) ≤ 2 * ((b : ℝ) ^ 5 + 1) := by
    have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
    have hb15 : (b : ℝ) ≤ (b : ℝ) ^ 5 + 1 := by nlinarith only [hb4, S.hb_ge1]
    linarith only [hb15, show (b : ℝ) * ((b : ℝ) ^ 4 + 1) = (b : ℝ) ^ 5 + (b : ℝ) by ring]
  -- Term B: `‖(Rem_p - Rem_W) * exp u_W‖`.
  set Δμ : ℝ := μ_til - S.x_til * (b : ℝ)
  set Rem_W' : ℂ := ∑ m ∈ range (b + 1), (p m : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))
  have hΔμ_bd : |Δμ| ≤ 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
      + 500 * t ^ 2 * μ_i ^ 2 * σ2 + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail :=
    tiltedCol_mean_shift_of_setup S
  have hC2_le : x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * μ_i * σ2 := by
    rw [choose_two_cast]
    have hb2 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 / 2 := by nlinarith only [S.hb_ge1]
    have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
    have hxb1 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
      have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg S.hx0.le (Nat.cast_nonneg b)
      nlinarith only [S.hμ_ge, hxb, S.hx0, hx1]
    have h2 := mul_le_mul_of_nonneg_right hxb1 (show 0 ≤ (1 / 2 : ℝ) * σ2 by positivity)
    dsimp only [σ2] at h2 ⊢
    linarith only [h1, h2,
      show x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) ^ 2 / 2) = x * (1 - x) * (b : ℝ) * ((1 / 2 : ℝ) * ((b : ℝ) * x * (1 - x))) by ring,
      show μ_i * ((1 / 2 : ℝ) * ((b : ℝ) * x * (1 - x))) = (1 / 2 : ℝ) * μ_i * ((b : ℝ) * x * (1 - x)) by ring]
  have hsr_add : Real.sqrt (1 + μ_i) ≤ 1 + Real.sqrt μ_i := by
    have hsq : Real.sqrt (1 + μ_i) ^ 2 ≤ (1 + Real.sqrt μ_i) ^ 2 := by
      rw [Real.sq_sqrt (by linarith only [S.hμ_nn])]
      nlinarith only [Real.sq_sqrt S.hμ_nn, Real.sqrt_nonneg μ_i]
    nlinarith only [hsq, Real.sqrt_nonneg (1 + μ_i), Real.sqrt_nonneg μ_i]
  have hΔμ_le1 : |Δμ| ≤ 1 := by
    have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [S.hμ_nn]), Real.sqrt_nonneg (1 + μ_i), S.hμ_nn]
    have ha : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ 1 / 10 := by
      have h1 := mul_le_mul hsr hC2_le (by positivity) (by linarith only [S.hμ_nn])
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5000 * t ^ 2 by positivity)
      have h3 : 2500 * (t * (1 + μ_i)) * (t * μ_i * σ2) ≤ 1 / 10 := by
        have hσμ := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ t * μ_i by have := S.ht0; have := S.hμ_nn; positivity)
        have hσμ' : t * μ_i * σ2 ≤ 1 / 10000 := by
          linarith only [hσμ, S.htμ2, show t * μ_i * μ_i = t * μ_i ^ 2 by ring]
        have h4 := mul_le_mul ht1μ hσμ' (by have := S.ht0; have := S.hμ_nn; positivity) (by norm_num)
        linarith only [h4]
      linarith only [h2, h3,
        show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))) by ring,
        show 5000 * t ^ 2 * ((1 + μ_i) * ((1 / 2 : ℝ) * μ_i * σ2)) = 2500 * (t * (1 + μ_i)) * (t * μ_i * σ2) by ring]
    have hb' : 500 * t ^ 2 * μ_i ^ 2 * σ2 ≤ 1 / 10 := by
      have h1 := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ 500 * t ^ 2 * μ_i ^ 2 by positivity)
      have h2 := mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
      linarith only [h1, h2, show 500 * t ^ 2 * μ_i ^ 2 * μ_i = 500 * ((t * μ_i) * (t * μ_i ^ 2)) by ring]
    have hc' : 30 * ((b : ℝ) ^ 3 + 1) * τ_tail ≤ 1 / 10 := by
      have hb34 : (b : ℝ) ^ 3 + 1 ≤ 2 * ((b : ℝ) ^ 4 + 1) := by
        nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1), sq_nonneg ((b : ℝ) ^ 2 - 1)]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb34 (by norm_num : (0 : ℝ) ≤ 30)) S.hτ_nn
      linarith only [h1, S.hτ_small]
    linarith only [hΔμ_bd, ha, hb', hc']
  have hRem_shift : ‖Rem_p - Rem_W'‖
      ≤ 100 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 2500 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
    have hrew : Rem_p - Rem_W' = ∑ m ∈ range (b + 1),
        (p m : ℂ) * (g3Rem θ (((m : ℝ) - S.x_til * (b : ℝ)) - Δμ) - g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))) := by
      dsimp only [Rem_p, Rem_W', Δμ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsub : (m : ℝ) - S.x_til * (b : ℝ) - (μ_til - S.x_til * (b : ℝ)) = (m : ℝ) - μ_til := by ring
      rw [hsub]; ring
    have h1 : ‖Rem_p - Rem_W'‖
        ≤ 4 * |θ| ^ 3 * |Δμ| * (∑ m ∈ range (b + 1), p m * (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 + Δμ ^ 2)) := by
      rw [hrew]
      calc ‖∑ m ∈ range (b + 1), (p m : ℂ) * (g3Rem θ (((m : ℝ) - S.x_til * (b : ℝ)) - Δμ) - g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)))‖
          ≤ ∑ m ∈ range (b + 1), ‖(p m : ℂ) * (g3Rem θ (((m : ℝ) - S.x_til * (b : ℝ)) - Δμ) - g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ range (b + 1), p m * (4 * |θ| ^ 3 * |Δμ| * (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 + Δμ ^ 2)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn m)]
            exact mul_le_mul_of_nonneg_left (cexp_I_taylor3_lip θ ((m : ℝ) - S.x_til * (b : ℝ)) Δμ) (hp_nn m)
        _ = 4 * |θ| ^ 3 * |Δμ| * (∑ m ∈ range (b + 1), p m * (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 + Δμ ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hEZ2 : ∑ m ∈ range (b + 1), p m * (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 + Δμ ^ 2) = σ2_til + 2 * Δμ ^ 2 := by
      have hsp : ∀ m : ℕ, p m * (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 + Δμ ^ 2)
          = p m * ((m : ℝ) - μ_til) ^ 2 + (2 * Δμ) * (p m * (m : ℝ))
            - (2 * Δμ * μ_til) * p m + (2 * Δμ ^ 2) * p m := fun m => by dsimp only [Δμ]; ring
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
      change σ2_til + 2 * Δμ * μ_til - 2 * Δμ * μ_til * 1 + 2 * Δμ ^ 2 * 1 = σ2_til + 2 * Δμ ^ 2
      ring
    have hΔ2_le : Δμ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hΔμ_le1, abs_nonneg Δμ]
    have hEZ_μ : σ2_til + 2 * Δμ ^ 2 ≤ 3 * (1 + μ_i) := by
      linarith only [hσ2_til_le, hσ2_le_μ, S.hτ_small, hΔ2_le, S.hμ_nn]
    have hEZ_b : σ2_til + 2 * Δμ ^ 2 ≤ 5 * (b : ℝ) := by
      linarith only [hσ2_til_le, hσ2_le_b, S.hτ_small, hΔ2_le, S.hb_ge1]
    have hEZ_nn : 0 ≤ σ2_til + 2 * Δμ ^ 2 := by positivity
    rw [hEZ2] at h1
    have hprod : |Δμ| * (σ2_til + 2 * Δμ ^ 2)
        ≤ 25 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 + 600 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
      have hm := mul_le_mul_of_nonneg_right hΔμ_bd hEZ_nn
      have hp1 : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) * (σ2_til + 2 * Δμ ^ 2)
          ≤ 10 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
        have h1' := mul_le_mul (mul_le_mul hsr_add hC2_le (by positivity) (by positivity)) hEZ_μ hEZ_nn (by have := S.hμ_nn; positivity)
        have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 5000 * t ^ 2 by positivity)
        have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1μ (by norm_num : (0 : ℝ) ≤ 7500))
          (show 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 by have := S.ht0; have := S.hμ_nn; positivity)
        have hnn : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by have := S.ht0; have := S.hμ_nn; positivity
        linarith only [h2', h3', hnn,
          show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) * (σ2_til + 2 * Δμ ^ 2)
              = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) * (σ2_til + 2 * Δμ ^ 2)) by ring,
          show 5000 * t ^ 2 * ((1 + Real.sqrt μ_i) * ((1 / 2 : ℝ) * μ_i * σ2) * (3 * (1 + μ_i)))
              = 7500 * (t * (1 + μ_i)) * (t * μ_i * (1 + Real.sqrt μ_i) * σ2) by ring]
      have hp2 : 500 * t ^ 2 * μ_i ^ 2 * σ2 * (σ2_til + 2 * Δμ ^ 2) ≤ 15 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
        have h1' := mul_le_mul_of_nonneg_left hEZ_μ (show 0 ≤ 500 * t ^ 2 * μ_i ^ 2 * σ2 by positivity)
        have h2' : 1500 * (t * μ_i + t * μ_i ^ 2) ≤ 15 := by linarith only [S.htμ, S.htμ2]
        have h3' := mul_le_mul_of_nonneg_right h2' (show 0 ≤ t * μ_i * σ2 by have := S.ht0; have := S.hμ_nn; positivity)
        have h4' : t * μ_i * σ2 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
          have hnn : 0 ≤ t * μ_i * σ2 := by have := S.ht0; have := S.hμ_nn; positivity
          nlinarith only [hnn, Real.sqrt_nonneg μ_i]
        linarith only [h1', h3', h4',
          show 500 * t ^ 2 * μ_i ^ 2 * σ2 * (3 * (1 + μ_i)) = 1500 * (t * μ_i + t * μ_i ^ 2) * (t * μ_i * σ2) by ring]
      have hp3 : 30 * ((b : ℝ) ^ 3 + 1) * τ_tail * (σ2_til + 2 * Δμ ^ 2) ≤ 600 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
        have h1' := mul_le_mul_of_nonneg_left hEZ_b (show 0 ≤ 30 * ((b : ℝ) ^ 3 + 1) * τ_tail by have := S.hτ_nn; positivity)
        have hb3b : ((b : ℝ) ^ 3 + 1) * (b : ℝ) ≤ 2 * ((b : ℝ) ^ 4 + 1) := by
          have hb14 : (b : ℝ) ≤ (b : ℝ) ^ 4 + 1 := by
            have hb3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1)]
            nlinarith only [hb3, S.hb_ge1]
          linarith only [hb14, show ((b : ℝ) ^ 3 + 1) * (b : ℝ) = (b : ℝ) ^ 4 + (b : ℝ) by ring]
        have hb3b5 : ((b : ℝ) ^ 3 + 1) * (b : ℝ) ≤ 4 * ((b : ℝ) ^ 5 + 1) := by linarith only [hb3b, hb45]
        have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb3b5 (by norm_num : (0 : ℝ) ≤ 150)) S.hτ_nn
        linarith only [h1', h2',
          show 30 * ((b : ℝ) ^ 3 + 1) * τ_tail * (5 * (b : ℝ)) = 150 * (((b : ℝ) ^ 3 + 1) * (b : ℝ)) * τ_tail by ring]
      linarith only [hm, hp1, hp2, hp3,
        show (5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 500 * t ^ 2 * μ_i ^ 2 * σ2
              + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail) * (σ2_til + 2 * Δμ ^ 2)
            = 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) * (σ2_til + 2 * Δμ ^ 2)
              + 500 * t ^ 2 * μ_i ^ 2 * σ2 * (σ2_til + 2 * Δμ ^ 2)
              + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail * (σ2_til + 2 * Δμ ^ 2) by ring]
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * |θ| ^ 3 by positivity)
    have hnn : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
    linarith only [h1, hmul, hnn,
      show 4 * |θ| ^ 3 * (|Δμ| * (σ2_til + 2 * Δμ ^ 2)) = 4 * |θ| ^ 3 * |Δμ| * (σ2_til + 2 * Δμ ^ 2) by ring,
      show 4 * |θ| ^ 3 * (25 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 + 600 * ((b : ℝ) ^ 5 + 1) * τ_tail)
          = 100 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 2400 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring,
      show 2500 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 = 2500 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring]
  -- Now bound `‖Rem_W' - Rem_W‖ = ‖∑ (p m - W m) * g3Rem θ Z_W(m)‖`.
  set S_core : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
  set S_tail : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|)
  have hsplit_fnC : ∀ f : ℕ → ℂ, ∑ m ∈ range (b + 1), f m = (∑ m ∈ S_core, f m) + (∑ m ∈ S_tail, f m) := fun f => by
    have h1 := (Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star) f).symm
    have h2 : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star) = S_tail := by
      ext m; simp [S_tail, not_le]
    rw [h1, h2]
  have hz_b : ∀ m ∈ range (b + 1), |(m : ℝ) - S.x_til * (b : ℝ)| ≤ (b : ℝ) := fun m hm => by
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_le]; constructor <;> nlinarith only [hmb, S.hxt0, S.hxt1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), S.hb_ge1]
  have hRem_tilt : ‖Rem_W' - Rem_W‖
      ≤ 20000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 300 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
    have hrew : Rem_W' - Rem_W = ∑ m ∈ range (b + 1),
        ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)) := by
      dsimp only [Rem_W', Rem_W]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [hrew, hsplit_fnC]
    have htail_r : ‖∑ m ∈ S_tail, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖
        ≤ 24 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
      calc ‖∑ m ∈ S_tail, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖
          ≤ ∑ m ∈ S_tail, ‖((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ S_tail, (p m + binomPMF b S.x_til m) * (4 * |θ| ^ 3 * (b : ℝ) ^ 3) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hpm : |p m - binomPMF b S.x_til m| ≤ p m + binomPMF b S.x_til m := by
              rw [abs_le]; constructor <;> linarith only [hp_nn m, hpmf_W_nn m]
            have hg := le_trans (cexp_I_taylor3_bound θ ((m : ℝ) - S.x_til * (b : ℝ)))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz_b m (Finset.mem_filter.mp hm).1) 3) (by positivity))
            exact mul_le_mul hpm hg (norm_nonneg _) (add_nonneg (hp_nn m) (hpmf_W_nn m))
        _ = (4 * |θ| ^ 3 * (b : ℝ) ^ 3) * ((∑ m ∈ S_tail, p m) + (∑ m ∈ S_tail, binomPMF b S.x_til m)) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, mul_comm]
        _ ≤ (4 * |θ| ^ 3 * (b : ℝ) ^ 3) * (3 * τ_tail) := by
            exact mul_le_mul_of_nonneg_left (by linarith only [S.htail_p, S.htail_W]) (by positivity)
        _ ≤ 24 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (b : ℝ) ^ 3 ≤ 2 * ((b : ℝ) ^ 5 + 1) by linarith only [hb35]) (by norm_num : (0 : ℝ) ≤ 12))
              (show 0 ≤ τ_tail * |θ| ^ 3 by have := S.hτ_nn; positivity)
            linarith only [h1, show 4 * |θ| ^ 3 * (b : ℝ) ^ 3 * (3 * τ_tail) = 12 * (b : ℝ) ^ 3 * (τ_tail * |θ| ^ 3) by ring,
              show 12 * (2 * ((b : ℝ) ^ 5 + 1)) * (τ_tail * |θ| ^ 3) = 24 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 by ring]
    have hcore_r : ‖∑ m ∈ S_core, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖
        ≤ 20000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 250 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
      have hpt : ∀ m ∈ S_core, |p m - binomPMF b S.x_til m|
          ≤ 4 * binomPMF b S.x_til m * |S.H m| + 2 * |S.Z_W - 1| * binomPMF b S.x_til m := fun m hm => by
        have hpm : p m - binomPMF b S.x_til m
            = (1 / S.Z_W) * (binomPMF b S.x_til m * (Real.exp (S.H m) - 1) - (S.Z_W - 1) * binomPMF b S.x_til m) := by
          dsimp only [p]; rw [S.hp_core m hm]; field_simp [hZ_W_pos.ne']; ring
        rw [hpm, abs_mul, abs_of_pos (div_pos one_pos hZ_W_pos)]
        have htri := abs_sub (binomPMF b S.x_til m * (Real.exp (S.H m) - 1)) ((S.Z_W - 1) * binomPMF b S.x_til m)
        have hw_abs : |binomPMF b S.x_til m| = binomPMF b S.x_til m := abs_of_nonneg (hpmf_W_nn m)
        rw [abs_mul, abs_mul, hw_abs] at htri
        have hexp : |Real.exp (S.H m) - 1| ≤ 2 * |S.H m| := by
          have h1 := abs_exp_sub_one_sub_le (u := S.H m) (by linarith only [S.hH_core_abs m hm])
          have h2 := abs_add_le (Real.exp (S.H m) - 1 - S.H m) (S.H m)
          rw [show Real.exp (S.H m) - 1 - S.H m + S.H m = Real.exp (S.H m) - 1 by ring] at h2
          have hsq : (S.H m) ^ 2 ≤ |S.H m| := by
            rw [← sq_abs]; nlinarith only [S.hH_core_abs m hm, abs_nonneg (S.H m)]
          linarith only [h1, h2, hsq]
        have htri' : |binomPMF b S.x_til m * (Real.exp (S.H m) - 1) - (S.Z_W - 1) * binomPMF b S.x_til m|
            ≤ 2 * binomPMF b S.x_til m * |S.H m| + |S.Z_W - 1| * binomPMF b S.x_til m := by
          have := mul_le_mul_of_nonneg_left hexp (hpmf_W_nn m)
          linarith only [htri, this]
        have hmul := mul_le_mul hinv_le htri' (abs_nonneg _) (by norm_num)
        linarith only [hmul]
      have hsum1 : ‖∑ m ∈ S_core, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖
          ≤ 16 * |θ| ^ 3 * (h * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 * |kwQ b S.x_til m|)
              + |S.L| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4))
            + 8 * |θ| ^ 3 * |S.Z_W - 1| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
        calc ‖∑ m ∈ S_core, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖
            ≤ ∑ m ∈ S_core, ‖((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ S_core, (4 * binomPMF b S.x_til m * |S.H m| + 2 * |S.Z_W - 1| * binomPMF b S.x_til m)
                * (4 * |θ| ^ 3 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hpt m hm) (cexp_I_taylor3_bound θ _) (norm_nonneg _) (by have := hpmf_W_nn m; positivity)
          _ ≤ ∑ m ∈ range (b + 1), (4 * binomPMF b S.x_til m * |S.H m| + 2 * |S.Z_W - 1| * binomPMF b S.x_til m)
                * (4 * |θ| ^ 3 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => by have := hpmf_W_nn m; positivity
          _ ≤ ∑ m ∈ range (b + 1),
                (16 * |θ| ^ 3 * (h * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 * |kwQ b S.x_til m|)
                    + |S.L| * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4))
                  + 8 * |θ| ^ 3 * |S.Z_W - 1| * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hH_le : |S.H m| ≤ h * |kwQ b S.x_til m| + |S.L| * |(m : ℝ) - S.x_til * (b : ℝ)| := by
                rw [S.hH_eq m]
                have htri := abs_add_le (h * kwQ b S.x_til m) (S.L * ((m : ℝ) - S.x_til * (b : ℝ)))
                rw [abs_mul, abs_of_pos S.hh0, abs_mul] at htri; exact htri
              have hz4 : |(m : ℝ) - S.x_til * (b : ℝ)| * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 = ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4 := by
                have h1 : |(m : ℝ) - S.x_til * (b : ℝ)| ^ 2 = ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 := sq_abs _
                calc |(m : ℝ) - S.x_til * (b : ℝ)| * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
                    = (|(m : ℝ) - S.x_til * (b : ℝ)| ^ 2) ^ 2 := by ring
                  _ = (((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) ^ 2 := by rw [h1]
                  _ = ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4 := by ring
              have hm := mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left hH_le (show 0 ≤ 4 * binomPMF b S.x_til m by have := hpmf_W_nn m; positivity))
                  (le_refl (2 * |S.Z_W - 1| * binomPMF b S.x_til m)))
                (show 0 ≤ 4 * |θ| ^ 3 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 by positivity)
              have hrew2 : (4 * binomPMF b S.x_til m * (h * |kwQ b S.x_til m| + |S.L| * |(m : ℝ) - S.x_til * (b : ℝ)|)
                      + 2 * |S.Z_W - 1| * binomPMF b S.x_til m) * (4 * |θ| ^ 3 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
                  = 16 * |θ| ^ 3 * (h * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 * |kwQ b S.x_til m|)
                      + |S.L| * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4))
                    + 8 * |θ| ^ 3 * |S.Z_W - 1| * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
                rw [← hz4]; ring
              linarith only [hm, hrew2]
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Bound the three moments:
      have hm_Q : h * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 * |kwQ b S.x_til m|)
          ≤ 1200 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
        have hq := binom_abs_Z_cube_kwQ_le_all b S.hxt0.le S.hxt1.le
        have hsr : 1 + Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * (1 + Real.sqrt μ_i) := by
          have h1 : Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * Real.sqrt μ_i := by
            have hsq : Real.sqrt (S.x_til * (b : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt μ_i) ^ 2 := by
              rw [Real.sq_sqrt (by have := S.hxt0; positivity), mul_pow, Real.sq_sqrt S.hμ_nn]
              nlinarith only [S.hxt_b_le, S.hμ_nn]
            nlinarith only [hsq, Real.sqrt_nonneg (S.x_til * (b : ℝ)), Real.sqrt_nonneg μ_i]
          linarith only [h1, Real.sqrt_nonneg μ_i]
        have hp1 := mul_le_mul S.hxt_b_le hsr (by positivity) (by have := S.hμ_nn; positivity)
        have hp2 := mul_le_mul hp1 hσ2W_le hσ2W_nn (by have := S.hμ_nn; positivity)
        have hq' : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 * |kwQ b S.x_til m|
            ≤ 500 * ((11 / 10 : ℝ) * μ_i * ((11 / 10 : ℝ) * (1 + Real.sqrt μ_i)) * ((121 / 100 : ℝ) * σ2)) := by
          have hp2' := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 500)
          dsimp only [σ2W] at hp2'
          linarith only [hq, hp2',
            show 500 * (S.x_til * (b : ℝ)) * (1 + Real.sqrt (S.x_til * (b : ℝ))) * ((b : ℝ) * S.x_til * (1 - S.x_til))
                = 500 * (S.x_til * (b : ℝ) * (1 + Real.sqrt (S.x_til * (b : ℝ))) * ((b : ℝ) * S.x_til * (1 - S.x_til))) by ring]
        have hp3 := mul_le_mul S.hh_le hq'
          (Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (hpmf_W_nn m) (by positivity)) (abs_nonneg _))
          (by have := S.ht0; positivity)
        have hnn : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by have := S.ht0; have := S.hμ_nn; positivity
        linarith only [hp3, hnn,
          show 3 * t / 2 * (500 * ((11 / 10 : ℝ) * μ_i * ((11 / 10 : ℝ) * (1 + Real.sqrt μ_i)) * ((121 / 100 : ℝ) * σ2)))
              = (1098075 / 1000 : ℝ) * (t * μ_i * (1 + Real.sqrt μ_i) * σ2) by ring,
          show 1200 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 = 1200 * (t * μ_i * (1 + Real.sqrt μ_i) * σ2) by ring]
      have hm_L : |S.L| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4)
          ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
        have hz4_le : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 4
            ≤ 5 * (1 + μ_i) * σ2 := by
          have hz4 := binom_central_pow_4_le b S.hxt0.le S.hxt1.le
          dsimp only at hz4
          have h3 : 3 * σ2W ^ 2 + σ2W = (3 * σ2W + 1) * σ2W := by ring
          have h3b : 3 * σ2W + 1 ≤ 4 * (1 + μ_i) := by linarith only [hσ2W_le, hσ2_le_μ, S.hμ_nn]
          have hm := mul_le_mul h3b hσ2W_le hσ2W_nn (by linarith only [S.hμ_nn])
          have hnn : 0 ≤ (1 + μ_i) * σ2 := by have := S.hμ_nn; positivity
          dsimp only [σ2W] at h3 hm
          linarith only [hz4, h3, hm, hnn,
            show 4 * (1 + μ_i) * ((121 / 100 : ℝ) * σ2) = (484 / 100 : ℝ) * ((1 + μ_i) * σ2) by ring,
            show 5 * (1 + μ_i) * σ2 = 5 * ((1 + μ_i) * σ2) by ring]
        have hm := mul_le_mul S.hL_abs hz4_le (Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_W_nn m) (by positivity))
          (by have := S.ht0; positivity)
        have h1 : 180 * (t * μ_i + t * μ_i ^ 2) ≤ 1 := by linarith only [S.htμ, S.htμ2]
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ t * μ_i * σ2 by have := S.ht0; have := S.hμ_nn; positivity)
        have h3 : t * μ_i * σ2 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 := by
          have hnn : 0 ≤ t * μ_i * σ2 := by have := S.ht0; have := S.hμ_nn; positivity
          nlinarith only [hnn, Real.sqrt_nonneg μ_i]
        linarith only [hm, h2, h3,
          show 36 * t ^ 2 * μ_i ^ 2 * (5 * (1 + μ_i) * σ2) = 180 * (t * μ_i + t * μ_i ^ 2) * (t * μ_i * σ2) by ring]
      have hm_Z : |S.Z_W - 1| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
          ≤ 10 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 + 25 * ((b : ℝ) ^ 5 + 1) * τ_tail := by
        have hεH_le : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2 ≤ 35 * t ^ 2 * μ_i ^ 2 := by
          have hC2_μ2 : x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ μ_i ^ 2 := by
            have := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ (1 / 2 : ℝ) * μ_i by have := S.hμ_nn; positivity)
            nlinarith only [hC2_le, this, sq_nonneg μ_i]
          have h1 := mul_le_mul_of_nonneg_left hC2_μ2 (show 0 ≤ 30 * t ^ 2 by positivity)
          have h2 : 4000 * t ^ 4 * μ_i ^ 4 * σ2 ≤ 5 * t ^ 2 * μ_i ^ 2 := by
            have h2a := mul_le_mul_of_nonneg_left hσ2_le_μ (show 0 ≤ 4000 * t ^ 4 * μ_i ^ 4 by positivity)
            have h2b : t ^ 2 * μ_i ^ 3 ≤ (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
              rw [show t ^ 2 * μ_i ^ 3 = (t * μ_i) * (t * μ_i ^ 2) by ring]
              exact mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
            have h2c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2b (by norm_num : (0 : ℝ) ≤ 4000))
              (show 0 ≤ t ^ 2 * μ_i ^ 2 by positivity)
            have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 := by positivity
            linarith only [h2a, h2c, hnn,
              show 4000 * t ^ 4 * μ_i ^ 4 * μ_i = 4000 * (t ^ 2 * μ_i ^ 3) * (t ^ 2 * μ_i ^ 2) by ring]
          linarith only [S.hEW_H2, h1, h2,
            show 30 * t ^ 2 * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
                = 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
        have hZW_crude : |S.Z_W - 1| ≤ t * μ_i + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.htμ (by norm_num : (0 : ℝ) ≤ 70))
            (show 0 ≤ t * μ_i by have := S.ht0; have := S.hμ_nn; positivity)
          have hnn : 0 ≤ t * μ_i := by have := S.ht0; have := S.hμ_nn; positivity
          linarith only [S.hZW_diff, hεH_le, h1, hnn, show 70 * (t * μ_i) * (t * μ_i) = 70 * t ^ 2 * μ_i ^ 2 by ring]
        have hz3_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 :=
          Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_W_nn m) (by positivity)
        have hz3_σ : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
            ≤ 10 * (1 + Real.sqrt μ_i) * σ2 := by
          have hz3 := binom_abs_Z_cube_le b S.hxt0.le S.hxt1.le
          have hsr : 1 + Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * (1 + Real.sqrt μ_i) := by
            have h1 : Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * Real.sqrt μ_i := by
              have hsq : Real.sqrt (S.x_til * (b : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt μ_i) ^ 2 := by
                rw [Real.sq_sqrt (by have := S.hxt0; positivity), mul_pow, Real.sq_sqrt S.hμ_nn]
                nlinarith only [S.hxt_b_le, S.hμ_nn]
              nlinarith only [hsq, Real.sqrt_nonneg (S.x_til * (b : ℝ)), Real.sqrt_nonneg μ_i]
            linarith only [h1, Real.sqrt_nonneg μ_i]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 5)) hσ2W_le hσ2W_nn (by positivity)
          have hnn : 0 ≤ (1 + Real.sqrt μ_i) * σ2 := by positivity
          dsimp only [σ2W] at hm
          linarith only [hz3, hm, hnn,
            show 5 * ((11 / 10 : ℝ) * (1 + Real.sqrt μ_i)) * ((121 / 100 : ℝ) * σ2)
                = (6655 / 1000 : ℝ) * ((1 + Real.sqrt μ_i) * σ2) by ring,
            show 10 * (1 + Real.sqrt μ_i) * σ2 = 10 * ((1 + Real.sqrt μ_i) * σ2) by ring]
        have hz3_b : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 ≤ (b : ℝ) ^ 3 := by
          calc ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
              ≤ ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (b : ℝ) ^ 3 :=
                Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz_b m hm) 3) (hpmf_W_nn m)
            _ = (b : ℝ) ^ 3 * ∑ m ∈ range (b + 1), binomPMF b S.x_til m := by rw [← Finset.sum_mul, mul_comm]
            _ = (b : ℝ) ^ 3 := by rw [binomPMF_sum_eq_one, mul_one]
        have hm := mul_le_mul_of_nonneg_right hZW_crude hz3_nn
        have hp1 := mul_le_mul_of_nonneg_left hz3_σ (show 0 ≤ t * μ_i by have := S.ht0; have := S.hμ_nn; positivity)
        have hp2 := mul_le_mul_of_nonneg_left hz3_b (show 0 ≤ 8 * ((b : ℝ) ^ 2 + 1) * τ_tail by have := S.hτ_nn; positivity)
        have hb23 : 8 * ((b : ℝ) ^ 2 + 1) * (b : ℝ) ^ 3 ≤ 25 * ((b : ℝ) ^ 5 + 1) := by
          have hb35' : (b : ℝ) ^ 3 ≤ 2 * ((b : ℝ) ^ 5 + 1) := by linarith only [hb35]
          have hb5_nn : 0 ≤ (b : ℝ) ^ 5 := by positivity
          linarith only [hb35', hb5_nn, show 8 * ((b : ℝ) ^ 2 + 1) * (b : ℝ) ^ 3 = 8 * (b : ℝ) ^ 5 + 8 * (b : ℝ) ^ 3 by ring]
        have hp2' := mul_le_mul_of_nonneg_right hb23 S.hτ_nn
        linarith only [hm, hp1, hp2, hp2',
          show (t * μ_i + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail) * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
              = t * μ_i * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
                + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) by ring,
          show t * μ_i * (10 * (1 + Real.sqrt μ_i) * σ2) = 10 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 by ring,
          show 8 * ((b : ℝ) ^ 2 + 1) * τ_tail * (b : ℝ) ^ 3 = 8 * ((b : ℝ) ^ 2 + 1) * (b : ℝ) ^ 3 * τ_tail by ring]
      have ha := mul_le_mul_of_nonneg_left (add_le_add hm_Q hm_L) (show 0 ≤ 16 * |θ| ^ 3 by positivity)
      have hb' := mul_le_mul_of_nonneg_left hm_Z (show 0 ≤ 8 * |θ| ^ 3 by positivity)
      have hnn1 : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 := by have := S.ht0; have := S.hμ_nn; positivity
      have hnn2 : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
      linarith only [hsum1, ha, hb', hnn1, hnn2,
        show 16 * |θ| ^ 3 * (1200 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 + t * μ_i * (1 + Real.sqrt μ_i) * σ2)
            = 19216 * (t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3) by ring,
        show 8 * |θ| ^ 3 * (10 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 + 25 * ((b : ℝ) ^ 5 + 1) * τ_tail)
            = 80 * (t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3) + 200 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring,
        show 8 * |θ| ^ 3 * |S.Z_W - 1| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
            = 8 * |θ| ^ 3 * (|S.Z_W - 1| * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)) by ring]
    have htri := norm_add_le
      (∑ m ∈ S_core, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)))
      (∑ m ∈ S_tail, ((p m - binomPMF b S.x_til m : ℝ) : ℂ) * g3Rem θ ((m : ℝ) - S.x_til * (b : ℝ)))
    have hnn : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
    linarith only [htri, hcore_r, htail_r, hnn]
  have hTermB : ‖(Rem_p - Rem_W) * Complex.exp (u_W : ℂ)‖
      ≤ 40200 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 5600 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
    rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u_W)]
    have htri : ‖Rem_p - Rem_W‖ ≤ ‖Rem_p - Rem_W'‖ + ‖Rem_W' - Rem_W‖ := by
      have := norm_add_le (Rem_p - Rem_W') (Rem_W' - Rem_W)
      rwa [sub_add_sub_cancel] at this
    have hm := mul_le_mul (le_trans htri (add_le_add hRem_shift hRem_tilt)) heW_le (Real.exp_pos _).le
      (by have := S.ht0; have := S.hμ_nn; have := S.hτ_nn; positivity)
    linarith only [hm]
  -- Term C: `‖Rem_p * ((Real.exp u_p - Real.exp u_W : ℝ) : ℂ)‖`.
  have hTermC : ‖Rem_p * (((Real.exp u_p - Real.exp u_W : ℝ) : ℂ))‖
      ≤ 500 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 1000 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
    have hexp_diff : |Real.exp u_p - Real.exp u_W| ≤ (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 := by
      have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (s := Set.Icc (min u_p u_W) (max u_p u_W)) (C := 2)
        (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
          have hu0 : 0 ≤ u := le_trans (le_min hup_nn huW_nn) hu.1
          have hu1 : u ≤ 1 / 10 := le_trans hu.2 (max_le hup_le (by linarith only [huW_le]))
          have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := u) (by rw [abs_of_nonneg hu0]; linarith only [hu1]))).2
          nlinarith only [h, hu0, hu1])
        (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
      have hdu : |u_p - u_W| ≤ (10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2 / 2 := by
        dsimp only [u_p, u_W]
        rw [show σ2_til * θ ^ 2 / 2 - σ2W * θ ^ 2 / 2 = (σ2_til - σ2W) * (θ ^ 2 / 2) by ring,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2)]
        have hm := mul_le_mul_of_nonneg_right hvar_diff (by positivity : 0 ≤ θ ^ 2 / 2)
        linarith only [hm]
      linarith only [hLip, hdu]
    have hRem_p_bd : ‖Rem_p‖ ≤ 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) := by
      dsimp only [Rem_p]
      calc ‖∑ m ∈ range (b + 1), (p m : ℂ) * g3Rem θ ((m : ℝ) - μ_til)‖
          ≤ ∑ m ∈ range (b + 1), ‖(p m : ℂ) * g3Rem θ ((m : ℝ) - μ_til)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ range (b + 1), p m * (4 * |θ| ^ 3 * |(m : ℝ) - μ_til| ^ 3) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn m)]
            exact mul_le_mul_of_nonneg_left (cexp_I_taylor3_bound θ _) (hp_nn m)
        _ = 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    -- Bound `E_p[|m - μ_til|^3]` in two ways: (1) `≤ 170 (1 + √μ_i) σ2 + 150 (b^3 + 1) τ_tail`, (2) `≤ b * σ2_til`.
    have hEp3_1 : ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3
        ≤ 170 * (1 + Real.sqrt μ_i) * σ2 + 150 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
      have hcube : ∀ m : ℕ, |(m : ℝ) - μ_til| ^ 3 ≤ 4 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 + 4 * |Δμ| ^ 3 := fun m => by
        have htri : |(m : ℝ) - μ_til| ≤ |(m : ℝ) - S.x_til * (b : ℝ)| + |Δμ| := by
          have := abs_sub ((m : ℝ) - S.x_til * (b : ℝ)) Δμ
          rwa [show (m : ℝ) - S.x_til * (b : ℝ) - Δμ = (m : ℝ) - μ_til by dsimp only [Δμ]; ring] at this
        have h1 := pow_le_pow_left₀ (abs_nonneg _) htri 3
        have h2 : (|(m : ℝ) - S.x_til * (b : ℝ)| + |Δμ|) ^ 3
            ≤ 4 * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 + 4 * |Δμ| ^ 3 := by
          have hnn := mul_nonneg (add_nonneg (abs_nonneg ((m : ℝ) - S.x_til * (b : ℝ))) (abs_nonneg Δμ))
            (sq_nonneg (|(m : ℝ) - S.x_til * (b : ℝ)| - |Δμ|))
          nlinarith only [hnn]
        linarith only [h1, h2]
      have hsum_le : ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3
          ≤ 4 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) + 4 * |Δμ| ^ 3 := by
        calc ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3
            ≤ ∑ m ∈ range (b + 1), (4 * (p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) + (4 * |Δμ| ^ 3) * p m) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hm := mul_le_mul_of_nonneg_left (hcube m) (hp_nn m); linarith only [hm]
          _ = 4 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) + 4 * |Δμ| ^ 3 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, mul_one]
      have hp_ZW3 : ∑ m ∈ range (b + 1), p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
          ≤ 40 * (1 + Real.sqrt μ_i) * σ2 + 2 * (b : ℝ) ^ 3 * τ_tail := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
            (fun m => p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)).symm
        have hst : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star) = S_tail := by
          ext m; simp [S_tail, not_le]
        rw [hsp, hst]
        have hc : ∑ m ∈ S_core, p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 ≤ 40 * (1 + Real.sqrt μ_i) * σ2 := by
          have hp_le4W : ∀ m ∈ S_core, p m ≤ 4 * binomPMF b S.x_til m := fun m hm => by
            dsimp only [p]; rw [S.hp_core m hm]
            have he : Real.exp (S.H m) ≤ 2 := by
              have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := S.H m) (by linarith only [S.hH_core_abs m hm]))).2
              have hle : S.H m ≤ 1 / 5 := (abs_le.mp (S.hH_core_abs m hm)).2
              have hsq : (S.H m) ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith only [S.hH_core_abs m hm, abs_nonneg (S.H m)]
              linarith only [h, hle, hsq]
            rw [div_le_iff₀ hZ_W_pos]
            have h1 := mul_le_mul_of_nonneg_left he (hpmf_W_nn m)
            have h2 := mul_le_mul_of_nonneg_left S.hZW_half (show 0 ≤ 4 * binomPMF b S.x_til m by have := hpmf_W_nn m; positivity)
            linarith only [h1, h2]
          have hz3 := binom_abs_Z_cube_le b S.hxt0.le S.hxt1.le
          have hsr : 1 + Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * (1 + Real.sqrt μ_i) := by
            have h1 : Real.sqrt (S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * Real.sqrt μ_i := by
              have hsq : Real.sqrt (S.x_til * (b : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt μ_i) ^ 2 := by
                rw [Real.sq_sqrt (by have := S.hxt0; positivity), mul_pow, Real.sq_sqrt S.hμ_nn]
                nlinarith only [S.hxt_b_le, S.hμ_nn]
              nlinarith only [hsq, Real.sqrt_nonneg (S.x_til * (b : ℝ)), Real.sqrt_nonneg μ_i]
            linarith only [h1, Real.sqrt_nonneg μ_i]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 5)) hσ2W_le hσ2W_nn (by positivity)
          dsimp only [σ2W] at hm
          have h4 := mul_le_mul_of_nonneg_left (le_trans hz3 hm) (by norm_num : (0 : ℝ) ≤ 4)
          have hnn : 0 ≤ (1 + Real.sqrt μ_i) * σ2 := by positivity
          calc ∑ m ∈ S_core, p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
              ≤ ∑ m ∈ S_core, 4 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have := mul_le_mul_of_nonneg_right (hp_le4W m hm) (by positivity : 0 ≤ |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)
                linarith only [this]
            _ ≤ ∑ m ∈ range (b + 1), 4 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => by have := hpmf_W_nn m; positivity
            _ = 4 * ∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 := (Finset.mul_sum _ _ _).symm
            _ ≤ 40 * (1 + Real.sqrt μ_i) * σ2 := by
                linarith only [h4, hnn,
                  show 4 * (5 * ((11 / 10 : ℝ) * (1 + Real.sqrt μ_i)) * ((121 / 100 : ℝ) * σ2))
                      = (26620 / 1000 : ℝ) * ((1 + Real.sqrt μ_i) * σ2) by ring,
                  show 40 * (1 + Real.sqrt μ_i) * σ2 = 40 * ((1 + Real.sqrt μ_i) * σ2) by ring]
        have ht : ∑ m ∈ S_tail, p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 ≤ 2 * (b : ℝ) ^ 3 * τ_tail := by
          calc ∑ m ∈ S_tail, p m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3
              ≤ ∑ m ∈ S_tail, p m * (b : ℝ) ^ 3 :=
                Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz_b m (Finset.mem_filter.mp hm).1) 3) (hp_nn m)
            _ = (b : ℝ) ^ 3 * ∑ m ∈ S_tail, p m := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ (b : ℝ) ^ 3 * (2 * τ_tail) := mul_le_mul_of_nonneg_left S.htail_p (by positivity)
            _ = 2 * (b : ℝ) ^ 3 * τ_tail := by ring
        linarith only [hc, ht]
      have hΔ3_le : |Δμ| ^ 3 ≤ σ2 + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
        have h1 : |Δμ| ^ 3 ≤ |Δμ| := by
          have hsq : |Δμ| ^ 2 ≤ 1 := by nlinarith only [hΔμ_le1, abs_nonneg Δμ]
          nlinarith only [hsq, abs_nonneg Δμ]
        have ha : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * σ2 := by
          have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
            nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [S.hμ_nn]), Real.sqrt_nonneg (1 + μ_i), S.hμ_nn]
          have hm := mul_le_mul_of_nonneg_left (mul_le_mul hsr hC2_le (by positivity) (by linarith only [S.hμ_nn])) (show 0 ≤ 5000 * t ^ 2 by positivity)
          have ht2 : 2500 * (t * (1 + μ_i)) * (t * μ_i) ≤ 1 / 2 := by
            have := mul_le_mul ht1μ S.htμ (by have := S.ht0; have := S.hμ_nn; positivity) (by norm_num)
            linarith only [this]
          have hm2 := mul_le_mul_of_nonneg_right ht2 hσ2_nn
          linarith only [hm, hm2,
            show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
                = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))) by ring,
            show 5000 * t ^ 2 * ((1 + μ_i) * ((1 / 2 : ℝ) * μ_i * σ2)) = 2500 * (t * (1 + μ_i)) * (t * μ_i) * σ2 by ring]
        have hb' : 500 * t ^ 2 * μ_i ^ 2 * σ2 ≤ (1 / 2 : ℝ) * σ2 := by
          have h2 : 500 * t ^ 2 * μ_i ^ 2 ≤ 1 / 2 := by
            rw [show 500 * t ^ 2 * μ_i ^ 2 = 500 * (t * μ_i) ^ 2 by ring]
            have := pow_le_pow_left₀ (by have := S.ht0; have := S.hμ_nn; positivity) S.htμ 2; linarith only [this]
          exact mul_le_mul_of_nonneg_right h2 hσ2_nn
        linarith only [h1, hΔμ_bd, ha, hb']
      have hσ_le : σ2 ≤ (1 + Real.sqrt μ_i) * σ2 := by nlinarith only [hσ2_nn, Real.sqrt_nonneg μ_i]
      have hnn1 : 0 ≤ (1 + Real.sqrt μ_i) * σ2 := by positivity
      have hnn : 0 ≤ (b : ℝ) ^ 3 * τ_tail := by have := S.hτ_nn; positivity
      linarith only [hsum_le, hp_ZW3, hΔ3_le, hσ_le, hnn1, hnn, S.hτ_nn]
    have hEp3_2 : ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3 ≤ (b : ℝ) * σ2_til := by
      have hμ_ge0 : 0 ≤ μ_til := Finset.sum_nonneg fun m _ => mul_nonneg (hp_nn m) (Nat.cast_nonneg m)
      have hμ_leb : μ_til ≤ (b : ℝ) := by
        calc μ_til ≤ ∑ m ∈ range (b + 1), p m * (b : ℝ) :=
              Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (hp_nn m)
          _ = (b : ℝ) * ∑ m ∈ range (b + 1), p m := by rw [← Finset.sum_mul, mul_comm]
          _ = (b : ℝ) := by rw [hp_sum, mul_one]
      calc ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3
          ≤ ∑ m ∈ range (b + 1), (b : ℝ) * (p m * ((m : ℝ) - μ_til) ^ 2) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hdiff : |(m : ℝ) - μ_til| ≤ (b : ℝ) := by
              rw [abs_le]; constructor <;> linarith only [hmb, hμ_ge0, hμ_leb, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            have hcube : |(m : ℝ) - μ_til| ^ 3 ≤ (b : ℝ) * ((m : ℝ) - μ_til) ^ 2 := by
              rw [show |(m : ℝ) - μ_til| ^ 3 = |(m : ℝ) - μ_til| * |(m : ℝ) - μ_til| ^ 2 by ring, sq_abs]
              exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
            have hm' := mul_le_mul_of_nonneg_left hcube (hp_nn m); linarith only [hm']
        _ = (b : ℝ) * σ2_til := (Finset.mul_sum _ _ _).symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm := mul_le_mul hRem_p_bd hexp_diff (abs_nonneg _) (by
      have : 0 ≤ ∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3 := Finset.sum_nonneg fun m _ => mul_nonneg (hp_nn m) (by positivity)
      positivity)
    have hp1 : 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) * (10 * t * μ_i * σ2 * θ ^ 2)
        ≤ 500 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 + 400 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEp3_1 (show 0 ≤ 4 * |θ| ^ 3 by positivity))
        (show 0 ≤ 10 * t * μ_i * σ2 * θ ^ 2 by have := S.ht0; have := S.hμ_nn; positivity)
      have ha : 4 * |θ| ^ 3 * (170 * (1 + Real.sqrt μ_i) * σ2) * (10 * t * μ_i * σ2 * θ ^ 2)
          ≤ 500 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 := by
        have h2 := mul_le_mul_of_nonneg_left hσθ (show 0 ≤ 6800 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 by have := S.ht0; have := S.hμ_nn; positivity)
        have hnn : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 := by have := S.ht0; have := S.hμ_nn; positivity
        dsimp only [σ2] at h2 ⊢
        linarith only [h2, hnn,
          show 4 * |θ| ^ 3 * (170 * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x))) * (10 * t * μ_i * ((b : ℝ) * x * (1 - x)) * θ ^ 2)
              = 6800 * t * μ_i * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) * |θ| ^ 3 * ((b : ℝ) * x * (1 - x) * θ ^ 2) by ring,
          show 6800 * t * μ_i * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) * |θ| ^ 3 * (1 / 20 : ℝ)
              = 340 * (t * μ_i * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) * |θ| ^ 3) by ring,
          show 500 * t * μ_i * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) * |θ| ^ 3
              = 500 * (t * μ_i * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) * |θ| ^ 3) by ring]
      have hb' : 4 * |θ| ^ 3 * (150 * ((b : ℝ) ^ 3 + 1) * τ_tail) * (10 * t * μ_i * σ2 * θ ^ 2)
          ≤ 400 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
        have h2 : 10 * t * μ_i * (σ2 * θ ^ 2) ≤ 1 / 200 := by
          have := mul_le_mul (show 10 * t * μ_i ≤ 1 / 100 by linarith only [S.htμ]) hσθ (by positivity) (by norm_num)
          dsimp only [σ2]; linarith only [this]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 600 * ((b : ℝ) ^ 3 + 1) * τ_tail * |θ| ^ 3 by have := S.hτ_nn; positivity)
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb35 (by norm_num : (0 : ℝ) ≤ 3)) (show 0 ≤ τ_tail * |θ| ^ 3 by have := S.hτ_nn; positivity)
        have hnn : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
        linarith only [h3, h4, hnn,
          show 4 * |θ| ^ 3 * (150 * ((b : ℝ) ^ 3 + 1) * τ_tail) * (10 * t * μ_i * σ2 * θ ^ 2)
              = 600 * ((b : ℝ) ^ 3 + 1) * τ_tail * |θ| ^ 3 * (10 * t * μ_i * (σ2 * θ ^ 2)) by ring,
          show 600 * ((b : ℝ) ^ 3 + 1) * τ_tail * |θ| ^ 3 * (1 / 200 : ℝ) = 3 * ((b : ℝ) ^ 3 + 1) * (τ_tail * |θ| ^ 3) by ring,
          show 3 * (2 * ((b : ℝ) ^ 5 + 1)) * (τ_tail * |θ| ^ 3) = 6 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring,
          show 400 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 = 400 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring]
      linarith only [h1, ha, hb',
        show 4 * |θ| ^ 3 * (170 * (1 + Real.sqrt μ_i) * σ2 + 150 * ((b : ℝ) ^ 3 + 1) * τ_tail) * (10 * t * μ_i * σ2 * θ ^ 2)
            = 4 * |θ| ^ 3 * (170 * (1 + Real.sqrt μ_i) * σ2) * (10 * t * μ_i * σ2 * θ ^ 2)
              + 4 * |θ| ^ 3 * (150 * ((b : ℝ) ^ 3 + 1) * τ_tail) * (10 * t * μ_i * σ2 * θ ^ 2) by ring]
    have hp2 : 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2)
        ≤ 600 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEp3_2 (show 0 ≤ 4 * |θ| ^ 3 by positivity))
        (show 0 ≤ 200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2 by have := S.hτ_nn; positivity)
      have h2 : σ2_til * θ ^ 2 ≤ 1 / 5 := by dsimp only [u_p] at hup_le; linarith only [hup_le]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 800 * ((b : ℝ) * ((b : ℝ) ^ 4 + 1)) * τ_tail * |θ| ^ 3 by have := S.hτ_nn; positivity)
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_mul4 (by norm_num : (0 : ℝ) ≤ 160)) (show 0 ≤ τ_tail * |θ| ^ 3 by have := S.hτ_nn; positivity)
      have hnn : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
      linarith only [h1, h3, h4, hnn,
        show 4 * |θ| ^ 3 * ((b : ℝ) * σ2_til) * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2)
            = 800 * ((b : ℝ) * ((b : ℝ) ^ 4 + 1)) * τ_tail * |θ| ^ 3 * (σ2_til * θ ^ 2) by ring,
        show 800 * ((b : ℝ) * ((b : ℝ) ^ 4 + 1)) * τ_tail * |θ| ^ 3 * (1 / 5 : ℝ)
            = 160 * ((b : ℝ) * ((b : ℝ) ^ 4 + 1)) * (τ_tail * |θ| ^ 3) by ring,
        show 160 * (2 * ((b : ℝ) ^ 5 + 1)) * (τ_tail * |θ| ^ 3) = 320 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring,
        show 600 * ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 = 600 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) by ring]
    linarith only [hm, hp1, hp2,
      show 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3)
            * ((10 * t * μ_i * σ2 + 200 * ((b : ℝ) ^ 4 + 1) * τ_tail) * θ ^ 2)
          = 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) * (10 * t * μ_i * σ2 * θ ^ 2)
            + 4 * |θ| ^ 3 * (∑ m ∈ range (b + 1), p m * |(m : ℝ) - μ_til| ^ 3) * (200 * ((b : ℝ) ^ 4 + 1) * τ_tail * θ ^ 2) by ring]
  -- Combine Terms A, B, C via triangle inequality!
  change ‖φ_p * Complex.exp (u_p : ℂ) - (bernStripCF S.x_til θ) ^ b‖ ≤ _
  rw [hmaster]
  have htri1 := norm_add_le
    (((((1 - u_p) * Real.exp u_p - (1 - u_W) * Real.exp u_W : ℝ) : ℂ)) + (Rem_p - Rem_W) * Complex.exp (u_W : ℂ))
    (Rem_p * (((Real.exp u_p - Real.exp u_W : ℝ) : ℂ)))
  have htri2 := norm_add_le
    ((((1 - u_p) * Real.exp u_p - (1 - u_W) * Real.exp u_W : ℝ) : ℂ))
    ((Rem_p - Rem_W) * Complex.exp (u_W : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs] at htri2
  have hnn1 : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * σ2 * |θ| ^ 3 := by have := S.ht0; have := S.hμ_nn; positivity
  have hnn2 : 0 ≤ t * μ_i ^ 2 * σ2 * θ ^ 4 := by have := S.ht0; positivity
  have hnn3 : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3 := by have := S.hτ_nn; positivity
  have hnn4 : 0 ≤ ((b : ℝ) ^ 5 + 1) * τ_tail * θ ^ 4 := by have := S.hτ_nn; positivity
  linarith only [htri1, htri2, hTermA, hTermB, hTermC, hnn1, hnn2, hnn3, hnn4,
    show 10000 * ((b : ℝ) ^ 5 + 1) * τ_tail * (|θ| ^ 3 + θ ^ 4)
        = 10000 * (((b : ℝ) ^ 5 + 1) * τ_tail * |θ| ^ 3) + 10000 * (((b : ℝ) ^ 5 + 1) * τ_tail * θ ^ 4) by ring]

/-! ### Part 3: IVT Existence of Mean-Matching Tilt `α*` -/

/-- Continuity of `α ↦ tiltedColPMF b x A α m` for any `x ∈ (0, 1)`. -/
private lemma continuous_tiltedColPMF {b : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (A : ℕ → ℝ) (m : ℕ) :
    Continuous (fun α : ℝ => tiltedColPMF b x A α m) := by
  unfold tiltedColPMF
  refine Continuous.div (by fun_prop) (by fun_prop) (fun α => (tiltedColZ_pos b hx0 hx1 A α).ne')

set_option maxHeartbeats 400000 in
/-- **Existence of mean-matching tilt `α* ∈ [-2 t μ_i, 2 t μ_i]`:**
For a row with column capacities `b : Fin k → ℕ` summing to `n_i` and `x = a_i / n_i`,
if `Engine1ColSetup` holds for every column `b j ≥ 1` at the two endpoints `α = ± 2 t μ_i`,
then there exists `α* ∈ [-2 t μ_i, 2 t μ_i]` whose tilted column means sum to `a_i`. -/
public theorem exists_engine1_alpha_star {k a_i : ℕ} {b : Fin k → ℕ}
    {x t h δ_lin R_star M_A μ_i τ_tail : ℝ}
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5)
    (ht0 : 0 < t) (hμ_nn : 0 ≤ μ_i) (htμ : t * μ_i ≤ 1 / 10000) (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (hτ_nn : 0 ≤ τ_tail)
    (hsum_xb : ∑ j : Fin k, x * (b j : ℝ) = (a_i : ℝ))
    (hδ_le : ∀ j : Fin k, 1 ≤ b j → |δ_lin * ((b j : ℝ) - 1)| ≤ t * μ_i)
    (hτ_sum : 30 * (∑ j : Fin k, ((b j : ℝ) ^ 3 + 1)) * τ_tail
        ≤ (1 / 10 : ℝ) * t * μ_i * (∑ j : Fin k, (b j : ℝ) * x * (1 - x)))
    (hS_lo : ∀ j : Fin k, 1 ≤ b j →
      Engine1ColSetup (b j) x t h δ_lin (-(2 * t * μ_i)) R_star M_A μ_i τ_tail)
    (hS_hi : ∀ j : Fin k, 1 ≤ b j →
      Engine1ColSetup (b j) x t h δ_lin (2 * t * μ_i) R_star M_A μ_i τ_tail) :
    ∃ α_star : ℝ, |α_star| ≤ 2 * t * μ_i ∧
      ∑ j : Fin k, (∑ m ∈ range (b j + 1),
        tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star m * (m : ℝ)) = (a_i : ℝ) := by
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  let f : ℝ → ℝ := fun α => ∑ j : Fin k, ∑ m ∈ range (b j + 1),
    tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α m * (m : ℝ)
  have hf_cont : Continuous f := by
    have hsum_cont : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun α => ∑ i ∈ s, g i α) := by
      intro ι s g hg
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have h1 : (fun α => ∑ i ∈ Finset.cons a s ha, g i α) = fun α => g a α + ∑ i ∈ s, g i α := by
          funext α; exact Finset.sum_cons ha
        rw [h1]
        exact (hg a (Finset.mem_cons_self a s)).add (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
    exact hsum_cont Finset.univ
      (fun j α => ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α m * (m : ℝ))
      fun j _ => hsum_cont (range (b j + 1))
        (fun m α => tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α m * (m : ℝ))
        fun m _ => (continuous_tiltedColPMF hx0 hx1 _ m).mul continuous_const
  -- Helper: for `b = 0`, mean is `0 = x * 0`.
  have hzero_col : ∀ j : Fin k, b j = 0 → ∀ α : ℝ,
      (∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α m * (m : ℝ))
        - x * (b j : ℝ) = 0 := fun j hbj α => by
    rw [hbj]; simp
  -- Endpoint 1: `f (-(2 * t * μ_i)) ≥ a_i`.
  have hlo : (a_i : ℝ) ≤ f (-(2 * t * μ_i)) := by
    have hdiff : f (-(2 * t * μ_i)) - (a_i : ℝ)
        = ∑ j : Fin k, ((∑ m ∈ range (b j + 1),
            tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) (-(2 * t * μ_i)) m * (m : ℝ))
            - x * (b j : ℝ)) := by
      dsimp only [f]; rw [← hsum_xb, Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin k,
        (1 / 2 : ℝ) * t * μ_i * ((b j : ℝ) * x * (1 - x)) - 30 * ((b j : ℝ) ^ 3 + 1) * τ_tail
          ≤ (∑ m ∈ range (b j + 1),
              tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) (-(2 * t * μ_i)) m * (m : ℝ))
            - x * (b j : ℝ) := fun j => by
      by_cases hbj : b j = 0
      · rw [hzero_col j hbj, hbj]; simp only [Nat.cast_zero, zero_mul, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_add, mul_one]
        linarith only [hτ_nn]
      · have hbj1 : 1 ≤ b j := Nat.one_le_iff_ne_zero.mpr hbj
        set S := hS_lo j hbj1
        have hms := tiltedCol_mean_shift_of_setup S
        dsimp only at hms
        set σ2 : ℝ := (b j : ℝ) * x * (1 - x)
        have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
        have hlin := (binomPMF_mul_exp_linear (b j) (c := S.c) hx0 hx1).2.2.2.2.2.2.2
        have hc_ge : t * μ_i ≤ S.c := by
          rw [S.hc_eq]; have := (abs_le.mp (hδ_le j hbj1)).1; linarith only [this]
        have hc_abs : |S.c| ≤ 3 * t * μ_i := by
          rw [S.hc_eq]
          have := abs_sub (δ_lin * ((b j : ℝ) - 1)) (-(2 * t * μ_i))
          rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * t * μ_i)] at this
          linarith only [this, hδ_le j hbj1]
        have hxt_lo : (9 / 10 : ℝ) * t * μ_i * σ2 ≤ (S.x_til - x) * (b j : ℝ) := by
          have h1 := hlin (by linarith only [hc_abs, htμ])
          rw [← S.hxt_eq] at h1
          have h2 : 6 * S.c ^ 2 ≤ (1 / 10 : ℝ) * t * μ_i := by
            have hsq : S.c ^ 2 ≤ 9 * t ^ 2 * μ_i ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg S.c) hc_abs 2; rw [sq_abs] at this
              linarith only [this, show (3 * t * μ_i) ^ 2 = 9 * t ^ 2 * μ_i ^ 2 by ring]
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 54))
              (show 0 ≤ t * μ_i by positivity)
            have hnn : 0 ≤ t * μ_i := by positivity
            linarith only [hsq, h3, hnn, show 54 * (t * μ_i) * (t * μ_i) = 54 * t ^ 2 * μ_i ^ 2 by ring]
          have h3 : (9 / 10 : ℝ) * t * μ_i * (x * (1 - x)) ≤ S.x_til - x := by
            have hlo1 := (abs_le.mp h1).1
            have hm1 := mul_le_mul_of_nonneg_right hc_ge (show 0 ≤ x * (1 - x) by positivity)
            have hm2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x * (1 - x) by positivity)
            linarith only [hlo1, hm1, hm2,
              show 6 * S.c ^ 2 * (x * (1 - x)) = 6 * S.c ^ 2 * x * (1 - x) by ring,
              show S.c * (x * (1 - x)) = S.c * x * (1 - x) by ring]
          have hm := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (b j))
          dsimp only [σ2]
          linarith only [hm, show (9 / 10 : ℝ) * t * μ_i * (x * (1 - x)) * (b j : ℝ) = (9 / 10 : ℝ) * t * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
        have herr : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
            + 500 * t ^ 2 * μ_i ^ 2 * σ2 ≤ (4 / 10 : ℝ) * t * μ_i * σ2 := by
          have hC2_le : x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ) ≤ (1 / 2 : ℝ) * μ_i * σ2 := by
            rw [choose_two_cast]
            have hb2 : (b j : ℝ) * ((b j : ℝ) - 1) / 2 ≤ (b j : ℝ) ^ 2 / 2 := by nlinarith only [S.hb_ge1]
            have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
            have hxb1 : x * (1 - x) * (b j : ℝ) ≤ μ_i := by
              have hxb : 0 ≤ x * (b j : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg (b j))
              nlinarith only [S.hμ_ge, hxb, hx0, hx1]
            have h2 := mul_le_mul_of_nonneg_right hxb1 (show 0 ≤ (1 / 2 : ℝ) * σ2 by positivity)
            dsimp only [σ2] at h2 ⊢
            linarith only [h1, h2,
              show x ^ 2 * (1 - x) ^ 2 * ((b j : ℝ) ^ 2 / 2) = x * (1 - x) * (b j : ℝ) * ((1 / 2 : ℝ) * ((b j : ℝ) * x * (1 - x))) by ring,
              show μ_i * ((1 / 2 : ℝ) * ((b j : ℝ) * x * (1 - x))) = (1 / 2 : ℝ) * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
          have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
            nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [hμ_nn]), Real.sqrt_nonneg (1 + μ_i), hμ_nn]
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hsr hC2_le (by positivity) (by linarith only [hμ_nn])) (show 0 ≤ 5000 * t ^ 2 by positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1μ (by norm_num : (0 : ℝ) ≤ 2500)) (show 0 ≤ t * μ_i * σ2 by positivity)
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 500)) (show 0 ≤ t * μ_i * σ2 by positivity)
          have hnn : 0 ≤ t * μ_i * σ2 := by positivity
          linarith only [h1, h2, h3, hnn,
            show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
                = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ))) by ring,
            show 5000 * t ^ 2 * ((1 + μ_i) * ((1 / 2 : ℝ) * μ_i * σ2)) = 2500 * (t * (1 + μ_i)) * (t * μ_i * σ2) by ring,
            show 500 * (t * μ_i) * (t * μ_i * σ2) = 500 * t ^ 2 * μ_i ^ 2 * σ2 by ring]
        have hms_lo := (abs_le.mp hms).1
        linarith only [hms_lo, hxt_lo, herr]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
    have hτ_rew : ∑ j : Fin k, 30 * ((b j : ℝ) ^ 3 + 1) * τ_tail = 30 * (∑ j : Fin k, ((b j : ℝ) ^ 3 + 1)) * τ_tail := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hτ_rew] at hsum
    have hnn : 0 ≤ t * μ_i * (∑ j : Fin k, (b j : ℝ) * x * (1 - x)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    linarith only [hdiff, hsum, hτ_sum, hnn]
  -- Endpoint 2: `f (2 * t * μ_i) ≤ a_i`.
  have hhi : f (2 * t * μ_i) ≤ (a_i : ℝ) := by
    have hdiff : f (2 * t * μ_i) - (a_i : ℝ)
        = ∑ j : Fin k, ((∑ m ∈ range (b j + 1),
            tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) (2 * t * μ_i) m * (m : ℝ))
            - x * (b j : ℝ)) := by
      dsimp only [f]; rw [← hsum_xb, Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin k,
        (∑ m ∈ range (b j + 1),
            tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) (2 * t * μ_i) m * (m : ℝ))
          - x * (b j : ℝ)
          ≤ -(1 / 2 : ℝ) * t * μ_i * ((b j : ℝ) * x * (1 - x)) + 30 * ((b j : ℝ) ^ 3 + 1) * τ_tail := fun j => by
      by_cases hbj : b j = 0
      · rw [hzero_col j hbj, hbj]; simp only [Nat.cast_zero, zero_mul, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_add, mul_one]
        linarith only [hτ_nn]
      · have hbj1 : 1 ≤ b j := Nat.one_le_iff_ne_zero.mpr hbj
        set S := hS_hi j hbj1
        have hms := tiltedCol_mean_shift_of_setup S
        dsimp only at hms
        set σ2 : ℝ := (b j : ℝ) * x * (1 - x)
        have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
        have hlin := (binomPMF_mul_exp_linear (b j) (c := S.c) hx0 hx1).2.2.2.2.2.2.2
        have hc_le : S.c ≤ -(t * μ_i) := by
          rw [S.hc_eq]; have := (abs_le.mp (hδ_le j hbj1)).2; linarith only [this]
        have hc_abs : |S.c| ≤ 3 * t * μ_i := by
          rw [S.hc_eq]
          have := abs_sub (δ_lin * ((b j : ℝ) - 1)) (2 * t * μ_i)
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * t * μ_i)] at this
          linarith only [this, hδ_le j hbj1]
        have hxt_hi : (S.x_til - x) * (b j : ℝ) ≤ -(9 / 10 : ℝ) * t * μ_i * σ2 := by
          have h1 := hlin (by linarith only [hc_abs, htμ])
          rw [← S.hxt_eq] at h1
          have h2 : 6 * S.c ^ 2 ≤ (1 / 10 : ℝ) * t * μ_i := by
            have hsq : S.c ^ 2 ≤ 9 * t ^ 2 * μ_i ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg S.c) hc_abs 2; rw [sq_abs] at this
              linarith only [this, show (3 * t * μ_i) ^ 2 = 9 * t ^ 2 * μ_i ^ 2 by ring]
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 54))
              (show 0 ≤ t * μ_i by positivity)
            have hnn : 0 ≤ t * μ_i := by positivity
            linarith only [hsq, h3, hnn, show 54 * (t * μ_i) * (t * μ_i) = 54 * t ^ 2 * μ_i ^ 2 by ring]
          have h3 : S.x_til - x ≤ -(9 / 10 : ℝ) * t * μ_i * (x * (1 - x)) := by
            have hhi1 := (abs_le.mp h1).2
            have hm1 := mul_le_mul_of_nonneg_right hc_le (show 0 ≤ x * (1 - x) by positivity)
            have hm2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x * (1 - x) by positivity)
            linarith only [hhi1, hm1, hm2,
              show 6 * S.c ^ 2 * (x * (1 - x)) = 6 * S.c ^ 2 * x * (1 - x) by ring,
              show S.c * (x * (1 - x)) = S.c * x * (1 - x) by ring]
          have hm := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (b j))
          dsimp only [σ2]
          linarith only [hm, show -(9 / 10 : ℝ) * t * μ_i * (x * (1 - x)) * (b j : ℝ) = -(9 / 10 : ℝ) * t * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
        have herr : 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
            + 500 * t ^ 2 * μ_i ^ 2 * σ2 ≤ (4 / 10 : ℝ) * t * μ_i * σ2 := by
          have hC2_le : x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ) ≤ (1 / 2 : ℝ) * μ_i * σ2 := by
            rw [choose_two_cast]
            have hb2 : (b j : ℝ) * ((b j : ℝ) - 1) / 2 ≤ (b j : ℝ) ^ 2 / 2 := by nlinarith only [S.hb_ge1]
            have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
            have hxb1 : x * (1 - x) * (b j : ℝ) ≤ μ_i := by
              have hxb : 0 ≤ x * (b j : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg (b j))
              nlinarith only [S.hμ_ge, hxb, hx0, hx1]
            have h2 := mul_le_mul_of_nonneg_right hxb1 (show 0 ≤ (1 / 2 : ℝ) * σ2 by positivity)
            dsimp only [σ2] at h2 ⊢
            linarith only [h1, h2,
              show x ^ 2 * (1 - x) ^ 2 * ((b j : ℝ) ^ 2 / 2) = x * (1 - x) * (b j : ℝ) * ((1 / 2 : ℝ) * ((b j : ℝ) * x * (1 - x))) by ring,
              show μ_i * ((1 / 2 : ℝ) * ((b j : ℝ) * x * (1 - x))) = (1 / 2 : ℝ) * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
          have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
            nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [hμ_nn]), Real.sqrt_nonneg (1 + μ_i), hμ_nn]
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hsr hC2_le (by positivity) (by linarith only [hμ_nn])) (show 0 ≤ 5000 * t ^ 2 by positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1μ (by norm_num : (0 : ℝ) ≤ 2500)) (show 0 ≤ t * μ_i * σ2 by positivity)
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 500)) (show 0 ≤ t * μ_i * σ2 by positivity)
          have hnn : 0 ≤ t * μ_i * σ2 := by positivity
          linarith only [h1, h2, h3, hnn,
            show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
                = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ))) by ring,
            show 5000 * t ^ 2 * ((1 + μ_i) * ((1 / 2 : ℝ) * μ_i * σ2)) = 2500 * (t * (1 + μ_i)) * (t * μ_i * σ2) by ring,
            show 500 * (t * μ_i) * (t * μ_i * σ2) = 500 * t ^ 2 * μ_i ^ 2 * σ2 by ring]
        have hms_hi := (abs_le.mp hms).2
        linarith only [hms_hi, hxt_hi, herr]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
    have hτ_rew : ∑ j : Fin k, 30 * ((b j : ℝ) ^ 3 + 1) * τ_tail = 30 * (∑ j : Fin k, ((b j : ℝ) ^ 3 + 1)) * τ_tail := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hτ_rew] at hsum
    have hnn : 0 ≤ t * μ_i * (∑ j : Fin k, (b j : ℝ) * x * (1 - x)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    linarith only [hdiff, hsum, hτ_sum, hnn]
  -- Apply IVT on `[-(2 t μ_i), 2 t μ_i]`.
  have hle : -(2 * t * μ_i) ≤ 2 * t * μ_i := by nlinarith only [ht0, hμ_nn]
  have hivt := intermediate_value_Icc' hle hf_cont.continuousOn (⟨hhi, hlo⟩ : (a_i : ℝ) ∈ Set.Icc (f (2 * t * μ_i)) (f (-(2 * t * μ_i))))
  rcases hivt with ⟨α_star, hα_mem, hα_eq⟩
  exact ⟨α_star, abs_le.mpr hα_mem, hα_eq⟩

/-! ### Part 4: Summed Variance Shift & Exact `-(1/2) log(Σ̃_i / Σ_i)` Cancellation -/

/-- Elementary logarithm inequality: `u - 2 * u^2 ≤ Real.log (1 + u)` for `|u| ≤ 1/2`. -/
private lemma sub_two_sq_le_log_one_add {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h12 : 1 / 2 ≤ 1 + u := by linarith only [(abs_le.mp hu).1]
  have hpos : 0 < 1 + u := by linarith only [h12]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hge : u / (1 + u) ≤ Real.log (1 + u) := by
    have hrew : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
    linarith only [hlog, hrew]
  have hsub : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [hpos.ne']; ring
  have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith only [h12, sq_nonneg u]
  linarith only [hge, hsub, hdiv]

/-- **Summed Variance Shift & Exact `-(1/2) log(Σ̃_i / Σ_i)` Cancellation (Paper 13 Prop 5.1 / Thm 3.6):**
Given `α*` matching the row mean `∑_j μ̃_j = a_i = ∑_j x b_j` and `Engine1ColSetup` for all `b_j ≥ 1`,
proves:
1. `|Σ̃_i - Σ_i| ≤ 25 * t * μ_i * Σ_i + 400 * T_4` (and `Σ_i / 2 ≤ Σ̃_i ≤ 2 * Σ_i`);
2. `|Real.sqrt (Σ_i / Σ̃_i) - 1| ≤ 30 * t * μ_i + 500 * T_4 / Σ_i`;
3. `-(1/2) * Real.log (Σ̃_i / Σ_i) ≤ -(2 * h * x * (1 - x) / n_i) * ∑_j C(b_j, 2)
      + 200000 * t^2 * (1 + μ_i) * (x * (1 - x) / n_i) * ∑_j C(b_j, 2)
      + 3000 * t^2 * μ_i^2 + (1000 / Σ_i) * T_4`. -/
public theorem engine1_variance_shift_le {k a_i n_i : ℕ} {b : Fin k → ℕ}
    {x t h δ_lin α_star R_star M_A μ_i τ_tail : ℝ}
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5)
    (ht0 : 0 < t) (hμ_nn : 0 ≤ μ_i)
    (htμ : t * μ_i ≤ 1 / 10000) (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (hsum_b : (∑ j : Fin k, (b j : ℝ)) = (n_i : ℝ))
    (hn_pos : (0 : ℝ) < (n_i : ℝ))
    (hsum_xb : ∑ j : Fin k, x * (b j : ℝ) = (a_i : ℝ))
    (hmean_match : ∑ j : Fin k, (∑ m ∈ range (b j + 1),
        tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star m * (m : ℝ)) = (a_i : ℝ))
    (hτ_nn : 0 ≤ τ_tail)
    (hT4_small : 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
        ≤ (1 / 100 : ℝ) * ((n_i : ℝ) * x * (1 - x)))
    (hS : ∀ j : Fin k, 1 ≤ b j →
      Engine1ColSetup (b j) x t h δ_lin α_star R_star M_A μ_i τ_tail) :
    let p : Fin k → ℕ → ℝ := fun j => tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star
    let μ_til : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), p j m * (m : ℝ)
    let Si : ℝ := (n_i : ℝ) * x * (1 - x)
    let S_til : ℝ := ∑ j : Fin k, ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2
    let T4 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
    |S_til - Si| ≤ 25 * t * μ_i * Si + 400 * T4
    ∧ Si / 2 ≤ S_til
    ∧ S_til ≤ 2 * Si
    ∧ |Real.sqrt (Si / S_til) - 1| ≤ 30 * t * μ_i + 500 * T4 / Si
    ∧ -(1 / 2 : ℝ) * Real.log (S_til / Si)
        ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 200000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 3000 * t ^ 2 * μ_i ^ 2 + (1000 / Si) * T4 := by
  intro p μ_til Si S_til T4
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hSi_pos : 0 < Si := by dsimp only [Si]; positivity
  have hT4_nn : 0 ≤ T4 := mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) hτ_nn
  have hSi_eq : Si = ∑ j : Fin k, (b j : ℝ) * x * (1 - x) := by
    dsimp only [Si]; rw [← hsum_b, Finset.sum_mul, Finset.sum_mul]
  let x_t : Fin k → ℝ := fun j => if hj : 1 ≤ b j then (hS j hj).x_til else x
  -- Split `S_til - Si = ∑_j (σ2_til_j - σ2W_j) + (1 - 2x) ∑_j (x_t j - x) b_j - ∑_j b_j (x_t j - x)^2`.
  have hsplit_var : S_til - Si
      = (∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)))
        + (1 - 2 * x) * (∑ j : Fin k, (x_t j - x) * (b j : ℝ))
        - (∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2) := by
    have hLHS : S_til - Si = ∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)) := by
      dsimp only [S_til]; rw [hSi_eq, ← Finset.sum_sub_distrib]
    rw [hLHS, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Cancellation of `∑_j (x_t j - x) b_j = - ∑_j (μ_til j - x_t j * b_j)` via `hmean_match`!
  have hlin_cancel : ∑ j : Fin k, (x_t j - x) * (b j : ℝ)
      = - ∑ j : Fin k, (μ_til j - x_t j * (b j : ℝ)) := by
    have h1 : (∑ j : Fin k, (μ_til j - x_t j * (b j : ℝ))) + (∑ j : Fin k, (x_t j - x) * (b j : ℝ))
        = (∑ j : Fin k, μ_til j) - (∑ j : Fin k, x * (b j : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hzero : (∑ j : Fin k, μ_til j) - (∑ j : Fin k, x * (b j : ℝ)) = 0 := by
      rw [hmean_match, hsum_xb, sub_self]
    linarith only [h1, hzero]
  -- Per-column bounds on (a) `|σ2_til_j - σ2W_j|`, (b) `|(σ2_til_j - σ2W_j) - 4 h x^2 (1-x)^2 C(b_j, 2)|`,
  -- (c) `|μ_til j - x_t j * b_j|`, (d) `b_j * (x_t j - x)^2`.
  have hcol_abs : ∀ j : Fin k,
      |(∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)|
        ≤ 10 * t * μ_i * ((b j : ℝ) * x * (1 - x)) + 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail := fun j => by
    by_cases hbj : 1 ≤ b j
    · dsimp only [x_t]; simp only [hbj, ↓reduceDIte]
      exact tiltedCol_var_abs_diff_of_setup (hS j hbj) ht1μ
    · have hb0 : b j = 0 := by omega
      have hLHS0 : (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j) = 0 := by
        dsimp only [μ_til]; rw [hb0]; simp
      rw [hLHS0, abs_zero, hb0]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  have hcol_xt : ∀ j : Fin k, |(x_t j - x) * (b j : ℝ)| ≤ 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) := fun j => by
    by_cases hbj : 1 ≤ b j
    · dsimp only [x_t]; simp only [hbj, ↓reduceDIte]
      have hb_abs : |(b j : ℝ)| = (b j : ℝ) := abs_of_nonneg (Nat.cast_nonneg (b j))
      rw [abs_mul, hb_abs]
      have hm := mul_le_mul_of_nonneg_right (hS j hbj).hxt_diff (Nat.cast_nonneg (b j))
      linarith only [hm, show 12 * t * μ_i * x * (1 - x) * (b j : ℝ) = 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
    · have hb0 : b j = 0 := by omega
      rw [hb0]; simp
  have hcol_xt2 : ∀ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2 ≤ 144 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) := fun j => by
    by_cases hbj : 1 ≤ b j
    · dsimp only [x_t]; simp only [hbj, ↓reduceDIte]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hS j hbj).hxt_diff 2
      rw [sq_abs] at hsq
      have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
      have h1 : (b j : ℝ) * ((hS j hbj).x_til - x) ^ 2 ≤ 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) * ((b j : ℝ) * x * (1 - x)) := by
        have hm := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (b j))
        linarith only [hm,
          show (b j : ℝ) * (12 * t * μ_i * x * (1 - x)) ^ 2
              = 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) * ((b j : ℝ) * x * (1 - x)) by ring]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1x (show 0 ≤ 144 * t ^ 2 * μ_i ^ 2 by positivity))
        (show 0 ≤ (b j : ℝ) * x * (1 - x) by positivity)
      linarith only [h1, h2]
    · have hb0 : b j = 0 := by omega
      rw [hb0]; simp
  have hcol_ms : ∀ j : Fin k,
      |μ_til j - x_t j * (b j : ℝ)|
        ≤ 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
          + 500 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x))
          + 60 * ((b j : ℝ) ^ 4 + 1) * τ_tail := fun j => by
    by_cases hbj : 1 ≤ b j
    · dsimp only [x_t]; simp only [hbj, ↓reduceDIte]
      have h1 := tiltedCol_mean_shift_of_setup (hS j hbj)
      dsimp only at h1
      have hsr : Real.sqrt (1 + μ_i) ≤ 1 + μ_i := by
        nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + μ_i by linarith only [hμ_nn]), Real.sqrt_nonneg (1 + μ_i), hμ_nn]
      have hb34 : (b j : ℝ) ^ 3 + 1 ≤ 2 * ((b j : ℝ) ^ 4 + 1) := by
        nlinarith only [(hS j hbj).hb_ge1, sq_nonneg ((b j : ℝ) - 1), sq_nonneg ((b j : ℝ) ^ 2 - 1)]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr (show 0 ≤ x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ) by positivity))
        (show 0 ≤ 5000 * t ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb34 (by norm_num : (0 : ℝ) ≤ 30)) hτ_nn
      linarith only [h1, h2, h3,
        show 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
            = 5000 * t ^ 2 * (Real.sqrt (1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ))) by ring,
        show 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
            = 5000 * t ^ 2 * ((1 + μ_i) * (x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ))) by ring]
    · have hb0 : b j = 0 := by omega
      have hLHS0 : μ_til j - x_t j * (b j : ℝ) = 0 := by dsimp only [μ_til]; rw [hb0]; simp
      rw [hLHS0, abs_zero, hb0]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  have hcol_vs : ∀ j : Fin k,
      |((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j))
          - 4 * h * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)|
        ≤ 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
          + 1000 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x))
          + 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail := fun j => by
    by_cases hbj : 1 ≤ b j
    · dsimp only [x_t]; simp only [hbj, ↓reduceDIte]
      exact tiltedCol_var_shift_of_setup (hS j hbj)
    · have hb0 : b j = 0 := by omega
      have hLHS0 : ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j))
          - 4 * h * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ) = 0 := by
        dsimp only [μ_til]; rw [hb0]; simp
      rw [hLHS0, abs_zero, hb0]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  -- Part (1): `|S_til - Si| ≤ 25 t μ_i Si + 400 T4`.
  have h12x : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hx0, hx1]
  have hpart1 : |S_til - Si| ≤ 25 * t * μ_i * Si + 400 * T4 := by
    rw [hsplit_var]
    have ht1 := abs_sub ((∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)))
        + (1 - 2 * x) * (∑ j : Fin k, (x_t j - x) * (b j : ℝ)))
      (∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2)
    have ht2 := abs_add_le (∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)))
      ((1 - 2 * x) * (∑ j : Fin k, (x_t j - x) * (b j : ℝ)))
    have ha : |∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j))|
        ≤ 10 * t * μ_i * Si + 200 * T4 := by
      calc _ ≤ ∑ j : Fin k, |(∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, (10 * t * μ_i * ((b j : ℝ) * x * (1 - x)) + 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail) :=
              Finset.sum_le_sum fun j _ => hcol_abs j
        _ = 10 * t * μ_i * Si + 200 * T4 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hSi_eq, ← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [T4]; ring
    have hb' : |(1 - 2 * x) * (∑ j : Fin k, (x_t j - x) * (b j : ℝ))| ≤ 12 * t * μ_i * Si := by
      rw [abs_mul]
      have hsum : |∑ j : Fin k, (x_t j - x) * (b j : ℝ)| ≤ 12 * t * μ_i * Si := by
        calc _ ≤ ∑ j : Fin k, |(x_t j - x) * (b j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin k, 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) := Finset.sum_le_sum fun j _ => hcol_xt j
          _ = 12 * t * μ_i * Si := by rw [← Finset.mul_sum, ← hSi_eq]
      have hm := mul_le_mul h12x hsum (abs_nonneg _) zero_le_one
      linarith only [hm]
    have hc' : |∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2| ≤ 144 * t ^ 2 * μ_i ^ 2 * Si := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
      calc ∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2
          ≤ ∑ j : Fin k, 144 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) := Finset.sum_le_sum fun j _ => hcol_xt2 j
        _ = 144 * t ^ 2 * μ_i ^ 2 * Si := by rw [← Finset.mul_sum, ← hSi_eq]
    have hc2 : 144 * t ^ 2 * μ_i ^ 2 * Si ≤ t * μ_i * Si := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 144))
        (show 0 ≤ t * μ_i * Si by positivity)
      have hnn : 0 ≤ t * μ_i * Si := by positivity
      linarith only [hm, hnn, show 144 * (t * μ_i) * (t * μ_i * Si) = 144 * t ^ 2 * μ_i ^ 2 * Si by ring]
    have hnn1 : 0 ≤ t * μ_i * Si := by positivity
    linarith only [ht1, ht2, ha, hb', hc', hc2, hnn1, hT4_nn]
  -- Deduce `|u| ≤ 1 / 2` where `u = (S_til - Si) / Si`.
  set u : ℝ := (S_til - Si) / Si
  have hu_abs : |u| ≤ 25 * t * μ_i + 400 * T4 / Si := by
    dsimp only [u]; rw [abs_div, abs_of_pos hSi_pos, div_le_iff₀ hSi_pos]
    have hrew : (25 * t * μ_i + 400 * T4 / Si) * Si = 25 * t * μ_i * Si + 400 * T4 := by field_simp [hSi_pos.ne']
    linarith only [hpart1, hrew]
  have hT4_div : 400 * T4 / Si ≤ 1 / 100 := by
    rw [div_le_iff₀ hSi_pos]; dsimp only [T4, Si]
    linarith only [hT4_small, show 400 * ((∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail) = 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail by ring]
  have hu_half : |u| ≤ 1 / 2 := by linarith only [hu_abs, htμ, hT4_div]
  have hpart2 : Si / 2 ≤ S_til := by
    have h1 := (abs_le.mp hu_half).1
    dsimp only [u] at h1; rw [le_div_iff₀ hSi_pos] at h1; linarith only [h1]
  have hpart3 : S_til ≤ 2 * Si := by
    have h1 := (abs_le.mp hu_half).2
    dsimp only [u] at h1; rw [div_le_iff₀ hSi_pos] at h1; linarith only [h1, hSi_pos]
  have hSit_pos : 0 < S_til := by linarith only [hpart2, hSi_pos]
  have hu_150 : |u| ≤ 1 / 50 := by linarith only [hu_abs, htμ, hT4_div]
  have hSit_ge : (49 / 50 : ℝ) * Si ≤ S_til := by
    have h1 := (abs_le.mp hu_150).1
    dsimp only [u] at h1; rw [le_div_iff₀ hSi_pos] at h1; linarith only [h1]
  have hpart4 : |Real.sqrt (Si / S_til) - 1| ≤ 30 * t * μ_i + 500 * T4 / Si := by
    set r := Real.sqrt (Si / S_til)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = Si / S_til := Real.sq_sqrt (div_nonneg hSi_pos.le hSit_pos.le)
    have h1 : |r - 1| ≤ |r ^ 2 - 1| := by
      have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
      have hr1 : |r + 1| = r + 1 := abs_of_pos (by linarith only [hr_nn])
      rw [hfac, abs_mul, hr1]
      nlinarith only [hr_nn, abs_nonneg (r - 1)]
    have h2 : |r ^ 2 - 1| = |S_til - Si| / S_til := by
      rw [hr_sq, show Si / S_til - 1 = -(S_til - Si) / S_til by field_simp [hSit_pos.ne']; ring,
          abs_div, abs_neg, abs_of_pos hSit_pos]
    have h3 : |S_til - Si| / S_til ≤ (50 / 49 : ℝ) * (|S_til - Si| / Si) := by
      rw [div_le_iff₀ hSit_pos, mul_div_assoc', ← mul_div_right_comm, le_div_iff₀ hSi_pos]
      have h4 := mul_le_mul_of_nonneg_left hSit_ge (abs_nonneg (S_til - Si))
      linarith only [h4,
        show |S_til - Si| * ((49 / 50 : ℝ) * Si) = (49 / 50 : ℝ) * (|S_til - Si| * Si) by ring,
        show 50 / 49 * |S_til - Si| * S_til = (50 / 49 : ℝ) * (|S_til - Si| * S_til) by ring]
    have h4 : |S_til - Si| / Si ≤ 25 * t * μ_i + 400 * T4 / Si := by
      have hu_eq : |S_til - Si| / Si = |u| := by dsimp only [u]; rw [abs_div, abs_of_pos hSi_pos]
      linarith only [hu_abs, hu_eq]
    have hnn1 : 0 ≤ t * μ_i := by positivity
    have hnn2 : 0 ≤ T4 / Si := div_nonneg hT4_nn hSi_pos.le
    linarith only [h1, h2, h3, h4, hnn1, hnn2,
      show 400 * T4 / Si = 400 * (T4 / Si) by ring,
      show 500 * T4 / Si = 500 * (T4 / Si) by ring]
  -- Part (5): exact `-(1/2) log(S_til / Si)` cancellation!
  have hpart5 : -(1 / 2 : ℝ) * Real.log (S_til / Si)
      ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
        + 200000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
        + 3000 * t ^ 2 * μ_i ^ 2 + (1000 / Si) * T4 := by
    have hlog_eq : S_til / Si = 1 + u := by dsimp only [u]; field_simp [hSi_pos.ne']; ring
    have hlog_bd := sub_two_sq_le_log_one_add hu_half
    rw [← hlog_eq] at hlog_bd
    have hSi_lo : 4 * h * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
        - 305000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
        - 1644 * t ^ 2 * μ_i ^ 2 * Si - 260 * T4 ≤ S_til - Si := by
      rw [hsplit_var, hlin_cancel]
      have ha : 4 * h * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          - 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          - 1000 * t ^ 2 * μ_i ^ 2 * Si - 200 * T4
          ≤ ∑ j : Fin k, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j)) := by
        have hpt : ∀ j : Fin k,
            4 * h * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
              - 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
              - 1000 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x))
              - 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail
              ≤ (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x_t j * (1 - x_t j) := fun j => by
          have := (abs_le.mp (hcol_vs j)).1; linarith only [this]
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hSi_eq, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
        dsimp only [T4]; linarith only [hsum]
      have hb' : -(5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 500 * t ^ 2 * μ_i ^ 2 * Si + 60 * T4)
          ≤ (1 - 2 * x) * (- ∑ j : Fin k, (μ_til j - x_t j * (b j : ℝ))) := by
        have hms_sum : |∑ j : Fin k, (μ_til j - x_t j * (b j : ℝ))|
            ≤ 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
              + 500 * t ^ 2 * μ_i ^ 2 * Si + 60 * T4 := by
          calc _ ≤ ∑ j : Fin k, |μ_til j - x_t j * (b j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin k, (5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
                  + 500 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) + 60 * ((b j : ℝ) ^ 4 + 1) * τ_tail) :=
                Finset.sum_le_sum fun j _ => hcol_ms j
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hSi_eq,
                    ← Finset.sum_mul, ← Finset.mul_sum]
                dsimp only [T4]; ring
        have habs : |(1 - 2 * x) * (- ∑ j : Fin k, (μ_til j - x_t j * (b j : ℝ)))|
            ≤ 5000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
              + 500 * t ^ 2 * μ_i ^ 2 * Si + 60 * T4 := by
          rw [abs_mul, abs_neg]
          have := mul_le_mul h12x hms_sum (abs_nonneg _) zero_le_one; linarith only [this]
        exact (abs_le.mp habs).1
      have hc' : ∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2 ≤ 144 * t ^ 2 * μ_i ^ 2 * Si := by
        calc ∑ j : Fin k, (b j : ℝ) * (x_t j - x) ^ 2
            ≤ ∑ j : Fin k, 144 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) := Finset.sum_le_sum fun j _ => hcol_xt2 j
          _ = 144 * t ^ 2 * μ_i ^ 2 * Si := by rw [← Finset.mul_sum, ← hSi_eq]
      linarith only [ha, hb', hc']
    have hneg_u : -(1 / 2 : ℝ) * u
        ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 200000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 822 * t ^ 2 * μ_i ^ 2 + (130 / Si) * T4 := by
      have hdiv := div_le_div_of_nonneg_right hSi_lo (show 0 ≤ 2 * Si by positivity)
      have hrew1 : (4 * h * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
            - 305000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j : Fin k, ((b j).choose 2 : ℝ))
            - 1644 * t ^ 2 * μ_i ^ 2 * Si - 260 * T4) / (2 * Si)
          = (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
            - 152500 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
            - 822 * t ^ 2 * μ_i ^ 2 - (130 / Si) * T4 := by
        dsimp only [Si]; field_simp [hn_pos.ne', hx0.ne', h1x_pos.ne']; ring
      have hrew2 : (S_til - Si) / (2 * Si) = (1 / 2 : ℝ) * u := by dsimp only [u]; ring
      have hnn : 0 ≤ t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
      linarith only [hdiv, hrew1, hrew2, hnn]
    have hu2_le : u ^ 2 ≤ 1250 * t ^ 2 * μ_i ^ 2 + (800 / Si) * T4 := by
      have hsq : u ^ 2 ≤ (25 * t * μ_i + 400 * T4 / Si) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      have h2sq : (25 * t * μ_i + 400 * T4 / Si) ^ 2 ≤ 2 * (25 * t * μ_i) ^ 2 + 2 * (400 * T4 / Si) ^ 2 := by
        nlinarith only [sq_nonneg (25 * t * μ_i - 400 * T4 / Si)]
      have ht2 : 2 * (400 * T4 / Si) ^ 2 ≤ (800 / Si) * T4 := by
        have h1 : (400 * T4 / Si) ^ 2 ≤ 400 * T4 / Si := by
          have hnn : 0 ≤ 400 * T4 / Si := div_nonneg (by positivity) hSi_pos.le
          nlinarith only [hT4_div, hnn]
        linarith only [h1, show 2 * (400 * T4 / Si) = (800 / Si) * T4 by ring]
      linarith only [hsq, h2sq, ht2, show 2 * (25 * t * μ_i) ^ 2 = 1250 * t ^ 2 * μ_i ^ 2 by ring]
    have hnn1 : 0 ≤ t ^ 2 * μ_i ^ 2 := by positivity
    have hnn2 : 0 ≤ T4 / Si := div_nonneg hT4_nn hSi_pos.le
    linarith only [hlog_bd, hneg_u, hu2_le, hnn1, hnn2, show (130 / Si) * T4 + (800 / Si) * T4 = 930 * (T4 / Si) by ring,
      show (1000 / Si) * T4 = 1000 * (T4 / Si) by ring]
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end ChiGnpE2E

