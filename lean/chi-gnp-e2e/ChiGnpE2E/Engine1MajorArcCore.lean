module

public import ChiGnpE2E.Engine1MajorArc

/-!
# Engine 1: Single-Column Core Setup, Mean/Variance Shift, & 3rd-Order Major-Arc Ratio

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Modular continuation of `ChiGnpE2E.Engine1MajorArc`:
1. `Engine1ColSetup` & `mkEngine1ColSetup`: core/tail factorization `p m = binomPMF b x_til m * exp (H m) / Z_W`
   and bounds on `|Z_W - 1|`, `1/2 ≤ Z_W ≤ 2`, `|H m|`, `E_W[H^2]`, and tail masses.
2. `tiltedCol_mean_shift` & `tiltedCol_var_shift`: single-column mean shift `|μ̃ - x̃ b|` and
   exact Krawtchouk–Walsh variance shift `σ̃2 - σ2W`.
3. `tiltedCol_stripCF_diff_le`: single-column Gaussian-stripped 3rd-order CF perturbation (Piece I).
4. `exists_engine1_alpha_star`, `engine1_variance_shift_le`, and `engine1_major_arc_ratio_le`:
   Case 0 (`J_> = ∅`) major-arc ratio with exact variance-tilt cancellation.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real Complex MeasureTheory

namespace ChiGnpE2E

/-! ### Part 1: Single-Column Core Factorization & Partition Function `Z_W` -/

/-- Bundled core/tail factorization and a priori bounds for a single Engine 1 tilted column (`b ≥ 1`). -/
public structure Engine1ColSetup (b : ℕ) (x t h δ_lin α R_star M_A μ_i τ_tail : ℝ) where
  hb_ge1 : (1 : ℝ) ≤ (b : ℝ)
  hx0 : 0 < x
  hx45 : x ≤ 4 / 5
  ht0 : 0 < t
  ht1 : t ≤ 1 / 10000
  hh0 : 0 < h
  hh_le : h ≤ 3 * t / 2
  hμ_nn : 0 ≤ μ_i
  hμ_ge : x * (b : ℝ) ≤ μ_i
  htμ : t * μ_i ≤ 1 / 1000
  htμ2 : t * μ_i ^ 2 ≤ 1 / 10000
  hτ_nn : 0 ≤ τ_tail
  hτ_small : ((b : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 100000
  c : ℝ
  x_til : ℝ
  L : ℝ
  H : ℕ → ℝ
  Z_W : ℝ
  hc_eq : c = δ_lin * ((b : ℝ) - 1) - α
  hxt_eq : x_til = x * Real.exp c / (1 - x + x * Real.exp c)
  hL_eq : L = 2 * h * (x_til - x) * ((b : ℝ) - 1)
  hH_eq : ∀ m, H m = h * kwQ b x_til m + L * ((m : ℝ) - x_til * (b : ℝ))
  hxt0 : 0 < x_til
  hxt1 : x_til < 1
  hxt_diff : |x_til - x| ≤ 12 * t * μ_i * x * (1 - x)
  hxt_b_diff : |x_til - x| * (b : ℝ) ≤ 12 * t * μ_i ^ 2
  hxt1xt_le : x_til * (1 - x_til) ≤ (121 / 100 : ℝ) * (x * (1 - x))
  hxt1xt_ge : (81 / 100 : ℝ) * (x * (1 - x)) ≤ x_til * (1 - x_til)
  hxt_b_le : x_til * (b : ℝ) ≤ (11 / 10 : ℝ) * μ_i
  hL_abs : |L| ≤ 36 * t ^ 2 * μ_i ^ 2
  hH_core_abs : ∀ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star), |H m| ≤ 1 / 5
  hH_all_bd : ∀ m ∈ range (b + 1), |H m| ≤ (b : ℝ) ^ 2 + (b : ℝ)
  htail_W : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|), binomPMF b x_til m ≤ τ_tail
  htail_p : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|),
    tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α m ≤ 2 * τ_tail
  hp_core : ∀ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star),
    tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α m = binomPMF b x_til m * Real.exp (H m) / Z_W
  hZW_half : 1 / 2 ≤ Z_W
  hZW_two : Z_W ≤ 2
  hEW_H2 : ∑ m ∈ range (b + 1), binomPMF b x_til m * (H m) ^ 2
    ≤ 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 4000 * t ^ 4 * μ_i ^ 4 * ((b : ℝ) * x * (1 - x))
  hZW_diff : |Z_W - 1|
    ≤ 2 * (∑ m ∈ range (b + 1), binomPMF b x_til m * (H m) ^ 2) + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail

/-- Construct `Engine1ColSetup` from the single-column hypotheses (`b ≥ 1`). -/
public noncomputable def mkEngine1ColSetup {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail : ℝ}
    (hb_pos : 1 ≤ b)
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000) (hh0 : 0 < h) (hh_le : h ≤ 3 * t / 2)
    (hμ_nn : 0 ≤ μ_i) (hμ_ge : x * (b : ℝ) ≤ μ_i)
    (hδ_le : |δ_lin * ((b : ℝ) - 1)| ≤ t * μ_i)
    (hα_le : |α| ≤ 2 * t * μ_i)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (htμ : t * μ_i ≤ 1 / 1000) (htμ2 : t * μ_i ^ 2 ≤ 1 / 10000)
    (hcore_h : h * (R_star ^ 2 + R_star + μ_i) ≤ 1 / 20)
    (hcore_δ : |δ_lin * ((b : ℝ) - 1)| * R_star ≤ 1 / 20)
    (hτ_nn : 0 ≤ τ_tail) (hτ_small : ((b : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 100000)
    (htail : ∀ y : ℝ, 0 < y → y ≤ 9 / 10 → |y - x| * (b : ℝ) ≤ 1 / 2 →
      ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|), binomPMF b y m ≤ τ_tail) :
    Engine1ColSetup b x t h δ_lin α R_star M_A μ_i τ_tail := by
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  set A := engine1ColExp b x h δ_lin R_star M_A
  set p := tiltedColPMF b x A α
  set c : ℝ := δ_lin * ((b : ℝ) - 1) - α
  set D_c : ℝ := 1 - x + x * Real.exp c
  set x_til : ℝ := x * Real.exp c / D_c
  set σ2 : ℝ := (b : ℝ) * x * (1 - x)
  set σ2W : ℝ := (b : ℝ) * x_til * (1 - x_til)
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
  have hc_abs : |c| ≤ 3 * t * μ_i := by
    dsimp only [c]; linarith only [abs_sub (δ_lin * ((b : ℝ) - 1)) α, hδ_le, hα_le]
  have hc_half : |c| ≤ 1 / 2 := by linarith only [hc_abs, htμ]
  have hlin_c := binomPMF_mul_exp_linear b (c := c) hx0 hx1
  dsimp only at hlin_c
  have hDc_pos : 0 < D_c := hlin_c.1
  have hxt0 : 0 < x_til := hlin_c.2.1
  have hxt1 : x_til < 1 := hlin_c.2.2.1
  have h1xt_pos : 0 < 1 - x_til := by linarith
  have hxt_diff : |x_til - x| ≤ 12 * t * μ_i * x * (1 - x) := by
    have h1 := hlin_c.2.2.2.2.2.2.1 hc_half
    have h2 := mul_le_mul_of_nonneg_right hc_abs (show 0 ≤ 4 * x * (1 - x) by positivity)
    linarith only [h1, h2, show 4 * |c| * x * (1 - x) = |c| * (4 * x * (1 - x)) by ring,
      show 3 * t * μ_i * (4 * x * (1 - x)) = 12 * t * μ_i * x * (1 - x) by ring]
  have hxt_910 : x_til ≤ 9 / 10 := by
    have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
    have h1 : |x_til - x| ≤ 1 / 10 := by
      have h2 := mul_le_mul_of_nonneg_left hx1x (show 0 ≤ 12 * t * μ_i by positivity)
      linarith only [hxt_diff, h2, htμ, show 12 * t * μ_i * (x * (1 - x)) = 12 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).2, hx45]
  have hxt_b_diff : |x_til - x| * (b : ℝ) ≤ 12 * t * μ_i ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hxt_diff (Nat.cast_nonneg b)
    have h2 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
      have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
      nlinarith only [hμ_ge, hxb, hx0, hx1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 12 * t * μ_i by positivity)
    linarith only [h1, h3, show 12 * t * μ_i * x * (1 - x) * (b : ℝ) = 12 * t * μ_i * (x * (1 - x) * (b : ℝ)) by ring,
      show 12 * t * μ_i * μ_i = 12 * t * μ_i ^ 2 by ring]
  have hxt_b_half : |x_til - x| * (b : ℝ) ≤ 1 / 2 := by linarith only [hxt_b_diff, htμ2]
  have hx_ratio_hi : x_til ≤ (11 / 10 : ℝ) * x := by
    have h12 : 12 * t * μ_i * (1 - x) ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
    have h1 : |x_til - x| ≤ (1 / 10 : ℝ) * x := by
      have h2 := mul_le_mul_of_nonneg_left h12 hx0.le
      linarith only [hxt_diff, h2, show x * (12 * t * μ_i * (1 - x)) = 12 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).2]
  have hx_ratio_lo : (9 / 10 : ℝ) * x ≤ x_til := by
    have h12 : 12 * t * μ_i * (1 - x) ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
    have h1 : |x_til - x| ≤ (1 / 10 : ℝ) * x := by
      have h2 := mul_le_mul_of_nonneg_left h12 hx0.le
      linarith only [hxt_diff, h2, show x * (12 * t * μ_i * (1 - x)) = 12 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).1]
  have h1x_ratio_hi : 1 - x_til ≤ (11 / 10 : ℝ) * (1 - x) := by
    have h12 : 12 * t * μ_i * x ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
    have h1 : |x_til - x| ≤ (1 / 10 : ℝ) * (1 - x) := by
      have h2 := mul_le_mul_of_nonneg_left h12 h1x_pos.le
      linarith only [hxt_diff, h2, show (1 - x) * (12 * t * μ_i * x) = 12 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).1]
  have h1x_ratio_lo : (9 / 10 : ℝ) * (1 - x) ≤ 1 - x_til := by
    have h12 : 12 * t * μ_i * x ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
    have h1 : |x_til - x| ≤ (1 / 10 : ℝ) * (1 - x) := by
      have h2 := mul_le_mul_of_nonneg_left h12 h1x_pos.le
      linarith only [hxt_diff, h2, show (1 - x) * (12 * t * μ_i * x) = 12 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).2]
  have hxt1xt_le : x_til * (1 - x_til) ≤ (121 / 100 : ℝ) * (x * (1 - x)) := by
    have h1 := mul_le_mul hx_ratio_hi h1x_ratio_hi h1xt_pos.le (by positivity)
    linarith only [h1, show (11 / 10 : ℝ) * x * ((11 / 10 : ℝ) * (1 - x)) = (121 / 100 : ℝ) * (x * (1 - x)) by ring]
  have hxt1xt_ge : (81 / 100 : ℝ) * (x * (1 - x)) ≤ x_til * (1 - x_til) := by
    have h1 := mul_le_mul hx_ratio_lo h1x_ratio_lo (by positivity) hxt0.le
    linarith only [h1, show (9 / 10 : ℝ) * x * ((9 / 10 : ℝ) * (1 - x)) = (81 / 100 : ℝ) * (x * (1 - x)) by ring]
  have hσ2W_le : σ2W ≤ (121 / 100 : ℝ) * σ2 := by
    have h1 := mul_le_mul_of_nonneg_left hxt1xt_le (Nat.cast_nonneg b)
    dsimp only [σ2W, σ2]; linarith only [h1]
  have hσ2W_nn : 0 ≤ σ2W := by dsimp only [σ2W]; positivity
  have hxt_b_le : x_til * (b : ℝ) ≤ (11 / 10 : ℝ) * μ_i := by
    have h1 := mul_le_mul_of_nonneg_right hx_ratio_hi (Nat.cast_nonneg b)
    nlinarith only [h1, hμ_ge]
  set S_core : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
  set S_tail : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|)
  have hsplit_fn : ∀ f : ℕ → ℝ, ∑ m ∈ range (b + 1), f m = (∑ m ∈ S_core, f m) + (∑ m ∈ S_tail, f m) := fun f => by
    have h1 := (Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star) f).symm
    have h2 : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star) = S_tail := by
      ext m; simp [S_tail, not_le]
    rw [h1, h2]
  have hpmf_W_nn : ∀ m, 0 ≤ binomPMF b x_til m := fun m => by unfold binomPMF; positivity
  have hp_nn : ∀ m, 0 ≤ p m := fun m => tiltedColPMF_nonneg b hx0 hx1 A α m
  have hp_sum : ∑ m ∈ range (b + 1), p m = 1 := tiltedColPMF_sum_eq_one b hx0 hx1 A α
  have htail_W : ∑ m ∈ S_tail, binomPMF b x_til m ≤ τ_tail := htail x_til hxt0 hxt_910 hxt_b_half
  have htail_p : ∑ m ∈ S_tail, p m ≤ 2 * τ_tail := by
    have hlr_tv := tiltedCol_lr_and_tv hx0 hx45 ht0 hh0 hh_le hμ_nn hμ_ge hδ_le hα_le hMA0 hMA_le htμ htμ2
      hcore_h hcore_δ hτ_nn htail
    dsimp only at hlr_tv
    set D_α : ℝ := 1 - x + x * Real.exp (-α)
    set x_α : ℝ := x * Real.exp (-α) / D_α
    have hlin_α := binomPMF_mul_exp_linear b (c := -α) hx0 hx1
    dsimp only at hlin_α
    have hxα0 : 0 < x_α := hlin_α.2.1
    have hxα1 : x_α < 1 := hlin_α.2.2.1
    have h1xα_pos : 0 < 1 - x_α := by linarith
    have hα_half : |-α| ≤ 1 / 2 := by rw [abs_neg]; linarith only [hα_le, htμ]
    have hdiff_α : |x_α - x| ≤ 8 * t * μ_i * x * (1 - x) := by
      have h1 := hlin_α.2.2.2.2.2.2.1 hα_half; rw [abs_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right hα_le (show 0 ≤ 4 * x * (1 - x) by positivity)
      linarith only [h1, h2, show 4 * |α| * x * (1 - x) = |α| * (4 * x * (1 - x)) by ring,
        show 2 * t * μ_i * (4 * x * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
    have hxα_910 : x_α ≤ 9 / 10 := by
      have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
      have h1 : |x_α - x| ≤ 1 / 10 := by
        have h2 := mul_le_mul_of_nonneg_left hx1x (show 0 ≤ 8 * t * μ_i by positivity)
        linarith only [hdiff_α, h2, htμ, show 8 * t * μ_i * (x * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
      linarith only [(abs_le.mp h1).2, hx45]
    have hdiff_αb : |x_α - x| * (b : ℝ) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hdiff_α (Nat.cast_nonneg b)
      have h2 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
        have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
        nlinarith only [hμ_ge, hxb, hx0, hx1]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * t * μ_i by positivity)
      linarith only [h1, h3, htμ2, show 8 * t * μ_i * x * (1 - x) * (b : ℝ) = 8 * t * μ_i * (x * (1 - x) * (b : ℝ)) by ring,
        show 8 * t * μ_i * μ_i = 8 * t * μ_i ^ 2 by ring]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := 1 / 2) (by norm_num))).2
      norm_num at h; linarith only [h]
    calc ∑ m ∈ S_tail, p m
        ≤ ∑ m ∈ S_tail, Real.exp (1 / 2 : ℝ) * binomPMF b x_α m :=
          Finset.sum_le_sum fun m hm => (hlr_tv.1 m (Finset.mem_filter.mp hm).1).2
      _ = Real.exp (1 / 2 : ℝ) * ∑ m ∈ S_tail, binomPMF b x_α m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * τ_tail := mul_le_mul he_half (htail x_α hxα0 hxα_910 hdiff_αb)
          (Finset.sum_nonneg fun m _ => by unfold binomPMF; positivity) (by norm_num)
  set L : ℝ := 2 * h * (x_til - x) * ((b : ℝ) - 1)
  set H : ℕ → ℝ := fun m => h * kwQ b x_til m + L * ((m : ℝ) - x_til * (b : ℝ))
  set K_const : ℝ := -δ_lin * ((b : ℝ) - 1) * x * (b : ℝ) + h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1)
  set Z_W : ℝ := tiltedColZ b x A α / (Real.exp K_const * D_c ^ b)
  have hZ_W_pos : 0 < Z_W := div_pos (tiltedColZ_pos b hx0 hx1 A α) (mul_pos (Real.exp_pos _) (pow_pos hDc_pos b))
  have hp_core : ∀ m ∈ S_core, p m = binomPMF b x_til m * Real.exp (H m) / Z_W := fun m hm => by
    have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    have hcore := (Finset.mem_filter.mp hm).2
    have hAm : A m = h * kwQ b x m + δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)) := by
      dsimp only [A]; unfold engine1ColExp; simp only [hcore, ↓reduceIte]
    have hexp_eq : A m - α * (m : ℝ) = c * (m : ℝ) + K_const + H m := by
      rw [hAm, binom_kwQ_recenter b x x_til m]; dsimp only [c, K_const, H, L]; ring
    have hnum : binomPMF b x m * Real.exp (A m - α * (m : ℝ))
        = (Real.exp K_const * D_c ^ b) * (binomPMF b x_til m * Real.exp (H m)) := by
      rw [hexp_eq, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc, hlin_c.2.2.2.2.1 m hmb]; ring
    dsimp only [p, Z_W]; unfold tiltedColPMF
    change binomPMF b x m * Real.exp (A m - α * (m : ℝ)) / tiltedColZ b x A α = _
    rw [hnum]
    have hne1 : Real.exp K_const * D_c ^ b ≠ 0 := (mul_pos (Real.exp_pos _) (pow_pos hDc_pos b)).ne'
    have hne2 : tiltedColZ b x A α ≠ 0 := (tiltedColZ_pos b hx0 hx1 A α).ne'
    field_simp [hne1, hne2]
  have hL_abs : |L| ≤ 36 * t ^ 2 * μ_i ^ 2 := by
    dsimp only [L]
    have hb1_abs : |(b : ℝ) - 1| = (b : ℝ) - 1 := abs_of_nonneg (by linarith only [hb_ge1])
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hh0, hb1_abs]
    have h1 := mul_le_mul_of_nonneg_left (show (b : ℝ) - 1 ≤ (b : ℝ) by linarith) (abs_nonneg (x_til - x))
    have h3 := mul_le_mul (show 2 * h ≤ 3 * t by linarith only [hh_le]) (le_trans h1 hxt_b_diff) (by positivity) (by positivity)
    linarith only [h3, show 2 * h * |x_til - x| * ((b : ℝ) - 1) = (2 * h) * (|x_til - x| * ((b : ℝ) - 1)) by ring,
      show 3 * t * (12 * t * μ_i ^ 2) = 36 * t ^ 2 * μ_i ^ 2 by ring]
  have hH_core_abs : ∀ m ∈ S_core, |H m| ≤ 1 / 5 := fun m hm => by
    have hcore := (Finset.mem_filter.mp hm).2
    have hR0 : 0 ≤ R_star := le_trans (abs_nonneg _) hcore
    have hH_eq : H m = h * kwQ b x m - h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
      dsimp only [H, L]; rw [binom_kwQ_recenter b x x_til m]; ring
    rw [hH_eq]
    have htri := abs_sub (h * kwQ b x m) (h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1))
    have hq_le : h * |kwQ b x m| ≤ 1 / 20 := by
      have hid : kwQ b x m = ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))
          - x * (1 - x) * (b : ℝ) := by unfold kwQ; ring
      have hqb : |kwQ b x m| ≤ R_star ^ 2 + R_star + μ_i := by
        rw [hid]
        have h1 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))) (x * (1 - x) * (b : ℝ))
        have h2 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2) ((1 - 2 * x) * ((m : ℝ) - x * (b : ℝ)))
        have ha : |((m : ℝ) - x * (b : ℝ)) ^ 2| ≤ R_star ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcore 2
        have hb' : |(1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))| ≤ R_star := by
          rw [abs_mul]; have h12 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith only [h12, hcore, abs_nonneg ((m : ℝ) - x * (b : ℝ)), hR0]
        have hc' : |x * (1 - x) * (b : ℝ)| ≤ μ_i := by
          have hnn : 0 ≤ x * (1 - x) * (b : ℝ) := by positivity
          rw [abs_of_nonneg hnn]
          have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
          nlinarith only [hμ_ge, hxb, hx0, hx1]
        linarith only [h1, h2, ha, hb', hc']
      exact le_trans (mul_le_mul_of_nonneg_left hqb hh0.le) hcore_h
    have hconst_le : |h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1)| ≤ 1 / 20 := by
      have hnn : 0 ≤ h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
        have : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb_ge1]
        rw [mul_assoc, mul_assoc]; exact mul_nonneg hh0.le (mul_nonneg (sq_nonneg _) this)
      rw [abs_of_nonneg hnn]
      have hb2 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge1]
      have h1 : h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ h * (|x_til - x| * (b : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs]
        have h1a := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hh0.le (sq_nonneg (x_til - x)))
        linarith only [h1a, show h * (x_til - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) = h * (x_til - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring,
          show h * (x_til - x) ^ 2 * (b : ℝ) ^ 2 = h * ((x_til - x) ^ 2 * (b : ℝ) ^ 2) by ring]
      have h2' : h * (|x_til - x| * (b : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) * t * (12 * t * μ_i ^ 2) ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg b)) hxt_b_diff 2
        have hm := mul_le_mul hh_le hsq (sq_nonneg _) (by positivity)
        linarith only [hm, show 3 * t / 2 * (12 * t * μ_i ^ 2) ^ 2 = (3 / 2 : ℝ) * t * (12 * t * μ_i ^ 2) ^ 2 by ring]
      have h3 : (3 / 2 : ℝ) * t * (12 * t * μ_i ^ 2) ^ 2 ≤ 1 / 20 := by
        have hid : (3 / 2 : ℝ) * t * (12 * t * μ_i ^ 2) ^ 2 = 216 * (t * μ_i ^ 2) * (t * μ_i) ^ 2 := by ring
        rw [hid]
        have hb' : (t * μ_i) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) htμ 2
        have hmul := mul_le_mul htμ2 hb' (sq_nonneg _) (by norm_num)
        linarith only [hmul]
      linarith only [h1, h2', h3]
    rw [abs_mul, abs_of_pos hh0] at htri
    linarith only [htri, hq_le, hconst_le]
  have hH_all_bd : ∀ m ∈ range (b + 1), |H m| ≤ (b : ℝ) ^ 2 + (b : ℝ) := fun m hm => by
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hz : |(m : ℝ) - x_til * (b : ℝ)| ≤ (b : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith only [hmb, hxt0, hxt1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), hb_ge1]
    have hq : |kwQ b x_til m| ≤ 3 * (b : ℝ) ^ 2 := by
      have hid : kwQ b x_til m = ((m : ℝ) - x_til * (b : ℝ)) ^ 2 - (1 - 2 * x_til) * ((m : ℝ) - x_til * (b : ℝ))
          - x_til * (1 - x_til) * (b : ℝ) := by unfold kwQ; ring
      rw [hid]
      have h1 := abs_sub (((m : ℝ) - x_til * (b : ℝ)) ^ 2 - (1 - 2 * x_til) * ((m : ℝ) - x_til * (b : ℝ))) (x_til * (1 - x_til) * (b : ℝ))
      have h2 := abs_sub (((m : ℝ) - x_til * (b : ℝ)) ^ 2) ((1 - 2 * x_til) * ((m : ℝ) - x_til * (b : ℝ)))
      have ha : |((m : ℝ) - x_til * (b : ℝ)) ^ 2| ≤ (b : ℝ) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hb' : |(1 - 2 * x_til) * ((m : ℝ) - x_til * (b : ℝ))| ≤ (b : ℝ) := by
        rw [abs_mul]; have h12 : |1 - 2 * x_til| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith only [h12, hz, abs_nonneg ((m : ℝ) - x_til * (b : ℝ)), hb_ge1]
      have hc' : |x_til * (1 - x_til) * (b : ℝ)| ≤ (b : ℝ) := by
        have hnn : 0 ≤ x_til * (1 - x_til) * (b : ℝ) := by positivity
        rw [abs_of_nonneg hnn]
        have hx1x : x_til * (1 - x_til) ≤ 1 := by nlinarith only [hxt0, hxt1]
        nlinarith only [hx1x, hb_ge1]
      nlinarith only [h1, h2, ha, hb', hc', hb_ge1]
    have htri := abs_add_le (h * kwQ b x_til m) (L * ((m : ℝ) - x_til * (b : ℝ)))
    rw [abs_mul, abs_of_pos hh0, abs_mul] at htri
    have hL1 : |L| ≤ 1 := by
      have h1 : (t * μ_i) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) htμ 2
      linarith only [hL_abs, h1, show t ^ 2 * μ_i ^ 2 = (t * μ_i) ^ 2 by ring]
    have hh3 : h ≤ 3 / 20 := by linarith only [hh_le, ht1]
    have ha := mul_le_mul hh3 hq (abs_nonneg _) (by norm_num)
    have hb' := mul_le_mul hL1 hz (abs_nonneg _) (by norm_num)
    nlinarith only [htri, ha, hb', hb_ge1]
  have hEW_Z : ∑ m ∈ range (b + 1), binomPMF b x_til m * ((m : ℝ) - x_til * (b : ℝ)) = 0 := by
    have hμW : ∑ m ∈ range (b + 1), binomPMF b x_til m * (m : ℝ) = x_til * (b : ℝ) := by
      have h1 := binom_falling_moment 1 b x_til; simp only [fallingReal, pow_one, mul_one] at h1
      linarith only [h1, show (b : ℝ) * x_til = x_til * (b : ℝ) by ring]
    have hsp : ∀ m : ℕ, binomPMF b x_til m * ((m : ℝ) - x_til * (b : ℝ))
        = binomPMF b x_til m * (m : ℝ) - (x_til * (b : ℝ)) * binomPMF b x_til m := fun m => by ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hμW, binomPMF_sum_eq_one, mul_one, sub_self]
  have hEW_H : ∑ m ∈ range (b + 1), binomPMF b x_til m * H m = 0 := by
    have hsp : ∀ m : ℕ, binomPMF b x_til m * H m
        = h * (binomPMF b x_til m * kwQ b x_til m) + L * (binomPMF b x_til m * ((m : ℝ) - x_til * (b : ℝ))) :=
      fun m => by dsimp only [H]; ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binom_expect_Q_eq_zero, hEW_Z]; ring
  set ε_H : ℝ := ∑ m ∈ range (b + 1), binomPMF b x_til m * (H m) ^ 2
  have hEW_H2 : ε_H ≤ 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 4000 * t ^ 4 * μ_i ^ 4 * σ2 := by
    have hpt : ∀ m ∈ range (b + 1), binomPMF b x_til m * (H m) ^ 2
        ≤ 2 * h ^ 2 * (binomPMF b x_til m * (kwQ b x_til m) ^ 2)
          + 2 * L ^ 2 * (binomPMF b x_til m * ((m : ℝ) - x_til * (b : ℝ)) ^ 2) := fun m _ => by
      dsimp only [H]
      have hsq : (h * kwQ b x_til m + L * ((m : ℝ) - x_til * (b : ℝ))) ^ 2
          ≤ 2 * (h * kwQ b x_til m) ^ 2 + 2 * (L * ((m : ℝ) - x_til * (b : ℝ))) ^ 2 := by
        nlinarith only [sq_nonneg (h * kwQ b x_til m - L * ((m : ℝ) - x_til * (b : ℝ)))]
      have hmul := mul_le_mul_of_nonneg_left hsq (hpmf_W_nn m)
      linarith only [hmul, show binomPMF b x_til m * (2 * (h * kwQ b x_til m) ^ 2 + 2 * (L * ((m : ℝ) - x_til * (b : ℝ))) ^ 2)
          = 2 * h ^ 2 * (binomPMF b x_til m * (kwQ b x_til m) ^ 2)
            + 2 * L ^ 2 * (binomPMF b x_til m * ((m : ℝ) - x_til * (b : ℝ)) ^ 2) by ring]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, binom_var_Q_exact, ← choose_two_cast, binom_central_pow_2] at hsum
    have ht1' : 2 * h ^ 2 * (4 * x_til ^ 2 * (1 - x_til) ^ 2 * (b.choose 2 : ℝ))
        ≤ 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
      have hh2 : 2 * h ^ 2 ≤ (9 / 2 : ℝ) * t ^ 2 := by nlinarith only [hh0, hh_le]
      have hsqx : x_til ^ 2 * (1 - x_til) ^ 2 ≤ (3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2) := by
        have h1 := pow_le_pow_left₀ (by positivity) hxt1xt_le 2
        rw [mul_pow, mul_pow, mul_pow] at h1
        have hnn : 0 ≤ x ^ 2 * (1 - x) ^ 2 := by positivity
        nlinarith only [h1, hnn]
      have h4 := mul_le_mul_of_nonneg_right hsqx (show 0 ≤ 4 * (b.choose 2 : ℝ) by positivity)
      have hm := mul_le_mul hh2 h4 (by positivity) (by positivity)
      have hnn : 0 ≤ t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by positivity
      linarith only [hm, hnn,
        show 2 * h ^ 2 * (4 * x_til ^ 2 * (1 - x_til) ^ 2 * (b.choose 2 : ℝ))
            = (2 * h ^ 2) * (x_til ^ 2 * (1 - x_til) ^ 2 * (4 * (b.choose 2 : ℝ))) by ring,
        show (9 / 2 : ℝ) * t ^ 2 * ((3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2) * (4 * (b.choose 2 : ℝ)))
            = 27 * (t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring,
        show 30 * t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = 30 * (t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
    have ht2' : 2 * L ^ 2 * σ2W ≤ 4000 * t ^ 4 * μ_i ^ 4 * σ2 := by
      have hL2 : L ^ 2 ≤ (36 * t ^ 2 * μ_i ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg L) hL_abs 2; rwa [sq_abs] at this
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL2 zero_le_two) hσ2W_le hσ2W_nn (by positivity)
      have hnn : 0 ≤ t ^ 4 * μ_i ^ 4 * σ2 := by positivity
      linarith only [hm, hnn,
        show 2 * (36 * t ^ 2 * μ_i ^ 2) ^ 2 * ((121 / 100 : ℝ) * σ2)
            = (313632 / 100 : ℝ) * (t ^ 4 * μ_i ^ 4 * σ2) by ring,
        show 4000 * t ^ 4 * μ_i ^ 4 * σ2 = 4000 * (t ^ 4 * μ_i ^ 4 * σ2) by ring]
    dsimp only [σ2W] at ht2'
    linarith only [hsum, ht1', ht2']
  have hZW_diff : |Z_W - 1| ≤ 2 * ε_H + 8 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
    have hsum_core : ∑ m ∈ S_core, p m = (∑ m ∈ S_core, binomPMF b x_til m * Real.exp (H m)) / Z_W := by
      rw [Finset.sum_congr rfl hp_core, ← Finset.sum_div]
    have h1_sub : Z_W * (1 - ∑ m ∈ S_tail, p m) = ∑ m ∈ S_core, binomPMF b x_til m * Real.exp (H m) := by
      have hsp := hsplit_fn p; rw [hp_sum] at hsp
      have hsc : ∑ m ∈ S_core, p m = 1 - ∑ m ∈ S_tail, p m := by linarith only [hsp]
      rw [hsum_core] at hsc
      have := (div_eq_iff hZ_W_pos.ne').mp hsc
      linarith only [this]
    have hW_core : ∑ m ∈ S_core, binomPMF b x_til m = 1 - ∑ m ∈ S_tail, binomPMF b x_til m := by
      have hsp := hsplit_fn (binomPMF b x_til); rw [binomPMF_sum_eq_one] at hsp; linarith only [hsp]
    have hZW_id : (Z_W - 1) * (1 - ∑ m ∈ S_tail, p m)
        = (∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m))
          - (∑ m ∈ S_tail, binomPMF b x_til m * H m)
          - (∑ m ∈ S_tail, binomPMF b x_til m) + (∑ m ∈ S_tail, p m) := by
      have hH_core : ∑ m ∈ S_core, binomPMF b x_til m * H m = -(∑ m ∈ S_tail, binomPMF b x_til m * H m) := by
        have hsp := hsplit_fn (fun m => binomPMF b x_til m * H m); rw [hEW_H] at hsp; linarith only [hsp]
      have hrew : ∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m)
          = (∑ m ∈ S_core, binomPMF b x_til m * Real.exp (H m))
            - (∑ m ∈ S_core, binomPMF b x_til m) - (∑ m ∈ S_core, binomPMF b x_til m * H m) := by
        have hsp : ∀ m : ℕ, binomPMF b x_til m * (Real.exp (H m) - 1 - H m)
            = binomPMF b x_til m * Real.exp (H m) - binomPMF b x_til m - binomPMF b x_til m * H m := fun m => by ring
        simp_rw [hsp, Finset.sum_sub_distrib]
      linarith only [h1_sub, hW_core, hH_core, hrew]
    have hterm_rem : |∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m)| ≤ ε_H := by
      calc |∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m)|
          ≤ ∑ m ∈ S_core, |binomPMF b x_til m * (Real.exp (H m) - 1 - H m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_core, binomPMF b x_til m * (H m) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hpmf_W_nn m)]
            exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (by linarith only [hH_core_abs m hm])) (hpmf_W_nn m)
        _ ≤ ε_H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
            mul_nonneg (hpmf_W_nn m) (sq_nonneg _)
    have hterm_tH : |∑ m ∈ S_tail, binomPMF b x_til m * H m| ≤ ((b : ℝ) ^ 2 + (b : ℝ)) * τ_tail := by
      calc |∑ m ∈ S_tail, binomPMF b x_til m * H m|
          ≤ ∑ m ∈ S_tail, |binomPMF b x_til m * H m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_tail, binomPMF b x_til m * ((b : ℝ) ^ 2 + (b : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hpmf_W_nn m)]
            exact mul_le_mul_of_nonneg_left (hH_all_bd m (Finset.mem_filter.mp hm).1) (hpmf_W_nn m)
        _ = ((b : ℝ) ^ 2 + (b : ℝ)) * ∑ m ∈ S_tail, binomPMF b x_til m := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ ((b : ℝ) ^ 2 + (b : ℝ)) * τ_tail := mul_le_mul_of_nonneg_left htail_W (by positivity)
    have htail_p_nn : 0 ≤ ∑ m ∈ S_tail, p m := Finset.sum_nonneg fun m _ => hp_nn m
    have htail_W_nn : 0 ≤ ∑ m ∈ S_tail, binomPMF b x_til m := Finset.sum_nonneg fun m _ => hpmf_W_nn m
    have hden_ge : 1 / 2 ≤ 1 - ∑ m ∈ S_tail, p m := by
      have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 + 1 := by linarith only [pow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) 4]
      have hτ14 : τ_tail ≤ 1 / 100000 := by nlinarith only [hτ_small, hb4, hτ_nn]
      linarith only [htail_p, hτ14]
    have hLHS : (1 / 2 : ℝ) * |Z_W - 1| ≤ |(Z_W - 1) * (1 - ∑ m ∈ S_tail, p m)| := by
      have hden_abs : |1 - ∑ m ∈ S_tail, p m| = 1 - ∑ m ∈ S_tail, p m := abs_of_pos (by linarith only [hden_ge])
      rw [abs_mul, hden_abs]
      nlinarith only [hden_ge, abs_nonneg (Z_W - 1)]
    have hRHS : |(Z_W - 1) * (1 - ∑ m ∈ S_tail, p m)|
        ≤ ε_H + ((b : ℝ) ^ 2 + (b : ℝ)) * τ_tail + τ_tail + 2 * τ_tail := by
      rw [hZW_id]
      have h1 := abs_add_le ((∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m))
        - (∑ m ∈ S_tail, binomPMF b x_til m * H m) - (∑ m ∈ S_tail, binomPMF b x_til m)) (∑ m ∈ S_tail, p m)
      have h2 := abs_sub ((∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m))
        - (∑ m ∈ S_tail, binomPMF b x_til m * H m)) (∑ m ∈ S_tail, binomPMF b x_til m)
      have h3 := abs_sub (∑ m ∈ S_core, binomPMF b x_til m * (Real.exp (H m) - 1 - H m))
        (∑ m ∈ S_tail, binomPMF b x_til m * H m)
      rw [abs_of_nonneg htail_p_nn] at h1
      rw [abs_of_nonneg htail_W_nn] at h2
      linarith only [h1, h2, h3, hterm_rem, hterm_tH, htail_W, htail_p]
    have hb_le : (b : ℝ) ^ 2 + (b : ℝ) + 3 ≤ 4 * ((b : ℝ) ^ 2 + 1) := by nlinarith only [hb_ge1]
    have hτ_le := mul_le_mul_of_nonneg_right hb_le hτ_nn
    linarith only [hLHS, hRHS, hτ_le]
  have hεH_small : ε_H ≤ 1 / 100 := by
    have hC2_le_μ2 : x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ μ_i ^ 2 := by
      rw [choose_two_cast]
      have hb2 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge1]
      have h1 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ x ^ 2 * (1 - x) ^ 2 by positivity)
      have h2 : x * (1 - x) * (b : ℝ) ≤ μ_i := by
        have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
        nlinarith only [hμ_ge, hxb, hx0, hx1]
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      linarith only [h1, h3, show (x * (1 - x) * (b : ℝ)) ^ 2 = x ^ 2 * (1 - x) ^ 2 * (b : ℝ) ^ 2 by ring]
    have h1 : t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) ≤ (t * μ_i) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hC2_le_μ2 (sq_nonneg t)
      linarith only [hm, show t ^ 2 * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) = t ^ 2 * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring,
        show t ^ 2 * μ_i ^ 2 = (t * μ_i) ^ 2 by ring]
    have h2 : t ^ 4 * μ_i ^ 4 * σ2 ≤ (t * μ_i) ^ 3 * (t * μ_i ^ 2) := by
      have hσ_μ : σ2 ≤ μ_i := by
        dsimp only [σ2]; have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
        nlinarith only [hμ_ge, hxb, hx0, hx1]
      have hm := mul_le_mul_of_nonneg_left hσ_μ (show 0 ≤ t ^ 4 * μ_i ^ 4 by positivity)
      linarith only [hm, show t ^ 4 * μ_i ^ 4 * μ_i = (t * μ_i) ^ 3 * (t * μ_i ^ 2) by ring]
    have h3 : (t * μ_i) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) htμ 2
    have h4 : (t * μ_i) ^ 3 * (t * μ_i ^ 2) ≤ (1 / 1000 : ℝ) ^ 3 * (1 / 10000 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) htμ 3) htμ2 (by positivity) (by positivity)
    linarith only [hEW_H2, h1, h2, h3, h4]
  have hZW_half : 1 / 2 ≤ Z_W := by
    have hb24 : (b : ℝ) ^ 2 + 1 ≤ 2 * ((b : ℝ) ^ 4 + 1) := by nlinarith only [hb_ge1, sq_nonneg ((b : ℝ) ^ 2 - 1)]
    have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb24 (by norm_num : (0 : ℝ) ≤ 8)) hτ_nn
    linarith only [(abs_le.mp hZW_diff).1, hεH_small, ht', hτ_small]
  have hZW_two : Z_W ≤ 2 := by
    have hb24 : (b : ℝ) ^ 2 + 1 ≤ 2 * ((b : ℝ) ^ 4 + 1) := by nlinarith only [hb_ge1, sq_nonneg ((b : ℝ) ^ 2 - 1)]
    have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb24 (by norm_num : (0 : ℝ) ≤ 8)) hτ_nn
    linarith only [(abs_le.mp hZW_diff).2, hεH_small, ht', hτ_small]
  exact ⟨hb_ge1, hx0, hx45, ht0, ht1, hh0, hh_le, hμ_nn, hμ_ge, htμ, htμ2, hτ_nn, hτ_small,
    c, x_til, L, H, Z_W, rfl, rfl, rfl, fun _ => rfl, hxt0, hxt1, hxt_diff, hxt_b_diff, hxt1xt_le, hxt1xt_ge, hxt_b_le,
    hL_abs, hH_core_abs, hH_all_bd, htail_W, htail_p, hp_core, hZW_half, hZW_two, hEW_H2, hZW_diff⟩

/-- Single-column mean shift bound `|μ̃ - x̃ * b|` from `Engine1ColSetup`. -/
public theorem tiltedCol_mean_shift_of_setup {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail : ℝ}
    (S : Engine1ColSetup b x t h δ_lin α R_star M_A μ_i τ_tail) :
    let p := tiltedColPMF b x (engine1ColExp b x h δ_lin R_star M_A) α
    let μ_til : ℝ := ∑ m ∈ range (b + 1), p m * (m : ℝ)
    let σ2 : ℝ := (b : ℝ) * x * (1 - x)
    |μ_til - S.x_til * (b : ℝ)|
      ≤ 5000 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 500 * t ^ 2 * μ_i ^ 2 * σ2 + 30 * ((b : ℝ) ^ 3 + 1) * τ_tail := by
  intro p μ_til σ2
  have hx1 : x < 1 := by linarith [S.hx45]
  have h1x_pos : 0 < 1 - x := by linarith
  have h1xt_pos : 0 < 1 - S.x_til := by linarith [S.hxt1]
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; have := S.hx0; positivity
  set σ2W : ℝ := (b : ℝ) * S.x_til * (1 - S.x_til)
  have hσ2W_nn : 0 ≤ σ2W := by dsimp only [σ2W]; have := S.hxt0; positivity
  have hσ2W_le : σ2W ≤ (121 / 100 : ℝ) * σ2 := by
    have h1 := mul_le_mul_of_nonneg_left S.hxt1xt_le (Nat.cast_nonneg b)
    dsimp only [σ2W, σ2]; linarith only [h1]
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
  have hEW_Z : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) = 0 := by
    have hμW : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (m : ℝ) = S.x_til * (b : ℝ) := by
      have h1 := binom_falling_moment 1 b S.x_til; simp only [fallingReal, pow_one, mul_one] at h1
      linarith only [h1, show (b : ℝ) * S.x_til = S.x_til * (b : ℝ) by ring]
    have hsp : ∀ m : ℕ, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))
        = binomPMF b S.x_til m * (m : ℝ) - (S.x_til * (b : ℝ)) * binomPMF b S.x_til m := fun m => by ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hμW, binomPMF_sum_eq_one, mul_one, sub_self]
  have hp_sub_W_core : ∀ m ∈ S_core,
      p m - binomPMF b S.x_til m
        = (1 / S.Z_W) * (binomPMF b S.x_til m * S.H m + binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m)
            - (S.Z_W - 1) * binomPMF b S.x_til m) := fun m hm => by
    dsimp only [p]; rw [S.hp_core m hm]; field_simp [hZ_W_pos.ne']; ring
  have hrew : μ_til - S.x_til * (b : ℝ)
      = ∑ m ∈ range (b + 1), (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)) := by
    have hsp : ∀ m : ℕ, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))
        = p m * (m : ℝ) - (S.x_til * (b : ℝ)) * p m - binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) := fun m => by ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, hEW_Z, sub_zero]; rfl
  rw [hrew, hsplit_fn]
  have hz_b : ∀ m ∈ range (b + 1), |(m : ℝ) - S.x_til * (b : ℝ)| ≤ (b : ℝ) := fun m hm => by
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_le]; constructor <;> nlinarith only [hmb, S.hxt0, S.hxt1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), S.hb_ge1]
  have htail_m : |∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))| ≤ 3 * (b : ℝ) * τ_tail := by
    calc |∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))|
        ≤ ∑ m ∈ S_tail, |(p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S_tail, (p m + binomPMF b S.x_til m) * (b : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul]
          have hpm : |p m - binomPMF b S.x_til m| ≤ p m + binomPMF b S.x_til m := by
            rw [abs_le]; constructor <;> linarith only [hp_nn m, hpmf_W_nn m]
          exact mul_le_mul hpm (hz_b m (Finset.mem_filter.mp hm).1) (abs_nonneg _) (add_nonneg (hp_nn m) (hpmf_W_nn m))
      _ = (b : ℝ) * ((∑ m ∈ S_tail, p m) + (∑ m ∈ S_tail, binomPMF b S.x_til m)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, mul_comm]
      _ ≤ 3 * (b : ℝ) * τ_tail := by nlinarith only [S.htail_p, S.htail_W, S.hb_ge1]
  have hcore_eq : ∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))
      = (1 / S.Z_W) * (S.L * σ2W
          - (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)))
          + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)))
          + (S.Z_W - 1) * (∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)))) := by
    have h1 : ∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))
        = (1 / S.Z_W) * ((∑ m ∈ S_core, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)))
          + (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)))
          - (S.Z_W - 1) * (∑ m ∈ S_core, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)))) := by
      have hcongr : ∀ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))
          = (1 / S.Z_W) * (binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))
              + binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))
              - (S.Z_W - 1) * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)))) := fun m hm => by
        rw [hp_sub_W_core m hm]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hHZ_all : ∑ m ∈ range (b + 1), binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) = S.L * σ2W := by
      have hsp : ∀ m : ℕ, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))
          = h * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) * kwQ b S.x_til m)
            + S.L * (binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2) := fun m => by rw [S.hH_eq m]; ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binom_cov_Y_Q_eq_zero, binom_central_pow_2]
      dsimp only [σ2W]; ring
    have hHZ_core : ∑ m ∈ S_core, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))
        = S.L * σ2W - ∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)) := by
      have hsp := hsplit_fn (fun m => binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)))
      rw [hHZ_all] at hsp; linarith only [hsp]
    have hZ_core : ∑ m ∈ S_core, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))
        = -(∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))) := by
      have hsp := hsplit_fn (fun m => binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)))
      rw [hEW_Z] at hsp; linarith only [hsp]
    rw [h1, hHZ_core, hZ_core]; ring
  have hLσ : |S.L * σ2W| ≤ 45 * t ^ 2 * μ_i ^ 2 * σ2 := by
    rw [abs_mul, abs_of_nonneg hσ2W_nn]
    have hm := mul_le_mul S.hL_abs hσ2W_le hσ2W_nn (by have := S.ht0; have := S.hμ_nn; positivity)
    have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by have := S.ht0; have := S.hμ_nn; positivity
    linarith only [hm, hnn,
      show 36 * t ^ 2 * μ_i ^ 2 * ((121 / 100 : ℝ) * σ2) = (4356 / 100 : ℝ) * (t ^ 2 * μ_i ^ 2 * σ2) by ring,
      show 45 * t ^ 2 * μ_i ^ 2 * σ2 = 45 * (t ^ 2 * μ_i ^ 2 * σ2) by ring]
  have htHZ : |∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))|
      ≤ ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) * τ_tail := by
    calc |∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))|
        ≤ ∑ m ∈ S_tail, |binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S_tail, binomPMF b S.x_til m * ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hpmf_W_nn m), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hpmf_W_nn m)
          have hm' := mul_le_mul (S.hH_all_bd m (Finset.mem_filter.mp hm).1) (hz_b m (Finset.mem_filter.mp hm).1)
            (abs_nonneg _) (by positivity)
          linarith only [hm', show ((b : ℝ) ^ 2 + (b : ℝ)) * (b : ℝ) = (b : ℝ) ^ 3 + (b : ℝ) ^ 2 by ring]
      _ = ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) * ∑ m ∈ S_tail, binomPMF b S.x_til m := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) * τ_tail := mul_le_mul_of_nonneg_left S.htail_W (by positivity)
  have htZ : |(S.Z_W - 1) * ∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))| ≤ (b : ℝ) * τ_tail := by
    have hZW1 : |S.Z_W - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [S.hZW_half, S.hZW_two]
    have htailZ : |∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))| ≤ (b : ℝ) * τ_tail := by
      calc |∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))|
          ≤ ∑ m ∈ S_tail, |binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_tail, binomPMF b S.x_til m * (b : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hpmf_W_nn m)]; exact mul_le_mul_of_nonneg_left (hz_b m (Finset.mem_filter.mp hm).1) (hpmf_W_nn m)
        _ = (b : ℝ) * ∑ m ∈ S_tail, binomPMF b S.x_til m := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (b : ℝ) * τ_tail := mul_le_mul_of_nonneg_left S.htail_W (by positivity)
    rw [abs_mul]
    have := mul_le_mul hZW1 htailZ (abs_nonneg _) zero_le_one
    linarith only [this]
  have hrem_m : |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))|
      ≤ 2500 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        + 200 * t ^ 2 * μ_i ^ 2 * σ2 := by
    have h1 : |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))|
        ≤ 2 * h ^ 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| * (kwQ b S.x_til m) ^ 2)
          + 2 * S.L ^ 2 * (∑ m ∈ range (b + 1), binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
      calc |∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))|
          ≤ ∑ m ∈ S_core, |binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ S_core, binomPMF b S.x_til m * (S.H m) ^ 2 * |(m : ℝ) - S.x_til * (b : ℝ)| := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hpmf_W_nn m)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (by linarith only [S.hH_core_abs m hm])) (hpmf_W_nn m))
              (abs_nonneg _)
        _ ≤ ∑ m ∈ range (b + 1), binomPMF b S.x_til m * (S.H m) ^ 2 * |(m : ℝ) - S.x_til * (b : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
              mul_nonneg (mul_nonneg (hpmf_W_nn m) (sq_nonneg _)) (abs_nonneg _)
        _ ≤ ∑ m ∈ range (b + 1), (2 * h ^ 2 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| * (kwQ b S.x_til m) ^ 2)
              + 2 * S.L ^ 2 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hsq : (S.H m) ^ 2 ≤ 2 * (h * kwQ b S.x_til m) ^ 2 + 2 * (S.L * ((m : ℝ) - S.x_til * (b : ℝ))) ^ 2 := by
              rw [S.hH_eq m]
              nlinarith only [sq_nonneg (h * kwQ b S.x_til m - S.L * ((m : ℝ) - S.x_til * (b : ℝ)))]
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (hpmf_W_nn m))
              (abs_nonneg ((m : ℝ) - S.x_til * (b : ℝ)))
            have hz3 : ((m : ℝ) - S.x_til * (b : ℝ)) ^ 2 * |(m : ℝ) - S.x_til * (b : ℝ)| = |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3 := by
              rw [← sq_abs ((m : ℝ) - S.x_til * (b : ℝ))]; ring
            have hrew2 : binomPMF b S.x_til m * (2 * (h * kwQ b S.x_til m) ^ 2 + 2 * (S.L * ((m : ℝ) - S.x_til * (b : ℝ))) ^ 2)
                  * |(m : ℝ) - S.x_til * (b : ℝ)|
                = 2 * h ^ 2 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| * (kwQ b S.x_til m) ^ 2)
                  + 2 * S.L ^ 2 * (binomPMF b S.x_til m * |(m : ℝ) - S.x_til * (b : ℝ)| ^ 3) := by
              rw [← hz3]; ring
            linarith only [hm, hrew2]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hq_bd := binom_abs_Z_kwQ_sq_le_all b S.hxt0.le S.hxt1.le
    have hz_bd := binom_abs_Z_cube_le b S.hxt0.le S.hxt1.le
    have hpa : 2 * h ^ 2 * (300 * Real.sqrt (1 + S.x_til * (b : ℝ)) * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ))
        ≤ 2500 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
      have hh2 : 2 * h ^ 2 ≤ (9 / 2 : ℝ) * t ^ 2 := by nlinarith only [S.hh0, S.hh_le]
      have hsqx : S.x_til ^ 2 * (1 - S.x_til) ^ 2 ≤ (3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2) := by
        have h1' := pow_le_pow_left₀ (by have := S.hxt0; positivity) S.hxt1xt_le 2
        rw [mul_pow, mul_pow, mul_pow] at h1'
        have hnn : 0 ≤ x ^ 2 * (1 - x) ^ 2 := by positivity
        nlinarith only [h1', hnn]
      have hsr : Real.sqrt (1 + S.x_til * (b : ℝ)) ≤ (11 / 10 : ℝ) * Real.sqrt (1 + μ_i) := by
        have hsq : Real.sqrt (1 + S.x_til * (b : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt (1 + μ_i)) ^ 2 := by
          rw [Real.sq_sqrt (by have := S.hxt0; positivity), mul_pow, Real.sq_sqrt (by linarith only [S.hμ_nn])]
          nlinarith only [S.hxt_b_le, S.hμ_nn]
        nlinarith only [hsq, Real.sqrt_nonneg (1 + S.x_til * (b : ℝ)), Real.sqrt_nonneg (1 + μ_i)]
      have hprod1 := mul_le_mul hsr hsqx (by positivity) (by positivity)
      have hprod2 := mul_le_mul hh2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 300))
        (Nat.cast_nonneg (b.choose 2))) (by positivity) (by positivity)
      have hnn : 0 ≤ t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by positivity
      linarith only [hprod2, hnn,
        show 2 * h ^ 2 * (300 * Real.sqrt (1 + S.x_til * (b : ℝ)) * S.x_til ^ 2 * (1 - S.x_til) ^ 2 * (b.choose 2 : ℝ))
          = 2 * h ^ 2 * (300 * (Real.sqrt (1 + S.x_til * (b : ℝ)) * (S.x_til ^ 2 * (1 - S.x_til) ^ 2)) * (b.choose 2 : ℝ)) by ring,
        show (9 / 2 : ℝ) * t ^ 2 * (300 * ((11 / 10 : ℝ) * Real.sqrt (1 + μ_i) * ((3 / 2 : ℝ) * (x ^ 2 * (1 - x) ^ 2))) * (b.choose 2 : ℝ))
          = (22275 / 10 : ℝ) * (t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring,
        show 2500 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          = 2500 * (t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) by ring]
    have hpb : 2 * S.L ^ 2 * (5 * (1 + Real.sqrt (S.x_til * (b : ℝ))) * σ2W) ≤ 200 * t ^ 2 * μ_i ^ 2 * σ2 := by
      have hL2 : S.L ^ 2 ≤ 1296 * t ^ 4 * μ_i ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg S.L) S.hL_abs 2; rw [sq_abs] at this
        linarith only [this, show (36 * t ^ 2 * μ_i ^ 2) ^ 2 = 1296 * t ^ 4 * μ_i ^ 4 by ring]
      have hsr : 1 + Real.sqrt (S.x_til * (b : ℝ)) ≤ 2 * (1 + μ_i) := by
        have h1' : Real.sqrt (S.x_til * (b : ℝ)) ≤ 1 + S.x_til * (b : ℝ) := by
          nlinarith only [Real.sq_sqrt (show 0 ≤ S.x_til * (b : ℝ) by have := S.hxt0; positivity), Real.sqrt_nonneg (S.x_til * (b : ℝ))]
        linarith only [h1', S.hxt_b_le, S.hμ_nn]
      have ht2μ3 : t ^ 2 * μ_i ^ 2 * (1 + μ_i) ≤ 1 / 500000 := by
        have ha : t ^ 2 * μ_i ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          rw [show t ^ 2 * μ_i ^ 2 = (t * μ_i) ^ 2 by ring]; exact pow_le_pow_left₀ (by have := S.ht0; have := S.hμ_nn; positivity) S.htμ 2
        have hb' : t ^ 2 * μ_i ^ 3 ≤ (1 / 1000 : ℝ) * (1 / 10000 : ℝ) := by
          rw [show t ^ 2 * μ_i ^ 3 = (t * μ_i) * (t * μ_i ^ 2) by ring]
          exact mul_le_mul S.htμ S.htμ2 (by have := S.ht0; positivity) (by norm_num)
        linarith only [ha, hb', show t ^ 2 * μ_i ^ 2 * (1 + μ_i) = t ^ 2 * μ_i ^ 2 + t ^ 2 * μ_i ^ 3 by ring]
      have h1' := mul_le_mul (mul_le_mul_of_nonneg_left hL2 zero_le_two)
        (mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 5)) hσ2W_le hσ2W_nn (by have := S.hμ_nn; positivity))
        (by positivity) (by positivity)
      have h2' : 2 * (1296 * t ^ 4 * μ_i ^ 4) * (5 * (2 * (1 + μ_i)) * ((121 / 100 : ℝ) * σ2))
          = (313632 / 10 : ℝ) * (t ^ 2 * μ_i ^ 2 * (1 + μ_i)) * (t ^ 2 * μ_i ^ 2 * σ2) := by ring
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2μ3 (by norm_num : (0 : ℝ) ≤ 313632 / 10))
        (show 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 by positivity)
      have hnn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
      linarith only [h1', h2', h3', hnn]
    have hm1 := mul_le_mul_of_nonneg_left hq_bd (show 0 ≤ 2 * h ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hz_bd (show 0 ≤ 2 * S.L ^ 2 by positivity)
    dsimp only [σ2W] at hpb
    linarith only [h1, hm1, hm2, hpa, hpb]
  have hcore_abs : |∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ))|
      ≤ 2 * (45 * t ^ 2 * μ_i ^ 2 * σ2 + ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) * τ_tail
          + (2500 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 200 * t ^ 2 * μ_i ^ 2 * σ2)
          + (b : ℝ) * τ_tail) := by
    rw [hcore_eq, abs_mul, abs_of_pos (div_pos one_pos hZ_W_pos)]
    have htri1 := abs_add_le (S.L * σ2W - ∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))
        + ∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)))
      ((S.Z_W - 1) * ∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ)))
    have htri2 := abs_add_le (S.L * σ2W - ∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)))
      (∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ)))
    have htri3 := abs_sub (S.L * σ2W) (∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ)))
    have hinv : 1 / S.Z_W ≤ 2 := by rw [div_le_iff₀ hZ_W_pos]; linarith only [S.hZW_half]
    have hsum_bd : |S.L * σ2W - ∑ m ∈ S_tail, binomPMF b S.x_til m * S.H m * ((m : ℝ) - S.x_til * (b : ℝ))
          + ∑ m ∈ S_core, binomPMF b S.x_til m * (Real.exp (S.H m) - 1 - S.H m) * ((m : ℝ) - S.x_til * (b : ℝ))
          + (S.Z_W - 1) * ∑ m ∈ S_tail, binomPMF b S.x_til m * ((m : ℝ) - S.x_til * (b : ℝ))|
        ≤ 45 * t ^ 2 * μ_i ^ 2 * σ2 + ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) * τ_tail
          + (2500 * t ^ 2 * Real.sqrt (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) + 200 * t ^ 2 * μ_i ^ 2 * σ2)
          + (b : ℝ) * τ_tail := by
      linarith only [htri1, htri2, htri3, hLσ, htHZ, hrem_m, htZ]
    exact mul_le_mul hinv hsum_bd (abs_nonneg _) (by norm_num)
  have htri := abs_add_le (∑ m ∈ S_core, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)))
    (∑ m ∈ S_tail, (p m - binomPMF b S.x_til m) * ((m : ℝ) - S.x_til * (b : ℝ)))
  have hb_poly : 2 * ((b : ℝ) ^ 3 + (b : ℝ) ^ 2) + 2 * (b : ℝ) + 3 * (b : ℝ) ≤ 30 * ((b : ℝ) ^ 3 + 1) := by
    nlinarith only [S.hb_ge1, sq_nonneg ((b : ℝ) - 1)]
  have hτ_comb := mul_le_mul_of_nonneg_right hb_poly S.hτ_nn
  have hσ_nn : 0 ≤ t ^ 2 * μ_i ^ 2 * σ2 := by positivity
  linarith only [htri, hcore_abs, htail_m, hτ_comb, hσ_nn]

end ChiGnpE2E
