module

public import Vizing.MixedCover

@[expose] public section
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma discount_savings
    {a b x rho t Δ J0 th qh sh rh : ℝ}
    {L : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (_hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) (ht : 0 ≤ t) (hΔ : 0 ≤ Δ)
    (hcond1 : 4 * rho * a * x + (b * (1 - x) + a * (1 - 2 * x)) ≤ J0)
    (hcond2 : (2 * t + t ^ 2 - 1) * (b * (1 - x) + a * (1 - 2 * x)) ≤
      t ^ 2 * (J0 - 2 * a * x * (2 * rho - rho ^ 2)))
    (hth : 0 ≤ th) (hq0 : 0 ≤ qh) (hr0 : 0 ≤ rh) (hrx : rh ≤ x)
    (h12a : rh + qh ≤ sh) (_h12b : rh + th - sh ≤ x) :
    let _H0 : ℝ := b * (1 - x) + a * (1 - 2 * x)
    let T0 : ℝ := J0 - 2 * a * x * (2 * rho - rho ^ 2)
    let u : ℝ := 2 * t + t ^ 2
    let tauh : ℝ := min th (1 - x)
    let deltah : ℝ := max 0 (th - qh - x)
    let ph : ℝ := b * th + a * qh
    let Fh : ℝ := (J0 + Δ) - b * th - a * (2 * sh - qh)
    let etah : ℝ := if Fh + L ≤ ph + L then 1 else (ph + L) / (Fh + L)
    (rh / x) * (u * ((a + b) * tauh - a * x) - t ^ 2 * (T0 + Δ)) - u * a * deltah +
      (2 * t - t ^ 2) * (rh / x) * L ≤ (ph + L) * etah := by
  intro H0 T0 u tauh deltah ph Fh etah
  have hH0_nn : 0 ≤ H0 := add_nonneg (mul_nonneg hb (by linarith)) (mul_nonneg ha (by linarith))
  have hT0_ge : H0 ≤ T0 := by
    dsimp only [T0]
    have h1 : 2 * a * x * (2 * rho - rho ^ 2) ≤ 4 * rho * a * x := by
      have : 0 ≤ 2 * a * x * rho ^ 2 := by positivity
      linarith
    linarith
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hdelta_nn : 0 ≤ deltah := le_max_left _ _
  have htau_le_th : tauh ≤ th := min_le_left _ _
  have htau_le_1x : tauh ≤ 1 - x := min_le_right _ _
  have htau_nn : 0 ≤ tauh := le_min hth (by linarith)
  -- Define p' = b * tauh + a * max 0 (tauh - x - deltah)
  set p' : ℝ := b * tauh + a * max 0 (tauh - x - deltah)
  have hp'_nn : 0 ≤ p' := add_nonneg (mul_nonneg hb htau_nn) (mul_nonneg ha (le_max_left _ _))
  have hp'_le_ph : p' ≤ ph := by
    dsimp only [p', ph]
    have hmax_le : max 0 (tauh - x - deltah) ≤ qh := by
      apply max_le hq0
      have : th - qh - x ≤ deltah := le_max_right _ _
      linarith
    nlinarith
  have hp'_le_H0 : p' ≤ H0 := by
    dsimp only [p', H0]
    have hmax_le : max 0 (tauh - x - deltah) ≤ 1 - 2 * x := by
      apply max_le (by linarith); linarith
    nlinarith
  have hp'_ge : (a + b) * tauh - a * x - a * deltah ≤ p' := by
    dsimp only [p']
    have h1 : tauh - x - deltah ≤ max 0 (tauh - x - deltah) := le_max_right _ _
    nlinarith
  -- Step 1: Fh ≤ (J0 + Δ) - p' - 2*a*rh (since 2*sh - qh ≥ 2*rh + qh)
  have hFh_le : Fh ≤ (J0 + Δ) - p' - 2 * a * rh := by
    have h2s : 2 * rh + qh ≤ 2 * sh - qh := by linarith
    have h1 : p' ≤ b * th + a * qh := hp'_le_ph
    dsimp only [Fh]
    nlinarith
  -- Step 2 (Eq. 27): rh * Fh ≤ x * (T0 + Δ - p')
  have heq27 : rh * Fh ≤ x * (T0 + Δ - p') := by
    have htan : -2 * a * rh ^ 2 ≤ -4 * a * rho * x * rh + 2 * a * rho ^ 2 * x ^ 2 := by
      have : 0 ≤ 2 * a * (rh - rho * x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hFh_le hr0
    have hstep1 : rh * Fh ≤ rh * ((J0 + Δ) - p' - 4 * a * rho * x) + 2 * a * rho ^ 2 * x ^ 2 := by
      nlinarith
    have hcoef_nn : 0 ≤ (J0 + Δ) - p' - 4 * a * rho * x := by linarith
    have hstep2 : rh * ((J0 + Δ) - p' - 4 * a * rho * x) ≤ x * ((J0 + Δ) - p' - 4 * a * rho * x) :=
      mul_le_mul_of_nonneg_right hrx hcoef_nn
    have hrhs_eq : x * ((J0 + Δ) - p' - 4 * a * rho * x) + 2 * a * rho ^ 2 * x ^ 2 =
        x * (T0 + Δ - p') := by dsimp only [T0]; ring
    linarith
  let θ := rh / x
  have hn : 0 ≤ θ := div_nonneg hr0 hx0.le
  have hu : θ ≤ 1 := (div_le_one hx0).mpr hrx
  have heq28 : θ * (u * p' - t ^ 2 * (T0 + Δ)) +
      (2 * t - t ^ 2) * θ * L ≤ (ph + L) * etah := by
    dsimp only [etah]
    split_ifs with hle
    · rw [mul_one]
      have hu1_p : (u - 1) * p' ≤ t ^ 2 * (T0 + Δ) := by
        by_cases hu1 : 1 ≤ u
        · have h1 : (u - 1) * p' ≤ (u - 1) * H0 := mul_le_mul_of_nonneg_left hp'_le_H0 (by linarith)
          have h2 : t ^ 2 * T0 ≤ t ^ 2 * (T0 + Δ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
          dsimp only [u, H0, T0] at hcond2 ⊢
          linarith
        · push Not at hu1
          have h1 : (u - 1) * p' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'_nn
          have h2 : 0 ≤ t ^ 2 * (T0 + Δ) := mul_nonneg (sq_nonneg t) (by linarith)
          linarith
      have hpay := mul_le_mul_of_nonneg_left (show u * p' - t ^ 2 * (T0 + Δ) ≤ p' by linarith) hn
      have hw := mul_le_mul_of_nonneg_right (show 2*t-t^2 ≤ 1 by nlinarith [sq_nonneg (t-1)])
        (mul_nonneg hn hL)
      linarith only [hp'_le_ph,hpay,hw,mul_le_mul_of_nonneg_right hu hp'_nn,
        mul_le_mul_of_nonneg_right hu hL]
    · have hpos : 0 < Fh + L := by linarith
      have hθ : θ * Fh ≤ T0 + Δ - p' := by
        unfold θ; rw [div_mul_eq_mul_div, div_le_iff₀ hx0]; linarith
      have h1 := mul_le_mul_of_nonneg_left hθ (mul_nonneg (sq_nonneg t) hn)
      have h2 := mul_le_mul_of_nonneg_left hp'_le_ph (mul_nonneg ht hn)
      have h3 := mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg (sq_nonneg t) hn) hL)
      have hs : 2 * t * θ * (ph + L) - t^2 * θ^2 * (Fh + L) ≤
          (ph + L) * ((ph + L) / (Fh + L)) := by
        rw [← mul_div_assoc (ph+L) (ph+L), le_div_iff₀ hpos]
        linarith only [sq_nonneg (ph + L - t * θ * (Fh + L))]
      unfold u
      linarith only [hs,h1,h2,h3]
  -- Step 4: Replace p' by (a + b)*tauh - a*x - a*deltah and use rh / x ≤ 1 on -u * a * deltah
  have hrx_le1 : rh / x ≤ 1 := (div_le_one hx0).mpr hrx
  have hstep_p : (rh / x) * (u * ((a + b) * tauh - a * x - a * deltah) - t ^ 2 * (T0 + Δ)) ≤
      (rh / x) * (u * p' - t ^ 2 * (T0 + Δ)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hr0 hx0.le)
  have hdelta_err : (rh / x) * (u * a * deltah) ≤ u * a * deltah := by
    have : 0 ≤ u * a * deltah := by positivity
    nlinarith
  have hrewrite :
      (rh / x) * (u * ((a + b) * tauh - a * x - a * deltah) - t ^ 2 * (T0 + Δ)) =
      (rh / x) * (u * ((a + b) * tauh - a * x) - t ^ 2 * (T0 + Δ)) - (rh / x) * (u * a * deltah) := by ring
  unfold θ at heq28
  linarith only [hstep_p, hdelta_err, hrewrite, heq28]

end Vizing.Round9
