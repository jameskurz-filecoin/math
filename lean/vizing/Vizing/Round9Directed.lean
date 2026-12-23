module

public import Vizing.Round9Mass
public import Vizing.DiscountedCover
public import Vizing.DiscountSavings

@[expose] public section
namespace Vizing
open Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

namespace VizingData
variable (d : VizingData G H (3503/5000))
lemma row_swap_sound9
    {j : ℕ} (hj : 2 ≤ j) {J r : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hslo : (j : ℝ) - 1 ≤ 2 * ((r ^ 2 - 1) / ((j : ℝ) - 1)))
    (hshi : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2 * ((j : ℝ) - 1))
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - d.y)
    (_hb_nn : 0 ≤ ((j : ℝ) + 1 - d.y - J) -
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2)) :
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let h : ℝ := min 1 ((s + ((j : ℝ) - 1))/3)
    let N : ℝ := (j : ℝ) + 1 - d.y - J
    let M : ℝ := ((j : ℝ) + 1) * (3503 / 5000 : ℝ) - J - N * d.x
    let a : ℝ := ((j : ℝ) - 1) * (1 - d.y) + B
    let b : ℝ := N - B
    0 ≤ d.y * (M + s * d.lVal - h * d.kVal + ((j : ℝ) - 1) * d.vVal - a * d.zVal) + b * (d.KVal - d.reserve) -
      ((s + ((j : ℝ) - 1))/3) * (1 - 2*d.y) * d.bd := by
  intro s B h N M a b
  let χ := (s + ((j : ℝ) - 1))/3
  have hpt : ∀ h0 ∈ d.PH,
      a * ((d.R h0 ∩ d.WG).card : ℝ) + χ * (1 - 2*d.y) * ((d.R h0 ∩ d.BG).card : ℝ) ≤
      (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) +
      s * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
      h * (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) +
      b * ((d.PG.card : ℝ) - ((d.R h0).card : ℝ)) +
      ((j : ℝ) - 1) * ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g := by
    intro h0 hh0
    have hsw := charged_swap d.hD d.hn d.hPG (d.hR_pack h0 hh0) hj hJ hJ_adm hr hslo hshi d.hy_half hB_le
    dsimp only at hsw
    exact hsw
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  -- Rewrite double sum of tauG over R h0 ∩ WG as d.m * d.n * d.y * d.vVal
  have hv_sum : ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g = d.m * d.n * d.y * d.vVal := by
    have hswap : ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g =
        ∑ g ∈ d.WG, ((d.PH.filter (fun h0 => g ∈ d.R h0)).card : ℝ) * d.tauG g := by
      calc ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g
          = ∑ h0 ∈ d.PH, ∑ g ∈ d.WG, if g ∈ d.R h0 then d.tauG g else 0 := by
              refine Finset.sum_congr rfl fun h0 _ => ?_
              rw [← Finset.sum_filter]; congr 1; ext g; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ g ∈ d.WG, ∑ h0 ∈ d.PH, if g ∈ d.R h0 then d.tauG g else 0 := Finset.sum_comm
        _ = ∑ g ∈ d.WG, ((d.PH.filter (fun h0 => g ∈ d.R h0)).card : ℝ) * d.tauG g := by
              refine Finset.sum_congr rfl fun g _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]; dsimp only [vVal, rG]
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    have hy_ne : d.y ≠ 0 := d.hy_pos.ne'
    field_simp [hm_ne, hn_ne, hy_ne]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by field_simp [hn_ne]
  -- Divide by m * n
  have hdiv := div_le_div_of_nonneg_right hsum d.hmn_pos.le
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  have hLHS : a * (∑ h0 ∈ d.PH, ((d.R h0 ∩ d.WG).card : ℝ)) / (d.m * d.n) = d.y * (a * d.zVal) := by
    rw [mul_div_assoc, ← d.y_mul_z_eq]; ring
  have hRHS1 : (d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) /
      (d.m * d.n) = d.y * (((j : ℝ) + 1) * d.cAct - J - N * d.x) := by
    rw [hPHc, hPGc]; dsimp only [cAct]; field_simp [hm_ne, hn_ne]
  have hRHS2 : (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) =
      d.y * (s * d.lVal) := by
    rw [hPHc, ← Finset.sum_div]; dsimp only [lVal]; field_simp [hm_ne, hn_ne]
  have hRHS3 : (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) =
      d.y * (h * d.kVal) := by
    rw [hPHc, ← Finset.sum_div]; dsimp only [kVal]; field_simp [hm_ne, hn_ne]
  have hRHS5 : ((j : ℝ) - 1) * (∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) =
      d.y * (((j : ℝ) - 1) * d.vVal) := by
    rw [hv_sum]; field_simp [hm_ne, hn_ne]
  have hsplit_div :
      ((d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) +
       (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
       (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) +
       b * ∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ)) +
       ((j : ℝ) - 1) * ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) =
      (d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) / (d.m * d.n) +
      (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) -
      (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) +
      b * (∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ))) / (d.m * d.n) +
      ((j : ℝ) - 1) * (∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) := by ring
  rw [add_div, hLHS, hsplit_div, hRHS1, hRHS2, hRHS3, hRHS5] at hdiv
  have hj1_pos : 0 ≤ (j : ℝ) + 1 := by positivity
  have hc_step : ((j : ℝ) + 1) * d.cAct ≤ ((j : ℝ) + 1) * (3503 / 5000 : ℝ) :=
    mul_le_mul_of_nonneg_left d.hcAct_le hj1_pos
  have hy_nn : 0 ≤ d.y := d.hy_pos.le
  have hb : χ*(1-2*d.y)*(∑ h ∈ d.PH, ((d.R h ∩ d.BG).card : ℝ)) / (d.m*d.n) =
      χ*(1-2*d.y)*d.bd := by unfold bd; ring
  have hdef : b * (∑ h ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h).card : ℝ))) / (d.m*d.n) =
      b*(d.KVal-d.reserve) := by unfold reserve deficit; ring
  rw [hb, hdef] at hdiv
  dsimp only [M]
  unfold χ at hdiv
  linarith only [hdiv, mul_le_mul_of_nonneg_left hc_step hy_nn]

lemma row_mix_sound9
    {j : ℕ} (hj : 2 ≤ j) {J r t r0 : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hslo : (j : ℝ) - 1 ≤ 2 * ((r ^ 2 - 1) / ((j : ℝ) - 1)))
    (hshi : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2 * ((j : ℝ) - 1))
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - d.y)
    (ha_nn : 0 ≤ ((j : ℝ) - 1) * (1 - d.y) +
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2))
    (hb_nn : 0 ≤ ((j : ℝ) + 1 - d.y - J) -
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0_0 : 0 ≤ r0) (hr0_1 : r0 ≤ 1)
    (hcond1 :
      let s := (r ^ 2 - 1) / ((j : ℝ) - 1)
      let B := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
      let N := (j : ℝ) + 1 - d.y - J
      let M := ((j : ℝ) + 1) * (3503 / 5000 : ℝ) - J - N * d.x
      let a := ((j : ℝ) - 1) * (1 - d.y) + B
      let b := N - B
      let D := (509 / 5000 : ℝ) + d.y - d.x
      let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
      let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
      0 ≤ J0 - 4 * r0 * a * d.x - cap)
    (hcond2 :
      let s := (r ^ 2 - 1) / ((j : ℝ) - 1)
      let B := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
      let N := (j : ℝ) + 1 - d.y - J
      let M := ((j : ℝ) + 1) * (3503 / 5000 : ℝ) - J - N * d.x
      let a := ((j : ℝ) - 1) * (1 - d.y) + B
      let b := N - B
      let D := (509 / 5000 : ℝ) + d.y - d.x
      let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
      let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
      let T0 := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
      let u := 2 * t + t ^ 2
      0 ≤ t ^ 2 * T0 - (u - 1) * cap) :
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let h : ℝ := min 1 ((s + ((j : ℝ) - 1))/3)
    let N : ℝ := (j : ℝ) + 1 - d.y - J
    let M : ℝ := ((j : ℝ) + 1) * (3503 / 5000 : ℝ) - J - N * d.x
    let a : ℝ := ((j : ℝ) - 1) * (1 - d.y) + B
    let b : ℝ := N - B
    let D : ℝ := (509 / 5000 : ℝ) + d.y - d.x
    let Dp : ℝ := (509 / 5000 : ℝ) + d.x - d.y
    let m : ℝ := M + s * d.lVal - h * d.kVal
    let P : ℝ := 2 * d.x * d.ZVal + d.y * d.zVal + d.Eval - (3 - 3 * (3503 / 5000 : ℝ) - d.pi) - 3*d.slack
    let J0 : ℝ := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
    let T0 : ℝ := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
    let u : ℝ := 2 * t + t ^ 2
    let gain : ℝ := u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal -
      u * a * d.swap.reserve - t ^ 2 * d.y * (s * (D - d.lVal) + h * d.kVal) +
      (2*t-t^2)*((j:ℝ)-1)*d.y*d.core
    0 ≤ (1 - d.y) * m + ((j : ℝ) - 1) * d.wVal + a * P + b * (Dp - d.LVal - d.KVal) - gain := by
  intro s B h N M a b D Dp m_lin P J0 T0 u gain
  have h24 := discounted_cover d.hD d.hm d.hn d.hPG d.hPG_card d.hPH d.hPH_card
    hj hJ hJ_adm hr hslo hshi d.hy_half hB_le ha_nn hb_nn
  dsimp only at h24
  -- Relate `m0` in `h24` to `m_lin` and `Δ = Jcal - J0`
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  set m0 : ℝ := (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ) +
    s * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
    h * (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n)) / d.m
  have hm0_eq : m0 = ((j : ℝ) + 1) * d.cAct - J - N * d.x + s * d.lVal - h * d.kVal := by
    dsimp only [m0]; rw [hPGc, ← Finset.sum_div, ← Finset.sum_div]
    dsimp only [cAct, lVal, kVal]; field_simp [hm_ne, hn_ne]
  set Δ₁ : ℝ := s * (D - d.lVal) + h * d.kVal
  set Δ₂ : ℝ := ((j : ℝ) + 1) * ((3503 / 5000 : ℝ) - d.cAct)
  set Δ : ℝ := Δ₁ + Δ₂
  have hs0 : 0 ≤ s := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact div_nonneg (by nlinarith only [hr]) (by linarith)
  have hh0 : 0 ≤ h := by unfold h; exact le_min (by norm_num) (by unfold s; linarith)
  have hD_l : 0 ≤ D - d.lVal := by
    have hD_ok := d.row_D_sound9
    have hk_nn : 0 ≤ d.kVal := d.vec_nonneg 1
    dsimp only [D]; linarith
  have hΔ₁_nn : 0 ≤ Δ₁ := add_nonneg (mul_nonneg hs0 hD_l) (mul_nonneg hh0 (d.vec_nonneg 1))
  have hΔ₂_nn : 0 ≤ Δ₂ := mul_nonneg (by positivity) (by linarith [d.hcAct_le])
  have hΔ_nn : 0 ≤ Δ := add_nonneg hΔ₁_nn hΔ₂_nn
  set Jcal : ℝ := 2 * a * (1 - d.x) + b * (2 - d.x) - m0
  have hJcal_eq : Jcal = J0 + Δ := by
    dsimp only [Jcal, J0, Δ, Δ₁, Δ₂, M]; rw [hm0_eq]; ring
  -- Apply transposed duplicate_witness_eq12 (on d.swap) to get pointwise inequalities for h0 ∈ d.WH
  have hdw' := duplicate_witness_eq12 d.swap.hD d.swap.hn d.swap.hPG_card d.swap.hPH d.swap.hPH_card
    d.swap.R d.swap.hR_sub d.swap.hR_2m
  -- Note: d.swap.WG = d.WH, d.swap.tG h0 = d.tH h0, etc.
  let qH (h0 : W) : ℝ := ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 = h0)).card : ℝ) / d.m
  let L (h0 : W) := ((j:ℝ)-1) * d.rawL h0 / d.m
  let pH (h0 : W) : ℝ := b * d.tH h0 + a * qH h0 + L h0
  let FH (h0 : W) : ℝ := Jcal - b * d.tH h0 - a * (2 * d.sH h0 - qH h0) + L h0
  let etaH (h0 : W) : ℝ := if FH h0 ≤ pH h0 then 1 else pH h0 / FH h0
  let δH (h0 : W) : ℝ := max 0 (d.tH h0 - qH h0 - d.x)
  have hpt_dw' : ∀ h0 ∈ d.WH,
      d.rH h0 + qH h0 ≤ d.sH h0 ∧ d.rH h0 + d.tH h0 - d.sH h0 ≤ d.x ∧ d.rH h0 * d.tH h0 ≤ d.x * d.sH h0 := by
    intro h0 hh0
    have h1 := hdw'.1 h0 hh0
    have ht_eq : ((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m = d.tH h0 := by
      dsimp only [tH]; congr 1
      have heq : layerG (d.D.image Prod.swap) h0 = layerH d.D h0 := layerG_swap d.D h0
      rw [heq]
    have hq_eq : (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / d.m = qH h0 := by
      dsimp only [qH]; congr 1
      have hc : ((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card =
          (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 = h0)).card := by
        refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
        · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1', h2'⟩
          rcases mem_image.mp hqI with ⟨r', hr'D, rfl⟩; exact mem_filter.mpr ⟨hr'D, h2', h1'⟩
        · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
        · intro r' hr'; rcases mem_filter.mp hr' with ⟨hr'D, h1', h2'⟩
          exact ⟨r'.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r', hr'D, rfl⟩, h2', h1'⟩, by simp⟩
      exact_mod_cast hc
    have hs_eq : (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m = d.sH h0 := by
      dsimp only [sH]; congr 1
      have hc : ((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card =
          (d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h0)).card := by
        refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
        · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1', h2'⟩
          rcases mem_image.mp hqI with ⟨r', hr'D, rfl⟩; exact mem_filter.mpr ⟨hr'D, h2', h1'⟩
        · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
        · intro r' hr'; rcases mem_filter.mp hr' with ⟨hr'D, h1', h2'⟩
          exact ⟨r'.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r', hr'D, rfl⟩, h2', h1'⟩, by simp⟩
      exact_mod_cast hc
    change d.rH h0 + (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / d.m ≤
        (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m ∧
      d.rH h0 + ((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m -
        (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m ≤ d.x ∧
      d.rH h0 * (((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m) ≤
        d.x * ((((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m) at h1
    rw [ht_eq, hq_eq, hs_eq] at h1
    exact h1
  have hdelta_sum : (∑ h ∈ d.WH, δH h) / d.n ≤ d.swap.reserve := by
    refine le_trans (le_of_eq ?_) d.swap.delta_le
    congr 1
    apply sum_congr (show d.WH = d.swap.WG from rfl)
    intro h _
    change _ = max 0 (((layerG (d.D.image Prod.swap) h).card : ℝ)/d.m -
      (((d.D.image Prod.swap).filter (fun p => p.1 = h ∧ p.2 ∈ d.WG)).card : ℝ) / d.m - d.x)
    rw [layerG_swap,card_filter_swap]
    simp [δH,tH,qH,and_comm]
  have hj' : 0 ≤ (j:ℝ)-1 := by
    have : (2:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hsav_pt : ∀ h0 ∈ d.WH,
      (d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) - u * a * δH h0 +
      (2*t-t^2)*(d.rH h0/d.x)*L h0 ≤
      pH h0 * etaH h0 := by
    intro h0 hh0
    have hdw_h := hpt_dw' h0 hh0
    have ht_nn : 0 ≤ d.tH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hq_nn : 0 ≤ qH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hs_nn : 0 ≤ d.sH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hr_nn : 0 ≤ d.rH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hs_le_t : d.sH h0 ≤ d.tH h0 := by
      dsimp only [sH, tH]; apply div_le_div_of_nonneg_right _ d.hm_pos.le
      have hnat : (d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h0)).card ≤ (layerH d.D h0).card := by
        rw [card_layerH]
        exact Finset.card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
      exact_mod_cast hnat
    have hq_le_s : qH h0 ≤ d.sH h0 := by linarith [hdw_h.1]
    have hr_le_x : d.rH h0 ≤ d.x := by
      dsimp only [rH, x]
      apply div_le_div_of_nonneg_right _ d.hm_pos.le
      rw [← d.hPG_card]; exact_mod_cast Finset.card_le_card (filter_subset _ _)
    have hc1' : 4 * r0 * a * d.x + (b * (1 - d.x) + a * (1 - 2 * d.x)) ≤ J0 := by
      dsimp only at hcond1; dsimp only [J0, s, B, N, M, a, b, D] at *; linarith
    have hc2' : (2 * t + t ^ 2 - 1) * (b * (1 - d.x) + a * (1 - 2 * d.x)) ≤
        t ^ 2 * (J0 - 2 * a * d.x * (2 * r0 - r0 ^ 2)) := by
      have hident : 1 - (1 - r0) ^ 2 = 2 * r0 - r0 ^ 2 := by ring
      dsimp only at hcond2; rw [hident] at hcond2; dsimp only [J0, s, B, N, M, a, b, D] at *; linarith
    have hl : 0 ≤ L h0 := div_nonneg (mul_nonneg hj' (sum_nonneg fun g _ =>
      mul_nonneg (d.tau_nn g) (Nat.cast_nonneg _))) d.hm_pos.le
    have hlin := discount_savings hl ha_nn hb_nn d.hx_pos d.x_le_half hr0_0 hr0_1 ht0 hΔ_nn
      hc1' hc2' ht_nn hq_nn hr_nn hr_le_x hdw_h.1 hdw_h.2.1
    dsimp only at hlin
    have hT0_eq : J0 - 2 * a * d.x * (2 * r0 - r0 ^ 2) = T0 := by dsimp only [T0]; ring
    rw [hT0_eq] at hlin
    dsimp only [etaH,FH]; simp only [hJcal_eq]; exact hlin
  have hsav_sum := div_le_div_of_nonneg_right (Finset.sum_le_sum hsav_pt) d.hn_pos.le
  -- Compute LHS of hsav_sum cleanly
  have hsav_lhs :
      (∑ h0 ∈ d.WH, ((d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) -
        u * a * δH h0)) / d.n =
      u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * (T0 + Δ)) * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n) := by
    have hpt_eq : ∀ h0 ∈ d.WH,
        (d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) - u * a * δH h0 =
        u * (a + b) * (d.rH h0 * d.tauH h0 / d.x) -
        (u * a * d.x + t ^ 2 * (T0 + Δ)) * (d.rH h0 / d.x) - u * a * δH h0 := fun h0 _ => by ring
    rw [Finset.sum_congr rfl hpt_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [VVal, ZVal]
    have hx_ne : d.x ≠ 0 := d.hx_pos.ne'
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp [hn_ne, hx_ne]
  rw [sum_add_distrib,add_div,hsav_lhs] at hsav_sum
  have hcommon : (2*t-t^2)*((j:ℝ)-1)*d.y*d.core ≤
      (∑ h ∈ d.WH, (2*t-t^2)*(d.rH h/d.x)*L h) / d.n := by
    refine (le_trans (le_of_eq (show (2*t-t^2)*((j:ℝ)-1)*d.y*d.core =
      (2*t-t^2)*((j:ℝ)-1)*(d.y*d.core) by ring)) ?_)
    refine le_trans (mul_le_mul_of_nonneg_left d.common_mass
      (mul_nonneg (by nlinarith only [ht0,ht1]) hj')) (le_of_eq ?_)
    rw [← mul_div_assoc, mul_sum]
    unfold L
    rw [div_mul_eq_div_div, sum_div]
    congr 1
    exact sum_congr rfl fun h _ => by
      change (2*t-t^2)*((j:ℝ)-1)*(d.rH h/d.x * d.rawL h) / d.m = _
      ring
  have hdH_ident :
      2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
      (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) =
      (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + (2 - d.x) * (1 - d.y) := by
    have hWH_part : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH))
          (d.D.filter (fun p => p.2 ∈ d.WH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hPH_part : (d.D.filter (fun p => p.2 ∈ d.PH)).card +
        (d.D.filter (fun p => p.2 ∉ d.PH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ d.PH)) (d.D.filter (fun p => p.2 ∉ d.PH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [mem_union, mem_filter]; tauto
    have hNPH_eq : ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) =
        ∑ h0 ∈ d.PH, ((sliceH d.D (closedNbhd H h0)).card : ℝ) := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h0 => sliceH d.D (closedNbhd H h0)) := by
        intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp (d.hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hnat : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card =
          ∑ h0 ∈ d.PH, (sliceH d.D (closedNbhd H h0)).card := by
        rw [← Finset.card_biUnion hd]
        congr 1; ext p; simp only [sliceH, mem_filter, mem_biUnion, mem_closedNbhdSet]
        constructor
        · rintro ⟨hpD, h0, hh0, hph⟩; exact ⟨h0, hh0, hpD, hph⟩
        · rintro ⟨h0, hh0, hpD, hph⟩; exact ⟨hpD, h0, hh0, hph⟩
      exact_mod_cast hnat
    have hPH_eq : ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) =
        ∑ h0 ∈ d.PH, ((layerH d.D h0).card : ℝ) := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h0 => d.D.filter (fun p => p.2 = h0)) := by
        intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hnat : (d.D.filter (fun p => p.2 ∈ d.PH)).card = ∑ h0 ∈ d.PH, (layerH d.D h0).card := by
        have h1 : d.D.filter (fun p => p.2 ∈ d.PH) = d.PH.biUnion (fun h0 => d.D.filter (fun p => p.2 = h0)) := by
          ext p; simp only [mem_filter, mem_biUnion]
          exact ⟨fun ⟨h1, h2⟩ => ⟨p.2, h2, h1, rfl⟩, fun ⟨h0, hh0, h1, h2⟩ => ⟨h1, h2 ▸ hh0⟩⟩
        rw [h1, Finset.card_biUnion hd]
        refine Finset.sum_congr rfl fun h0 _ => by rw [card_layerH]
      exact_mod_cast hnat
    have hL_sum : ∑ h0 ∈ d.PH, ellH (G := G) (H := H) d.D h0 =
        ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) - (d.PH.card : ℝ) * d.m := by
      simp only [ellH, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hNPH_eq]; rfl
    have hK_sum : ∑ h0 ∈ d.PH, kayH (G := G) (H := H) d.D h0 =
        ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) +
        ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) - (d.PH.card : ℝ) * (2 * d.m - (rho G : ℝ)) := by
      dsimp only [sliceH] at hNPH_eq
      simp only [kayH, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hNPH_eq, hPH_eq]
      dsimp only [m]; ring
    have hWH_r : ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) =
        (d.D.card : ℝ) - ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) := by
      have : ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) +
          ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hWH_part
      linarith
    have hnotPH_r : ((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) =
        (d.D.card : ℝ) - ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) := by
      have : ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) +
          ((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hPH_part
      linarith
    have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
    rw [hWH_r, hnotPH_r]
    dsimp only [cAct, LVal, KVal]
    rw [hL_sum, hK_sum, hPHc]
    have hrhoG : (rho G : ℝ) = d.m * d.x := by dsimp only [x]; field_simp [hm_ne]
    rw [hrhoG]
    field_simp [hm_ne, hn_ne]; ring
  -- Combine `h24`, `hsav_sum`, `hdH_ident`, `P_ge_white9`, `hdelta_sum`, and `Z ≤ y`
  have hZ_le_y : d.ZVal ≤ d.y := by
    have h := d.swap.row_cap_sound9
    rw [d.swap_x, d.swap_zVal] at h; linarith
  have hu_nn : 0 ≤ u := by dsimp only [u]; nlinarith only [ht0]
  have hdelta_err : u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n) ≤ u * a * d.swap.reserve :=
    mul_le_mul_of_nonneg_left hdelta_sum (mul_nonneg hu_nn ha_nn)
  have hΔ₁_err : t ^ 2 * Δ₁ * d.ZVal ≤ t ^ 2 * d.y * Δ₁ := by
    have hnn : 0 ≤ t ^ 2 * Δ₁ := mul_nonneg (sq_nonneg t) hΔ₁_nn
    nlinarith only [hZ_le_y, hnn]
  have hΔ₂_good : 0 ≤ (1 - d.y - t ^ 2 * d.ZVal) * Δ₂ := by
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have hZ_nn : 0 ≤ d.ZVal := d.vec_nonneg 5
    have h1 : t ^ 2 * d.ZVal ≤ d.y := by nlinarith only [ht2_le1, hZ_nn, hZ_le_y]
    have h2 : 0 ≤ 1 - d.y - t ^ 2 * d.ZVal := by linarith only [h1, d.y_le_half]
    exact mul_nonneg h2 hΔ₂_nn
  have haP : a * (2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi) ≤ a * P :=
    mul_le_mul_of_nonneg_left d.P_ge_white9 ha_nn
  have hbD : b * (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) ≤ b * (Dp - d.LVal - d.KVal) :=
    mul_le_mul_of_nonneg_left (by dsimp only [Dp]; linarith [d.hcAct_le]) hb_nn
  -- Match h24 terms with our names:
  have h24_match : Jcal * (1 - d.y) + (∑ h0 ∈ d.WH, pH h0 * etaH h0) / d.n ≤
      2 * b * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
      b * (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := h24
  have h24' : Jcal * (1 - d.y) + (∑ h0 ∈ d.WH, pH h0 * etaH h0) / d.n ≤
      b * (2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
        (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n))) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := by
    have heq_r : 2 * b * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
        b * (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) +
        a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal =
        b * (2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
          (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n))) +
        a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := by ring
    linarith only [h24_match, heq_r]
  rw [hdH_ident, hJcal_eq] at h24'
  have hm_rel : (1 - d.y) * (J0 + Δ₁) =
      2 * a * d.pi + b * (2 - d.x) * (1 - d.y) - (1 - d.y) * m_lin := by
    dsimp only [J0, Δ₁, pi, m_lin]; ring
  have hcomb : (J0 + Δ₁) * (1 - d.y) + (1 - d.y - t ^ 2 * d.ZVal) * Δ₂ +
      (u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal - t ^ 2 * Δ₁ * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n)) =
      (J0 + (Δ₁ + Δ₂)) * (1 - d.y) +
      (u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * (T0 + (Δ₁ + Δ₂))) * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n)) := by ring
  have hgain_eq : gain = u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal -
      u * a * d.swap.reserve - t ^ 2 * d.y * Δ₁ + (2*t-t^2)*((j:ℝ)-1)*d.y*d.core := rfl
  have hrhs_exp : b * ((3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + (2 - d.x) * (1 - d.y)) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) =
      b * (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + b * (2 - d.x) * (1 - d.y) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi) + 2 * a * d.pi := by ring
  dsimp only [Δ] at h24' hsav_sum
  linarith only [h24', hsav_sum, hcommon, hdelta_err, hΔ₁_err, hΔ₂_good, haP, hbD, hm_rel, hcomb, hgain_eq, hrhs_exp]

end VizingData
end Vizing
