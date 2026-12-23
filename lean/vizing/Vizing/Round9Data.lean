module

public import Vizing.Main

@[expose] public section

namespace Vizing
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]


namespace VizingData
variable (d : VizingData G H (3503/5000))

/-- Unused slack in the two-sided white packing bound. -/
noncomputable def slack := (3503 / 5000 : ℝ) - 1 + d.pi - d.Q0 - d.eG - d.eH

lemma slack_nn : 0 ≤ d.slack := by
  unfold slack
  linarith [d.eH_add_eG_le, d.hcAct_le]

lemma P_ge_white9 :
    2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi ≤
    2 * d.x * d.ZVal + d.y * d.zVal + d.Eval - (3 - 3 * (3503 / 5000 : ℝ) - d.pi) - 3 * d.slack := by
  dsimp only [slack, Eval, eG, eH] at *
  linarith

lemma T_ge_white9 :
    3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi ≤
    3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (3503 / 5000 : ℝ) - d.pi) := by
  have h13 := d.eH_add_eG_le
  have hc := d.hcAct_le
  dsimp only [Eval, eG, eH] at *
  linarith

/-- Row `first` (Eq. 15): `0 ≤ T + pi + L`. -/
lemma row_first_sound9 :
    0 ≤ (3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (3503 / 5000 : ℝ) - d.pi)) +
      d.pi + d.LVal := by
  have hPG_half : 2 * d.PG.card ≤ gamma G := by
    rw [d.hPG_card]
    have h1 : (rho G : ℝ) / (gamma G : ℝ) ≤ 1 / 2 := d.hx_half
    have h2 : (2 : ℝ) * (rho G : ℝ) ≤ (gamma G : ℝ) := by
      have := (div_le_iff₀ d.hm_pos).mp h1; dsimp only [m] at this; linarith
    exact_mod_cast h2
  have h15 := first_white_cover_eq15 d.hD d.hPG hPG_half d.hPH
  -- Show `|D| - |PH| * gamma G - |D ∩ (V × WH)| = ∑_{h ∈ PH} ellH D h`
  have hL_eq : (d.D.card : ℝ) - (d.PH.card : ℝ) * (gamma G : ℝ) -
      ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) =
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h := by
    have hpart : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH))
          (d.D.filter (fun p => p.2 ∈ d.WH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hbi : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card =
        ∑ h ∈ d.PH, (sliceH d.D (closedNbhd H h)).card := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h => sliceH d.D (closedNbhd H h)) := by
        intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp (d.hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← Finset.card_biUnion hd]
      congr 1; ext p; simp only [sliceH, mem_filter, mem_biUnion, mem_closedNbhdSet]
      constructor
      · rintro ⟨hpD, h, hh, hph⟩; exact ⟨h, hh, hpD, hph⟩
      · rintro ⟨h, hh, hpD, hph⟩; exact ⟨hpD, h, hh, hph⟩
    have hnat : (∑ h ∈ d.PH, (sliceH d.D (closedNbhd H h)).card) +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by rw [← hbi, hpart]
    have hreal : (∑ h ∈ d.PH, ((sliceH d.D (closedNbhd H h)).card : ℝ)) +
        ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hnat
    simp only [ellH, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right h15 d.hmn_pos.le
  have hL_eq' : (d.D.card : ℝ) - (d.PH.card : ℝ) * (gamma G : ℝ) -
      ((d.D.filter (fun p => p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) =
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h := hL_eq
  rw [hL_eq'] at hdiv
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  have h2pi : 2 * ((gamma G : ℝ) - (d.PG.card : ℝ)) * ((gamma H : ℝ) - (d.PH.card : ℝ)) / (d.m * d.n) =
      2 * d.pi := by
    change 2 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ)) / (d.m * d.n) = 2 * d.pi
    rw [hPGc, hPHc]; dsimp only [pi]; field_simp [hm_ne, hn_ne]
  have hrhs : (3 * ((d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) +
      ((d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card : ℝ) +
      4 * ((d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) +
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h) / (d.m * d.n) =
      3 * d.W0 + d.w0 + 4 * d.Q0 + d.LVal := by
    have hc1 : (d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card := by congr 1
    have hc2 : (d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card := by congr 1
    have hc3 : (d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card := by congr 1
    rw [hc1, hc2, hc3]; dsimp only [W0, w0, Q0, LVal]; field_simp [hm_ne, hn_ne]
  rw [h2pi, hrhs] at hdiv
  linarith [d.T_ge_white9]

/-- Row `cap`: `0 ≤ x - z`. -/
lemma row_cap_sound9 : 0 ≤ d.x - d.zVal := by
  have hyz := d.y_mul_z_eq
  have hle : ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ) ≤ (d.PH.card : ℝ) * (rho G : ℝ) := by
    calc ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)
        ≤ ∑ _h ∈ d.PH, (rho G : ℝ) := by
          apply Finset.sum_le_sum; intro h hh
          have h1 : (d.R h ∩ d.WG).card ≤ (d.R h).card := Finset.card_le_card inter_subset_left
          have h2 : (d.R h).card ≤ rho G := card_le_rhoSet (subset_univ _) (d.hR_pack h hh)
          exact_mod_cast le_trans h1 h2
      _ = (d.PH.card : ℝ) * (rho G : ℝ) := by simp
  have hdiv := div_le_div_of_nonneg_right hle d.hmn_pos.le
  rw [← hyz] at hdiv
  have hxy : (d.PH.card : ℝ) * (rho G : ℝ) / (d.m * d.n) = d.y * d.x := by
    rw [d.hPH_card]; dsimp only [x, y]; field_simp [d.hm_pos.ne', d.hn_pos.ne']
  rw [hxy] at hdiv
  nlinarith [d.hy_pos]

/-- Row `D` (Eq. 6): `0 ≤ (509/5000 + y - x) - l - k`. -/
lemma row_D_sound9 : 0 ≤ (509 / 5000 : ℝ) + d.y - d.x - d.lVal - d.kVal := by
  have hpot := packing_potential_A2 d.hD d.hn d.hPG
  have hA_pos : 0 < 2 - d.y := by linarith [d.hy_le1]
  have hphi_nn : 0 ≤ d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g) :=
    mul_nonneg d.hn_pos.le (Finset.sum_nonneg fun g _ =>
      phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le))
  have hdiv := div_le_div_of_nonneg_right hpot d.hmn_pos.le
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hrhs : (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) /
      (d.m * d.n) = 3 * d.cAct - 2 + d.y - d.x := by
    rw [hPGc]; dsimp only [cAct, y]; field_simp [hm_ne, hn_ne]
  have hlhs : ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) =
      d.lVal + d.kVal + (d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) := by
    dsimp only [lVal, kVal]; ring
  change ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) ≤
    (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) / (d.m * d.n) at hdiv
  rw [hlhs, hrhs] at hdiv
  have hphi_div : 0 ≤ (d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) :=
    div_nonneg hphi_nn d.hmn_pos.le
  linarith [d.hcAct_le]

/-- Admissibility of `J_U = 3 - 2 * (3503/5000 - x) / (1 - x)` with `j = 3`. -/
lemma JU_pos9 : 0 < 3 - 2 * ((3503 / 5000 : ℝ) - d.x) / (1 - d.x) := by
  have h1x : 0 < 1 - d.x := by linarith [d.x_le_half]
  rw [sub_pos, div_lt_iff₀ h1x]
  linarith [d.x_le_half]

lemma JU_adm9 (C : Finset W) :
    (3 - 2 * ((3503 / 5000 : ℝ) - d.x) / (1 - d.x)) * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  have htp := two_packing_dom_bound d.hD d.hPG
  have hPG_le : d.PG.card ≤ gamma G := packing_le_gammaSet (subset_univ _) d.hPG
  have htp_r : 2 * (d.PG.card : ℝ) * d.n + (d.m - (d.PG.card : ℝ)) * (rho2 H : ℝ) ≤ 2 * (d.D.card : ℝ) := by
    have hnat : 2 * d.PG.card * gamma H + (gamma G - d.PG.card) * rho2 H ≤ 2 * d.D.card := htp
    have hcast : (2 : ℝ) * (d.PG.card : ℝ) * (gamma H : ℝ) + ((gamma G - d.PG.card : ℕ) : ℝ) * (rho2 H : ℝ) ≤
        2 * (d.D.card : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hPG_le] at hcast; exact hcast
  have h1x : 0 < 1 - d.x := by linarith [d.x_le_half]
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hrho2_le : (rho2 H : ℝ) / d.n ≤ 2 * ((3503 / 5000 : ℝ) - d.x) / (1 - d.x) := by
    rw [div_le_div_iff₀ d.hn_pos h1x]
    have hdiv := div_le_div_of_nonneg_right htp_r d.hmn_pos.le
    rw [hPGc] at hdiv
    have h1 : (2 * (d.m * d.x) * d.n + (d.m - d.m * d.x) * (rho2 H : ℝ)) / (d.m * d.n) =
        2 * d.x + (1 - d.x) * ((rho2 H : ℝ) / d.n) := by field_simp [hm_ne, hn_ne]
    have h2 : 2 * (d.D.card : ℝ) / (d.m * d.n) = 2 * d.cAct := by dsimp only [cAct]; ring
    rw [h1, h2] at hdiv
    have h3 : (1 - d.x) * ((rho2 H : ℝ) / d.n) ≤ 2 * ((3503 / 5000 : ℝ) - d.x) := by linarith [d.hcAct_le]
    have h4 := mul_le_mul_of_nonneg_right h3 d.hn_pos.le
    have h5 : (1 - d.x) * ((rho2 H : ℝ) / d.n) * d.n = (rho2 H : ℝ) * (1 - d.x) := by
      field_simp [hn_ne]
    linarith
  have hadm := admissible_J2 d.hn C
  have hmul : (3 - 2 * ((3503 / 5000 : ℝ) - d.x) / (1 - d.x)) * d.n ≤ (3 - (rho2 H : ℝ) / d.n) * d.n :=
    mul_le_mul_of_nonneg_right (by linarith) d.hn_pos.le
  dsimp only [n] at hmul; linarith

/-- Admissibility of `J_3 = 3 - 2*(x + 509/5000)/(2 - x) - 3*y/2` with `j = 3`. -/
lemma J3_pos9 : 0 < 3 - 2 * (d.x + 509 / 5000) / (2 - d.x) - 3 * d.y / 2 := by
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hfrac : 2 * (d.x + 509 / 5000) / (2 - d.x) ≤ 81 / 100 := by
    rw [div_le_iff₀ h2x]; linarith [d.x_le_half]
  linarith [d.y_le_half]

lemma J3_le_3A_half9 : 2 * (3 - 2 * (d.x + 509 / 5000) / (2 - d.x) - 3 * d.y / 2) ≤ 3 * (2 - d.y) := by
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hpos : 0 ≤ 2 * (d.x + 509 / 5000) / (2 - d.x) := div_nonneg (by linarith [d.hx_pos]) h2x.le
  linarith

lemma J3_adm9 (C : Finset W) :
    (3 - 2 * (d.x + 509 / 5000) / (2 - d.x) - 3 * d.y / 2) * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  have hsr := small_ratio_two_packing_bound d.hD d.hm
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hdiv := div_le_div_of_nonneg_right hsr d.hmn_pos.le
  have hlhs : (4 * (2 * d.m - (rho G : ℝ)) * d.n + (2 * d.m - (rho G : ℝ)) * (rho2 H : ℝ)) / (d.m * d.n) =
      4 * (2 - d.x) + (2 - d.x) * ((rho2 H : ℝ) / d.n) := by
    dsimp only [x]; field_simp [hm_ne, hn_ne]
  have hrhs : 12 * (d.D.card : ℝ) / (d.m * d.n) = 12 * d.cAct := by dsimp only [cAct]; ring
  change (4 * (2 * d.m - (rho G : ℝ)) * d.n + (2 * d.m - (rho G : ℝ)) * (rho2 H : ℝ)) / (d.m * d.n) ≤
    12 * (d.D.card : ℝ) / (d.m * d.n) at hdiv
  rw [hlhs, hrhs] at hdiv
  have hrho2_le : (rho2 H : ℝ) / (2 * d.n) ≤ 2 * (d.x + 509 / 5000) / (2 - d.x) := by
    have h1 : (2 - d.x) * ((rho2 H : ℝ) / d.n) ≤ 4 * (d.x + 509 / 5000) := by linarith [d.hcAct_le]
    rw [show (rho2 H : ℝ) / (2 * d.n) = ((rho2 H : ℝ) / d.n) / 2 by ring,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2x]
    linarith
  have hadm := admissible_J3 d.hn C
  have hy_eq : 3 * (rho H : ℝ) / (2 * d.n) = 3 * d.y / 2 := by dsimp only [y]; ring
  have hmul : (3 - 2 * (d.x + 509 / 5000) / (2 - d.x) - 3 * d.y / 2) * d.n ≤
      (3 - (rho2 H : ℝ) / (2 * d.n) - 3 * (rho H : ℝ) / (2 * d.n)) * d.n := by
    rw [hy_eq]; exact mul_le_mul_of_nonneg_right (by linarith) d.hn_pos.le
  dsimp only [n] at hmul; linarith

/-- Row `thin` (Eq. 16 at `q = 1/4`). -/
lemma row_thin_sound9 :
    let J3 : ℝ := 3 - 2 * (d.x + 509 / 5000) / (2 - d.x) - 3 * d.y / 2
    let A : ℝ := 2 - d.y
    let T : ℝ := 3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (3503 / 5000 : ℝ) - d.pi)
    let b0 : ℝ := d.x * d.y + 2 * d.lVal - d.kVal
    let a0 : ℝ := (3503 / 1250 : ℝ) - J3 - (4 - d.y - J3) * d.x - 2 * d.lVal - d.kVal
    0 ≤ ((21 / 8 : ℝ) * A - J3) * T + (5 / 2 : ℝ) * d.wVal +
      (1 - d.y) * ((21 / 4 : ℝ) * b0 + 4 * (a0 - (1 / 6 : ℝ) * d.wVal)) := by
  intro J3 A T b0 a0
  have h16 := j3_thinning_eq16 d.hD d.hn d.hPG d.hPH d.J3_pos9 d.J3_le_3A_half9 d.J3_adm9
  have hdiv := div_le_div_of_nonneg_right h16 (mul_pos d.hmn_pos d.hn_pos).le
  rw [zero_div] at hdiv
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  -- Exact identity: |D ∩ (BG × W)| / (m * n) = x * y + 2 * l - k = b0
  have hb0_eq : ((sliceG d.D d.BG).card : ℝ) / (d.m * d.n) = b0 := by
    have hsplit : (sliceG d.D (closedNbhdSet G d.PG)).card =
        (sliceG d.D d.PG).card + (sliceG d.D d.BG).card := by
      have hd : Disjoint (sliceG d.D d.PG) (sliceG d.D d.BG) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [sliceG, BG, mem_union, mem_filter, mem_sdiff]
      constructor
      · intro ⟨hpD, hpN⟩
        by_cases hpP : p.1 ∈ d.PG
        · exact Or.inl ⟨hpD, hpP⟩
        · exact Or.inr ⟨hpD, hpN, hpP⟩
      · rintro (⟨hpD, hpP⟩ | ⟨hpD, hpN, _⟩)
        · exact ⟨hpD, subset_closedNbhdSet G d.PG hpP⟩
        · exact ⟨hpD, hpN⟩
    have hNR : ((sliceG d.D (closedNbhdSet G d.PG)).card : ℝ) =
        ∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ) := by
      exact_mod_cast card_filter_closedNbhdSet_of_packing d.D d.hPG
    have hPR : ((sliceG d.D d.PG).card : ℝ) = ∑ p ∈ d.PG, ((layerG d.D p).card : ℝ) := by
      exact_mod_cast card_filter_mem_eq_sum_layerG d.D d.PG
    have hell : ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p =
        (∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ)) - (d.PG.card : ℝ) * d.n := by
      simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    have hkay : ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p =
        (∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ)) +
        (∑ p ∈ d.PG, ((layerG d.D p).card : ℝ)) - (d.PG.card : ℝ) * (2 * d.n - (rho H : ℝ)) := by
      simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]; ring
    have hBG_r : ((sliceG d.D d.BG).card : ℝ) =
        (d.PG.card : ℝ) * (rho H : ℝ) +
        2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) -
        (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p) := by
      have hsp_r : ((sliceG d.D (closedNbhdSet G d.PG)).card : ℝ) =
          ((sliceG d.D d.PG).card : ℝ) + ((sliceG d.D d.BG).card : ℝ) := by exact_mod_cast hsplit
      linarith
    rw [hBG_r, hPGc]; dsimp only [b0, lVal, kVal, y]; field_simp [hm_ne, hn_ne]
  -- Relate `wSum / (m * n)` to `d.wVal`
  have hw_eq : (∑ g ∈ d.WG, ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
      min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)) / (d.m * d.n) = d.wVal := by
    dsimp only [wVal, sG, tauG, tG]
    have hpt : ∀ g ∈ d.WG, ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) / d.n *
        min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y) =
        (((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
          min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)) / d.n := fun g _ => by ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, div_div, mul_comm d.n d.m]
  -- Relate `a0_raw / (m * n) ≤ a0`
  have ha0_le : (4 * (d.D.card : ℝ) - J3 * d.m * d.n - (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.PG.card : ℝ) -
      2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)) /
      (d.m * d.n) ≤ a0 := by
    rw [hPGc]
    have heq : (4 * (d.D.card : ℝ) - J3 * d.m * d.n - (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.m * d.x) -
        2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)) /
        (d.m * d.n) =
        4 * d.cAct - J3 - (4 - d.y - J3) * d.x - 2 * d.lVal - d.kVal := by
      dsimp only [cAct, y, lVal, kVal]; field_simp [hm_ne, hn_ne]
    rw [heq]; dsimp only [a0]; linarith [d.hcAct_le]
  have hD3_pos : 0 < (21 / 8 : ℝ) * A - J3 := by dsimp only [A, J3]; linarith [d.J3_le_3A_half9, d.hy_le1]
  have hT_ge : 3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi ≤ T := d.T_ge_white9
  -- Rewrite normalized hdiv cleanly
  set wSum : ℝ := ∑ g ∈ d.WG,
    ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
    min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)
  set a0_raw : ℝ := 4 * (d.D.card : ℝ) - J3 * d.m * d.n -
    (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.PG.card : ℝ) -
    2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)
  have hnorm :
      (((21 / 8 : ℝ) * A - J3) * d.n *
        (3 * ((d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card : ℝ) +
         ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card : ℝ) +
         4 * ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card : ℝ) -
         3 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ))) +
        (5 / 2 : ℝ) * d.n * wSum +
        (d.n - (d.PH.card : ℝ)) * ((21 / 4 : ℝ) * ((sliceG d.D d.BG).card : ℝ) +
          4 * (a0_raw - (1 / 6 : ℝ) * wSum))) / (d.m * d.n * d.n) =
      ((21 / 8 : ℝ) * A - J3) * (3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi) +
      (5 / 2 : ℝ) * (wSum / (d.m * d.n)) +
      (1 - d.y) * ((21 / 4 : ℝ) * (((sliceG d.D d.BG).card : ℝ) / (d.m * d.n)) +
        4 * (a0_raw / (d.m * d.n) - (1 / 6 : ℝ) * (wSum / (d.m * d.n)))) := by
    rw [hPGc, hPHc]; dsimp only [W0, w0, Q0, pi]; field_simp [hm_ne, hn_ne]
  change 0 ≤ (((21 / 8 : ℝ) * A - J3) * d.n *
        (3 * ((d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card : ℝ) +
         ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card : ℝ) +
         4 * ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card : ℝ) -
         3 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ))) +
        (5 / 2 : ℝ) * d.n * wSum +
        (d.n - (d.PH.card : ℝ)) * ((21 / 4 : ℝ) * ((sliceG d.D d.BG).card : ℝ) +
          4 * (a0_raw - (1 / 6 : ℝ) * wSum))) / (d.m * d.n * d.n) at hdiv
  rw [hnorm, hb0_eq, hw_eq] at hdiv
  have h1y_nn : 0 ≤ 1 - d.y := by linarith [d.hy_le1]
  nlinarith

/-- Row `tang` (Eq. 18): `0 ≤ A * (lam * A * z + al * (D - l - k) - v) - bt * w`. -/
lemma row_tang_sound9 {u bt : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hbt : 0 ≤ bt)
    (hal_ge : bt ≤ (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))) :
    let A : ℝ := 2 - d.y
    let D : ℝ := (509 / 5000 : ℝ) + d.y - d.x
    let lam : ℝ := u * (1 + bt * u ^ 2) / (2 - u)
    let al : ℝ := (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))
    0 ≤ A * (lam * A * d.zVal + al * (D - d.lVal - d.kVal) - d.vVal) - bt * d.wVal := by
  intro A D lam al
  have hpt : ∀ g ∈ d.WG,
      0 ≤ A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
        bt * d.sG g * d.tauG g := by
    intro g hg
    have ht0 : 0 ≤ d.tG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hs0 : 0 ≤ d.sG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hst : d.sG g ≤ d.tG g := by
      dsimp only [sG, tG]; apply div_le_div_of_nonneg_right _ d.hn_pos.le
      have hnat : (d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card ≤ (layerG d.D g).card := by
        rw [card_layerG, sliceG]
        exact Finset.card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, mem_singleton.mpr (mem_filter.mp hp).2.1⟩
      exact_mod_cast hnat
    have hr0 : 0 ≤ d.rG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hry : d.rG g ≤ d.y := by
      dsimp only [rG, y]; apply div_le_div_of_nonneg_right _ d.hn_pos.le
      rw [← d.hPH_card]; exact_mod_cast Finset.card_le_card (filter_subset _ _)
    exact tangent_eq18_pointwise hu0 hu1 hbt d.hy_pos d.hy_le1 ht0 hs0 hst hr0 hry hal_ge
  have hsum := div_le_div_of_nonneg_right (Finset.sum_nonneg hpt) d.hm_pos.le
  rw [zero_div] at hsum
  -- Sum of phi A 2 (tG g) / m ≤ D - l - k (from packing_potential_A2)
  have hphi_le : (∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m ≤ D - d.lVal - d.kVal := by
    have hpot := packing_potential_A2 d.hD d.hn d.hPG
    have hdiv := div_le_div_of_nonneg_right hpot d.hmn_pos.le
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
    have hlhs : ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
        d.n * ∑ g ∈ d.WG, phi A 2 (d.tG g)) / (d.m * d.n) =
        d.lVal + d.kVal + (∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m := by
      dsimp only [lVal, kVal]; field_simp [hm_ne, hn_ne]
    have hrhs : (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) /
        (d.m * d.n) = 3 * d.cAct - 2 + d.y - d.x := by
      rw [hPGc]; dsimp only [cAct, y]; field_simp [hm_ne, hn_ne]
    change ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
        d.n * ∑ g ∈ d.WG, phi A 2 (d.tG g)) / (d.m * d.n) ≤
      (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) / (d.m * d.n) at hdiv
    rw [hlhs, hrhs] at hdiv
    dsimp only [D]; linarith [d.hcAct_le]
  -- Simplify hsum
  have hsum_eq :
      (∑ g ∈ d.WG, (A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
        bt * d.sG g * d.tauG g)) / d.m =
      A * (lam * A * d.zVal + al * ((∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m) - d.vVal) - bt * d.wVal := by
    have hpt_rw : ∀ g ∈ d.WG,
        A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
          bt * d.sG g * d.tauG g =
        (A * lam * A) * (d.rG g / d.y) + (A * al) * phi A 2 (d.tG g) -
          A * (d.rG g * d.tauG g / d.y) - bt * (d.sG g * d.tauG g) := fun g _ => by ring
    rw [Finset.sum_congr rfl hpt_rw, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
    dsimp only [zVal, vVal, wVal]
    field_simp [d.hm_pos.ne', d.hy_pos.ne']
  rw [hsum_eq] at hsum
  have hA_pos : 0 < A := by dsimp only [A]; linarith [d.hy_le1]
  have hal_nn : 0 ≤ al := le_trans hbt hal_ge
  have hmul := mul_le_mul_of_nonneg_left hphi_le (mul_nonneg hA_pos.le hal_nn)
  linarith


end VizingData
end Vizing
