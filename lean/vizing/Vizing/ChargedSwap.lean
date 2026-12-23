module

public import Vizing.Round6Core

@[expose] public section
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem charged_swap
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG R : Finset V} (hPG : IsPacking G PG) (hR : IsPacking G R)
    {j : ℕ} (hj : 2 ≤ j) {J r : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hslo : (j : ℝ) - 1 ≤ 2 * ((r ^ 2 - 1) / ((j : ℝ) - 1)))
    (hshi : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2 * ((j : ℝ) - 1))
    (hy_half : (rho H : ℝ) / (gamma H : ℝ) ≤ 1 / 2)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - (rho H : ℝ) / (gamma H : ℝ)) -
      J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - (rho H : ℝ) / (gamma H : ℝ)) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let χ := (s + ((j : ℝ) - 1)) / 3
    let h : ℝ := min 1 χ
    let N : ℝ := (j : ℝ) + 1 - y - J
    let a : ℝ := ((j : ℝ) - 1) * (1 - y) + B
    let b : ℝ := N - B
    let WG := Finset.univ \ closedNbhdSet G PG
    let ZR := R ∩ WG
    a * (ZR.card : ℝ) + χ * (1 - 2 * y) * ((R ∩ (closedNbhdSet G PG \ PG)).card : ℝ) ≤
      (((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (PG.card : ℝ)) +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) -
      h * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n) +
      b * ((PG.card : ℝ) - (R.card : ℝ)) +
      ((j : ℝ) - 1) * ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) := by
  classical
  intro n y s B χ h N a b WG ZR
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := by linarith
  have hjm1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) (by linarith)
  have hh0 : 0 ≤ h := le_min (by norm_num) (by unfold χ; linarith)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hχ : h ≤ χ := min_le_right _ _
  have hh_min : h ≤ min 1 s := le_min hh1 (by dsimp only [χ, s] at *; linarith)
  -- Step 1: General potential inequality (Eq. 5) at packing R, divided by n.
  have hpot := general_potential_ineq hD hn R j hj J hJ hJ_adm
  have hNR : ((sliceG D (closedNbhdSet G R)).card : ℝ) =
      ∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ) := by
    exact_mod_cast card_filter_closedNbhdSet_of_packing D hR
  have hRsum : ((sliceG D R).card : ℝ) = ∑ g ∈ R, ((layerG D g).card : ℝ) := by
    exact_mod_cast card_filter_mem_eq_sum_layerG D R
  have hpot_div :
      ((j : ℝ) - 1) * (∑ g ∈ R, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g / n) +
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
      ((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (R.card : ℝ) := by
    have hell : ∑ g ∈ R, ellG (G := G) (H := H) D g =
        (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) - (R.card : ℝ) * n := by
      simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    have hkay : ∑ g ∈ R, kayG (G := G) (H := H) D g =
        (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) +
        (∑ g ∈ R, ((layerG D g).card : ℝ)) - (R.card : ℝ) * (2 * n - (rho H : ℝ)) := by
      simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]; ring
    have hcomb :
        ((j : ℝ) - 1) * (∑ g ∈ R, ellG (G := G) (H := H) D g) +
        (∑ g ∈ R, kayG (G := G) (H := H) D g) +
        n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
        ((j : ℝ) + 1) * (D.card : ℝ) - J * n * (gamma G : ℝ) -
          (((j : ℝ) + 1) * n - (rho H : ℝ) - J * n) * (R.card : ℝ) := by
      change J * n * ((gamma G : ℝ) - (R.card : ℝ)) +
        (j : ℝ) * ((sliceG D (closedNbhdSet G R)).card : ℝ) +
        ((sliceG D R).card : ℝ) +
        n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) ≤
        ((j : ℝ) + 1) * (D.card : ℝ) at hpot
      rw [hNR, hRsum] at hpot
      rw [hell, hkay]
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hn_pos.le
    rw [add_div, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div, mul_div_cancel_left₀ _ hn_ne] at hdiv
    have hrhs_eq :
        (((j : ℝ) + 1) * (D.card : ℝ) - J * n * (gamma G : ℝ) -
          (((j : ℝ) + 1) * n - (rho H : ℝ) - J * n) * (R.card : ℝ)) / n =
        ((j : ℝ) + 1) * (D.card : ℝ) / n - J * (gamma G : ℝ) - N * (R.card : ℝ) := by
      dsimp only [N, y]
      field_simp [hn_ne]
    rw [hrhs_eq] at hdiv
    exact hdiv
  -- Step 2: Split R into ZR = R ∩ WG and R_occ = R \ WG, and PG into PG_out and PG_occ.
  let R_occ := R \ WG
  let PG_out := PG \ closedNbhdSet G R
  let PG_occ := PG ∩ closedNbhdSet G R
  have hR_part : Disjoint ZR R_occ ∧ ZR ∪ R_occ = R := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro g h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    · ext g; simp only [ZR, R_occ, mem_union, mem_inter, mem_sdiff]; tauto
  have hPG_part : Disjoint PG_out PG_occ ∧ PG_out ∪ PG_occ = PG := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    · ext p; simp only [PG_out, PG_occ, mem_union, mem_sdiff, mem_inter]; tauto
  -- Step 3: On ZR, (j-1)*ell/n + kay/n ≥ (j-1)*(1 - y - τ_g).
  have hZR_lb :
      ((j : ℝ) - 1) * ((1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
      ((j : ℝ) - 1) * (∑ g ∈ ZR, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ ZR, kayG (G := G) (H := H) D g / n) := by
    have h1 : (1 - y) * (ZR.card : ℝ) - ∑ g ∈ ZR, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
        ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n := by
      have h2 : ∑ g ∈ ZR, ((1 - y) - min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
          ∑ g ∈ ZR, ellG (G := G) (H := H) D g / n :=
        Finset.sum_le_sum fun g _ => ellG_ge_sub_tau hD hn g
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (ZR.card : ℝ)] at h2
      exact h2
    have hk_nn : 0 ≤ ∑ g ∈ ZR, kayG (G := G) (H := H) D g / n :=
      Finset.sum_nonneg fun g _ => div_nonneg (kayG_nonneg hD g) hn_pos.le
    nlinarith
  -- Step 4: Bijection between R_occ and PG_occ, and occupied-block lower bound
  have hocc_ex : ∀ g ∈ R_occ, ∃ p ∈ PG_occ, g ∈ closedNbhd G p := by
    intro g hg
    have hgR : g ∈ R := (mem_sdiff.mp hg).1
    have hgNotW : g ∉ WG := (mem_sdiff.mp hg).2
    have hgNPG : g ∈ closedNbhdSet G PG := by
      by_contra hnot
      exact hgNotW (mem_sdiff.mpr ⟨mem_univ g, hnot⟩)
    rcases mem_closedNbhdSet.mp hgNPG with ⟨p, hpPG, hgp⟩
    exact ⟨p, mem_inter.mpr ⟨hpPG, mem_closedNbhdSet.mpr ⟨g, hgR, mem_closedNbhd_comm.mp hgp⟩⟩, hgp⟩
  let f : V → V := fun g => if hg : g ∈ R_occ then (hocc_ex g hg).choose else g
  have hf_mem : ∀ g ∈ R_occ, f g ∈ PG_occ := fun g hg => by
    simp only [f, dite_eq_left hg]; exact (hocc_ex g hg).choose_spec.1
  have hf_nbhd : ∀ g ∈ R_occ, g ∈ closedNbhd G (f g) := fun g hg => by
    simp only [f, dite_eq_left hg]; exact (hocc_ex g hg).choose_spec.2
  have hf_inj : Set.InjOn f R_occ := by
    intro g₁ hg₁ g₂ hg₂ hfeq
    by_contra hne
    have hp1 : f g₁ ∈ closedNbhd G g₁ := mem_closedNbhd_comm.mp (hf_nbhd g₁ hg₁)
    have hp2 : f g₁ ∈ closedNbhd G g₂ := by rw [hfeq]; exact mem_closedNbhd_comm.mp (hf_nbhd g₂ hg₂)
    exact Finset.disjoint_left.mp (hR g₁ (mem_sdiff.mp hg₁).1 g₂ (mem_sdiff.mp hg₂).1 hne) hp1 hp2
  have hf_surj : ∀ p ∈ PG_occ, ∃ g ∈ R_occ, f g = p := by
    intro p hp
    have hpPG : p ∈ PG := (mem_inter.mp hp).1
    rcases mem_closedNbhdSet.mp (mem_inter.mp hp).2 with ⟨g, hgR, hpg⟩
    have hgp : g ∈ closedNbhd G p := mem_closedNbhd_comm.mp hpg
    have hgOcc : g ∈ R_occ := mem_sdiff.mpr ⟨hgR, fun hgW =>
      (mem_sdiff.mp hgW).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, hgp⟩)⟩
    refine ⟨g, hgOcc, ?_⟩
    by_contra hne
    have hp'PG : f g ∈ PG := (mem_inter.mp (hf_mem g hgOcc)).1
    exact Finset.disjoint_left.mp (hPG (f g) hp'PG p hpPG hne) (hf_nbhd g hgOcc) hgp
  -- Pointwise occupied-block inequality for each g ∈ R_occ with p = f g:
  let BG := closedNbhdSet G PG \ PG
  have hocc_pt : ∀ g ∈ R_occ,
      -s * (ellG (G := G) (H := H) D (f g) / n) + h * (kayG (G := G) (H := H) D (f g) / n) +
      (if g ∈ BG then χ * (1 - 2 * y) else 0) ≤
      ((j : ℝ) - 1) * (ellG (G := G) (H := H) D g / n) + kayG (G := G) (H := H) D g / n := by
    intro g hg
    set p := f g
    have hl_g : 0 ≤ ellG (G := G) (H := H) D g / n := div_nonneg (ellG_nonneg hD g) hn_pos.le
    have hk_g : 0 ≤ kayG (G := G) (H := H) D g / n := div_nonneg (kayG_nonneg hD g) hn_pos.le
    have hl_p : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
    have hk_p : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
    by_cases hgp : g = p
    · have hp : p ∈ PG := (mem_inter.mp (hf_mem g hg)).1
      have hnot : g ∉ BG := fun h' => (mem_sdiff.mp h').2 (hgp.symm ▸ hp)
      rw [ite_eq_right hnot, hgp]
      nlinarith
    · -- g ∈ closedNbhd G p \ {p}, so |D_g| + |D_p| ≤ |D ∩ (N[p] × W)|!
      have hsub_disj : Disjoint (D.filter (fun q => q.1 = g)) (D.filter (fun q => q.1 = p)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact hgp ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hsub_union : (D.filter (fun q => q.1 = g)) ∪ (D.filter (fun q => q.1 = p)) ⊆
          sliceG D (closedNbhd G p) := by
        intro q hq
        rcases mem_union.mp hq with h1 | h2
        · refine mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_⟩
          rw [(mem_filter.mp h1).2]; exact hf_nbhd g hg
        · refine mem_filter.mpr ⟨(mem_filter.mp h2).1, ?_⟩
          rw [(mem_filter.mp h2).2]; exact self_mem_closedNbhd G p
      have hcard_le : (layerG D g).card + (layerG D p).card ≤ (sliceG D (closedNbhd G p)).card := by
        have hg_eq : (layerG D g).card = (D.filter (fun q => q.1 = g)).card := by
          rw [card_layerG, sliceG]; congr 1; ext q; simp
        have hp_eq : (layerG D p).card = (D.filter (fun q => q.1 = p)).card := by
          rw [card_layerG, sliceG]; congr 1; ext q; simp
        rw [hg_eq, hp_eq, ← Finset.card_union_of_disjoint hsub_disj]
        exact Finset.card_le_card hsub_union
      have hreal_le : ((layerG D g).card : ℝ) + ((layerG D p).card : ℝ) ≤
          ((sliceG D (closedNbhd G p)).card : ℝ) := by exact_mod_cast hcard_le
      have hbg : g ∈ BG := by
        have hp : p ∈ PG := (mem_inter.mp (hf_mem g hg)).1
        exact mem_sdiff.mpr ⟨mem_closedNbhdSet.mpr ⟨p, hp, hf_nbhd g hg⟩, fun hg' =>
          Finset.disjoint_left.mp (hPG g hg' p hp hgp) (self_mem_closedNbhd G g) (hf_nbhd g hg)⟩
      rw [ite_eq_left hbg]
      have hother : ((layerG D g).card : ℝ) + ((layerG D p).card : ℝ) ≤
          ((sliceG D (closedNbhd G g)).card : ℝ) := by
        have hsub : (D.filter (fun q => q.1 = g)) ∪ (D.filter (fun q => q.1 = p)) ⊆
            sliceG D (closedNbhd G g) := by
          intro q hq
          rcases mem_union.mp hq with h1 | h2
          · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.symm ▸ self_mem_closedNbhd G g⟩
          · refine mem_filter.mpr ⟨(mem_filter.mp h2).1, ?_⟩
            rw [(mem_filter.mp h2).2]; exact mem_closedNbhd_comm.mp (hf_nbhd g hg)
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hsub_disj] at hh
        simp only [card_layerG, sliceG, mem_singleton] at *
        exact_mod_cast hh
      have both (u : V) (hu : ((layerG D g).card : ℝ) + ((layerG D p).card : ℝ) ≤
          ((sliceG D (closedNbhd G u)).card : ℝ)) :
          1 - 2 * y + kayG (G := G) (H := H) D p / n ≤
          ellG (G := G) (H := H) D g / n + ellG (G := G) (H := H) D p / n +
          ellG (G := G) (H := H) D u / n := by
        have hk := kayG_nonneg hD g
        unfold ellG kayG at *
        dsimp only [y]
        field_simp [hn_pos]
        dsimp only [n] at *
        linarith
      have hl : 0 ≤ s - χ := by dsimp only [χ, s]; linarith
      have hr' : 0 ≤ 2 * χ - s := by dsimp only [χ, s]; linarith
      have idχ : 3 * χ - s = (j : ℝ) - 1 := by unfold χ; ring
      have hpay := add_le_add (mul_le_mul_of_nonneg_left (both p hreal_le) hl)
        (mul_le_mul_of_nonneg_left (both g hother) hr')
      rw [← idχ]
      linarith only [hpay, hk_g, mul_le_mul_of_nonneg_right hχ hk_p]
  -- Sum hocc_pt over R_occ and reindex by f : R_occ ≃ PG_occ
  have hocc_sum :
      -s * (∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n) +
      h * (∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n) +
      χ * (1 - 2 * y) * ((R ∩ BG).card : ℝ) ≤
      ((j : ℝ) - 1) * (∑ g ∈ R_occ, ellG (G := G) (H := H) D g / n) +
      (∑ g ∈ R_occ, kayG (G := G) (H := H) D g / n) := by
    have hsum := Finset.sum_le_sum fun g hg => hocc_pt g hg
    have hb : R_occ.filter (fun g => g ∈ BG) = R ∩ BG := by
      ext g
      simp only [R_occ, WG, BG, mem_filter, mem_sdiff, mem_inter, mem_univ]
      tauto
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hb, Finset.sum_const, nsmul_eq_mul,
        mul_comm ((R ∩ BG).card : ℝ), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum
    have hbij1 : ∑ g ∈ R_occ, ellG (G := G) (H := H) D (f g) / n =
        ∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n :=
      Finset.sum_nbij f hf_mem hf_inj (fun p hp => by obtain ⟨g, hg, hfg⟩ := hf_surj p hp; exact ⟨g, hg, hfg⟩)
        (fun _ _ => rfl)
    have hbij2 : ∑ g ∈ R_occ, kayG (G := G) (H := H) D (f g) / n =
        ∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n :=
      Finset.sum_nbij f hf_mem hf_inj (fun p hp => by obtain ⟨g, hg, hfg⟩ := hf_surj p hp; exact ⟨g, hg, hfg⟩)
        (fun _ _ => rfl)
    rw [hbij1, hbij2] at hsum
    exact hsum
  -- Step 5: Unoccupied blocks PG_out pay phi_tangent_all
  have hPGout_sub : PG_out ⊆ Finset.univ \ closedNbhdSet G R :=
    Finset.sdiff_subset_sdiff (subset_univ PG) (subset_refl _)
  have hphi_lb :
      B * (PG_out.card : ℝ) - s * (∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n) +
      h * (∑ p ∈ PG_out, kayG (G := G) (H := H) D p / n) ≤
      ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) := by
    have h1 : ∑ p ∈ PG_out, phi J j (((layerG D p).card : ℝ) / n) ≤
        ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J j (((layerG D g).card : ℝ) / n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPGout_sub fun g _ _ =>
        phi_nonneg hJ hj (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h2 : ∑ p ∈ PG_out,
        (B - s * (ellG (G := G) (H := H) D p / n) + h * (kayG (G := G) (H := H) D p / n)) ≤
        ∑ p ∈ PG_out, phi J j (((layerG D p).card : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro p _
      have hl : 0 ≤ ellG (G := G) (H := H) D p / n := div_nonneg (ellG_nonneg hD p) hn_pos.le
      have hk : 0 ≤ kayG (G := G) (H := H) D p / n := div_nonneg (kayG_nonneg hD p) hn_pos.le
      have ht_eq : ((layerG D p).card : ℝ) / n =
          1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        unfold ellG kayG; dsimp only [y]
        field_simp [hn_ne]; ring
      have ht_nn : 0 ≤ 1 - y + kayG (G := G) (H := H) D p / n - ellG (G := G) (H := H) D p / n := by
        rw [← ht_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have htan := phi_tangent_all hj hJ hr hy0 hy1 hB_le hl hk ht_nn
      rw [← ht_eq] at htan
      have hhk : h * (kayG (G := G) (H := H) D p / n) ≤ min 1 s * (kayG (G := G) (H := H) D p / n) :=
        mul_le_mul_of_nonneg_right hh_min hk
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm (PG_out.card : ℝ), ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  -- Step 6: Reassemble R = ZR ∪ R_occ and PG = PG_out ∪ PG_occ
  have hsum_R_ell : ∑ g ∈ R, ellG (G := G) (H := H) D g / n =
      (∑ g ∈ ZR, ellG (G := G) (H := H) D g / n) + (∑ g ∈ R_occ, ellG (G := G) (H := H) D g / n) := by
    rw [← hR_part.2, Finset.sum_union hR_part.1]
  have hsum_R_kay : ∑ g ∈ R, kayG (G := G) (H := H) D g / n =
      (∑ g ∈ ZR, kayG (G := G) (H := H) D g / n) + (∑ g ∈ R_occ, kayG (G := G) (H := H) D g / n) := by
    rw [← hR_part.2, Finset.sum_union hR_part.1]
  have hsum_PG_ell : ∑ p ∈ PG, ellG (G := G) (H := H) D p / n =
      (∑ p ∈ PG_out, ellG (G := G) (H := H) D p / n) + (∑ p ∈ PG_occ, ellG (G := G) (H := H) D p / n) := by
    rw [← hPG_part.2, Finset.sum_union hPG_part.1]
  have hsum_PG_kay : ∑ p ∈ PG, kayG (G := G) (H := H) D p / n =
      (∑ p ∈ PG_out, kayG (G := G) (H := H) D p / n) + (∑ p ∈ PG_occ, kayG (G := G) (H := H) D p / n) := by
    rw [← hPG_part.2, Finset.sum_union hPG_part.1]
  have hcard_eq : (PG_out.card : ℝ) = (PG.card : ℝ) - (R.card : ℝ) + (ZR.card : ℝ) := by
    have hnat := card_packing_outside_nbhd hPG hR
    have hreal : (PG_out.card : ℝ) + (R.card : ℝ) = (PG.card : ℝ) + (ZR.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsum_R_ell, hsum_R_kay] at hpot_div
  rw [hcard_eq] at hphi_lb
  rw [hsum_PG_ell, hsum_PG_kay]
  dsimp only [a, b, BG] at *
  linarith


end Vizing.Round9
