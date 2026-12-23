module

public import Vizing.MixedCover
public import Vizing.ChargedSwap

@[expose] public section
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem discounted_cover
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hm : 0 < gamma G) (hn : 0 < gamma H)
    {PG : Finset V} (hPG : IsPacking G PG) (hPG_card : PG.card = rho G)
    {PH : Finset W} (_hPH : IsPacking H PH) (hPH_card : PH.card = rho H)
    {j : ℕ} (hj : 2 ≤ j) {J r : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hslo : (j : ℝ) - 1 ≤ 2 * ((r ^ 2 - 1) / ((j : ℝ) - 1)))
    (hshi : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2 * ((j : ℝ) - 1))
    (hy_half : (rho H : ℝ) / (gamma H : ℝ) ≤ 1 / 2)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - (rho H : ℝ) / (gamma H : ℝ)) -
      J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - (rho H : ℝ) / (gamma H : ℝ))
    (ha_nn : 0 ≤ ((j : ℝ) - 1) * (1 - (rho H : ℝ) / (gamma H : ℝ)) +
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - (rho H : ℝ) / (gamma H : ℝ)) -
        J * ((r - 1) / ((j : ℝ) - 1)) ^ 2))
    (hb_nn : 0 ≤ ((j : ℝ) + 1 - (rho H : ℝ) / (gamma H : ℝ) - J) -
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - (rho H : ℝ) / (gamma H : ℝ)) -
        J * ((r - 1) / ((j : ℝ) - 1)) ^ 2)) :
    let m : ℝ := (gamma G : ℝ)
    let n : ℝ := (gamma H : ℝ)
    let x : ℝ := (rho G : ℝ) / m
    let y : ℝ := (rho H : ℝ) / n
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let hh : ℝ := min 1 ((s + ((j : ℝ) - 1)) / 3)
    let N : ℝ := (j : ℝ) + 1 - y - J
    let a : ℝ := ((j : ℝ) - 1) * (1 - y) + B
    let b : ℝ := N - B
    let m0 : ℝ := (((j : ℝ) + 1) * (D.card : ℝ) / n - J * m - N * (PG.card : ℝ) +
      s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) -
      hh * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n)) / m
    let Jcal : ℝ := 2 * a * (1 - x) + b * (2 - x) - m0
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let BH := closedNbhdSet H PH \ PH
    let WH := Finset.univ \ closedNbhdSet H PH
    let tH (h : W) : ℝ := ((layerH D h).card : ℝ) / m
    let qH (h : W) : ℝ := ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ) / m
    let sH (h : W) : ℝ := ((D.filter (fun p => p.1 ∉ PG ∧ p.2 = h)).card : ℝ) / m
    let τ (g : V) := min (((layerG D g).card : ℝ) / n) (1 - y)
    let L (h : W) := ∑ g ∈ WG, τ g * ((D.filter (fun p => p.1 = g ∧ p.2 = h)).card : ℝ)
    let pH (h : W) : ℝ := b * tH h + a * qH h + ((j : ℝ) - 1) * L h / m
    let FH (h : W) : ℝ := Jcal - b * tH h - a * (2 * sH h - qH h) + ((j : ℝ) - 1) * L h / m
    let etaH (h : W) : ℝ := if FH h ≤ pH h then 1 else pH h / FH h
    let wVal : ℝ := (∑ g ∈ WG,
      (((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) / n) *
      min (((layerG D g).card : ℝ) / n) (1 - y)) / m
    Jcal * (1 - y) + (∑ h ∈ WH, pH h * etaH h) / n ≤
      2 * b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) +
      b * (((D.filter (fun p => p.2 ∉ PH)).card : ℝ) / (m * n)) +
      a * (2 * (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) / (m * n)) +
        (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) / (m * n)) +
        3 * (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n))) +
      ((j : ℝ) - 1) * wVal := by
  classical
  intro m n x y s B hh N a b m0 Jcal BG WG BH WH tH qH sH τ L pH FH etaH wVal
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hmn_pos : 0 < m * n := mul_pos hm_pos hn_pos
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := by linarith
  have hjm1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hτ (g : V) : 0 ≤ τ g := le_min (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith)
  have hL (h : W) : 0 ≤ L h := sum_nonneg fun g _ => mul_nonneg (hτ g) (Nat.cast_nonneg _)
  have hmass : ∑ g ∈ WG, τ g * ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) =
      m * n * wVal := by
    unfold wVal
    rw [show ∀ z : ℝ, m * n * (z / m) = n * z from fun z => by field_simp [hm_ne], Finset.mul_sum]
    exact sum_congr rfl fun g _ => by unfold τ; field_simp [hn_ne]
  have hp_nn : ∀ h : W, 0 ≤ pH h := fun h =>
    add_nonneg (add_nonneg (mul_nonneg hb_nn (div_nonneg (Nat.cast_nonneg _) hm_pos.le))
      (mul_nonneg ha_nn (div_nonneg (Nat.cast_nonneg _) hm_pos.le)))
      (div_nonneg (mul_nonneg hjm1 (hL h)) hm_pos.le)
  have heta_nn : ∀ h : W, 0 ≤ etaH h := by
    intro h; dsimp only [etaH]; split_ifs with hle
    · norm_num
    · push Not at hle
      exact div_nonneg (hp_nn h) (lt_of_le_of_lt (hp_nn h) hle).le
  have heta_le1 : ∀ h : W, etaH h ≤ 1 := by
    intro h; dsimp only [etaH]; split_ifs with hle
    · norm_num
    · push Not at hle
      exact (div_le_one (lt_of_le_of_lt (hp_nn h) hle)).mpr hle.le
  -- Easy branch: if Jcal < 0, then Jcal*(1-y) ≤ 0 and ∑ pH*etaH/n ≤ ∑ pH/n = b*dH(WH) + a*Q ≤ RHS
  by_cases hJcal_neg : Jcal < 0
  · have hJ1y : Jcal * (1 - y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJcal_neg.le (by linarith)
    have hsum_le : (∑ h ∈ WH, pH h * etaH h) / n ≤
        b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) +
        a * (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n)) + ((j : ℝ) - 1) * wVal := by
      have hpt : ∀ h ∈ WH, pH h * etaH h ≤ pH h := fun h _ => by
        calc pH h * etaH h ≤ pH h * 1 := mul_le_mul_of_nonneg_left (heta_le1 h) (hp_nn h)
          _ = pH h := mul_one _
      have h1 := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hn_pos.le
      have hsum_pH : (∑ h ∈ WH, pH h) / n =
          b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) +
          a * (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n)) + ((j : ℝ) - 1) * (∑ h ∈ WH, L h) / (m*n) := by
        simp only [pH, tH, qH, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        have ht_sum : ∑ h ∈ WH, ((layerH D h).card : ℝ) = ((D.filter (fun p => p.2 ∈ WH)).card : ℝ) := by
          have hnat : ∑ h ∈ WH, (layerH D h).card = (D.filter (fun p => p.2 ∈ WH)).card := by
            simp_rw [card_layerH]
            have hdisj : Set.PairwiseDisjoint (WH : Set W) (fun h => D.filter (fun p => p.2 = h)) := by
              intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
              exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
            rw [← Finset.card_biUnion hdisj]; congr 1; ext p
            simp only [mem_biUnion, mem_filter]; constructor
            · rintro ⟨h, hh, hpD, rfl⟩; exact ⟨hpD, hh⟩
            · rintro ⟨hpD, hh⟩; exact ⟨p.2, hh, hpD, rfl⟩
          exact_mod_cast hnat
        have hq_sum : ∑ h ∈ WH, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ) =
            ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
          have hnat : ∑ h ∈ WH, (D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card =
              (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
            have hdisj : Set.PairwiseDisjoint (WH : Set W)
                (fun h => D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)) := by
              intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
              exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
            rw [← Finset.card_biUnion hdisj]; congr 1; ext p
            simp only [mem_biUnion, mem_filter]; constructor
            · rintro ⟨h, hh, hpD, h1, rfl⟩; exact ⟨hpD, h1, hh⟩
            · rintro ⟨hpD, h1, hh⟩; exact ⟨p.2, hh, hpD, h1, rfl⟩
          exact_mod_cast hnat
        rw [ht_sum, hq_sum]; field_simp [hm_ne, hn_ne]
      have hle : (∑ h ∈ WH, L h) ≤ m * n * wVal := by
        rw [← hmass]
        unfold L
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro g _
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hτ g)
        have sub : (∑ h ∈ WH, (D.filter (fun p => p.1 = g ∧ p.2 = h)).card) ≤
            (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card := by
          rw [← card_biUnion (show Set.PairwiseDisjoint (WH : Set W)
             (fun h => D.filter (fun p => p.1 = g ∧ p.2 = h)) from by
              intro h _ i _ hne; rw [Function.onFun, disjoint_left]
              intro p hp hq; exact hne ((mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hq).2.2))]
          apply card_le_card
          intro p hp
          obtain ⟨h, hh, hp⟩ := mem_biUnion.mp hp
          obtain ⟨hp, hg, he⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hp, hg, fun h' => (mem_sdiff.mp hh).2 (subset_closedNbhdSet H PH (he ▸ h'))⟩
        exact_mod_cast sub
      have hh : ((j : ℝ) - 1) * (∑ h ∈ WH, L h) / (m*n) ≤ ((j : ℝ) - 1) * wVal := by
        rw [div_le_iff₀ hmn_pos]; linarith only [mul_le_mul_of_nonneg_left hle hjm1]
      linarith only [hh, hsum_pH, h1]
    have hw_nn : 0 ≤ wVal := div_nonneg (Finset.sum_nonneg fun g _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (le_min (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith))) hm_pos.le
    have hnn1 : 0 ≤ b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) :=
      mul_nonneg hb_nn (div_nonneg (Nat.cast_nonneg _) hmn_pos.le)
    have hnn2 : 0 ≤ b * (((D.filter (fun p => p.2 ∉ PH)).card : ℝ) / (m * n)) :=
      mul_nonneg hb_nn (div_nonneg (Nat.cast_nonneg _) hmn_pos.le)
    have hnn3 : 0 ≤ a * (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) / (m * n)) :=
      mul_nonneg ha_nn (div_nonneg (Nat.cast_nonneg _) hmn_pos.le)
    have hnn4 : 0 ≤ a * (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) / (m * n)) :=
      mul_nonneg ha_nn (div_nonneg (Nat.cast_nonneg _) hmn_pos.le)
    have hnn5 : 0 ≤ a * (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n)) :=
      mul_nonneg ha_nn (div_nonneg (Nat.cast_nonneg _) hmn_pos.le)
    have hnn6 : 0 ≤ ((j : ℝ) - 1) * wVal := mul_nonneg hjm1 hw_nn
    linarith
  -- Main branch: Jcal ≥ 0
  push Not at hJcal_neg
  let D' := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hD
  -- Center discounts w(h) = etaH h on WH, 0 off WH.
  let wD (h : W) : ℝ := if h ∈ WH then etaH h else 0
  have hwD_nn : ∀ h, 0 ≤ wD h := fun h => by dsimp only [wD]; split_ifs; exacts [heta_nn h, le_refl 0]
  have hwD_le1 : ∀ h, wD h ≤ 1 := fun h => by dsimp only [wD]; split_ifs; exacts [heta_le1 h, by norm_num]
  -- Choose M minimizing ∑_{i ∈ M} (1 - wD i) among covers of WH.
  let coversFin := (Finset.univ : Finset (Finset W)).filter (fun M' => Covers H M' WH)
  have hcov_ne : coversFin.Nonempty := ⟨Finset.univ, mem_filter.mpr ⟨mem_univ _, fun v _ =>
    mem_closedNbhdSet.mpr ⟨v, mem_univ v, self_mem_closedNbhd H v⟩⟩⟩
  obtain ⟨M, hMmem, hMopt⟩ := coversFin.exists_min_image (fun M' => ∑ i ∈ M', (1 - wD i)) hcov_ne
  have hMcov : Covers H M WH := (mem_filter.mp hMmem).2
  have hMmin : ∀ M' : Finset W, Covers H M' WH → ∑ i ∈ M, (1 - wD i) ≤ ∑ i ∈ M', (1 - wD i) :=
    fun M' hM' => hMopt M' (mem_filter.mpr ⟨mem_univ _, hM'⟩)
  have hM_ge : gamma H ≤ PH.card + M.card := gamma_le_card_add_cover PH M hMcov
  let assign : W → W := fun h =>
    if hh : h ∈ M ∩ WH then h
    else if hh0 : h ∈ WH then Classical.choose (mem_closedNbhdSet.mp (hMcov hh0))
    else h
  have hassign_mem : ∀ h ∈ WH, assign h ∈ M := fun h hh => by
    dsimp only [assign]; split_ifs with h1
    · exact (mem_inter.mp h1).1
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hh))).1
  have hassign_nbhd : ∀ h ∈ WH, h ∈ closedNbhd H (assign h) := fun h hh => by
    dsimp only [assign]; split_ifs with h1
    · exact self_mem_closedNbhd H h
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hh))).2
  have hassign_self : ∀ h ∈ M ∩ WH, assign h = h := fun h hh => by simp only [assign, hh, dite_true]
  let part (i : W) := WH.filter (fun h => assign h = i)
  let C (i : W) := (D'.filter (fun q => q.1 ∈ part i)).image Prod.snd
  let U (i : W) := Finset.univ \ closedNbhdSet G (C i)
  -- Step 1 (Eq. 22): For each part i ∈ M, apply exists_single_residual_packing + inverse_swap_unified
  have heq22 : ∀ i ∈ M,
      Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m ≤
      (b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
        ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y)) / m := by
    intro i _
    obtain ⟨R, hRU, hRpack, hR1, hR2⟩ := exists_single_residual_packing hPG (C i)
    have hsw := charged_swap hD hn hPG hRpack hj hJ hJ_adm hr hslo hshi hy_half hB_le
    dsimp only at hsw
    have hcharge : 0 ≤ ((s + ((j : ℝ) - 1)) / 3) * (1 - 2 * y) * ((R ∩ BG).card : ℝ) :=
      mul_nonneg (mul_nonneg (by unfold s; linarith) (by linarith)) (Nat.cast_nonneg _)
    have hRsub_W : R ∩ WG ⊆ (U i) ∩ WG := Finset.inter_subset_inter_right hRU
    have htau_mono : ∑ g ∈ R ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y) ≤
        ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y) :=
      Finset.sum_le_sum_of_subset_of_nonneg hRsub_W fun g _ _ =>
        le_min (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith)
    have hm0_mul : m * m0 = ((j : ℝ) + 1) * (D.card : ℝ) / n - J * m - N * (PG.card : ℝ) +
        s * (∑ p ∈ PG, ellG (G := G) (H := H) D p / n) -
        hh * (∑ p ∈ PG, kayG (G := G) (H := H) D p / n) := mul_div_cancel₀ _ hm_ne
    have hR1_r : 2 * m ≤ 2 * ((C i).card : ℝ) + ((U i).card : ℝ) + (R.card : ℝ) := by
      dsimp only [m]; exact_mod_cast hR1
    have hR2_r : 2 * m ≤ 2 * (PG.card : ℝ) + 2 * (((C i) \ PG).card : ℝ) +
        (((U i) ∩ WG).card : ℝ) + ((R ∩ WG).card : ℝ) := by
      dsimp only [m]; exact_mod_cast hR2
    have hPG_eq : (PG.card : ℝ) = m * x := by
      rw [hPG_card]; dsimp only [x]; field_simp [hm_ne]
    -- Combine b * (|PG| - |R| ≤ 2|C_i| + |U_i| - (2 - x)*m) and a * (|R ∩ WG| ≥ 2*(1-x)*m - 2|C_i \ PG| - |U_i ∩ WG|)
    have h1 : b * ((PG.card : ℝ) - (R.card : ℝ)) ≤
        b * (2 * ((C i).card : ℝ) + ((U i).card : ℝ) - (2 - x) * m) :=
      mul_le_mul_of_nonneg_left (by linarith [hPG_eq]) hb_nn
    have h2 : a * (2 * (1 - x) * m - 2 * (((C i) \ PG).card : ℝ) - (((U i) ∩ WG).card : ℝ)) ≤
        a * ((R ∩ WG).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith [hPG_eq]) ha_nn
    have hcomb :
        m * Jcal - 2 * b * ((C i).card : ℝ) - 2 * a * (((C i) \ PG).card : ℝ) ≤
        b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
        ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y) := by
      have hJcal_m : m * Jcal = 2 * a * (1 - x) * m + b * (2 - x) * m - m * m0 := by
        dsimp only [Jcal]; ring
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hm_ne] at hdiv
    exact hdiv
  -- Step 2 (Eq. 23): Multiply heq22 by (1 - wD i) / n ≥ 0 and sum over i ∈ M
  have heq23 :
      Jcal * ((M.card : ℝ) / n) -
      2 * b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) -
      2 * a * ((((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) / (m * n)) -
      (∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * tH i - 2 * a * sH i)) / n ≤
      (∑ i ∈ M, (1 - wD i) *
        (b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
          ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y))) / (m * n) := by
    have hsum_w := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (heq22 i hi) (sub_nonneg.mpr (hwD_le1 i))
    have hdiv_n := div_le_div_of_nonneg_right hsum_w hn_pos.le
    -- Right side matches directly:
    have hrhs_eq :
        (∑ i ∈ M, (1 - wD i) * ((b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
          ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y)) / m)) / n =
        (∑ i ∈ M, (1 - wD i) * (b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
          ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y))) / (m * n) := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div, div_div]
    rw [hrhs_eq] at hdiv_n
    -- Left side splits into (∑_{i ∈ M} (Jcal - 2b v_i - 2a v'_i)) - (∑_{i ∈ M ∩ WH} etaH i * (Jcal - 2b v_i - 2a v'_i)):
    have hlhs_split :
        ∑ i ∈ M, (1 - wD i) * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) =
        (M.card : ℝ) * Jcal - 2 * b * (∑ i ∈ M, ((C i).card : ℝ)) / m -
        2 * a * (∑ i ∈ M, (((C i) \ PG).card : ℝ)) / m -
        ∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) := by
      have h1 : ∀ i ∈ M,
          (1 - wD i) * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) =
          (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) -
          wD i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) := fun i _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have hpart1 : ∑ i ∈ M, (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) =
          (M.card : ℝ) * Jcal - 2 * b * (∑ i ∈ M, ((C i).card : ℝ)) / m -
          2 * a * (∑ i ∈ M, (((C i) \ PG).card : ℝ)) / m := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
      have hpart2 : ∑ i ∈ M, wD i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) =
          ∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) := by
        have heq_f : M ∩ WH = M.filter (fun i => i ∈ WH) := by ext i; simp
        rw [heq_f, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [wD]; split_ifs <;> ring
      rw [hpart1, hpart2]
    -- Self-assignment for i ∈ M ∩ WH: |C i| / m ≥ tH i and |C i \ PG| / m ≥ sH i
    have hself : ∀ i ∈ M ∩ WH,
        tH i ≤ ((C i).card : ℝ) / m ∧ sH i ≤ (((C i) \ PG).card : ℝ) / m := by
      intro i hi
      have hipart : i ∈ part i := mem_filter.mpr ⟨(mem_inter.mp hi).2, hassign_self i hi⟩
      have hsub1 : layerH D i ⊆ C i := by
        intro g hg
        rcases mem_image.mp hg with ⟨p, hp, rfl⟩
        rcases mem_filter.mp hp with ⟨hpD, hp2⟩
        refine mem_image.mpr ⟨p.swap, mem_filter.mpr ⟨mem_image.mpr ⟨p, hpD, rfl⟩, ?_⟩, rfl⟩
        simpa [hp2] using hipart
      have hsub2 : (D.filter (fun p => p.1 ∉ PG ∧ p.2 = i)).image Prod.fst ⊆ (C i) \ PG := by
        intro g hg
        rcases mem_image.mp hg with ⟨p, hp, rfl⟩
        rcases mem_filter.mp hp with ⟨hpD, hp1, hp2⟩
        refine mem_sdiff.mpr ⟨mem_image.mpr ⟨p.swap, mem_filter.mpr ⟨mem_image.mpr ⟨p, hpD, rfl⟩, ?_⟩, rfl⟩, hp1⟩
        simpa [hp2] using hipart
      have hcard2 : (D.filter (fun p => p.1 ∉ PG ∧ p.2 = i)).card =
          ((D.filter (fun p => p.1 ∉ PG ∧ p.2 = i)).image Prod.fst).card := by
        symm; apply Finset.card_image_of_injOn
        intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((mem_filter.mp hp₁).2.2.trans (mem_filter.mp hp₂).2.2.symm)
      refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1) hm_pos.le,
        div_le_div_of_nonneg_right (by rw [hcard2]; exact_mod_cast Finset.card_le_card hsub2) hm_pos.le⟩
    have hcorr_le :
        ∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m) ≤
        ∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * tH i - 2 * a * sH i) := by
      apply Finset.sum_le_sum; intro i hi
      obtain ⟨h1, h2⟩ := hself i hi
      apply mul_le_mul_of_nonneg_left _ (heta_nn i)
      have hb1 : 2 * b * tH i ≤ 2 * b * (((C i).card : ℝ) / m) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have ha1 : 2 * a * sH i ≤ 2 * a * ((((C i) \ PG).card : ℝ) / m) := mul_le_mul_of_nonneg_left h2 (by linarith)
      rw [mul_div_assoc, mul_div_assoc]; linarith
    -- Disjoint part projection sums: ∑ |C i| ≤ |D ∩ (V × WH)| and ∑ |C i \ PG| ≤ |D ∩ ((BG ∪ WG) × WH)|
    have hsumC1 : ∑ i ∈ M, ((C i).card : ℝ) ≤ ((D.filter (fun p => p.2 ∈ WH)).card : ℝ) := by
      have hnat : ∑ i ∈ M, (C i).card ≤ (D.filter (fun p => p.2 ∈ WH)).card := by
        have hdisj : Set.PairwiseDisjoint (M : Set W) (fun i => D'.filter (fun q => q.1 ∈ part i)) := by
          intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
          exact hne ((mem_filter.mp (mem_filter.mp h1).2).2.symm.trans (mem_filter.mp (mem_filter.mp h2).2).2)
        have hsub : M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i)) ⊆ D'.filter (fun q => q.1 ∈ WH) := by
          intro q hq; rcases mem_biUnion.mp hq with ⟨i, _, hqi⟩
          exact mem_filter.mpr ⟨(mem_filter.mp hqi).1, (mem_filter.mp (mem_filter.mp hqi).2).1⟩
        calc ∑ i ∈ M, (C i).card ≤ ∑ i ∈ M, (D'.filter (fun q => q.1 ∈ part i)).card :=
              Finset.sum_le_sum fun i _ => Finset.card_image_le
          _ = (M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i))).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (D'.filter (fun q => q.1 ∈ WH)).card := Finset.card_le_card hsub
          _ = (D.filter (fun p => p.2 ∈ WH)).card := by rw [card_filter_swap]; rfl
      exact_mod_cast hnat
    have hsumC2 : ∑ i ∈ M, (((C i) \ PG).card : ℝ) ≤
        ((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
      have hnat : ∑ i ∈ M, ((C i) \ PG).card ≤
          (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card +
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
        have h1 : ∀ i ∈ M, ((C i) \ PG).card ≤ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := by
          intro i _
          have hsub : (C i) \ PG ⊆ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).image Prod.snd := by
            intro g hg; rcases mem_image.mp (mem_sdiff.mp hg).1 with ⟨q, hq, rfl⟩
            exact mem_image.mpr ⟨q, mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2,
              (mem_sdiff.mp hg).2⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hdisj : Set.PairwiseDisjoint (M : Set W)
            (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)) := by
          intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
          exact hne ((mem_filter.mp (mem_filter.mp h1).2.1).2.symm.trans
            (mem_filter.mp (mem_filter.mp h2).2.1).2)
        have hbi_sub : M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)) ⊆
            D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG) := by
          intro q hq; rcases mem_biUnion.mp hq with ⟨i, _, hqi⟩
          exact mem_filter.mpr ⟨(mem_filter.mp hqi).1, (mem_filter.mp (mem_filter.mp hqi).2.1).1,
            (mem_filter.mp hqi).2.2⟩
        have hswap_eq : (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card =
            (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card +
            (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
          rw [card_filter_swap]
          have hdisj2 : Disjoint (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH))
              (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (mem_sdiff.mp (mem_filter.mp h2).2.1).2 (mem_sdiff.mp (mem_filter.mp h1).2.1).1
          rw [← Finset.card_union_of_disjoint hdisj2]
          congr 1; ext p; simp only [BG, WG, mem_union, mem_filter, mem_sdiff, mem_univ, true_and, Prod.swap]
          constructor
          · intro ⟨hpD, hp2, hp1⟩
            by_cases hN : p.1 ∈ closedNbhdSet G PG
            · exact Or.inl ⟨hpD, ⟨hN, hp1⟩, hp2⟩
            · exact Or.inr ⟨hpD, hN, hp2⟩
          · rintro (⟨hpD, ⟨_, hp1⟩, hp2⟩ | ⟨hpD, hN, hp2⟩)
            · exact ⟨hpD, hp2, hp1⟩
            · exact ⟨hpD, hp2, fun hPG1 => hN (subset_closedNbhdSet G PG hPG1)⟩
        calc ∑ i ∈ M, ((C i) \ PG).card
            ≤ ∑ i ∈ M, (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := Finset.sum_le_sum h1
          _ = (M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG))).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card := Finset.card_le_card hbi_sub
          _ = _ := hswap_eq
      exact_mod_cast hnat
    rw [hlhs_split] at hdiv_n
    have hb_div : 2 * b * (∑ i ∈ M, ((C i).card : ℝ)) / m / n ≤
        2 * b * (((D.filter (fun p => p.2 ∈ WH)).card : ℝ) / (m * n)) := by
      rw [div_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsumC1 hmn_pos.le) (by linarith)
    have ha_div : 2 * a * (∑ i ∈ M, (((C i) \ PG).card : ℝ)) / m / n ≤
        2 * a * ((((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
          ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) / (m * n)) := by
      rw [div_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsumC2 hmn_pos.le) (by linarith)
    have hcorr_div :
        (∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * ((C i).card : ℝ) / m - 2 * a * (((C i) \ PG).card : ℝ) / m)) / n ≤
        (∑ i ∈ M ∩ WH, etaH i * (Jcal - 2 * b * tH i - 2 * a * sH i)) / n :=
      div_le_div_of_nonneg_right hcorr_le hn_pos.le
    have hMJ : ((M.card : ℝ) * Jcal) / n = Jcal * ((M.card : ℝ) / n) := by ring
    simp only [sub_div] at hdiv_n
    linarith
  -- Step 3 (Upper bound via weighted_replacement):
  have hupper :
      (∑ i ∈ M, (1 - wD i) *
        (b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
          ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y))) / (m * n) ≤
      b * (((D.filter (fun p => p.2 ∉ PH)).card : ℝ) / (m * n)) +
      a * ((((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) / (m * n)) +
      ((j : ℝ) - 1) * wVal -
      (∑ h ∈ M ∩ WH, pH h) / n - (∑ h ∈ WH \ M, pH h * etaH h) / n := by
    -- Helper: for any weight f : V → ℝ with f g ≥ 0,
    -- ∑_{i ∈ M} (1 - wD i) * ∑_{g ∈ U i} f g ≤ ∑_{g : V} f g * ∑_{p ∈ D, p.1 = g, p.2 ∉ PH, p.2 ∉ M ∩ WH} (1 - wD p.2)
    have hwr_sum : ∀ (S_V : Finset V) (f : V → ℝ), (∀ g ∈ S_V, 0 ≤ f g) →
        ∑ i ∈ M, (1 - wD i) * (∑ g ∈ U i ∩ S_V, f g) ≤
        ∑ g ∈ S_V, f g * (∑ p ∈ D.filter (fun p => p.1 = g ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH), (1 - wD p.2)) := by
      intro S_V f hf_nn
      have hreidx : ∑ i ∈ M, (1 - wD i) * (∑ g ∈ U i ∩ S_V, f g) =
          ∑ g ∈ S_V, f g * (∑ i ∈ M.filter (fun i => g ∉ closedNbhdSet G (C i)), (1 - wD i)) := by
        calc ∑ i ∈ M, (1 - wD i) * (∑ g ∈ U i ∩ S_V, f g)
            = ∑ i ∈ M, ∑ g ∈ S_V, if g ∉ closedNbhdSet G (C i) then (1 - wD i) * f g else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
                congr 1; ext g; simp only [U, mem_inter, mem_sdiff, mem_univ, true_and, mem_filter]; tauto
          _ = ∑ g ∈ S_V, ∑ i ∈ M, if g ∉ closedNbhdSet G (C i) then (1 - wD i) * f g else 0 := Finset.sum_comm
          _ = ∑ g ∈ S_V, f g * (∑ i ∈ M.filter (fun i => g ∉ closedNbhdSet G (C i)), (1 - wD i)) := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hreidx]
      apply Finset.sum_le_sum; intro g hg
      apply mul_le_mul_of_nonneg_left _ (hf_nn g hg)
      have hwr := weighted_replacement hD' PH M wD hwD_nn hwD_le1 hMmin assign
        hassign_mem hassign_nbhd hassign_self g
      have hbij : ∑ q ∈ D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH ∧ q.1 ∉ M ∩ WH), (1 - wD q.1) =
          ∑ p ∈ D.filter (fun p => p.1 = g ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH), (1 - wD p.2) := by
        refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ (fun _ _ => rfl)
        · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h2, h1, h1'⟩
          rcases mem_image.mp hqI with ⟨p, hpD, rfl⟩
          exact mem_filter.mpr ⟨hpD, by simpa using h2, by simpa using h1, by simpa using h1'⟩
        · intro q₁ _ q₂ _ heq; exact Prod.swap_injective heq
        · intro p hp; rcases mem_filter.mp hp with ⟨hpD, h1, h2, h2'⟩
          exact ⟨p.swap, mem_filter.mpr ⟨mem_image.mpr ⟨p, hpD, rfl⟩, h1, h2, h2'⟩, by simp⟩
      rw [← hbij]; exact hwr
    -- Split the 3 terms of the LHS
    have hsplit_lhs :
        ∑ i ∈ M, (1 - wD i) * (b * ((U i).card : ℝ) + a * (((U i) ∩ WG).card : ℝ) +
          ((j : ℝ) - 1) * ∑ g ∈ (U i) ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y)) =
        b * (∑ i ∈ M, (1 - wD i) * (∑ _g ∈ U i ∩ Finset.univ, (1 : ℝ))) +
        a * (∑ i ∈ M, (1 - wD i) * (∑ _g ∈ U i ∩ WG, (1 : ℝ))) +
        ((j : ℝ) - 1) * (∑ i ∈ M, (1 - wD i) * (∑ g ∈ U i ∩ WG, min (((layerG D g).card : ℝ) / n) (1 - y))) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_univ]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit_lhs]
    -- Helper for terms 1 & 2: exact evaluation of ∑_{g ∈ S_V} ∑_{p ∈ D, p.1 = g, p.2 ∉ PH, p.2 ∉ M ∩ WH} (1 - wD p.2)
    have heval_S : ∀ S_V : Finset V,
        ∑ g ∈ S_V, (1 : ℝ) * (∑ p ∈ D.filter (fun p => p.1 = g ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH), (1 - wD p.2)) =
        ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH)).card : ℝ) -
        ∑ h ∈ M ∩ WH, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) -
        ∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) * etaH h := by
      intro S_V
      simp only [one_mul]
      have hdisj : Set.PairwiseDisjoint (S_V : Set V)
          (fun g => D.filter (fun p => p.1 = g ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)) := by
        intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      have hbi_eq : S_V.biUnion (fun g => D.filter (fun p => p.1 = g ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)) =
          D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH) := by
        ext p; simp only [mem_biUnion, mem_filter]; constructor
        · rintro ⟨g, hg, hpD, rfl, h2, h3⟩; exact ⟨hpD, hg, h2, h3⟩
        · rintro ⟨hpD, hg, h2, h3⟩; exact ⟨p.1, hg, hpD, rfl, h2, h3⟩
      rw [← Finset.sum_biUnion hdisj, hbi_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      -- First part: |{p ∈ D : p.1 ∈ S_V, p.2 ∉ PH, p.2 ∉ M ∩ WH}| = |{p.1 ∈ S_V, p.2 ∉ PH}| - ∑_{h ∈ M ∩ WH} |{p.1 ∈ S_V, p.2 = h}|
      have hcard_split :
          ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)).card : ℝ) =
          ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH)).card : ℝ) -
          ∑ h ∈ M ∩ WH, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) := by
        have hnat : (D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)).card +
            ∑ h ∈ M ∩ WH, (D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card =
            (D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH)).card := by
          have hd_h : Set.PairwiseDisjoint ((M ∩ WH : Finset W) : Set W)
              (fun h => D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)) := by
            intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
          rw [← Finset.card_biUnion hd_h]
          have hd_u : Disjoint (D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH))
              ((M ∩ WH).biUnion (fun h => D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h))) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            rcases mem_biUnion.mp h2 with ⟨h, hh, hp⟩
            exact (mem_filter.mp h1).2.2.2 ((mem_filter.mp hp).2.2 ▸ hh)
          rw [← Finset.card_union_of_disjoint hd_u]
          congr 1; ext p; simp only [mem_union, mem_biUnion, mem_filter]
          constructor
          · rintro (⟨hpD, h1, h2, _⟩ | ⟨h, hh, hpD, h1, rfl⟩)
            · exact ⟨hpD, h1, h2⟩
            · exact ⟨hpD, h1, fun hpPH => (mem_sdiff.mp (mem_inter.mp hh).2).2 (subset_closedNbhdSet H PH hpPH)⟩
          · rintro ⟨hpD, h1, h2⟩
            by_cases hm : p.2 ∈ M ∩ WH
            · exact Or.inr ⟨p.2, hm, hpD, h1, rfl⟩
            · exact Or.inl ⟨hpD, h1, h2, hm⟩
        have hreal : ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)).card : ℝ) +
            ∑ h ∈ M ∩ WH, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) =
            ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH)).card : ℝ) := by exact_mod_cast hnat
        linarith
      -- Second part: ∑_{p ∈ D, p.1 ∈ S_V, p.2 ∉ PH, p.2 ∉ M ∩ WH} wD p.2 = ∑_{h ∈ WH \ M} |{p.1 ∈ S_V, p.2 = h}| * etaH h
      have hw_sum_eq :
          ∑ p ∈ D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH), wD p.2 =
          ∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) * etaH h := by
        have hd_h : Set.PairwiseDisjoint ((WH \ M : Finset W) : Set W)
            (fun h => D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)) := by
          intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
        have hbi : (WH \ M).biUnion (fun h => D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)) =
            (D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)).filter (fun p => p.2 ∈ WH) := by
          ext p; simp only [mem_biUnion, mem_filter, mem_sdiff, mem_inter]
          constructor
          · rintro ⟨h, ⟨hW, hnotM⟩, hpD, h1, rfl⟩
            exact ⟨⟨hpD, h1, fun hpPH => (mem_sdiff.mp hW).2 (subset_closedNbhdSet H PH hpPH),
              fun ⟨hm, _⟩ => hnotM hm⟩, hW⟩
          · rintro ⟨⟨hpD, h1, _, hnotMW⟩, hW⟩
            exact ⟨p.2, ⟨hW, fun hm => hnotMW ⟨hm, hW⟩⟩, hpD, h1, rfl⟩
        calc ∑ p ∈ D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH), wD p.2
            = ∑ p ∈ (D.filter (fun p => p.1 ∈ S_V ∧ p.2 ∉ PH ∧ p.2 ∉ M ∩ WH)).filter (fun p => p.2 ∈ WH), etaH p.2 := by
                symm; rw [Finset.sum_filter]
          _ = ∑ h ∈ WH \ M, ∑ p ∈ D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h), etaH p.2 := by
                rw [← hbi, Finset.sum_biUnion hd_h]
          _ = ∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h)).card : ℝ) * etaH h := by
                refine Finset.sum_congr rfl fun h _ => ?_
                have hc : ∀ p ∈ D.filter (fun p => p.1 ∈ S_V ∧ p.2 = h), etaH p.2 = etaH h :=
                  fun p hp => by rw [(mem_filter.mp hp).2.2]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_split, hw_sum_eq]
    -- Keep the full discount on the third term by using the singleton identity.
    have hterm3 : ∑ i ∈ M, (1 - wD i) * (∑ g ∈ U i ∩ WG, τ g) ≤
        m * n * wVal - (∑ h ∈ M ∩ WH, L h) - (∑ h ∈ WH \ M, L h * etaH h) := by
      refine (hwr_sum WG τ (fun g _ => hτ g)).trans ?_
      rw [← hmass]
      unfold L
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm (s := M ∩ WH), Finset.sum_comm (s := WH \ M),
        ← sum_sub_distrib, ← sum_sub_distrib]
      apply le_of_eq
      refine sum_congr rfl fun g _ => ?_
      have he := heval_S {g}
      simp only [sum_singleton, mem_singleton, one_mul] at he
      rw [he, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
    have hterm1 := hwr_sum Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [heval_S Finset.univ] at hterm1
    have hterm2 := hwr_sum WG (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [heval_S WG] at hterm2
    -- Clean up card equalities for S_V = univ and S_V = WG:
    have huniv1 : (D.filter (fun p => p.1 ∈ (Finset.univ : Finset V) ∧ p.2 ∉ PH)).card =
        (D.filter (fun p => p.2 ∉ PH)).card := by congr 1; ext p; simp
    have huniv2 : ∀ h : W, (D.filter (fun p => p.1 ∈ (Finset.univ : Finset V) ∧ p.2 = h)).card =
        (layerH D h).card := fun h => by rw [card_layerH]; congr 1; ext p; simp
    have hWG_notPH : ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∉ PH)).card : ℝ) =
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
      have hnat : (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∉ PH)).card =
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card +
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
        have hd : Disjoint (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH))
            (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).2.2).2 (mem_sdiff.mp (mem_filter.mp h1).2.2).1
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext p; simp only [BH, WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        constructor
        · intro ⟨hpD, h1, hnot⟩
          by_cases hN : p.2 ∈ closedNbhdSet H PH
          · exact Or.inl ⟨hpD, h1, hN, hnot⟩
          · exact Or.inr ⟨hpD, h1, hN⟩
        · rintro (⟨hpD, h1, _, hnot⟩ | ⟨hpD, h1, hN⟩)
          · exact ⟨hpD, h1, hnot⟩
          · exact ⟨hpD, h1, fun hPH2 => hN (subset_closedNbhdSet H PH hPH2)⟩
      exact_mod_cast hnat
    rw [huniv1] at hterm1
    simp_rw [huniv2] at hterm1
    rw [hWG_notPH] at hterm2
    have hcomb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hterm1 hb_nn)
      (mul_le_mul_of_nonneg_left hterm2 ha_nn)) (mul_le_mul_of_nonneg_left hterm3 hjm1)
    have hdiv := div_le_div_of_nonneg_right hcomb hmn_pos.le
    -- Rewrite the deducted pH sums cleanly:
    have hded1 :
        (b * (∑ h ∈ M ∩ WH, ((layerH D h).card : ℝ)) +
         a * (∑ h ∈ M ∩ WH, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ)) + ((j : ℝ) - 1) * (∑ h ∈ M ∩ WH, L h)) / (m * n) =
        (∑ h ∈ M ∩ WH, pH h) / n := by
      simp only [pH, tH, qH, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      field_simp [hm_ne, hn_ne]
    have hded2 :
        (b * (∑ h ∈ WH \ M, ((layerH D h).card : ℝ) * etaH h) +
         a * (∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ) * etaH h) + ((j : ℝ) - 1) * (∑ h ∈ WH \ M, L h * etaH h)) / (m * n) =
        (∑ h ∈ WH \ M, pH h * etaH h) / n := by
      have h1 : ∑ h ∈ WH \ M, pH h * etaH h =
          b * (∑ h ∈ WH \ M, ((layerH D h).card : ℝ) * etaH h) / m +
          a * (∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ) * etaH h) / m +
          ((j : ℝ) - 1) * (∑ h ∈ WH \ M, L h * etaH h) / m := by
        simp only [pH, tH, qH]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [h1]; field_simp [hm_ne, hn_ne]
    have hmn_ne : m * n ≠ 0 := hmn_pos.ne'
    have hpure : ∀ (X1 X2 X3 Y1 Y2 Y3 Z2 Z3 : ℝ),
        (b * (X1 - X2 - X3) + a * (Y1 - Y2 - Y3) + ((j : ℝ) - 1) * (m * n * wVal - Z2 - Z3)) / (m * n) =
        b * (X1 / (m * n)) + a * (Y1 / (m * n)) + ((j : ℝ) - 1) * wVal -
        (b * X2 + a * Y2 + ((j : ℝ) - 1) * Z2) / (m * n) - (b * X3 + a * Y3 + ((j : ℝ) - 1) * Z3) / (m * n) := by
      intro X1 X2 X3 Y1 Y2 Y3 Z2 Z3
      field_simp [hmn_ne]
      ring
    have hrhs_alg := hpure
      ((D.filter (fun p => p.2 ∉ PH)).card : ℝ)
      (∑ h ∈ M ∩ WH, ((layerH D h).card : ℝ))
      (∑ h ∈ WH \ M, ((layerH D h).card : ℝ) * etaH h)
      (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ))
      (∑ h ∈ M ∩ WH, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ))
      (∑ h ∈ WH \ M, ((D.filter (fun p => p.1 ∈ WG ∧ p.2 = h)).card : ℝ) * etaH h)
      (∑ h ∈ M ∩ WH, L h) (∑ h ∈ WH \ M, L h * etaH h)
    rw [hrhs_alg, hded1, hded2] at hdiv
    exact hdiv
  -- Step 4: Self-discount check on M ∩ WH: pH h - etaH h * (Jcal - 2b*tH h - 2a*sH h) ≥ pH h * etaH h
  have hself_disc : ∀ h ∈ M ∩ WH,
      pH h * etaH h ≤ pH h - etaH h * (Jcal - 2 * b * tH h - 2 * a * sH h) := by
    intro h _
    have hF_eq : Jcal - 2 * b * tH h - 2 * a * sH h = FH h - pH h := by
      dsimp only [FH, pH]; ring
    rw [hF_eq]
    dsimp only [etaH]; split_ifs with hle
    · linarith
    · push Not at hle
      have hFpos : 0 < FH h := lt_of_le_of_lt (hp_nn h) hle
      have hident : pH h - (pH h / FH h) * (FH h - pH h) = pH h * (pH h / FH h) := by
        field_simp [hFpos.ne']; ring
      linarith
  have hsum_disc :
      (∑ h ∈ WH, pH h * etaH h) / n ≤
      (∑ h ∈ M ∩ WH, pH h) / n + (∑ h ∈ WH \ M, pH h * etaH h) / n -
      (∑ h ∈ M ∩ WH, etaH h * (Jcal - 2 * b * tH h - 2 * a * sH h)) / n := by
    have hWH_part : Disjoint (M ∩ WH) (WH \ M) ∧ (M ∩ WH) ∪ (WH \ M) = WH := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]; intro h h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
      · ext h; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    conv_lhs => rw [← hWH_part.2]
    rw [Finset.sum_union hWH_part.1, add_div]
    have h1 := Finset.sum_le_sum hself_disc
    rw [Finset.sum_sub_distrib] at h1
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    rw [sub_div] at h2
    linarith
  -- Step 5: Since Jcal ≥ 0 and |M| / n ≥ 1 - y, combine everything
  have hM_ge_1y : 1 - y ≤ (M.card : ℝ) / n := by
    have h1 : (gamma H : ℝ) - (PH.card : ℝ) ≤ (M.card : ℝ) := by
      have : (gamma H : ℝ) ≤ (PH.card : ℝ) + (M.card : ℝ) := by exact_mod_cast hM_ge
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    rw [sub_div, div_self hn_ne, hPH_card] at h2
    exact h2
  have hJM : Jcal * (1 - y) ≤ Jcal * ((M.card : ℝ) / n) :=
    mul_le_mul_of_nonneg_left hM_ge_1y hJcal_neg
  have hadd1 : (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) / (m * n) =
      ((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) / (m * n) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n) := add_div _ _ _
  have hadd2 : (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) / (m * n) =
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) / (m * n) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) / (m * n) := add_div _ _ _
  rw [hadd1] at heq23
  rw [hadd2] at hupper
  linarith

end Vizing.Round9
