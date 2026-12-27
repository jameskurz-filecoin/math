module

public import StsE2E.PackingMeans

@[expose] public section
namespace StsE2E
open Matrix Finset

/-! ### 2. Unified `Δ`, `μ - μ_0` Fluctuation Bounds on `Ω_m` (`m = i` or `m = i + 1`) -/

/-- Exact relation between `ordinarySwitchSystem`'s `h` and `leaveGraph_sum_degrees`:
    for any `P : PackingLevel N m`, `∑ v, deg(v) = N * h_m` identically! -/
lemma sum_degrees_eq_N_mul_h {N m : ℕ} (hN : 2 ≤ N) (hm : 6 * m ≤ N * (N - 1))
    (P : PackingLevel N m) :
    ∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) =
      (N : ℝ) * (((N : ℝ) - 1) * (ordinarySwitchSystem N m hN hm).p) := by
  have h1 := leaveGraph_sum_degrees P
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((N * (N - 1) - 6 * m : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat]
  have hp_eq : (ordinarySwitchSystem N m hN hm).p =
      ((N * (N - 1) - 6 * m : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl
  have hsum_cast : (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) + 6 * (m : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    have h1' : ((∑ v : Fin N, (leaveGraph N P.1).degree v + 6 * m : ℕ) : ℝ) =
        ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at h1'
    exact h1'
  rw [hp_eq, hcast]
  field_simp [ne_of_gt hN_pos, ne_of_gt hN1_pos]
  linarith

/-- Consecutive mean leave degrees satisfy `h_{i+1} = h_i - 6 / N`! -/
lemma h_succ_eq_sub_six_div_N {N i : ℕ} (hN : 2 ≤ N) (hi1 : 6 * (i + 1) ≤ N * (N - 1)) :
    let hi : 6 * i ≤ N * (N - 1) := by omega
    ((N : ℝ) - 1) * (ordinarySwitchSystem N (i + 1) hN hi1).p =
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i hN hi).p - 6 / (N : ℝ) := by
  intro hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp1 : (ordinarySwitchSystem N (i + 1) hN hi1).p =
      ((N * (N - 1) - 6 * (i + 1) : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl
  have hp0 : (ordinarySwitchSystem N i hN hi).p =
      ((N * (N - 1) - 6 * i : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl
  have hc1 : ((N * (N - 1) - 6 * (i + 1) : ℕ) : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) - 6 * ((i : ℝ) + 1) := by
    rw [Nat.cast_sub hi1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc0 : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
    rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [hp1, hp0, hc1, hc0]
  field_simp [ne_of_gt hN_pos, ne_of_gt hN1_pos]
  ring

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Unified `Δ` mean and `μ - μ_0` first/second moment bounds (`eq:app-internal-err`,
    `eq:app-signed-err`, `eq:app-mu-fluct`) valid on ANY `PackingLevel N m` whose own mean
    `h_own` satisfies `|h - h_own| ≤ 6 / N` (covering both `m = i` with `scale = 1` and
    `m = i + 1` with `scale = 2`)! -/


theorem coarse_delta_and_mu_fluct {N m j : ℕ} (hN : 1000 ≤ N) (hj : 10 ≤ j)
    (hm : 6 * m ≤ N * (N - 1)) [Nonempty (PackingLevel N m)]
    {h scale : ℝ} (hsc1 : 1 ≤ scale) (_hsc2 : scale ≤ 2)
    (hh : 1 ≤ h) (hh_le : h ≤ ((N - 1 : ℕ) : ℝ) / 8)
    (h_own_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N m (by omega) hm).p)
    (h_own_close : |h - ((N : ℝ) - 1) * (ordinarySwitchSystem N m (by omega) hm).p| ≤ 6 / (N : ℝ))
    (hdeg_own : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N m (by omega) hm).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N m (by omega) hm).p)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (hε4 : (scale * cSpecConst + 3) / Real.sqrt h ≤ 1 / 4)
    (hj_small : 2 * (j : ℝ) *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) +
        2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ≤ 1 / 2)
    (htailN : Real.sqrt (N : ℝ) * (2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1)
    (hDstar_le : scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) / h ≤ 1 + 2 * kLocConst)
    (htyp_tail : unifProb (fun P : PackingLevel N m => ¬TypicalEvent h scale P) ≤ 14 * (N : ℝ) ^ (-30 : ℤ)) :
    let hN1 : 1 ≤ N := by omega
    let L : ℝ := ((N - 1 : ℕ) : ℝ)
    let C3 : ℝ := scale * cSpecConst + 3
    let μ0 : ℝ := 1 - 1 / h - h / L
    let Δof : PackingLevel N m → Fin N → ℝ := fun P x =>
      let f := sinkhornRule h (ambientGraphMat hN1 P x)
      let ℓ := ∑ a : Fin (N - 1), indU hN1 P x a
      let sx := ∑ a : Fin (N - 1), indS hN1 P x a
      (∑ a : Fin (N - 1), vecC hN1 P x h f a) - ℓ * (sx / L)
    let μof : PackingLevel N m → Fin N → ℝ := fun P x =>
      let f := sinkhornRule h (ambientGraphMat hN1 P x)
      let sx := ∑ a : Fin (N - 1), indS hN1 P x a
      1 - 1 / h - (∑ a : Fin (N - 1), vecC hN1 P x h f a) / sx
    let cΔ : ℝ := 16 * C3 ^ 2 + 2 * cTwoAnchorConst +
      4 * scale * cSpecConst * Real.sqrt cTauVarConst +
      (1 + 2 * kLocConst) * (3000 * C3 ^ 3 + 500000 * (j : ℝ) ^ 2) + 100
    -- (1) Mean of `Δ * 1_typ`:
    |unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x else 0)| ≤ cΔ ∧
    -- (2) Mean of `(μ - μ_0) * 1_typ`:
    |unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) else 0)| ≤
      (2 * cΔ + 2000 * C3 ^ 2 + 20) / L ∧
    -- (3) Second moment of `(μ - μ_0) * 1_typ`:
    unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) ^ 2 else 0) ≤
      (2 * (scale * cSpecConst) ^ 2 + 8 * (56 * C3) ^ 2) * h / L ^ 2 := by
  classical
  intro hN1 L C3 μ0 Δof μof cΔ
  set h_own := ((N : ℝ) - 1) * (ordinarySwitchSystem N m (by omega) hm).p
  set p_own := (ordinarySwitchSystem N m (by omega) hm).p
  have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_eq : L = (N : ℝ) - 1 := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hL_pos : 0 < L := by linarith
  have hL_ge : (N : ℝ) / 2 ≤ L := by linarith
  have hh_pos : 0 < h := by linarith
  have hh_le_N : h ≤ (N : ℝ) := by linarith
  have hC3 : 3 ≤ C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hdeg_tot : ∀ P : PackingLevel N m,
      |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6 := fun P => by
    rw [sum_degrees_eq_N_mul_h (by omega) hm P]
    have hsp : (N : ℝ) * h_own - (N : ℝ) * h = -(N : ℝ) * (h - h_own) := by ring
    rw [hsp, abs_mul, abs_neg, abs_of_pos hN_pos]
    calc (N : ℝ) * |h - h_own| ≤ (N : ℝ) * (6 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h_own_close (le_of_lt hN_pos)
      _ = 6 := mul_div_cancel₀ 6 (ne_of_gt hN_pos)
  have htailL : Real.sqrt L * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)).trans htailN
  -- Pointwise bounds on `TypicalEvent h scale P`:
  have htyp_pt : ∀ P : PackingLevel N m, TypicalEvent h scale P →
      (∀ x : Fin N, |Δof P x| ≤ 56 * C3 * Real.sqrt h) ∧
      (∀ x : Fin N, L / 2 ≤ ∑ a : Fin (N - 1), indS hN1 P x a) ∧
      |(N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x -
        (((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L -
          traceA3 P / ((N : ℝ) * h) +
          (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N,
            (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y)| ≤
        (1 + 2 * kLocConst) * (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2)) := by
    intro P hT
    -- Sinkhorn valid + root-free bounds at every root `x`:
    have hval_all : ∀ x : Fin N,
        sinkhornValidRule h (ambientGraphMat hN1 P x) ∧
        (let u := fun a => sinkhornRule h (ambientGraphMat hN1 P x) a - 1
         vecInfNorm u ≤ 42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ∧
         (∀ a, (1 / 2 : ℝ) ≤ 1 + u a ∧ 1 + u a ≤ 2) ∧
         (∀ a, (1 + u a) * ((ambientKernel hN1 P x h).mulVec (fun b => 1 + u b)) a = 1) ∧
         matOpNorm (scaledW hN1 P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ 28 * C3 / Real.sqrt h) := by
      intro x
      have hv := sinkhornValid_of_typical (by omega : 100 ≤ N) (by omega : 1 ≤ j) hh hh_le_N hsc1 hT
        (hdeg_tot P) hdeg_small x hε4 hj_small htailL hcontr
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.2.2⟩
    have hdeg_le : ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h := fun v => by
      have := (le_abs_self _).trans (hT.1 v); linarith
    have hℓ_eq : ∀ x : Fin N, ∑ a : Fin (N - 1), indU hN1 P x a = ((leaveGraph N P.1).degree x : ℝ) := fun x => by
      have h2 : ∀ a, indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
        unfold indU leaveAdj; split_ifs <;> rfl
      simp_rw [h2, sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
      have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
      rw [leaveAdj_diag, add_zero] at hadd; rw [hadd]; exact leaveAdj_row_sum P x
    have hsx_ge : ∀ x : Fin N, L / 2 ≤ ∑ a : Fin (N - 1), indS hN1 P x a := fun x => by
      have hsum : (∑ a : Fin (N - 1), indU hN1 P x a) + (∑ a : Fin (N - 1), indS hN1 P x a) = L := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ a, indU hN1 P x a + indS hN1 P x a = 1 := fun a => by unfold indU indS; split_ifs <;> norm_num
        simp_rw [h1]; simp [L]
      rw [hℓ_eq x] at hsum; linarith [hdeg_le x]
    have hΔ_pt : ∀ x : Fin N, |Δof P x| ≤ 56 * C3 * Real.sqrt h := fun x => by
      have hv := hval_all x
      let u : Fin (N - 1) → ℝ := fun a => sinkhornRule h (ambientGraphMat hN1 P x) a - 1
      have h1u : (fun a => 1 + u a) = sinkhornRule h (ambientGraphMat hN1 P x) := by
        ext a; dsimp only [u]; ring
      have hru1 : 42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1 := by
        have h1 := hcontr
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        nlinarith [show 0 ≤ (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) by
          have hkD : 0 < kDegConst := by unfold kDegConst; have := bernsteinConst_pos; positivity
          positivity]
      have hrs := lemma_A16_row_sums (by omega : 2 ≤ N) P x hh_pos u hv.2.1 hru1
        (by positivity : 0 ≤ 28 * C3 / Real.sqrt h) hv.2.2.2.1 hv.2.2.2.2 (by linarith [hsx_ge x])
      have h2 := hrs.2.1
      rw [h1u] at h2
      refine h2.trans ?_
      have hℓ_le : ∑ a : Fin (N - 1), indU hN1 P x a ≤ 2 * h := by rw [hℓ_eq x]; exact hdeg_le x
      have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hh_pos)
      have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
      calc 28 * C3 / Real.sqrt h * (∑ a : Fin (N - 1), indU hN1 P x a)
          ≤ 28 * C3 / Real.sqrt h * (2 * h) := mul_le_mul_of_nonneg_left hℓ_le (by positivity)
        _ = 28 * C3 / Real.sqrt h * (2 * (Real.sqrt h * Real.sqrt h)) := by rw [hsh]
        _ = 56 * C3 * Real.sqrt h := by field_simp [ne_of_gt hsh_pos]; ring
    refine ⟨hΔ_pt, hsx_ge, ?_⟩
    -- Root-averaged internal-mass approximation using `delta_eq_internal_mass` + `internal_mass_pointwise_err`
    -- + `degU_le_Dstar_of_typical` + `lemma_A14_root_free`!
    let u_of : Fin N → Fin (N - 1) → ℝ := fun x a => sinkhornRule h (ambientGraphMat hN1 P x) a - 1
    let δ : Fin N → ℝ := fun v => ((leaveGraph N P.1).degree v : ℝ) - h
    have hrf := lemma_A14_root_free (by omega : 100 ≤ N) (by omega : 1 ≤ j) hh hh_le_N hsc1 hT
      (hdeg_tot P) hdeg_small hε4 hj_small htailN hcontr
    obtain ⟨_, _, _, _, _, _, _, _, havg⟩ := hrf
    obtain ⟨havg_u2, havg_ud, _⟩ := havg u_of (fun x => (hval_all x).2.1) (fun x => (hval_all x).2.2.2.1)
    have hΔ_id : ∀ x : Fin N, Δof P x =
        ((leaveGraph N P.1).degree x : ℝ) ^ 2 / L -
        dotProduct (indU hN1 P x) ((scaledW hN1 P x h (fun a => 1 + u_of x a)).mulVec (indU hN1 P x)) := fun x => by
      have h1u : (fun a => 1 + u_of x a) = sinkhornRule h (ambientGraphMat hN1 P x) := by
        ext a; dsimp only [u_of]; ring
      have hid := delta_eq_internal_mass (by omega : 2 ≤ N) P x (fun a => 1 + u_of x a) (hval_all x).2.2.2.1
      dsimp only [Δof] at hid ⊢
      rw [hℓ_eq x, ← h1u]
      rw [hℓ_eq x] at hid; exact hid
    -- Sum `hΔ_id` over `x : Fin N` and use `sum_degA_U_eq_rootTriangles`:
    have hsum_Δ : (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x -
        (((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L -
          traceA3 P / ((N : ℝ) * h) +
          (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N, δ y * rootTriangles P y) =
        -((N : ℝ)⁻¹ * ∑ x : Fin N,
          (dotProduct (indU hN1 P x) ((scaledW hN1 P x h (fun a => 1 + u_of x a)).mulVec (indU hN1 P x)) -
            (rootTriangles P x / h -
              (2 / h ^ 2) * ∑ a : Fin (N - 1), indU hN1 P x a * δ (offRoot hN1 x a) *
                (∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b))))) := by
      simp_rw [hΔ_id, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      have hsum_deg := sum_degA_U_eq_rootTriangles hN1 P δ
      have hsum_tau : ∑ x : Fin N, rootTriangles P x = traceA3 P := rfl
      rw [hsum_deg, hsum_tau]
      field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
    rw [hsum_Δ, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    set Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
    have hDstar_nn : 0 ≤ Dstar := by
      have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
      have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      dsimp only [Dstar]; positivity
    have hpt_bound : ∀ x : Fin N,
        |dotProduct (indU hN1 P x) ((scaledW hN1 P x h (fun a => 1 + u_of x a)).mulVec (indU hN1 P x)) -
          (rootTriangles P x / h -
            (2 / h ^ 2) * ∑ a : Fin (N - 1), indU hN1 P x a * δ (offRoot hN1 x a) *
              (∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)))| ≤
        (Dstar / h) * (2 * (∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |u_of x a + δ (offRoot hN1 x a) / h|) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2)) := fun x => by
      have herr := internal_mass_pointwise_err (by omega : 2 ≤ N) P x hh_pos (u_of x)
      dsimp only at herr
      refine herr.trans ?_
      have h1 : ∑ a : Fin (N - 1), indU hN1 P x a * |u_of x a + δ (offRoot hN1 x a) / h| *
            (∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)) ≤
          Dstar * ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |u_of x a + δ (offRoot hN1 x a) / h| := by
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_le_sum; intro a _
        have hdeg := degU_le_Dstar_of_typical (by omega : 2 ≤ N) P x hT a
        by_cases ha : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
        · have hu1 : indU hN1 P x a = 1 := by unfold indU; exact ite_eq_left_of_eq_true _ _ (eq_true ha)
          simp only [ha, ↓reduceIte, hu1, one_mul]
          rw [mul_comm Dstar]; exact mul_le_mul_of_nonneg_left hdeg (abs_nonneg _)
        · have hu0 : indU hN1 P x a = 0 := by unfold indU; exact ite_eq_right_of_eq_false _ _ (eq_false ha)
          simp only [ha, ↓reduceIte, hu0, zero_mul, le_rfl]
      have h2 : ∑ a : Fin (N - 1), indU hN1 P x a * u_of x a ^ 2 *
            (∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)) ≤
          Dstar * ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_le_sum; intro a _
        have hdeg := degU_le_Dstar_of_typical (by omega : 2 ≤ N) P x hT a
        by_cases ha : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
        · have hu1 : indU hN1 P x a = 1 := by unfold indU; exact ite_eq_left_of_eq_true _ _ (eq_true ha)
          simp only [ha, ↓reduceIte, hu1, one_mul]
          rw [mul_comm Dstar]; exact mul_le_mul_of_nonneg_left hdeg (sq_nonneg _)
        · have hu0 : indU hN1 P x a = 0 := by unfold indU; exact ite_eq_right_of_eq_false _ _ (eq_false ha)
          simp only [ha, ↓reduceIte, hu0, zero_mul, le_rfl]
      have hle := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / h))
        (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / h))
      refine hle.trans (le_of_eq ?_); ring
    calc (N : ℝ)⁻¹ * |∑ x : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, |(_)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ((Dstar / h) * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_bound x) (by positivity)
      _ = (Dstar / h) * (2 * ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
              (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |u_of x a + δ (offRoot hN1 x a) / h|) +
            ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
              (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ (Dstar / h) * (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left havg_ud (by norm_num)) havg_u2)
            (by positivity)
      _ ≤ (1 + 2 * kLocConst) * (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2)) := by
          have hdiv : 4 * (336 * (j : ℝ)) ^ 2 / h ≤ 4 * (336 * (j : ℝ)) ^ 2 :=
            div_le_self (by positivity) hh
          exact mul_le_mul hDstar_le (by linarith) (by positivity) (by unfold kLocConst; norm_num)
  -- Now take `unifExp` over `P : PackingLevel N m` to prove (1), (2), (3)!
  -- First bound the 3 expectation terms in (1):
  -- (a) `E[(1/N) ∑ d_x^2 / L * 1_typ]`: `d_x^2 = h^2 + 2 h δ_x + δ_x^2`, so `(1/N) ∑ d_x^2 / L = h^2 / L + O(C3^2)`:
  have hterm_d2 : |unifExp (fun P : PackingLevel N m =>
      if TypicalEvent h scale P then
        (((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L - h ^ 2 / L)
      else 0)| ≤ 16 * C3 ^ 2 + 1 := by
    refine (abs_unifExp_le _).trans (le_trans (unifExp_le_of_le (g := fun _ => 16 * C3 ^ 2 + 1) ?_)
      (le_of_eq (unifExp_const _)))
    intro P
    by_cases hT : TypicalEvent h scale P
    · simp only [hT, ↓reduceIte]
      have hsp : (N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2 - h ^ 2 =
          (2 * h / (N : ℝ)) * (∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) - (N : ℝ) * h) +
          (N : ℝ)⁻¹ * ∑ x : Fin N, (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 := by
        have ht : ∀ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2 =
            h ^ 2 + 2 * h * (((leaveGraph N P.1).degree x : ℝ) - h) +
            (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 := fun x => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hN_pos]; ring
      rw [← sub_div, hsp, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
      have h1 : |(2 * h / (N : ℝ)) * (∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) - (N : ℝ) * h)| ≤
          12 * h / (N : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h / (N : ℝ))]
        calc 2 * h / (N : ℝ) * |∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) - (N : ℝ) * h|
            ≤ 2 * h / (N : ℝ) * 6 := mul_le_mul_of_nonneg_left (hdeg_tot P) (by positivity)
          _ = 12 * h / (N : ℝ) := by ring
      have h2 : |(N : ℝ)⁻¹ * ∑ x : Fin N, (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2| ≤
          (scale * cSpecConst) ^ 2 * h := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
        calc (N : ℝ)⁻¹ * ∑ x : Fin N, (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2
            ≤ (N : ℝ)⁻¹ * ((scale * cSpecConst) ^ 2 * (N : ℝ) * h) :=
              mul_le_mul_of_nonneg_left hT.2.2.1 (by positivity)
          _ = (scale * cSpecConst) ^ 2 * h := by field_simp [ne_of_gt hN_pos]
      have h12 : 12 * h / (N : ℝ) ≤ L := by
        have : 12 * h / (N : ℝ) ≤ 12 := by rw [div_le_iff₀ hN_pos]; linarith
        linarith
      have hcs : (scale * cSpecConst) ^ 2 * h ≤ 16 * C3 ^ 2 * L := by
        have hc : (scale * cSpecConst) ^ 2 ≤ C3 ^ 2 := by
          dsimp only [C3]; nlinarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
        nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [hT, ↓reduceIte, abs_zero]; positivity
  -- (b) `|E[(traceA3 / (N h) - h^2 / L) * 1_typ]| ≤ 2 * cTwoAnchorConst + 10`:
  have hterm_tr : |unifExp (fun P : PackingLevel N m =>
      if TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0)| ≤
      2 * cTwoAnchorConst + 10 := by
    have htwo := prop_A11_two_anchor_tr (by omega : 100 ≤ N) hm h_own_ge1 hdeg_own
    dsimp only at htwo
    -- Split `E[f 1_typ] = E[f] - E[f 1_{¬typ}]`:
    have hsplit : unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0) =
        (unifExp (traceA3 (N := N) (i := m)) / ((N : ℝ) * h) - h ^ 2 / L) -
        unifExp (fun P : PackingLevel N m =>
          if ¬TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0) := by
      have hpt : ∀ P : PackingLevel N m,
          (if TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0) =
          (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) -
          (if ¬TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0) := fun P => by
        by_cases hT : TypicalEvent h scale P <;> simp [hT]
      simp_rw [hpt, unifExp_sub]
      congr 1

      rw [unifExp_const]
      congr 1
      unfold unifExp; rw [← Finset.sum_div]; ring
    rw [hsplit]
    have hcomp : |unifExp (fun P : PackingLevel N m =>
        if ¬TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0)| ≤ 1 := by
      have hbd : ∀ P : PackingLevel N m, ¬TypicalEvent h scale P →
          |traceA3 P / ((N : ℝ) * h) - h ^ 2 / L| ≤ (N : ℝ) ^ 3 := fun P _ => by
        have htr_nn : 0 ≤ traceA3 P := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _)) (leaveAdj_nonneg P _ _)
        have htr_le : traceA3 P ≤ (N : ℝ) ^ 3 := by
          calc traceA3 P ≤ ∑ _x : Fin N, ∑ _y : Fin N, ∑ _z : Fin N, (1 : ℝ) := by
                apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro z _
                have h1 : leaveAdj P x y ≤ 1 := by unfold leaveAdj; split_ifs <;> norm_num
                have h2 : leaveAdj P y z ≤ 1 := by unfold leaveAdj; split_ifs <;> norm_num
                have h3 : leaveAdj P x z ≤ 1 := by unfold leaveAdj; split_ifs <;> norm_num
                have h12 : leaveAdj P x y * leaveAdj P y z ≤ 1 := by
                  calc leaveAdj P x y * leaveAdj P y z ≤ 1 * 1 := mul_le_mul h1 h2 (leaveAdj_nonneg P y z) (by norm_num)
                    _ = 1 := one_mul 1
                calc leaveAdj P x y * leaveAdj P y z * leaveAdj P x z ≤ 1 * 1 :=
                      mul_le_mul h12 h3 (leaveAdj_nonneg P x z) (by norm_num)
                  _ = 1 := one_mul 1
            _ = (N : ℝ) ^ 3 := by simp [pow_three]
        have h1 : traceA3 P / ((N : ℝ) * h) ≤ (N : ℝ) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc traceA3 P ≤ (N : ℝ) ^ 3 := htr_le
            _ = (N : ℝ) ^ 2 * (N : ℝ) := by ring
            _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) * h) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (le_of_lt hN_pos) hh) (sq_nonneg _)
        have h2 : h ^ 2 / L ≤ (N : ℝ) := by
          rw [div_le_iff₀ hL_pos]
          calc h ^ 2 = h * h := sq h
            _ ≤ L * (N : ℝ) := mul_le_mul (by linarith) hh_le_N (le_of_lt hh_pos) (le_of_lt hL_pos)
            _ = (N : ℝ) * L := mul_comm _ _
        have hN_le2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
        have hN2_le3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
          calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (N : ℝ) ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            _ = (N : ℝ) ^ 3 := by ring
        rw [abs_le]; constructor <;> linarith [div_nonneg htr_nn (by positivity : 0 ≤ (N : ℝ) * h), show 0 ≤ h ^ 2 / L by positivity]
      refine (unifExp_ite_le_mul_prob _ _ (by positivity) hbd).trans ?_
      calc (N : ℝ) ^ 3 * unifProb (fun P : PackingLevel N m => ¬TypicalEvent h scale P)
          ≤ (N : ℝ) ^ 3 * (14 * (N : ℝ) ^ (-30 : ℤ)) := mul_le_mul_of_nonneg_left htyp_tail (by positivity)
        _ = 14 / (N : ℝ) ^ 27 := by
            rw [_root_.zpow_neg, show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, zpow_natCast]
            field_simp [ne_of_gt hN_pos]
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1000 : ℝ) ^ 27 ≤ (N : ℝ) ^ 27 := pow_le_pow_left₀ (by norm_num) hN1000 27
            have : (14 : ℝ) ≤ (1000 : ℝ) ^ 27 := by norm_num
            linarith
    have hmain : |unifExp (traceA3 (N := N) (i := m)) / ((N : ℝ) * h) - h ^ 2 / L| ≤
        2 * cTwoAnchorConst + 9 := by
      have hM : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p_own ^ 3 / ((N : ℝ) * h) =
          ((L - 1) / L) * (h_own ^ 3 / (L * h)) := by
        have hp : p_own = h_own / L := by dsimp only [h_own]; rw [← hL_eq]; field_simp [ne_of_gt hL_pos]; rfl
        rw [hp, ← hL_eq]; field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos, ne_of_gt hL_pos]; rw [hL_eq]; ring
      have hpart1 : |unifExp (traceA3 (N := N) (i := m)) / ((N : ℝ) * h) -
          (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p_own ^ 3 / ((N : ℝ) * h)| ≤
          2 * cTwoAnchorConst := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) * h), div_le_iff₀ (by positivity)]
        have hh_own_le : h_own ≤ 2 * h := by
          have := (abs_le.mp h_own_close).1
          have : 6 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
          linarith
        calc |unifExp (traceA3 (N := N) (i := m)) - (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p_own ^ 3|
            ≤ cTwoAnchorConst * (N : ℝ) * h_own := htwo
          _ ≤ cTwoAnchorConst * (N : ℝ) * (2 * h) :=
              mul_le_mul_of_nonneg_left hh_own_le (by positivity [cTwoAnchorConst_pos])
          _ = 2 * cTwoAnchorConst * ((N : ℝ) * h) := by ring
      have hpart2 : |((L - 1) / L) * (h_own ^ 3 / (L * h)) - h ^ 2 / L| ≤ 9 := by
        have hsp : ((L - 1) / L) * (h_own ^ 3 / (L * h)) - h ^ 2 / L =
            ((h_own ^ 3 - h ^ 3) / (L * h)) - (h_own ^ 3 / (L ^ 2 * h)) := by
          field_simp [ne_of_gt hL_pos, ne_of_gt hh_pos]; ring
        rw [hsp]
        have hh_own_le : h_own ≤ 2 * h := by
          have := (abs_le.mp h_own_close).1
          have : 6 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
          linarith
        have hh_own_nn : 0 ≤ h_own := by linarith
        have ha : |(h_own ^ 3 - h ^ 3) / (L * h)| ≤ 8 := by
          have hf : h_own ^ 3 - h ^ 3 = (h_own - h) * (h_own ^ 2 + h_own * h + h ^ 2) := by ring
          rw [hf, abs_div, abs_of_pos (by positivity : 0 < L * h), abs_mul, abs_sub_comm]
          have hq : |h_own ^ 2 + h_own * h + h ^ 2| ≤ 7 * h ^ 2 := by
            rw [abs_of_nonneg (by positivity)]; nlinarith
          calc |h - h_own| * |h_own ^ 2 + h_own * h + h ^ 2| / (L * h)
              ≤ (6 / (N : ℝ)) * (7 * h ^ 2) / (L * h) :=
                div_le_div_of_nonneg_right (mul_le_mul h_own_close hq (abs_nonneg _) (by positivity)) (by positivity)
            _ = 42 * h / ((N : ℝ) * L) := by field_simp [ne_of_gt hN_pos, ne_of_gt hL_pos, ne_of_gt hh_pos]; ring
            _ ≤ 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        have hb : |h_own ^ 3 / (L ^ 2 * h)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          have : h_own ^ 3 ≤ 8 * h ^ 3 := by
            calc h_own ^ 3 ≤ (2 * h) ^ 3 := pow_le_pow_left₀ hh_own_nn hh_own_le 3
              _ = 8 * h ^ 3 := by ring
          have h8 : 8 * h ^ 2 ≤ L ^ 2 := by nlinarith
          nlinarith
        exact (abs_sub _ _).trans (by linarith)
      have htri := abs_sub_le (unifExp (traceA3 (N := N) (i := m)) / ((N : ℝ) * h))
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p_own ^ 3 / ((N : ℝ) * h)) (h ^ 2 / L)
      rw [hM] at htri hpart1
      linarith
    exact (abs_sub _ _).trans (by linarith)
  -- (c) Signed sum `(2 / (N h^2)) * E[|∑ δ_y τ_y| 1_typ] ≤ 4 scale cSpecConst √cTauVarConst + 4`:
  have hterm_signed : |unifExp (fun P : PackingLevel N m =>
      if TypicalEvent h scale P then
        (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y
      else 0)| ≤ 4 * scale * cSpecConst * Real.sqrt cTauVarConst + 4 := by
    have htau_var := prop_A10_tau_var (by omega : 100 ≤ N) hm h_own_ge1 hdeg_own
    dsimp only at htau_var
    -- Split `τ_y = τ̄ + (τ_y - τ̄)`:
    have hpt : ∀ P : PackingLevel N m, TypicalEvent h scale P →
        |(2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y| ≤
        4 + 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
          Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2) := fun P hT => by
      have hsp : ∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y =
          avgRootTriangles P * (∑ y : Fin N, ((leaveGraph N P.1).degree y : ℝ) - (N : ℝ) * h) +
          ∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * (rootTriangles P y - avgRootTriangles P) := by
        have ht : ∀ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y =
            avgRootTriangles P * (((leaveGraph N P.1).degree y : ℝ) - h) +
            (((leaveGraph N P.1).degree y : ℝ) - h) * (rootTriangles P y - avgRootTriangles P) := fun y => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsp, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · -- Mean `τ̄ * (∑ δ_y)` part: `0 ≤ τ̄ ≤ 4 h^2`, `|∑ δ_y| ≤ 6`, divided by `N h^2` is `≤ 48 / N ≤ 4`!
        have hτ_nn : 0 ≤ avgRootTriangles P := by
          unfold avgRootTriangles traceA3
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
            Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _)) (leaveAdj_nonneg P _ _))
        have hτ_le : avgRootTriangles P ≤ 4 * h ^ 2 := by
          unfold avgRootTriangles traceA3
          have hpt_τ : ∀ x : Fin N, rootTriangles P x ≤ 4 * h ^ 2 := fun x => by
            have hdeg_le : ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h := fun v => by
              have := (le_abs_self _).trans (hT.1 v); linarith
            calc rootTriangles P x
                = ∑ y : Fin N, leaveAdj P x y * ∑ z : Fin N, leaveAdj P y z * leaveAdj P x z := by
                  unfold rootTriangles; apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]; simp only [mul_assoc]
              _ ≤ ∑ y : Fin N, leaveAdj P x y * (2 * h) := by
                  apply Finset.sum_le_sum; intro y _
                  refine mul_le_mul_of_nonneg_left ?_ (leaveAdj_nonneg P x y)
                  calc ∑ z : Fin N, leaveAdj P y z * leaveAdj P x z
                      ≤ ∑ z : Fin N, leaveAdj P y z * 1 := by
                        apply Finset.sum_le_sum; intro z _
                        exact mul_le_mul_of_nonneg_left (by unfold leaveAdj; split_ifs <;> norm_num) (leaveAdj_nonneg P y z)
                    _ = ((leaveGraph N P.1).degree y : ℝ) := by simp_rw [mul_one]; exact leaveAdj_row_sum P y
                    _ ≤ 2 * h := hdeg_le y
              _ = ((leaveGraph N P.1).degree x : ℝ) * (2 * h) := by rw [← Finset.sum_mul, leaveAdj_row_sum P x]
              _ ≤ (2 * h) * (2 * h) := mul_le_mul_of_nonneg_right (hdeg_le x) (by positivity)
              _ = 4 * h ^ 2 := by ring
          calc (N : ℝ)⁻¹ * ∑ x : Fin N, rootTriangles P x
              ≤ (N : ℝ)⁻¹ * ∑ _x : Fin N, (4 * h ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_τ x) (by positivity)
            _ = 4 * h ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [ne_of_gt hN_pos]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / ((N : ℝ) * h ^ 2)), abs_of_nonneg hτ_nn]
        calc 2 / ((N : ℝ) * h ^ 2) * (avgRootTriangles P * |∑ y : Fin N, ((leaveGraph N P.1).degree y : ℝ) - (N : ℝ) * h|)
            ≤ 2 / ((N : ℝ) * h ^ 2) * (4 * h ^ 2 * 6) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hτ_le (hdeg_tot P) (abs_nonneg _) (by positivity)) (by positivity)
          _ = 48 / (N : ℝ) := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
          _ ≤ 4 := by rw [div_le_iff₀ hN_pos]; linarith
      · -- Centered Cauchy–Schwarz part:
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / ((N : ℝ) * h ^ 2))]
        have hcs := abs_dotProduct_le_vecL2Norm (fun y : Fin N => ((leaveGraph N P.1).degree y : ℝ) - h)
          (fun y : Fin N => rootTriangles P y - avgRootTriangles P)
        have hδ_l2 : vecL2Norm (fun y : Fin N => ((leaveGraph N P.1).degree y : ℝ) - h) ≤
            scale * cSpecConst * Real.sqrt ((N : ℝ) * h) := by
          unfold vecL2Norm
          rw [← Real.sqrt_sq (by positivity [cSpecConst_pos] : 0 ≤ scale * cSpecConst * Real.sqrt ((N : ℝ) * h))]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 := hT.2.2.1; rwa [mul_assoc] at h1
        have hτ_l2 : vecL2Norm (fun y : Fin N => rootTriangles P y - avgRootTriangles P) =
            Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2) := by
          unfold vecL2Norm
          rw [← Real.sqrt_mul (le_of_lt hN_pos), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hN_pos), one_mul]
        calc 2 / ((N : ℝ) * h ^ 2) * |∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * (rootTriangles P y - avgRootTriangles P)|
            ≤ 2 / ((N : ℝ) * h ^ 2) * ((scale * cSpecConst * Real.sqrt ((N : ℝ) * h)) *
                (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2))) := by
              refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
              rw [← hτ_l2]; exact mul_le_mul_of_nonneg_right hδ_l2 (vecL2Norm_nonneg _)
          _ = 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
                Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2) := by
              rw [Real.sqrt_mul (le_of_lt hN_pos)]
              have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
              have h32 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
                rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh_pos, Real.rpow_one,
                  ← Real.sqrt_eq_rpow]
              have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hh_pos)
              have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
              rw [h32]
              have hrw : Real.sqrt (N : ℝ) * Real.sqrt h * Real.sqrt (N : ℝ) = (N : ℝ) * Real.sqrt h := by
                calc _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt h := by ring
                  _ = (N : ℝ) * Real.sqrt h := by rw [hsqN]
              calc 2 / ((N : ℝ) * h ^ 2) * (scale * cSpecConst * (Real.sqrt (N : ℝ) * Real.sqrt h) *
                    (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)))
                  = 2 / ((N : ℝ) * h ^ 2) * (scale * cSpecConst * ((Real.sqrt (N : ℝ) * Real.sqrt h * Real.sqrt (N : ℝ)) *
                    Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2))) := by ring
                _ = 2 / ((N : ℝ) * h ^ 2) * (scale * cSpecConst * ((N : ℝ) * Real.sqrt h *
                    Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2))) := by rw [hrw]
                _ = 2 * scale * cSpecConst / (h * Real.sqrt h) *
                    Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2) := by
                    have hh_sq : h ^ 2 = h * (Real.sqrt h * Real.sqrt h) := by rw [hsh]; ring
                    rw [hh_sq]; field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos, ne_of_gt hsh_pos]
    -- Average over `P` using Cauchy-Schwarz (`E[√X] ≤ √(E[X])`) on `prop_A10_tau_var`:
    have hE_sqrt : unifExp (fun P : PackingLevel N m =>
        Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)) ≤
        Real.sqrt (cTauVarConst * (h_own ^ 2 + h_own ^ 3 * p_own ^ 2)) := by
      have hcs := unifExp_cauchy_schwarz (fun _ : PackingLevel N m => (1 : ℝ))
        (fun P => Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2))
      have hL : unifExp (fun P : PackingLevel N m =>
          |1 * Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)|) =
          unifExp (fun P : PackingLevel N m =>
            Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)) := by
        apply congrArg unifExp; ext P; rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hR1 : Real.sqrt (unifExp (fun _ : PackingLevel N m => (1 : ℝ) ^ 2)) = 1 := by
        rw [show (1 : ℝ) ^ 2 = 1 by norm_num, unifExp_const, Real.sqrt_one]
      have hR2 : unifExp (fun P : PackingLevel N m =>
          (Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)) ^ 2) =
          unifExp (fun P : PackingLevel N m =>
            (N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2) := by
        apply congrArg unifExp; ext P
        exact Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [hL, hR1, one_mul, hR2] at hcs
      exact hcs.trans (Real.sqrt_le_sqrt htau_var)
    have hown_bd : h_own ^ 2 + h_own ^ 3 * p_own ^ 2 ≤ 4 * h ^ 3 := by
      have hh_own_le : h_own ≤ 1.01 * h := by
        have := (abs_le.mp h_own_close).1
        have : 6 / (N : ℝ) ≤ 0.01 := by rw [div_le_iff₀ hN_pos]; linarith
        linarith
      have hp_le : p_own ≤ 1 / 4 := by
        have hp : p_own = h_own / L := by dsimp only [h_own]; rw [← hL_eq]; field_simp [ne_of_gt hL_pos]; rfl
        rw [hp, div_le_iff₀ hL_pos]; linarith
      have hh_own_nn : 0 ≤ h_own := by linarith
      have h1 : h_own ^ 2 ≤ 2 * h ^ 2 := by nlinarith
      have h2 : h_own ^ 3 * p_own ^ 2 ≤ 2 * h ^ 3 := by
        have ha : h_own ^ 3 ≤ 2 * h ^ 3 := by
          calc h_own ^ 3 ≤ (1.01 * h) ^ 3 := pow_le_pow_left₀ hh_own_nn hh_own_le 3
            _ = 1.030301 * h ^ 3 := by ring
            _ ≤ 2 * h ^ 3 := by nlinarith [pow_pos hh_pos 3]
        have hb : p_own ^ 2 ≤ 1 := by
          have hp_nn : 0 ≤ p_own := by
            have hp : p_own = h_own / L := by dsimp only [h_own]; rw [← hL_eq]; field_simp [ne_of_gt hL_pos]; rfl
            rw [hp]; positivity
          nlinarith
        calc h_own ^ 3 * p_own ^ 2 ≤ (2 * h ^ 3) * 1 := mul_le_mul ha hb (sq_nonneg _) (by positivity)
          _ = 2 * h ^ 3 := mul_one _
      nlinarith
    calc |unifExp _|
        ≤ unifExp (fun P : PackingLevel N m =>
            if TypicalEvent h scale P then
              4 + 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
                Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)
            else 0) :=
          (abs_unifExp_le _).trans (unifExp_le_of_le fun P => by
            by_cases hT : TypicalEvent h scale P
            · simp only [hT, ↓reduceIte]; exact hpt P hT
            · simp only [hT, ↓reduceIte, abs_zero, le_rfl])
      _ ≤ unifExp (fun P : PackingLevel N m =>
            4 + 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
              Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)) :=
          unifExp_le_of_le fun P => by
            by_cases hT : TypicalEvent h scale P
            · simp only [hT, ↓reduceIte, le_rfl]
            · simp only [hT, ↓reduceIte]; positivity [cSpecConst_pos]
      _ = 4 + 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
            unifExp (fun P : PackingLevel N m =>
              Real.sqrt ((N : ℝ)⁻¹ * ∑ y : Fin N, (rootTriangles P y - avgRootTriangles P) ^ 2)) := by
          rw [unifExp_add, unifExp_const, unifExp_mul_left]
      _ ≤ 4 + 2 * scale * cSpecConst / h ^ (3 / 2 : ℝ) *
            Real.sqrt (cTauVarConst * (4 * h ^ 3)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hE_sqrt.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hown_bd (by positivity [cTauVarConst_pos]))))
            (by positivity [cSpecConst_pos]))
      _ = 4 * scale * cSpecConst * Real.sqrt cTauVarConst + 4 := by
          rw [Real.sqrt_mul (le_of_lt cTauVarConst_pos), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hrt3 : Real.sqrt (h ^ 3) = h ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hh_pos)]
            congr 1; norm_num
          rw [hrt3]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hh_pos (3 / 2 : ℝ))]; ring
  -- Part (1) follows immediately by combining `htyp_pt`, `hterm_d2`, `hterm_tr`, `hterm_signed`!
  have hpart1 : |unifExp (fun P : PackingLevel N m =>
      if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x else 0)| ≤ cΔ := by
    have hsplit : unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x else 0) =
        unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then
            ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) -
            ((((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L -
              traceA3 P / ((N : ℝ) * h) +
              (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N,
                (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y))
          else 0) +
        unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then
            (((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L - h ^ 2 / L)
          else 0) -
        unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then (traceA3 P / ((N : ℝ) * h) - h ^ 2 / L) else 0) +
        unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then
            (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N, (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y
          else 0) := by
      rw [← unifExp_add, ← unifExp_sub, ← unifExp_add]
      apply congrArg unifExp; ext P
      by_cases hT : TypicalEvent h scale P <;> simp only [hT, ↓reduceIte] <;> ring
    have herr_int : |unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then
          ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) -
          ((((N : ℝ)⁻¹ * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) ^ 2) / L -
            traceA3 P / ((N : ℝ) * h) +
            (2 / ((N : ℝ) * h ^ 2)) * ∑ y : Fin N,
              (((leaveGraph N P.1).degree y : ℝ) - h) * rootTriangles P y))
        else 0)| ≤
        (1 + 2 * kLocConst) * (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2)) := by
      refine (abs_unifExp_le _).trans (le_trans (unifExp_le_of_le (g := fun _ => _) ?_) (le_of_eq (unifExp_const _)))
      intro P; by_cases hT : TypicalEvent h scale P
      · simp only [hT, ↓reduceIte]; exact (htyp_pt P hT).2.2
      · simp only [hT, ↓reduceIte, abs_zero]; unfold kLocConst; positivity
    rw [hsplit]
    have htri : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      have h1 := abs_add_le (a + b - c) d
      have h2 := abs_sub (a + b) c
      have h3 := abs_add_le a b
      linarith
    have hle := (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add herr_int hterm_d2) hterm_tr) hterm_signed)
    have hj10 : (10 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hcoeff : 2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2) ≤
        3000 * C3 ^ 3 + 500000 * (j : ℝ) ^ 2 := by nlinarith
    have hkL : 0 ≤ 1 + 2 * kLocConst := by unfold kLocConst; norm_num
    have hmul := mul_le_mul_of_nonneg_left hcoeff hkL
    dsimp only [cΔ]; linarith
  -- Parts (2) and (3): `μ - μ_0 = -(ℓ - h) / L - Δ / s_x` via `delta_Cx_exact_identities`!
  have hμ_id : ∀ P : PackingLevel N m, TypicalEvent h scale P → ∀ x : Fin N,
      μof P x - μ0 = -(((leaveGraph N P.1).degree x : ℝ) - h) / L -
        Δof P x / (∑ a : Fin (N - 1), indS hN1 P x a) := fun P hT x => by
    have hsx_pos : 0 < ∑ a : Fin (N - 1), indS hN1 P x a := by linarith [(htyp_pt P hT).2.1 x]
    have hsum : (∑ a : Fin (N - 1), indU hN1 P x a) + (∑ a : Fin (N - 1), indS hN1 P x a) = L := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ a, indU hN1 P x a + indS hN1 P x a = 1 := fun a => by unfold indU indS; split_ifs <;> norm_num
      simp_rw [h1]; simp [L]
    have hℓ_eq : ∑ a : Fin (N - 1), indU hN1 P x a = ((leaveGraph N P.1).degree x : ℝ) := by
      have h2 : ∀ a, indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
        unfold indU leaveAdj; split_ifs <;> rfl
      simp_rw [h2, sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
      have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
      rw [leaveAdj_diag, add_zero] at hadd; rw [hadd]; exact leaveAdj_row_sum P x
    have hid := (delta_Cx_exact_identities hL_pos hh_pos hsx_pos hsum
      (Cx := ∑ a : Fin (N - 1), vecC hN1 P x h (sinkhornRule h (ambientGraphMat hN1 P x)) a)).2

    simpa only [μof, μ0, Δof, hℓ_eq] using hid
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (2): `|E[(1/N) ∑ (μ - μ_0) 1_typ]| ≤ (2 cΔ + 2000 C3^2 + 20) / L`:
    -- Split `Δ / s_x = Δ / (L - h) + Δ * (ℓ - h) / ((L - h) * s_x)`!
    have hLh_ge : L / 2 ≤ L - h := by linarith
    have hLh_pos : 0 < L - h := by linarith
    have hpt2 : ∀ P : PackingLevel N m, TypicalEvent h scale P →
        |(N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) +
          ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) / (L - h)| ≤
        (2000 * C3 ^ 2 + 20) / L := fun P hT => by
      have hrew : (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) +
          ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) / (L - h) =
          -((∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) - (N : ℝ) * h) / ((N : ℝ) * L)) -
          (N : ℝ)⁻¹ * ∑ x : Fin N,
            Δof P x * (((leaveGraph N P.1).degree x : ℝ) - h) /
              ((L - h) * (∑ a : Fin (N - 1), indS hN1 P x a)) := by
        have h1 : ∀ x : Fin N, μof P x - μ0 + Δof P x / (L - h) =
            -(((leaveGraph N P.1).degree x : ℝ) - h) / L -
            Δof P x * (((leaveGraph N P.1).degree x : ℝ) - h) /
              ((L - h) * (∑ a : Fin (N - 1), indS hN1 P x a)) := fun x => by
          rw [hμ_id P hT x]
          have hsx_pos : 0 < ∑ a : Fin (N - 1), indS hN1 P x a := by linarith [(htyp_pt P hT).2.1 x]
          have hsx_eq : ∑ a : Fin (N - 1), indS hN1 P x a = L - ((leaveGraph N P.1).degree x : ℝ) := by
            have hsum : (∑ a : Fin (N - 1), indU hN1 P x a) + (∑ a : Fin (N - 1), indS hN1 P x a) = L := by
              rw [← Finset.sum_add_distrib]
              have h1 : ∀ a, indU hN1 P x a + indS hN1 P x a = 1 := fun a => by unfold indU indS; split_ifs <;> norm_num
              simp_rw [h1]; simp [L]
            have hℓ_eq : ∑ a : Fin (N - 1), indU hN1 P x a = ((leaveGraph N P.1).degree x : ℝ) := by
              have h2 : ∀ a, indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
                unfold indU leaveAdj; split_ifs <;> rfl
              simp_rw [h2, sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
              have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
              rw [leaveAdj_diag, add_zero] at hadd; rw [hadd]; exact leaveAdj_row_sum P x
            linarith
          have hsx_ne : ∑ a : Fin (N - 1), indS hN1 P x a ≠ 0 := ne_of_gt hsx_pos
          field_simp [ne_of_gt hLh_pos, hsx_ne, ne_of_gt hL_pos]
          rw [hsx_eq]; ring
        have hLHS : (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) + ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) / (L - h) =
            (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0 + Δof P x / (L - h)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]; ring
        rw [hLHS]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hrew]
      rw [add_div, add_comm (2000 * C3 ^ 2 / L)]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) * L)]
        calc |∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) - (N : ℝ) * h| / ((N : ℝ) * L)
            ≤ 6 / ((N : ℝ) * L) := div_le_div_of_nonneg_right (hdeg_tot P) (by positivity)
          _ ≤ 20 / L := by rw [div_le_div_iff₀ (by positivity) hL_pos]; nlinarith
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        have hterm : ∀ x : Fin N,
            |Δof P x * (((leaveGraph N P.1).degree x : ℝ) - h) /
              ((L - h) * (∑ a : Fin (N - 1), indS hN1 P x a))| ≤
            (4 * 56 * C3 * Real.sqrt h / L ^ 2) * |((leaveGraph N P.1).degree x : ℝ) - h| := fun x => by
          have hsx := (htyp_pt P hT).2.1 x
          have hden : L ^ 2 / 4 ≤ (L - h) * (∑ a : Fin (N - 1), indS hN1 P x a) := by nlinarith
          have hden_pos : 0 < (L - h) * (∑ a : Fin (N - 1), indS hN1 P x a) := by linarith [sq_pos_of_pos hL_pos]
          rw [abs_div, abs_of_pos hden_pos, abs_mul]
          calc |Δof P x| * |((leaveGraph N P.1).degree x : ℝ) - h| /
                ((L - h) * (∑ a : Fin (N - 1), indS hN1 P x a))
              ≤ (56 * C3 * Real.sqrt h) * |((leaveGraph N P.1).degree x : ℝ) - h| / (L ^ 2 / 4) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ((htyp_pt P hT).1 x) (abs_nonneg _))
                  (by positivity) hden
            _ = (4 * 56 * C3 * Real.sqrt h / L ^ 2) * |((leaveGraph N P.1).degree x : ℝ) - h| := by ring
        have hcs : ∑ x : Fin N, |((leaveGraph N P.1).degree x : ℝ) - h| ≤
            scale * cSpecConst * (N : ℝ) * Real.sqrt h := by
          have h1 := abs_dotProduct_le_vecL2Norm (fun _ : Fin N => (1 : ℝ))
            (fun x => |((leaveGraph N P.1).degree x : ℝ) - h|)
          have hL' : ∑ x : Fin N, |((leaveGraph N P.1).degree x : ℝ) - h| =
              |dotProduct (fun _ : Fin N => (1 : ℝ)) (fun x => |((leaveGraph N P.1).degree x : ℝ) - h|)| := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg zero_le_one (abs_nonneg _))]
            unfold dotProduct; simp
          have h1n : vecL2Norm (fun _ : Fin N => (1 : ℝ)) = Real.sqrt (N : ℝ) := by unfold vecL2Norm; simp
          have h2n : vecL2Norm (fun x => |((leaveGraph N P.1).degree x : ℝ) - h|) ≤
              scale * cSpecConst * Real.sqrt ((N : ℝ) * h) := by
            unfold vecL2Norm; simp_rw [sq_abs]
            rw [← Real.sqrt_sq (by positivity [cSpecConst_pos] : 0 ≤ scale * cSpecConst * Real.sqrt ((N : ℝ) * h))]
            apply Real.sqrt_le_sqrt; rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h0 := hT.2.2.1; rwa [mul_assoc] at h0
          rw [hL']
          rw [h1n] at h1
          refine (h1.trans (mul_le_mul_of_nonneg_left h2n (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
          rw [Real.sqrt_mul (le_of_lt hN_pos)]
          have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
          calc Real.sqrt (N : ℝ) * (scale * cSpecConst * (Real.sqrt (N : ℝ) * Real.sqrt h))
              = scale * cSpecConst * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt h := by ring
            _ = scale * cSpecConst * (N : ℝ) * Real.sqrt h := by rw [hsqN]
        calc (N : ℝ)⁻¹ * |∑ x : Fin N, _|
            ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ((4 * 56 * C3 * Real.sqrt h / L ^ 2) * |((leaveGraph N P.1).degree x : ℝ) - h|) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hterm x))
                (by positivity)
          _ = (N : ℝ)⁻¹ * ((4 * 56 * C3 * Real.sqrt h / L ^ 2) * ∑ x : Fin N, |((leaveGraph N P.1).degree x : ℝ) - h|) := by
              rw [← Finset.mul_sum]
          _ ≤ (N : ℝ)⁻¹ * ((4 * 56 * C3 * Real.sqrt h / L ^ 2) * (scale * cSpecConst * (N : ℝ) * Real.sqrt h)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
          _ = 224 * C3 * (scale * cSpecConst) * h / L ^ 2 := by
              have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hh_pos)
              have h1 : (N : ℝ)⁻¹ * ((4 * 56 * C3 * Real.sqrt h / L ^ 2) * (scale * cSpecConst * (N : ℝ) * Real.sqrt h)) =
                  ((N : ℝ)⁻¹ * (N : ℝ)) * (224 * C3 * (scale * cSpecConst) * (Real.sqrt h * Real.sqrt h) / L ^ 2) := by ring
              rw [h1, inv_mul_cancel₀ (ne_of_gt hN_pos), one_mul, hsh]
          _ ≤ 2000 * C3 ^ 2 / L := by
              rw [div_le_div_iff₀ (by positivity) hL_pos]
              have hc : scale * cSpecConst ≤ C3 := by dsimp only [C3]; linarith
              have hhL : h ≤ L := by linarith
              nlinarith [mul_le_mul_of_nonneg_left hhL (by positivity : 0 ≤ 224 * C3 ^ 2 * L), mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 224 * C3 * h * L)]
    -- Combine `hpt2` with `hpart1 / (L - h)`:
    have hspE : unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) else 0) =
        unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then
            (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) + ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) / (L - h)
          else 0) -
        (L - h)⁻¹ * unifExp (fun P : PackingLevel N m =>
          if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x else 0) := by
      rw [← unifExp_mul_left, ← unifExp_sub]
      apply congrArg unifExp; ext P
      by_cases hT : TypicalEvent h scale P <;> simp only [hT, ↓reduceIte] <;> ring
    rw [hspE]
    have h1 : |unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then
          (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) + ((N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x) / (L - h)
        else 0)| ≤ (2000 * C3 ^ 2 + 20) / L :=
      (abs_unifExp_le _).trans (le_trans (unifExp_le_of_le (g := fun _ => (2000 * C3 ^ 2 + 20) / L) fun P => by
        by_cases hT : TypicalEvent h scale P
        · simp only [hT, ↓reduceIte]; exact hpt2 P hT
        · simp only [hT, ↓reduceIte, abs_zero]; positivity) (le_of_eq (unifExp_const _)))
    have h2 : |(L - h)⁻¹ * unifExp (fun P : PackingLevel N m =>
        if TypicalEvent h scale P then (N : ℝ)⁻¹ * ∑ x : Fin N, Δof P x else 0)| ≤ 2 * cΔ / L := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hLh_pos)]
      calc (L - h)⁻¹ * |unifExp _| ≤ (L / 2)⁻¹ * cΔ :=
            mul_le_mul (inv_anti₀ (by positivity) hLh_ge) hpart1 (abs_nonneg _) (by positivity)
        _ = 2 * cΔ / L := by field_simp [ne_of_gt hL_pos]
    exact (abs_sub _ _).trans (by linarith [show (2000 * C3 ^ 2 + 20) / L + 2 * cΔ / L = (2 * cΔ + 2000 * C3 ^ 2 + 20) / L by ring])
  · -- Part (3): second moment `(μ - μ_0)^2 ≤ 2 ((ℓ - h)^2 / L^2 + Δ^2 / (L/2)^2)`:
    refine (unifExp_le_of_le (g := fun _ => (2 * (scale * cSpecConst) ^ 2 + 8 * (56 * C3) ^ 2) * h / L ^ 2) ?_).trans
      (le_of_eq (unifExp_const _))
    intro P
    by_cases hT : TypicalEvent h scale P
    · simp only [hT, ↓reduceIte]
      have hpt3 : ∀ x : Fin N, (μof P x - μ0) ^ 2 ≤
          2 * (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 / L ^ 2 +
          8 * (56 * C3) ^ 2 * h / L ^ 2 := fun x => by
        rw [hμ_id P hT x]
        have hsq : (-(((leaveGraph N P.1).degree x : ℝ) - h) / L -
            Δof P x / (∑ a : Fin (N - 1), indS hN1 P x a)) ^ 2 ≤
            2 * ((((leaveGraph N P.1).degree x : ℝ) - h) / L) ^ 2 +
            2 * (Δof P x / (∑ a : Fin (N - 1), indS hN1 P x a)) ^ 2 := by
          rw [neg_div]
          nlinarith [sq_nonneg ((((leaveGraph N P.1).degree x : ℝ) - h) / L -
            Δof P x / (∑ a : Fin (N - 1), indS hN1 P x a))]
        refine hsq.trans (add_le_add (by rw [div_pow]; ring_nf; exact le_rfl) ?_)
        have hsx := (htyp_pt P hT).2.1 x
        have hΔ := (htyp_pt P hT).1 x
        rw [div_pow]
        have hnum : Δof P x ^ 2 ≤ (56 * C3) ^ 2 * h := by
          rw [← sq_abs (Δof P x)]
          calc |Δof P x| ^ 2 ≤ (56 * C3 * Real.sqrt h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔ 2
            _ = (56 * C3) ^ 2 * (Real.sqrt h) ^ 2 := by ring
            _ = (56 * C3) ^ 2 * h := by rw [Real.sq_sqrt (le_of_lt hh_pos)]
        have hden : (L / 2) ^ 2 ≤ (∑ a : Fin (N - 1), indS hN1 P x a) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsx 2
        calc 2 * (Δof P x ^ 2 / (∑ a : Fin (N - 1), indS hN1 P x a) ^ 2)
            ≤ 2 * (((56 * C3) ^ 2 * h) / (L / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) (by norm_num)
          _ = 8 * (56 * C3) ^ 2 * h / L ^ 2 := by field_simp [ne_of_gt hL_pos]; ring
      calc (N : ℝ)⁻¹ * ∑ x : Fin N, (μof P x - μ0) ^ 2
          ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, (2 * (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 / L ^ 2 +
              8 * (56 * C3) ^ 2 * h / L ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt3 x) (by positivity)
        _ = (2 / ((N : ℝ) * L ^ 2)) * (∑ x : Fin N, (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2) +
            8 * (56 * C3) ^ 2 * h / L ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h1 : ∑ x : Fin N, 2 * (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 / L ^ 2 =
                (2 / L ^ 2) * ∑ x : Fin N, (((leaveGraph N P.1).degree x : ℝ) - h) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
            rw [h1]; field_simp [ne_of_gt hN_pos, ne_of_gt hL_pos]
        _ ≤ (2 / ((N : ℝ) * L ^ 2)) * ((scale * cSpecConst) ^ 2 * (N : ℝ) * h) +
            8 * (56 * C3) ^ 2 * h / L ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hT.2.2.1 (by positivity)) le_rfl
        _ = (2 * (scale * cSpecConst) ^ 2 + 8 * (56 * C3) ^ 2) * h / L ^ 2 := by
            field_simp [ne_of_gt hN_pos, ne_of_gt hL_pos]
    · simp only [hT, ↓reduceIte]; positivity [cSpecConst_pos]

end StsE2E
