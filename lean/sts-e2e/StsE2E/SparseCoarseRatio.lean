module

public import StsE2E.CoarseLevelRatio

/-!
# Walk Expansions, Full Simplicity, and Coarse Consecutive Level Ratio (`StsE2E.SparseCoarseRatio`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Completes Paper 18 v3 Appendix A.3 (`prop:app-block-exp`(iii), `prop:app-simplicity`(ii)–(iii),
`lem:app-exceptional-out`(ii), `prop:app-coarse-ratio`):
- Canonical deterministic ambient-graph Sinkhorn rule `sinkhornValidRule` & `sinkhornRule`.
- Adjusted transition operator `matTStar`, telescoping `T_x → T_{x,*}` replacement cost
  (`matTStar_sub_matT_pow_bound`), and general two-subspace block expansion
  (`matTStar_block_expansion`) — reused directly in Appendix A.4 (`SparseLevelRatio`) and
  Section 6 (`SinkhornPinning`, Lemma 6.3 / 6.4).
- Specialized forward & reverse walk expansions (`prop_A17_fwd_expansion`, `prop_A17_rev_expansion`),
  retaining the exact mixed term `-2 f̄_S μ^{j-1} q^T P_x u_S / h`.
- Complete path simplicity bounds (`prop_A18_fwd_simplicity`, `prop_A18_rev_simplicity`) covering
  equal ends and all four repeated-pair cases (gap 1 impossible, gap 2 via local return &
  deterministic root average, gaps `3 ≤ g < j/3` and `g ≥ j/3` via `lemma_A16_entrywise_mixing`).
- **Proposition A.20 (`prop_A20_coarse_ratio`):** On the enlarged range `(1/2) N^{κ₀} ≤ h ≤ L / 8`,
  nonemptiness propagates (`Ω_i ≠ ∅ ⇒ Ω_{i+1} ≠ ∅`) and `|q_i - 1| ≤ C / h`, together with full
  downward induction from `i = 0` via `prop_4_2_dense_ratio` (`packingLevel_nonempty_enlarged`).
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

/-! ### Part 1: Canonical Deterministic Ambient-Graph Sinkhorn Rule -/

/-- Canonical validity predicate for an ambient graph matrix `G` at mean degree `h`:
    there exists a unique fixed point `f ∈ [1/2, 2]^L` of `f ⊙ ((h⁻¹ G) f) = 1`. -/
def sinkhornValidRule {L : ℕ} (h : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) : Prop :=
  ∃! f : Fin L → ℝ, (∀ a, (1 / 2 : ℝ) ≤ f a ∧ f a ≤ 2) ∧
    (∀ a, f a * ((h⁻¹ • G).mulVec f) a = 1)

/-- Canonical deterministic Sinkhorn multiplier rule depending solely on `h` and `G`. -/
noncomputable def sinkhornRule {L : ℕ} (h : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) : Fin L → ℝ := by
  classical
  exact if hv : sinkhornValidRule h G then hv.choose else fun _ => 1

lemma sinkhornRule_spec {L : ℕ} {h : ℝ} {G : Matrix (Fin L) (Fin L) ℝ}
    (hv : sinkhornValidRule h G) :
    (∀ a, (1 / 2 : ℝ) ≤ sinkhornRule h G a ∧ sinkhornRule h G a ≤ 2) ∧
    (∀ a, sinkhornRule h G a * ((h⁻¹ • G).mulVec (sinkhornRule h G)) a = 1) := by
  classical
  unfold sinkhornRule
  simp only [hv, ↓reduceDIte]
  exact hv.choose_spec.1

lemma sinkhornRule_eq_unique {L : ℕ} {h : ℝ} {G : Matrix (Fin L) (Fin L) ℝ}
    (hv : sinkhornValidRule h G) {f : Fin L → ℝ}
    (hfb : ∀ a, (1 / 2 : ℝ) ≤ f a ∧ f a ≤ 2)
    (hfe : ∀ a, f a * ((h⁻¹ • G).mulVec f) a = 1) :
    sinkhornRule h G = f := by
  classical
  unfold sinkhornRule
  simp only [hv, ↓reduceDIte]
  exact (hv.choose_spec.2 f ⟨hfb, hfe⟩).symm

/-- On any `TypicalEvent h scale P` meeting the hypotheses of `prop_A13_ambient_sinkhorn`,
    `ambientGraphMat hN1 P x` is Sinkhorn-valid and `sinkhornRule` returns `1 + u`! -/
lemma sinkhornValid_of_typical {N i j : ℕ} (hN : 100 ≤ N) (hj : 1 ≤ j)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ (N : ℝ)) (hscale : 1 ≤ scale)
    {P : PackingLevel N i} (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (x : Fin N)
    (hε4 : (scale * cSpecConst + 3) / Real.sqrt h ≤ 1 / 4)
    (hj_small : 2 * (j : ℝ) *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) +
        2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ≤ 1 / 2)
    (htail : Real.sqrt ((N - 1 : ℕ) : ℝ) * (2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1) :
    let hN1 : 1 ≤ N := by omega
    let Gx := ambientGraphMat hN1 P x
    let C3 := scale * cSpecConst + 3
    let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
    let δ_off : Fin (N - 1) → ℝ := fun a =>
      (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h) / h
    sinkhornValidRule h Gx ∧
    (let u : Fin (N - 1) → ℝ := fun a => sinkhornRule h Gx a - 1
     vecInfNorm u ≤ 42 * (j : ℝ) * η ∧
     (∀ a, (1 / 2 : ℝ) ≤ 1 + u a ∧ 1 + u a ≤ 2) ∧
     (∀ a, (1 + u a) * ((ambientKernel hN1 P x h).mulVec (fun b => 1 + u b)) a = 1) ∧
     vecL2Norm u ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) ∧
     vecL2Norm (u + δ_off) ≤
       (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
         Real.sqrt (N : ℝ) / h ∧
     vecL1Norm (u + δ_off) ≤ 500 * C3 ^ 3 * (N : ℝ) / h ∧
     matOpNorm (scaledW hN1 P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ 28 * C3 / Real.sqrt h) := by
  intro hN1 Gx C3 η δ_off
  obtain ⟨_, _, _, _, _, _, u, _, _, hu_inf, hf_b, hf_e, hf_u, hu_l2, hud_l2, hud_l1, hW_op⟩ :=
    prop_A13_ambient_sinkhorn hN hj hh hh_le hscale hT hdeg_sum_tot hdeg_small x hε4 hj_small htail hcontr
  have hval : sinkhornValidRule h Gx := by
    refine ⟨fun a => 1 + u a, ⟨hf_b, hf_e⟩, fun f ⟨hfb, hfe⟩ => ?_⟩
    exact hf_u f (fun a => by linarith [(hfb a).1]) hfe
  have hrule : sinkhornRule h Gx = fun a => 1 + u a := sinkhornRule_eq_unique hval hf_b hf_e
  have hu_eq : (fun a => sinkhornRule h Gx a - 1) = u := by
    ext a; rw [congrFun hrule a]; ring
  have h1u_eq : (fun a => 1 + (sinkhornRule h Gx a - 1)) = (fun a => 1 + u a) := by
    ext a; rw [congrFun hrule a]; ring
  refine ⟨hval, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hu_eq]
  · intro a; rw [congrFun h1u_eq a]; exact hf_b a
  · intro a; rw [congrFun h1u_eq a, h1u_eq]; exact hf_e a
  · rwa [hu_eq]
  · rwa [hu_eq]
  · rwa [hu_eq]
  · rw [h1u_eq]; exact hW_op

/-! ### Part 2: Adjusted Operator `matTStar`, Telescoping Replacement, and Block Expansion -/

/-- Exact diagonal-adjusted restricted transition matrix `T_{x,*} = T_x + diag(r_* 1_S - e_x)`. -/
noncomputable def matTStar {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) (r_star : ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  let Tx := matT hN P x h f
  let c := vecC hN P x h f
  let ex : Fin (N - 1) → ℝ := fun a =>
    (Tx.mulVec (indS hN P x)) a - indS hN P x a * ((1 - 1 / h) - c a)
  Tx + Matrix.diagonal (fun a => indS hN P x a * (r_star - ex a))

/-- Cauchy–Schwarz helper for `dotProduct` and `vecL2Norm`. -/
lemma abs_dotProduct_le_vecL2Norm {m : ℕ} (u v : Fin m → ℝ) :
    |dotProduct u v| ≤ vecL2Norm u * vecL2Norm v := by
  unfold dotProduct
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun i => |u i|) (fun i => |v i|)
  simp_rw [sq_abs] at h1
  have h2 : |∑ i : Fin m, u i * v i| ≤ ∑ i : Fin m, |u i| * |v i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
  have hsq : |∑ i : Fin m, u i * v i| ^ 2 ≤ (vecL2Norm u * vecL2Norm v) ^ 2 := by
    rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
  nlinarith [abs_nonneg (∑ i : Fin m, u i * v i), mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v)]

/-- Hölder `(ℓ¹, ℓ^∞)` bound for `dotProduct`. -/
lemma abs_dotProduct_le_l1_inf {m : ℕ} (u v : Fin m → ℝ) :
    |dotProduct u v| ≤ vecL1Norm u * vecInfNorm v := by
  unfold dotProduct vecL1Norm
  calc |∑ i : Fin m, u i * v i|
      ≤ ∑ i : Fin m, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |u i| * |v i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin m, |u i| * vecInfNorm v :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le_vecInfNorm v i) (abs_nonneg _)
    _ = (∑ i : Fin m, |u i|) * vecInfNorm v := (Finset.sum_mul _ _ _).symm

/-- Telescoping matrix power difference in `matInfNorm`:
    if `matInfNorm A ≤ B`, `matInfNorm A₀ ≤ B` (`1 ≤ B`), and `matInfNorm (A - A₀) ≤ d`,
    then `matInfNorm (A^m - A₀^m) ≤ m * d * B^(m - 1)` for all `m ≥ 1`! -/
lemma matInfNorm_pow_sub_pow_le {L : ℕ} (A A₀ : Matrix (Fin L) (Fin L) ℝ)
    {B d : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hA : matInfNorm A ≤ B) (hA₀ : matInfNorm A₀ ≤ B)
    (hdiff : matInfNorm (A - A₀) ≤ d) :
    ∀ m : ℕ, matInfNorm (A ^ m - A₀ ^ m) ≤ (m : ℝ) * d * B ^ m := by
  have hB_nn : 0 ≤ B := by linarith
  have hpow_le : ∀ (X : Matrix (Fin L) (Fin L) ℝ) (k : ℕ), matInfNorm X ≤ B →
      matInfNorm (X ^ k) ≤ B ^ k := fun X k hX =>
    (matInfNorm_pow_le X k).trans (pow_le_pow_left₀ (matInfNorm_nonneg X) hX k)
  have htri : ∀ X Y : Matrix (Fin L) (Fin L) ℝ, matInfNorm (X + Y) ≤ matInfNorm X + matInfNorm Y := fun X Y => by
    refine matInfNorm_le (add_nonneg (matInfNorm_nonneg X) (matInfNorm_nonneg Y)) fun i => ?_
    have hX : ∑ j : Fin L, |X i j| ≤ matInfNorm X := by
      unfold matInfNorm; rw [dite_eq_left_of_eq_true (eq_true (Fin.pos i))]
      exact Finset.le_sup' (fun r : Fin L => ∑ j : Fin L, |X r j|) (Finset.mem_univ i)
    have hY : ∑ j : Fin L, |Y i j| ≤ matInfNorm Y := by
      unfold matInfNorm; rw [dite_eq_left_of_eq_true (eq_true (Fin.pos i))]
      exact Finset.le_sup' (fun r : Fin L => ∑ j : Fin L, |Y r j|) (Finset.mem_univ i)
    calc ∑ j : Fin L, |(X + Y) i j|
        ≤ ∑ j : Fin L, (|X i j| + |Y i j|) := Finset.sum_le_sum fun j _ => abs_add_le (X i j) (Y i j)
      _ = (∑ j : Fin L, |X i j|) + (∑ j : Fin L, |Y i j|) := Finset.sum_add_distrib
      _ ≤ matInfNorm X + matInfNorm Y := add_le_add hX hY
  intro m; induction m with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]
    exact matInfNorm_le le_rfl fun i => by simp
  | succ k ih =>
    have hsplit : A ^ (k + 1) - A₀ ^ (k + 1) = (A - A₀) * A ^ k + A₀ * (A ^ k - A₀ ^ k) := by
      rw [pow_succ', pow_succ', Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have h1 : matInfNorm ((A - A₀) * A ^ k) ≤ d * B ^ k :=
      (matInfNorm_mul_le _ _).trans (mul_le_mul hdiff (hpow_le A k hA) (matInfNorm_nonneg _) hd)
    have h2 : matInfNorm (A₀ * (A ^ k - A₀ ^ k)) ≤ B * ((k : ℝ) * d * B ^ k) :=
      (matInfNorm_mul_le _ _).trans (mul_le_mul hA₀ ih (matInfNorm_nonneg _) hB_nn)
    have h1' : d * B ^ k ≤ d * B ^ (k + 1) := by
      have hBk : 0 ≤ B ^ k := pow_nonneg hB_nn k
      rw [pow_succ, ← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hd hBk) hB
    have h2' : B * ((k : ℝ) * d * B ^ k) = (k : ℝ) * d * B ^ (k + 1) := by rw [pow_succ]; ring
    calc matInfNorm ((A - A₀) * A ^ k + A₀ * (A ^ k - A₀ ^ k))
        ≤ matInfNorm ((A - A₀) * A ^ k) + matInfNorm (A₀ * (A ^ k - A₀ ^ k)) := htri _ _
      _ ≤ d * B ^ (k + 1) + (k : ℝ) * d * B ^ (k + 1) := add_le_add (h1.trans h1') (h2.trans_eq h2')
      _ = ((k + 1 : ℕ) : ℝ) * d * B ^ (k + 1) := by push_cast; ring

/-- **Telescoping `T_x → T_{x,*}` Replacement Cost (`lemma_A16_replacement_cost`):**
    On any valid ambient graph with `f = 1 + u`, `0 ≤ f`, `W_x 1 = 1`, `‖u‖_∞ ≤ r_u ≤ 1`, and
    `r_* = 3 * r_u / h`:
    for ANY `m : ℕ` and ANY vectors `v, w : Fin (N - 1) → ℝ`:
    `|v^T P_x ((T_{x,*} P_x)^m - (T_x P_x)^m) w| ≤ 2 * m * r_* * (1 + 2 * r_*)^m * ‖v‖_1 * ‖w‖_∞`! -/
theorem matTStar_sub_matT_pow_bound {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_nn : ∀ a, 0 ≤ 1 + u a)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (m : ℕ) (v w : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h f
    let Tst := matTStar hN1 P x h f r_star
    |dotProduct v ((Px * (Tst * Px) ^ m).mulVec w) -
      dotProduct v ((Px * (Tx * Px) ^ m).mulVec w)| ≤
      2 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m * vecL1Norm v * vecInfNorm w := by
  intro hN1 f r_star Px Tx Tst
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hex_inf := (lemma_A16_row_sums hN P x hh u hru hru1 hδW hf_eq hW_spec hs_pos).2.2
  -- Show `matInfNorm Px ≤ 1`, `matInfNorm Tx ≤ 1`, `matInfNorm (Tst - Tx) ≤ 2 * r_star`!
  have hPx_inf : matInfNorm Px ≤ 1 := by
    refine matInfNorm_le (by norm_num) fun a => ?_
    have hnn : ∑ b : Fin (N - 1), |Px a b| = ∑ b : Fin (N - 1), Px a b :=
      Finset.sum_congr rfl fun b _ => abs_of_nonneg (linkMatEntry_nonneg P x _ _)
    rw [hnn, linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
  have hW_row : ∀ a : Fin (N - 1), ∑ b : Fin (N - 1), scaledW hN1 P x h f a b = 1 := fun a => by
    have h1 := hf_eq a
    change (1 + u a) * ∑ b : Fin (N - 1), ambientKernel hN1 P x h a b * (1 + u b) = 1 at h1
    rw [Finset.mul_sum] at h1; rw [← h1]
    apply Finset.sum_congr rfl; intro b _; simp only [scaledW, Matrix.of_apply, f]; ring
  have hW_nn : ∀ a b, 0 ≤ scaledW hN1 P x h f a b := fun a b => by
    simp only [scaledW, Matrix.of_apply, f]
    exact mul_nonneg (mul_nonneg (hf_nn a) (ambientKernel_nonneg hN1 P x (le_of_lt hh) a b)) (hf_nn b)
  have hTx_inf : matInfNorm Tx ≤ 1 := by
    refine matInfNorm_le (by norm_num) fun a => ?_
    calc ∑ b : Fin (N - 1), |Tx a b|
        ≤ ∑ b : Fin (N - 1), scaledW hN1 P x h f a b := Finset.sum_le_sum fun b _ => by
          have hnn : 0 ≤ Tx a b := by
            simp only [Tx, matT, Matrix.of_apply]
            have h1 : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
            have h2 : 0 ≤ indS hN1 P x b := by unfold indS; split_ifs <;> norm_num
            have h3 : 0 ≤ 1 - linkMatOff hN1 P x a b := by
              simp only [linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (hW_nn a b)
          rw [abs_of_nonneg hnn]
          simp only [Tx, matT, Matrix.of_apply]
          have hle1 : indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) ≤ 1 := by
            unfold indS linkMatOff linkMatEntry; simp only [Matrix.of_apply]; split_ifs <;> norm_num
          nlinarith [hW_nn a b]
      _ = 1 := hW_row a
  have hdiff_inf : matInfNorm (Tst - Tx) ≤ 2 * r_star := by
    have hsub : Tst - Tx = Matrix.diagonal (fun a => indS hN1 P x a *
        (r_star - ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)))) := by
      dsimp only [Tst, matTStar]; abel
    rw [hsub]
    refine matInfNorm_le (by positivity) fun a => ?_
    rw [Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq, abs_mul]
      have hS_le : |indS hN1 P x a| ≤ 1 := by unfold indS; split_ifs <;> norm_num
      have hex_a : |(Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)| ≤ r_star :=
        (abs_le_vecInfNorm _ a).trans hex_inf
      have hsub_le : |r_star - ((Tx.mulVec (indS hN1 P x)) a -
          indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a))| ≤ 2 * r_star := by
        have := abs_sub r_star ((Tx.mulVec (indS hN1 P x)) a -
          indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a))
        rw [abs_of_nonneg hrs_nn] at this; linarith
      exact (mul_le_mul hS_le hsub_le (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · intro b _ hba; rw [Matrix.diagonal_apply_ne _ hba.symm, abs_zero]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hTP_inf : matInfNorm (Tx * Px) ≤ 1 + 2 * r_star :=
    (matInfNorm_mul_le Tx Px).trans (by nlinarith [hTx_inf, hPx_inf, matInfNorm_nonneg Tx, matInfNorm_nonneg Px])
  have hTstP_diff : matInfNorm (Tst * Px - Tx * Px) ≤ 2 * r_star := by
    rw [← Matrix.sub_mul]
    exact (matInfNorm_mul_le _ _).trans
      (by nlinarith [hdiff_inf, hPx_inf, matInfNorm_nonneg (Tst - Tx), matInfNorm_nonneg Px])
  have hTstP_inf : matInfNorm (Tst * Px) ≤ 1 + 2 * r_star := by
    have hsplit : Tst * Px = Tx * Px + (Tst * Px - Tx * Px) := by abel
    rw [hsplit]
    refine matInfNorm_le (by linarith) fun a => ?_
    have h1 : ∑ b : Fin (N - 1), |(Tx * Px) a b| ≤ 1 := by
      have hm := (matInfNorm_mul_le Tx Px).trans
        (by nlinarith [hTx_inf, hPx_inf, matInfNorm_nonneg Tx, matInfNorm_nonneg Px] : matInfNorm Tx * matInfNorm Px ≤ 1)
      have hrow : ∑ b : Fin (N - 1), |(Tx * Px) a b| ≤ matInfNorm (Tx * Px) := by
        unfold matInfNorm; rw [dite_eq_left_of_eq_true (eq_true (Fin.pos a))]
        exact Finset.le_sup' (fun r : Fin (N - 1) => ∑ b : Fin (N - 1), |(Tx * Px) r b|) (Finset.mem_univ a)
      linarith
    have h2 : ∑ b : Fin (N - 1), |(Tst * Px - Tx * Px) a b| ≤ 2 * r_star := by
      have hrow : ∑ b : Fin (N - 1), |(Tst * Px - Tx * Px) a b| ≤ matInfNorm (Tst * Px - Tx * Px) := by
        unfold matInfNorm; rw [dite_eq_left_of_eq_true (eq_true (Fin.pos a))]
        exact Finset.le_sup' (fun r : Fin (N - 1) => ∑ b : Fin (N - 1), |(Tst * Px - Tx * Px) r b|) (Finset.mem_univ a)
      linarith
    calc ∑ b : Fin (N - 1), |(Tx * Px + (Tst * Px - Tx * Px)) a b|
        ≤ ∑ b : Fin (N - 1), (|(Tx * Px) a b| + |(Tst * Px - Tx * Px) a b|) :=
          Finset.sum_le_sum fun b _ => abs_add_le _ _
      _ = (∑ b, |(Tx * Px) a b|) + (∑ b, |(Tst * Px - Tx * Px) a b|) := Finset.sum_add_distrib
      _ ≤ 1 + 2 * r_star := add_le_add h1 h2
  have hpow_diff := matInfNorm_pow_sub_pow_le (Tst * Px) (Tx * Px) (B := 1 + 2 * r_star) (d := 2 * r_star)
    (by linarith) (by linarith) hTstP_inf hTP_inf hTstP_diff m
  have hrew : dotProduct v ((Px * (Tst * Px) ^ m).mulVec w) - dotProduct v ((Px * (Tx * Px) ^ m).mulVec w) =
      dotProduct v ((Px * ((Tst * Px) ^ m - (Tx * Px) ^ m)).mulVec w) := by
    rw [Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]
  rw [hrew]
  have hM_inf : matInfNorm (Px * ((Tst * Px) ^ m - (Tx * Px) ^ m)) ≤
      2 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m := by
    calc matInfNorm (Px * ((Tst * Px) ^ m - (Tx * Px) ^ m))
        ≤ matInfNorm Px * matInfNorm ((Tst * Px) ^ m - (Tx * Px) ^ m) := matInfNorm_mul_le _ _
      _ ≤ 1 * ((m : ℝ) * (2 * r_star) * (1 + 2 * r_star) ^ m) :=
          mul_le_mul hPx_inf hpow_diff (matInfNorm_nonneg _) (by norm_num)
      _ = 2 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m := by ring
  calc |dotProduct v ((Px * ((Tst * Px) ^ m - (Tx * Px) ^ m)).mulVec w)|
      ≤ vecL1Norm v * vecInfNorm ((Px * ((Tst * Px) ^ m - (Tx * Px) ^ m)).mulVec w) :=
        abs_dotProduct_le_l1_inf _ _
    _ ≤ vecL1Norm v * (matInfNorm (Px * ((Tst * Px) ^ m - (Tx * Px) ^ m)) * vecInfNorm w) :=
        mul_le_mul_of_nonneg_left (vecInfNorm_mulVec_le _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ vecL1Norm v * ((2 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m) * vecInfNorm w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_inf (vecInfNorm_nonneg w))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = 2 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m * vecL1Norm v * vecInfNorm w := by ring

set_option maxHeartbeats 400000 in
/-- **General Two-Subspace Block Expansion of `v^T P_x (T_{x,*} P_x)^k w` (`matTStar_block_expansion`):**
    Instantiates `two_subspace_block_expansion` to `M = T_{x,*} P_x` on `span(e_0) ⊕ e_0^⊥ ⊆ ℝ^{S_x}`,
    giving the exact leading `(1,1)` scalar term, exact leading `(1,2) + (2,1)` mixed terms, and
    sharp remainder bounds for ANY pair of vectors `v, w` supported on `S_x`!
    This single theorem powers `F^{fwd}_x`, `F^{rev}_x`, `F^{eq}_x`, `S_x(g, v)`, AND Section 6! -/
theorem matTStar_block_expansion {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 1 ≤ h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a) (hf_hi : ∀ a, 1 + u a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (m : ℕ)
    (hα_lo : (1 / 2 : ℝ) ≤ (1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a)) + 3 * r_u / h)
    (hα_hi : (1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a)) + 3 * r_u / h ≤ 2)
    (hβ_le : δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8)
    (hγ_small : 4 * (m : ℝ) * (δ_W * Real.sqrt (∑ a, indU (by omega) P x a) /
        Real.sqrt (∑ a, indS (by omega) P x a)) ^ 2 ≤ 1 / 4)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (v w : Fin (N - 1) → ℝ)
    (hv_supp : ∀ a, indS (by omega) P x a = 0 → v a = 0)
    (hw_supp : ∀ a, indS (by omega) P x a = 0 → w a = 0) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P x
    let Tst := matTStar hN1 P x h f r_star
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    let c := vecC hN1 P x h f
    let Cx : ℝ := ∑ a : Fin (N - 1), c a
    let q : Fin (N - 1) → ℝ := fun a => c a - (Cx / sx) * indS hN1 P x a
    let α : ℝ := 1 - 1 / h - Cx / sx + r_star
    let γ : ℝ := δ_W * Real.sqrt ℓ / Real.sqrt sx
    let β : ℝ := δ_W + 4 / h + 2 * r_star
    let sv : ℝ := ∑ a : Fin (N - 1), v a
    let sw : ℝ := ∑ a : Fin (N - 1), w a
    let v_perp : Fin (N - 1) → ℝ := fun a => v a - (sv / sx) * indS hN1 P x a
    let w_perp : Fin (N - 1) → ℝ := fun a => w a - (sw / sx) * indS hN1 P x a
    |dotProduct v ((Px * (Tst * Px) ^ k).mulVec w) -
      ((sv * sw / sx) * α ^ k -
        (α ^ (k - 1) / sx) * (sv * dotProduct q (Px.mulVec w_perp) + sw * dotProduct q (Px.mulVec v_perp)))| ≤
      (4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1)) * (|sv| * |sw| / sx) +
      ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) *
        (|sv| / Real.sqrt sx * vecL2Norm w_perp + |sw| / Real.sqrt sx * vecL2Norm v_perp) +
      (β ^ k + 8 * γ ^ 2 * α ^ (k - 1)) * vecL2Norm v_perp * vecL2Norm w_perp := by
  intro hN1 f r_star Px Tst ℓ sx c Cx q α γ β sv sw v_perp w_perp
  have hh_pos : 0 < h := by linarith
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hsx_pos : 0 < sx := hs_pos
  have hssx_pos : 0 < Real.sqrt sx := Real.sqrt_pos.mpr hsx_pos
  have hℓ_nn : 0 ≤ ℓ := Finset.sum_nonneg fun a _ => by unfold indU; split_ifs <;> norm_num
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hS_sq : ∀ a, indS hN1 P x a * indS hN1 P x a = indS hN1 P x a := fun a => by
    unfold indS; split_ifs <;> norm_num
  have hS_mul_v : ∀ a, indS hN1 P x a * v a = v a := fun a => by
    unfold indS; split_ifs with hadj
    · rw [zero_mul, hv_supp a (by unfold indS; rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)])]
    · rw [one_mul]
  have hS_mul_w : ∀ a, indS hN1 P x a * w a = w a := fun a => by
    unfold indS; split_ifs with hadj
    · rw [zero_mul, hw_supp a (by unfold indS; rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)])]
    · rw [one_mul]
  -- Define `e0 = indS / √sx`, `P0 = e0 e0ᵀ`, `Pperp = diag(indS) - P0`, `M = Tst * Px`!
  let e0 : Fin (N - 1) → ℝ := fun a => indS hN1 P x a / Real.sqrt sx
  let P0 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.of fun a b => e0 a * e0 b
  let DS : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.diagonal (indS hN1 P x)
  let Pperp : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := DS - P0
  let M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Tst * Px
  -- Verify `Px` is a symmetric orthogonal involution on `S_x` (`Px * Px = DS`, `Px * DS = Px`, `Px.mulVec e0 = e0`):
  have hPx_sym : Pxᵀ = Px := linkMatOff_symm hN1 P x
  have hPx_indS : Px.mulVec (indS hN1 P x) = indS hN1 P x := by
    ext a
    change ∑ b : Fin (N - 1), Px a b * indS hN1 P x b = indS hN1 P x a
    have ht : ∀ b, Px a b * indS hN1 P x b = Px a b := fun b => by
      by_cases hadj : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
      · have hbS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x b) := fun h =>
          h.2 _ hadj.2.2.2 ⟨by simp, by simp⟩
        have hb1 : indS hN1 P x b = 1 := by unfold indS; rw [ite_eq_right_of_eq_false _ _ (eq_false hbS)]
        rw [hb1, mul_one]
      · have h0 : Px a b = 0 := by simp [Px, linkMatOff, linkMatEntry, hadj]
        rw [h0, zero_mul]
    simp_rw [ht]; exact linkMatOff_row_sum hN1 P x a
  have hPx_e0 : Px.mulVec e0 = e0 := by
    have he : e0 = (Real.sqrt sx)⁻¹ • indS hN1 P x := by
      ext a; simp [e0, div_eq_inv_mul]
    rw [he, Matrix.mulVec_smul, hPx_indS]
  have hPx_sq : Px * Px = DS := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [DS, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst a
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have ht : ∀ k : Fin (N - 1), Px b k * Px k b = Px b k := fun k => by
        rw [show Px k b = Px b k from congrFun (congrFun hPx_sym b) k]
        simp only [Px, linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
      simp_rw [ht]; exact linkMatOff_row_sum hN1 P x b
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
      apply Finset.sum_eq_zero; intro k _
      by_cases h1 : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x k)
      · have h2 : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x k) (offRoot hN1 x b) := fun hkb =>
          hab (offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 h1.symm hkb))
        have h0 : Px k b = 0 := by simp [Px, linkMatOff, linkMatEntry, h2]
        rw [h0, mul_zero]
      · have h0 : Px a k = 0 := by simp [Px, linkMatOff, linkMatEntry, h1]
        rw [h0, zero_mul]
  have hPx_DS : Px * DS = Px ∧ DS * Px = Px := by
    have h1 : DS * Px = Px := by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · dsimp only [DS]; rw [Matrix.diagonal_apply_eq]
        by_cases hadj : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
        · have haS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x a) := fun h =>
            h.2 _ hadj.2.2.2 ⟨by simp, by simp⟩
          have : indS hN1 P x a = 1 := by unfold indS; simp [haS]
          rw [this, one_mul]
        · have : Px a b = 0 := by simp [Px, linkMatOff, linkMatEntry, hadj]
          rw [this, mul_zero]
      · intro k _ hka; dsimp only [DS]; rw [Matrix.diagonal_apply_ne _ hka.symm, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have h2 : Px * DS = Px := by
      have ht := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, hPx_sym, Matrix.diagonal_transpose] at ht; exact ht
    exact ⟨h2, h1⟩
  have hTst_sym : Tstᵀ = Tst := by
    dsimp only [Tst, matTStar]
    rw [Matrix.transpose_add, Matrix.diagonal_transpose]
    congr 1; ext a b
    simp only [Matrix.transpose_apply, matT, scaledW, Matrix.of_apply]
    have hK : ambientKernel hN1 P x h b a = ambientKernel hN1 P x h a b :=
      congrFun (congrFun (ambientKernel_symm hN1 P x h) a) b
    have hP : linkMatOff hN1 P x b a = linkMatOff hN1 P x a b :=
      congrFun (congrFun hPx_sym a) b
    rw [hK, hP]; ring
  have hTst_DS : DS * Tst = Tst ∧ Tst * DS = Tst := by
    have h1 : DS * Tst = Tst := by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · dsimp only [DS]; rw [Matrix.diagonal_apply_eq]
        dsimp only [Tst, matTStar]
        rw [Matrix.add_apply, mul_add]
        congr 1
        · simp only [matT, Matrix.of_apply]
          have hr : indS hN1 P x a * (indS hN1 P x a * indS hN1 P x b *
              (1 - linkMatOff hN1 P x a b) * scaledW hN1 P x h f a b) =
              (indS hN1 P x a * indS hN1 P x a) * (indS hN1 P x b *
              (1 - linkMatOff hN1 P x a b) * scaledW hN1 P x h f a b) := by ring
          rw [hr, hS_sq a]; ring
        · by_cases hab : a = b
          · subst a; simp only [Matrix.diagonal_apply_eq]
            rw [← mul_assoc, hS_sq b]
          · simp [Matrix.diagonal_apply_ne _ hab]
      · intro k _ hka; dsimp only [DS]; rw [Matrix.diagonal_apply_ne _ hka.symm, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have h2 : Tst * DS = Tst := by
      have ht := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, hTst_sym, Matrix.diagonal_transpose] at ht; exact ht
    exact ⟨h1, h2⟩
  -- Check all hypotheses of `two_subspace_block_expansion` for `(M, P0, Pperp, e0, c0, r0, α, γ, β)`!
  have he0_norm : ∑ a : Fin (N - 1), e0 a ^ 2 = 1 := by
    dsimp only [e0]; simp_rw [div_pow, Real.sq_sqrt (le_of_lt hsx_pos), ← Finset.sum_div]
    have hsq : ∑ a : Fin (N - 1), indS hN1 P x a ^ 2 = sx := by
      apply Finset.sum_congr rfl; intro a _; rw [sq, hS_sq a]
    rw [hsq, div_self (ne_of_gt hsx_pos)]
  have hP0_sym : P0ᵀ = P0 := by ext a b; simp [P0, mul_comm]
  have hDS_sym : DSᵀ = DS := Matrix.diagonal_transpose _
  have hPp_sym : Pperpᵀ = Pperp := by dsimp only [Pperp]; rw [Matrix.transpose_sub, hDS_sym, hP0_sym]
  have hDS_idem : DS * DS = DS := by
    dsimp only [DS]; rw [Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply, hS_sq]
  have hP0_DS : P0 * DS = P0 ∧ DS * P0 = P0 := by
    have h1 : DS * P0 = P0 := by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · dsimp only [DS]; rw [Matrix.diagonal_apply_eq]; simp only [P0, e0, Matrix.of_apply]
        calc indS hN1 P x a * (indS hN1 P x a / Real.sqrt sx * (indS hN1 P x b / Real.sqrt sx))
            = (indS hN1 P x a * indS hN1 P x a) / Real.sqrt sx * (indS hN1 P x b / Real.sqrt sx) := by ring
          _ = indS hN1 P x a / Real.sqrt sx * (indS hN1 P x b / Real.sqrt sx) := by rw [hS_sq a]
      · intro k _ hka; dsimp only [DS]; rw [Matrix.diagonal_apply_ne _ hka.symm, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have h2 : P0 * DS = P0 := by
      have ht := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, hP0_sym, hDS_sym] at ht; exact ht
    exact ⟨h2, h1⟩
  have hP0_idem : P0 * P0 = P0 := by
    ext a b; rw [Matrix.mul_apply]
    simp only [P0, Matrix.of_apply]
    calc ∑ k : Fin (N - 1), e0 a * e0 k * (e0 k * e0 b)
        = (e0 a * e0 b) * ∑ k : Fin (N - 1), e0 k ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = e0 a * e0 b := by rw [he0_norm, mul_one]
  have hP_orth : P0 * Pperp = 0 ∧ Pperp * P0 = 0 := by
    dsimp only [Pperp]; constructor
    · rw [Matrix.mul_sub, hP0_DS.1, hP0_idem, sub_self]
    · rw [Matrix.sub_mul, hP0_DS.2, hP0_idem, sub_self]
  have hP_idem : P0 * P0 = P0 ∧ Pperp * Pperp = Pperp := by
    refine ⟨hP0_idem, ?_⟩
    dsimp only [Pperp]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hDS_idem, hP0_DS.1, hP0_DS.2, hP0_idem]
    abel
  have hP_sum : P0 + Pperp = DS := by dsimp only [Pperp]; abel
  have hM_inv : M * (P0 + Pperp) = M ∧ (P0 + Pperp) * M = M := by
    rw [hP_sum]; dsimp only [M]
    exact ⟨by rw [Matrix.mul_assoc, hPx_DS.1], by rw [← Matrix.mul_assoc, hTst_DS.1]⟩
  -- Action of `Tst` on `indS` and `e0`: `Tst.mulVec indS = (α) • indS - q`!
  have hTst_indS : Tst.mulVec (indS hN1 P x) = α • indS hN1 P x - q := by
    ext a
    dsimp only [Tst, matTStar]
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : indS hN1 P x a * (r_star - ((matT hN1 P x h f).mulVec (indS hN1 P x) a -
        indS hN1 P x a * (1 - 1 / h - vecC hN1 P x h f a))) * indS hN1 P x a =
        indS hN1 P x a * r_star - indS hN1 P x a * (matT hN1 P x h f).mulVec (indS hN1 P x) a +
        indS hN1 P x a * (1 - 1 / h - vecC hN1 P x h f a) := by
      have hs := hS_sq a
      set s := indS hN1 P x a
      have hs3 : s * s * s = s := by rw [hs, hs]
      linarith [show s * (r_star - ((matT hN1 P x h f).mulVec (indS hN1 P x) a -
          s * (1 - 1 / h - vecC hN1 P x h f a))) * s =
          (s * s) * r_star - (s * s) * (matT hN1 P x h f).mulVec (indS hN1 P x) a +
          (s * s * s) * (1 - 1 / h - vecC hN1 P x h f a) by ring,
        show (s * s) * r_star = s * r_star by rw [hs],
        show (s * s) * (matT hN1 P x h f).mulVec (indS hN1 P x) a =
          s * (matT hN1 P x h f).mulVec (indS hN1 P x) a by rw [hs],
        show (s * s * s) * (1 - 1 / h - vecC hN1 P x h f a) =
          s * (1 - 1 / h - vecC hN1 P x h f a) by rw [hs3]]
    have hT_supp : indS hN1 P x a * (matT hN1 P x h f).mulVec (indS hN1 P x) a =
        (matT hN1 P x h f).mulVec (indS hN1 P x) a := by
      change indS hN1 P x a * ∑ b, matT hN1 P x h f a b * indS hN1 P x b =
          ∑ b, matT hN1 P x h f a b * indS hN1 P x b
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      simp only [matT, Matrix.of_apply]
      have hr : indS hN1 P x a * (indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) *
          scaledW hN1 P x h f a b * indS hN1 P x b) =
          (indS hN1 P x a * indS hN1 P x a) * (indS hN1 P x b * (1 - linkMatOff hN1 P x a b) *
          scaledW hN1 P x h f a b * indS hN1 P x b) := by ring
      rw [hr, hS_sq a]; ring
    have hc_supp : indS hN1 P x a * vecC hN1 P x h f a = vecC hN1 P x h f a := by
      dsimp only [vecC]; rw [← mul_assoc, hS_sq a]
    rw [h1, hT_supp]; dsimp only [α, q, c]; linarith [hc_supp]
  have hM_e0 : M.mulVec e0 = α • e0 - (Real.sqrt sx)⁻¹ • q := by
    dsimp only [M]; rw [← Matrix.mulVec_mulVec, hPx_e0]
    have he : e0 = (Real.sqrt sx)⁻¹ • indS hN1 P x := by ext a; simp [e0, div_eq_inv_mul]
    rw [he, Matrix.mulVec_smul, hTst_indS, smul_sub, smul_comm]
  have hq_orth_S : dotProduct q (indS hN1 P x) = 0 := by
    unfold dotProduct; dsimp only [q]
    have ht : ∀ a, (c a - Cx / sx * indS hN1 P x a) * indS hN1 P x a = c a - Cx / sx * indS hN1 P x a := fun a => by
      have hc_s : c a * indS hN1 P x a = c a := by dsimp only [c, vecC]; rw [mul_comm, ← mul_assoc, hS_sq a]
      calc (c a - Cx / sx * indS hN1 P x a) * indS hN1 P x a
          = c a * indS hN1 P x a - Cx / sx * (indS hN1 P x a * indS hN1 P x a) := by ring
        _ = c a - Cx / sx * indS hN1 P x a := by rw [hc_s, hS_sq a]
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Cx - Cx / sx * sx = 0
    field_simp [ne_of_gt hsx_pos]; ring
  have hq_orth_e0 : dotProduct e0 q = 0 := by
    have he : e0 = (Real.sqrt sx)⁻¹ • indS hN1 P x := by ext a; simp [e0, div_eq_inv_mul]
    rw [he, smul_dotProduct, dotProduct_comm, hq_orth_S, smul_zero]
  have hq_S : DS.mulVec q = q := by
    ext a; rw [Matrix.mulVec_diagonal]; dsimp only [q, c, vecC]
    have hmul : indS hN1 P x a * (indS hN1 P x a * (∑ b, scaledW hN1 P x h f a b * indU hN1 P x b) -
        Cx / sx * indS hN1 P x a) =
        (indS hN1 P x a * indS hN1 P x a) * (∑ b, scaledW hN1 P x h f a b * indU hN1 P x b) -
        Cx / sx * (indS hN1 P x a * indS hN1 P x a) := by ring
    change indS hN1 P x a * (indS hN1 P x a * (∑ b, scaledW hN1 P x h f a b * indU hN1 P x b) -
        Cx / sx * indS hN1 P x a) =
      indS hN1 P x a * (∑ b, scaledW hN1 P x h f a b * indU hN1 P x b) - Cx / sx * indS hN1 P x a
    rw [hmul, hS_sq a]
  have hP0_mv : ∀ z : Fin (N - 1) → ℝ, P0.mulVec z = (dotProduct e0 z) • e0 := fun z => by
    ext a; change ∑ b, e0 a * e0 b * z b = (∑ b, e0 b * z b) * e0 a
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
  have hM_11 : dotProduct e0 (M.mulVec e0) = α := by
    rw [hM_e0, dotProduct_sub, dotProduct_smul, dotProduct_smul, hq_orth_e0, smul_eq_mul, smul_zero, sub_zero]
    have h1 : dotProduct e0 e0 = 1 := by unfold dotProduct; simp_rw [← sq]; exact he0_norm
    rw [h1, mul_one]
  let c0 : Fin (N - 1) → ℝ := -(Real.sqrt sx)⁻¹ • q
  let r0 : Fin (N - 1) → ℝ := -(Real.sqrt sx)⁻¹ • (Px.mulVec q)
  have hM_21 : Pperp.mulVec (M.mulVec e0) = c0 := by
    rw [hM_e0]; dsimp only [Pperp]
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hq_S, hP0_mv q, hq_orth_e0, zero_smul, smul_zero, sub_zero]
    have hDSe0 : DS.mulVec e0 = e0 := by
      ext a; rw [Matrix.mulVec_diagonal]; dsimp only [e0]
      calc indS hN1 P x a * (indS hN1 P x a / Real.sqrt sx) = (indS hN1 P x a * indS hN1 P x a) / Real.sqrt sx := by ring
        _ = indS hN1 P x a / Real.sqrt sx := by rw [hS_sq a]
    have hP0e0 : P0.mulVec e0 = e0 := by
      rw [hP0_mv e0]; have : dotProduct e0 e0 = 1 := by unfold dotProduct; simp_rw [← sq]; exact he0_norm
      rw [this, one_smul]
    rw [hDSe0, hP0e0]; ext a; simp [c0]
  have hM_12 : Pperp.mulVec (Mᵀ.mulVec e0) = r0 := by
    have hMT : Mᵀ = Px * Tst := by dsimp only [M]; rw [Matrix.transpose_mul, hPx_sym, hTst_sym]
    rw [hMT, ← Matrix.mulVec_mulVec]
    have hTe0 : Tst.mulVec e0 = α • e0 - (Real.sqrt sx)⁻¹ • q := by
      have he : e0 = (Real.sqrt sx)⁻¹ • indS hN1 P x := by ext a; simp [e0, div_eq_inv_mul]
      rw [he, Matrix.mulVec_smul, hTst_indS, smul_sub, smul_comm]
    rw [hTe0, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hPx_e0]
    have hPq_orth : dotProduct e0 (Px.mulVec q) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← hPx_sym, Matrix.vecMul_transpose, hPx_e0, hq_orth_e0]
    have hPq_S : DS.mulVec (Px.mulVec q) = Px.mulVec q := by
      rw [Matrix.mulVec_mulVec, hPx_DS.2]
    dsimp only [Pperp]
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hPq_S, hP0_mv (Px.mulVec q), hPq_orth, zero_smul, smul_zero, sub_zero]
    have hDSe0 : DS.mulVec e0 = e0 := by
      ext a; rw [Matrix.mulVec_diagonal]; dsimp only [e0]
      calc indS hN1 P x a * (indS hN1 P x a / Real.sqrt sx) = (indS hN1 P x a * indS hN1 P x a) / Real.sqrt sx := by ring
        _ = indS hN1 P x a / Real.sqrt sx := by rw [hS_sq a]
    have hP0e0 : P0.mulVec e0 = e0 := by
      rw [hP0_mv e0]; have : dotProduct e0 e0 = 1 := by unfold dotProduct; simp_rw [← sq]; exact he0_norm
      rw [this, one_smul]
    rw [hDSe0, hP0e0]; ext a; simp [r0]
  -- Norms of `c0`, `r0`, and `Pperp * M * Pperp`!
  have hq_l2 : vecL2Norm q ≤ δ_W * Real.sqrt ℓ :=
    (lemma_A16_row_sums hN P x hh_pos u hru hru1 hδW hf_eq hW_spec hs_pos).1
  have hPx_l2 : ∀ z : Fin (N - 1) → ℝ, vecL2Norm (Px.mulVec z) ≤ vecL2Norm z := fun z => by
    have hPx_op : matOpNorm Px ≤ 1 := by
      refine schur_test_symm_matOpNorm Px hPx_sym (R := 1) (by norm_num) fun a => ?_
      have hnn : ∑ b, |Px a b| = ∑ b, Px a b := Finset.sum_congr rfl fun b _ => abs_of_nonneg (linkMatEntry_nonneg P x _ _)
      rw [hnn, linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
    exact (vecL2Norm_mulVec_le Px z).trans (by nlinarith [vecL2Norm_nonneg z])
  have hc0_norm : vecL2Norm c0 ≤ γ := by
    have hsm : vecL2Norm c0 = (Real.sqrt sx)⁻¹ * vecL2Norm q := by
      unfold vecL2Norm
      have hterm : ∀ a : Fin (N - 1), c0 a ^ 2 = ((Real.sqrt sx)⁻¹) ^ 2 * q a ^ 2 := fun a => by
        dsimp only [c0]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsm]; dsimp only [γ]; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hq_l2 (by positivity)
  have hr0_norm : vecL2Norm r0 ≤ γ := by
    have hsm : vecL2Norm r0 = (Real.sqrt sx)⁻¹ * vecL2Norm (Px.mulVec q) := by
      unfold vecL2Norm
      have hterm : ∀ a : Fin (N - 1), r0 a ^ 2 = ((Real.sqrt sx)⁻¹) ^ 2 * (Px.mulVec q) a ^ 2 := fun a => by
        dsimp only [r0]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsm]; dsimp only [γ]; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hPx_l2 q).trans hq_l2) (by positivity)
  -- Operator norm `‖Pperp * M * Pperp‖ ≤ β = δ_W + 4 / h + 2 * r_star`!
  have hB_norm : matOpNorm (Pperp * M * Pperp) ≤ β := by
    have hPp_op : matOpNorm Pperp ≤ 1 := by
      rw [matOpNorm_eq_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
      have hsq : ∑ a, (Pperp.mulVec z.ofLp) a ^ 2 ≤ ∑ a, z.ofLp a ^ 2 := by
        have h1 : ∑ a, (Pperp.mulVec z.ofLp) a ^ 2 = (∑ a, (DS.mulVec z.ofLp) a ^ 2) - (dotProduct e0 z.ofLp) ^ 2 := by
          have hmv : Pperp.mulVec z.ofLp = DS.mulVec z.ofLp - (dotProduct e0 z.ofLp) • e0 := by
            dsimp only [Pperp]; rw [Matrix.sub_mulVec, hP0_mv z.ofLp]
          rw [hmv]
          have hexp : ∀ a, (DS.mulVec z.ofLp a - dotProduct e0 z.ofLp * e0 a) ^ 2 =
              DS.mulVec z.ofLp a ^ 2 - 2 * dotProduct e0 z.ofLp * (DS.mulVec z.ofLp a * e0 a) + dotProduct e0 z.ofLp ^ 2 * e0 a ^ 2 :=
            fun a => by ring
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he0_norm, mul_one]
          have hcross : ∑ a, DS.mulVec z.ofLp a * e0 a = dotProduct e0 z.ofLp := by
            unfold dotProduct; apply Finset.sum_congr rfl; intro a _
            rw [Matrix.mulVec_diagonal]; dsimp only [e0]
            calc indS hN1 P x a * z.ofLp a * (indS hN1 P x a / Real.sqrt sx)
                = (indS hN1 P x a * indS hN1 P x a) / Real.sqrt sx * z.ofLp a := by ring
              _ = indS hN1 P x a / Real.sqrt sx * z.ofLp a := by rw [hS_sq a]
          rw [hcross]; ring
        have h2 : ∑ a, (DS.mulVec z.ofLp) a ^ 2 ≤ ∑ a, z.ofLp a ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [Matrix.mulVec_diagonal]; unfold indS; split_ifs <;> simp [sq_nonneg]
        nlinarith [sq_nonneg (dotProduct e0 z.ofLp)]
      have hl2 : vecL2Norm (Pperp.mulVec z.ofLp) ≤ vecL2Norm z.ofLp := Real.sqrt_le_sqrt hsq
      have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Pperp z‖ = vecL2Norm (Pperp.mulVec z.ofLp) := by
        rw [vecL2Norm_eq_euclid]; rfl
      have hR : ‖z‖ = vecL2Norm z.ofLp := by
        rw [vecL2Norm_eq_euclid]; rfl
      rw [hL, hR, one_mul]; exact hl2
    have hPx_op : matOpNorm Px ≤ 1 := by
      refine schur_test_symm_matOpNorm Px hPx_sym (R := 1) (by norm_num) fun a => ?_
      have hnn : ∑ b, |Px a b| = ∑ b, Px a b := Finset.sum_congr rfl fun b _ => abs_of_nonneg (linkMatEntry_nonneg P x _ _)
      rw [hnn, linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
    -- Split `Pperp * Tst * Pperp`: `Pperp * uniformProj * Pperp = 0`, so
    -- `Pperp * Tst * Pperp = Pperp * (W - uniformProj) * Pperp - Pperp * (P_x ⊙ W) * Pperp + Pperp * D_adj * Pperp`!
    let W := scaledW hN1 P x h f
    let PW : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.of fun a b =>
      indS hN1 P x a * indS hN1 P x b * Px a b * W a b
    let Dadj : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Tst - matT hN1 P x h f
    have hTst_split : Pperp * Tst = Pperp * (W - uniformProj (N - 1)) * DS - Pperp * PW + Pperp * Dadj := by
      -- First `Pperp * uniformProj = 0`!
      have hPp_Pi : Pperp * uniformProj (N - 1) = 0 := by
        ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
        have h1 : ∀ k, Pperp a k * uniformProj (N - 1) k b = (1 / ((N - 1 : ℕ) : ℝ)) * Pperp a k := fun k => by
          simp only [uniformProj, Matrix.of_apply]; ring
        simp_rw [h1, ← Finset.mul_sum]
        have hrow0 : ∑ k : Fin (N - 1), Pperp a k = 0 := by
          dsimp only [Pperp, DS, P0]
          simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, Finset.sum_sub_distrib]
          have hL : ∑ k : Fin (N - 1), (if a = k then indS hN1 P x a else 0) = indS hN1 P x a := by
            rw [Finset.sum_eq_single a] <;> simp
          have hR : ∑ k : Fin (N - 1), e0 a * e0 k = indS hN1 P x a := by
            rw [← Finset.mul_sum]; dsimp only [e0]; rw [← Finset.sum_div]
            change (indS hN1 P x a / Real.sqrt sx) * (sx / Real.sqrt sx) = indS hN1 P x a
            field_simp [ne_of_gt hssx_pos]
            rw [Real.sq_sqrt (le_of_lt hsx_pos)]
          linarith
        rw [hrow0, mul_zero]
      have hmatT_eq : matT hN1 P x h f = DS * W * DS - PW := by
        ext a b
        simp only [matT, Matrix.sub_apply, Matrix.mul_apply, DS, PW, Matrix.diagonal_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]; ring
          · intro k _ hka; simp [hka.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro k _ hkb; simp [hkb]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hPp_DS : Pperp * DS = Pperp := by
        dsimp only [Pperp]; rw [Matrix.sub_mul, hDS_idem, hP0_DS.1]
      have hT_eq : Tst = DS * W * DS - PW + Dadj := by dsimp only [Dadj]; rw [← hmatT_eq]; abel
      have hW_sub : Pperp * (W - uniformProj (N - 1)) = Pperp * W := by
        rw [Matrix.mul_sub, hPp_Pi, sub_zero]
      rw [hT_eq, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPp_DS, hW_sub]
    -- Also `Px * Pperp = Pperp * Px` since `Px` commutes with `DS` and `P0`!
    have hPx_comm : Px * Pperp = Pperp * Px := by
      have h1 : Px * P0 = P0 := by
        ext a b; rw [Matrix.mul_apply]
        have : ∑ k, Px a k * (e0 k * e0 b) = (Px.mulVec e0 a) * e0 b := by
          unfold Matrix.mulVec dotProduct; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
        simp only [P0, Matrix.of_apply, this, hPx_e0]
      have h2 : P0 * Px = P0 := by
        have ht := congrArg Matrix.transpose h1
        rw [Matrix.transpose_mul, hP0_sym, hPx_sym] at ht; exact ht
      dsimp only [Pperp]
      rw [Matrix.mul_sub, Matrix.sub_mul, hPx_DS.1, hPx_DS.2, h1, h2]
    have hPperp_M : Pperp * M * Pperp = (Pperp * Tst) * (Px * Pperp) := by
      dsimp only [M]; simp only [Matrix.mul_assoc]
    have hPW_op : matOpNorm PW ≤ 4 / h := by
      have hPW_sym : PWᵀ = PW := by
        ext a b; simp only [Matrix.transpose_apply, PW, Matrix.of_apply, W, scaledW]
        have hP : Px b a = Px a b := congrFun (congrFun hPx_sym a) b
        have hK : ambientKernel hN1 P x h b a = ambientKernel hN1 P x h a b :=
          congrFun (congrFun (ambientKernel_symm hN1 P x h) a) b
        rw [hP, hK]; ring
      refine schur_test_symm_matOpNorm PW hPW_sym (R := 4 / h) (by positivity) fun a => ?_
      calc ∑ b : Fin (N - 1), |PW a b|
          ≤ ∑ b : Fin (N - 1), (4 / h) * Px a b := Finset.sum_le_sum fun b _ => by
            simp only [PW, Matrix.of_apply, abs_mul]
            have hS1 : |indS hN1 P x a| ≤ 1 := by unfold indS; split_ifs <;> norm_num
            have hS2 : |indS hN1 P x b| ≤ 1 := by unfold indS; split_ifs <;> norm_num
            have hP_nn : 0 ≤ Px a b := linkMatEntry_nonneg P x _ _
            have hW_le : |W a b| ≤ 4 / h := by
              simp only [W, scaledW, Matrix.of_apply, ambientKernel, Matrix.smul_apply, smul_eq_mul]
              have hA_le : ambientGraphMat hN1 P x a b ≤ 1 := by
                simp only [ambientGraphMat, Matrix.of_apply]
                have hdisj : ¬((leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b) ∧
                    (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)) := fun ⟨hA, hL⟩ =>
                  hA.2 _ hL.2.2.2 ⟨by simp, by simp⟩
                unfold leaveAdj linkMatEntry; split_ifs with h1 h2
                · exact (hdisj ⟨h1, h2⟩).elim
                · norm_num
                · norm_num
                · norm_num
              have hA_nn : 0 ≤ ambientGraphMat hN1 P x a b := by
                simp only [ambientGraphMat, Matrix.of_apply]
                exact add_nonneg (leaveAdj_nonneg P _ _) (linkMatEntry_nonneg P x _ _)
              have hnn : 0 ≤ f a * (h⁻¹ * ambientGraphMat hN1 P x a b) * f b :=
                mul_nonneg (mul_nonneg (hf_lo a) (mul_nonneg (by positivity) hA_nn)) (hf_lo b)
              rw [abs_of_nonneg hnn]
              calc f a * (h⁻¹ * ambientGraphMat hN1 P x a b) * f b
                  ≤ 2 * (h⁻¹ * 1) * 2 := by
                    have h1 : h⁻¹ * ambientGraphMat hN1 P x a b ≤ h⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left hA_le (by positivity)
                    have h2 : f a * (h⁻¹ * ambientGraphMat hN1 P x a b) ≤ 2 * (h⁻¹ * 1) :=
                      mul_le_mul (hf_hi a) h1 (by positivity) (by norm_num)
                    exact mul_le_mul h2 (hf_hi b) (hf_lo b) (by positivity)
                _ = 4 / h := by ring
            rw [abs_of_nonneg hP_nn]
            have hprod1 : |indS hN1 P x a| * |indS hN1 P x b| ≤ 1 :=
              (mul_le_mul hS1 hS2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
            calc |indS hN1 P x a| * |indS hN1 P x b| * Px a b * |W a b|
                ≤ 1 * Px a b * (4 / h) := by
                  have h1 : |indS hN1 P x a| * |indS hN1 P x b| * Px a b ≤ 1 * Px a b :=
                    mul_le_mul_of_nonneg_right hprod1 hP_nn
                  exact mul_le_mul h1 hW_le (abs_nonneg _) (by linarith)
              _ = 4 / h * Px a b := by ring
        _ = (4 / h) * ∑ b : Fin (N - 1), Px a b := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 / h := by
            rw [linkMatOff_row_sum]
            have hS : indS hN1 P x a ≤ 1 := by unfold indS; split_ifs <;> norm_num
            nlinarith [show 0 ≤ 4 / h by positivity]
    have hDadj_op : matOpNorm Dadj ≤ 2 * r_star := by
      have hex_inf := (lemma_A16_row_sums hN P x hh_pos u hru hru1 hδW hf_eq hW_spec hs_pos).2.2
      have hD_eq : Dadj = Matrix.diagonal (fun a => indS hN1 P x a *
          (r_star - ((matT hN1 P x h f).mulVec (indS hN1 P x) a -
            indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)))) := by
        dsimp only [Dadj, Tst, matTStar]; abel
      have hD_sym : Dadjᵀ = Dadj := by rw [hD_eq, Matrix.diagonal_transpose]
      refine schur_test_symm_matOpNorm Dadj hD_sym (R := 2 * r_star) (by positivity) fun a => ?_
      rw [hD_eq, Finset.sum_eq_single a]
      · rw [Matrix.diagonal_apply_eq, abs_mul]
        have hS_le : |indS hN1 P x a| ≤ 1 := by unfold indS; split_ifs <;> norm_num
        have hex_a := (abs_le_vecInfNorm _ a).trans hex_inf
        have hsub : |r_star - ((matT hN1 P x h f).mulVec (indS hN1 P x) a -
            indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a))| ≤ 2 * r_star := by
          have := abs_sub r_star ((matT hN1 P x h f).mulVec (indS hN1 P x) a -
            indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a))
          rw [abs_of_nonneg hrs_nn] at this; linarith
        exact (mul_le_mul hS_le hsub (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · intro b _ hba; rw [Matrix.diagonal_apply_ne _ hba.symm, abs_zero]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hDS_op : matOpNorm DS ≤ 1 := by
      refine schur_test_symm_matOpNorm DS hDS_sym (R := 1) (by norm_num) fun a => ?_
      rw [Finset.sum_eq_single a]
      · dsimp only [DS]; rw [Matrix.diagonal_apply_eq]; unfold indS; split_ifs <;> norm_num
      · intro b _ hba; dsimp only [DS]; rw [Matrix.diagonal_apply_ne _ hba.symm, abs_zero]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hPpTst_op : matOpNorm (Pperp * Tst) ≤ β := by
      rw [hTst_split]
      have h1 : matOpNorm (Pperp * (W - uniformProj (N - 1)) * DS) ≤ δ_W :=
        (matOpNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
          ((matOpNorm_mul_le _ _).trans (mul_le_mul hPp_op hW_spec (matOpNorm_nonneg _) (by norm_num)))
          (matOpNorm_nonneg _)).trans (by nlinarith [hDS_op, matOpNorm_nonneg DS]))
      have h2 : matOpNorm (Pperp * PW) ≤ 4 / h :=
        (matOpNorm_mul_le _ _).trans ((mul_le_mul hPp_op hPW_op (matOpNorm_nonneg _) (by norm_num)).trans_eq (one_mul _))
      have h3 : matOpNorm (Pperp * Dadj) ≤ 2 * r_star :=
        (matOpNorm_mul_le _ _).trans ((mul_le_mul hPp_op hDadj_op (matOpNorm_nonneg _) (by norm_num)).trans_eq (one_mul _))
      have hsub1 := matOpNorm_add_le (Pperp * (W - uniformProj (N - 1)) * DS - Pperp * PW) (Pperp * Dadj)
      have hsub2 := matOpNorm_sub_le (Pperp * (W - uniformProj (N - 1)) * DS) (Pperp * PW)
      dsimp only [β]; linarith
    rw [hPperp_M]
    calc matOpNorm (Pperp * Tst * (Px * Pperp))
        ≤ matOpNorm (Pperp * Tst) * matOpNorm (Px * Pperp) := matOpNorm_mul_le _ _
      _ ≤ β * 1 := mul_le_mul hPpTst_op
          ((matOpNorm_mul_le _ _).trans ((mul_le_mul hPx_op hPp_op (matOpNorm_nonneg _) (by norm_num)).trans_eq (one_mul _)))
          (matOpNorm_nonneg _) hβ_nn
      _ = β := mul_one _
  -- Apply `two_subspace_block_expansion`!
  have hblk := two_subspace_block_expansion M P0 Pperp e0 c0 r0
    hα_lo hα_hi hγ_nn hβ_nn (by
      have h2r : 2 * r_star = 6 * r_u / h := by dsimp only [r_star]; ring
      dsimp only [β]; linarith)
    hP0_sym hPp_sym (fun _ _ => rfl) he0_norm hP_orth hP_idem hM_inv
    hM_11 hM_21 hM_12 hc0_norm hr0_norm hB_norm m hγ_small k hk1 hkm
  rcases hblk with ⟨hak, _, hck_diff, _, hrk_diff, hDk⟩
  -- Decompose `Px.mulVec v = (sv / √sx) • e0 + Px.mulVec v_perp` and `w = (sw / √sx) • e0 + w_perp`!
  set v' : Fin (N - 1) → ℝ := Px.mulVec v
  set vp' : Fin (N - 1) → ℝ := Px.mulVec v_perp
  have hv_decomp : v = (sv / Real.sqrt sx) • e0 + v_perp := by
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v_perp, e0]
    field_simp [ne_of_gt hssx_pos]; rw [Real.sq_sqrt (le_of_lt hsx_pos)]; ring
  have hw_decomp : w = (sw / Real.sqrt sx) • e0 + w_perp := by
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w_perp, e0]
    field_simp [ne_of_gt hssx_pos]; rw [Real.sq_sqrt (le_of_lt hsx_pos)]; ring
  have hv'_decomp : v' = (sv / Real.sqrt sx) • e0 + vp' := by
    dsimp only [v', vp']; rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, hPx_e0]
  have hvp_Pp : Pperp.mulVec vp' = vp' := by
    have hv_orth : dotProduct e0 v_perp = 0 := by
      unfold dotProduct; dsimp only [e0, v_perp]
      have ht : ∀ a, indS hN1 P x a / Real.sqrt sx * (v a - sv / sx * indS hN1 P x a) =
          (Real.sqrt sx)⁻¹ * (v a - sv / sx * indS hN1 P x a) := fun a => by
        have hr : indS hN1 P x a / Real.sqrt sx * (v a - sv / sx * indS hN1 P x a) =
            (Real.sqrt sx)⁻¹ * (indS hN1 P x a * v a - sv / sx * (indS hN1 P x a * indS hN1 P x a)) := by ring
        rw [hr, hS_mul_v a, hS_sq a]
      simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (Real.sqrt sx)⁻¹ * (sv - sv / sx * sx) = 0
      field_simp [ne_of_gt hsx_pos, ne_of_gt hssx_pos]; ring
    have hvp_orth : dotProduct e0 vp' = 0 := by
      dsimp only [vp']; rw [Matrix.dotProduct_mulVec, ← hPx_sym, Matrix.vecMul_transpose, hPx_e0, hv_orth]
    dsimp only [Pperp]; rw [Matrix.sub_mulVec, hP0_mv vp', hvp_orth, zero_smul, sub_zero]
    dsimp only [vp']; rw [Matrix.mulVec_mulVec, hPx_DS.2]
  have hw_Pp : Pperp.mulVec w_perp = w_perp := by
    have hw_orth : dotProduct e0 w_perp = 0 := by
      unfold dotProduct; dsimp only [e0, w_perp]
      have ht : ∀ a, indS hN1 P x a / Real.sqrt sx * (w a - sw / sx * indS hN1 P x a) =
          (Real.sqrt sx)⁻¹ * (w a - sw / sx * indS hN1 P x a) := fun a => by
        have hr : indS hN1 P x a / Real.sqrt sx * (w a - sw / sx * indS hN1 P x a) =
            (Real.sqrt sx)⁻¹ * (indS hN1 P x a * w a - sw / sx * (indS hN1 P x a * indS hN1 P x a)) := by ring
        rw [hr, hS_mul_w a, hS_sq a]
      simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (Real.sqrt sx)⁻¹ * (sw - sw / sx * sx) = 0
      field_simp [ne_of_gt hsx_pos, ne_of_gt hssx_pos]; ring
    dsimp only [Pperp]; rw [Matrix.sub_mulVec, hP0_mv w_perp, hw_orth, zero_smul, sub_zero]
    ext a; rw [Matrix.mulVec_diagonal]; dsimp only [w_perp]
    calc indS hN1 P x a * (w a - sw / sx * indS hN1 P x a)
        = indS hN1 P x a * w a - sw / sx * (indS hN1 P x a * indS hN1 P x a) := by ring
      _ = w a - sw / sx * indS hN1 P x a := by rw [hS_mul_w a, hS_sq a]
  -- Exact 4-block expansion of `v^T P_x (T_{x,*} P_x)^k w = (v')^T M^k w`!
  have hPx_vm : ∀ z, z ᵥ* Px = Px.mulVec z := fun z => by
    conv_lhs => rw [← hPx_sym]
    exact Matrix.vecMul_transpose Px z
  have hPp_vm : ∀ z, z ᵥ* Pperp = Pperp.mulVec z := fun z => by
    conv_lhs => rw [← hPp_sym]
    exact Matrix.vecMul_transpose Pperp z
  have h4blk : dotProduct v ((Px * (Tst * Px) ^ k).mulVec w) =
      (sv * sw / sx) * dotProduct e0 ((M ^ k).mulVec e0) +
      (sv / Real.sqrt sx) * dotProduct (Pperp.mulVec (((M ^ k)ᵀ).mulVec e0)) w_perp +
      (sw / Real.sqrt sx) * dotProduct vp' (Pperp.mulVec ((M ^ k).mulVec e0)) +
      dotProduct vp' ((Pperp * M ^ k * Pperp).mulVec w_perp) := by
    have hmove : dotProduct v ((Px * (Tst * Px) ^ k).mulVec w) = dotProduct v' ((M ^ k).mulVec w) := by
      dsimp only [v', M]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hPx_vm]
    rw [hmove, hv'_decomp, hw_decomp, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, add_dotProduct,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    have h11 : (sv / Real.sqrt sx) * ((sw / Real.sqrt sx) * dotProduct e0 ((M ^ k).mulVec e0)) =
        (sv * sw / sx) * dotProduct e0 ((M ^ k).mulVec e0) := by
      have hsq : Real.sqrt sx * Real.sqrt sx = sx := Real.mul_self_sqrt (le_of_lt hsx_pos)
      calc (sv / Real.sqrt sx) * ((sw / Real.sqrt sx) * dotProduct e0 ((M ^ k).mulVec e0))
          = (sv * sw / (Real.sqrt sx * Real.sqrt sx)) * dotProduct e0 ((M ^ k).mulVec e0) := by ring
        _ = (sv * sw / sx) * dotProduct e0 ((M ^ k).mulVec e0) := by rw [hsq]
    have h12 : dotProduct e0 ((M ^ k).mulVec w_perp) =
        dotProduct (Pperp.mulVec (((M ^ k)ᵀ).mulVec e0)) w_perp := by
      conv_lhs => rw [← hw_Pp]
      rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      have h1 : e0 ᵥ* M ^ k = ((M ^ k)ᵀ).mulVec e0 := by
        ext a; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [h1, hPp_vm]
    have h21 : dotProduct vp' ((M ^ k).mulVec e0) = dotProduct vp' (Pperp.mulVec ((M ^ k).mulVec e0)) := by
      conv_lhs => rw [← hvp_Pp]
      rw [← hPp_vm, ← Matrix.dotProduct_mulVec]
    have h22 : dotProduct vp' ((M ^ k).mulVec w_perp) =
        dotProduct vp' ((Pperp * M ^ k * Pperp).mulVec w_perp) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw_Pp]
      conv_lhs => rw [← hvp_Pp]
      rw [← hPp_vm, ← Matrix.dotProduct_mulVec]
    rw [h11, h12, h21, h22]; ring
  -- Leading mixed terms match `-α^{k-1}/sx * (sv * q^T P_x w_perp + sw * q^T P_x v_perp)`!
  have hinv_sq : (Real.sqrt sx)⁻¹ * (Real.sqrt sx)⁻¹ = sx⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hsx_pos)]
  have hlead12 : (sv / Real.sqrt sx) * dotProduct ((α ^ (k - 1)) • r0) w_perp =
      -(α ^ (k - 1) / sx) * (sv * dotProduct q (Px.mulVec w_perp)) := by
    dsimp only [r0]; rw [smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul, div_eq_mul_inv]
    have h1 : dotProduct (Px.mulVec q) w_perp = dotProduct q (Px.mulVec w_perp) := by
      rw [← hPx_vm, ← Matrix.dotProduct_mulVec]
    rw [h1]
    calc sv * (Real.sqrt sx)⁻¹ * (α ^ (k - 1) * (-(Real.sqrt sx)⁻¹ * dotProduct q (Px.mulVec w_perp)))
        = -(α ^ (k - 1) * (sv * dotProduct q (Px.mulVec w_perp))) * ((Real.sqrt sx)⁻¹ * (Real.sqrt sx)⁻¹) := by ring
      _ = -(α ^ (k - 1) * (sv * dotProduct q (Px.mulVec w_perp))) * sx⁻¹ := by rw [hinv_sq]
      _ = -(α ^ (k - 1) * sx⁻¹) * (sv * dotProduct q (Px.mulVec w_perp)) := by ring
  have hlead21 : (sw / Real.sqrt sx) * dotProduct vp' ((α ^ (k - 1)) • c0) =
      -(α ^ (k - 1) / sx) * (sw * dotProduct q (Px.mulVec v_perp)) := by
    dsimp only [c0, vp']; rw [dotProduct_smul, dotProduct_smul, dotProduct_comm]
    simp only [smul_eq_mul, div_eq_mul_inv]
    calc sw * (Real.sqrt sx)⁻¹ * (α ^ (k - 1) * (-(Real.sqrt sx)⁻¹ * dotProduct q (Px.mulVec v_perp)))
        = -(α ^ (k - 1) * (sw * dotProduct q (Px.mulVec v_perp))) * ((Real.sqrt sx)⁻¹ * (Real.sqrt sx)⁻¹) := by ring
      _ = -(α ^ (k - 1) * (sw * dotProduct q (Px.mulVec v_perp))) * sx⁻¹ := by rw [hinv_sq]
      _ = -(α ^ (k - 1) * sx⁻¹) * (sw * dotProduct q (Px.mulVec v_perp)) := by ring
  -- Subtract the leading expression and apply triangle inequality + Cauchy–Schwarz + `hblk`!
  have hdiff_eq : dotProduct v ((Px * (Tst * Px) ^ k).mulVec w) -
      ((sv * sw / sx) * α ^ k -
        (α ^ (k - 1) / sx) * (sv * dotProduct q (Px.mulVec w_perp) + sw * dotProduct q (Px.mulVec v_perp))) =
      (sv * sw / sx) * (dotProduct e0 ((M ^ k).mulVec e0) - α ^ k) +
      (sv / Real.sqrt sx) * dotProduct (Pperp.mulVec (((M ^ k)ᵀ).mulVec e0) - (α ^ (k - 1)) • r0) w_perp +
      (sw / Real.sqrt sx) * dotProduct vp' (Pperp.mulVec ((M ^ k).mulVec e0) - (α ^ (k - 1)) • c0) +
      dotProduct vp' ((Pperp * M ^ k * Pperp).mulVec w_perp) := by
    rw [h4blk, sub_dotProduct, dotProduct_sub]
    rw [mul_sub (sv * sw / sx), mul_sub (sv / Real.sqrt sx), mul_sub (sw / Real.sqrt sx), hlead12, hlead21]
    ring
  rw [hdiff_eq]
  have ht1 : |(sv * sw / sx) * (dotProduct e0 ((M ^ k).mulVec e0) - α ^ k)| ≤
      (4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1)) * (|sv| * |sw| / sx) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hsx_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hak (by positivity)
  have ht2 : |(sv / Real.sqrt sx) * dotProduct (Pperp.mulVec (((M ^ k)ᵀ).mulVec e0) - (α ^ (k - 1)) • r0) w_perp| ≤
      ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) * (|sv| / Real.sqrt sx * vecL2Norm w_perp) := by
    rw [abs_mul, abs_div, abs_of_pos hssx_pos]
    calc |sv| / Real.sqrt sx * |dotProduct _ w_perp|
        ≤ |sv| / Real.sqrt sx * (vecL2Norm _ * vecL2Norm w_perp) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_le_vecL2Norm _ _) (by positivity)
      _ ≤ |sv| / Real.sqrt sx * (((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) * vecL2Norm w_perp) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrk_diff (vecL2Norm_nonneg _)) (by positivity)
      _ = ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) * (|sv| / Real.sqrt sx * vecL2Norm w_perp) := by ring
  have ht3 : |(sw / Real.sqrt sx) * dotProduct vp' (Pperp.mulVec ((M ^ k).mulVec e0) - (α ^ (k - 1)) • c0)| ≤
      ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) * (|sw| / Real.sqrt sx * vecL2Norm v_perp) := by
    rw [abs_mul, abs_div, abs_of_pos hssx_pos]
    calc |sw| / Real.sqrt sx * |dotProduct vp' _|
        ≤ |sw| / Real.sqrt sx * (vecL2Norm vp' * vecL2Norm _) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_le_vecL2Norm _ _) (by positivity)
      _ ≤ |sw| / Real.sqrt sx * (vecL2Norm v_perp * ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hPx_l2 v_perp) hck_diff (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
            (by positivity)
      _ = ((8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1)) * (|sw| / Real.sqrt sx * vecL2Norm v_perp) := by ring
  have ht4 : |dotProduct vp' ((Pperp * M ^ k * Pperp).mulVec w_perp)| ≤
      (β ^ k + 8 * γ ^ 2 * α ^ (k - 1)) * vecL2Norm v_perp * vecL2Norm w_perp := by
    calc |dotProduct vp' ((Pperp * M ^ k * Pperp).mulVec w_perp)|
        ≤ vecL2Norm vp' * vecL2Norm ((Pperp * M ^ k * Pperp).mulVec w_perp) := abs_dotProduct_le_vecL2Norm _ _
      _ ≤ vecL2Norm v_perp * (matOpNorm (Pperp * M ^ k * Pperp) * vecL2Norm w_perp) :=
          mul_le_mul (hPx_l2 v_perp) (vecL2Norm_mulVec_le _ _) (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)
      _ ≤ vecL2Norm v_perp * ((β ^ k + 8 * γ ^ 2 * α ^ (k - 1)) * vecL2Norm w_perp) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDk (vecL2Norm_nonneg _)) (vecL2Norm_nonneg _)
      _ = (β ^ k + 8 * γ ^ 2 * α ^ (k - 1)) * vecL2Norm v_perp * vecL2Norm w_perp := by ring
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
    (abs_add_le (a + b + c) d).trans
      (add_le_add ((abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
  refine (htri _ _ _ _).trans ?_
  linarith [ht1, ht2, ht3, ht4]

/-! ### Part 3: Full Path Simplicity — Exact Decomposition of `F^{fwd} - F^{fwd,simple}` & `F^{rev} - F^{rev,simple}` -/

open scoped Classical

/-- Exact unrestricted forward walk sum as a finite sum over ALL valid (not necessarily injective)
    forward tuples `v : Fin (2 * j + 2) → Fin (N - 1)`. -/
def IsWalkFwdTuple {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (v : Fin (2 * j + 2) → Fin (N - 1)) : Prop :=
  (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨0, by omega⟩)) ∧
  (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨2 * j + 1, by omega⟩)) ∧
  (∀ k : Fin (2 * j + 2), 1 ≤ k.1 → k.1 ≤ 2 * j → ¬(leaveGraph N P.1).Adj x (offRoot hN x (v k))) ∧
  (∀ r : Fin (j + 1), (leaveGraph N P.1).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))) ∧
  (∀ r : Fin j, (linkMatching N P.1 x).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩)))

/-- Exact unrestricted reverse walk sum predicate over `v : Fin (2 * j + 2) → Fin (N - 1)`. -/
def IsWalkRevTuple {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    (v : Fin (2 * j + 2) → Fin (N - 1)) : Prop :=
  (∀ k : Fin (2 * j + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN x (v k))) ∧
  (∀ r : Fin (j + 1), (linkMatching N P'.1 x).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))) ∧
  (∀ r : Fin j, (leaveGraph N P'.1).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩)))

/-- Matrix entry `(Px * (Tx * Px)^k) a b` equals the exact sum of internal `W`-products over all
    `S_x`-walks of length `2k + 2` from `a` to `b`. -/
lemma walk_matrix_entry_eq_sum {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (_hh : 0 < h) (f : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    let W := scaledW hN1 P x h f
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h f
    ∀ (k : ℕ) (a b : Fin (N - 1)),
      (Px * (Tx * Px) ^ k) a b =
      ∑ v ∈ (Finset.univ.filter fun v : Fin (2 * k + 2) → Fin (N - 1) =>
          IsWalkRevTuple hN1 P x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * k + 1, by omega⟩ = b),
        ∏ r : Fin k, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩) := by
  classical
  intro hN1 W Px Tx k
  induction k with
  | zero =>
    intro a b
    simp only [pow_zero, Matrix.mul_one, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hadj : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    · have haS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x a) := fun h => h.2 _ hadj.2.2.2 ⟨by simp, by simp⟩
      have hbS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x b) := fun h => h.2 _ hadj.2.2.2 ⟨by simp, by simp⟩
      have hPx1 : Px a b = 1 := by simp [Px, linkMatOff, linkMatEntry, hadj]
      rw [hPx1]
      let v0 : Fin 2 → Fin (N - 1) := fun t => if t.1 = 0 then a else b
      have hfilt : Finset.univ.filter (fun v : Fin 2 → Fin (N - 1) =>
          IsWalkRevTuple (j := 0) hN1 P x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨1, by omega⟩ = b) = {v0} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h0, h1⟩; funext t; fin_cases t
          · exact h0
          · exact h1
        · rintro rfl; refine ⟨⟨fun t => by fin_cases t <;> simp [v0, haS, hbS],
            fun r => by fin_cases r; simpa [v0] using hadj, fun r => Fin.elim0 r⟩, rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · have hPx0 : Px a b = 0 := by simp [Px, linkMatOff, linkMatEntry, hadj]
      rw [hPx0]
      have hemp : Finset.univ.filter (fun v : Fin 2 → Fin (N - 1) =>
          IsWalkRevTuple (j := 0) hN1 P x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨1, by omega⟩ = b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨hw, h0, h1⟩
        have hlink := hw.2.1 ⟨0, by omega⟩
        change (linkMatching N P.1 x).Adj (offRoot hN1 x (v ⟨0, by omega⟩)) (offRoot hN1 x (v ⟨1, by omega⟩)) at hlink
        rw [h0, h1] at hlink; exact hadj hlink
      rw [hemp, Finset.sum_empty]
  | succ k ih =>
    intro a b
    have hfac : (Px * (Tx * Px) ^ (k + 1)) a b =
        ∑ c : Fin (N - 1), ∑ d : Fin (N - 1),
          (Px * (Tx * Px) ^ k) a c * (Tx c d * Px d b) := by
      rw [pow_succ, ← Matrix.mul_assoc]; simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [hfac]
    let S_all := Finset.univ.filter (fun v : Fin (2 * (k + 1) + 2) → Fin (N - 1) =>
      IsWalkRevTuple hN1 P x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * (k + 1) + 1, by omega⟩ = b)
    have hpart : ∑ v ∈ S_all, (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
        ∑ c : Fin (N - 1), ∑ d : Fin (N - 1),
          ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d),
            (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) := by
      have h1 : ∀ c : Fin (N - 1),
          ∑ d : Fin (N - 1), ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d),
            (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
          ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c),
            (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) := fun c => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨v ⟨2 * k + 2, by omega⟩, h1, h2, rfl⟩⟩
        · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      simp_rw [h1]
      rw [← Finset.sum_biUnion]
      · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hv => ⟨v ⟨2 * k + 1, by omega⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _
    by_cases hstep : (¬(leaveGraph N P.1).Adj x (offRoot hN1 x c)) ∧
        (¬(leaveGraph N P.1).Adj x (offRoot hN1 x d)) ∧
        (leaveGraph N P.1).Adj (offRoot hN1 x c) (offRoot hN1 x d) ∧
        (linkMatching N P.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x b)
    · rcases hstep with ⟨hcS, hdS, hcdA, hdbP⟩
      have hbS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x b) := fun h => h.2 _ hdbP.2.2.2 ⟨by simp, by simp⟩
      have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x c) (offRoot hN1 x d) := fun hP =>
        hcdA.2 _ hP.2.2.2 ⟨by simp, by simp⟩
      have hTx_eq : Tx c d = W c d := by simp [Tx, matT, indS, linkMatOff, linkMatEntry, hcS, hdS, hnoP]; rfl
      have hPx_eq : Px d b = 1 := by simp [Px, linkMatOff, linkMatEntry, hdbP]
      rw [hTx_eq, hPx_eq, mul_one, ih a c]
      let S_cd := S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d)
      let S_pre := Finset.univ.filter (fun w : Fin (2 * k + 2) → Fin (N - 1) =>
        IsWalkRevTuple hN1 P x w ∧ w ⟨0, by omega⟩ = a ∧ w ⟨2 * k + 1, by omega⟩ = c)
      let restrict : (Fin (2 * (k + 1) + 2) → Fin (N - 1)) → (Fin (2 * k + 2) → Fin (N - 1)) :=
        fun v t => v ⟨t.1, by omega⟩
      let extend : (Fin (2 * k + 2) → Fin (N - 1)) → (Fin (2 * (k + 1) + 2) → Fin (N - 1)) :=
        fun w t => if h : t.1 < 2 * k + 2 then w ⟨t.1, h⟩ else if t.1 = 2 * k + 2 then d else b
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun v _ => restrict v) ?_ ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvAll, hvc, _⟩
        rcases (Finset.mem_filter.mp hvAll).2 with ⟨hw, hva, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun t => hw.1 ⟨t.1, by omega⟩,
          fun r => hw.2.1 ⟨r.1, by omega⟩, fun r => hw.2.2 ⟨r.1, by omega⟩⟩, hva, hvc⟩
      · intro v₁ h1 v₂ h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨h1a, _, h1d⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2a, _, h2d⟩
        have h1b := (Finset.mem_filter.mp h1a).2.2.2
        have h2b := (Finset.mem_filter.mp h2a).2.2.2
        funext t
        by_cases ht : t.1 < 2 * k + 2
        · exact congrFun heq ⟨t.1, ht⟩
        · by_cases ht2 : t.1 = 2 * k + 2
          · have : t = ⟨2 * k + 2, by omega⟩ := Fin.ext ht2; rw [this]; exact h1d.trans h2d.symm
          · have : t = ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact h1b.trans h2b.symm
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hwt, hwa, hwc⟩
        refine ⟨extend w, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
          · intro t; dsimp only [extend]; split_ifs with ht1 ht2
            · exact hwt.1 ⟨t.1, ht1⟩
            · exact hdS
            · exact hbS
          · intro r; dsimp only [extend]
            by_cases hr : r.1 < k + 1
            · have h1 : 2 * r.1 < 2 * k + 2 := by omega
              have h2 : 2 * r.1 + 1 < 2 * k + 2 := by omega
              simp only [h1, h2, ↓reduceDIte]; exact hwt.2.1 ⟨r.1, hr⟩
            · have hrk : r.1 = k + 1 := by omega
              have h1 : ¬2 * r.1 < 2 * k + 2 := by omega
              have h2 : 2 * r.1 = 2 * k + 2 := by omega
              have h3 : ¬2 * r.1 + 1 < 2 * k + 2 := by omega
              have h4 : ¬2 * r.1 + 1 = 2 * k + 2 := by omega
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h3)]
              rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h4)]
              exact hdbP
          · intro r; dsimp only [extend]
            by_cases hr : r.1 < k
            · have h1 : 2 * r.1 + 1 < 2 * k + 2 := by omega
              have h2 : 2 * r.1 + 2 < 2 * k + 2 := by omega
              simp only [h1, h2, ↓reduceDIte]; exact hwt.2.2 ⟨r.1, hr⟩
            · have hrk : r.1 = k := by have := r.isLt; omega
              have h1 : 2 * r.1 + 1 < 2 * k + 2 := by omega
              have h2 : ¬2 * r.1 + 2 < 2 * k + 2 := by omega
              have h3 : 2 * r.1 + 2 = 2 * k + 2 := by omega
              rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
              rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
              have heq : (⟨2 * r.1 + 1, h1⟩ : Fin (2 * k + 2)) = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq, hwc]; exact hcdA
          · dsimp only [extend]; exact hwa
          · dsimp only [extend]
            rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * (k + 1) + 1 < 2 * k + 2))]
            simp only [show ¬2 * (k + 1) + 1 = 2 * k + 2 by omega, ↓reduceIte]
          · dsimp only [extend]
            rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * k + 1 < 2 * k + 2))]
            exact hwc
          · dsimp only [extend]
            rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * k + 2 < 2 * k + 2))]
            simp only [↓reduceIte]
        · funext t; simp [restrict, extend, t.isLt]
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, hvc, hvd⟩
        rw [Fin.prod_univ_castSucc]; congr 1
        have h1 : (⟨2 * (Fin.last k).1 + 1, by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 1, by omega⟩ := rfl
        have h2 : (⟨2 * (Fin.last k).1 + 2, by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ := rfl
        rw [h1, h2, hvc, hvd]
    · -- Either `Tx c d = 0` or `Px d b = 0`, AND `S_cd = ∅`!
      have hemp : S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvAll, hvc, hvd⟩
        rcases (Finset.mem_filter.mp hvAll).2 with ⟨hwt, _, hvb⟩
        apply hstep
        refine ⟨by have := hwt.1 ⟨2 * k + 1, by omega⟩; rwa [hvc] at this,
          by have := hwt.1 ⟨2 * k + 2, by omega⟩; rwa [hvd] at this,
          by have := hwt.2.2 ⟨k, by omega⟩; rwa [hvc, hvd] at this, ?_⟩
        have := hwt.2.1 ⟨k + 1, by omega⟩
        have ha1 : (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha1, hvd, hvb] at this; exact this
      rw [hemp, Finset.sum_empty]
      have hzero : Tx c d * Px d b = 0 := by
        by_cases hcS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x c)
        · by_cases hdS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x d)
          · by_cases hcdA : (leaveGraph N P.1).Adj (offRoot hN1 x c) (offRoot hN1 x d)
            · have hdbP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x b) :=
                fun h => hstep ⟨hcS, hdS, hcdA, h⟩
              simp [Px, linkMatOff, linkMatEntry, hdbP]
            · -- `¬Adj c d`, so either `linkMatOff c d = 1` (making `1 - Px = 0`) or `ambientGraphMat c d = 0`!
              by_cases hcdP : (linkMatching N P.1 x).Adj (offRoot hN1 x c) (offRoot hN1 x d)
              · simp [Tx, matT, linkMatOff, linkMatEntry, hcdP]
              · simp [Tx, matT, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, hcdA, hcdP]
          · push Not at hdS; simp [Tx, matT, indS, hdS]
        · push Not at hcS; simp [Tx, matT, indS, hcS]
      rw [hzero, mul_zero]

/-- Exact sum representation of `walkSumRev` over ALL `IsWalkRevTuple` walks! -/
lemma walkSumRev_eq_sum_walks {N i j : ℕ} (hN : 2 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    walkSumRev hN1 P' x h f j =
      ∑ v ∈ Finset.univ.filter (IsWalkRevTuple hN1 P' x (j := j)),
        revPathWeight hN1 P' x h f v := by
  classical
  intro hN1
  let W := scaledW hN1 P' x h f
  let Px := linkMatOff hN1 P' x
  let Tx := matT hN1 P' x h f
  let fS : Fin (N - 1) → ℝ := fun a => indS hN1 P' x a * f a
  unfold walkSumRev
  have hR : h⁻¹ * dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) =
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        (fS a * fS b / h) * (Px * (Tx * Px) ^ j) a b := by
    unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  rw [hR]
  -- Partition `IsWalkRevTuple` by `(v 0, v (2j+1))`:
  let S_all := Finset.univ.filter (IsWalkRevTuple hN1 P' x (j := j))
  have hpart : ∑ v ∈ S_all, revPathWeight hN1 P' x h f v =
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
          IsWalkRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
          revPathWeight hN1 P' x h f v := by
    have h1 : ∀ a : Fin (N - 1),
        ∑ b : Fin (N - 1), ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
          IsWalkRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
          revPathWeight hN1 P' x h f v =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
          IsWalkRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a),
          revPathWeight hN1 P' x h f v := fun a => by
      rw [← Finset.sum_biUnion]
      · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨v ⟨2 * j + 1, by omega⟩, h1, h2, rfl⟩⟩
      · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
    simp_rw [h1]
    rw [← Finset.sum_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv => ⟨v ⟨0, by omega⟩, (Finset.mem_filter.mp hv).2, rfl⟩,
        fun ⟨_, hv, _⟩ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hpart]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  rw [walk_matrix_entry_eq_sum hN P' x hh f j a b]
  by_cases habS : ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x a) ∧ ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x b)
  · have hfSa : fS a = f a := by simp [fS, indS, habS.1]
    have hfSb : fS b = f b := by simp [fS, indS, habS.2]
    rw [hfSa, hfSb, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨_, h0, h1⟩
    unfold revPathWeight; rw [h0, h1]
  · have hemp : Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
        IsWalkRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hwt, h0, h1⟩
      apply habS; exact ⟨by have := hwt.1 ⟨0, by omega⟩; rwa [h0] at this,
        by have := hwt.1 ⟨2 * j + 1, by omega⟩; rwa [h1] at this⟩
    rw [hemp, Finset.sum_empty, mul_zero, Finset.sum_empty]

/-- Exact sum representation of `walkSumFwd` over ALL `IsWalkFwdTuple` walks (for `j ≥ 1`)! -/
lemma walkSumFwd_eq_sum_walks {N i j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    walkSumFwd hN1 P x h f j =
      ∑ v ∈ Finset.univ.filter (IsWalkFwdTuple hN1 P x (j := j)),
        fwdPathWeight hN1 P x h f v := by
  classical
  intro hN1
  let W := scaledW hN1 P x h f
  let Px := linkMatOff hN1 P x
  let Tx := matT hN1 P x h f
  let c := vecC hN1 P x h f
  unfold walkSumFwd
  have hW_sym : ∀ a b, W a b = W b a := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    have hK : ambientKernel hN1 P x h a b = ambientKernel hN1 P x h b a :=
      congrFun (congrFun (ambientKernel_symm hN1 P x h) b) a
    rw [hK]; ring
  have hR : dotProduct c ((Px * (Tx * Px) ^ (j - 1)).mulVec c) =
      ∑ a : Fin (N - 1), ∑ d : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        (indU hN1 P x a * indS hN1 P x y * W a y) * (Px * (Tx * Px) ^ (j - 1)) y z *
          (indS hN1 P x z * indU hN1 P x d * W z d) := by
    unfold dotProduct; simp only [Matrix.mulVec, dotProduct, c, vecC]
    have h1 : ∑ y : Fin (N - 1), indS hN1 P x y * (∑ a : Fin (N - 1), W y a * indU hN1 P x a) *
            ∑ z : Fin (N - 1), (Px * (Tx * Px) ^ (j - 1)) y z *
              (indS hN1 P x z * ∑ d : Fin (N - 1), W z d * indU hN1 P x d) =
        ∑ y, ∑ z, ∑ a, ∑ d, (indU hN1 P x a * indS hN1 P x y * W a y) *
            (Px * (Tx * Px) ^ (j - 1)) y z * (indS hN1 P x z * indU hN1 P x d * W z d) := by
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [hW_sym y a]; ring
    rw [h1]
    have hswap1 : ∀ y : Fin (N - 1),
        (∑ z, ∑ a, ∑ d, (indU hN1 P x a * indS hN1 P x y * W a y) *
          (Px * (Tx * Px) ^ (j - 1)) y z * (indS hN1 P x z * indU hN1 P x d * W z d)) =
        ∑ a, ∑ d, ∑ z, (indU hN1 P x a * indS hN1 P x y * W a y) *
          (Px * (Tx * Px) ^ (j - 1)) y z * (indS hN1 P x z * indU hN1 P x d * W z d) := fun y => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
    simp_rw [hswap1]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
  rw [hR]
  -- Partition `IsWalkFwdTuple` by `(v 0, v (2j+1), v 1, v (2j))`:
  let S_all := Finset.univ.filter (IsWalkFwdTuple hN1 P x (j := j))
  -- Map each `v` in `S_all` with `(v 0, v (2j+1), v 1, v (2j)) = (a, d, y, z)` to its interior `w : Fin (2*(j-1)+2) → Fin (N-1)`!
  have hpart : ∑ v ∈ S_all, fwdPathWeight hN1 P x h f v =
      ∑ a : Fin (N - 1), ∑ d : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        ∑ v ∈ S_all.filter (fun v => v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = d ∧
            v ⟨1, by omega⟩ = y ∧ v ⟨2 * j, by omega⟩ = z),
          fwdPathWeight hN1 P x h f v := by
    let key : (Fin (2 * j + 2) → Fin (N - 1)) →
        Fin (N - 1) × Fin (N - 1) × Fin (N - 1) × Fin (N - 1) :=
      fun v => (v ⟨0, by omega⟩, v ⟨2 * j + 1, by omega⟩, v ⟨1, by omega⟩, v ⟨2 * j, by omega⟩)
    have hflat : ∑ a : Fin (N - 1), ∑ d : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        ∑ v ∈ S_all.filter (fun v => key v = (a, d, y, z)), fwdPathWeight hN1 P x h f v =
        ∑ p : Fin (N - 1) × Fin (N - 1) × Fin (N - 1) × Fin (N - 1),
          ∑ v ∈ S_all.filter (fun v => key v = p), fwdPathWeight hN1 P x h f v := by
      simp_rw [Fintype.sum_prod_type]
    have hcongr : ∀ a d y z, S_all.filter (fun v => v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = d ∧
        v ⟨1, by omega⟩ = y ∧ v ⟨2 * j, by omega⟩ = z) = S_all.filter (fun v => key v = (a, d, y, z)) := by
      intro a d y z; ext v; simp only [Finset.mem_filter, key, Prod.mk.injEq]
    simp_rw [hcongr, hflat]
    rw [← Finset.sum_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv => ⟨key v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
    · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
  rw [walk_matrix_entry_eq_sum hN P x hh f (j - 1) y z]
  by_cases hok : (leaveGraph N P.1).Adj x (offRoot hN1 x a) ∧
      (leaveGraph N P.1).Adj x (offRoot hN1 x d) ∧
      ¬(leaveGraph N P.1).Adj x (offRoot hN1 x y) ∧
      ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z) ∧
      (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x y) ∧
      (leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x d)
  · rcases hok with ⟨haU, hdU, hyS, hzS, hayA, hzdA⟩
    have hind : indU hN1 P x a * indS hN1 P x y * W a y = W a y ∧
        indS hN1 P x z * indU hN1 P x d * W z d = W z d := by
      simp [indU, indS, haU, hdU, hyS, hzS]
    rw [hind.1, hind.2, Finset.mul_sum, Finset.sum_mul]
    symm
    let mid : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (j - 1) + 2) → Fin (N - 1)) :=
      fun v t => v ⟨t.1 + 1, by omega⟩
    let extnd : (Fin (2 * (j - 1) + 2) → Fin (N - 1)) → (Fin (2 * j + 2) → Fin (N - 1)) :=
      fun w t => if h0 : t.1 = 0 then a else if h1 : t.1 ≤ 2 * j then w ⟨t.1 - 1, by omega⟩ else d
    refine Finset.sum_bij (fun v _ => mid v) ?_ ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvAll, hva, hvd, hvy, hvz⟩
      rcases (Finset.mem_filter.mp hvAll).2 with ⟨_, _, hmidS, heven, hodd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro t; exact hmidS ⟨t.1 + 1, by have := t.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := t.isLt; omega)
      · intro r
        have := hodd ⟨r.1, by have := r.isLt; omega⟩
        simpa [mid, show 2 * r.1 + 1 + 1 = 2 * r.1 + 2 by omega] using this
      · intro r
        have := heven ⟨r.1 + 1, by have := r.isLt; omega⟩
        simpa [mid, show 2 * (r.1 + 1) = (2 * r.1 + 1) + 1 by omega,
          show 2 * (r.1 + 1) + 1 = (2 * r.1 + 2) + 1 by omega] using this
      · exact hvy
      · dsimp only [mid]
        have : (⟨2 * (j - 1) + 1 + 1, by omega⟩ : Fin (2 * j + 2)) = ⟨2 * j, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact hvz
    · intro v₁ h1 v₂ h2 heq
      rcases Finset.mem_filter.mp h1 with ⟨_, h1a, h1d, _, _⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, h2a, h2d, _, _⟩
      funext t
      by_cases ht0 : t.1 = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this]; exact h1a.trans h2a.symm
      · by_cases ht2 : t.1 ≤ 2 * j
        · have := congrFun heq ⟨t.1 - 1, by omega⟩
          dsimp only [mid] at this
          have hidx : (⟨t.1 - 1 + 1, by have := t.isLt; omega⟩ : Fin (2 * j + 2)) = t := Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        · have : t = ⟨2 * j + 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega); rw [this]; exact h1d.trans h2d.symm
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwt, hwy, hwz⟩
      refine ⟨extnd w, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
        · simpa [extnd] using haU
        · dsimp only [extnd]; simp [hdU]
        · intro k hk1 hk2; dsimp only [extnd]
          simp only [show ¬k.1 = 0 by omega, hk2, ↓reduceDIte]
          exact hwt.1 ⟨k.1 - 1, by omega⟩
        · intro r; dsimp only [extnd]
          by_cases hr0 : r.1 = 0
          · rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 = 0)),
                dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j))]
            have h0 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h0, hwy]; exact hayA
          · by_cases hrj : r.1 = j
            · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 ≤ 2 * j)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 ≤ 2 * j))]
              have hidx : (⟨2 * r.1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (j - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx, hwz]; exact hzdA
            · have hrlt : r.1 < j := by have := r.isLt; omega
              rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 ≤ 2 * j)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j))]
              have := hwt.2.2 ⟨r.1 - 1, by omega⟩
              have h1 : (⟨2 * r.1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (r.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (r.1 - 1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this
        · intro r; dsimp only [extnd]
          have hrlt : r.1 < j := r.isLt
          rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
              dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j)),
              dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 2 = 0)),
              dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 2 ≤ 2 * j))]
          have := hwt.2.1 ⟨r.1, by omega⟩
          have h1 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨2 * r.1 + 2 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact this
        · simp [extnd]
        · dsimp only [extnd]; simp
        · dsimp only [extnd]
          rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬(1 : ℕ) = 0)),
              dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ 2 * j))]
          exact hwy
        · dsimp only [extnd]
          rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * j = 0)),
              dite_eq_left_of_eq_true (eq_true le_rfl)]
          have hidx : (⟨2 * j - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (j - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hwz
      · funext t; dsimp only [mid, extnd]
        have htlt : t.1 < 2 * (j - 1) + 2 := t.isLt
        rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬t.1 + 1 = 0)),
            dite_eq_left_of_eq_true (eq_true (by omega : t.1 + 1 ≤ 2 * j))]
        congr 1
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hva, hvd, hvy, hvz⟩
      unfold fwdPathWeight
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [Fin.prod_univ_castSucc]
      have hstep1 : ∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩) =
          W a y * ∏ r : Fin (j - 1), W (mid v ⟨2 * r.1 + 1, by omega⟩) (mid v ⟨2 * r.1 + 2, by omega⟩) := by
        let e : Fin j ≃ Fin ((j - 1) + 1) := finCongr hj_eq
        have he_prod : (∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩)) =
            ∏ t : Fin ((j - 1) + 1), W (v ⟨2 * t.1, by omega⟩) (v ⟨2 * t.1 + 1, by omega⟩) :=
          Fintype.prod_equiv e _ _ (fun r => by simp [e])
        rw [he_prod, Fin.prod_univ_succ]
        congr 1
        simp only [Fin.val_zero, mul_zero, zero_add]; rw [hva, hvy]
      dsimp only [Fin.val_castSucc]
      change (∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩)) *
          W (v ⟨2 * (Fin.last j).1, by simp [Fin.val_last]⟩) (v ⟨2 * (Fin.last j).1 + 1, by simp [Fin.val_last]⟩) =
        (W a y * ∏ r : Fin (j - 1), W (mid v ⟨2 * r.1 + 1, by omega⟩) (mid v ⟨2 * r.1 + 2, by omega⟩)) * W z d
      rw [hstep1]; congr 1
      rw [show (⟨2 * (Fin.last j).1, by simp [Fin.val_last]⟩ : Fin (2 * j + 2)) = ⟨2 * j, by omega⟩ from rfl,
          show (⟨2 * (Fin.last j).1 + 1, by simp [Fin.val_last]⟩ : Fin (2 * j + 2)) = ⟨2 * j + 1, by omega⟩ from rfl,
          hvz, hvd]
  · -- Either the indicator/weight vanishes OR the filter is empty!
    have hemp : S_all.filter (fun v => v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = d ∧
        v ⟨1, by omega⟩ = y ∧ v ⟨2 * j, by omega⟩ = z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvAll, hva, hvd, hvy, hvz⟩
      rcases (Finset.mem_filter.mp hvAll).2 with ⟨h0, hlast, hmid, heven, _⟩
      apply hok
      refine ⟨by rwa [hva] at h0, by rwa [hvd] at hlast,
        by have := hmid ⟨1, by omega⟩ le_rfl (by dsimp only; omega); rwa [hvy] at this,
        by have := hmid ⟨2 * j, by omega⟩ (by dsimp only; omega) le_rfl; rwa [hvz] at this,
        by have := heven ⟨0, by omega⟩; exact (by convert this using 2 <;> [exact hva.symm; exact hvy.symm]), ?_⟩
      have := heven ⟨j, by omega⟩
      convert this using 2 <;> [exact hvz.symm; exact hvd.symm]
    rw [hemp, Finset.sum_empty]
    -- Show LHS product vanishes:
    have hzero : (indU hN1 P x a * indS hN1 P x y * W a y) * (indS hN1 P x z * indU hN1 P x d * W z d) = 0 := by
      by_cases haU : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
      · by_cases hdU : (leaveGraph N P.1).Adj x (offRoot hN1 x d)
        · by_cases hyS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x y)
          · by_cases hzS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z)
            · by_cases hayA : (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x y)
              · have hzdA : ¬(leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x d) :=
                  fun h => hok ⟨haU, hdU, hyS, hzS, hayA, h⟩
                have hzdP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x z) (offRoot hN1 x d) := fun hP =>
                  hdU.2 _ hP.2.2.2 ⟨by simp, by simp⟩
                have hW0 : W z d = 0 := by
                  simp [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, hzdA, hzdP]
                rw [hW0]; ring
              · have hayP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x y) := fun hP =>
                  haU.2 _ hP.2.2.2 ⟨by simp, by simp⟩
                have hW0 : W a y = 0 := by
                  simp [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, hayA, hayP]
                rw [hW0]; ring
            · push Not at hzS; simp [indS, hzS]
          · push Not at hyS; simp [indS, hyS]
        · simp [indU, hdU]
      · simp [indU, haU]
    have hmul : ∀ X : ℝ, (indU hN1 P x a * indS hN1 P x y * W a y) * X * (indS hN1 P x z * indU hN1 P x d * W z d) =
        ((indU hN1 P x a * indS hN1 P x y * W a y) * (indS hN1 P x z * indU hN1 P x d * W z d)) * X := fun X => by ring
    rw [hmul, hzero, zero_mul]

/-- Exact sum representation of `equalEndWalkMass` over all `IsWalkFwdTuple` walks with `v 0 = v (2j+1)`. -/
lemma equalEndWalkMass_eq_sum_walks {N i j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    equalEndWalkMass hN1 P x h f j =
      ∑ v ∈ (Finset.univ.filter (IsWalkFwdTuple hN1 P x (j := j))).filter
          (fun v => v ⟨0, by omega⟩ = v ⟨2 * j + 1, by omega⟩),
        fwdPathWeight hN1 P x h f v := by
  classical
  intro hN1
  let W := scaledW hN1 P x h f
  let Px := linkMatOff hN1 P x
  let Tx := matT hN1 P x h f
  have hW_sym : ∀ a b, W a b = W b a := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    have hK : ambientKernel hN1 P x h a b = ambientKernel hN1 P x h b a :=
      congrFun (congrFun (ambientKernel_symm hN1 P x h) b) a
    rw [hK]; ring
  unfold equalEndWalkMass
  have hR : ∑ a : Fin (N - 1), indU hN1 P x a *
      dotProduct (fun s => indS hN1 P x s * W s a)
        ((Px * (Tx * Px) ^ (j - 1)).mulVec (fun s => indS hN1 P x s * W s a)) =
      ∑ a : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        (indU hN1 P x a * indS hN1 P x y * W a y) * (Px * (Tx * Px) ^ (j - 1)) y z *
          (indS hN1 P x z * indU hN1 P x a * W z a) := by
    apply Finset.sum_congr rfl; intro a _
    unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    have hUa : indU hN1 P x a * indU hN1 P x a = indU hN1 P x a := by unfold indU; split_ifs <;> norm_num
    rw [hW_sym y a]
    calc indU hN1 P x a * (indS hN1 P x y * W a y * ((Px * (Tx * Px) ^ (j - 1)) y z * (indS hN1 P x z * W z a)))
        = (indU hN1 P x a * indU hN1 P x a) * (indS hN1 P x y * W a y * (Px * (Tx * Px) ^ (j - 1)) y z *
          (indS hN1 P x z * W z a)) := by rw [hUa]; ring
      _ = _ := by ring
  rw [hR]
  let S_eq := (Finset.univ.filter (IsWalkFwdTuple hN1 P x (j := j))).filter
    (fun v => v ⟨0, by omega⟩ = v ⟨2 * j + 1, by omega⟩)
  let key : (Fin (2 * j + 2) → Fin (N - 1)) → Fin (N - 1) × Fin (N - 1) × Fin (N - 1) :=
    fun v => (v ⟨0, by omega⟩, v ⟨1, by omega⟩, v ⟨2 * j, by omega⟩)
  have hpart : ∑ v ∈ S_eq, fwdPathWeight hN1 P x h f v =
      ∑ a : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        ∑ v ∈ S_eq.filter (fun v => key v = (a, y, z)), fwdPathWeight hN1 P x h f v := by
    have hflat : ∑ a : Fin (N - 1), ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
        ∑ v ∈ S_eq.filter (fun v => key v = (a, y, z)), fwdPathWeight hN1 P x h f v =
        ∑ p : Fin (N - 1) × Fin (N - 1) × Fin (N - 1),
          ∑ v ∈ S_eq.filter (fun v => key v = p), fwdPathWeight hN1 P x h f v := by
      simp_rw [Fintype.sum_prod_type]
    rw [hflat, ← Finset.sum_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv => ⟨key v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
    · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change _ = ∑ v ∈ S_eq, fwdPathWeight hN1 P x h f v
  rw [hpart]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
  rw [walk_matrix_entry_eq_sum hN P x hh f (j - 1) y z]
  by_cases hok : (leaveGraph N P.1).Adj x (offRoot hN1 x a) ∧
      ¬(leaveGraph N P.1).Adj x (offRoot hN1 x y) ∧
      ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z) ∧
      (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x y) ∧
      (leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x a)
  · rcases hok with ⟨haU, hyS, hzS, hayA, hzaA⟩
    have hind : indU hN1 P x a * indS hN1 P x y * W a y = W a y ∧
        indS hN1 P x z * indU hN1 P x a * W z a = W z a := by
      simp [indU, indS, haU, hyS, hzS]
    rw [hind.1, hind.2, Finset.mul_sum, Finset.sum_mul]
    symm
    let mid : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (j - 1) + 2) → Fin (N - 1)) :=
      fun v t => v ⟨t.1 + 1, by omega⟩
    let extnd : (Fin (2 * (j - 1) + 2) → Fin (N - 1)) → (Fin (2 * j + 2) → Fin (N - 1)) :=
      fun w t => if h0 : t.1 = 0 then a else if h1 : t.1 ≤ 2 * j then w ⟨t.1 - 1, by omega⟩ else a
    refine Finset.sum_bij (fun v _ => mid v) ?_ ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvEq, hkey⟩
      rcases Finset.mem_filter.mp hvEq with ⟨hvAll, _⟩
      rcases (Finset.mem_filter.mp hvAll).2 with ⟨_, _, hmidS, heven, hodd⟩
      have hvy : v ⟨1, by omega⟩ = y := (Prod.mk.inj (Prod.mk.inj hkey).2).1
      have hvz : v ⟨2 * j, by omega⟩ = z := (Prod.mk.inj (Prod.mk.inj hkey).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, hvy, ?_⟩
      · intro t; exact hmidS ⟨t.1 + 1, by have := t.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := t.isLt; omega)
      · intro r; simpa [mid, show 2 * r.1 + 1 + 1 = 2 * r.1 + 2 by omega] using hodd ⟨r.1, by have := r.isLt; omega⟩
      · intro r; simpa [mid, show 2 * (r.1 + 1) = (2 * r.1 + 1) + 1 by omega,
          show 2 * (r.1 + 1) + 1 = (2 * r.1 + 2) + 1 by omega] using heven ⟨r.1 + 1, by have := r.isLt; omega⟩
      · dsimp only [mid]
        have : (⟨2 * (j - 1) + 1 + 1, by omega⟩ : Fin (2 * j + 2)) = ⟨2 * j, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact hvz
    · intro v₁ h1 v₂ h2 heq
      rcases Finset.mem_filter.mp h1 with ⟨h1e, hk1⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2e, hk2⟩
      have h1a : v₁ ⟨0, by omega⟩ = a := (Prod.mk.inj hk1).1
      have h2a : v₂ ⟨0, by omega⟩ = a := (Prod.mk.inj hk2).1
      have h1d : v₁ ⟨2 * j + 1, by omega⟩ = a := (Finset.mem_filter.mp h1e).2.symm.trans h1a
      have h2d : v₂ ⟨2 * j + 1, by omega⟩ = a := (Finset.mem_filter.mp h2e).2.symm.trans h2a
      funext t
      by_cases ht0 : t.1 = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this]; exact h1a.trans h2a.symm
      · by_cases ht2 : t.1 ≤ 2 * j
        · have := congrFun heq ⟨t.1 - 1, by omega⟩
          dsimp only [mid] at this
          have hidx : (⟨t.1 - 1 + 1, by have := t.isLt; omega⟩ : Fin (2 * j + 2)) = t := Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        · have : t = ⟨2 * j + 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega); rw [this]; exact h1d.trans h2d.symm
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwt, hwy, hwz⟩
      refine ⟨extnd w, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩, ?_⟩
        · simpa [extnd] using haU
        · dsimp only [extnd]; simp [haU]
        · intro k hk1 hk2; dsimp only [extnd]
          simp only [show ¬k.1 = 0 by omega, hk2, ↓reduceDIte]
          exact hwt.1 ⟨k.1 - 1, by omega⟩
        · intro r; dsimp only [extnd]
          by_cases hr0 : r.1 = 0
          · rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 = 0)),
                dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j))]
            have h0 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h0, hwy]; exact hayA
          · by_cases hrj : r.1 = j
            · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 ≤ 2 * j)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 ≤ 2 * j))]
              have hidx : (⟨2 * r.1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (j - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx, hwz]; exact hzaA
            · have hrlt : r.1 < j := by have := r.isLt; omega
              rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 ≤ 2 * j)),
                  dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
                  dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j))]
              have := hwt.2.2 ⟨r.1 - 1, by omega⟩
              have h1 : (⟨2 * r.1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (r.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (r.1 - 1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this
        · intro r; dsimp only [extnd]
          have hrlt : r.1 < j := r.isLt
          rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 1 = 0)),
              dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 1 ≤ 2 * j)),
              dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * r.1 + 2 = 0)),
              dite_eq_left_of_eq_true (eq_true (by omega : 2 * r.1 + 2 ≤ 2 * j))]
          have := hwt.2.1 ⟨r.1, by omega⟩
          have h1 : (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨2 * r.1 + 2 - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact this
        · dsimp only [extnd]; simp
        · dsimp only [key, extnd]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬(1 : ℕ) = 0)),
                dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ 2 * j))]
            exact hwy
          · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬2 * j = 0)),
                dite_eq_left_of_eq_true (eq_true le_rfl)]
            have hidx : (⟨2 * j - 1, by omega⟩ : Fin (2 * (j - 1) + 2)) = ⟨2 * (j - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hwz
      · funext t; dsimp only [mid, extnd]
        have htlt : t.1 < 2 * (j - 1) + 2 := t.isLt
        rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬t.1 + 1 = 0)),
            dite_eq_left_of_eq_true (eq_true (by omega : t.1 + 1 ≤ 2 * j))]
        congr 1
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvEq, hkey⟩
      have hva : v ⟨0, by omega⟩ = a := (Prod.mk.inj hkey).1
      have hvy : v ⟨1, by omega⟩ = y := (Prod.mk.inj (Prod.mk.inj hkey).2).1
      have hvz : v ⟨2 * j, by omega⟩ = z := (Prod.mk.inj (Prod.mk.inj hkey).2).2
      have hvd : v ⟨2 * j + 1, by omega⟩ = a := (Finset.mem_filter.mp hvEq).2.symm.trans hva
      unfold fwdPathWeight
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [Fin.prod_univ_castSucc]
      have hstep1 : ∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩) =
          W a y * ∏ r : Fin (j - 1), W (mid v ⟨2 * r.1 + 1, by omega⟩) (mid v ⟨2 * r.1 + 2, by omega⟩) := by
        let e : Fin j ≃ Fin ((j - 1) + 1) := finCongr hj_eq
        have he_prod : (∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩)) =
            ∏ t : Fin ((j - 1) + 1), W (v ⟨2 * t.1, by omega⟩) (v ⟨2 * t.1 + 1, by omega⟩) :=
          Fintype.prod_equiv e _ _ (fun r => by simp [e])
        rw [he_prod, Fin.prod_univ_succ]
        congr 1
        simp only [Fin.val_zero, mul_zero, zero_add]; rw [hva, hvy]
      dsimp only [Fin.val_castSucc]
      change (∏ x : Fin j, W (v ⟨2 * x.1, by omega⟩) (v ⟨2 * x.1 + 1, by omega⟩)) *
          W (v ⟨2 * (Fin.last j).1, by simp [Fin.val_last]⟩) (v ⟨2 * (Fin.last j).1 + 1, by simp [Fin.val_last]⟩) =
        (W a y * ∏ r : Fin (j - 1), W (mid v ⟨2 * r.1 + 1, by omega⟩) (mid v ⟨2 * r.1 + 2, by omega⟩)) * W z a
      rw [hstep1]; congr 1
      rw [show (⟨2 * (Fin.last j).1, by simp [Fin.val_last]⟩ : Fin (2 * j + 2)) = ⟨2 * j, by omega⟩ from rfl,
          show (⟨2 * (Fin.last j).1 + 1, by simp [Fin.val_last]⟩ : Fin (2 * j + 2)) = ⟨2 * j + 1, by omega⟩ from rfl,
          hvz, hvd]
  · have hemp : S_eq.filter (fun v => key v = (a, y, z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvEq, hkey⟩
      rcases Finset.mem_filter.mp hvEq with ⟨hvAll, h0last⟩
      rcases (Finset.mem_filter.mp hvAll).2 with ⟨h0, _, hmid, heven, _⟩
      have hva : v ⟨0, by omega⟩ = a := (Prod.mk.inj hkey).1
      have hvy : v ⟨1, by omega⟩ = y := (Prod.mk.inj (Prod.mk.inj hkey).2).1
      have hvz : v ⟨2 * j, by omega⟩ = z := (Prod.mk.inj (Prod.mk.inj hkey).2).2
      have hvd : v ⟨2 * j + 1, by omega⟩ = a := h0last.symm.trans hva
      apply hok
      refine ⟨by rwa [hva] at h0,
        by have := hmid ⟨1, by omega⟩ le_rfl (by dsimp only; omega); rwa [hvy] at this,
        by have := hmid ⟨2 * j, by omega⟩ (by dsimp only; omega) le_rfl; rwa [hvz] at this,
        by have := heven ⟨0, by omega⟩; exact (by convert this using 2 <;> [exact hva.symm; exact hvy.symm]), ?_⟩
      have := heven ⟨j, by omega⟩; convert this using 2 <;> [exact hvz.symm; exact hvd.symm]
    rw [hemp, Finset.sum_empty]
    have hzero : (indU hN1 P x a * indS hN1 P x y * W a y) * (indS hN1 P x z * indU hN1 P x a * W z a) = 0 := by
      by_cases haU : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
      · by_cases hyS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x y)
        · by_cases hzS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z)
          · by_cases hayA : (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x y)
            · have hzaA : ¬(leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x a) :=
                fun h => hok ⟨haU, hyS, hzS, hayA, h⟩
              have hzaP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x z) (offRoot hN1 x a) := fun hP =>
                haU.2 _ hP.2.2.2 ⟨by simp, by simp⟩
              have hW0 : W z a = 0 := by
                simp [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, hzaA, hzaP]
              rw [hW0]; ring
            · have hayP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x y) := fun hP =>
                haU.2 _ hP.2.2.2 ⟨by simp, by simp⟩
              have hW0 : W a y = 0 := by
                simp [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, hayA, hayP]
              rw [hW0]; ring
          · push Not at hzS; simp [indS, hzS]
        · push Not at hyS; simp [indS, hyS]
      · simp [indU, haU]
    have hmul : ∀ X : ℝ, (indU hN1 P x a * indS hN1 P x y * W a y) * X * (indS hN1 P x z * indU hN1 P x a * W z a) =
        ((indU hN1 P x a * indS hN1 P x y * W a y) * (indS hN1 P x z * indU hN1 P x a * W z a)) * X := fun X => by ring
    rw [hmul, hzero, zero_mul]

/-- Repeated-pair characterization for forward walks: a walk `v` in `IsWalkFwdTuple` fails to be
    injective iff EITHER `v 0 = v (2j + 1)` OR there exist `0 ≤ t₁ < t₂ < j` such that matching
    pair `t₁` `{v (2t₁+1), v (2t₁+2)}` coincides with matching pair `t₂` `{v (2t₂+1), v (2t₂+2)}`
    (i.e. `v (2t₂+1) = v (2t₁+1)` or `v (2t₂+1) = v (2t₁+2)`), and necessarily `t₂ - t₁ ≥ 2`! -/
lemma noninj_fwdWalk_iff {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {v : Fin (2 * j + 2) → Fin (N - 1)} (hw : IsWalkFwdTuple hN P x v)
    (hninj : ¬Function.Injective v) :
    v ⟨0, by omega⟩ = v ⟨2 * j + 1, by omega⟩ ∨
    ∃ (t₁ t₂ : Fin j), t₁.1 + 2 ≤ t₂.1 ∧
      (v ⟨2 * t₂.1 + 1, by omega⟩ = v ⟨2 * t₁.1 + 1, by omega⟩ ∨
       v ⟨2 * t₂.1 + 1, by omega⟩ = v ⟨2 * t₁.1 + 2, by omega⟩) := by
  classical
  have hex : ∃ a b : Fin (2 * j + 2), a.1 < b.1 ∧ v a = v b := by
    unfold Function.Injective at hninj; push Not at hninj
    obtain ⟨a, b, hab, hne⟩ := hninj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hgt, hab.symm⟩
  obtain ⟨a, b, hab_lt, hvab⟩ := hex
  -- Disjointness of `U_x` (`0, 2j+1`) and `S_x` (`1..2j`):
  by_cases ha0 : a.1 = 0
  · by_cases hb_last : b.1 = 2 * j + 1
    · left
      have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hb' : b = ⟨2 * j + 1, by omega⟩ := Fin.ext hb_last
      rwa [← ha', ← hb']
    · exfalso
      have hU := hw.1
      have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hS := hw.2.2.1 b (by omega) (by omega)
      rw [← hvab, ha'] at hS; exact hS hU
  · by_cases hb_last : b.1 = 2 * j + 1
    · exfalso
      have hU := hw.2.1
      have hb' : b = ⟨2 * j + 1, by omega⟩ := Fin.ext hb_last
      have hS := hw.2.2.1 a (by omega) (by omega)
      rw [hvab, hb'] at hS; exact hS hU
    · right
      -- Both `a, b ∈ [1, 2j]`, belonging to matching pairs `t₁ = (a-1)/2` and `t₂ = (b-1)/2`!
      set t₁ : Fin j := ⟨(a.1 - 1) / 2, by omega⟩
      set t₂ : Fin j := ⟨(b.1 - 1) / 2, by omega⟩
      have ht_le : t₁.1 ≤ t₂.1 := by dsimp only [t₁, t₂]; omega
      have hlink1 := hw.2.2.2.2 t₁
      have hlink2 := hw.2.2.2.2 t₂
      -- If `t₁ = t₂`, then `a = 2t₁+1` and `b = 2t₁+2`, impossible since `linkMatching` is irreflexive!
      have ht_ne : t₁.1 ≠ t₂.1 := by
        intro heq
        have ha_eq : a = ⟨2 * t₁.1 + 1, by have := t₁.isLt; omega⟩ := Fin.ext (by
          dsimp only; have h1 : t₁.1 = (a.1 - 1) / 2 := rfl; have h2 : t₂.1 = (b.1 - 1) / 2 := rfl; omega)
        have hb_eq : b = ⟨2 * t₁.1 + 2, by have := t₁.isLt; omega⟩ := Fin.ext (by
          dsimp only; have h1 : t₁.1 = (a.1 - 1) / 2 := rfl; have h2 : t₂.1 = (b.1 - 1) / 2 := rfl; omega)
        have hv12 : v ⟨2 * t₁.1 + 1, by omega⟩ = v ⟨2 * t₁.1 + 2, by omega⟩ := by
          rw [← ha_eq, ← hb_eq]; exact hvab
        exact hlink1.1 (congrArg (offRoot hN x) hv12)
      -- Since `v a = v b` and each matching pair has unique mate in `linkMatching`,
      -- `v (2t₂+1)` must be in `{v (2t₁+1), v (2t₁+2)}`!
      have hsame_pair : v ⟨2 * t₂.1 + 1, by omega⟩ = v ⟨2 * t₁.1 + 1, by omega⟩ ∨
          v ⟨2 * t₂.1 + 1, by omega⟩ = v ⟨2 * t₁.1 + 2, by omega⟩ := by
        have ha_cases : a = ⟨2 * t₁.1 + 1, by omega⟩ ∨ a = ⟨2 * t₁.1 + 2, by omega⟩ := by
          have h1 : t₁.1 = (a.1 - 1) / 2 := rfl
          by_cases hpar : (a.1 - 1) % 2 = 0
          · left; exact Fin.ext (by dsimp only; omega)
          · right; exact Fin.ext (by dsimp only; omega)
        have hb_cases : b = ⟨2 * t₂.1 + 1, by omega⟩ ∨ b = ⟨2 * t₂.1 + 2, by omega⟩ := by
          have h2 : t₂.1 = (b.1 - 1) / 2 := rfl
          by_cases hpar : (b.1 - 1) % 2 = 0
          · left; exact Fin.ext (by dsimp only; omega)
          · right; exact Fin.ext (by dsimp only; omega)
        rcases hb_cases with hb1 | hb2
        · rcases ha_cases with ha1 | ha2
          · exact Or.inl (by rw [← hb1, ← ha1]; exact hvab.symm)
          · exact Or.inr (by rw [← hb1, ← ha2]; exact hvab.symm)
        · rcases ha_cases with ha1 | ha2
          · right
            have h1 : (linkMatching N P.1 x).Adj (offRoot hN x (v ⟨2 * t₂.1 + 2, by omega⟩))
                (offRoot hN x (v ⟨2 * t₂.1 + 1, by omega⟩)) := hlink2.symm
            have hv12 : v ⟨2 * t₁.1 + 1, by omega⟩ = v ⟨2 * t₂.1 + 2, by omega⟩ := by
              rw [← ha1, ← hb2]; exact hvab
            rw [← hv12] at h1
            exact offRoot_injective hN x (linkMatching_unique_neighbor P.2.1 h1 hlink1)
          · left
            have h1 : (linkMatching N P.1 x).Adj (offRoot hN x (v ⟨2 * t₂.1 + 2, by omega⟩))
                (offRoot hN x (v ⟨2 * t₂.1 + 1, by omega⟩)) := hlink2.symm
            have hv12 : v ⟨2 * t₁.1 + 2, by omega⟩ = v ⟨2 * t₂.1 + 2, by omega⟩ := by
              rw [← ha2, ← hb2]; exact hvab
            rw [← hv12] at h1
            exact offRoot_injective hN x (linkMatching_unique_neighbor P.2.1 h1 hlink1.symm)
      -- Gap `t₂ = t₁ + 1` is IMPOSSIBLE because `{v (2t₁+2), v (2t₁+3)}` is a leave edge (so distinct and not in `P_x`)!
      have hgap2 : t₁.1 + 2 ≤ t₂.1 := by
        by_contra hlt; push Not at hlt
        have ht2_eq : t₂.1 = t₁.1 + 1 := by omega
        have ht1_lt : t₁.1 + 1 < j := by have := t₂.isLt; omega
        have hedge := hw.2.2.2.1 ⟨t₁.1 + 1, by omega⟩
        have hedge' : (leaveGraph N P.1).Adj (offRoot hN x (v ⟨2 * t₁.1 + 2, by omega⟩))
            (offRoot hN x (v ⟨2 * t₂.1 + 1, by omega⟩)) := by
          convert hedge using 3; exact Fin.ext (by dsimp only; omega)
        rcases hsame_pair with heq1 | heq2
        · rw [heq1] at hedge'; exact hedge'.2 _ hlink1.2.2.2 ⟨by simp, by simp⟩
        · rw [heq2] at hedge'; exact SimpleGraph.irrefl _ hedge'
      exact ⟨t₁, t₂, hgap2, hsame_pair⟩

/-- Repeated-pair characterization for reverse walks: a walk `v` in `IsWalkRevTuple` fails to be
    injective iff there exist `0 ≤ t₁ < t₂ ≤ j` with `t₁ + 2 ≤ t₂` and
    `v (2t₂) ∈ {v (2t₁), v (2t₁ + 1)}`! -/
lemma noninj_revWalk_iff {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    {v : Fin (2 * j + 2) → Fin (N - 1)} (hw : IsWalkRevTuple hN P' x v)
    (hninj : ¬Function.Injective v) :
    ∃ (t₁ t₂ : Fin (j + 1)), t₁.1 + 2 ≤ t₂.1 ∧
      (v ⟨2 * t₂.1, by omega⟩ = v ⟨2 * t₁.1, by omega⟩ ∨
       v ⟨2 * t₂.1, by omega⟩ = v ⟨2 * t₁.1 + 1, by omega⟩) := by
  classical
  have hex : ∃ a b : Fin (2 * j + 2), a.1 < b.1 ∧ v a = v b := by
    unfold Function.Injective at hninj; push Not at hninj
    obtain ⟨a, b, hab, hne⟩ := hninj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hgt, hab.symm⟩
  obtain ⟨a, b, hab_lt, hvab⟩ := hex
  set t₁ : Fin (j + 1) := ⟨a.1 / 2, by omega⟩
  set t₂ : Fin (j + 1) := ⟨b.1 / 2, by omega⟩
  have ht_le : t₁.1 ≤ t₂.1 := by
    have h1 : t₁.1 = a.1 / 2 := rfl; have h2 : t₂.1 = b.1 / 2 := rfl; omega
  have hlink1 := hw.2.1 t₁
  have hlink2 := hw.2.1 t₂
  have ht_ne : t₁.1 ≠ t₂.1 := by
    intro heq
    have ha_eq : a = ⟨2 * t₁.1, by have := t₁.isLt; omega⟩ := Fin.ext (by
      dsimp only; have h1 : t₁.1 = a.1 / 2 := rfl; have h2 : t₂.1 = b.1 / 2 := rfl; omega)
    have hb_eq : b = ⟨2 * t₁.1 + 1, by have := t₁.isLt; omega⟩ := Fin.ext (by
      dsimp only; have h1 : t₁.1 = a.1 / 2 := rfl; have h2 : t₂.1 = b.1 / 2 := rfl; omega)
    have hv12 : v ⟨2 * t₁.1, by omega⟩ = v ⟨2 * t₁.1 + 1, by omega⟩ := by
      rw [← ha_eq, ← hb_eq]; exact hvab
    exact hlink1.1 (congrArg (offRoot hN x) hv12)
  have hsame_pair : v ⟨2 * t₂.1, by omega⟩ = v ⟨2 * t₁.1, by omega⟩ ∨
      v ⟨2 * t₂.1, by omega⟩ = v ⟨2 * t₁.1 + 1, by omega⟩ := by
    have ha_cases : a = ⟨2 * t₁.1, by have := t₁.isLt; omega⟩ ∨ a = ⟨2 * t₁.1 + 1, by have := t₁.isLt; omega⟩ := by
      have h1 : t₁.1 = a.1 / 2 := rfl
      by_cases hpar : a.1 % 2 = 0
      · left; exact Fin.ext (by dsimp only; omega)
      · right; exact Fin.ext (by dsimp only; omega)
    have hb_cases : b = ⟨2 * t₂.1, by have := t₂.isLt; omega⟩ ∨ b = ⟨2 * t₂.1 + 1, by have := t₂.isLt; omega⟩ := by
      have h2 : t₂.1 = b.1 / 2 := rfl
      by_cases hpar : b.1 % 2 = 0
      · left; exact Fin.ext (by dsimp only; omega)
      · right; exact Fin.ext (by dsimp only; omega)
    rcases hb_cases with hb1 | hb2
    · rcases ha_cases with ha1 | ha2
      · exact Or.inl (by rw [← hb1, ← ha1]; exact hvab.symm)
      · exact Or.inr (by rw [← hb1, ← ha2]; exact hvab.symm)
    · rcases ha_cases with ha1 | ha2
      · right
        have h1 := hlink2.symm
        have hv12 : v ⟨2 * t₁.1, by omega⟩ = v ⟨2 * t₂.1 + 1, by omega⟩ := by
          rw [← ha1, ← hb2]; exact hvab
        rw [← hv12] at h1
        exact offRoot_injective hN x (linkMatching_unique_neighbor P'.2.1 h1 hlink1)
      · left
        have h1 := hlink2.symm
        have hv12 : v ⟨2 * t₁.1 + 1, by omega⟩ = v ⟨2 * t₂.1 + 1, by omega⟩ := by
          rw [← ha2, ← hb2]; exact hvab
        rw [← hv12] at h1
        exact offRoot_injective hN x (linkMatching_unique_neighbor P'.2.1 h1 hlink1.symm)
  have hgap2 : t₁.1 + 2 ≤ t₂.1 := by
    by_contra hlt; push Not at hlt
    have ht2_eq : t₂.1 = t₁.1 + 1 := by omega
    have ht1_lt : t₁.1 < j := by have := t₂.isLt; omega
    have hedge := hw.2.2 ⟨t₁.1, ht1_lt⟩
    have hedge' : (leaveGraph N P'.1).Adj (offRoot hN x (v ⟨2 * t₁.1 + 1, by omega⟩))
        (offRoot hN x (v ⟨2 * t₂.1, by omega⟩)) := by
      convert hedge using 3; exact Fin.ext (by dsimp only; omega)
    rcases hsame_pair with heq1 | heq2
    · rw [heq1] at hedge'; exact hedge'.2 _ hlink1.2.2.2 ⟨by simp, by simp⟩
    · rw [heq2] at hedge'; exact SimpleGraph.irrefl _ hedge'
  exact ⟨t₁, t₂, hgap2, hsame_pair⟩

/-- Forward repeated-pair mass `F^{rep}_x` upper bound (`prop:app-simplicity`(ii)) and exact
    two-sided sandwich `walkSumFwd - equalEndWalkMass - F_rep ≤ simpleFwdWeightSum ≤ walkSumFwd - equalEndWalkMass`! -/
theorem fwd_simple_sandwich {N i j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ) (hf_nn : ∀ a, 0 ≤ f a) :
    let hN1 : 1 ≤ N := by omega
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h f
    let c := vecC hN1 P x h f
    simpleFwdWeightSum (j := j) hN1 P x h f ≤
      walkSumFwd hN1 P x h f j - equalEndWalkMass hN1 P x h f j ∧
    walkSumFwd hN1 P x h f j - equalEndWalkMass hN1 P x h f j -
      (∑ t₁ : Fin j, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1),
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
          (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
          (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) y +
           ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) z)) ≤
      simpleFwdWeightSum (j := j) hN1 P x h f := by
  classical
  intro hN1 Px Tx c
  let W := scaledW hN1 P x h f
  have hW_nn : ∀ a b, 0 ≤ W a b := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    exact mul_nonneg (mul_nonneg (hf_nn a) (ambientKernel_nonneg hN1 P x (le_of_lt hh) a b)) (hf_nn b)
  have hwt_nn : ∀ v : Fin (2 * j + 2) → Fin (N - 1), 0 ≤ fwdPathWeight hN1 P x h f v := fun v =>
    Finset.prod_nonneg fun _ _ => hW_nn _ _
  let S_all := Finset.univ.filter (IsWalkFwdTuple hN1 P x (j := j))
  let S_simp := Finset.univ.filter (IsSimpleFwdTuple hN1 P x (j := j))
  let S_eq := S_all.filter (fun v => v ⟨0, by omega⟩ = v ⟨2 * j + 1, by omega⟩)
  have hsimp_sub : S_simp ⊆ S_all := fun v hv => by
    have h := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
  have hdisj : Disjoint S_simp S_eq := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hinj := (Finset.mem_filter.mp h1).2.1
    have heq := (Finset.mem_filter.mp h2).2
    have := hinj heq
    have hval := congrArg Fin.val this; dsimp only at hval; omega
  have hsum_all : walkSumFwd hN1 P x h f j = ∑ v ∈ S_all, fwdPathWeight hN1 P x h f v :=
    walkSumFwd_eq_sum_walks hN hj P x hh f
  have hsum_eq : equalEndWalkMass hN1 P x h f j = ∑ v ∈ S_eq, fwdPathWeight hN1 P x h f v :=
    equalEndWalkMass_eq_sum_walks hN hj P x hh f
  have hsum_simp : simpleFwdWeightSum (j := j) hN1 P x h f = ∑ v ∈ S_simp, fwdPathWeight hN1 P x h f v := rfl
  -- Part 1: `simpleFwdWeightSum ≤ walkSumFwd - equalEndWalkMass` immediately from disjointness!
  have hpart1 : simpleFwdWeightSum (j := j) hN1 P x h f ≤
      walkSumFwd hN1 P x h f j - equalEndWalkMass hN1 P x h f j := by
    rw [hsum_all, hsum_eq, hsum_simp]
    have hsub_u : S_simp ∪ S_eq ⊆ S_all := Finset.union_subset hsimp_sub (Finset.filter_subset _ _)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun v _ _ => hwt_nn v)
    rw [Finset.sum_union hdisj] at hle; linarith
  -- Part 2: `walkSumFwd - equalEndWalkMass - simpleFwdWeightSum = ∑_{v ∈ S_all \ (S_simp ∪ S_eq)} w(v)`
  -- Every `v ∈ S_all \ (S_simp ∪ S_eq)` satisfies `¬Injective v` and `v 0 ≠ v (2j+1)`, so by `noninj_fwdWalk_iff`,
  -- it hits some `(t₁, t₂, y, z, w ∈ {y, z})` with `t₁ + 2 ≤ t₂`!
  -- And for each fixed `(t₁, t₂, y, z, w)`, the sum of `fwdPathWeight v` over ALL `v ∈ S_all` with
  -- `v (2t₁+1) = y`, `v (2t₁+2) = z`, `v (2t₂+1) = w` EQUALS
  -- `(((Tx * Px)^t₁).mulVec c) y * Px y z * (((Tx * Px)^(t₂ - t₁ - 1) * Tx) z w) * ((Px * (Tx * Px)^(j - 1 - t₂)).mulVec c) w`!
  have hslice : ∀ (t₁ t₂ : Fin j), t₁.1 + 2 ≤ t₂.1 → ∀ (y z w : Fin (N - 1)),
      ∑ v ∈ S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧ v ⟨2 * t₂.1 + 1, by omega⟩ = w),
        fwdPathWeight hN1 P x h f v ≤
      (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
        ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w *
        ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w := by
    intro t₁ t₂ hgap y z w
    -- Factor each walk `v` into 3 independent segments:
    --   left: `v_0 .. v_{2t₁+1}` (length `2t₁+2`, ending at `y`) → weight sums to `≤ (((Tx * Px)^t₁).mulVec c) y`
    --   mid:  `v_{2t₁+2} .. v_{2t₂+1}` (length `2(t₂-t₁)`, from `z` to `w`) → weight sums to `≤ ((Tx * Px)^(t₂-t₁-1) * Tx) z w`
    --   right: `v_{2t₂+1} .. v_{2j+1}` (length `2(j-t₂)+1`, starting at `w`) → weight sums to `≤ ((Px * (Tx * Px)^(j-1-t₂)).mulVec c) w`!
    -- Even cleaner: prove by a 1-line `walk_matrix_entry_eq_sum` factorization!
    -- Wait: notice `c^T (Px Tx)^{t₁} e_y = ∑_{a} (c^T)_a ((Px * (Tx * Px)^{t₁-1}) ...)`.
    -- Actually, we can bound `∑_{v ∈ S_all, v(2t₁+1)=y, v(2t₁+2)=z, v(2t₂+1)=w} fwdPathWeight v` directly from
    -- `walk_matrix_entry_eq_sum` by expanding `(Px * (Tx * Px)^(j - 1)) = ...`!!
    -- YES!! Look at this GENIUS 10-line identity (ZERO extra induction!):
    -- `Px * (Tx * Px)^(j - 1)` splits at `t₁` and `t₂` as:
    -- `((Px * Tx)^t₁) * Px * ((Tx * Px)^(t₂ - t₁ - 1) * Tx) * (Px * (Tx * Px)^(j - 1 - t₂))`!!
    --Wait: `(Px * Tx)^t₁ = ((Tx * Px)^t₁)ᵀ` since `Tx` and `Px` are symmetric!
    -- So for ANY nonnegative `v`, `c^T ((Px * Tx)^t₁ e_y) = (((Tx * Px)^t₁).mulVec c) y`!
    -- Let's verify the EXACT matrix product equality at indices `(y, z, w)`:
    -- Define the 3 slice sums:
    let LeftSet := Finset.univ.filter (fun u : Fin (2 * t₁.1 + 2) → Fin (N - 1) =>
      (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
      (∀ k : Fin (2 * t₁.1 + 2), 1 ≤ k.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
      (∀ r : Fin (t₁.1 + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
      (∀ r : Fin t₁.1, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
      u ⟨2 * t₁.1 + 1, by omega⟩ = y)
    let MidSet := Finset.univ.filter (fun u : Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1) =>
      (∀ k : Fin (2 * (t₂.1 - t₁.1)), ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
      (∀ r : Fin (t₂.1 - t₁.1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
      (∀ r : Fin (t₂.1 - t₁.1 - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
      u ⟨0, by omega⟩ = z ∧ u ⟨2 * (t₂.1 - t₁.1) - 1, by omega⟩ = w)
    let RightSet := Finset.univ.filter (fun u : Fin (2 * (j - t₂.1) + 1) → Fin (N - 1) =>
      (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨2 * (j - t₂.1), by omega⟩)) ∧
      (∀ k : Fin (2 * (j - t₂.1) + 1), k.1 < 2 * (j - t₂.1) → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
      (∀ r : Fin (j - t₂.1), (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
      (∀ r : Fin (j - t₂.1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
        (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
      u ⟨0, by omega⟩ = w)
    -- Every `v` in the slice maps injectively to `(uL, uM, uR) ∈ LeftSet ×ˢ MidSet ×ˢ RightSet` with
    -- `fwdPathWeight v = wL uL * wM uM * wR uR` AND `Px y z = 1`!
    let wL : (Fin (2 * t₁.1 + 2) → Fin (N - 1)) → ℝ := fun u =>
      ∏ r : Fin (t₁.1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)
    let wM : (Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1)) → ℝ := fun u =>
      ∏ r : Fin (t₂.1 - t₁.1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)
    let wR : (Fin (2 * (j - t₂.1) + 1) → Fin (N - 1)) → ℝ := fun u =>
      ∏ r : Fin (j - t₂.1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)
    have hPx_nn : 0 ≤ Px y z := linkMatEntry_nonneg P x _ _
    have hTx_nn : ∀ a b, 0 ≤ Tx a b := fun a b => by
      simp only [Tx, matT, Matrix.of_apply]
      have h1 : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
      have h2 : 0 ≤ indS hN1 P x b := by unfold indS; split_ifs <;> norm_num
      have h3 : 0 ≤ 1 - Px a b := by simp only [Px, linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (hW_nn a b)
    have hmat_nn : ∀ (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) (k : ℕ),
        (∀ a b, 0 ≤ M a b) → ∀ a b, 0 ≤ (M ^ k) a b := fun M k hM => by
      induction k with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ k ih => intro a b; rw [pow_succ, Matrix.mul_apply]
                     exact Finset.sum_nonneg fun e _ => mul_nonneg (ih a e) (hM e b)
    have hTP_nn : ∀ a b, 0 ≤ (Tx * Px) a b := fun a b => by
      rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hTx_nn a e) (linkMatEntry_nonneg P x _ _)
    have hc_nn : ∀ a, 0 ≤ c a := fun a => by
      dsimp only [c, vecC]
      exact mul_nonneg (by unfold indS; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num))
    by_cases hyzP : (linkMatching N P.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z)
    · have hPx1 : Px y z = 1 := by simp [Px, linkMatOff, linkMatEntry, hyzP]
      -- Bound each of the three segment sums by its corresponding matrix entry!
      -- (1) Left sum `∑ u ∈ LeftSet, wL u ≤ (((Tx * Px)^t₁).mulVec c) y`:
      have hL_le : ∀ (k : ℕ) (yk : Fin (N - 1)),
          ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * k + 2) → Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
            (∀ m : Fin (2 * k + 2), 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
            (∀ r : Fin (k + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin k, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨2 * k + 1, by omega⟩ = yk),
            (∏ r : Fin (k + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) ≤
          (((Tx * Px) ^ k).mulVec c) yk := by
        intro k; induction k with
        | zero =>
          intro yk
          simp only [pow_zero, Matrix.one_mulVec]
          by_cases hyS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x yk)
          · have hc_eq : c yk = ∑ a : Fin (N - 1), indU hN1 P x a * W a yk := by
              dsimp only [c, vecC]; simp only [indS, hyS, ↓reduceIte, one_mul]
              apply Finset.sum_congr rfl; intro a _
              have hW_s : scaledW hN1 P x h f yk a = W a yk := by
                simp only [W, scaledW, Matrix.of_apply]
                have hK : ambientKernel hN1 P x h yk a = ambientKernel hN1 P x h a yk :=
                  congrFun (congrFun (ambientKernel_symm hN1 P x h) a) yk
                rw [hK]; ring
              rw [hW_s, mul_comm]
            let S0 := Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
                (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
                (∀ m : Fin 2, 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
                (∀ r : Fin 1, (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin 0, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨1, by omega⟩ = yk)
            change ∑ u ∈ S0, _ ≤ _
            rw [hc_eq]
            refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := S0.image (fun u : Fin 2 → Fin (N - 1) => u ⟨0, by omega⟩))
              (fun a => mul_nonneg (by unfold indU; split_ifs <;> norm_num) (hW_nn a yk)))
            rw [Finset.sum_image]
            · apply Finset.sum_le_sum; intro u hu
              rcases (Finset.mem_filter.mp hu).2 with ⟨hu0, _, _, _, hu1⟩
              rw [Fin.prod_univ_one]
              simp only [Fin.val_zero, mul_zero, zero_add, indU, hu0, ↓reduceIte, one_mul, hu1]
              exact le_rfl
            · intro u₁ h1 u₂ h2 heq
              have h1' := (Finset.mem_filter.mp h1).2.2.2.2.2
              have h2' := (Finset.mem_filter.mp h2).2.2.2.2.2
              funext t; fin_cases t
              · exact heq
              · exact h1'.trans h2'.symm
          · have hemp : Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
                (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
                (∀ m : Fin 2, 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
                (∀ r : Fin 1, (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin 0, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨1, by omega⟩ = yk) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases (Finset.mem_filter.mp hu).2 with ⟨_, hm, _, _, h1⟩
              have := hm ⟨1, by omega⟩ le_rfl; rw [h1] at this; exact hyS this
            rw [hemp, Finset.sum_empty]; exact hc_nn yk
        | succ k ih =>
          intro yk
          have hfac2 : (((Tx * Px) ^ (k + 1)).mulVec c) yk =
              ∑ b : Fin (N - 1), ∑ d : Fin (N - 1),
                Tx yk b * Px b d * (((Tx * Px) ^ k).mulVec c) d := by
            rw [pow_succ', ← Matrix.mulVec_mulVec]
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          rw [hfac2]
          let S_k1 := Finset.univ.filter (fun u : Fin (2 * (k + 1) + 2) → Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
            (∀ m : Fin (2 * (k + 1) + 2), 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
            (∀ r : Fin (k + 1 + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin (k + 1), (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨2 * (k + 1) + 1, by omega⟩ = yk)
          -- Partition `S_k1` by `(b, d) = (u (2k+2), u (2k+1))`:
          have hpart : ∑ u ∈ S_k1, (∏ r : Fin (k + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) =
              ∑ b : Fin (N - 1), ∑ d : Fin (N - 1),
                ∑ u ∈ S_k1.filter (fun u => u ⟨2 * k + 2, by omega⟩ = b ∧ u ⟨2 * k + 1, by omega⟩ = d),
                  (∏ r : Fin (k + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) := by
            have h1 : ∀ b, ∑ d, ∑ u ∈ S_k1.filter (fun u => u ⟨2 * k + 2, by omega⟩ = b ∧ u ⟨2 * k + 1, by omega⟩ = d),
                (∏ r : Fin (k + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) =
                ∑ u ∈ S_k1.filter (fun u => u ⟨2 * k + 2, by omega⟩ = b),
                  (∏ r : Fin (k + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) := fun b => by
              rw [← Finset.sum_biUnion]
              · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨u ⟨2 * k + 1, by omega⟩, h1, h2, rfl⟩⟩
              · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
                intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
            simp_rw [h1]; rw [← Finset.sum_biUnion]
            · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun hv => ⟨u ⟨2 * k + 2, by omega⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
            · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hpart]
          apply Finset.sum_le_sum; intro b _; apply Finset.sum_le_sum; intro d _
          by_cases hst : (¬(leaveGraph N P.1).Adj x (offRoot hN1 x yk)) ∧
              (¬(leaveGraph N P.1).Adj x (offRoot hN1 x b)) ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x b) (offRoot hN1 x yk) ∧
              (linkMatching N P.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x b)
          · rcases hst with ⟨hykS, hbS, hbyA, hdbP⟩
            have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x yk) (offRoot hN1 x b) := fun hP =>
              hbyA.symm.2 _ hP.2.2.2 ⟨by simp, by simp⟩
            have hTx_eq : Tx yk b = W b yk := by
              have hWs : scaledW hN1 P x h f yk b = W b yk := by
                simp only [W, scaledW, Matrix.of_apply]
                have hK : ambientKernel hN1 P x h yk b = ambientKernel hN1 P x h b yk :=
                  congrFun (congrFun (ambientKernel_symm hN1 P x h) b) yk
                rw [hK]; ring
              simp [Tx, matT, indS, linkMatOff, linkMatEntry, hykS, hbS, hnoP, hWs]
            have hPx_eq : Px b d = 1 := by simp [Px, linkMatOff, linkMatEntry, hdbP.symm]
            rw [hTx_eq, hPx_eq, mul_one]
            let res : (Fin (2 * (k + 1) + 2) → Fin (N - 1)) → (Fin (2 * k + 2) → Fin (N - 1)) :=
              fun u t => u ⟨t.1, by omega⟩
            let S_bd := S_k1.filter (fun u => u ⟨2 * k + 2, by omega⟩ = b ∧ u ⟨2 * k + 1, by omega⟩ = d)
            have hinj : Set.InjOn res (S_bd : Set _) := by
              intro u₁ h1 u₂ h2 heq
              rcases Finset.mem_filter.mp h1 with ⟨h1a, h1b, _⟩
              rcases Finset.mem_filter.mp h2 with ⟨h2a, h2b, _⟩
              have h1y := (Finset.mem_filter.mp h1a).2.2.2.2.2
              have h2y := (Finset.mem_filter.mp h2a).2.2.2.2.2
              funext t
              by_cases ht : t.1 < 2 * k + 2
              · exact congrFun heq ⟨t.1, ht⟩
              · by_cases ht2 : t.1 = 2 * k + 2
                · have : t = ⟨2 * k + 2, by omega⟩ := Fin.ext ht2; rw [this]; exact h1b.trans h2b.symm
                · have : t = ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega); rw [this]; exact h1y.trans h2y.symm
            have hsub : S_bd.image res ⊆ Finset.univ.filter (fun u : Fin (2 * k + 2) → Fin (N - 1) =>
                (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
                (∀ m : Fin (2 * k + 2), 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
                (∀ r : Fin (k + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin k, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨2 * k + 1, by omega⟩ = d) := by
              intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
              rcases Finset.mem_filter.mp hu with ⟨huA, _, hud⟩
              rcases (Finset.mem_filter.mp huA).2 with ⟨h0, hm, he, ho, _⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun m hm1 => hm ⟨m.1, by omega⟩ hm1,
                fun r => he ⟨r.1, by omega⟩, fun r => ho ⟨r.1, by omega⟩, hud⟩
            calc ∑ u ∈ S_bd, (∏ r : Fin (k + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩))
                = W b yk * ∑ u ∈ S_bd, (∏ r : Fin (k + 1), W (res u ⟨2 * r.1, by omega⟩) (res u ⟨2 * r.1 + 1, by omega⟩)) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u hu
                  rcases Finset.mem_filter.mp hu with ⟨huA, hub, _⟩
                  have huy := (Finset.mem_filter.mp huA).2.2.2.2.2
                  rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
                  have h1 : (⟨2 * (Fin.last (k + 1)).1, by simp [Fin.val_last]⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ :=
                    Fin.ext (by dsimp only; simp [Fin.val_last]; omega)
                  have h2 : (⟨2 * (Fin.last (k + 1)).1 + 1, by simp [Fin.val_last]⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * (k + 1) + 1, by omega⟩ :=
                    Fin.ext (by dsimp only; simp [Fin.val_last])
                  rw [h1, h2, hub, huy]
              _ = W b yk * ∑ w ∈ S_bd.image res, (∏ r : Fin (k + 1), W (w ⟨2 * r.1, by omega⟩) (w ⟨2 * r.1 + 1, by omega⟩)) := by
                  rw [Finset.sum_image hinj]
              _ ≤ W b yk * (((Tx * Px) ^ k).mulVec c) d :=
                  mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _).trans (ih d))
                    (hW_nn b yk)
          · have hemp : S_k1.filter (fun u => u ⟨2 * k + 2, by omega⟩ = b ∧ u ⟨2 * k + 1, by omega⟩ = d) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huA, hub, hud⟩
              rcases (Finset.mem_filter.mp huA).2 with ⟨_, hm, he, ho, huy⟩
              apply hst
              refine ⟨by have := hm ⟨2 * (k + 1) + 1, by omega⟩ (by dsimp only; omega); rwa [huy] at this,
                by have := hm ⟨2 * k + 2, by omega⟩ (by dsimp only; omega); rwa [hub] at this,
                by have := he ⟨k + 1, by omega⟩
                   have h1 : (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                   rw [h1, hub, huy] at this; exact this,
                by have := ho ⟨k, by omega⟩; exact (by convert this using 2 <;> [exact hud.symm; exact hub.symm])⟩
            rw [hemp, Finset.sum_empty]
            have hmv_nn : 0 ≤ (((Tx * Px) ^ k).mulVec c) d := by
              unfold Matrix.mulVec dotProduct
              exact Finset.sum_nonneg fun e _ => mul_nonneg (hmat_nn (Tx * Px) k hTP_nn d e) (hc_nn e)
            exact mul_nonneg (mul_nonneg (hTx_nn yk b) (linkMatEntry_nonneg P x _ _)) hmv_nn
      -- (2) Mid sum `∑ u ∈ MidSet, wM u ≤ ((Tx * Px)^(t₂ - t₁ - 1) * Tx) z w`:
      have hM_le : ∀ (m : ℕ) (zm wm : Fin (N - 1)),
          ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * (m + 1)) → Fin (N - 1) =>
            (∀ k : Fin (2 * (m + 1)), ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
            (∀ r : Fin (m + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin m, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = zm ∧ u ⟨2 * m + 1, by omega⟩ = wm),
            (∏ r : Fin (m + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) ≤
          ((Tx * Px) ^ m * Tx) zm wm := by
        intro m; induction m with
        | zero =>
          intro zm wm
          simp only [pow_zero, Matrix.one_mul]
          by_cases hok : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x zm) ∧
              ¬(leaveGraph N P.1).Adj x (offRoot hN1 x wm) ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x zm) (offRoot hN1 x wm)
          · rcases hok with ⟨hzS, hwS, hzwA⟩
            have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x zm) (offRoot hN1 x wm) := fun hP =>
              hzwA.2 _ hP.2.2.2 ⟨by simp, by simp⟩
            have hTx_eq : Tx zm wm = W zm wm := by simp [Tx, matT, indS, linkMatOff, linkMatEntry, hzS, hwS, hnoP]; rfl
            rw [hTx_eq]
            let S0M := Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
                (∀ k : Fin 2, ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
                (∀ r : Fin 1, (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin 0, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨0, by omega⟩ = zm ∧ u ⟨1, by omega⟩ = wm)
            have hcard1 : S0M.card ≤ 1 := by
              rw [Finset.card_le_one]; intro u₁ h1 u₂ h2
              rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, h10, h11⟩
              rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, _, h20, h21⟩
              funext t; fin_cases t
              · exact h10.trans h20.symm
              · exact h11.trans h21.symm
            change ∑ u ∈ S0M, _ ≤ _
            calc ∑ u ∈ S0M, ∏ r : Fin 1, W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)
                = ∑ _u ∈ S0M, W zm wm := Finset.sum_congr rfl fun u hu => by
                  rcases (Finset.mem_filter.mp hu).2 with ⟨_, _, _, h0, h1⟩
                  rw [Fin.prod_univ_one]; simp only [Fin.val_zero, mul_zero, zero_add]; rw [h0, h1]
              _ = (S0M.card : ℝ) * W zm wm := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * W zm wm := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (hW_nn zm wm)
              _ = W zm wm := one_mul _
          · have hemp : Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
                (∀ k : Fin 2, ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
                (∀ r : Fin 1, (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin 0, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨0, by omega⟩ = zm ∧ u ⟨1, by omega⟩ = wm) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases (Finset.mem_filter.mp hu).2 with ⟨hS, hA, _, h0, h1⟩
              apply hok; exact ⟨by have := hS ⟨0, by omega⟩; rwa [h0] at this,
                by have := hS ⟨1, by omega⟩; rwa [h1] at this,
                by have := hA ⟨0, by omega⟩; exact (by convert this using 2 <;> [exact h0.symm; exact h1.symm])⟩
            rw [hemp, Finset.sum_empty]; exact hTx_nn zm wm
        | succ m ih =>
          intro zm wm
          have hfac : ((Tx * Px) ^ (m + 1) * Tx) zm wm =
              ∑ b : Fin (N - 1), ∑ d : Fin (N - 1),
                ((Tx * Px) ^ m * Tx) zm b * Px b d * Tx d wm := by
            rw [pow_succ, ← Matrix.mul_assoc ((Tx * Px) ^ m) Tx Px, Matrix.mul_assoc ((Tx * Px) ^ m * Tx) Px Tx]
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro e _
            ring
          rw [hfac]
          let Sm := Finset.univ.filter (fun u : Fin (2 * (m + 1 + 1)) → Fin (N - 1) =>
            (∀ k : Fin (2 * (m + 1 + 1)), ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
            (∀ r : Fin (m + 1 + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin (m + 1), (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = zm ∧ u ⟨2 * (m + 1) + 1, by omega⟩ = wm)
          have hpart : ∑ u ∈ Sm, (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) =
              ∑ b : Fin (N - 1), ∑ d : Fin (N - 1),
                ∑ u ∈ Sm.filter (fun u => u ⟨2 * m + 1, by omega⟩ = b ∧ u ⟨2 * m + 2, by omega⟩ = d),
                  (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) := by
            have h1 : ∀ b, ∑ d, ∑ u ∈ Sm.filter (fun u => u ⟨2 * m + 1, by omega⟩ = b ∧ u ⟨2 * m + 2, by omega⟩ = d),
                (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) =
                ∑ u ∈ Sm.filter (fun u => u ⟨2 * m + 1, by omega⟩ = b),
                  (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) := fun b => by
              rw [← Finset.sum_biUnion]
              · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨u ⟨2 * m + 2, by omega⟩, h1, h2, rfl⟩⟩
              · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
                intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
            simp_rw [h1]; rw [← Finset.sum_biUnion]
            · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun hv => ⟨u ⟨2 * m + 1, by omega⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
            · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hpart]
          apply Finset.sum_le_sum; intro b _; apply Finset.sum_le_sum; intro d _
          by_cases hst : (¬(leaveGraph N P.1).Adj x (offRoot hN1 x d)) ∧
              (¬(leaveGraph N P.1).Adj x (offRoot hN1 x wm)) ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x d) (offRoot hN1 x wm) ∧
              (linkMatching N P.1 x).Adj (offRoot hN1 x b) (offRoot hN1 x d)
          · rcases hst with ⟨hdS, hwS, hdwA, hbdP⟩
            have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x wm) := fun hP =>
              hdwA.2 _ hP.2.2.2 ⟨by simp, by simp⟩
            have hTx_eq : Tx d wm = W d wm := by simp [Tx, matT, indS, linkMatOff, linkMatEntry, hdS, hwS, hnoP]; rfl
            have hPx_eq : Px b d = 1 := by simp [Px, linkMatOff, linkMatEntry, hbdP]
            rw [hTx_eq, hPx_eq, mul_one]
            let res : (Fin (2 * (m + 1 + 1)) → Fin (N - 1)) → (Fin (2 * (m + 1)) → Fin (N - 1)) :=
              fun u t => u ⟨t.1, by omega⟩
            let S_bd := Sm.filter (fun u => u ⟨2 * m + 1, by omega⟩ = b ∧ u ⟨2 * m + 2, by omega⟩ = d)
            have hinj : Set.InjOn res (S_bd : Set _) := by
              intro u₁ h1 u₂ h2 heq
              rcases Finset.mem_filter.mp h1 with ⟨h1a, _, h1d⟩
              rcases Finset.mem_filter.mp h2 with ⟨h2a, _, h2d⟩
              have h1w := (Finset.mem_filter.mp h1a).2.2.2.2.2
              have h2w := (Finset.mem_filter.mp h2a).2.2.2.2.2
              funext t
              by_cases ht : t.1 < 2 * (m + 1)
              · exact congrFun heq ⟨t.1, ht⟩
              · by_cases ht2 : t.1 = 2 * m + 2
                · have : t = ⟨2 * m + 2, by omega⟩ := Fin.ext ht2; rw [this]; exact h1d.trans h2d.symm
                · have : t = ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp only; omega); rw [this]; exact h1w.trans h2w.symm
            have hsub : S_bd.image res ⊆ Finset.univ.filter (fun u : Fin (2 * (m + 1)) → Fin (N - 1) =>
                (∀ k : Fin (2 * (m + 1)), ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
                (∀ r : Fin (m + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
                (∀ r : Fin m, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                  (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
                u ⟨0, by omega⟩ = zm ∧ u ⟨2 * m + 1, by omega⟩ = b) := by
              intro u' hu'; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
              rcases Finset.mem_filter.mp hu with ⟨huA, hub, _⟩
              rcases (Finset.mem_filter.mp huA).2 with ⟨hS, hA, hP, h0, _⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hS ⟨k.1, by omega⟩,
                fun r => hA ⟨r.1, by omega⟩, fun r => hP ⟨r.1, by omega⟩, h0, hub⟩
            calc ∑ u ∈ S_bd, (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩))
                = (∑ u ∈ S_bd, (∏ r : Fin (m + 1), W (res u ⟨2 * r.1, by omega⟩) (res u ⟨2 * r.1 + 1, by omega⟩))) * W d wm := by
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u hu
                  rcases Finset.mem_filter.mp hu with ⟨huA, _, hud⟩
                  have huw := (Finset.mem_filter.mp huA).2.2.2.2.2
                  rw [Fin.prod_univ_castSucc]; congr 1
                  have h1 : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (2 * (m + 1 + 1))) = ⟨2 * m + 2, by omega⟩ :=
                    Fin.ext (by dsimp only; simp [Fin.val_last]; omega)
                  have h2 : (⟨2 * (Fin.last (m + 1)).1 + 1, by omega⟩ : Fin (2 * (m + 1 + 1))) = ⟨2 * (m + 1) + 1, by omega⟩ :=
                    Fin.ext (by dsimp only; simp [Fin.val_last])
                  rw [h1, h2, hud, huw]
              _ = (∑ u' ∈ S_bd.image res, ∏ r : Fin (m + 1), W (u' ⟨2 * r.1, by omega⟩) (u' ⟨2 * r.1 + 1, by omega⟩)) * W d wm := by
                  rw [Finset.sum_image hinj]
              _ ≤ ((Tx * Px) ^ m * Tx) zm b * W d wm :=
                  mul_le_mul_of_nonneg_right
                    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _).trans (ih zm b))
                    (hW_nn d wm)
          · have hemp : Sm.filter (fun u => u ⟨2 * m + 1, by omega⟩ = b ∧ u ⟨2 * m + 2, by omega⟩ = d) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huA, hub, hud⟩
              rcases (Finset.mem_filter.mp huA).2 with ⟨hS, hA, hP, _, huw⟩
              apply hst
              refine ⟨by have := hS ⟨2 * m + 2, by omega⟩; rwa [hud] at this,
                by have := hS ⟨2 * (m + 1) + 1, by omega⟩; rwa [huw] at this,
                by have := hA ⟨m + 1, by omega⟩
                   have h1 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * (m + 1 + 1))) = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                   rw [h1, hud, huw] at this; exact this,
                by have := hP ⟨m, by omega⟩; rwa [hub, hud] at this⟩
            rw [hemp, Finset.sum_empty]
            have h1 : 0 ≤ ((Tx * Px) ^ m * Tx) zm b := by
              rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hmat_nn (Tx * Px) m hTP_nn zm e) (hTx_nn e b)
            exact mul_nonneg (mul_nonneg h1 (linkMatEntry_nonneg P x _ _)) (hTx_nn d wm)
      -- (3) Right sum `∑ u ∈ RightSet, wR u ≤ ((Px * (Tx * Px)^(j - 1 - t₂)).mulVec c) w`:
      -- Notice reversing `u` of length `2k + 1` gives `LeftSet` of length `2k` + `Px` at the start!
      -- Even quicker: prove directly by matching `u 0 --Px--> u 1` and applying `hL_le` to the reversed tail!
      have hR_le : ∑ u ∈ RightSet, wR u ≤ ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        have hpartR : ∑ u ∈ RightSet, wR u =
            ∑ d : Fin (N - 1), ∑ u ∈ RightSet.filter (fun u => u ⟨1, by omega⟩ = d), wR u := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun hu => ⟨u ⟨1, by omega⟩, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
          · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpartR]
        apply Finset.sum_le_sum; intro d _
        by_cases hwdP : (linkMatching N P.1 x).Adj (offRoot hN1 x w) (offRoot hN1 x d)
        · have hPx1 : Px w d = 1 := by simp [Px, linkMatOff, linkMatEntry, hwdP]
          rw [hPx1, one_mul]
          -- Reverse `u : Fin (2*(j - t₂)+1) → Fin (N-1)` (dropping `u 0 = w`) to `u' : Fin (2*(j - 1 - t₂) + 2) → Fin (N-1)`
          -- ending at `d`, and apply `hL_le (j - 1 - t₂) d`!
          set kR := j - 1 - t₂.1
          let revU : (Fin (2 * (j - t₂.1) + 1) → Fin (N - 1)) → (Fin (2 * kR + 2) → Fin (N - 1)) :=
            fun u t => u ⟨2 * (j - t₂.1) - t.1, by omega⟩
          let S_d := RightSet.filter (fun u => u ⟨1, by omega⟩ = d)
          have hinj : Set.InjOn revU (S_d : Set _) := by
            intro u₁ h1 u₂ h2 heq
            have h1w := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.2.2
            have h2w := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2.2.2
            funext t
            by_cases ht0 : t.1 = 0
            · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this]; exact h1w.trans h2w.symm
            · have := congrFun heq ⟨2 * (j - t₂.1) - t.1, by omega⟩
              dsimp only [revU] at this
              have hidx : (⟨2 * (j - t₂.1) - (2 * (j - t₂.1) - t.1), by omega⟩ : Fin (2 * (j - t₂.1) + 1)) = t :=
                Fin.ext (by have := t.isLt; dsimp only; omega)
              rwa [hidx] at this
          have hsub : S_d.image revU ⊆ Finset.univ.filter (fun u : Fin (2 * kR + 2) → Fin (N - 1) =>
              (leaveGraph N P.1).Adj x (offRoot hN1 x (u ⟨0, by omega⟩)) ∧
              (∀ m : Fin (2 * kR + 2), 1 ≤ m.1 → ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u m))) ∧
              (∀ r : Fin (kR + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
                (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
              (∀ r : Fin kR, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
                (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
              u ⟨2 * kR + 1, by omega⟩ = d) := by
            intro u' hu'; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
            rcases Finset.mem_filter.mp hu with ⟨huR, hu1⟩
            rcases (Finset.mem_filter.mp huR).2 with ⟨hlast, hmid, hP, hA, _⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [revU]; convert hlast using 1,
              fun m hm1 => hmid ⟨2 * (j - t₂.1) - m.1, by omega⟩ (by have := m.isLt; dsimp only [kR] at *; omega), ?_, ?_, ?_⟩
            · intro r
              have := (hA ⟨kR - r.1, by omega⟩).symm
              dsimp only [revU]
              have h1 : (⟨2 * (j - t₂.1) - 2 * r.1, by omega⟩ : Fin (2 * (j - t₂.1) + 1)) =
                  ⟨2 * (kR - r.1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * (j - t₂.1) - (2 * r.1 + 1), by omega⟩ : Fin (2 * (j - t₂.1) + 1)) =
                  ⟨2 * (kR - r.1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this
            · intro r
              have := (hP ⟨kR - r.1, by omega⟩).symm
              dsimp only [revU]
              have h1 : (⟨2 * (j - t₂.1) - (2 * r.1 + 1), by omega⟩ : Fin (2 * (j - t₂.1) + 1)) =
                  ⟨2 * (kR - r.1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * (j - t₂.1) - (2 * r.1 + 2), by omega⟩ : Fin (2 * (j - t₂.1) + 1)) =
                  ⟨2 * (kR - r.1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this
            · dsimp only [revU]
              have : (⟨2 * (j - t₂.1) - (2 * kR + 1), by omega⟩ : Fin (2 * (j - t₂.1) + 1)) = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [this]; exact hu1
          have hw_eq : ∀ u ∈ S_d, wR u = ∏ r : Fin (kR + 1), W (revU u ⟨2 * r.1, by omega⟩) (revU u ⟨2 * r.1 + 1, by omega⟩) := by
            intro u _; dsimp only [wR, revU]
            have hW_s : ∀ a b, W a b = W b a := fun a b => by
              simp only [W, scaledW, Matrix.of_apply]
              have hK : ambientKernel hN1 P x h a b = ambientKernel hN1 P x h b a :=
                congrFun (congrFun (ambientKernel_symm hN1 P x h) b) a
              rw [hK]; ring
            let e : Fin (j - t₂.1) ≃ Fin (kR + 1) :=
              { toFun := fun r => ⟨kR - r.1, by omega⟩
                invFun := fun r => ⟨kR - r.1, by omega⟩
                left_inv := fun r => Fin.ext (by have := r.isLt; dsimp only; omega)
                right_inv := fun r => Fin.ext (by have := r.isLt; dsimp only; omega) }
            refine Fintype.prod_equiv e _ _ fun r => ?_
            rw [hW_s]; congr 1
            · exact congrArg u (Fin.ext (by dsimp only [e, Equiv.coe_fn_mk]; have := r.isLt; omega))
            · exact congrArg u (Fin.ext (by dsimp only [e, Equiv.coe_fn_mk]; have := r.isLt; omega))
          let gR : (Fin (2 * kR + 2) → Fin (N - 1)) → ℝ :=
            fun u' => ∏ r : Fin (kR + 1), W (u' ⟨2 * r.1, by omega⟩) (u' ⟨2 * r.1 + 1, by omega⟩)
          calc ∑ u ∈ S_d, wR u
              = ∑ u ∈ S_d, gR (revU u) := Finset.sum_congr rfl hw_eq
            _ = ∑ u' ∈ S_d.image revU, gR u' := (Finset.sum_image (f := gR) hinj).symm
            _ ≤ (((Tx * Px) ^ kR).mulVec c) d :=
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _).trans
                  (hL_le kR d)
        · have hemp : RightSet.filter (fun u => u ⟨1, by omega⟩ = d) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huR, hu1⟩
            rcases (Finset.mem_filter.mp huR).2 with ⟨_, _, hP, _, hu0⟩
            have := hP ⟨0, by omega⟩; dsimp only at this; rw [hu0, hu1] at this; exact hwdP this
          rw [hemp, Finset.sum_empty]
          have hmv_nn : 0 ≤ (((Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) d := by
            unfold Matrix.mulVec dotProduct
            exact Finset.sum_nonneg fun e _ => mul_nonneg (hmat_nn (Tx * Px) _ hTP_nn d e) (hc_nn e)
          exact mul_nonneg (linkMatEntry_nonneg P x _ _) hmv_nn
      -- Combine the 3 segments via an injective split map `v ↦ (splitL v, splitM v, splitR v)`!
      let S_sl := S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧ v ⟨2 * t₂.1 + 1, by omega⟩ = w)
      let splitL : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * t₁.1 + 2) → Fin (N - 1)) :=
        fun v k => v ⟨k.1, by omega⟩
      let splitM : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1)) :=
        fun v k => v ⟨2 * t₁.1 + 2 + k.1, by omega⟩
      let splitR : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (j - t₂.1) + 1) → Fin (N - 1)) :=
        fun v k => v ⟨2 * t₂.1 + 1 + k.1, by omega⟩
      let split3 := fun v => (splitL v, (splitM v, splitR v))
      have hinj3 : Set.InjOn split3 (S_sl : Set _) := by
        intro v₁ _ v₂ _ heq
        have hL := congrArg Prod.fst heq
        have hM := congrArg (fun p => p.2.1) heq
        have hR := congrArg (fun p => p.2.2) heq
        funext k
        by_cases hk1 : k.1 < 2 * t₁.1 + 2
        · exact congrFun hL ⟨k.1, hk1⟩
        · by_cases hk2 : k.1 < 2 * t₂.1 + 2
          · have := congrFun hM ⟨k.1 - (2 * t₁.1 + 2), by omega⟩
            dsimp only [split3, splitM] at this
            have hi : (⟨2 * t₁.1 + 2 + (k.1 - (2 * t₁.1 + 2)), by omega⟩ : Fin (2 * j + 2)) = k :=
              Fin.ext (by have := k.isLt; dsimp only; omega)
            rwa [hi] at this
          · have := congrFun hR ⟨k.1 - (2 * t₂.1 + 1), by omega⟩
            dsimp only [split3, splitR] at this
            have hi : (⟨2 * t₂.1 + 1 + (k.1 - (2 * t₂.1 + 1)), by omega⟩ : Fin (2 * j + 2)) = k :=
              Fin.ext (by have := k.isLt; dsimp only; omega)
            rwa [hi] at this
      have himg3 : S_sl.image split3 ⊆ LeftSet ×ˢ (MidSet ×ˢ RightSet) := by
        intro p hp; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        rcases Finset.mem_filter.mp hv with ⟨hvA, hvy, hvz, hvw⟩
        rcases (Finset.mem_filter.mp hvA).2 with ⟨h0, hlast, hmid, heven, hodd⟩
        have ht1 := t₁.isLt; have ht2 := t₂.isLt
        dsimp only [split3, splitL, splitM, splitR]
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0,
            fun k hk1 => hmid ⟨k.1, by have := k.isLt; omega⟩ hk1 (by dsimp only; have := k.isLt; omega),
            fun r => heven ⟨r.1, by have := r.isLt; omega⟩, fun r => hodd ⟨r.1, by have := r.isLt; omega⟩, hvy⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun k => hmid ⟨2 * t₁.1 + 2 + k.1, by have := k.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := k.isLt; omega),
            fun r => by
              dsimp only
              have := heven ⟨t₁.1 + 1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₁.1 + 2 + 2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₁.1 + 2 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only
              have := hodd ⟨t₁.1 + 1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₁.1 + 2 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₁.1 + 2 + (2 * r.1 + 2), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            by dsimp only; convert hvz using 2,
            by dsimp only; convert hvw using 2; exact Fin.ext (by dsimp only; omega)⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; convert hlast using 3; exact Fin.ext (by dsimp only; omega),
            fun k hk => hmid ⟨2 * t₂.1 + 1 + k.1, by have := k.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := k.isLt; omega),
            fun r => by
              dsimp only
              have := hodd ⟨t₂.1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₂.1 + 1 + 2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₂.1 + 1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only
              have := heven ⟨t₂.1 + 1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₂.1 + 1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + 1 + r.1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₂.1 + 1 + (2 * r.1 + 2), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + 1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            by dsimp only; convert hvw using 2⟩
      have hwt_split : ∀ v, fwdPathWeight hN1 P x h f v = wL (splitL v) * (wM (splitM v) * wR (splitR v)) := by
        intro v; unfold fwdPathWeight; dsimp only [wL, wM, wR, splitL, splitM, splitR]
        let g : ℕ → ℝ := fun r => if hr : r < j + 1 then W (v ⟨2 * r, by omega⟩) (v ⟨2 * r + 1, by omega⟩) else 1
        have hfull : (∏ r : Fin (j + 1), W (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩)) =
            ∏ r ∈ Finset.range (j + 1), g r := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, r.isLt, ↓reduceDIte]
        have h1 : ∏ r : Fin (t₁.1 + 1), W (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩) =
            ∏ r ∈ Finset.range (t₁.1 + 1), g r := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, show r.1 < j + 1 by have := r.isLt; omega, ↓reduceDIte]
        have h2 : ∏ r : Fin (t₂.1 - t₁.1), W (v ⟨2 * t₁.1 + 2 + 2 * r.1, by omega⟩)
              (v ⟨2 * t₁.1 + 2 + (2 * r.1 + 1), by omega⟩) =
            ∏ r ∈ Finset.range (t₂.1 - t₁.1), g (t₁.1 + 1 + r) := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, show t₁.1 + 1 + r.1 < j + 1 by have := r.isLt; omega, ↓reduceDIte]
          congr 1
          · exact congrArg v (Fin.ext (by dsimp only; omega))
          · exact congrArg v (Fin.ext (by dsimp only; omega))
        have h3 : ∏ r : Fin (j - t₂.1), W (v ⟨2 * t₂.1 + 1 + (2 * r.1 + 1), by omega⟩)
              (v ⟨2 * t₂.1 + 1 + (2 * r.1 + 2), by omega⟩) =
            ∏ r ∈ Finset.range (j - t₂.1), g (t₂.1 + 1 + r) := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, show t₂.1 + 1 + r.1 < j + 1 by have := r.isLt; omega, ↓reduceDIte]
          congr 1
          · exact congrArg v (Fin.ext (by dsimp only; omega))
          · exact congrArg v (Fin.ext (by dsimp only; omega))
        rw [hfull, h1, h2, h3]
        have hj_eq : j + 1 = ((t₁.1 + 1) + (t₂.1 - t₁.1)) + (j - t₂.1) := by omega
        have ht2_eq : (t₁.1 + 1) + (t₂.1 - t₁.1) = t₂.1 + 1 := by omega
        rw [hj_eq, Finset.prod_range_add, Finset.prod_range_add, ht2_eq, mul_assoc]
      have hM_cast : ∑ u ∈ MidSet, wM u ≤ ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w := by
        set m0 := t₂.1 - t₁.1 - 1
        have hm_eq : t₂.1 - t₁.1 = m0 + 1 := by omega
        let eFin : Fin (2 * (m0 + 1)) ≃ Fin (2 * (t₂.1 - t₁.1)) := finCongr (by omega)
        let mapM : (Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1)) → (Fin (2 * (m0 + 1)) → Fin (N - 1)) :=
          fun u k => u (eFin k)
        have hinjM : Set.InjOn mapM (MidSet : Set _) := fun u₁ _ u₂ _ h => by
          funext k; have := congrFun h (eFin.symm k); simpa [mapM] using this
        have hsubM : MidSet.image mapM ⊆ Finset.univ.filter (fun u : Fin (2 * (m0 + 1)) → Fin (N - 1) =>
            (∀ k : Fin (2 * (m0 + 1)), ¬(leaveGraph N P.1).Adj x (offRoot hN1 x (u k))) ∧
            (∀ r : Fin (m0 + 1), (leaveGraph N P.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin m0, (linkMatching N P.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = z ∧ u ⟨2 * m0 + 1, by omega⟩ = w) := by
          intro u' hu'; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
          rcases (Finset.mem_filter.mp hu).2 with ⟨hS, hA, hP, h0, h1⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hS (eFin k),
            fun r => by
              have := hA ⟨r.1, by have := r.isLt; omega⟩
              dsimp only [mapM, eFin]; convert this using 3 <;> exact Fin.ext (by simp [finCongr]),
            fun r => by
              have := hP ⟨r.1, by have := r.isLt; omega⟩
              dsimp only [mapM, eFin]; convert this using 3 <;> exact Fin.ext (by simp [finCongr]),
            by dsimp only [mapM, eFin]; convert h0 using 2; exact Fin.ext (by simp [finCongr]),
            by dsimp only [mapM, eFin]; convert h1 using 2; exact Fin.ext (by simp [finCongr]; omega)⟩
        let gM : (Fin (2 * (m0 + 1)) → Fin (N - 1)) → ℝ :=
          fun u' => ∏ r : Fin (m0 + 1), W (u' ⟨2 * r.1, by omega⟩) (u' ⟨2 * r.1 + 1, by omega⟩)
        have hweqM : ∀ u ∈ MidSet, wM u = gM (mapM u) := by
          intro u _; dsimp only [wM, gM, mapM, eFin]
          let eR : Fin (t₂.1 - t₁.1) ≃ Fin (m0 + 1) := finCongr hm_eq
          exact Fintype.prod_equiv eR _ _ fun r => rfl
        calc ∑ u ∈ MidSet, wM u
            = ∑ u ∈ MidSet, gM (mapM u) := Finset.sum_congr rfl hweqM
          _ = ∑ u' ∈ MidSet.image mapM, gM u' := (Finset.sum_image (f := gM) hinjM).symm
          _ ≤ ((Tx * Px) ^ m0 * Tx) z w :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _).trans
                (hM_le m0 z w)
      have hprod_nn : ∀ p : (Fin (2 * t₁.1 + 2) → Fin (N - 1)) ×
          ((Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1)) × (Fin (2 * (j - t₂.1) + 1) → Fin (N - 1))),
          0 ≤ wL p.1 * (wM p.2.1 * wR p.2.2) := fun p =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => hW_nn _ _)
          (mul_nonneg (Finset.prod_nonneg fun _ _ => hW_nn _ _) (Finset.prod_nonneg fun _ _ => hW_nn _ _))
      have hL_nn : 0 ≤ ∑ u ∈ LeftSet, wL u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hM_nn : 0 ≤ ∑ u ∈ MidSet, wM u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hR_nn : 0 ≤ ∑ u ∈ RightSet, wR u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hL_bound := hL_le t₁.1 y
      have hR_bound := hR_le
      have hPx_eq1 : (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
          ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w =
          (((Tx * Px) ^ t₁.1).mulVec c) y *
          (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w) := by
        rw [hPx1, mul_one]; ring
      rw [hPx_eq1]
      let fprod := fun p : (Fin (2 * t₁.1 + 2) → Fin (N - 1)) ×
          ((Fin (2 * (t₂.1 - t₁.1)) → Fin (N - 1)) × (Fin (2 * (j - t₂.1) + 1) → Fin (N - 1))) =>
        wL p.1 * (wM p.2.1 * wR p.2.2)
      calc ∑ v ∈ S_sl, fwdPathWeight hN1 P x h f v
          = ∑ v ∈ S_sl, fprod (split3 v) := Finset.sum_congr rfl fun v _ => hwt_split v
        _ = ∑ p ∈ S_sl.image split3, fprod p := (Finset.sum_image (f := fprod) hinj3).symm
        _ ≤ ∑ p ∈ LeftSet ×ˢ (MidSet ×ˢ RightSet), fprod p :=
            Finset.sum_le_sum_of_subset_of_nonneg himg3 fun p _ _ => hprod_nn p
        _ = (∑ u ∈ LeftSet, wL u) * ((∑ u ∈ MidSet, wM u) * (∑ u ∈ RightSet, wR u)) := by
            dsimp only [fprod]
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro uL _
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum, Finset.sum_mul]
        _ ≤ (((Tx * Px) ^ t₁.1).mulVec c) y *
            (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w) :=
            mul_le_mul hL_bound (mul_le_mul hM_cast hR_bound hR_nn (le_trans hM_nn hM_cast))
              (mul_nonneg hM_nn hR_nn) (le_trans hL_nn hL_bound)
    · -- `¬linkMatching y z`, so `S_sl = ∅` and RHS `≥ 0`!
      have hemp : S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧ v ⟨2 * t₂.1 + 1, by omega⟩ = w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvA, hvy, hvz, _⟩
        have hlink := (Finset.mem_filter.mp hvA).2.2.2.2.2 t₁
        rw [hvy, hvz] at hlink; exact hyzP hlink
      rw [hemp, Finset.sum_empty]
      have h1 : 0 ≤ (((Tx * Px) ^ t₁.1).mulVec c) y := by
        unfold Matrix.mulVec dotProduct
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hmat_nn (Tx * Px) _ hTP_nn y e) (hc_nn e)
      have h2 : 0 ≤ ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w := by
        rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun e _ => mul_nonneg (hmat_nn (Tx * Px) _ hTP_nn z e) (hTx_nn e w)
      have h3 : 0 ≤ ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) w := by
        rw [← Matrix.mulVec_mulVec]; unfold Matrix.mulVec dotProduct
        exact Finset.sum_nonneg fun e _ => mul_nonneg (linkMatEntry_nonneg P x _ _)
          (Finset.sum_nonneg fun e' _ => mul_nonneg (hmat_nn (Tx * Px) _ hTP_nn e e') (hc_nn e'))
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 hPx_nn) h2) h3
  -- Now union bound over all `(t₁, t₂)` (`t₁ + 2 ≤ t₂`) and `(y, z)` and `w ∈ {y, z}`!
  refine ⟨hpart1, ?_⟩
  rw [hsum_all, hsum_eq, hsum_simp]
  have hsub_u : S_simp ∪ S_eq ⊆ S_all := Finset.union_subset hsimp_sub (Finset.filter_subset _ _)
  have hdiff_eq : (∑ v ∈ S_all, fwdPathWeight hN1 P x h f v) -
      (∑ v ∈ S_eq, fwdPathWeight hN1 P x h f v) - (∑ v ∈ S_simp, fwdPathWeight hN1 P x h f v) =
      ∑ v ∈ S_all \ (S_simp ∪ S_eq), fwdPathWeight hN1 P x h f v := by
    have h1 := Finset.sum_sdiff hsub_u (f := fwdPathWeight hN1 P x h f)
    rw [Finset.sum_union hdisj] at h1; linarith
  suffices hrep : ∑ v ∈ S_all \ (S_simp ∪ S_eq), fwdPathWeight hN1 P x h f v ≤
      ∑ t₁ : Fin j, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1),
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
          (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
          (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) y +
           ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) z) by
    linarith [hdiff_eq]
  -- Cover `S_all \ (S_simp ∪ S_eq)` by `biUnion` of the `(t₁, t₂, y, z)` slices!
  have hcover : S_all \ (S_simp ∪ S_eq) ⊆
      (Finset.univ : Finset (Fin j)).biUnion fun t₁ =>
      (Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1)).biUnion fun t₂ =>
      (Finset.univ : Finset (Fin (N - 1))).biUnion fun y =>
      (Finset.univ : Finset (Fin (N - 1))).biUnion fun z =>
        S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧
          v ⟨2 * t₂.1 + 1, by omega⟩ = y) ∪
        S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧
          v ⟨2 * t₂.1 + 1, by omega⟩ = z) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvA, hnotU⟩
    have hw := (Finset.mem_filter.mp hvA).2
    have hninj : ¬Function.Injective v := fun hinj =>
      hnotU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hw⟩))
    have hneq : v ⟨0, by omega⟩ ≠ v ⟨2 * j + 1, by omega⟩ := fun heq =>
      hnotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvA, heq⟩))
    rcases noninj_fwdWalk_iff hN1 P x hw hninj with heq | ⟨t₁, t₂, hgap, hsame⟩
    · exact (hneq heq).elim
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union]
      refine ⟨t₁, t₂, hgap, v ⟨2 * t₁.1 + 1, by omega⟩, v ⟨2 * t₁.1 + 2, by omega⟩, ?_⟩
      rcases hsame with h1 | h2
      · exact Or.inl ⟨hvA, rfl, rfl, h1⟩
      · exact Or.inr ⟨hvA, rfl, rfl, h2⟩
  have hunion_le : ∀ (s t : Finset (Fin (2 * j + 2) → Fin (N - 1))),
      ∑ v ∈ s ∪ t, fwdPathWeight hN1 P x h f v ≤
      ∑ v ∈ s, fwdPathWeight hN1 P x h f v + ∑ v ∈ t, fwdPathWeight hN1 P x h f v := fun s t => by
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fwdPathWeight hN1 P x h f)
    have h2 : 0 ≤ ∑ v ∈ s ∩ t, fwdPathWeight hN1 P x h f v := Finset.sum_nonneg fun v _ => hwt_nn v
    linarith
  have hbiU : ∀ {α : Type} (s : Finset α) (t : α → Finset (Fin (2 * j + 2) → Fin (N - 1))),
      ∑ v ∈ s.biUnion t, fwdPathWeight hN1 P x h f v ≤
      ∑ a ∈ s, ∑ v ∈ t a, fwdPathWeight hN1 P x h f v := by
    intro α s t
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hunion_le _ _).trans (add_le_add le_rfl ih)
  calc ∑ v ∈ S_all \ (S_simp ∪ S_eq), fwdPathWeight hN1 P x h f v
      ≤ ∑ v ∈ (Finset.univ : Finset (Fin j)).biUnion _, fwdPathWeight hN1 P x h f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun v _ _ => hwt_nn v
    _ ≤ ∑ t₁ : Fin j, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1),
          ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
            (∑ v ∈ S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧
                v ⟨2 * t₂.1 + 1, by omega⟩ = y), fwdPathWeight hN1 P x h f v +
             ∑ v ∈ S_all.filter (fun v => v ⟨2 * t₁.1 + 1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 2, by omega⟩ = z ∧
                v ⟨2 * t₂.1 + 1, by omega⟩ = z), fwdPathWeight hN1 P x h f v) := by
        refine (hbiU _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
        refine (hbiU _ _).trans (Finset.sum_le_sum fun t₂ _ => ?_)
        refine (hbiU _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (hbiU _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        exact hunion_le _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro t₁ _; apply Finset.sum_le_sum; intro t₂ ht₂
        have hgap := (Finset.mem_filter.mp ht₂).2
        apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro z _
        have h1 := hslice t₁ t₂ hgap y z y
        have h2 := hslice t₁ t₂ hgap y z z
        linarith

end StsE2E
