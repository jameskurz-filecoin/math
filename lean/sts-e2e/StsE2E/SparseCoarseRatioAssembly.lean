module

public import StsE2E.SparseCoarseRatio

/-!
# Quantitative Simplicity, Walk Expansions, and Coarse Level Ratio (`StsE2E.SparseCoarseRatioAssembly`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Completes Paper 18 v3 Appendix A.3 (`prop:app-block-exp`(iii), `prop:app-simplicity`,
`prop:app-coarse-ratio`):
- **Entrywise mixing specialization (`tx_px_pow_entry_le`, `tx_px_pow_tx_entry_le`):**
  For `Tx ≤ W` with `‖W - J/L‖ ≤ δ_W`, `((Tx * Px)^m) a b ≤ 1/L + δ_W^m` and
  `((Tx * Px)^m * Tx) a b ≤ 1/L + δ_W^{m+1}`.
- **Reverse simplicity sandwich (`rev_simple_sandwich`):**
  Exact repeated-pair upper bound on `walkSumRev - simpleRevWeightSum`.
- **Quantitative Path Simplicity (Proposition A.18, `prop_A18_fwd_rep_bound`, `prop_A18_rev_rep_bound`):**
  All four repeated-pair cases (gap 1 impossible, gap 2 via pointwise local return `D_*` and
  root-averaged `prop_A18_gap2_root_avg_deterministic`, gaps `3 ≤ g < j/3`, and `g ≥ j/3`).
- **Forward & Reverse Walk Expansions (Proposition A.17(iii), `prop_A17_fwd_expansion`, `prop_A17_rev_expansion`):**
  Retaining the exact mixed term `-(2/h) f̄_S μ^{j-1} q^T P_x u_S`.
- **Internal Mass & Defect Mean (`internal_mass_err_bound`, `signed_deg_tau_err_bound`):**
  `E[|1_U^T W_{UU} 1_U - (τ_x/h - (2/h^2) ∑_{y∈U} δ_y deg_A(y,U))| 1_typ] = O(j (p + h^{-1/2}))`.
- **Proposition A.20 (`prop_A20_coarse_ratio`) & Downward Nonemptiness (`packingLevel_nonempty_enlarged`):**
  On `(1/2) N^{κ₀} ≤ h ≤ L/8`, `Nonempty (PackingLevel N i) → Nonempty (PackingLevel N (i+1))`
  and `|q_i - 1| ≤ C / h`; propagated from `i = 0` via `prop_4_2_dense_ratio`.
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

open scoped Classical

/-! ### Part 1: Entrywise Mixing for `T_x P_x` and Reverse Simplicity Sandwich -/

/-- The link-matching involution `σ_P : Equiv.Perm (Fin (N - 1))` extending `linkMatOff hN1 P x`
    (swapping matched pairs in `S_x` and fixing every `a ∈ U_x`). -/
noncomputable def linkPerm {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) :
    Equiv.Perm (Fin (N - 1)) :=
  let mate : Fin (N - 1) → Fin (N - 1) := fun a =>
    if hex : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    then hex.choose else a
  have hinv : Function.Involutive mate := by
    intro a; dsimp only [mate]
    by_cases hex : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      have h1 := hex.choose_spec
      have hex2 : ∃ c : Fin (N - 1),
          (linkMatching N P.1 x).Adj (offRoot hN1 x hex.choose) (offRoot hN1 x c) := ⟨a, h1.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true hex2)]
      exact offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 hex2.choose_spec h1.symm)
    · rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex)]
  hinv.toPerm

lemma linkMatOff_le_permMat_linkPerm {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (a b : Fin (N - 1)) :
    linkMatOff hN1 P x a b ≤ permMat (linkPerm hN1 P x) a b := by
  simp only [linkMatOff, linkMatEntry, permMat, Matrix.of_apply]
  by_cases hadj : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
    have hperm : linkPerm hN1 P x a = b := by
      unfold linkPerm
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      have hex : ∃ c : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x c) := ⟨b, hadj⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 hex.choose_spec hadj)
    rw [hperm, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hadj)]
    split_ifs <;> norm_num

lemma scaledW_symm {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) :
    (scaledW hN1 P x h f)ᵀ = scaledW hN1 P x h f := by
  ext a b
  simp only [Matrix.transpose_apply, scaledW, Matrix.of_apply]
  have hK : ambientKernel hN1 P x h b a = ambientKernel hN1 P x h a b :=
    congrFun (congrFun (ambientKernel_symm hN1 P x h) a) b
  rw [hK]; ring

lemma scaledW_nonneg {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 ≤ h) {f : Fin (N - 1) → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (a b : Fin (N - 1)) :
    0 ≤ scaledW hN1 P x h f a b := by
  simp only [scaledW, Matrix.of_apply]
  exact mul_nonneg (mul_nonneg (hf_nn a) (ambientKernel_nonneg hN1 P x hh a b)) (hf_nn b)

lemma scaledW_row_sum {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} {f : Fin (N - 1) → ℝ}
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel hN1 P x h).mulVec f) a = 1)
    (a : Fin (N - 1)) :
    ∑ b : Fin (N - 1), scaledW hN1 P x h f a b = 1 := by
  have h1 := hf_eq a
  change f a * ∑ b : Fin (N - 1), ambientKernel hN1 P x h a b * f b = 1 at h1
  rw [Finset.mul_sum] at h1
  rw [← h1]; apply Finset.sum_congr rfl; intro b _
  simp only [scaledW, Matrix.of_apply]; ring

lemma matT_nonneg {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 ≤ h) {f : Fin (N - 1) → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (a b : Fin (N - 1)) :
    0 ≤ matT hN1 P x h f a b := by
  simp only [matT, Matrix.of_apply]
  have hS : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
  have hS' : 0 ≤ indS hN1 P x b := by unfold indS; split_ifs <;> norm_num
  have hP : 0 ≤ 1 - linkMatOff hN1 P x a b := by
    simp only [linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg hS hS') hP) (scaledW_nonneg hN1 P x hh hf_nn a b)

lemma matT_le_scaledW {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 ≤ h) {f : Fin (N - 1) → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (a b : Fin (N - 1)) :
    matT hN1 P x h f a b ≤ scaledW hN1 P x h f a b := by
  simp only [matT, Matrix.of_apply]
  have hcoef : indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) ≤ 1 := by
    unfold indS linkMatOff linkMatEntry; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  nlinarith [scaledW_nonneg hN1 P x hh hf_nn a b]

lemma matT_symm {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) :
    (matT hN1 P x h f)ᵀ = matT hN1 P x h f := by
  ext a b
  simp only [Matrix.transpose_apply, matT, Matrix.of_apply]
  have hP : linkMatOff hN1 P x b a = linkMatOff hN1 P x a b :=
    congrFun (congrFun (linkMatOff_symm hN1 P x) a) b
  have hW : scaledW hN1 P x h f b a = scaledW hN1 P x h f a b :=
    congrFun (congrFun (scaledW_symm hN1 P x h f) a) b
  rw [hP, hW]; ring

/-- Entrywise mixing bound for `(T_x P_x)^m` directly via `lemma_A16_entrywise_mixing` at `r_* = 0`! -/
theorem tx_px_pow_entry_le {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) {f : Fin (N - 1) → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1)
    {δ_W : ℝ} (hδW : 0 ≤ δ_W)
    (hW_spec : matOpNorm (scaledW (by omega) P x h f - uniformProj (N - 1)) ≤ δ_W)
    (m : ℕ) (a b : Fin (N - 1)) :
    let hN1 : 1 ≤ N := by omega
    ((matT hN1 P x h f * linkMatOff hN1 P x) ^ m) a b ≤
      1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ m := by
  intro hN1
  let W := scaledW hN1 P x h f
  let Tx := matT hN1 P x h f
  let Px := linkMatOff hN1 P x
  let σ : Equiv.Perm (Fin (N - 1)) := linkPerm hN1 P x
  have hmix := lemma_A16_entrywise_mixing (L := N - 1) (by omega)
    (scaledW_symm hN1 P x h f) (scaledW_nonneg hN1 P x (le_of_lt hh) hf_nn)
    (scaledW_row_sum hN1 P x hf_eq) hδW le_rfl hW_spec m (fun _ => Tx) (fun _ => σ)
    (fun _ _ c d => matT_nonneg hN1 P x (le_of_lt hh) hf_nn c d)
    (fun _ _ c d => by simpa using matT_le_scaledW hN1 P x (le_of_lt hh) hf_nn c d) a b
  simp only [mul_zero, add_zero, one_pow, one_mul, div_one] at hmix
  -- Show `((Tx * Px)^m) a b ≤ prodM m a b` entrywise by induction on `m`!
  let prodM : ℕ → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Nat.rec 1 (fun _ acc => acc * (Tx * permMat σ))
  have hle : ∀ k : ℕ, ∀ c d : Fin (N - 1),
      0 ≤ ((Tx * Px) ^ k) c d ∧ ((Tx * Px) ^ k) c d ≤ prodM k c d := by
    intro k; induction k with
    | zero =>
      intro c d; simp only [pow_zero, prodM]
      exact ⟨by by_cases h : c = d <;> simp [Matrix.one_apply, h], le_rfl⟩
    | succ k ih =>
      intro c d
      have hstep : ∀ e f0, 0 ≤ (Tx * Px) e f0 ∧ (Tx * Px) e f0 ≤ (Tx * permMat σ) e f0 := fun e f0 => by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact ⟨Finset.sum_nonneg fun g _ => mul_nonneg (matT_nonneg hN1 P x (le_of_lt hh) hf_nn e g) (linkMatEntry_nonneg P x _ _),
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (linkMatOff_le_permMat_linkPerm hN1 P x g f0)
            (matT_nonneg hN1 P x (le_of_lt hh) hf_nn e g)⟩
      rw [pow_succ, Matrix.mul_apply]
      change 0 ≤ ∑ e, ((Tx * Px) ^ k) c e * (Tx * Px) e d ∧
        ∑ e, ((Tx * Px) ^ k) c e * (Tx * Px) e d ≤ ∑ e, prodM k c e * (Tx * permMat σ) e d
      exact ⟨Finset.sum_nonneg fun e _ => mul_nonneg (ih c e).1 (hstep e d).1,
        Finset.sum_le_sum fun e _ => mul_le_mul (ih c e).2 (hstep e d).2 (hstep e d).1
          (le_trans (ih c e).1 (ih c e).2)⟩
  exact (hle m a b).2.trans hmix

/-- Entrywise mixing bound for `(T_x P_x)^m * T_x` (`m + 1` factors of `T_x`) via `lemma_A16_entrywise_mixing`! -/
theorem tx_px_pow_tx_entry_le {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) {f : Fin (N - 1) → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1)
    {δ_W : ℝ} (hδW : 0 ≤ δ_W)
    (hW_spec : matOpNorm (scaledW (by omega) P x h f - uniformProj (N - 1)) ≤ δ_W)
    (m : ℕ) (a b : Fin (N - 1)) :
    let hN1 : 1 ≤ N := by omega
    ((matT hN1 P x h f * linkMatOff hN1 P x) ^ m * matT hN1 P x h f) a b ≤
      1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ (m + 1) := by
  intro hN1
  let W := scaledW hN1 P x h f
  let Tx := matT hN1 P x h f
  let Px := linkMatOff hN1 P x
  let σ_seq : ℕ → Equiv.Perm (Fin (N - 1)) := fun k => if k < m then linkPerm hN1 P x else 1
  have hmix := lemma_A16_entrywise_mixing (L := N - 1) (by omega)
    (scaledW_symm hN1 P x h f) (scaledW_nonneg hN1 P x (le_of_lt hh) hf_nn)
    (scaledW_row_sum hN1 P x hf_eq) hδW le_rfl hW_spec (m + 1) (fun _ => Tx) σ_seq
    (fun _ _ c d => matT_nonneg hN1 P x (le_of_lt hh) hf_nn c d)
    (fun _ _ c d => by simpa using matT_le_scaledW hN1 P x (le_of_lt hh) hf_nn c d) a b
  simp only [mul_zero, add_zero, one_pow, one_mul, div_one] at hmix
  let prodM : ℕ → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Nat.rec 1 (fun k acc => acc * (Tx * permMat (σ_seq k)))
  have hle_k : ∀ k ≤ m, ∀ c d : Fin (N - 1),
      0 ≤ ((Tx * Px) ^ k) c d ∧ ((Tx * Px) ^ k) c d ≤ prodM k c d := by
    intro k; induction k with
    | zero =>
      intro _ c d; simp only [pow_zero, prodM]
      exact ⟨by by_cases h : c = d <;> simp [Matrix.one_apply, h], le_rfl⟩
    | succ k ih =>
      intro hk c d
      have hkm : k < m := by omega
      have hσ : σ_seq k = linkPerm hN1 P x := ite_eq_left_of_eq_true _ _ (eq_true hkm)
      have hstep : ∀ e f0, 0 ≤ (Tx * Px) e f0 ∧ (Tx * Px) e f0 ≤ (Tx * permMat (σ_seq k)) e f0 := fun e f0 => by
        rw [hσ, Matrix.mul_apply, Matrix.mul_apply]
        exact ⟨Finset.sum_nonneg fun g _ => mul_nonneg (matT_nonneg hN1 P x (le_of_lt hh) hf_nn e g) (linkMatEntry_nonneg P x _ _),
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (linkMatOff_le_permMat_linkPerm hN1 P x g f0)
            (matT_nonneg hN1 P x (le_of_lt hh) hf_nn e g)⟩
      rw [pow_succ, Matrix.mul_apply]
      change 0 ≤ ∑ e, ((Tx * Px) ^ k) c e * (Tx * Px) e d ∧
        ∑ e, ((Tx * Px) ^ k) c e * (Tx * Px) e d ≤ ∑ e, prodM k c e * (Tx * permMat (σ_seq k)) e d
      exact ⟨Finset.sum_nonneg fun e _ => mul_nonneg (ih (by omega) c e).1 (hstep e d).1,
        Finset.sum_le_sum fun e _ => mul_le_mul (ih (by omega) c e).2 (hstep e d).2 (hstep e d).1
          (le_trans (ih (by omega) c e).1 (ih (by omega) c e).2)⟩
  have hperm1 : permMat (σ_seq m) = (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) := by
    have hσm : σ_seq m = 1 := ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl m))
    rw [hσm]; ext c d; simp [permMat, Matrix.one_apply]; rfl
  have hlast : ((Tx * Px) ^ m * Tx) a b ≤ prodM (m + 1) a b := by
    change ((Tx * Px) ^ m * Tx) a b ≤ (prodM m * (Tx * permMat (σ_seq m))) a b
    rw [hperm1, Matrix.mul_one, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (hle_k m le_rfl a e).2 (matT_nonneg hN1 P x (le_of_lt hh) hf_nn e b)
  exact hlast.trans hmix

/-- **Reverse Path Simplicity Sandwich (`rev_simple_sandwich`):**
    On any valid ambient graph with `0 ≤ f ≤ 2` and `W 1 = 1`:
    `0 ≤ walkSumRev - simpleRevWeightSum ≤ (4 / h) * ∑_{t₁ + 2 ≤ t₂ ≤ j} ∑_{y, z} P_x(y, z) *`
    `(((T_x P_x)^{t₂ - t₁ - 1} T_x)_{z, y} + ((T_x P_x)^{t₂ - t₁ - 1} T_x)_{z, z})`!
    Clean, short proof using row-sums `≤ 1` for the left and right external stretches! -/
theorem rev_simple_sandwich {N i j : ℕ} (hN : 2 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ)
    (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P' x h).mulVec f) a = 1) :
    let hN1 : 1 ≤ N := by omega
    let Px := linkMatOff hN1 P' x
    let Tx := matT hN1 P' x h f
    simpleRevWeightSum (j := j) hN1 P' x h f ≤ walkSumRev hN1 P' x h f j ∧
    walkSumRev hN1 P' x h f j - simpleRevWeightSum (j := j) hN1 P' x h f ≤
      (4 / h) * ∑ t₁ : Fin (j + 1),
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1),
          ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
            Px y z *
              (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y +
               ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z) := by
  intro hN1 Px Tx
  let W := scaledW hN1 P' x h f
  have hW_nn : ∀ a b, 0 ≤ W a b := scaledW_nonneg hN1 P' x (le_of_lt hh) hf_lo
  have hW_row : ∀ a, ∑ b : Fin (N - 1), W a b = 1 := scaledW_row_sum hN1 P' x hf_eq
  have hTx_nn : ∀ a b, 0 ≤ Tx a b := matT_nonneg hN1 P' x (le_of_lt hh) hf_lo
  have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P' x _ _
  have hwt_nn : ∀ v : Fin (2 * j + 2) → Fin (N - 1), 0 ≤ revPathWeight hN1 P' x h f v := fun v =>
    mul_nonneg (div_nonneg (mul_nonneg (hf_lo _) (hf_lo _)) (le_of_lt hh))
      (Finset.prod_nonneg fun _ _ => hW_nn _ _)
  have hwt_le : ∀ v : Fin (2 * j + 2) → Fin (N - 1),
      revPathWeight hN1 P' x h f v ≤
        (4 / h) * ∏ r : Fin j, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩) := fun v => by
    unfold revPathWeight
    have h4 : f (v ⟨0, by omega⟩) * f (v ⟨2 * j + 1, by omega⟩) ≤ 4 := by
      have h0l := hf_lo (v ⟨0, by omega⟩); have h0h := hf_hi (v ⟨0, by omega⟩)
      have h1l := hf_lo (v ⟨2 * j + 1, by omega⟩); have h1h := hf_hi (v ⟨2 * j + 1, by omega⟩)
      nlinarith
    have hff : f (v ⟨0, by omega⟩) * f (v ⟨2 * j + 1, by omega⟩) / h ≤ 4 / h :=
      div_le_div_of_nonneg_right h4 (le_of_lt hh)
    exact mul_le_mul_of_nonneg_right hff (Finset.prod_nonneg fun _ _ => hW_nn _ _)
  let S_all := Finset.univ.filter (IsWalkRevTuple hN1 P' x (j := j))
  let S_simp := Finset.univ.filter (IsSimpleRevTuple hN1 P' x (j := j))
  have hsimp_sub : S_simp ⊆ S_all := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
  have hsum_all : walkSumRev hN1 P' x h f j = ∑ v ∈ S_all, revPathWeight hN1 P' x h f v :=
    walkSumRev_eq_sum_walks hN P' x hh f
  have hsum_simp : simpleRevWeightSum (j := j) hN1 P' x h f = ∑ v ∈ S_simp, revPathWeight hN1 P' x h f v := by
    unfold simpleRevWeightSum; rfl
  have hpart1 : simpleRevWeightSum (j := j) hN1 P' x h f ≤ walkSumRev hN1 P' x h f j := by
    rw [hsum_all, hsum_simp]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsimp_sub fun v _ _ => hwt_nn v
  refine ⟨hpart1, ?_⟩
  rw [hsum_all, hsum_simp, ← Finset.sum_sdiff hsimp_sub, add_sub_cancel_right]
  -- Helper 1: Sum of left/right stretches of length `k` starting/ending at a fixed vertex is `≤ 1`!
  have hstretch_le1 : ∀ (k : ℕ) (a : Fin (N - 1)),
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * k + 2) → Fin (N - 1) =>
        (∀ t : Fin (2 * k + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (k + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin k, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = a),
        (∏ r : Fin k, W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)) ≤ 1 := by
    intro k; induction k with
    | zero =>
      intro a
      let S0 := Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
        (∀ t : Fin 2, ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin 1, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin 0, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = a)
      have hcard1 : S0.card ≤ 1 := by
        rw [Finset.card_le_one]; intro u₁ h1 u₂ h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨_, h1P, _, h10⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨_, h2P, _, h20⟩
        funext t; fin_cases t
        · exact h10.trans h20.symm
        · have e1 := h1P ⟨0, by omega⟩; have e2 := h2P ⟨0, by omega⟩
          dsimp only at e1 e2; rw [h10] at e1; rw [h20] at e2
          exact offRoot_injective hN1 x (linkMatching_unique_neighbor P'.2.1 e1 e2)
      change ∑ u ∈ S0, (∏ r : Fin 0, _) ≤ 1
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard1
    | succ k ih =>
      intro a
      let Sk := Finset.univ.filter (fun u : Fin (2 * (k + 1) + 2) → Fin (N - 1) =>
        (∀ t : Fin (2 * (k + 1) + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (k + 1 + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin (k + 1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = a)
      by_cases hex : ∃ b : Fin (N - 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
      · obtain ⟨b, hab⟩ := hex
        -- Partition `Sk` by `c = u 2`: every `u ∈ Sk` has `u 0 = a`, `u 1 = b`, and `u (2 + t)` is a `k`-walk from `c`!
        have hu1_eq : ∀ u ∈ Sk, u ⟨1, by omega⟩ = b := fun u hu => by
          rcases (Finset.mem_filter.mp hu).2 with ⟨_, hP, _, h0⟩
          have e := hP ⟨0, by omega⟩; dsimp only at e; rw [h0] at e
          exact offRoot_injective hN1 x (linkMatching_unique_neighbor P'.2.1 e hab)
        have hpart : ∑ u ∈ Sk, (∏ r : Fin (k + 1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)) =
            ∑ c : Fin (N - 1), ∑ u ∈ Sk.filter (fun u => u ⟨2, by omega⟩ = c),
              (∏ r : Fin (k + 1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun hu => ⟨u ⟨2, by omega⟩, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
          · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        change ∑ u ∈ Sk, _ ≤ 1
        rw [hpart, ← hW_row b]
        apply Finset.sum_le_sum; intro c _
        let tail : (Fin (2 * (k + 1) + 2) → Fin (N - 1)) → (Fin (2 * k + 2) → Fin (N - 1)) :=
          fun u t => u ⟨t.1 + 2, by omega⟩
        let S_c := Sk.filter (fun u => u ⟨2, by omega⟩ = c)
        have hinj : Set.InjOn tail (S_c : Set _) := by
          intro u₁ h1 u₂ h2 heq
          have h1k := (Finset.mem_filter.mp h1).1; have h2k := (Finset.mem_filter.mp h2).1
          have h10 := (Finset.mem_filter.mp h1k).2.2.2.2
          have h20 := (Finset.mem_filter.mp h2k).2.2.2.2
          have h11 := hu1_eq u₁ h1k; have h21 := hu1_eq u₂ h2k
          funext t
          by_cases ht0 : t.1 = 0
          · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this]; exact h10.trans h20.symm
          · by_cases ht1 : t.1 = 1
            · have : t = ⟨1, by omega⟩ := Fin.ext ht1; rw [this]; exact h11.trans h21.symm
            · have := congrFun heq ⟨t.1 - 2, by have := t.isLt; omega⟩
              dsimp only [tail] at this
              have hi : (⟨t.1 - 2 + 2, by have := t.isLt; omega⟩ : Fin (2 * (k + 1) + 2)) = t :=
                Fin.ext (by dsimp only; omega)
              rwa [hi] at this
        have hsub : S_c.image tail ⊆ Finset.univ.filter (fun u : Fin (2 * k + 2) → Fin (N - 1) =>
            (∀ t : Fin (2 * k + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
            (∀ r : Fin (k + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin k, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = c) := by
          intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          rcases Finset.mem_filter.mp hu with ⟨huK, hu2⟩
          rcases (Finset.mem_filter.mp huK).2 with ⟨hS, hP, hA, _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun t => hS ⟨t.1 + 2, by have := t.isLt; omega⟩,
            fun r => by
              dsimp only [tail]; have := hP ⟨r.1 + 1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * r.1 + 2, by have := r.isLt; omega⟩ : Fin (2 * (k + 1) + 2)) =
                  ⟨2 * (r.1 + 1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * r.1 + 1 + 2, by have := r.isLt; omega⟩ : Fin (2 * (k + 1) + 2)) =
                  ⟨2 * (r.1 + 1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only [tail]; have := hA ⟨r.1 + 1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * r.1 + 1 + 2, by have := r.isLt; omega⟩ : Fin (2 * (k + 1) + 2)) =
                  ⟨2 * (r.1 + 1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * r.1 + 2 + 2, by have := r.isLt; omega⟩ : Fin (2 * (k + 1) + 2)) =
                  ⟨2 * (r.1 + 1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            by dsimp only [tail]; exact hu2⟩
        let gTail : (Fin (2 * k + 2) → Fin (N - 1)) → ℝ :=
          fun w => ∏ r : Fin k, W (w ⟨2 * r.1 + 1, by omega⟩) (w ⟨2 * r.1 + 2, by omega⟩)
        have hsplit_p : ∀ u ∈ S_c,
            (∏ r : Fin (k + 1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)) =
            W b c * gTail (tail u) := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huK, hu2⟩
          have hu1 := hu1_eq u huK
          rw [Fin.prod_univ_succ]
          congr 1
          simp only [Fin.val_zero, mul_zero, zero_add]; rw [hu1, hu2]
        calc ∑ u ∈ S_c, ∏ r : Fin (k + 1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)
            = W b c * ∑ u ∈ S_c, gTail (tail u) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl hsplit_p
          _ = W b c * ∑ w ∈ S_c.image tail, gTail w := by rw [Finset.sum_image (f := gTail) hinj]
          _ ≤ W b c * 1 := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _).trans (ih c))
              (hW_nn b c)
          _ = W b c := mul_one _
      · have hemp : Sk = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨_, hP, _, h0⟩
          have e := hP ⟨0, by omega⟩; dsimp only at e; rw [h0] at e
          exact hex ⟨u ⟨1, by omega⟩, e⟩
        change ∑ u ∈ Sk, _ ≤ 1; rw [hemp, Finset.sum_empty]; norm_num
  -- Helper 2: Middle stretch of `m + 1` leave steps from `zm` to `wm` is `≤ ((Tx * Px)^m * Tx) zm wm`!
  have hMid_le : ∀ (m : ℕ) (zm wm : Fin (N - 1)),
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * (m + 1)) → Fin (N - 1) =>
        (∀ t : Fin (2 * (m + 1)), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (m + 1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin m, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = zm ∧ u ⟨2 * m + 1, by omega⟩ = wm),
        (∏ r : Fin (m + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)) ≤
      ((Tx * Px) ^ m * Tx) zm wm := by
    intro m; induction m with
    | zero =>
      intro zm wm; simp only [pow_zero, Matrix.one_mul]
      by_cases hok : ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x zm) ∧
          ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x wm) ∧
          (leaveGraph N P'.1).Adj (offRoot hN1 x zm) (offRoot hN1 x wm)
      · rcases hok with ⟨hzS, hwS, hzwA⟩
        have hnoP : ¬(linkMatching N P'.1 x).Adj (offRoot hN1 x zm) (offRoot hN1 x wm) := fun hP =>
          hzwA.2 _ hP.2.2.2 ⟨by simp, by simp⟩
        have hTx_eq : Tx zm wm = W zm wm := by simp [Tx, matT, indS, linkMatOff, linkMatEntry, hzS, hwS, hnoP]; rfl
        rw [hTx_eq]
        let S0 := Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
          (∀ t : Fin 2, ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
          (∀ r : Fin 1, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
            (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
          (∀ r : Fin 0, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
            (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
          u ⟨0, by omega⟩ = zm ∧ u ⟨1, by omega⟩ = wm)
        have hcard1 : S0.card ≤ 1 := by
          rw [Finset.card_le_one]; intro u₁ h1 u₂ h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, h10, h11⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, _, h20, h21⟩
          funext t; fin_cases t
          · exact h10.trans h20.symm
          · exact h11.trans h21.symm
        change ∑ u ∈ S0, _ ≤ _
        calc ∑ u ∈ S0, ∏ r : Fin 1, W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)
            = ∑ _u ∈ S0, W zm wm := Finset.sum_congr rfl fun u hu => by
              rcases (Finset.mem_filter.mp hu).2 with ⟨_, _, _, h0, h1⟩
              rw [Fin.prod_univ_one]; simp only [Fin.val_zero, mul_zero, zero_add]; rw [h0, h1]
          _ = (S0.card : ℝ) * W zm wm := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * W zm wm := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (hW_nn zm wm)
          _ = W zm wm := one_mul _
      · have hemp : Finset.univ.filter (fun u : Fin 2 → Fin (N - 1) =>
            (∀ t : Fin 2, ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
            (∀ r : Fin 1, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin 0, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = zm ∧ u ⟨1, by omega⟩ = wm) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨hS, hA, _, h0, h1⟩
          apply hok; refine ⟨by have := hS ⟨0, by omega⟩; rwa [h0] at this,
            by have := hS ⟨1, by omega⟩; rwa [h1] at this, ?_⟩
          have := hA ⟨0, by omega⟩; dsimp only at this; rwa [h0, h1] at this
        rw [hemp, Finset.sum_empty]; exact hTx_nn zm wm
    | succ m ih =>
      intro zm wm
      have hfac : ((Tx * Px) ^ (m + 1) * Tx) zm wm =
          ∑ b : Fin (N - 1), ∑ d : Fin (N - 1),
            ((Tx * Px) ^ m * Tx) zm b * Px b d * Tx d wm := by
        rw [pow_succ, ← Matrix.mul_assoc ((Tx * Px) ^ m) Tx Px, Matrix.mul_assoc ((Tx * Px) ^ m * Tx) Px Tx]
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr rfl; intro e _; ring
      rw [hfac]
      let Sm := Finset.univ.filter (fun u : Fin (2 * (m + 1 + 1)) → Fin (N - 1) =>
        (∀ t : Fin (2 * (m + 1 + 1)), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (m + 1 + 1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin (m + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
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
      change ∑ u ∈ Sm, _ ≤ _; rw [hpart]
      apply Finset.sum_le_sum; intro b _; apply Finset.sum_le_sum; intro d _
      by_cases hst : (¬(leaveGraph N P'.1).Adj x (offRoot hN1 x d)) ∧
          (¬(leaveGraph N P'.1).Adj x (offRoot hN1 x wm)) ∧
          (leaveGraph N P'.1).Adj (offRoot hN1 x d) (offRoot hN1 x wm) ∧
          (linkMatching N P'.1 x).Adj (offRoot hN1 x b) (offRoot hN1 x d)
      · rcases hst with ⟨hdS, hwS, hdwA, hbdP⟩
        have hnoP : ¬(linkMatching N P'.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x wm) := fun hP =>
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
            · have : t = ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp only; omega)
              rw [this]; exact h1w.trans h2w.symm
        have hsub : S_bd.image res ⊆ Finset.univ.filter (fun u : Fin (2 * (m + 1)) → Fin (N - 1) =>
            (∀ t : Fin (2 * (m + 1)), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
            (∀ r : Fin (m + 1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
            (∀ r : Fin m, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
              (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
            u ⟨0, by omega⟩ = zm ∧ u ⟨2 * m + 1, by omega⟩ = b) := by
          intro u' hu'; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
          rcases Finset.mem_filter.mp hu with ⟨huA, hub, _⟩
          rcases (Finset.mem_filter.mp huA).2 with ⟨hS, hA, hP, h0, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => hS ⟨t.1, by omega⟩,
            fun r => hA ⟨r.1, by omega⟩, fun r => hP ⟨r.1, by omega⟩, h0, hub⟩
        let gRes : (Fin (2 * (m + 1)) → Fin (N - 1)) → ℝ :=
          fun u' => ∏ r : Fin (m + 1), W (u' ⟨2 * r.1, by omega⟩) (u' ⟨2 * r.1 + 1, by omega⟩)
        calc ∑ u ∈ S_bd, (∏ r : Fin (m + 1 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩))
            = (∑ u ∈ S_bd, gRes (res u)) * W d wm := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huA, _, hud⟩
              have huw := (Finset.mem_filter.mp huA).2.2.2.2.2
              rw [Fin.prod_univ_castSucc]; congr 1
              have h1 : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (2 * (m + 1 + 1))) = ⟨2 * m + 2, by omega⟩ :=
                Fin.ext (by dsimp only; simp [Fin.val_last]; omega)
              have h2 : (⟨2 * (Fin.last (m + 1)).1 + 1, by omega⟩ : Fin (2 * (m + 1 + 1))) = ⟨2 * (m + 1) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; simp [Fin.val_last])
              rw [h1, h2, hud, huw]
          _ = (∑ u' ∈ S_bd.image res, gRes u') * W d wm := by rw [Finset.sum_image (f := gRes) hinj]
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
        have h1 : 0 ≤ ((Tx * Px) ^ m * Tx) zm b :=
          le_trans (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _) (ih zm b)
        exact mul_nonneg (mul_nonneg h1 (hPx_nn b d)) (hTx_nn d wm)
  -- Per-slice bound for fixed `(t₁, t₂, y, z, w)` (`t₁ + 2 ≤ t₂ ≤ j`, `v (2t₁) = y`, `v (2t₁+1) = z`, `v (2t₂) = w`)!
  have hslice : ∀ (t₁ t₂ : Fin (j + 1)) (hgap : t₁.1 + 2 ≤ t₂.1) (y z w : Fin (N - 1)),
      ∑ v ∈ S_all.filter (fun v => v ⟨2 * t₁.1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 1, by omega⟩ = z ∧ v ⟨2 * t₂.1, by omega⟩ = w),
        revPathWeight hN1 P' x h f v ≤
      (4 / h) * (Px y z * ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w) := by
    intro t₁ t₂ hgap y z w
    by_cases hyzP : (linkMatching N P'.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z)
    · have hPx1 : Px y z = 1 := by simp [Px, linkMatOff, linkMatEntry, hyzP]
      rw [hPx1, one_mul]
      let S_sl := S_all.filter (fun v => v ⟨2 * t₁.1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 1, by omega⟩ = z ∧ v ⟨2 * t₂.1, by omega⟩ = w)
      -- Split `v` into:
      -- Left (reversed): `uL : Fin (2 * t₁ + 2) → Fin (N - 1)` starting at `uL 0 = z` (`v (2t₁ + 1 - k)`),
      -- Mid: `uM : Fin (2 * (t₂ - t₁)) → Fin (N - 1)` from `uM 0 = z` (`v (2t₁ + 1)`) to `uM (2(t₂-t₁)-1) = w` (`v (2t₂)`),
      -- Right: `uR : Fin (2 * (j - t₂) + 2) → Fin (N - 1)` starting at `uR 0 = w` (`v (2t₂ + k)`).
      let LeftSet := Finset.univ.filter (fun u : Fin (2 * t₁.1 + 2) → Fin (N - 1) =>
        (∀ t : Fin (2 * t₁.1 + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (t₁.1 + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin t₁.1, (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = z)
      set m0 := t₂.1 - t₁.1 - 1
      have hm0_eq : t₂.1 - t₁.1 = m0 + 1 := by omega
      let MidSet := Finset.univ.filter (fun u : Fin (2 * (m0 + 1)) → Fin (N - 1) =>
        (∀ t : Fin (2 * (m0 + 1)), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (m0 + 1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin m0, (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = z ∧ u ⟨2 * m0 + 1, by omega⟩ = w)
      let RightSet := Finset.univ.filter (fun u : Fin (2 * (j - t₂.1) + 2) → Fin (N - 1) =>
        (∀ t : Fin (2 * (j - t₂.1) + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x (u t))) ∧
        (∀ r : Fin (j - t₂.1 + 1), (linkMatching N P'.1 x).Adj (offRoot hN1 x (u ⟨2 * r.1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))) ∧
        (∀ r : Fin (j - t₂.1), (leaveGraph N P'.1).Adj (offRoot hN1 x (u ⟨2 * r.1 + 1, by omega⟩))
          (offRoot hN1 x (u ⟨2 * r.1 + 2, by omega⟩))) ∧
        u ⟨0, by omega⟩ = w)
      let wL : (Fin (2 * t₁.1 + 2) → Fin (N - 1)) → ℝ := fun u =>
        ∏ r : Fin t₁.1, W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)
      let wM : (Fin (2 * (m0 + 1)) → Fin (N - 1)) → ℝ := fun u =>
        ∏ r : Fin (m0 + 1), W (u ⟨2 * r.1, by omega⟩) (u ⟨2 * r.1 + 1, by omega⟩)
      let wR : (Fin (2 * (j - t₂.1) + 2) → Fin (N - 1)) → ℝ := fun u =>
        ∏ r : Fin (j - t₂.1), W (u ⟨2 * r.1 + 1, by omega⟩) (u ⟨2 * r.1 + 2, by omega⟩)
      let splitL : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * t₁.1 + 2) → Fin (N - 1)) :=
        fun v k => v ⟨2 * t₁.1 + 1 - k.1, by have := t₁.isLt; omega⟩
      let splitM : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (m0 + 1)) → Fin (N - 1)) :=
        fun v k => v ⟨2 * t₁.1 + 1 + k.1, by have := t₂.isLt; have := k.isLt; omega⟩
      let splitR : (Fin (2 * j + 2) → Fin (N - 1)) → (Fin (2 * (j - t₂.1) + 2) → Fin (N - 1)) :=
        fun v k => v ⟨2 * t₂.1 + k.1, by have := t₂.isLt; have := k.isLt; omega⟩
      let split3 := fun v => (splitL v, (splitM v, splitR v))
      have hinj3 : Set.InjOn split3 (S_sl : Set _) := by
        intro v₁ _ v₂ _ heq
        have hL := congrArg Prod.fst heq
        have hM := congrArg (fun p => p.2.1) heq
        have hR := congrArg (fun p => p.2.2) heq
        funext k
        have hklt := k.isLt; have ht1 := t₁.isLt; have ht2 := t₂.isLt
        by_cases hk1 : k.1 ≤ 2 * t₁.1 + 1
        · have := congrFun hL ⟨2 * t₁.1 + 1 - k.1, by omega⟩
          dsimp only [split3, splitL] at this
          have hi : (⟨2 * t₁.1 + 1 - (2 * t₁.1 + 1 - k.1), by omega⟩ : Fin (2 * j + 2)) = k :=
            Fin.ext (by dsimp only; omega)
          rwa [hi] at this
        · by_cases hk2 : k.1 < 2 * t₂.1
          · have := congrFun hM ⟨k.1 - (2 * t₁.1 + 1), by omega⟩
            dsimp only [split3, splitM] at this
            have hi : (⟨2 * t₁.1 + 1 + (k.1 - (2 * t₁.1 + 1)), by omega⟩ : Fin (2 * j + 2)) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [hi] at this
          · have := congrFun hR ⟨k.1 - 2 * t₂.1, by omega⟩
            dsimp only [split3, splitR] at this
            have hi : (⟨2 * t₂.1 + (k.1 - 2 * t₂.1), by omega⟩ : Fin (2 * j + 2)) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [hi] at this
      have himg3 : S_sl.image split3 ⊆ LeftSet ×ˢ (MidSet ×ˢ RightSet) := by
        intro p hp; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        rcases Finset.mem_filter.mp hv with ⟨hvA, _, hvz, hvw⟩
        rcases (Finset.mem_filter.mp hvA).2 with ⟨hS, hP, hA⟩
        have ht1 := t₁.isLt; have ht2 := t₂.isLt
        dsimp only [split3, splitL, splitM, splitR]
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun t => hS ⟨2 * t₁.1 + 1 - t.1, by omega⟩,
            fun r => by
              dsimp only
              have := (hP ⟨t₁.1 - r.1, by have := r.isLt; omega⟩).symm
              have h1 : (⟨2 * t₁.1 + 1 - 2 * r.1, by omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 - r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
              have h2 : (⟨2 * t₁.1 + 1 - (2 * r.1 + 1), by omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 - r.1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only
              have := (hA ⟨t₁.1 - 1 - r.1, by have := r.isLt; omega⟩).symm
              have h1 : (⟨2 * t₁.1 + 1 - (2 * r.1 + 1), by omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 - 1 - r.1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
              have h2 : (⟨2 * t₁.1 + 1 - (2 * r.1 + 2), by omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 - 1 - r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
              rw [h1, h2]; exact this,
            by dsimp only; exact hvz⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun t => hS ⟨2 * t₁.1 + 1 + t.1, by have := t.isLt; omega⟩,
            fun r => by
              dsimp only
              have := hA ⟨t₁.1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₁.1 + 1 + 2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₁.1 + 1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + r.1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only
              have := hP ⟨t₁.1 + 1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₁.1 + 1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₁.1 + 1 + (2 * r.1 + 2), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₁.1 + 1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            by dsimp only; convert hvz using 2,
            by dsimp only; convert hvw using 2; exact Fin.ext (by dsimp only; omega)⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun t => hS ⟨2 * t₂.1 + t.1, by have := t.isLt; omega⟩,
            fun r => by
              dsimp only
              have := hP ⟨t₂.1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₂.1 + 2 * r.1, by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₂.1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            fun r => by
              dsimp only
              have := hA ⟨t₂.1 + r.1, by have := r.isLt; omega⟩
              have h1 : (⟨2 * t₂.1 + (2 * r.1 + 1), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have h2 : (⟨2 * t₂.1 + (2 * r.1 + 2), by have := r.isLt; omega⟩ : Fin (2 * j + 2)) =
                  ⟨2 * (t₂.1 + r.1) + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, h2]; exact this,
            by dsimp only; convert hvw using 2⟩
      have hW_s : ∀ a b, W a b = W b a := fun a b => congrFun (congrFun (scaledW_symm hN1 P' x h f) b) a
      have hwt_split : ∀ v, ∏ r : Fin j, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩) =
          wL (splitL v) * (wM (splitM v) * wR (splitR v)) := by
        intro v; dsimp only [wL, wM, wR, splitL, splitM, splitR]
        let g : ℕ → ℝ := fun r => if hr : r < j then W (v ⟨2 * r + 1, by omega⟩) (v ⟨2 * r + 2, by omega⟩) else 1
        have ht1 := t₁.isLt; have ht2 := t₂.isLt
        have hfull : (∏ r : Fin j, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
            ∏ r ∈ Finset.range j, g r := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, r.isLt, ↓reduceDIte]
        have h1 : ∏ r : Fin t₁.1, W (v ⟨2 * t₁.1 + 1 - (2 * r.1 + 1), by omega⟩)
              (v ⟨2 * t₁.1 + 1 - (2 * r.1 + 2), by omega⟩) =
            ∏ r ∈ Finset.range t₁.1, g r := by
          let eL : Fin t₁.1 ≃ Fin t₁.1 :=
            { toFun := fun r => ⟨t₁.1 - 1 - r.1, by have := r.isLt; omega⟩
              invFun := fun r => ⟨t₁.1 - 1 - r.1, by have := r.isLt; omega⟩
              left_inv := fun r => Fin.ext (by have := r.isLt; dsimp only; omega)
              right_inv := fun r => Fin.ext (by have := r.isLt; dsimp only; omega) }
          rw [← Fin.prod_univ_eq_prod_range]
          refine Fintype.prod_equiv eL _ _ fun r => ?_
          dsimp only [eL, Equiv.coe_fn_mk]
          simp only [g, show t₁.1 - 1 - r.1 < j by have := r.isLt; omega, ↓reduceDIte]
          rw [hW_s]; congr 1
          · exact congrArg v (Fin.ext (by dsimp only; have := r.isLt; omega))
          · exact congrArg v (Fin.ext (by dsimp only; have := r.isLt; omega))
        have h2 : ∏ r : Fin (m0 + 1), W (v ⟨2 * t₁.1 + 1 + 2 * r.1, by have := r.isLt; omega⟩)
              (v ⟨2 * t₁.1 + 1 + (2 * r.1 + 1), by have := r.isLt; omega⟩) =
            ∏ r ∈ Finset.range (m0 + 1), g (t₁.1 + r) := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, show t₁.1 + r.1 < j by have := r.isLt; omega, ↓reduceDIte]
          congr 1
          · exact congrArg v (Fin.ext (by dsimp only; omega))
          · exact congrArg v (Fin.ext (by dsimp only; omega))
        have h3 : ∏ r : Fin (j - t₂.1), W (v ⟨2 * t₂.1 + (2 * r.1 + 1), by have := r.isLt; omega⟩)
              (v ⟨2 * t₂.1 + (2 * r.1 + 2), by have := r.isLt; omega⟩) =
            ∏ r ∈ Finset.range (j - t₂.1), g (t₂.1 + r) := by
          rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro r _
          simp only [g, show t₂.1 + r.1 < j by have := r.isLt; omega, ↓reduceDIte]
          congr 1
          · exact congrArg v (Fin.ext (by dsimp only; omega))
          · exact congrArg v (Fin.ext (by dsimp only; omega))
        rw [hfull, h1, h2, h3]
        have hj_eq : j = (t₁.1 + (m0 + 1)) + (j - t₂.1) := by omega
        have ht2_eq : t₁.1 + (m0 + 1) = t₂.1 := by omega
        conv_lhs => rw [hj_eq, Finset.prod_range_add, Finset.prod_range_add, ht2_eq]
        rw [mul_assoc]
      let fprod := fun p : (Fin (2 * t₁.1 + 2) → Fin (N - 1)) ×
          ((Fin (2 * (m0 + 1)) → Fin (N - 1)) × (Fin (2 * (j - t₂.1) + 2) → Fin (N - 1))) =>
        wL p.1 * (wM p.2.1 * wR p.2.2)
      have hL_nn : 0 ≤ ∑ u ∈ LeftSet, wL u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hM_nn : 0 ≤ ∑ u ∈ MidSet, wM u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hR_nn : 0 ≤ ∑ u ∈ RightSet, wR u := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _
      have hL_le1 : ∑ u ∈ LeftSet, wL u ≤ 1 := hstretch_le1 t₁.1 z
      have hR_le1 : ∑ u ∈ RightSet, wR u ≤ 1 := hstretch_le1 (j - t₂.1) w
      have hM_le1 : ∑ u ∈ MidSet, wM u ≤ ((Tx * Px) ^ m0 * Tx) z w := hMid_le m0 z w
      calc ∑ v ∈ S_sl, revPathWeight hN1 P' x h f v
          ≤ ∑ v ∈ S_sl, (4 / h) * ∏ r : Fin j, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩) :=
            Finset.sum_le_sum fun v _ => hwt_le v
        _ = (4 / h) * ∑ v ∈ S_sl, fprod (split3 v) := by
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun v _ => hwt_split v
        _ = (4 / h) * ∑ p ∈ S_sl.image split3, fprod p := by
            rw [Finset.sum_image (f := fprod) hinj3]
        _ ≤ (4 / h) * ∑ p ∈ LeftSet ×ˢ (MidSet ×ˢ RightSet), fprod p :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg3 fun p _ _ =>
                mul_nonneg (Finset.prod_nonneg fun _ _ => hW_nn _ _)
                  (mul_nonneg (Finset.prod_nonneg fun _ _ => hW_nn _ _) (Finset.prod_nonneg fun _ _ => hW_nn _ _)))
              (by positivity)
        _ = (4 / h) * ((∑ u ∈ LeftSet, wL u) * ((∑ u ∈ MidSet, wM u) * (∑ u ∈ RightSet, wR u))) := by
            congr 1; dsimp only [fprod]
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro uL _
            rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, Finset.sum_mul]
        _ ≤ (4 / h) * (1 * (((Tx * Px) ^ m0 * Tx) z w * 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hL_le1 (mul_le_mul hM_le1 hR_le1 hR_nn (le_trans hM_nn hM_le1))
                (mul_nonneg hM_nn hR_nn) (by norm_num))
              (by positivity)
        _ = (4 / h) * ((Tx * Px) ^ m0 * Tx) z w := by ring
    · have hemp : S_all.filter (fun v => v ⟨2 * t₁.1, by omega⟩ = y ∧
          v ⟨2 * t₁.1 + 1, by omega⟩ = z ∧ v ⟨2 * t₂.1, by omega⟩ = w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvA, hvy, hvz, _⟩
        have hlink := (Finset.mem_filter.mp hvA).2.2.1 t₁
        rw [hvy, hvz] at hlink; exact hyzP hlink
      rw [hemp, Finset.sum_empty]
      have h1 : 0 ≤ ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z w :=
        le_trans (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _) (hMid_le _ z w)
      exact mul_nonneg (by positivity) (mul_nonneg (hPx_nn y z) h1)
  -- Union bound over `(t₁, t₂, y, z)` and `w ∈ {y, z}`!
  have hcover : S_all \ S_simp ⊆
      (Finset.univ : Finset (Fin (j + 1))).biUnion fun t₁ =>
      (Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1)).biUnion fun t₂ =>
      (Finset.univ : Finset (Fin (N - 1))).biUnion fun y =>
      (Finset.univ : Finset (Fin (N - 1))).biUnion fun z =>
        S_all.filter (fun v => v ⟨2 * t₁.1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 1, by omega⟩ = z ∧
          v ⟨2 * t₂.1, by omega⟩ = y) ∪
        S_all.filter (fun v => v ⟨2 * t₁.1, by omega⟩ = y ∧ v ⟨2 * t₁.1 + 1, by omega⟩ = z ∧
          v ⟨2 * t₂.1, by omega⟩ = z) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvA, hnotS⟩
    have hw := (Finset.mem_filter.mp hvA).2
    have hninj : ¬Function.Injective v := fun hinj =>
      hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hw⟩)
    obtain ⟨t₁, t₂, hgap, hsame⟩ := noninj_revWalk_iff hN1 P' x hw hninj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union]
    refine ⟨t₁, t₂, hgap, v ⟨2 * t₁.1, by omega⟩, v ⟨2 * t₁.1 + 1, by omega⟩, ?_⟩
    rcases hsame with h1 | h2
    · exact Or.inl ⟨hvA, rfl, rfl, h1⟩
    · exact Or.inr ⟨hvA, rfl, rfl, h2⟩
  have hunion_le : ∀ (s t : Finset (Fin (2 * j + 2) → Fin (N - 1))),
      ∑ v ∈ s ∪ t, revPathWeight hN1 P' x h f v ≤
      ∑ v ∈ s, revPathWeight hN1 P' x h f v + ∑ v ∈ t, revPathWeight hN1 P' x h f v := fun s t => by
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := revPathWeight hN1 P' x h f)
    have h2 : 0 ≤ ∑ v ∈ s ∩ t, revPathWeight hN1 P' x h f v := Finset.sum_nonneg fun v _ => hwt_nn v
    linarith
  have hbiU : ∀ {α : Type} (s : Finset α) (t : α → Finset (Fin (2 * j + 2) → Fin (N - 1))),
      ∑ v ∈ s.biUnion t, revPathWeight hN1 P' x h f v ≤
      ∑ a ∈ s, ∑ v ∈ t a, revPathWeight hN1 P' x h f v := by
    intro α s t; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hunion_le _ _).trans (add_le_add le_rfl ih)
  calc ∑ v ∈ S_all \ S_simp, revPathWeight hN1 P' x h f v
      ≤ ∑ v ∈ (Finset.univ : Finset (Fin (j + 1))).biUnion _, revPathWeight hN1 P' x h f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun v _ _ => hwt_nn v
    _ ≤ ∑ t₁ : Fin (j + 1), ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1),
          ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
            ((4 / h) * (Px y z * ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y) +
             (4 / h) * (Px y z * ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z)) := by
        refine (hbiU _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
        refine (hbiU _ _).trans (Finset.sum_le_sum fun t₂ ht₂ => ?_)
        have hgap := (Finset.mem_filter.mp ht₂).2
        refine (hbiU _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (hbiU _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        exact (hunion_le _ _).trans (add_le_add (hslice t₁ t₂ hgap y z y) (hslice t₁ t₂ hgap y z z))
    _ = (4 / h) * ∑ t₁ : Fin (j + 1),
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1),
            ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
              Px y z *
                (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y +
                 ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t₂ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring

/-! ### Part 2: Quantitative Simplicity Bounds (Proposition A.18(ii)–(iii)) -/

/-- Entrywise bound on `matT`: when `0 ≤ f ≤ 2` and `h > 0`, `Tx a b ≤ (4 / h) * leaveAdj P (offRoot a) (offRoot b)`. -/
lemma matT_entry_le_four_div_h {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) {f : Fin (N - 1) → ℝ} (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2)
    (a b : Fin (N - 1)) :
    matT hN1 P x h f a b ≤
      (4 / h) * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) := by
  simp only [matT, scaledW, ambientKernel, ambientGraphMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hadj : (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b)
  · have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b) := fun hP =>
      hadj.2 _ hP.2.2.2 ⟨by simp, by simp⟩
    have hA1 : leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) = 1 := by
      unfold leaveAdj; exact ite_eq_left_of_eq_true _ _ (eq_true hadj)
    have hP0 : linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b) = 0 := by
      unfold linkMatEntry; exact ite_eq_right_of_eq_false _ _ (eq_false hnoP)
    rw [hA1, hP0, add_zero, mul_one, mul_one]
    have hcoef : indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) ≤ 1 := by
      unfold indS linkMatOff linkMatEntry; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    have hff : f a * h⁻¹ * f b ≤ 4 / h := by
      rw [div_eq_mul_inv]
      have h4 : f a * f b ≤ 4 := by nlinarith [hf_lo a, hf_hi a, hf_lo b, hf_hi b]
      have := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (le_of_lt hh))
      linarith
    have hnn : 0 ≤ f a * h⁻¹ * f b := mul_nonneg (mul_nonneg (hf_lo a) (inv_nonneg.mpr (le_of_lt hh))) (hf_lo b)
    nlinarith
  · have hA0 : leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) = 0 := by
      unfold leaveAdj; exact ite_eq_right_of_eq_false _ _ (eq_false hadj)
    rw [hA0, mul_zero, zero_add]
    by_cases hP : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    · have hP1 : linkMatOff hN1 P x a b = 1 := by simp [linkMatOff, linkMatEntry, hP]
      rw [hP1, sub_self, mul_zero, zero_mul]
    · have hP0 : linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b) = 0 := by
        unfold linkMatEntry; exact ite_eq_right_of_eq_false _ _ (eq_false hP)
      rw [hP0, mul_zero, mul_zero, zero_mul, mul_zero]

/-- Helper: if `(linkMatching N P x).Adj u v` in a partial STS `P`, then `stsLinkMate P x u = v`. -/
lemma stsLinkMate_eq_of_linkAdj {N : ℕ} {P : Finset (Finset (Fin N))} (hP : IsPartialSTS N P)
    {x u v : Fin N} (hadj : (linkMatching N P x).Adj u v) :
    stsLinkMate P x u = v := by
  unfold stsLinkMate
  have hex : ∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ P :=
    ⟨v, hadj.2.2.1, hadj.1.symm, hadj.2.2.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := hex.choose_spec
  exact linkMatching_unique_neighbor hP ⟨hspec.2.1.symm, hadj.2.1, hspec.1, hspec.2.2⟩ hadj

/-- Gap-2 two-step entry bound for `((Tx * Px) * Tx) z w`:
    - When `Px y z = 1` and `w = y` on `TypicalEvent h scale P`: `≤ (16 / h^2) * D_*`!
    - When `w = z`: `≤ (16 / h^2) * Y_{x, z}`! -/
lemma gap2_two_step_entry_bounds {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h scale : ℝ} (hh : 0 < h) (hT : TypicalEvent h scale P)
    {f : Fin (N - 1) → ℝ} (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2) :
    let hN1 : 1 ≤ N := by omega
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h f
    let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
    (∀ y z : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z) →
      (Tx * Px * Tx) z y ≤ (16 / h ^ 2) * Dstar) ∧
    (∀ z : Fin (N - 1),
      (Tx * Px * Tx) z z ≤ (16 / h ^ 2) *
        ((Finset.univ.filter (fun a : Fin N =>
          (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj (offRoot hN1 x z) (stsLinkMate P.1 x a))).card : ℝ)) := by
  intro hN1 Px Tx Dstar
  -- Helper: `(Tx * Px * Tx) z w ≤ (16 / h^2) * card {a ∈ S_x : Adj z a ∧ Adj (mate a) w}`!
  have hgen : ∀ z w : Fin (N - 1),
      (Tx * Px * Tx) z w ≤ (16 / h ^ 2) *
        ((Finset.univ.filter (fun a : Fin N =>
          (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj (offRoot hN1 x w) (stsLinkMate P.1 x a))).card : ℝ) := by
    intro z w
    have hrew : (Tx * Px * Tx) z w = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), Tx z a * Px a b * Tx b w := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hrew]
    -- Bound each `(a, b)` term by `(16 / h^2)` when `a ∈ S_x, Px a b = 1, Adj z a, Adj w b`, else `0`!
    let Good := Finset.univ.filter (fun a : Fin N =>
      (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
      (leaveGraph N P.1).Adj (offRoot hN1 x w) (stsLinkMate P.1 x a))
    have hper_a : ∀ a : Fin (N - 1),
        ∑ b : Fin (N - 1), Tx z a * Px a b * Tx b w ≤
          if offRoot hN1 x a ∈ Good then 16 / h ^ 2 else 0 := by
      intro a
      by_cases hex : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
      · obtain ⟨b, hab⟩ := hex
        have hsum1 : ∑ b' : Fin (N - 1), Tx z a * Px a b' * Tx b' w = Tx z a * Tx b w := by
          rw [Finset.sum_eq_single b]
          · simp [Px, linkMatOff, linkMatEntry, hab]
          · intro b' _ hb'
            have hno : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b') := fun h' =>
              hb' (offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 h' hab))
            have h0 : Px a b' = 0 := by simp [Px, linkMatOff, linkMatEntry, hno]
            rw [h0, mul_zero, zero_mul]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hsum1]
        have hmate : stsLinkMate P.1 x (offRoot hN1 x a) = offRoot hN1 x b :=
          stsLinkMate_eq_of_linkAdj P.2.1 hab
        have haS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x a) := fun h =>
          h.2 _ hab.2.2.2 ⟨by simp, by simp⟩
        have h1 := matT_entry_le_four_div_h hN1 P x hh hf_lo hf_hi z a
        have h2 := matT_entry_le_four_div_h hN1 P x hh hf_lo hf_hi b w
        have h1_nn := matT_nonneg hN1 P x (le_of_lt hh) hf_lo z a
        have h2_nn := matT_nonneg hN1 P x (le_of_lt hh) hf_lo b w
        by_cases hA : (leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x a) ∧
            (leaveGraph N P.1).Adj (offRoot hN1 x b) (offRoot hN1 x w)
        · have hmem : offRoot hN1 x a ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hA.1, offRoot_ne hN1 x a, haS, by rw [hmate]; exact hA.2.symm⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
          have hA1 : leaveAdj P (offRoot hN1 x z) (offRoot hN1 x a) = 1 := by
            unfold leaveAdj; exact ite_eq_left_of_eq_true _ _ (eq_true hA.1)
          have hA2 : leaveAdj P (offRoot hN1 x b) (offRoot hN1 x w) = 1 := by
            unfold leaveAdj; exact ite_eq_left_of_eq_true _ _ (eq_true hA.2)
          rw [hA1, mul_one] at h1; rw [hA2, mul_one] at h2
          calc Tx z a * Tx b w ≤ (4 / h) * (4 / h) := mul_le_mul h1 h2 h2_nn (by positivity)
            _ = 16 / h ^ 2 := by ring
        · have hprod0 : Tx z a * Tx b w = 0 := by
            by_cases h1a : (leaveGraph N P.1).Adj (offRoot hN1 x z) (offRoot hN1 x a)
            · have h2a : ¬(leaveGraph N P.1).Adj (offRoot hN1 x b) (offRoot hN1 x w) := fun h => hA ⟨h1a, h⟩
              have hA2 : leaveAdj P (offRoot hN1 x b) (offRoot hN1 x w) = 0 := by
                unfold leaveAdj; exact ite_eq_right_of_eq_false _ _ (eq_false h2a)
              rw [hA2, mul_zero] at h2
              have : Tx b w = 0 := le_antisymm h2 h2_nn
              rw [this, mul_zero]
            · have hA1 : leaveAdj P (offRoot hN1 x z) (offRoot hN1 x a) = 0 := by
                unfold leaveAdj; exact ite_eq_right_of_eq_false _ _ (eq_false h1a)
              rw [hA1, mul_zero] at h1
              have : Tx z a = 0 := le_antisymm h1 h1_nn
              rw [this, zero_mul]
          rw [hprod0]; split_ifs <;> positivity
      · have h0 : ∑ b : Fin (N - 1), Tx z a * Px a b * Tx b w = 0 := by
          apply Finset.sum_eq_zero; intro b _
          have hno : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b) := fun h => hex ⟨b, h⟩
          have hp0 : Px a b = 0 := by simp [Px, linkMatOff, linkMatEntry, hno]
          rw [hp0, mul_zero, zero_mul]
        rw [h0]; split_ifs <;> positivity
    calc ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), Tx z a * Px a b * Tx b w
        ≤ ∑ a : Fin (N - 1), (if offRoot hN1 x a ∈ Good then 16 / h ^ 2 else 0) :=
          Finset.sum_le_sum fun a _ => hper_a a
      _ = ∑ v ∈ Finset.univ.erase x, (if v ∈ Good then 16 / h ^ 2 else 0) :=
          sum_offRoot_eq_sum_erase hN1 x (fun v => if v ∈ Good then 16 / h ^ 2 else 0)
      _ ≤ ∑ v : Fin N, (if v ∈ Good then 16 / h ^ 2 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> positivity
      _ = (16 / h ^ 2) * (Good.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1; congr 1; congr 1; ext v; simp
  refine ⟨fun y z hyz => ?_, fun z => hgen z z⟩
  have hmate_y : stsLinkMate P.1 x (offRoot hN1 x y) = offRoot hN1 x z :=
    stsLinkMate_eq_of_linkAdj P.2.1 hyz
  have hyS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x y) := fun h =>
    h.2 _ hyz.2.2.2 ⟨by simp, by simp⟩
  have hloc := hT.2.2.2.2 x (offRoot hN1 x y) (offRoot_ne hN1 x y) hyS
  rw [hmate_y] at hloc
  exact (hgen z y).trans (mul_le_mul_of_nonneg_left hloc (by positivity))

/-- Helper bound on `‖c‖_∞` and `‖c‖₁` and `‖c‖₂²` on `TypicalEvent h scale P`! -/
lemma vecC_norms_on_typical {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h scale : ℝ} (hh : 1 ≤ h) (hT : TypicalEvent h scale P)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    {f : Fin (N - 1) → ℝ} (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1)
    {δ_W : ℝ} (_hδW : 0 ≤ δ_W)
    (hW_spec : matOpNorm (scaledW (by omega) P x h f - uniformProj (N - 1)) ≤ δ_W) :
    let hN1 : 1 ≤ N := by omega
    let c := vecC hN1 P x h f
    let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
    (∀ a, 0 ≤ c a) ∧
    vecL1Norm c ≤ 2 * h ∧
    vecInfNorm c ≤ (4 / h) * Dstar ∧
    vecL2Norm c ^ 2 ≤ (2 * h) ^ 2 / ((N - 1 : ℕ) : ℝ) + 2 * δ_W ^ 2 * h := by
  intro hN1 c Dstar
  have hh_pos : 0 < h := by linarith
  have hL_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let W := scaledW hN1 P x h f
  have hW_nn : ∀ a b, 0 ≤ W a b := scaledW_nonneg hN1 P x (le_of_lt hh_pos) hf_lo
  have hW_row : ∀ a, ∑ b : Fin (N - 1), W a b = 1 := scaledW_row_sum hN1 P x hf_eq
  have hW_sym : Wᵀ = W := scaledW_symm hN1 P x h f
  have hc_nn : ∀ a, 0 ≤ c a := fun a => mul_nonneg (by unfold indS; split_ifs <;> norm_num)
    (Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num))
  have hℓ_eq : ∑ b : Fin (N - 1), indU hN1 P x b = ((leaveGraph N P.1).degree x : ℝ) := by
    have h1 := sum_offRoot_eq_sum_erase hN1 x (fun y => if (leaveGraph N P.1).Adj x y then (1 : ℝ) else 0)
    change ∑ b : Fin (N - 1), (if (leaveGraph N P.1).Adj x (offRoot hN1 x b) then (1 : ℝ) else 0) = _
    rw [h1]
    have hadd := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin N)))
      (f := fun y => if (leaveGraph N P.1).Adj x y then (1 : ℝ) else 0) (Finset.mem_univ x)
    have hx0 : ¬(leaveGraph N P.1).Adj x x := SimpleGraph.irrefl (leaveGraph N P.1)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx0), add_zero] at hadd
    rw [hadd, ← leaveAdj_row_sum P x]; apply Finset.sum_congr rfl; intro y _; rfl
  have hℓ_le : ∑ b : Fin (N - 1), indU hN1 P x b ≤ 2 * h := by
    rw [hℓ_eq]; have := (le_abs_self _).trans (hT.1 x); linarith
  have hc_l1 : vecL1Norm c ≤ 2 * h := by
    unfold vecL1Norm
    calc ∑ a : Fin (N - 1), |c a|
        = ∑ a : Fin (N - 1), c a := Finset.sum_congr rfl fun a _ => abs_of_nonneg (hc_nn a)
      _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), W a b * indU hN1 P x b := Finset.sum_le_sum fun a _ => by
          dsimp only [c, vecC]
          have hS : indS hN1 P x a ≤ 1 := by unfold indS; split_ifs <;> norm_num
          have hnn : 0 ≤ ∑ b : Fin (N - 1), W a b * indU hN1 P x b :=
            Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num)
          nlinarith
      _ = ∑ b : Fin (N - 1), (∑ a : Fin (N - 1), W a b) * indU hN1 P x b := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
      _ = ∑ b : Fin (N - 1), indU hN1 P x b := Finset.sum_congr rfl fun b _ => by
          have hcol : ∑ a : Fin (N - 1), W a b = 1 := by
            simp_rw [show ∀ a, W a b = W b a from fun a => congrFun (congrFun hW_sym b) a]; exact hW_row b
          rw [hcol, one_mul]
      _ ≤ 2 * h := hℓ_le
  have hc_inf : vecInfNorm c ≤ (4 / h) * Dstar := by
    have hD_nn : 0 ≤ Dstar := by
      have hloc := hT.2.2.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      exact le_trans (Nat.cast_nonneg _) hloc
    refine vecInfNorm_le (by positivity) fun a => ?_
    rw [abs_of_nonneg (hc_nn a)]
    dsimp only [c, vecC]
    have hS : indS hN1 P x a ≤ 1 := by unfold indS; split_ifs <;> norm_num
    have hsum_le : ∑ b : Fin (N - 1), W a b * indU hN1 P x b ≤ (4 / h) * Dstar := by
      have hterm : ∀ b : Fin (N - 1), W a b * indU hN1 P x b ≤
          if (leaveGraph N P.1).Adj x (offRoot hN1 x b) ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b)
          then 4 / h else 0 := fun b => by
        by_cases hbU : (leaveGraph N P.1).Adj x (offRoot hN1 x b)
        · have hb1 : indU hN1 P x b = 1 := by unfold indU; exact ite_eq_left_of_eq_true _ _ (eq_true hbU)
          rw [hb1, mul_one]
          have hnoP : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b) := fun hP =>
            hbU.2 _ hP.2.2.2 ⟨by simp, by simp⟩
          by_cases habA : (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hbU, habA⟩)]
            simp only [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry,
              Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, habA, hnoP, ↓reduceIte, add_zero, mul_one]
            rw [div_eq_mul_inv]
            have h4 : f a * f b ≤ 4 := by nlinarith [hf_lo a, hf_hi a, hf_lo b, hf_hi b]
            have := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (le_of_lt hh_pos))
            linarith
          · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => habA h.2)]
            simp [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, habA, hnoP]
        · have hb0 : indU hN1 P x b = 0 := by unfold indU; exact ite_eq_right_of_eq_false _ _ (eq_false hbU)
          rw [hb0, mul_zero]; split_ifs <;> positivity
      calc ∑ b : Fin (N - 1), W a b * indU hN1 P x b
          ≤ ∑ b : Fin (N - 1), (if (leaveGraph N P.1).Adj x (offRoot hN1 x b) ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b) then 4 / h else 0) :=
            Finset.sum_le_sum fun b _ => hterm b
        _ = ∑ v ∈ Finset.univ.erase x, (if (leaveGraph N P.1).Adj x v ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x a) v then 4 / h else 0) :=
            sum_offRoot_eq_sum_erase hN1 x (fun v => if (leaveGraph N P.1).Adj x v ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x a) v then 4 / h else 0)
        _ ≤ ∑ v : Fin N, (if (leaveGraph N P.1).Adj x v ∧
              (leaveGraph N P.1).Adj (offRoot hN1 x a) v then 4 / h else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity
        _ = (4 / h) * ((Finset.univ.filter (fun v : Fin N =>
              (leaveGraph N P.1).Adj x v ∧ (leaveGraph N P.1).Adj (offRoot hN1 x a) v)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (4 / h) * Dstar := mul_le_mul_of_nonneg_left (hT.2.2.2.1 x (offRoot hN1 x a) (offRoot_ne hN1 x a).symm) (by positivity)
    have hnn : 0 ≤ ∑ b : Fin (N - 1), W a b * indU hN1 P x b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num)
    nlinarith
  -- `‖c‖₂² ≤ ‖W 1_U‖₂² = ‖(J/L) 1_U‖₂² + ‖(W - J/L) 1_U‖₂² ≤ ℓ²/L + δ_W² ℓ ≤ (2h)²/L + 2 δ_W² h`!
  have hc_l2 : vecL2Norm c ^ 2 ≤ (2 * h) ^ 2 / ((N - 1 : ℕ) : ℝ) + 2 * δ_W ^ 2 * h := by
    let uInd := indU hN1 P x
    let E := W - uniformProj (N - 1)
    have hWu : W.mulVec uInd = (uniformProj (N - 1)).mulVec uInd + E.mulVec uInd := by
      ext a; dsimp only [E]; rw [Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]; ring
    have horth : dotProduct ((uniformProj (N - 1)).mulVec uInd) (E.mulVec uInd) = 0 := by
      have hconst : ∀ a, ((uniformProj (N - 1)).mulVec uInd) a =
          (∑ b : Fin (N - 1), uInd b) / ((N - 1 : ℕ) : ℝ) := fun a => by
        simp only [Matrix.mulVec, dotProduct, uniformProj, Matrix.of_apply, ← Finset.mul_sum]; ring
      have hE_sum : ∑ a : Fin (N - 1), (E.mulVec uInd) a = 0 := by
        simp only [E, Matrix.sub_mulVec, Pi.sub_apply, Finset.sum_sub_distrib]
        have h1 : ∑ a : Fin (N - 1), (W.mulVec uInd) a = ∑ b : Fin (N - 1), uInd b := by
          change ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), W a b * uInd b = _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
          rw [← Finset.sum_mul]
          have hcol : ∑ a : Fin (N - 1), W a b = 1 := by
            simp_rw [show ∀ a, W a b = W b a from fun a => congrFun (congrFun hW_sym b) a]; exact hW_row b
          rw [hcol, one_mul]
        have h2 : ∑ a : Fin (N - 1), ((uniformProj (N - 1)).mulVec uInd) a = ∑ b : Fin (N - 1), uInd b := by
          change ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (uniformProj (N - 1)) a b * uInd b = _
          simp only [uniformProj, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hL_pos]
        linarith
      unfold dotProduct; simp_rw [hconst, ← Finset.mul_sum, hE_sum, mul_zero]
    have hc_le_Wu : ∀ a, c a ^ 2 ≤ (W.mulVec uInd a) ^ 2 := fun a => by
      dsimp only [c, vecC, W, uInd]
      have hmv : (W.mulVec uInd) a = ∑ b : Fin (N - 1), W a b * indU hN1 P x b := rfl
      rw [← hmv]
      unfold indS; split_ifs
      · simp; positivity
      · rw [one_mul]
    have hPi_sq : vecL2Norm ((uniformProj (N - 1)).mulVec uInd) ^ 2 =
        (∑ b : Fin (N - 1), uInd b) ^ 2 / ((N - 1 : ℕ) : ℝ) := by
      rw [vecL2Norm_sq]
      have hconst : ∀ a, ((uniformProj (N - 1)).mulVec uInd) a =
          (∑ b : Fin (N - 1), uInd b) / ((N - 1 : ℕ) : ℝ) := fun a => by
        simp only [Matrix.mulVec, dotProduct, uniformProj, Matrix.of_apply, ← Finset.mul_sum]; ring
      simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hL_pos]
    have hu_sq : vecL2Norm uInd ^ 2 = ∑ b : Fin (N - 1), uInd b := by
      rw [vecL2Norm_sq]; apply Finset.sum_congr rfl; intro b _; unfold uInd indU; split_ifs <;> norm_num
    have hE_sq : vecL2Norm (E.mulVec uInd) ^ 2 ≤ δ_W ^ 2 * ∑ b : Fin (N - 1), uInd b := by
      have h1 := (vecL2Norm_mulVec_le E uInd).trans (mul_le_mul_of_nonneg_right hW_spec (vecL2Norm_nonneg _))
      have h2 := pow_le_pow_left₀ (vecL2Norm_nonneg _) h1 2
      rw [mul_pow, hu_sq] at h2; exact h2
    have hpyth : vecL2Norm (W.mulVec uInd) ^ 2 =
        vecL2Norm ((uniformProj (N - 1)).mulVec uInd) ^ 2 + vecL2Norm (E.mulVec uInd) ^ 2 := by
      rw [hWu, vecL2Norm_sq, vecL2Norm_sq, vecL2Norm_sq]
      have h1 : ∑ a, ((uniformProj (N - 1)).mulVec uInd a + E.mulVec uInd a) ^ 2 =
          (∑ a, ((uniformProj (N - 1)).mulVec uInd a) ^ 2) +
          (∑ a, (E.mulVec uInd a) ^ 2) +
          2 * dotProduct ((uniformProj (N - 1)).mulVec uInd) (E.mulVec uInd) := by
        unfold dotProduct; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      simp_rw [Pi.add_apply]; rw [h1, horth, mul_zero, add_zero]
    have hℓ_nn : 0 ≤ ∑ b : Fin (N - 1), uInd b := Finset.sum_nonneg fun _ _ => by unfold uInd indU; split_ifs <;> norm_num
    calc vecL2Norm c ^ 2
        = ∑ a : Fin (N - 1), c a ^ 2 := vecL2Norm_sq c
      _ ≤ ∑ a : Fin (N - 1), (W.mulVec uInd a) ^ 2 := Finset.sum_le_sum fun a _ => hc_le_Wu a
      _ = vecL2Norm (W.mulVec uInd) ^ 2 := (vecL2Norm_sq _).symm
      _ = (∑ b : Fin (N - 1), uInd b) ^ 2 / ((N - 1 : ℕ) : ℝ) + vecL2Norm (E.mulVec uInd) ^ 2 := by
          rw [hpyth, hPi_sq]
      _ ≤ (2 * h) ^ 2 / ((N - 1 : ℕ) : ℝ) + δ_W ^ 2 * (2 * h) :=
          add_le_add
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hℓ_nn hℓ_le 2) (le_of_lt hL_pos))
            (hE_sq.trans (mul_le_mul_of_nonneg_left hℓ_le (sq_nonneg δ_W)))
      _ = (2 * h) ^ 2 / ((N - 1 : ℕ) : ℝ) + 2 * δ_W ^ 2 * h := by ring
  exact ⟨hc_nn, hc_l1, hc_inf, hc_l2⟩

/-- Helper: `Tx` and `Px` are symmetric with row sums `≤ 1`, so `Tx * Px` preserves `‖·‖₁`, `‖·‖_∞`, `‖·‖₂`! -/
lemma tx_px_pow_vec_norms {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) {f : Fin (N - 1) → ℝ}
    (hf_lo : ∀ a, 0 ≤ f a)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel hN1 P x h).mulVec f) a = 1)
    (k : ℕ) (v : Fin (N - 1) → ℝ) (hv_nn : ∀ a, 0 ≤ v a) :
    let Tx := matT hN1 P x h f
    let Px := linkMatOff hN1 P x
    (∀ a, 0 ≤ ((Tx * Px) ^ k).mulVec v a) ∧
    (∀ a, 0 ≤ (Px * (Tx * Px) ^ k).mulVec v a) ∧
    vecL1Norm (((Tx * Px) ^ k).mulVec v) ≤ vecL1Norm v ∧
    vecL1Norm ((Px * (Tx * Px) ^ k).mulVec v) ≤ vecL1Norm v ∧
    vecInfNorm (((Tx * Px) ^ k).mulVec v) ≤ vecInfNorm v ∧
    vecInfNorm ((Px * (Tx * Px) ^ k).mulVec v) ≤ vecInfNorm v ∧
    vecL2Norm (((Tx * Px) ^ k).mulVec v) ≤ vecL2Norm v ∧
    vecL2Norm ((Px * (Tx * Px) ^ k).mulVec v) ≤ vecL2Norm v := by
  intro Tx Px
  have hW_row : ∀ a, ∑ b : Fin (N - 1), scaledW hN1 P x h f a b = 1 := scaledW_row_sum hN1 P x hf_eq
  have hTx_nn : ∀ a b, 0 ≤ Tx a b := matT_nonneg hN1 P x (le_of_lt hh) hf_lo
  have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P x _ _
  have hTx_sym : Txᵀ = Tx := matT_symm hN1 P x h f
  have hPx_sym : Pxᵀ = Px := linkMatOff_symm hN1 P x
  have hTx_row : ∀ a, ∑ b : Fin (N - 1), Tx a b ≤ 1 := fun a => by
    rw [← hW_row a]; exact Finset.sum_le_sum fun b _ => matT_le_scaledW hN1 P x (le_of_lt hh) hf_lo a b
  have hPx_row : ∀ a, ∑ b : Fin (N - 1), Px a b ≤ 1 := fun a => by
    rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
  -- Any symmetric nonnegative matrix `M` with row sums `≤ 1` preserves `≥ 0`, `‖·‖₁`, `‖·‖_∞`, `‖·‖₂`!
  have hstep : ∀ (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ),
      Mᵀ = M → (∀ a b, 0 ≤ M a b) → (∀ a, ∑ b, M a b ≤ 1) →
      ∀ w : Fin (N - 1) → ℝ, (∀ a, 0 ≤ w a) →
      (∀ a, 0 ≤ M.mulVec w a) ∧
      vecL1Norm (M.mulVec w) ≤ vecL1Norm w ∧
      vecInfNorm (M.mulVec w) ≤ vecInfNorm w ∧
      vecL2Norm (M.mulVec w) ≤ vecL2Norm w := by
    intro M hMsym hMnn hMrow w hw_nn
    have hMw_nn : ∀ a, 0 ≤ M.mulVec w a := fun a => by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hMnn a b) (hw_nn b)
    have hM_inf : matInfNorm M ≤ 1 := matInfNorm_le (by norm_num) fun a => by
      have : ∑ b, |M a b| = ∑ b, M a b := Finset.sum_congr rfl fun b _ => abs_of_nonneg (hMnn a b)
      rw [this]; exact hMrow a
    have hM_op : matOpNorm M ≤ 1 := schur_test_symm_matOpNorm M hMsym (by norm_num) fun a => by
      have : ∑ b, |M a b| = ∑ b, M a b := Finset.sum_congr rfl fun b _ => abs_of_nonneg (hMnn a b)
      rw [this]; exact hMrow a
    have h1 : vecL1Norm (M.mulVec w) ≤ vecL1Norm w := by
      unfold vecL1Norm
      calc ∑ a, |M.mulVec w a|
          = ∑ a, ∑ b, M a b * w b := Finset.sum_congr rfl fun a _ => abs_of_nonneg (hMw_nn a)
        _ = ∑ b, (∑ a, M a b) * w b := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
        _ ≤ ∑ b, 1 * w b := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (by
            have hcol : ∑ a, M a b = ∑ a, M b a := Finset.sum_congr rfl fun a _ => congrFun (congrFun hMsym b) a
            rw [hcol]; exact hMrow b) (hw_nn b)
        _ = ∑ b, |w b| := Finset.sum_congr rfl fun b _ => by rw [one_mul, abs_of_nonneg (hw_nn b)]
    have h2 : vecInfNorm (M.mulVec w) ≤ vecInfNorm w :=
      (vecInfNorm_mulVec_le M w).trans ((mul_le_mul_of_nonneg_right hM_inf (vecInfNorm_nonneg w)).trans_eq (one_mul _))
    have h3 : vecL2Norm (M.mulVec w) ≤ vecL2Norm w :=
      (vecL2Norm_mulVec_le M w).trans ((mul_le_mul_of_nonneg_right hM_op (vecL2Norm_nonneg w)).trans_eq (one_mul _))
    exact ⟨hMw_nn, h1, h2, h3⟩
  have hind : ∀ m : ℕ,
      (∀ a, 0 ≤ ((Tx * Px) ^ m).mulVec v a) ∧
      vecL1Norm (((Tx * Px) ^ m).mulVec v) ≤ vecL1Norm v ∧
      vecInfNorm (((Tx * Px) ^ m).mulVec v) ≤ vecInfNorm v ∧
      vecL2Norm (((Tx * Px) ^ m).mulVec v) ≤ vecL2Norm v := by
    intro m; induction m with
    | zero => simp [hv_nn]
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have s1 := hstep Px hPx_sym hPx_nn hPx_row _ ih.1
      have s2 := hstep Tx hTx_sym hTx_nn hTx_row _ s1.1
      exact ⟨s2.1, s2.2.1.trans (s1.2.1.trans ih.2.1),
        s2.2.2.1.trans (s1.2.2.1.trans ih.2.2.1), s2.2.2.2.trans (s1.2.2.2.trans ih.2.2.2)⟩
  have s_k := hind k
  have s_P := hstep Px hPx_sym hPx_nn hPx_row _ s_k.1
  rw [← Matrix.mulVec_mulVec]
  exact ⟨s_k.1, s_P.1, s_k.2.1, s_P.2.1.trans s_k.2.1, s_k.2.2.1, s_P.2.2.1.trans s_k.2.2.1,
    s_k.2.2.2, s_P.2.2.2.trans s_k.2.2.2⟩

/-- **Proposition A.18(ii) (`prop:app-simplicity`, Forward Repeated-Pair Root-Averaged Bound):**
    For any `P` satisfying `TypicalEvent h scale P` and any `j ≥ 6` with `δ_W ≤ 1/2` and
    `δ_W ^ (j / 5) ≤ 1 / L` (where `L = N - 1`), the root-averaged forward repeated-pair loss
    `N⁻¹ ∑_x (walkSumFwd - equalEndWalkMass - simpleFwdWeightSum)` is bounded deterministically by
    `O((h^2 / L) * (j^2 / L + j^2 / h^2 + j * δ_W^3 + j * D_* / h^2))`! -/
theorem prop_A18_fwd_rep_root_avg {N i j : ℕ} (hN : 10 ≤ N) (hj : 6 ≤ j)
    (P : PackingLevel N i) {h scale : ℝ} (hh : 1 ≤ h)
    (hT : TypicalEvent h scale P)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (f_of : Fin N → Fin (N - 1) → ℝ)
    (hf_lo : ∀ x a, 0 ≤ f_of x a) (hf_hi : ∀ x a, f_of x a ≤ 2)
    (hf_eq : ∀ x a, f_of x a * ((ambientKernel (by omega) P x h).mulVec (f_of x)) a = 1)
    {δ_W : ℝ} (hδW : 0 ≤ δ_W) (hδW_half : δ_W ≤ 1 / 2)
    (hW_spec : ∀ x, matOpNorm (scaledW (by omega) P x h (f_of x) - uniformProj (N - 1)) ≤ δ_W)
    (hδ_mix : δ_W ^ (j / 5) ≤ 1 / ((N - 1 : ℕ) : ℝ)) :
    let hN1 : 1 ≤ N := by omega
    let L : ℝ := ((N - 1 : ℕ) : ℝ)
    let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
    (N : ℝ)⁻¹ * ∑ x : Fin N,
      (walkSumFwd hN1 P x h (f_of x) j - equalEndWalkMass hN1 P x h (f_of x) j -
        simpleFwdWeightSum (j := j) hN1 P x h (f_of x)) ≤
      (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
        32 * (j : ℝ) * δ_W ^ 3 + 1200 * (j : ℝ) * Dstar / h ^ 2) := by
  intro hN1 L Dstar
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by linarith
  have hD_nn : 0 ≤ Dstar := by
    have hloc := hT.2.2.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    exact le_trans (Nat.cast_nonneg _) hloc
  -- Helper: `δ_W^k` decreases with `k` since `0 ≤ δ_W ≤ 1/2`.
  have hδ_anti : ∀ a b : ℕ, a ≤ b → δ_W ^ b ≤ δ_W ^ a := fun a b hab =>
    pow_le_pow_of_le_one hδW (by linarith) hab
  -- For every root `x`, apply `fwd_simple_sandwich` and bound the 3 regimes of `(t₁, t₂)`:
  -- Case A (`t₂ - t₁ ≥ j / 3`): `≤ (16 / L) * (4 h^2 / L + 2 δ_W^2 h)` per pair `(t₁, t₂)`.
  -- Case B (`3 ≤ t₂ - t₁ < j / 3`): `≤ 16 (h^2 / L) * (1/L + δ_W^(t₂-t₁))` per pair `(t₁, t₂)`.
  -- Case C (`t₂ - t₁ = 2`): `≤ (128 D_* / L) + (256 D_* / (L h^2)) * ∑_{z ∈ S_x} Y_{x, z}` per `t₁`!
  let Yx : Fin N → ℝ := fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin N => r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r),
      ((Finset.univ.filter (fun a : Fin N =>
        (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
        (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a))).card : ℝ)
  have hYx_nn : ∀ x, 0 ≤ Yx x := fun x => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hYx_avg : (N : ℝ)⁻¹ * ∑ x : Fin N, Yx x ≤ 4 * h ^ 2 := by
    have hdet := prop_A18_gap2_root_avg_deterministic P
    have hdeg_le : ∀ r : Fin N, ((leaveGraph N P.1).degree r : ℝ) ≤ 2 * h := fun r => by
      have := (le_abs_self _).trans (hT.1 r); linarith
    have hcast : ∑ x : Fin N, Yx x ≤ ∑ r : Fin N, ((leaveGraph N P.1).degree r : ℝ) ^ 2 := by
      simp_rw [← Finset.sum_filter] at hdet
      have h1 : ((∑ x : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r),
          (Finset.univ.filter (fun a : Fin N =>
            (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
            (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a))).card : ℕ) : ℝ) ≤
          ((∑ r : Fin N, (leaveGraph N P.1).degree r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdet
      simpa [Yx] using h1
    have hsq : ∑ r : Fin N, ((leaveGraph N P.1).degree r : ℝ) ^ 2 ≤ (N : ℝ) * (4 * h ^ 2) := by
      calc ∑ r : Fin N, ((leaveGraph N P.1).degree r : ℝ) ^ 2
          ≤ ∑ _r : Fin N, (2 * h) ^ 2 := Finset.sum_le_sum fun r _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg_le r) 2
        _ = (N : ℝ) * (4 * h ^ 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, Yx x
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (4 * h ^ 2)) := mul_le_mul_of_nonneg_left (hcast.trans hsq) (by positivity)
      _ = 4 * h ^ 2 := by field_simp [ne_of_gt hN_pos]
  -- Pointwise bound for a fixed root `x`:
  have hper_x : ∀ x : Fin N,
      walkSumFwd hN1 P x h (f_of x) j - equalEndWalkMass hN1 P x h (f_of x) j -
        simpleFwdWeightSum (j := j) hN1 P x h (f_of x) ≤
      (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
        32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
      (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x := by
    intro x
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h (f_of x)
    let c := vecC hN1 P x h (f_of x)
    have hsand0 := (fwd_simple_sandwich (by omega : 2 ≤ N) (by omega : 1 ≤ j) P x hh_pos (f_of x) (hf_lo x)).2
    have hsand : walkSumFwd hN1 P x h (f_of x) j - equalEndWalkMass hN1 P x h (f_of x) j -
        simpleFwdWeightSum (j := j) hN1 P x h (f_of x) ≤
        ∑ t₁ : Fin j, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1),
          ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
            (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
            (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) y +
             ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) z) := by
      linarith [hsand0]
    have ⟨hc_nn, hc_l1, hc_inf, hc_l2⟩ :=
      vecC_norms_on_typical (by omega : 2 ≤ N) P x hh hT hdeg_small (hf_lo x) (hf_hi x) (hf_eq x) hδW (hW_spec x)
    have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P x _ _
    have hPx_row : ∀ a, ∑ b, Px a b ≤ 1 := fun a => by rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
    have hPx_sym : Pxᵀ = Px := linkMatOff_symm hN1 P x
    -- Mixing sup-norm bound for long external stretches (`k ≥ j / 5`):
    have hlong_inf : ∀ k : ℕ, j / 5 ≤ k →
        (∀ y, (((Tx * Px) ^ k).mulVec c) y ≤ 4 * h / L) ∧
        (∀ y, ((Px * (Tx * Px) ^ k).mulVec c) y ≤ 4 * h / L) := by
      intro k hk
      have h1 : ∀ y, (((Tx * Px) ^ k).mulVec c) y ≤ 4 * h / L := fun y => by
        unfold Matrix.mulVec dotProduct
        calc ∑ e : Fin (N - 1), ((Tx * Px) ^ k) y e * c e
            ≤ ∑ e : Fin (N - 1), (2 / L) * c e := Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_right
                ((tx_px_pow_entry_le (by omega : 2 ≤ N) P x hh_pos (hf_lo x) (hf_eq x) hδW (hW_spec x) k y e).trans
                  (by have hm : δ_W ^ (j / 5) ≤ 1 / L := hδ_mix
                      have ha := hδ_anti (j / 5) k hk
                      have h12 : 1 / L + 1 / L = 2 / L := by ring
                      change 1 / L + δ_W ^ k ≤ 2 / L; linarith))
                (hc_nn e)
          _ = (2 / L) * ∑ e : Fin (N - 1), |c e| := by
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun e _ => (abs_of_nonneg (hc_nn e)).symm
          _ ≤ (2 / L) * (2 * h) := mul_le_mul_of_nonneg_left hc_l1 (by positivity)
          _ = 4 * h / L := by ring
      have h2 : ∀ y, ((Px * (Tx * Px) ^ k).mulVec c) y ≤ 4 * h / L := fun y => by
        rw [← Matrix.mulVec_mulVec]; unfold Matrix.mulVec dotProduct
        calc ∑ e : Fin (N - 1), Px y e * (((Tx * Px) ^ k).mulVec c) e
            ≤ ∑ e : Fin (N - 1), Px y e * (4 * h / L) := Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (h1 e) (hPx_nn y e)
          _ = (∑ e : Fin (N - 1), Px y e) * (4 * h / L) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (4 * h / L) := mul_le_mul_of_nonneg_right (hPx_row y) (by positivity)
          _ = 4 * h / L := one_mul _
      exact ⟨h1, h2⟩
    -- Helper: bilinear bound `∑ y z, u y * Px y z * (v y + v z) ≤ 2 * ‖u‖₂ * ‖v‖₂`!
    have hbilin_l2 : ∀ (u v : Fin (N - 1) → ℝ), (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * (v y + v z) ≤
          2 * vecL2Norm u * vecL2Norm v := by
      intro u v hu hv
      have h1 : ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * v y ≤ vecL2Norm u * vecL2Norm v := by
        calc ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * v y
            = ∑ y : Fin (N - 1), (∑ z : Fin (N - 1), Px y z) * (u y * v y) := Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
          _ ≤ ∑ y : Fin (N - 1), 1 * (u y * v y) := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (hPx_row y) (mul_nonneg (hu y) (hv y))
          _ = dotProduct u v := by unfold dotProduct; apply Finset.sum_congr rfl; intro y _; ring
          _ ≤ vecL2Norm u * vecL2Norm v := (le_abs_self _).trans (abs_dotProduct_le_vecL2Norm u v)
      have h2 : ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * v z ≤ vecL2Norm u * vecL2Norm v := by
        have hrew : ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * v z = dotProduct u (Px.mulVec v) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _; ring
        rw [hrew]
        have hPv := (tx_px_pow_vec_norms hN1 P x hh_pos (hf_lo x) (hf_eq x) 0 v hv).2.2.2.2.2.2.2
        simp only [pow_zero, Matrix.mul_one] at hPv
        exact ((le_abs_self _).trans (abs_dotProduct_le_vecL2Norm u (Px.mulVec v))).trans
          (mul_le_mul_of_nonneg_left hPv (vecL2Norm_nonneg u))
      have hsplit : ∑ y, ∑ z, u y * Px y z * (v y + v z) =
          (∑ y, ∑ z, u y * Px y z * v y) + (∑ y, ∑ z, u y * Px y z * v z) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; ring
      linarith
    -- Helper: bilinear bound `∑ y z, u y * Px y z * (v y + v z) ≤ 2 * (min(‖u‖_∞ ‖v‖₁, ‖v‖_∞ ‖u‖₁))`!
    have hbilin_l1_inf : ∀ (u v : Fin (N - 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
        ((∀ a, u a ≤ B) ∧ vecL1Norm v ≤ 2 * h ∨ (∀ a, v a ≤ B) ∧ vecL1Norm u ≤ 2 * h) →
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), u y * Px y z * (v y + v z) ≤ 4 * h * B := by
      intro u v B hB hu hv hcase
      have hPx_col : ∀ z, ∑ y, Px y z ≤ 1 := fun z => by
        have : ∑ y, Px y z = ∑ y, Px z y := Finset.sum_congr rfl fun y _ => congrFun (congrFun hPx_sym z) y
        rw [this]; exact hPx_row z
      rcases hcase with ⟨huB, hv1⟩ | ⟨hvB, hu1⟩
      · have h1 : ∑ y, ∑ z, u y * Px y z * v y ≤ B * (2 * h) := by
          calc ∑ y, ∑ z, u y * Px y z * v y
              = ∑ y, (∑ z, Px y z) * (u y * v y) := Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
            _ ≤ ∑ y, 1 * (B * v y) := Finset.sum_le_sum fun y _ =>
                mul_le_mul (hPx_row y) (mul_le_mul_of_nonneg_right (huB y) (hv y)) (mul_nonneg (hu y) (hv y)) (by norm_num)
            _ = B * ∑ y, |v y| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [one_mul, abs_of_nonneg (hv y)]
            _ ≤ B * (2 * h) := mul_le_mul_of_nonneg_left hv1 hB
        have h2 : ∑ y, ∑ z, u y * Px y z * v z ≤ B * (2 * h) := by
          calc ∑ y, ∑ z, u y * Px y z * v z
              ≤ ∑ y, ∑ z, B * Px y z * v z := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (huB y) (hPx_nn y z)) (hv z)
            _ = ∑ z, (∑ y, Px y z) * (B * v z) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
            _ ≤ ∑ z, 1 * (B * v z) := Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right (hPx_col z) (mul_nonneg hB (hv z))
            _ = B * ∑ z, |v z| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [one_mul, abs_of_nonneg (hv z)]
            _ ≤ B * (2 * h) := mul_le_mul_of_nonneg_left hv1 hB
        have hsplit : ∑ y, ∑ z, u y * Px y z * (v y + v z) =
            (∑ y, ∑ z, u y * Px y z * v y) + (∑ y, ∑ z, u y * Px y z * v z) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; ring
        linarith
      · have h1 : ∑ y, ∑ z, u y * Px y z * v y ≤ B * (2 * h) := by
          calc ∑ y, ∑ z, u y * Px y z * v y
              = ∑ y, (∑ z, Px y z) * (u y * v y) := Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
            _ ≤ ∑ y, 1 * (u y * B) := Finset.sum_le_sum fun y _ =>
                mul_le_mul (hPx_row y) (mul_le_mul_of_nonneg_left (hvB y) (hu y)) (mul_nonneg (hu y) (hv y)) (by norm_num)
            _ = B * ∑ y, |u y| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [one_mul, abs_of_nonneg (hu y)]; ring
            _ ≤ B * (2 * h) := mul_le_mul_of_nonneg_left hu1 hB
        have h2 : ∑ y, ∑ z, u y * Px y z * v z ≤ B * (2 * h) := by
          calc ∑ y, ∑ z, u y * Px y z * v z
              ≤ ∑ y, ∑ z, u y * Px y z * B := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (hvB z) (mul_nonneg (hu y) (hPx_nn y z))
            _ = ∑ y, (∑ z, Px y z) * (u y * B) := Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
            _ ≤ ∑ y, 1 * (u y * B) := Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (hPx_row y) (mul_nonneg (hu y) hB)
            _ = B * ∑ y, |u y| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [one_mul, abs_of_nonneg (hu y)]; ring
            _ ≤ B * (2 * h) := mul_le_mul_of_nonneg_left hu1 hB
        have hsplit : ∑ y, ∑ z, u y * Px y z * (v y + v z) =
            (∑ y, ∑ z, u y * Px y z * v y) + (∑ y, ∑ z, u y * Px y z * v z) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; ring
        linarith
    -- Now bound each `(t₁, t₂)` term (`t₁ + 2 ≤ t₂`) by its case!
    have hpair_bound : ∀ (t₁ t₂ : Fin j), t₁.1 + 2 ≤ t₂.1 →
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
          (((Tx * Px) ^ t₁.1).mulVec c) y * Px y z *
          (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) y +
           ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z * ((Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c) z) ≤
        if t₂.1 - t₁.1 = 2 then
          128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x
        else if t₂.1 - t₁.1 < j / 3 then
          16 * (h ^ 2 / L) * (1 / L + δ_W ^ (t₂.1 - t₁.1))
        else
          (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h) := by
      intro t₁ t₂ hgap
      set g := t₂.1 - t₁.1
      let vL := ((Tx * Px) ^ t₁.1).mulVec c
      let vR := (Px * (Tx * Px) ^ (j - 1 - t₂.1)).mulVec c
      have hnL := tx_px_pow_vec_norms hN1 P x hh_pos (hf_lo x) (hf_eq x) t₁.1 c hc_nn
      have hnR := tx_px_pow_vec_norms hN1 P x hh_pos (hf_lo x) (hf_eq x) (j - 1 - t₂.1) c hc_nn
      have hvL_nn : ∀ a, 0 ≤ vL a := hnL.1
      have hvR_nn : ∀ a, 0 ≤ vR a := hnR.2.1
      have hM_nn : ∀ z w, 0 ≤ ((Tx * Px) ^ (g - 1) * Tx) z w := fun z w => by
        rw [Matrix.mul_apply]
        have hTP_nn : ∀ k a b, 0 ≤ ((Tx * Px) ^ k) a b := by
          intro k; induction k with
          | zero => intro a b; by_cases h : a = b <;> simp [h]
          | succ k ih =>
            intro a b; rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_nonneg fun e _ => mul_nonneg (ih a e)
              (by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun d _ => mul_nonneg (matT_nonneg hN1 P x (le_of_lt hh_pos) (hf_lo x) e d) (hPx_nn d b))
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hTP_nn _ z e) (matT_nonneg hN1 P x (le_of_lt hh_pos) (hf_lo x) e w)
      by_cases hg2 : g = 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg2)]
        have hlong : j / 5 ≤ t₁.1 ∨ j / 5 ≤ j - 1 - t₂.1 := by have := t₂.isLt; omega
        have hboth_inf : ∀ y z, vL y * vR z ≤ (4 * h / L) * ((4 / h) * Dstar) := fun y z => by
          rcases hlong with hL1 | hR1
          · exact mul_le_mul ((hlong_inf t₁.1 hL1).1 y)
              (((le_abs_self _).trans (abs_le_vecInfNorm vR z)).trans (hnR.2.2.2.2.2.1.trans hc_inf))
              (hvR_nn z) (by positivity)
          · rw [mul_comm]
            exact mul_le_mul ((hlong_inf _ hR1).2 z)
              (((le_abs_self _).trans (abs_le_vecInfNorm vL y)).trans (hnL.2.2.2.2.1.trans hc_inf))
              (hvL_nn y) (by positivity)
        have h1_inf : (∀ a, vL a ≤ 4 * h / L) ∧ vecL1Norm vR ≤ 2 * h ∨
            (∀ a, vR a ≤ 4 * h / L) ∧ vecL1Norm vL ≤ 2 * h := by
          rcases hlong with hL1 | hR1
          · exact Or.inl ⟨(hlong_inf t₁.1 hL1).1, hnR.2.2.2.1.trans hc_l1⟩
          · exact Or.inr ⟨(hlong_inf _ hR1).2, hnL.2.2.1.trans hc_l1⟩
        have hpow1 : (Tx * Px) ^ (g - 1) * Tx = Tx * Px * Tx := by
          rw [show g - 1 = 1 by omega, pow_one]
        have ⟨hgap_y, hgap_z⟩ := gap2_two_step_entry_bounds (by omega : 2 ≤ N) P x hh_pos hT (hf_lo x) (hf_hi x)
        -- Directly bound `∑ y z, vL y * Px y z * vR y ≤ 2 * h * (4 * h / L) = 8 h^2 / L`, giving `16 * 8 = 128`!
        have hpart_y_tight : ∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z y * vR y) ≤ 128 * Dstar / L := by
          rw [hpow1]
          have hvy_sum : ∑ y, ∑ z, vL y * Px y z * vR y ≤ 8 * h ^ 2 / L := by
            have hstep1 : ∑ y, ∑ z, vL y * Px y z * vR y ≤ ∑ y, vL y * vR y := by
              apply Finset.sum_le_sum; intro y _
              calc ∑ z, vL y * Px y z * vR y = (∑ z, Px y z) * (vL y * vR y) := by
                    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
                _ ≤ 1 * (vL y * vR y) := mul_le_mul_of_nonneg_right (hPx_row y) (mul_nonneg (hvL_nn y) (hvR_nn y))
                _ = vL y * vR y := one_mul _
            refine hstep1.trans ?_
            rcases h1_inf with ⟨hL4, hR1⟩ | ⟨hR4, hL1⟩
            · calc ∑ y, vL y * vR y ≤ ∑ y, (4 * h / L) * |vR y| := Finset.sum_le_sum fun y _ => by
                    rw [abs_of_nonneg (hvR_nn y)]; exact mul_le_mul_of_nonneg_right (hL4 y) (hvR_nn y)
                _ = (4 * h / L) * vecL1Norm vR := (Finset.mul_sum _ _ _).symm
                _ ≤ (4 * h / L) * (2 * h) := mul_le_mul_of_nonneg_left hR1 (by positivity)
                _ = 8 * h ^ 2 / L := by ring
            · calc ∑ y, vL y * vR y ≤ ∑ y, |vL y| * (4 * h / L) := Finset.sum_le_sum fun y _ => by
                    rw [abs_of_nonneg (hvL_nn y)]; exact mul_le_mul_of_nonneg_left (hR4 y) (hvL_nn y)
                _ = vecL1Norm vL * (4 * h / L) := (Finset.sum_mul _ _ _).symm
                _ ≤ (2 * h) * (4 * h / L) := mul_le_mul_of_nonneg_right hL1 (by positivity)
                _ = 8 * h ^ 2 / L := by ring
          calc ∑ y, ∑ z, vL y * Px y z * ((Tx * Px * Tx) z y * vR y)
              ≤ ∑ y, ∑ z, ((16 / h ^ 2) * Dstar) * (vL y * Px y z * vR y) := by
                apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro z _
                by_cases hyz : (linkMatching N P.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z)
                · have h1 := mul_le_mul_of_nonneg_right (hgap_y y z hyz) (hvR_nn y)
                  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hvL_nn y) (hPx_nn y z))
                  linarith
                · have hp0 : Px y z = 0 := by simp [Px, linkMatOff, linkMatEntry, hyz]
                  rw [hp0]; simp
            _ = ((16 / h ^ 2) * Dstar) * ∑ y, ∑ z, vL y * Px y z * vR y := by simp_rw [← Finset.mul_sum]
            _ ≤ ((16 / h ^ 2) * Dstar) * (8 * h ^ 2 / L) := mul_le_mul_of_nonneg_left hvy_sum (by positivity)
            _ = 128 * Dstar / L := by field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
        have hpart_z : ∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z z * vR z) ≤
            (256 * Dstar / (L * h ^ 2)) * Yx x := by
          rw [hpow1]
          have hcoef_eq : (4 * h / L) * ((4 / h) * Dstar) * (16 / h ^ 2) = 256 * Dstar / (L * h ^ 2) := by
            field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
          have hYx_eq : ∑ z : Fin (N - 1),
              (if ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z) then
                ((Finset.univ.filter (fun a : Fin N =>
                  (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
                  (leaveGraph N P.1).Adj (offRoot hN1 x z) (stsLinkMate P.1 x a))).card : ℝ) else 0) = Yx x := by
            rw [sum_offRoot_eq_sum_erase hN1 x (fun r => if ¬(leaveGraph N P.1).Adj x r then
              ((Finset.univ.filter (fun a : Fin N =>
                (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
                (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a))).card : ℝ) else 0)]
            dsimp only [Yx]
            rw [Finset.sum_filter]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro r hr
            have hrx : r ≠ x := (Finset.mem_erase.mp hr).1
            simp only [hrx, not_false_eq_true, true_and]
          calc ∑ y, ∑ z, vL y * Px y z * ((Tx * Px * Tx) z z * vR z)
              = ∑ z, ∑ y, Px y z * (vL y * vR z) * (Tx * Px * Tx) z z := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring
            _ ≤ ∑ z, (if ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z) then
                  ((4 * h / L) * ((4 / h) * Dstar)) * ((16 / h ^ 2) *
                    ((Finset.univ.filter (fun a : Fin N =>
                      (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
                      (leaveGraph N P.1).Adj (offRoot hN1 x z) (stsLinkMate P.1 x a))).card : ℝ)) else 0) := by
                apply Finset.sum_le_sum; intro z _
                by_cases hzS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hzS)]
                  have h1 : ∑ y, Px y z * (vL y * vR z) ≤ (4 * h / L) * ((4 / h) * Dstar) := by
                    calc ∑ y, Px y z * (vL y * vR z)
                        ≤ ∑ y, Px y z * ((4 * h / L) * ((4 / h) * Dstar)) := Finset.sum_le_sum fun y _ =>
                          mul_le_mul_of_nonneg_left (hboth_inf y z) (hPx_nn y z)
                      _ = (∑ y, Px z y) * ((4 * h / L) * ((4 / h) * Dstar)) := by
                          rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun y _ => congrFun (congrFun hPx_sym z) y
                      _ ≤ 1 * ((4 * h / L) * ((4 / h) * Dstar)) := mul_le_mul_of_nonneg_right (hPx_row z) (by positivity)
                      _ = (4 * h / L) * ((4 / h) * Dstar) := one_mul _
                  rw [← Finset.sum_mul]
                  exact mul_le_mul h1 (hgap_z z) (by rw [← hpow1]; exact hM_nn z z) (by positivity)
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hzS)]
                  have h0 : ∑ y, Px y z * (vL y * vR z) * (Tx * Px * Tx) z z = 0 := by
                    apply Finset.sum_eq_zero; intro y _
                    have hno : ¬(linkMatching N P.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z) := fun hP => by
                      push Not at hzS; exact hzS.2 _ hP.2.2.2 ⟨by simp, by simp⟩
                    have hp0 : Px y z = 0 := by simp [Px, linkMatOff, linkMatEntry, hno]
                    rw [hp0, zero_mul, zero_mul]
                  rw [h0]
            _ = (256 * Dstar / (L * h ^ 2)) * ∑ z, (if ¬(leaveGraph N P.1).Adj x (offRoot hN1 x z) then
                  ((Finset.univ.filter (fun a : Fin N =>
                    (leaveGraph N P.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
                    (leaveGraph N P.1).Adj (offRoot hN1 x z) (stsLinkMate P.1 x a))).card : ℝ) else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
                by_cases hzS : (leaveGraph N P.1).Adj x (offRoot hN1 x z)
                · simp only [hzS, not_true_eq_false, ↓reduceIte, mul_zero]
                · simp only [hzS, not_false_eq_true, ↓reduceIte]; rw [← hcoef_eq]; ring
            _ = (256 * Dstar / (L * h ^ 2)) * Yx x := by rw [hYx_eq]
        have hsplit : ∑ y, ∑ z, vL y * Px y z *
            (((Tx * Px) ^ (g - 1) * Tx) z y * vR y + ((Tx * Px) ^ (g - 1) * Tx) z z * vR z) =
            (∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z y * vR y)) +
            (∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z z * vR z)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; ring
        linarith [hsplit, hpart_y_tight, hpart_z]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg2)]
        have hmix_g : ∀ z w, ((Tx * Px) ^ (g - 1) * Tx) z w ≤ 1 / L + δ_W ^ g := fun z w => by
          have h1 := tx_px_pow_tx_entry_le (by omega : 2 ≤ N) P x hh_pos (hf_lo x) (hf_eq x) hδW (hW_spec x) (g - 1) z w
          rwa [show g - 1 + 1 = g by omega] at h1
        by_cases hglt : g < j / 3
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hglt)]
          have hlong : j / 5 ≤ t₁.1 ∨ j / 5 ≤ j - 1 - t₂.1 := by have := t₂.isLt; omega
          have h1_inf : (∀ a, vL a ≤ 4 * h / L) ∧ vecL1Norm vR ≤ 2 * h ∨
              (∀ a, vR a ≤ 4 * h / L) ∧ vecL1Norm vL ≤ 2 * h := by
            rcases hlong with hL1 | hR1
            · exact Or.inl ⟨(hlong_inf t₁.1 hL1).1, hnR.2.2.2.1.trans hc_l1⟩
            · exact Or.inr ⟨(hlong_inf _ hR1).2, hnL.2.2.1.trans hc_l1⟩
          calc ∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z y * vR y + ((Tx * Px) ^ (g - 1) * Tx) z z * vR z)
              ≤ (1 / L + δ_W ^ g) * ∑ y, ∑ z, vL y * Px y z * (vR y + vR z) := by
                rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y _
                rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
                have h1 := mul_le_mul_of_nonneg_right (hmix_g z y) (hvR_nn y)
                have h2 := mul_le_mul_of_nonneg_right (hmix_g z z) (hvR_nn z)
                have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg (hvL_nn y) (hPx_nn y z))
                linarith
            _ ≤ (1 / L + δ_W ^ g) * (4 * h * (4 * h / L)) :=
                mul_le_mul_of_nonneg_left (hbilin_l1_inf vL vR (4 * h / L) (by positivity) hvL_nn hvR_nn h1_inf) (by positivity)
            _ = 16 * (h ^ 2 / L) * (1 / L + δ_W ^ g) := by ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hglt)]
          have hge : j / 5 ≤ g := by omega
          have hmix2 : ∀ z w, ((Tx * Px) ^ (g - 1) * Tx) z w ≤ 2 / L := fun z w =>
            (hmix_g z w).trans (by
              have hm : δ_W ^ (j / 5) ≤ 1 / L := hδ_mix
              have ha := hδ_anti (j / 5) g hge
              have h12 : 1 / L + 1 / L = 2 / L := by ring
              linarith)
          calc ∑ y, ∑ z, vL y * Px y z * (((Tx * Px) ^ (g - 1) * Tx) z y * vR y + ((Tx * Px) ^ (g - 1) * Tx) z z * vR z)
              ≤ (2 / L) * ∑ y, ∑ z, vL y * Px y z * (vR y + vR z) := by
                rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y _
                rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
                have h1 := mul_le_mul_of_nonneg_right (hmix2 z y) (hvR_nn y)
                have h2 := mul_le_mul_of_nonneg_right (hmix2 z z) (hvR_nn z)
                have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg (hvL_nn y) (hPx_nn y z))
                linarith
            _ ≤ (2 / L) * (2 * vecL2Norm vL * vecL2Norm vR) :=
                mul_le_mul_of_nonneg_left (hbilin_l2 vL vR hvL_nn hvR_nn) (by positivity)
            _ ≤ (2 / L) * (2 * vecL2Norm c * vecL2Norm c) :=
                mul_le_mul_of_nonneg_left
                  (by have h1 := mul_le_mul hnL.2.2.2.2.2.2.1 hnR.2.2.2.2.2.2.2 (vecL2Norm_nonneg _) (vecL2Norm_nonneg _); linarith)
                  (by positivity)
            _ = (4 / L) * vecL2Norm c ^ 2 := by ring
            _ ≤ (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h) := mul_le_mul_of_nonneg_left hc_l2 (by positivity)
    -- Sum `hpair_bound` over `t₁ : Fin j` and `t₂` with `t₁ + 2 ≤ t₂`!
    refine hsand.trans ((Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ ht₂ =>
      hpair_bound t₁ t₂ (Finset.mem_filter.mp ht₂).2).trans ?_)
    -- Bound the sum over `t₂` for each fixed `t₁`:
    have hgeom : ∀ t₁ : Fin j,
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1),
          (if t₂.1 - t₁.1 = 2 then
            128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x
          else if t₂.1 - t₁.1 < j / 3 then
            16 * (h ^ 2 / L) * (1 / L + δ_W ^ (t₂.1 - t₁.1))
          else
            (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h)) ≤
        (128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x) +
        (16 * (h ^ 2 / L) * (j : ℝ) / L + 32 * (h ^ 2 / L) * δ_W ^ 3) +
        (j : ℝ) * ((4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h)) := by
      intro t₁
      set S2 := Finset.univ.filter (fun t₂ : Fin j => t₁.1 + 2 ≤ t₂.1)
      have hcard_S2 : (S2.card : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S2).trans_eq (Fintype.card_fin j)
      -- Split into 3 terms via `∑ f ≤ ∑ f1 + ∑ f2 + ∑ f3`:
      have h1 : ∑ t₂ ∈ S2, (if t₂.1 - t₁.1 = 2 then 128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x else 0) ≤
          128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc1 : (S2.filter (fun t₂ : Fin j => t₂.1 - t₁.1 = 2)).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          have h1 := (Finset.mem_filter.mp ha).2; have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have h2 := (Finset.mem_filter.mp hb).2; have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          exact Fin.ext (by omega)
        have hnn : 0 ≤ 128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x := by positivity [hYx_nn x]
        calc ((S2.filter _).card : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hnn
          _ = _ := one_mul _
      have h2 : ∑ t₂ ∈ S2, (if t₂.1 - t₁.1 ≠ 2 ∧ t₂.1 - t₁.1 < j / 3 then 16 * (h ^ 2 / L) * (1 / L + δ_W ^ (t₂.1 - t₁.1)) else 0) ≤
          16 * (h ^ 2 / L) * (j : ℝ) / L + 32 * (h ^ 2 / L) * δ_W ^ 3 := by
        have hsum_pow : ∑ t₂ ∈ S2.filter (fun t₂ : Fin j => t₂.1 - t₁.1 ≠ 2 ∧ t₂.1 - t₁.1 < j / 3),
            δ_W ^ (t₂.1 - t₁.1) ≤ 2 * δ_W ^ 3 := by
          have hle_geom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := fun n => by
            induction n with
            | zero => simp
            | succ n ih =>
              have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n + 1)
              have h2 : (1 / 2 : ℝ) ^ (n + 1) ≥ 0 := by positivity
              have : ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by ring
              linarith
          let S3 := S2.filter (fun t₂ : Fin j => t₂.1 - t₁.1 ≠ 2 ∧ t₂.1 - t₁.1 < j / 3)
          let idx : Fin j → ℕ := fun t₂ => t₂.1 - t₁.1 - 3
          have hinj : Set.InjOn idx (S3 : Set _) := by
            intro a ha b hb heq
            have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have ha2 := (Finset.mem_filter.mp ha).2.1
            have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hb2 := (Finset.mem_filter.mp hb).2.1
            dsimp only [idx] at heq; exact Fin.ext (by omega)
          have hsub : S3.image idx ⊆ Finset.range j := by
            intro k hk; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
            rw [Finset.mem_range]; dsimp only [idx]; have := a.isLt; omega
          calc ∑ t₂ ∈ S3, δ_W ^ (t₂.1 - t₁.1)
              ≤ ∑ t₂ ∈ S3, δ_W ^ 3 * (1 / 2 : ℝ) ^ (idx t₂) := Finset.sum_le_sum fun t₂ ht₂ => by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
                have h2 := (Finset.mem_filter.mp ht₂).2.1
                have heq : t₂.1 - t₁.1 = 3 + idx t₂ := by dsimp only [idx]; omega
                rw [heq, pow_add]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδW hδW_half _) (by positivity)
            _ = δ_W ^ 3 * ∑ t₂ ∈ S3, (1 / 2 : ℝ) ^ (idx t₂) := (Finset.mul_sum _ _ _).symm
            _ = δ_W ^ 3 * ∑ k ∈ S3.image idx, (1 / 2 : ℝ) ^ k := by rw [Finset.sum_image hinj]
            _ ≤ δ_W ^ 3 * ∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
            _ ≤ δ_W ^ 3 * 2 := mul_le_mul_of_nonneg_left (hle_geom j) (by positivity)
            _ = 2 * δ_W ^ 3 := by ring
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hc_le : ((S2.filter (fun t₂ : Fin j => t₂.1 - t₁.1 ≠ 2 ∧ t₂.1 - t₁.1 < j / 3)).card : ℝ) ≤ (j : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S2)) hcard_S2
        have hstep1 := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hc_le (by positivity : (0 : ℝ) ≤ 1 / L)) hsum_pow)
          (by positivity : (0 : ℝ) ≤ 16 * (h ^ 2 / L))
        linarith [show 16 * (h ^ 2 / L) * ((j : ℝ) * (1 / L) + 2 * δ_W ^ 3) =
          16 * (h ^ 2 / L) * (j : ℝ) / L + 32 * (h ^ 2 / L) * δ_W ^ 3 by ring]
      have h3 : ∑ t₂ ∈ S2, (if ¬(t₂.1 - t₁.1 = 2) ∧ ¬(t₂.1 - t₁.1 < j / 3) then (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h) else 0) ≤
          (j : ℝ) * ((4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc_le : ((S2.filter (fun t₂ : Fin j => ¬(t₂.1 - t₁.1 = 2) ∧ ¬(t₂.1 - t₁.1 < j / 3))).card : ℝ) ≤ (j : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S2)) hcard_S2
        exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      have hsplit : ∑ t₂ ∈ S2,
          (if t₂.1 - t₁.1 = 2 then 128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x
           else if t₂.1 - t₁.1 < j / 3 then 16 * (h ^ 2 / L) * (1 / L + δ_W ^ (t₂.1 - t₁.1))
           else (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h)) =
          (∑ t₂ ∈ S2, if t₂.1 - t₁.1 = 2 then 128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x else 0) +
          (∑ t₂ ∈ S2, if t₂.1 - t₁.1 ≠ 2 ∧ t₂.1 - t₁.1 < j / 3 then 16 * (h ^ 2 / L) * (1 / L + δ_W ^ (t₂.1 - t₁.1)) else 0) +
          (∑ t₂ ∈ S2, if ¬(t₂.1 - t₁.1 = 2) ∧ ¬(t₂.1 - t₁.1 < j / 3) then (4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t₂ _
        by_cases h1 : t₂.1 - t₁.1 = 2 <;> by_cases h2 : t₂.1 - t₁.1 < j / 3 <;>
          simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
      linarith
    calc ∑ t₁ : Fin j, _
        ≤ ∑ _t₁ : Fin j, ((128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x) +
            (16 * (h ^ 2 / L) * (j : ℝ) / L + 32 * (h ^ 2 / L) * δ_W ^ 3) +
            (j : ℝ) * ((4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h))) := Finset.sum_le_sum fun t₁ _ => hgeom t₁
      _ = (j : ℝ) * ((128 * Dstar / L + (256 * Dstar / (L * h ^ 2)) * Yx x) +
            (16 * (h ^ 2 / L) * (j : ℝ) / L + 32 * (h ^ 2 / L) * δ_W ^ 3) +
            (j : ℝ) * ((4 / L) * ((2 * h) ^ 2 / L + 2 * δ_W ^ 2 * h))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 8 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
            32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
          (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x := by
          field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
      _ ≤ (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
            32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
          (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x := by
          have hdiff : ((h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
              32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
            (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x) -
            ((h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 8 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
              32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
            (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x) =
            (h ^ 2 / L) * (8 * (j : ℝ) ^ 2 * δ_W ^ 2 / h) := by ring
          have hnn : 0 ≤ (h ^ 2 / L) * (8 * (j : ℝ) ^ 2 * δ_W ^ 2 / h) := by positivity
          linarith
  -- Average `hper_x` over `x : Fin N` and substitute `hYx_avg ≤ 4 h^2`!
  calc (N : ℝ)⁻¹ * ∑ x : Fin N, _
      ≤ (N : ℝ)⁻¹ * ∑ x : Fin N,
          ((h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
            32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
           (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * Yx x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hper_x x) (by positivity)
    _ = (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
          32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
        (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * ((N : ℝ)⁻¹ * ∑ x : Fin N, Yx x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add]
        have h1 : (N : ℝ)⁻¹ * ((N : ℝ) * ((h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
            32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2))) =
            (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
            32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) := by field_simp [ne_of_gt hN_pos]
        rw [h1]; ring
    _ ≤ (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
          32 * (j : ℝ) * δ_W ^ 3 + 128 * (j : ℝ) * Dstar / h ^ 2) +
        (256 * (j : ℝ) * Dstar / (L * h ^ 2)) * (4 * h ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hYx_avg (by positivity))
    _ = (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
          32 * (j : ℝ) * δ_W ^ 3 + 1152 * (j : ℝ) * Dstar / h ^ 2) := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
    _ ≤ (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
          32 * (j : ℝ) * δ_W ^ 3 + 1200 * (j : ℝ) * Dstar / h ^ 2) := by
        have hdiff : (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
              32 * (j : ℝ) * δ_W ^ 3 + 1200 * (j : ℝ) * Dstar / h ^ 2) -
            (h ^ 2 / L) * (32 * (j : ℝ) ^ 2 / L + 16 * (j : ℝ) ^ 2 * δ_W ^ 2 / h +
              32 * (j : ℝ) * δ_W ^ 3 + 1152 * (j : ℝ) * Dstar / h ^ 2) =
            (h ^ 2 / L) * (48 * (j : ℝ) * Dstar / h ^ 2) := by ring
        have hnn : 0 ≤ (h ^ 2 / L) * (48 * (j : ℝ) * Dstar / h ^ 2) := by positivity
        linarith

/-- **Proposition A.18(iii) (`prop:app-simplicity`, Reverse Repeated-Pair Root-Averaged Bound):**
    For any `P'` satisfying `TypicalEvent h scale P'` and any `j ≥ 1` with `δ_W ≤ 1/2`, the
    root-averaged reverse repeated-pair loss `N⁻¹ ∑_x (walkSumRev - simpleRevWeightSum)` is bounded
    deterministically by `(L / h) * (8 (j+1)^2 / L + 16 (j+1) δ_W^3 + 64 (j+1) D_* / h^2 + 256 (j+1) / L)`! -/
theorem prop_A18_rev_rep_root_avg {N i j : ℕ} (hN : 10 ≤ N) (hj : 1 ≤ j)
    (P' : PackingLevel N i) {h scale : ℝ} (hh : 1 ≤ h)
    (hT : TypicalEvent h scale P')
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (f_of : Fin N → Fin (N - 1) → ℝ)
    (hf_lo : ∀ x a, 0 ≤ f_of x a) (hf_hi : ∀ x a, f_of x a ≤ 2)
    (hf_eq : ∀ x a, f_of x a * ((ambientKernel (by omega) P' x h).mulVec (f_of x)) a = 1)
    {δ_W : ℝ} (hδW : 0 ≤ δ_W) (hδW_half : δ_W ≤ 1 / 2)
    (hW_spec : ∀ x, matOpNorm (scaledW (by omega) P' x h (f_of x) - uniformProj (N - 1)) ≤ δ_W) :
    let hN1 : 1 ≤ N := by omega
    let L : ℝ := ((N - 1 : ℕ) : ℝ)
    let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
    (N : ℝ)⁻¹ * ∑ x : Fin N,
      (walkSumRev hN1 P' x h (f_of x) j - simpleRevWeightSum (j := j) hN1 P' x h (f_of x)) ≤
      (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
        64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2 + 512 * ((j + 1 : ℕ) : ℝ) / L) := by
  intro hN1 L Dstar
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by linarith
  have hD_nn : 0 ≤ Dstar := by
    have hloc := hT.2.2.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    exact le_trans (Nat.cast_nonneg _) hloc
  let Yx : Fin N → ℝ := fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin N => r ≠ x ∧ ¬(leaveGraph N P'.1).Adj x r),
      ((Finset.univ.filter (fun a : Fin N =>
        (leaveGraph N P'.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P'.1).Adj x a ∧
        (leaveGraph N P'.1).Adj r (stsLinkMate P'.1 x a))).card : ℝ)
  have hYx_avg : (N : ℝ)⁻¹ * ∑ x : Fin N, Yx x ≤ 4 * h ^ 2 := by
    have hdet := prop_A18_gap2_root_avg_deterministic P'
    have hdeg_le : ∀ r : Fin N, ((leaveGraph N P'.1).degree r : ℝ) ≤ 2 * h := fun r => by
      have := (le_abs_self _).trans (hT.1 r); linarith
    have hcast : ∑ x : Fin N, Yx x ≤ ∑ r : Fin N, ((leaveGraph N P'.1).degree r : ℝ) ^ 2 := by
      simp_rw [← Finset.sum_filter] at hdet
      have h1 : ((∑ x : Fin N, ∑ r ∈ Finset.univ.filter (fun r : Fin N => r ≠ x ∧ ¬(leaveGraph N P'.1).Adj x r),
          (Finset.univ.filter (fun a : Fin N =>
            (leaveGraph N P'.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P'.1).Adj x a ∧
            (leaveGraph N P'.1).Adj r (stsLinkMate P'.1 x a))).card : ℕ) : ℝ) ≤
          ((∑ r : Fin N, (leaveGraph N P'.1).degree r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdet
      simpa [Yx] using h1
    have hsq : ∑ r : Fin N, ((leaveGraph N P'.1).degree r : ℝ) ^ 2 ≤ (N : ℝ) * (4 * h ^ 2) := by
      calc ∑ r : Fin N, ((leaveGraph N P'.1).degree r : ℝ) ^ 2
          ≤ ∑ _r : Fin N, (2 * h) ^ 2 := Finset.sum_le_sum fun r _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg_le r) 2
        _ = (N : ℝ) * (4 * h ^ 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, Yx x
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (4 * h ^ 2)) := mul_le_mul_of_nonneg_left (hcast.trans hsq) (by positivity)
      _ = 4 * h ^ 2 := by field_simp [ne_of_gt hN_pos]
  have hper_x : ∀ x : Fin N,
      walkSumRev hN1 P' x h (f_of x) j - simpleRevWeightSum (j := j) hN1 P' x h (f_of x) ≤
      (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
        64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) +
      (64 * ((j + 1 : ℕ) : ℝ) / h ^ 3) * Yx x := by
    intro x
    let Px := linkMatOff hN1 P' x
    let Tx := matT hN1 P' x h (f_of x)
    have hsand := (rev_simple_sandwich (j := j) (by omega : 2 ≤ N) P' x hh_pos (f_of x) (hf_lo x) (hf_hi x) (hf_eq x)).2
    have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P' x _ _
    have hPx_row : ∀ a, ∑ b, Px a b ≤ 1 := fun a => by rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
    have hPx_sum : ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), Px y z ≤ L := by
      calc ∑ y : Fin (N - 1), ∑ z : Fin (N - 1), Px y z ≤ ∑ _y : Fin (N - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => hPx_row y
        _ = L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hPx_sym : Pxᵀ = Px := linkMatOff_symm hN1 P' x
    have ⟨hgap_y, hgap_z⟩ := gap2_two_step_entry_bounds (by omega : 2 ≤ N) P' x hh_pos hT (hf_lo x) (hf_hi x)
    have hpair : ∀ (t₁ t₂ : Fin (j + 1)), t₁.1 + 2 ≤ t₂.1 →
        ∑ y : Fin (N - 1), ∑ z : Fin (N - 1),
          Px y z * (((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z y + ((Tx * Px) ^ (t₂.1 - t₁.1 - 1) * Tx) z z) ≤
        if t₂.1 - t₁.1 = 2 then
          (16 / h ^ 2) * (L * Dstar + Yx x)
        else
          2 * L * (1 / L + δ_W ^ (t₂.1 - t₁.1)) := by
      intro t₁ t₂ hgap
      set g := t₂.1 - t₁.1
      by_cases hg2 : g = 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg2)]
        have hpow1 : (Tx * Px) ^ (g - 1) * Tx = Tx * Px * Tx := by rw [show g - 1 = 1 by omega, pow_one]
        rw [hpow1]
        have hy_part : ∑ y, ∑ z, Px y z * (Tx * Px * Tx) z y ≤ (16 / h ^ 2) * (L * Dstar) := by
          calc ∑ y, ∑ z, Px y z * (Tx * Px * Tx) z y
              ≤ ∑ y, ∑ z, Px y z * ((16 / h ^ 2) * Dstar) := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => by
                by_cases hyz : (linkMatching N P'.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z)
                · exact mul_le_mul_of_nonneg_left (hgap_y y z hyz) (hPx_nn y z)
                · have hp0 : Px y z = 0 := by simp [Px, linkMatOff, linkMatEntry, hyz]
                  rw [hp0, zero_mul, zero_mul]
            _ = (∑ y, ∑ z, Px y z) * ((16 / h ^ 2) * Dstar) := by simp_rw [← Finset.sum_mul]
            _ ≤ L * ((16 / h ^ 2) * Dstar) := mul_le_mul_of_nonneg_right hPx_sum (by positivity)
            _ = (16 / h ^ 2) * (L * Dstar) := by ring
        have hz_part : ∑ y, ∑ z, Px y z * (Tx * Px * Tx) z z ≤ (16 / h ^ 2) * Yx x := by
          have hYx_eq : ∑ z : Fin (N - 1),
              (if ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x z) then
                ((Finset.univ.filter (fun a : Fin N =>
                  (leaveGraph N P'.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P'.1).Adj x a ∧
                  (leaveGraph N P'.1).Adj (offRoot hN1 x z) (stsLinkMate P'.1 x a))).card : ℝ) else 0) = Yx x := by
            rw [sum_offRoot_eq_sum_erase hN1 x (fun r => if ¬(leaveGraph N P'.1).Adj x r then
              ((Finset.univ.filter (fun a : Fin N =>
                (leaveGraph N P'.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P'.1).Adj x a ∧
                (leaveGraph N P'.1).Adj r (stsLinkMate P'.1 x a))).card : ℝ) else 0)]
            dsimp only [Yx]; rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro r hr
            have hrx : r ≠ x := (Finset.mem_erase.mp hr).1
            simp only [hrx, not_false_eq_true, true_and]
          rw [Finset.sum_comm]
          calc ∑ z, ∑ y, Px y z * (Tx * Px * Tx) z z
              ≤ ∑ z, (if ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x z) then
                  (16 / h ^ 2) * ((Finset.univ.filter (fun a : Fin N =>
                    (leaveGraph N P'.1).Adj (offRoot hN1 x z) a ∧ a ≠ x ∧ ¬(leaveGraph N P'.1).Adj x a ∧
                    (leaveGraph N P'.1).Adj (offRoot hN1 x z) (stsLinkMate P'.1 x a))).card : ℝ) else 0) := by
                apply Finset.sum_le_sum; intro z _
                by_cases hzS : ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x z)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hzS), ← Finset.sum_mul]
                  have hcol : ∑ y, Px y z ≤ 1 := by
                    have : ∑ y, Px y z = ∑ y, Px z y := Finset.sum_congr rfl fun y _ => congrFun (congrFun hPx_sym z) y
                    rw [this]; exact hPx_row z
                  have hM_nn : 0 ≤ (Tx * Px * Tx) z z := by
                    rw [Matrix.mul_apply]
                    exact Finset.sum_nonneg fun e _ => mul_nonneg
                      (by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun d _ => mul_nonneg (matT_nonneg hN1 P' x (le_of_lt hh_pos) (hf_lo x) z d) (hPx_nn d e))
                      (matT_nonneg hN1 P' x (le_of_lt hh_pos) (hf_lo x) e z)
                  exact (mul_le_mul_of_nonneg_right hcol hM_nn).trans ((one_mul _).le.trans (hgap_z z))
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hzS)]
                  have h0 : ∑ y, Px y z * (Tx * Px * Tx) z z = 0 := by
                    apply Finset.sum_eq_zero; intro y _
                    have hno : ¬(linkMatching N P'.1 x).Adj (offRoot hN1 x y) (offRoot hN1 x z) := fun hP => by
                      push Not at hzS; exact hzS.2 _ hP.2.2.2 ⟨by simp, by simp⟩
                    have hp0 : Px y z = 0 := by simp [Px, linkMatOff, linkMatEntry, hno]
                    rw [hp0, zero_mul]
                  rw [h0]
            _ = (16 / h ^ 2) * Yx x := by
                rw [← hYx_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; split_ifs <;> ring
        have hsplit : ∑ y, ∑ z, Px y z * ((Tx * Px * Tx) z y + (Tx * Px * Tx) z z) =
            (∑ y, ∑ z, Px y z * (Tx * Px * Tx) z y) + (∑ y, ∑ z, Px y z * (Tx * Px * Tx) z z) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; ring
        linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg2)]
        have hmix_g : ∀ z w, ((Tx * Px) ^ (g - 1) * Tx) z w ≤ 1 / L + δ_W ^ g := fun z w => by
          have h1 := tx_px_pow_tx_entry_le (by omega : 2 ≤ N) P' x hh_pos (hf_lo x) (hf_eq x) hδW (hW_spec x) (g - 1) z w
          rwa [show g - 1 + 1 = g by omega] at h1
        calc ∑ y, ∑ z, Px y z * (((Tx * Px) ^ (g - 1) * Tx) z y + ((Tx * Px) ^ (g - 1) * Tx) z z)
            ≤ ∑ y, ∑ z, Px y z * (2 * (1 / L + δ_W ^ g)) := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (by linarith [hmix_g z y, hmix_g z z]) (hPx_nn y z)
          _ = (∑ y, ∑ z, Px y z) * (2 * (1 / L + δ_W ^ g)) := by simp_rw [← Finset.sum_mul]
          _ ≤ L * (2 * (1 / L + δ_W ^ g)) := mul_le_mul_of_nonneg_right hPx_sum (by positivity)
          _ = 2 * L * (1 / L + δ_W ^ g) := by ring
    refine hsand.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₁ _ =>
      Finset.sum_le_sum fun t₂ ht₂ => hpair t₁ t₂ (Finset.mem_filter.mp ht₂).2) (by positivity) |>.trans ?_)
    -- Sum over `t₂` for each `t₁ : Fin (j + 1)`:
    have hinner : ∀ t₁ : Fin (j + 1),
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1),
          (if t₂.1 - t₁.1 = 2 then (16 / h ^ 2) * (L * Dstar + Yx x) else 2 * L * (1 / L + δ_W ^ (t₂.1 - t₁.1))) ≤
        (16 / h ^ 2) * (L * Dstar + Yx x) + 2 * L * (((j + 1 : ℕ) : ℝ) / L + 2 * δ_W ^ 3) := by
      intro t₁
      set S2 := Finset.univ.filter (fun t₂ : Fin (j + 1) => t₁.1 + 2 ≤ t₂.1)
      have h1 : ∑ t₂ ∈ S2, (if t₂.1 - t₁.1 = 2 then (16 / h ^ 2) * (L * Dstar + Yx x) else 0) ≤
          (16 / h ^ 2) * (L * Dstar + Yx x) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc1 : (S2.filter (fun t₂ : Fin (j + 1) => t₂.1 - t₁.1 = 2)).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          have h1 := (Finset.mem_filter.mp ha).2; have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have h2 := (Finset.mem_filter.mp hb).2; have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          exact Fin.ext (by omega)
        have hnn : 0 ≤ (16 / h ^ 2) * (L * Dstar + Yx x) := by
          have : 0 ≤ Yx x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          positivity
        calc ((S2.filter _).card : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hnn
          _ = _ := one_mul _
      have h2 : ∑ t₂ ∈ S2, (if t₂.1 - t₁.1 ≠ 2 then 2 * L * (1 / L + δ_W ^ (t₂.1 - t₁.1)) else 0) ≤
          2 * L * (((j + 1 : ℕ) : ℝ) / L + 2 * δ_W ^ 3) := by
        let S3 := S2.filter (fun t₂ : Fin (j + 1) => t₂.1 - t₁.1 ≠ 2)
        let idx : Fin (j + 1) → ℕ := fun t₂ => t₂.1 - t₁.1 - 3
        have hinj : Set.InjOn idx (S3 : Set _) := by
          intro a ha b hb heq
          have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have ha2 := (Finset.mem_filter.mp ha).2
          have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          have hb2 := (Finset.mem_filter.mp hb).2
          dsimp only [idx] at heq; exact Fin.ext (by omega)
        have hsub : S3.image idx ⊆ Finset.range (j + 1) := by
          intro k hk; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
          rw [Finset.mem_range]; dsimp only [idx]; have := a.isLt; omega
        have hgeom : ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
          have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (j + 1)
          have h2 : (1 / 2 : ℝ) ^ (j + 1) ≥ 0 := by positivity
          have : ((1 / 2 : ℝ) ^ (j + 1) - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by ring
          linarith
        have hpow : ∑ t₂ ∈ S3, δ_W ^ (t₂.1 - t₁.1) ≤ 2 * δ_W ^ 3 := by
          calc ∑ t₂ ∈ S3, δ_W ^ (t₂.1 - t₁.1)
              ≤ ∑ t₂ ∈ S3, δ_W ^ 3 * (1 / 2 : ℝ) ^ (idx t₂) := Finset.sum_le_sum fun t₂ ht₂ => by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                have heq : t₂.1 - t₁.1 = 3 + idx t₂ := by dsimp only [idx]; omega
                rw [heq, pow_add]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδW hδW_half _) (by positivity)
            _ = δ_W ^ 3 * ∑ k ∈ S3.image idx, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum, Finset.sum_image hinj]
            _ ≤ δ_W ^ 3 * ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
            _ ≤ δ_W ^ 3 * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = 2 * δ_W ^ 3 := by ring
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        change 2 * L * ((S3.card : ℝ) * (1 / L) + ∑ t₂ ∈ S3, δ_W ^ (t₂.1 - t₁.1)) ≤ _
        have hc : (S3.card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_univ S3).trans_eq (Fintype.card_fin (j + 1))
        have hstep := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / L)) hpow)
          (by positivity : (0 : ℝ) ≤ 2 * L)
        linarith [hstep, show 2 * L * (((j + 1 : ℕ) : ℝ) * (1 / L) + 2 * δ_W ^ 3) =
          2 * L * (((j + 1 : ℕ) : ℝ) / L + 2 * δ_W ^ 3) by ring]
      have hsplit : ∑ t₂ ∈ S2, (if t₂.1 - t₁.1 = 2 then (16 / h ^ 2) * (L * Dstar + Yx x) else 2 * L * (1 / L + δ_W ^ (t₂.1 - t₁.1))) =
          (∑ t₂ ∈ S2, if t₂.1 - t₁.1 = 2 then (16 / h ^ 2) * (L * Dstar + Yx x) else 0) +
          (∑ t₂ ∈ S2, if t₂.1 - t₁.1 ≠ 2 then 2 * L * (1 / L + δ_W ^ (t₂.1 - t₁.1)) else 0) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t₂ _
        by_cases h1 : t₂.1 - t₁.1 = 2 <;>
          simp only [h1, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
      linarith
    calc (4 / h) * ∑ t₁ : Fin (j + 1), _
        ≤ (4 / h) * ∑ _t₁ : Fin (j + 1),
            ((16 / h ^ 2) * (L * Dstar + Yx x) + 2 * L * (((j + 1 : ℕ) : ℝ) / L + 2 * δ_W ^ 3)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₁ _ => hinner t₁) (by positivity)
      _ = (4 / h) * (((j + 1 : ℕ) : ℝ) *
            ((16 / h ^ 2) * (L * Dstar + Yx x) + 2 * L * (((j + 1 : ℕ) : ℝ) / L + 2 * δ_W ^ 3))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
            64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) +
          (64 * ((j + 1 : ℕ) : ℝ) / h ^ 3) * Yx x := by
          field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
  calc (N : ℝ)⁻¹ * ∑ x : Fin N, _
      ≤ (N : ℝ)⁻¹ * ∑ x : Fin N,
          ((L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
            64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) +
           (64 * ((j + 1 : ℕ) : ℝ) / h ^ 3) * Yx x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hper_x x) (by positivity)
    _ = (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
          64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) +
        (64 * ((j + 1 : ℕ) : ℝ) / h ^ 3) * ((N : ℝ)⁻¹ * ∑ x : Fin N, Yx x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add]
        have h1 : (N : ℝ)⁻¹ * ((N : ℝ) * ((L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L +
            16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 + 64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2))) =
            (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
            64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) := by field_simp [ne_of_gt hN_pos]
        rw [h1]; ring
    _ ≤ (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
          64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2) +
        (64 * ((j + 1 : ℕ) : ℝ) / h ^ 3) * (4 * h ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hYx_avg (by positivity))
    _ = (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
          64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2 + 256 * ((j + 1 : ℕ) : ℝ) / L) := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hL_pos]; ring
    _ ≤ (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
          64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2 + 512 * ((j + 1 : ℕ) : ℝ) / L) := by
        have hdiff : (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
              64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2 + 512 * ((j + 1 : ℕ) : ℝ) / L) -
            (L / h) * (8 * ((j + 1 : ℕ) : ℝ) ^ 2 / L + 16 * ((j + 1 : ℕ) : ℝ) * δ_W ^ 3 +
              64 * ((j + 1 : ℕ) : ℝ) * Dstar / h ^ 2 + 256 * ((j + 1 : ℕ) : ℝ) / L) =
            (L / h) * (256 * ((j + 1 : ℕ) : ℝ) / L) := by ring
        have hnn : 0 ≤ (L / h) * (256 * ((j + 1 : ℕ) : ℝ) / L) := by positivity
        linarith

/-! ### Part 3: Specialized Walk Expansions `prop_A17_fwd_expansion` & `prop_A17_rev_expansion` -/

/-- Elementary power-perturbation bound: for `0 ≤ μ`, `0 ≤ r`, `μ + r ≤ 2`,
    `|(μ + r)^k - μ^k| ≤ k * r * (μ + r)^(k - 1)` (actually `≤ k * r * 2^k` and when `μ ≥ 1/2`, `≤ 2 * k * r * (μ + r)^k`). -/
lemma pow_add_sub_pow_le {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (k : ℕ) :
    (μ + r) ^ k - μ ^ k ≤ (k : ℝ) * r * (μ + r) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hpow : (μ + r) ^ k = (μ + r) * (μ + r) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hstep : (μ + r) ^ (k + 1) - μ ^ (k + 1) =
          μ * ((μ + r) ^ k - μ ^ k) + r * (μ + r) ^ k := by rw [pow_succ', pow_succ']; ring
      rw [hstep]
      have h1 : μ * ((μ + r) ^ k - μ ^ k) ≤ (μ + r) * ((k : ℝ) * r * (μ + r) ^ (k - 1)) := by
        have hdiff_nn : 0 ≤ (μ + r) ^ k - μ ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hμ (by linarith) k)
        exact mul_le_mul (by linarith) ih hdiff_nn (by linarith)
      have h2 : (μ + r) * ((k : ℝ) * r * (μ + r) ^ (k - 1)) = (k : ℝ) * r * (μ + r) ^ k := by
        rw [hpow]; ring
      rw [Nat.add_sub_cancel]; push_cast; linarith

/-- **Proposition A.17(iii) (`eq:app-Ffwd`):**
    Quantitative expansion of `walkSumFwd` around `(C_x^2 / s_x) μ^{j-1} - (2 C_x / s_x) μ^{j-2} q^T P_x q`,
    combining `matTStar_block_expansion` and `matTStar_sub_matT_pow_bound`! -/
theorem prop_A17_fwd_expansion {N i j : ℕ} (hN : 2 ≤ N) (hj : 2 ≤ j)
    (P : PackingLevel N i) (x : Fin N) {h : ℝ} (hh : 1 ≤ h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a) (hf_hi : ∀ a, 1 + u a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (hμ_lo : (1 / 2 : ℝ) ≤ 1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a))
    (hα_hi : 1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a) + 3 * r_u / h ≤ 2)
    (hβ_le : δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8)
    (hγ_small : 4 * (j : ℝ) * (δ_W * Real.sqrt (∑ a, indU (by omega) P x a) /
        Real.sqrt (∑ a, indS (by omega) P x a)) ^ 2 ≤ 1 / 4) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P x
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    let c := vecC hN1 P x h f
    let Cx : ℝ := ∑ a : Fin (N - 1), c a
    let q : Fin (N - 1) → ℝ := fun a => c a - (Cx / sx) * indS hN1 P x a
    let μ : ℝ := 1 - 1 / h - Cx / sx
    let α : ℝ := μ + r_star
    let γ : ℝ := δ_W * Real.sqrt ℓ / Real.sqrt sx
    let β : ℝ := δ_W + 4 / h + 2 * r_star
    |walkSumFwd hN1 P x h f j -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      2 * ((j - 1 : ℕ) : ℝ) * r_star * (1 + 2 * r_star) ^ (j - 1) * vecL1Norm c * vecInfNorm c +
      (4 * ((j - 1 : ℕ) : ℝ) * γ ^ 2 * α ^ (j - 2)) * (Cx ^ 2 / sx) +
      ((8 * γ * β + 8 * ((j - 1 : ℕ) : ℝ) * γ ^ 3) * α ^ (j - 2)) * (2 * Cx / Real.sqrt sx * vecL2Norm q) +
      (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 +
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (Cx ^ 2 / sx) +
      ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) * (2 * Cx / sx * |dotProduct q (Px.mulVec q)|) := by
  intro hN1 f r_star Px ℓ sx c Cx q μ α γ β
  have hh_pos : 0 < h := by linarith
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hα_lo : (1 / 2 : ℝ) ≤ α := by dsimp only [α, μ]; linarith
  have hc_supp : ∀ a, indS hN1 P x a = 0 → c a = 0 := fun a ha => by
    dsimp only [c, vecC]; rw [ha, zero_mul]
  have hc_nn : ∀ a, 0 ≤ c a := fun a => mul_nonneg (by unfold indS; split_ifs <;> norm_num)
    (Finset.sum_nonneg fun b _ => mul_nonneg (scaledW_nonneg hN1 P x (le_of_lt hh_pos) hf_lo a b)
      (by unfold indU; split_ifs <;> norm_num))
  have hCx_nn : 0 ≤ Cx := Finset.sum_nonneg fun a _ => hc_nn a
  -- Step 1: `T_x → T_{x,*}` replacement cost:
  have hrep := matTStar_sub_matT_pow_bound hN P x hh_pos u hru hru1 hδW hf_lo hf_eq hW_spec hs_pos (j - 1) c c
  -- Step 2: Block expansion of `c^T P_x (T_{x,*} P_x)^{j-1} c`:
  have hblk := matTStar_block_expansion hN P x hh u hru hru1 hδW hf_lo hf_hi hf_eq hW_spec hs_pos
    j hα_lo hα_hi hβ_le hγ_small (k := j - 1) (by omega) (by omega) c c hc_supp hc_supp
  -- Step 3: `α^{j-1} → μ^{j-1}` and `α^{j-2} → μ^{j-2}`:
  have hα1 : |α ^ (j - 1) - μ ^ (j - 1)| ≤ ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    have h1 := pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn (j - 1)
    rwa [show j - 1 - 1 = j - 2 by omega] at h1
  have hα2 : |α ^ (j - 2) - μ ^ (j - 2)| ≤ ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    have h1 := pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn (j - 2)
    rwa [show j - 2 - 1 = j - 3 by omega] at h1
  -- Combine by triangle inequality!
  let Tst := matTStar hN1 P x h f r_star
  let Tx := matT hN1 P x h f
  have h1 : |walkSumFwd hN1 P x h f j - dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c)| ≤
      2 * ((j - 1 : ℕ) : ℝ) * r_star * (1 + 2 * r_star) ^ (j - 1) * vecL1Norm c * vecInfNorm c := by
    unfold walkSumFwd; rw [abs_sub_comm]; exact hrep
  have hblk_clean : |dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c) -
      ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      (4 * ((j - 1 : ℕ) : ℝ) * γ ^ 2 * α ^ (j - 2)) * (Cx ^ 2 / sx) +
      ((8 * γ * β + 8 * ((j - 1 : ℕ) : ℝ) * γ ^ 3) * α ^ (j - 2)) * (2 * Cx / Real.sqrt sx * vecL2Norm q) +
      (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 := by
    dsimp only at hblk
    have hidx : j - 1 - 1 = j - 2 := by omega
    rw [hidx, abs_of_nonneg hCx_nn] at hblk
    have heq1 : Cx * Cx / sx * α ^ (j - 1) - α ^ (j - 2) / sx *
        (Cx * dotProduct q (Px.mulVec q) + Cx * dotProduct q (Px.mulVec q)) =
        (Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q) := by ring
    have heq2 : Cx * Cx / sx = Cx ^ 2 / sx := by ring
    have heq3 : Cx / Real.sqrt sx * vecL2Norm q + Cx / Real.sqrt sx * vecL2Norm q =
        2 * Cx / Real.sqrt sx * vecL2Norm q := by ring
    have heq4 : (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q * vecL2Norm q =
        (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 := by ring
    rw [heq1, heq2, heq3, heq4] at hblk
    exact hblk
  have h3 : |((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (Cx ^ 2 / sx) +
      ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) * (2 * Cx / sx * |dotProduct q (Px.mulVec q)|) := by
    have hsplit : ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
        ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q)) =
        (Cx ^ 2 / sx) * (α ^ (j - 1) - μ ^ (j - 1)) -
        (2 * Cx / sx * dotProduct q (Px.mulVec q)) * (α ^ (j - 2) - μ ^ (j - 2)) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Cx ^ 2 / sx), mul_comm]
      exact mul_le_mul_of_nonneg_right hα1 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Cx / sx), mul_comm]
      exact mul_le_mul_of_nonneg_right hα2 (by positivity)
  have htri : |walkSumFwd hN1 P x h f j -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      |walkSumFwd hN1 P x h f j - dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c)| +
      |dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c) -
        ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q))| +
      |((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
        ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| :=
    (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  linarith

/-- **Proposition A.17(iii) (`eq:app-Frev`):**
    Quantitative expansion of `walkSumRev` around `(s_x / h) f̄_S^2 μ^j - (2 / h) f̄_S μ^{j-1} q^T P_x u_S`,
    explicitly retaining the exact mixed term `-(2 / h) f̄_S μ^{j-1} q^T P_x u_S`! -/
theorem prop_A17_rev_expansion {N i j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j)
    (P' : PackingLevel N i) (x : Fin N) {h : ℝ} (hh : 1 ≤ h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a) (hf_hi : ∀ a, 1 + u a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P' x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P' x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P' x a)
    (hμ_lo : (1 / 2 : ℝ) ≤ 1 - 1 / h - (∑ a, vecC (by omega) P' x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P' x a))
    (hα_hi : 1 - 1 / h - (∑ a, vecC (by omega) P' x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P' x a) + 3 * r_u / h ≤ 2)
    (hβ_le : δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8)
    (hγ_small : 4 * (j : ℝ) * (δ_W * Real.sqrt (∑ a, indU (by omega) P' x a) /
        Real.sqrt (∑ a, indS (by omega) P' x a)) ^ 2 ≤ 1 / 4) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let fS : Fin (N - 1) → ℝ := fun a => indS hN1 P' x a * f a
    let uS : Fin (N - 1) → ℝ := fun a => indS hN1 P' x a * u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P' x
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P' x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P' x a
    let fbar : ℝ := (∑ a : Fin (N - 1), fS a) / sx
    let c := vecC hN1 P' x h f
    let Cx : ℝ := ∑ a : Fin (N - 1), c a
    let q : Fin (N - 1) → ℝ := fun a => c a - (Cx / sx) * indS hN1 P' x a
    let μ : ℝ := 1 - 1 / h - Cx / sx
    let α : ℝ := μ + r_star
    let γ : ℝ := δ_W * Real.sqrt ℓ / Real.sqrt sx
    let β : ℝ := δ_W + 4 / h + 2 * r_star
    let fperp : Fin (N - 1) → ℝ := fun a => fS a - fbar * indS hN1 P' x a
    |walkSumRev hN1 P' x h f j -
      ((sx / h) * fbar ^ 2 * μ ^ j - (2 / h) * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))| ≤
      h⁻¹ * (2 * (j : ℝ) * r_star * (1 + 2 * r_star) ^ j * vecL1Norm fS * vecInfNorm fS +
        (4 * (j : ℝ) * γ ^ 2 * α ^ (j - 1)) * (sx * fbar ^ 2) +
        ((8 * γ * β + 8 * (j : ℝ) * γ ^ 3) * α ^ (j - 1)) * (2 * fbar * Real.sqrt sx * vecL2Norm fperp) +
        (β ^ j + 8 * γ ^ 2 * α ^ (j - 1)) * vecL2Norm fperp ^ 2 +
        (j : ℝ) * r_star * α ^ (j - 1) * (sx * fbar ^ 2) +
        ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (2 * fbar * |dotProduct q (Px.mulVec uS)|)) := by
  intro hN1 f fS uS r_star Px ℓ sx fbar c Cx q μ α γ β fperp
  have hh_pos : 0 < h := by linarith
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hsx_pos : 0 < sx := hs_pos
  have hssx_pos : 0 < Real.sqrt sx := Real.sqrt_pos.mpr hsx_pos
  have hα_lo : (1 / 2 : ℝ) ≤ α := by dsimp only [α, μ]; linarith
  have hfS_supp : ∀ a, indS hN1 P' x a = 0 → fS a = 0 := fun a ha => by dsimp only [fS]; rw [ha, zero_mul]
  have hfS_nn : ∀ a, 0 ≤ fS a := fun a => mul_nonneg (by unfold indS; split_ifs <;> norm_num) (hf_lo a)
  have hsf_eq : ∑ a : Fin (N - 1), fS a = sx * fbar := by
    dsimp only [fbar]; field_simp [ne_of_gt hsx_pos]
  have hsf_nn : 0 ≤ ∑ a : Fin (N - 1), fS a := Finset.sum_nonneg fun a _ => hfS_nn a
  have hfbar_nn : 0 ≤ fbar := div_nonneg hsf_nn (le_of_lt hsx_pos)
  -- Key identity: `q^T P_x fperp = q^T P_x uS` (since `q^T 1_S = 0` and `P_x 1_S = 1_S`)!
  have hPx_indS : Px.mulVec (indS hN1 P' x) = indS hN1 P' x := by
    ext a; change ∑ b, Px a b * indS hN1 P' x b = indS hN1 P' x a
    have ht : ∀ b, Px a b * indS hN1 P' x b = Px a b := fun b => by
      by_cases hadj : (linkMatching N P'.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
      · have hbS : ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x b) := fun h => h.2 _ hadj.2.2.2 ⟨by simp, by simp⟩
        have hb1 : indS hN1 P' x b = 1 := by unfold indS; exact ite_eq_right_of_eq_false _ _ (eq_false hbS)
        rw [hb1, mul_one]
      · have hp0 : Px a b = 0 := by simp [Px, linkMatOff, linkMatEntry, hadj]
        rw [hp0, zero_mul]
    simp_rw [ht]; exact linkMatOff_row_sum hN1 P' x a
  have hq_sum : dotProduct q (indS hN1 P' x) = 0 := by
    unfold dotProduct; dsimp only [q]
    have hS_sq : ∀ a, indS hN1 P' x a * indS hN1 P' x a = indS hN1 P' x a := fun a => by
      unfold indS; split_ifs <;> norm_num
    have hc_S : ∀ a, c a * indS hN1 P' x a = c a := fun a => by
      dsimp only [c, vecC]; unfold indS; split_ifs <;> ring
    have ht : ∀ a, (c a - Cx / sx * indS hN1 P' x a) * indS hN1 P' x a =
        c a - Cx / sx * indS hN1 P' x a := fun a => by
      calc _ = c a * indS hN1 P' x a - Cx / sx * (indS hN1 P' x a * indS hN1 P' x a) := by ring
        _ = c a - Cx / sx * indS hN1 P' x a := by rw [hc_S a, hS_sq a]
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Cx - Cx / sx * sx = 0
    field_simp [ne_of_gt hsx_pos]; ring
  have hqPf_eq : dotProduct q (Px.mulVec fperp) = dotProduct q (Px.mulVec uS) := by
    have hdiff : fperp = uS - (fbar - 1) • indS hN1 P' x := by
      ext a; simp only [fperp, uS, fS, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul, hPx_indS, dotProduct_sub, dotProduct_smul, hq_sum,
      smul_zero, sub_zero]
  -- Pull `h⁻¹` out and apply `matTStar_sub_matT_pow_bound` + `matTStar_block_expansion`!
  let Tst := matTStar hN1 P' x h f r_star
  let Tx := matT hN1 P' x h f
  have hrep := matTStar_sub_matT_pow_bound hN P' x hh_pos u hru hru1 hδW hf_lo hf_eq hW_spec hs_pos j fS fS
  have hblk := matTStar_block_expansion hN P' x hh u hru hru1 hδW hf_lo hf_hi hf_eq hW_spec hs_pos
    j hα_lo hα_hi hβ_le hγ_small (k := j) hj le_rfl fS fS hfS_supp hfS_supp
  dsimp only at hblk
  rw [hqPf_eq, abs_of_nonneg hsf_nn] at hblk
  have h1 : |dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) -
      dotProduct fS ((Px * (Tst * Px) ^ j).mulVec fS)| ≤
      2 * (j : ℝ) * r_star * (1 + 2 * r_star) ^ j * vecL1Norm fS * vecInfNorm fS := by
    rw [abs_sub_comm]; exact hrep
  have hsf_sq : (∑ a, fS a) * (∑ a, fS a) / sx = sx * fbar ^ 2 := by
    rw [hsf_eq]; field_simp [ne_of_gt hsx_pos]
  have hsf_rt : (∑ a, fS a) / Real.sqrt sx = fbar * Real.sqrt sx := by
    rw [hsf_eq]
    have hsq : Real.sqrt sx * Real.sqrt sx = sx := Real.mul_self_sqrt (le_of_lt hsx_pos)
    calc sx * fbar / Real.sqrt sx
        = (Real.sqrt sx * Real.sqrt sx) * fbar / Real.sqrt sx := by rw [hsq]
      _ = fbar * Real.sqrt sx := by field_simp [ne_of_gt hssx_pos]
  have hlead_rew : (∑ a, fS a) * (∑ a, fS a) / sx * α ^ j -
      α ^ (j - 1) / sx * ((∑ a, fS a) * dotProduct q (Px.mulVec uS) + (∑ a, fS a) * dotProduct q (Px.mulVec uS)) =
      sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS) := by
    rw [hsf_sq, hsf_eq]; field_simp [ne_of_gt hsx_pos]; ring
  have hblk_clean : |dotProduct fS ((Px * (Tst * Px) ^ j).mulVec fS) -
      (sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS))| ≤
      (4 * (j : ℝ) * γ ^ 2 * α ^ (j - 1)) * (sx * fbar ^ 2) +
      ((8 * γ * β + 8 * (j : ℝ) * γ ^ 3) * α ^ (j - 1)) * (2 * fbar * Real.sqrt sx * vecL2Norm fperp) +
      (β ^ j + 8 * γ ^ 2 * α ^ (j - 1)) * vecL2Norm fperp ^ 2 := by
    rw [hlead_rew, hsf_sq, hsf_rt] at hblk
    have h1' : fbar * Real.sqrt sx * vecL2Norm fperp + fbar * Real.sqrt sx * vecL2Norm fperp =
        2 * fbar * Real.sqrt sx * vecL2Norm fperp := by ring
    have h2' : (β ^ j + 8 * γ ^ 2 * α ^ (j - 1)) * vecL2Norm fperp * vecL2Norm fperp =
        (β ^ j + 8 * γ ^ 2 * α ^ (j - 1)) * vecL2Norm fperp ^ 2 := by ring
    rwa [h1', h2'] at hblk
  have hα1 : |α ^ j - μ ^ j| ≤ (j : ℝ) * r_star * α ^ (j - 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    exact pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn j
  have hα2 : |α ^ (j - 1) - μ ^ (j - 1)| ≤ ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    have := pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn (j - 1)
    rwa [show j - 1 - 1 = j - 2 by omega] at this
  have h3 : |(sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS)) -
      (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))| ≤
      (j : ℝ) * r_star * α ^ (j - 1) * (sx * fbar ^ 2) +
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (2 * fbar * |dotProduct q (Px.mulVec uS)|) := by
    have hsplit : (sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS)) -
        (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS)) =
        (sx * fbar ^ 2) * (α ^ j - μ ^ j) - (2 * fbar * dotProduct q (Px.mulVec uS)) * (α ^ (j - 1) - μ ^ (j - 1)) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hα1 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * fbar), mul_comm]
      exact mul_le_mul_of_nonneg_right hα2 (by positivity)
  have hcomb : |dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) -
      (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))| ≤
      2 * (j : ℝ) * r_star * (1 + 2 * r_star) ^ j * vecL1Norm fS * vecInfNorm fS +
      (4 * (j : ℝ) * γ ^ 2 * α ^ (j - 1)) * (sx * fbar ^ 2) +
      ((8 * γ * β + 8 * (j : ℝ) * γ ^ 3) * α ^ (j - 1)) * (2 * fbar * Real.sqrt sx * vecL2Norm fperp) +
      (β ^ j + 8 * γ ^ 2 * α ^ (j - 1)) * vecL2Norm fperp ^ 2 +
      (j : ℝ) * r_star * α ^ (j - 1) * (sx * fbar ^ 2) +
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (2 * fbar * |dotProduct q (Px.mulVec uS)|) := by
    have htri : |dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) -
        (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))| ≤
        |dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) - dotProduct fS ((Px * (Tst * Px) ^ j).mulVec fS)| +
        |dotProduct fS ((Px * (Tst * Px) ^ j).mulVec fS) - (sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS))| +
        |(sx * fbar ^ 2 * α ^ j - 2 * fbar * α ^ (j - 1) * dotProduct q (Px.mulVec uS)) -
          (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))| :=
      (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
    linarith
  have hrew_walk : walkSumRev hN1 P' x h f j -
      ((sx / h) * fbar ^ 2 * μ ^ j - (2 / h) * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS)) =
      h⁻¹ * (dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) -
        (sx * fbar ^ 2 * μ ^ j - 2 * fbar * μ ^ (j - 1) * dotProduct q (Px.mulVec uS))) := by
    unfold walkSumRev; dsimp only [fS, Px, Tx, f]; ring
  rw [hrew_walk, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  exact mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hh_pos))

end StsE2E
