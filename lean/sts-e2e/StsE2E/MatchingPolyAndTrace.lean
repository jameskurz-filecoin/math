module

public import StsE2E.PartitionCumulants
public import StsE2E.InverseGammaSaddle
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.EntropyTwoEndAndTransfer

/-!
# Proposition 3.4: Direct Trace Expansion for Non-Regular and Regular Graphs

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This file completes the proof of **Proposition 3.4** (`prop:direct-trace-pm`, `paper.tex` lines 662–754)
from first principles on top of `PartitionCumulants`, `InverseGammaSaddle`, `AlternatingCycleAndGurvits`,
and `EntropyTwoEndAndTransfer`:

1. **Part 1 — Centered Graph Matrix & Graph-to-Polynomial Bridge:**
   - `centeredAdjMat`, `centeredAdjMatC`, `centeredAdjMatC_isComplexZeroFreeMat`,
   - `graphPmCount_eq_normPmPoly`, `real_log_normPmPoly_eq_re_logWB` (also proving `0 < graphPmCount F`).
2. **Part 2 — Connected Multigraph Homomorphism Bounds (`paper.tex` lines 732–738):**
   - `homWeight_eq_vertex_sum`, `homWeight_eq_zero_of_loop`,
   - `connected_multigraph_root_bound` (unified spanning-tree / farthest-vertex-peeling induction),
   - `homWeight_leaf_bound` (item (1): leaf-bearing `O(H)` and identically `0` when `B 1 = 0`),
   - `homWeight_excess_bound` (item (2): excess `O(k / r^2)`),
   - `homWeight_cycle_eq_trace`, `abs_trace_pow_le_trace_sq`, `abs_trace_pow_le_trace_fourth`
     (item (3): cycles `|tr B^v| ≤ k/r` and `≤ tr B^4` for `v ≥ 4`),
   - `norm_tildeL_le` and `norm_tildeL_high_le` (item (4): general & `q ≥ 4` cumulant bounds).
3. **Part 3 — Explicit Orders `i = 1, 2, 3` (`paper.tex` lines 739–750):**
   - `tildeL_one_eq`, `tildeL_two_eq`, `tildeL_three_approx` (exact 8-triangle bijection),
   - `trace_centeredAdjMat_sq_approx`.
4. **Part 4 — Deterministic Trace Bounds & Proposition 3.4 (`paper.tex` lines 662–679, 753):**
   - `prop_3_4_trace_B3_B4_bounds`: `tr B^3 = ((k-1)/k)^3 tr((F/r)^3) + O(1) ≥ -O(1)` and
     `tr B^4 = O(1 + tr((F/r)^4))` (proved cleanly via PSD square monotonicity `tr((A+B)^4) ≤ 8(tr A^4 + tr B^4)`),
   - `prop_3_4_direct_trace_nonreg` (`eq:direct-trace-nonreg`),
   - `prop_3_4_direct_trace_reg` (`eq:direct-trace-reg`).
-/

@[expose] public section

namespace StsE2E

open Finset Matrix

/-! ### Part 1: Centered Graph Matrix & Exact Graph-to-Polynomial Bridge -/

/-- The centered adjacency matrix `B := (1/k)(F/p - J + I)` with `p = r / (k - 1)`
    (`paper.tex` line 664). -/
noncomputable def centeredAdjMat {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b =>
    if a = b then 0
    else (((if F.Adj a b then (1 : ℝ) else 0) * ((k : ℝ) - 1) / r) - 1) / (k : ℝ)

/-- Complex cast of `centeredAdjMat F r`. -/
noncomputable def centeredAdjMatC {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  (centeredAdjMat F r).map Complex.ofReal

lemma centeredAdjMat_symm {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) :
    (centeredAdjMat F r)ᵀ = centeredAdjMat F r := by
  ext a b
  simp only [Matrix.transpose_apply, centeredAdjMat, Matrix.of_apply]
  by_cases hab : b = a
  · subst hab; simp
  · have hba : a ≠ b := fun h => hab h.symm
    have hadj : F.Adj b a ↔ F.Adj a b := F.adj_comm b a
    simp [hab, hba, hadj]

lemma centeredAdjMat_diag {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) (a : Fin k) :
    centeredAdjMat F r a a = 0 := by
  simp [centeredAdjMat]

lemma centeredAdjMatC_symm {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) :
    (centeredAdjMatC F r)ᵀ = centeredAdjMatC F r := by
  ext a b
  simp only [Matrix.transpose_apply, centeredAdjMatC, Matrix.map_apply]
  exact congrArg Complex.ofReal (congrFun (congrFun (centeredAdjMat_symm F r) a) b)

lemma centeredAdjMatC_diag {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) (a : Fin k) :
    centeredAdjMatC F r a a = 0 := by
  simp [centeredAdjMatC, centeredAdjMat_diag]

/-- Matrix representation `B = ((k - 1)/k)(F/r) + (1/k) I - (1/k) J` (`paper.tex` line 753). -/
lemma centeredAdjMat_eq_decomp {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (r : ℝ) :
    centeredAdjMat F r =
      (((k : ℝ) - 1) / (k : ℝ)) • (r⁻¹ • graphAdjMat F) +
        ((k : ℝ)⁻¹) • (1 : Matrix (Fin k) (Fin k) ℝ) -
        ((k : ℝ)⁻¹) • Matrix.of (fun _ _ : Fin k => (1 : ℝ)) := by
  ext a b
  simp only [centeredAdjMat, graphAdjMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    have _hna : ¬ F.Adj a a := F.loopless.irrefl a
    simp
  · simp only [hab, ↓reduceIte]
    split_ifs <;> ring

/-- Entrywise bound `|B a b| ≤ 1 / r` when `1 ≤ r ≤ k - 1`. -/
lemma centeredAdjMat_entry_le {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] {r : ℝ}
    (hr : 0 < r) (hrk : r ≤ (k : ℝ) - 1) (a b : Fin k) :
    |centeredAdjMat F r a b| ≤ 1 / r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  simp only [centeredAdjMat, Matrix.of_apply]
  split_ifs with hab hadj
  · rw [abs_zero]; positivity
  · have hnum : 0 ≤ (1 * ((k : ℝ) - 1) / r - 1) / (k : ℝ) := by
      have h1 : 1 ≤ ((k : ℝ) - 1) / r := (one_le_div hr).mpr hrk
      rw [one_mul]; exact div_nonneg (by linarith) hk_pos.le
    rw [abs_of_nonneg hnum]
    rw [div_le_div_iff₀ hk_pos hr]
    have h2 : (1 * ((k : ℝ) - 1) / r - 1) * r = (k : ℝ) - 1 - r := by
      field_simp [hr.ne']
    linarith
  · rw [zero_mul, zero_div, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos hk_pos]
    exact one_div_le_one_div_of_le hr (by linarith)

/-- Exact row sum `(B 1)_a = -((k - 1) / (k r)) * (r - deg_F(a))`. -/
lemma centeredAdjMat_rowSum_eq {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] {r : ℝ}
    (hr : r ≠ 0) (hk : (k : ℝ) ≠ 0) (a : Fin k) :
    (∑ b : Fin k, centeredAdjMat F r a b) =
      -(((k : ℝ) - 1) / ((k : ℝ) * r)) * (r - (F.degree a : ℝ)) := by
  have h1 : ∑ b : Fin k, centeredAdjMat F r a b =
      ∑ b ∈ Finset.univ.erase a, (((if F.Adj a b then (1 : ℝ) else 0) * ((k : ℝ) - 1) / r - 1) / (k : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), centeredAdjMat_diag, zero_add]
    refine Finset.sum_congr rfl fun b hb => by
      have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp [centeredAdjMat, hne]
  rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hdeg : ∑ b ∈ Finset.univ.erase a, (if F.Adj a b then (1 : ℝ) else 0) * ((k : ℝ) - 1) / r =
      (F.degree a : ℝ) * ((k : ℝ) - 1) / r := by
    have hsum : ∑ b ∈ Finset.univ.erase a, (if F.Adj a b then (1 : ℝ) else 0) = (F.degree a : ℝ) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase a).filter (fun b => F.Adj a b) = F.neighborFinset a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨(F.ne_of_adj h).symm, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    calc ∑ b ∈ Finset.univ.erase a, (if F.Adj a b then (1 : ℝ) else 0) * ((k : ℝ) - 1) / r
        = (∑ b ∈ Finset.univ.erase a, (if F.Adj a b then (1 : ℝ) else 0)) * (((k : ℝ) - 1) / r) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = (F.degree a : ℝ) * ((k : ℝ) - 1) / r := by rw [hsum]; ring
  have hcard : (∑ _b ∈ Finset.univ.erase a, (1 : ℝ)) = (k : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hk (by exact_mod_cast h))
    rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hdeg, hcard]
  field_simp [hr, hk]; ring

/-- Row `ℓ¹` norm bound `∑ b, |B a b| ≤ 2` whenever `deg_F(a) ≤ r ≤ k - 1`. -/
lemma centeredAdjMat_rowSum_abs_le {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] {r : ℝ}
    (hr : 0 < r) (hrk : r ≤ (k : ℝ) - 1) (a : Fin k) (hdeg : (F.degree a : ℝ) ≤ r) :
    (∑ b : Fin k, |centeredAdjMat F r a b|) ≤ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsplit : ∑ b : Fin k, |centeredAdjMat F r a b| =
      (∑ b ∈ Finset.univ.filter (fun b => F.Adj a b), |centeredAdjMat F r a b|) +
      (∑ b ∈ Finset.univ.filter (fun b => ¬ F.Adj a b), |centeredAdjMat F r a b|) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : ∑ b ∈ Finset.univ.filter (fun b => F.Adj a b), |centeredAdjMat F r a b| ≤ 1 := by
    calc ∑ b ∈ Finset.univ.filter (fun b => F.Adj a b), |centeredAdjMat F r a b|
        ≤ ∑ _b ∈ Finset.univ.filter (fun b => F.Adj a b), (1 / r) :=
          Finset.sum_le_sum fun b _ => centeredAdjMat_entry_le F hr hrk a b
      _ = (F.degree a : ℝ) / r := by
          rw [Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter (fun b => F.Adj a b)) =
            F.neighborFinset a by ext b; simp [SimpleGraph.mem_neighborFinset],
            SimpleGraph.card_neighborFinset_eq_degree]; ring
      _ ≤ 1 := (div_le_one hr).mpr hdeg
  have h2 : ∑ b ∈ Finset.univ.filter (fun b => ¬ F.Adj a b), |centeredAdjMat F r a b| ≤ 1 := by
    calc ∑ b ∈ Finset.univ.filter (fun b => ¬ F.Adj a b), |centeredAdjMat F r a b|
        ≤ ∑ _b ∈ Finset.univ.filter (fun b => ¬ F.Adj a b), (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hna : ¬ F.Adj a b := (Finset.mem_filter.mp hb).2
          simp only [centeredAdjMat, Matrix.of_apply, hna, ↓reduceIte, zero_mul, zero_div, zero_sub]
          split_ifs
          · rw [abs_zero]; positivity
          · rw [abs_div, abs_neg, abs_one, abs_of_pos hk_pos]
      _ ≤ ∑ _b : Fin k, (1 / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_pos.ne']
  linarith

/-- Complex operator norm of a real matrix cast to `ℂ` is bounded by its real `matOpNorm`. -/
lemma cMatOpNorm_ofReal_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    cMatOpNorm (A.map Complex.ofReal) ≤ matOpNorm A := by
  refine cMatOpNorm_le_of_mulVec _ (matOpNorm_nonneg A) fun z => ?_
  have hmul : ∀ v : Fin k → ℝ, ∑ i : Fin k, (∑ j : Fin k, A i j * v j) ^ 2 ≤
      (matOpNorm A) ^ 2 * ∑ j : Fin k, (v j) ^ 2 := by
    intro v
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 v)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hlhs : ∑ i : Fin k, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 v)) i‖ ^ 2 =
        ∑ i : Fin k, (∑ j : Fin k, A i j * v j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(A.mulVec v) i‖ ^ 2 = _
      simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hrhs : ∑ j : Fin k, ‖(WithLp.toLp 2 v) j‖ ^ 2 = ∑ j : Fin k, (v j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs, ← matOpNorm_eq_toEuclideanCLM] at hsq
    exact hsq
  have hre : ∑ i : Fin k, (((A.map Complex.ofReal).mulVec z) i).re ^ 2 ≤
      (matOpNorm A) ^ 2 * ∑ j : Fin k, (z j).re ^ 2 := by
    have heq : ∀ i : Fin k, (((A.map Complex.ofReal).mulVec z) i).re = ∑ j : Fin k, A i j * (z j).re := by
      intro i; simp [Matrix.mulVec, dotProduct, Complex.mul_re]
    simp_rw [heq]; exact hmul (fun j => (z j).re)
  have him : ∑ i : Fin k, (((A.map Complex.ofReal).mulVec z) i).im ^ 2 ≤
      (matOpNorm A) ^ 2 * ∑ j : Fin k, (z j).im ^ 2 := by
    have heq : ∀ i : Fin k, (((A.map Complex.ofReal).mulVec z) i).im = ∑ j : Fin k, A i j * (z j).im := by
      intro i; simp [Matrix.mulVec, dotProduct, Complex.mul_im]
    simp_rw [heq]; exact hmul (fun j => (z j).im)
  have hsq_tot : cVecNorm ((A.map Complex.ofReal).mulVec z) ^ 2 ≤ (matOpNorm A * cVecNorm z) ^ 2 := by
    have h1 : ∀ w : Fin k → ℂ, cVecNorm w ^ 2 = ∑ i : Fin k, ((w i).re ^ 2 + (w i).im ^ 2) := fun w => by
      unfold cVecNorm cVecNormSq
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [mul_pow, h1, h1, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
    linarith
  have hrhs_nn : 0 ≤ matOpNorm A * cVecNorm z := mul_nonneg (matOpNorm_nonneg A) (Real.sqrt_nonneg _)
  have hlhs_nn : 0 ≤ cVecNorm ((A.map Complex.ofReal).mulVec z) := Real.sqrt_nonneg _
  nlinarith

/-- Centered adjacency matrix satisfies `IsComplexZeroFreeMat` under Proposition 3.4 hypotheses. -/
lemma centeredAdjMatC_isComplexZeroFreeMat {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {r H Δ₀ C₁ : ℝ} (hr : 0 < r) (hrk : r ≤ (k : ℝ) - 1) (hH : 0 ≤ H)
    (_hΔ₀ : 0 ≤ Δ₀) (_hC₁ : 0 ≤ C₁)
    (hdeg_le : ∀ v : Fin k, (F.degree v : ℝ) ≤ r)
    (hdeg_ge : ∀ v : Fin k, r - (F.degree v : ℝ) ≤ Δ₀)
    (hD_def : ∑ v : Fin k, (r - (F.degree v : ℝ)) ≤ C₁ * H * r)
    (hop : matOpNorm (centeredAdjMat F r) ≤ 2 * r ^ (-(1 / 3 : ℝ))) :
    IsComplexZeroFreeMat (centeredAdjMatC F r) r H (max 1 (max Δ₀ C₁)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set C0 : ℝ := max 1 (max Δ₀ C₁)
  have h1C : 1 ≤ C0 := le_max_left _ _
  have hΔC : Δ₀ ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCC : C₁ ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
  refine
    { symm := centeredAdjMatC_symm F r
      diag_zero := centeredAdjMatC_diag F r
      opNorm_le := (cMatOpNorm_ofReal_le _).trans (hop.trans (by
        have : 0 ≤ r ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hr.le _
        linarith))
      rowSum_le := fun a => by
        have h := centeredAdjMat_rowSum_abs_le F hr hrk a (hdeg_le a)
        have hrew : (∑ b : Fin k, ‖centeredAdjMatC F r a b‖) = ∑ b : Fin k, |centeredAdjMat F r a b| :=
          Finset.sum_congr rfl fun b _ => by simp [centeredAdjMatC, Real.norm_eq_abs]
        rw [hrew]; linarith
      entry_le := fun a b => by
        simp only [centeredAdjMatC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
        exact (centeredAdjMat_entry_le F hr hrk a b).trans (div_le_div_of_nonneg_right h1C hr.le)
      rowSum_inf_le := fun a => by
        have hrew : (∑ b : Fin k, centeredAdjMatC F r a b) = ((∑ b : Fin k, centeredAdjMat F r a b : ℝ) : ℂ) := by
          simp [centeredAdjMatC]
        have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, centeredAdjMat_rowSum_eq F hr.ne' hk_pos.ne' a,
          abs_mul, abs_neg, abs_of_nonneg (div_nonneg hk1_nn (mul_pos hk_pos hr).le),
          abs_of_nonneg (sub_nonneg.mpr (hdeg_le a))]
        have hfrac : ((k : ℝ) - 1) / ((k : ℝ) * r) ≤ 1 / r := by
          rw [div_le_div_iff₀ (mul_pos hk_pos hr) hr]; nlinarith
        calc ((k : ℝ) - 1) / ((k : ℝ) * r) * (r - (F.degree a : ℝ))
            ≤ (1 / r) * Δ₀ := mul_le_mul hfrac (hdeg_ge a) (sub_nonneg.mpr (hdeg_le a)) (by positivity)
          _ = Δ₀ / r := by ring
          _ ≤ C0 / r := div_le_div_of_nonneg_right hΔC hr.le
      rowSum_l1_le := by
        have hrew : (∑ a : Fin k, ‖∑ b : Fin k, centeredAdjMatC F r a b‖) =
            (((k : ℝ) - 1) / ((k : ℝ) * r)) * ∑ a : Fin k, (r - (F.degree a : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : (∑ b : Fin k, centeredAdjMatC F r a b) = ((∑ b : Fin k, centeredAdjMat F r a b : ℝ) : ℂ) := by
            simp [centeredAdjMatC]
          have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
          rw [h1, Complex.norm_real, Real.norm_eq_abs, centeredAdjMat_rowSum_eq F hr.ne' hk_pos.ne' a,
            abs_mul, abs_neg, abs_of_nonneg (div_nonneg hk1_nn (mul_pos hk_pos hr).le),
            abs_of_nonneg (sub_nonneg.mpr (hdeg_le a))]
        rw [hrew]
        have hfrac : ((k : ℝ) - 1) / ((k : ℝ) * r) ≤ 1 / r := by
          rw [div_le_div_iff₀ (mul_pos hk_pos hr) hr]; nlinarith
        have hsum_nn : 0 ≤ ∑ a : Fin k, (r - (F.degree a : ℝ)) :=
          Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hdeg_le a)
        calc (((k : ℝ) - 1) / ((k : ℝ) * r)) * ∑ a : Fin k, (r - (F.degree a : ℝ))
            ≤ (1 / r) * (C₁ * H * r) := mul_le_mul hfrac hD_def hsum_nn (by positivity)
          _ = C₁ * H := by field_simp [hr.ne']
          _ ≤ C0 * (H + 1) := by nlinarith }

/-- Exact perfect-matching count of the complete graph `K_{2m}` equals `(2m - 1)!!`. -/
lemma graphPmCount_top_eq_doubleFactorial (m : ℕ) :
    graphPmCount (⊤ : SimpleGraph (Fin (2 * m))) = ∏ j ∈ Finset.range m, (2 * j + 1) := by
  unfold graphPmCount
  rw [← card_isPerfectMatchingOn_even m (Finset.univ : Finset (Fin (2 * m)))
    (by simp)]
  symm
  refine Finset.card_bij (fun S hS => (pmEdges_surjective S (Finset.mem_filter.mp hS).2).choose) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1 := (pmEdges_surjective S₁ (Finset.mem_filter.mp hS₁).2).choose_spec
    have h2 := (pmEdges_surjective S₂ (Finset.mem_filter.mp hS₂).2).choose_spec
    rw [← h1, ← h2, hEq]
  · intro M _
    refine ⟨pmEdges M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pmEdges_isPerfectMatchingOn M⟩, ?_⟩
    exact pmEdges_injective (pmEdges_surjective (pmEdges M) (pmEdges_isPerfectMatchingOn M)).choose_spec

/-- **Exact graph-to-polynomial identity (`paper.tex` line 682)**:
    for even `k = 2m` (`m ≥ 1`), `F : SimpleGraph (Fin (2m))`, `r > 0`, and `p = r / (2m - 1)`:
    `(graphPmCount F : ℂ) = (2m - 1)!! * p^m * normPmPoly (centeredAdjMatC F r) 1`. -/
lemma graphPmCount_eq_normPmPoly {m : ℕ} (hm : 1 ≤ m)
    (F : SimpleGraph (Fin (2 * m))) [DecidableRel F.Adj] {r : ℝ} (hr : 0 < r) :
    (graphPmCount F : ℂ) =
      ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℂ) *
        (((r / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ) *
        normPmPoly (centeredAdjMatC F r) 1 := by
  let k : ℕ := 2 * m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htop_eq := graphPmCount_top_eq_doubleFactorial m
  have htop_pos : 0 < graphPmCount (⊤ : SimpleGraph (Fin k)) := by
    dsimp [k]; rw [htop_eq]; exact Finset.prod_pos fun j _ => by omega
  have htop_ne : (graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ) ≠ 0 := by exact_mod_cast htop_pos.ne'
  unfold normPmPoly
  rw [show (∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) = graphPmCount (⊤ : SimpleGraph (Fin k)) from htop_eq.symm]
  have hcancel : (graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ) *
      (((r / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ) *
      ((graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ)⁻¹ *
        ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
          ∏ e ∈ pmEdges M, (1 + 1 * (k : ℂ) * symMatEntry (centeredAdjMatC F r) e)) =
      ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
        ∏ e ∈ pmEdges M, (((r / ((2 * m - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (1 + 1 * (k : ℂ) * symMatEntry (centeredAdjMatC F r) e)) := by
    rw [show (graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ) * (((r / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ) *
        ((graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ)⁻¹ * _) =
        (((r / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ) *
        ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
          ∏ e ∈ pmEdges M, (1 + 1 * (k : ℂ) * symMatEntry (centeredAdjMatC F r) e) by
      field_simp [htop_ne]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hcard_pm : (pmEdges M).card = m := by
      have h1 := card_matchingVerts (pmEdges_isPerfectMatchingOn M).1
      rw [(pmEdges_isPerfectMatchingOn M).2, Finset.card_univ, Fintype.card_fin] at h1
      dsimp [k] at h1; omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_pm, Complex.ofReal_pow]
  rw [hcancel]
  -- Evaluate each edge factor: p * (1 + k * B_e) = 1_{F.Adj e}!
  classical
  have hedge : ∀ (M : PerfectMatching (⊤ : SimpleGraph (Fin k))) (e : Sym2 (Fin k)), e ∈ pmEdges M →
      (((r / ((2 * m - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (1 + 1 * (k : ℂ) * symMatEntry (centeredAdjMatC F r) e)) =
      if e.lift ⟨fun a b => F.Adj a b, fun a b => propext (F.adj_comm a b)⟩ then (1 : ℂ) else 0 := by
    intro M e he
    have hnd : ¬ e.IsDiag := (pmEdges_isPerfectMatchingOn M).1.1 e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hnd (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      rw [symMatEntry_mk_of_symm (centeredAdjMatC_symm F r) a b]
      simp only [centeredAdjMatC, centeredAdjMat, Matrix.map_apply, Matrix.of_apply, hab, ↓reduceIte,
        Sym2.lift_mk]
      have hcast_k1 : ((2 * m - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      by_cases hadj : F.Adj a b
      · simp only [hadj, ↓reduceIte]
        have hreal : (r / ((2 * m - 1 : ℕ) : ℝ)) *
            (1 + (k : ℝ) * ((1 * ((k : ℝ) - 1) / r - 1) / (k : ℝ))) = 1 := by
          rw [hcast_k1]; field_simp [hk_pos.ne', hr.ne', show (k : ℝ) - 1 ≠ 0 by rw [← hcast_k1]; exact hk1_pos.ne']; ring
        have hC := congrArg Complex.ofReal hreal
        dsimp only [k] at hC ⊢
        simpa [one_mul] using hC
      · simp only [hadj, ↓reduceIte]
        have hreal : (r / ((2 * m - 1 : ℕ) : ℝ)) *
            (1 + (k : ℝ) * ((0 * ((k : ℝ) - 1) / r - 1) / (k : ℝ))) = 0 := by
          field_simp [hk_pos.ne']; ring
        have hC := congrArg Complex.ofReal hreal
        dsimp only [k] at hC ⊢
        simpa [one_mul] using hC
  have hsum_ind : ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
      ∏ e ∈ pmEdges M, (((r / ((2 * m - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (1 + 1 * (k : ℂ) * symMatEntry (centeredAdjMatC F r) e)) =
      ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
        if ∀ x : Fin k, F.Adj x (M.mate x) then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.prod_congr rfl (hedge M)]
    by_cases hall : ∀ x : Fin k, F.Adj x (M.mate x)
    · split_ifs
      refine Finset.prod_eq_one fun e he => ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      simp [hall x]
    · split_ifs
      push Not at hall
      obtain ⟨x, hx⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩) ?_
      simp [hx]
  rw [hsum_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Biject PerfectMatching F with {M : PerfectMatching ⊤ | ∀ x, F.Adj x (M.mate x)}!
  congr 1
  unfold graphPmCount
  refine Finset.card_bij (fun (M : PerfectMatching F) _ =>
    { mate := M.mate, involutive := M.involutive, adj := fun x => (M.ne_self x).symm }) ?_ ?_ ?_
  · intro M _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩
  · intro M₁ _ M₂ _ hEq
    have hm : M₁.mate = M₂.mate :=
      congrArg (fun M : PerfectMatching (⊤ : SimpleGraph (Fin k)) => M.mate) hEq
    exact PerfectMatching.ext hm
  · intro M hM
    have hadj := (Finset.mem_filter.mp hM).2
    exact ⟨{ mate := M.mate, involutive := M.involutive, adj := hadj }, Finset.mem_univ _, by ext x; rfl⟩

/-- If `B = B_R.map Complex.ofReal` is real and `normPmPoly B` is nonvanishing on `closedBall 0 R_w`
    with `1 ≤ R_w` and `Complex.exp (logWB t) = normPmPoly B t`, then `normPmPoly B 1` is real
    and strictly positive, and `Real.log ((normPmPoly B 1).re) = (logWB 1).re`. -/
lemma real_log_normPmPoly_eq_re_logWB {k : ℕ} (B_R : Matrix (Fin k) (Fin k) ℝ)
    {R_w : ℝ} (hRw : 1 ≤ R_w)
    (hW_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) R_w, normPmPoly (B_R.map Complex.ofReal) t ≠ 0)
    (logWB : ℂ → ℂ)
    (hW_exp : ∀ t ∈ Metric.closedBall (0 : ℂ) R_w, Complex.exp (logWB t) = normPmPoly (B_R.map Complex.ofReal) t)
    (hW0 : normPmPoly (B_R.map Complex.ofReal) 0 = 1) :
    (normPmPoly (B_R.map Complex.ofReal) 1).im = 0 ∧
    0 < (normPmPoly (B_R.map Complex.ofReal) 1).re ∧
    Real.log (normPmPoly (B_R.map Complex.ofReal) 1).re = (logWB 1).re := by
  let B := B_R.map Complex.ofReal
  have hreal_on : ∀ t : ℝ, (normPmPoly B (t : ℂ)).im = 0 := by
    intro t
    have hsym_real : ∀ e : Sym2 (Fin k), (symMatEntry B e).im = 0 := fun e => by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [symMatEntry, B, Matrix.map_apply]
        norm_cast
    have hprod_im : ∀ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
        (∏ e ∈ pmEdges M, (1 + (t : ℂ) * (k : ℂ) * symMatEntry B e)).im = 0 := fun M => by
      have hfactor : ∀ e ∈ pmEdges M, ∃ r : ℝ, (1 + (t : ℂ) * (k : ℂ) * symMatEntry B e) = (r : ℂ) := fun e _ => by
        refine ⟨1 + t * (k : ℝ) * (symMatEntry B e).re, ?_⟩
        apply Complex.ext
        · simp [Complex.mul_re, hsym_real e]
        · simp [Complex.mul_im, hsym_real e]
      have hpr : ∃ r : ℝ, (∏ e ∈ pmEdges M, (1 + (t : ℂ) * (k : ℂ) * symMatEntry B e)) = (r : ℂ) := by
        refine ⟨∏ e ∈ pmEdges M, (1 + t * (k : ℝ) * (symMatEntry B e).re), ?_⟩
        push_cast
        refine Finset.prod_congr rfl fun e _ => ?_
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hsym_real e]
      obtain ⟨r, hr⟩ := hpr
      rw [hr, Complex.ofReal_im]
    unfold normPmPoly
    have hsum_im : (∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
        ∏ e ∈ pmEdges M, (1 + (t : ℂ) * (k : ℂ) * symMatEntry B e)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun M _ => hprod_im M
    have hinv_im : ((graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [Complex.mul_im, hinv_im, hsum_im]; ring
  -- By IVT on [0, 1], since Re(normPmPoly B t) is continuous, nonzero on [0, 1], and 1 at t = 0, it stays > 0!
  let f : ℝ → ℝ := fun t => (normPmPoly B (t : ℂ)).re
  have hf_cont : Continuous f := by
    have hW_cont : Continuous (normPmPoly B) := by unfold normPmPoly; fun_prop
    exact Complex.continuous_re.comp (hW_cont.comp Complex.continuous_ofReal)
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h0 => by
    have ht_mem : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) R_w := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    exact hW_ne (t : ℂ) ht_mem (Complex.ext (by simpa [f] using h0) (by simpa using hreal_on t))
  have hf0 : f 0 = 1 := by dsimp [f, B]; rw [hW0]; rfl
  have hf1_pos : 0 < f 1 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · exact hf_ne 1 ⟨zero_le_one, le_rfl⟩ h0
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hneg.le, by linarith⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0_mem
      exact hf_ne c hc hfc
  have h1_mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) R_w := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]; exact hRw
  have him1 : (normPmPoly B 1).im = 0 := by simpa using hreal_on 1
  have hre1 : 0 < (normPmPoly B 1).re := by simpa [f] using hf1_pos
  refine ⟨him1, hre1, ?_⟩
  have hnorm_eq : ‖normPmPoly B 1‖ = (normPmPoly B 1).re := by
    have h1eq : normPmPoly B 1 = Complex.ofReal (normPmPoly B 1).re :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [him1, Complex.ofReal_im])
    conv_lhs => rw [h1eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hre1.le]
  have hexp_eq : Real.exp (logWB 1).re = (normPmPoly B 1).re := by
    rw [← Complex.norm_exp, hW_exp 1 h1_mem, hnorm_eq]
  rw [← hexp_eq, Real.log_exp]

/-! ### Part 2: Connected Multigraph Homomorphism Bounds (`paper.tex` lines 732–738) -/

/-- Express `homWeight B π` directly as a sum over vertex assignments `ψ : π.parts → Fin k`. -/
lemma homWeight_eq_vertex_sum {k q : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (π : Finpartition (Finset.univ : Finset (Fin q × Fin 2))) :
    homWeight B π =
      ∑ ψ : {U // U ∈ π.parts} → Fin k,
        ∏ m : Fin q, B (ψ ⟨π.part (m, 0), π.part_mem.mpr (Finset.mem_univ _)⟩)
          (ψ ⟨π.part (m, 1), π.part_mem.mpr (Finset.mem_univ _)⟩) := by
  classical
  unfold homWeight
  rw [← Finset.sum_filter]
  let lift : ({U // U ∈ π.parts} → Fin k) → (Fin q × Fin 2 → Fin k) :=
    fun ψ x => ψ ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩
  symm
  refine Finset.sum_bij (fun ψ _ => lift ψ) ?_ ?_ ?_ ?_
  · intro ψ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun U hU x hx y hy => ?_⟩
    dsimp [lift]
    have hx' : π.part x = U := finpart_part_eq_of_mem π hU hx
    have hy' : π.part y = U := finpart_part_eq_of_mem π hU hy
    congr 1; exact Subtype.ext (hx'.trans hy'.symm)
  · intro ψ₁ _ ψ₂ _ hEq
    funext ⟨U, hU⟩
    have hne : U.Nonempty := finpart_nonempty π hU
    obtain ⟨x, hx⟩ := hne
    have hpx : π.part x = U := finpart_part_eq_of_mem π hU hx
    have hx_eq := congrFun hEq x
    dsimp [lift] at hx_eq
    have hsub : (⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩ : {U // U ∈ π.parts}) = ⟨U, hU⟩ :=
      Subtype.ext hpx
    rwa [hsub] at hx_eq
  · intro φ hφ
    have hresp := (Finset.mem_filter.mp hφ).2
    let ψ : {U // U ∈ π.parts} → Fin k := fun U =>
      φ (finpart_nonempty π U.2).choose
    refine ⟨ψ, Finset.mem_univ _, ?_⟩
    funext x
    dsimp [lift, ψ]
    have hU := π.part_mem.mpr (Finset.mem_univ x)
    have hch := (finpart_nonempty π hU).choose_spec
    exact hresp (π.part x) hU _ hch x (π.mem_part (Finset.mem_univ x))
  · intro ψ _; rfl

/-- If `π` has any self-loop (`π.part (m, 0) = π.part (m, 1)`), then `homWeight B π = 0`. -/
lemma homWeight_eq_zero_of_loop {k q : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_diag : ∀ a, B a a = 0)
    (π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)))
    (m₀ : Fin q) (hloop : π.part (m₀, 0) = π.part (m₀, 1)) :
    homWeight B π = 0 := by
  rw [homWeight_eq_vertex_sum]
  refine Finset.sum_eq_zero fun ψ _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
  have hsub : (⟨π.part (m₀, 0), π.part_mem.mpr (Finset.mem_univ _)⟩ : {U // U ∈ π.parts}) =
      ⟨π.part (m₀, 1), π.part_mem.mpr (Finset.mem_univ _)⟩ := Subtype.ext hloop
  rw [hsub, hB_diag]

/-- Unified spanning-tree / farthest-vertex-peeling bound for ANY connected finite multigraph:
    for a finite vertex set `V` with root `r₀ : V`, nonnegative root weight `w : Fin k → ℝ`,
    and finite edge index set `E` with endpoints `u, v : E → V` forming a connected graph on `V`,
    if `‖B a b‖ ≤ M_entry` and `∀ a, ∑ b, ‖B a b‖ ≤ M_row` (with `Bᵀ = B` and `0 ≤ M_entry ≤ 1`,
    `0 ≤ M_row`), then
    `∑ ψ : V → Fin k, w (ψ r₀) * ∏ e : E, ‖B (ψ (u e)) (ψ (v e))‖ ≤ (∑ a, w a) * M_row ^ (|V| - 1) * M_entry ^ (|E| - (|V| - 1))`. -/
lemma connected_multigraph_root_bound {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) {M_row M_entry : ℝ} (hMr : 0 ≤ M_row) (hMe_nn : 0 ≤ M_entry)
    (hrow : ∀ a : Fin k, (∑ b : Fin k, ‖B a b‖) ≤ M_row)
    (hentry : ∀ a b : Fin k, ‖B a b‖ ≤ M_entry)
    (w : Fin k → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∀ (n : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (_hcardV : Fintype.card V = n) (r₀ : V) (u v : E → V),
      (∀ x : V, Relation.ReflTransGen
        (fun a b : V => ∃ e : E, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)) r₀ x) →
      (∑ ψ : V → Fin k, w (ψ r₀) * ∏ e : E, ‖B (ψ (u e)) (ψ (v e))‖) ≤
        (∑ a : Fin k, w a) * M_row ^ (n - 1) * M_entry ^ (Fintype.card E - (n - 1)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ hcardV r₀ _ _ _
    exact ((Fintype.card_pos_iff.mpr ⟨r₀⟩).ne' hcardV).elim
  | succ m ih =>
    intro V E _ _ _ _ hcardV r₀ u v hconn
    classical
    let adj : V → V → Prop := fun a b => ∃ e : E, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)
    by_cases hm0 : m = 0
    · -- Base case |V| = 1: every vertex equals r₀!
      subst hm0
      have huniq : ∀ x : V, x = r₀ := fun x =>
        Fintype.card_le_one_iff.mp (le_of_eq hcardV) x r₀
      have hrew : (∑ ψ : V → Fin k, w (ψ r₀) * ∏ e : E, ‖B (ψ (u e)) (ψ (v e))‖) =
          ∑ a : Fin k, w a * ∏ _e : E, ‖B a a‖ := by
        refine Fintype.sum_equiv
          { toFun := fun ψ => ψ r₀
            invFun := fun a _ => a
            left_inv := fun ψ => funext fun x => by rw [huniq x]
            right_inv := fun _ => rfl } _ _ fun ψ => ?_
        congr 1; refine Finset.prod_congr rfl fun e _ => ?_
        change ‖B (ψ (u e)) (ψ (v e))‖ = ‖B (ψ r₀) (ψ r₀)‖
        rw [huniq (u e), huniq (v e)]
      rw [hrew]
      simp only [Nat.add_sub_cancel, pow_zero, mul_one, Nat.sub_zero]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hw a)
      calc ∏ _e : E, ‖B a a‖ ≤ ∏ _e : E, M_entry := by
            gcongr with _ _; exact hentry a a
        _ = M_entry ^ Fintype.card E := by rw [Finset.prod_const, Finset.card_univ]
    · -- Inductive step |V| = m + 1 ≥ 2: pick vertex x_max ≠ r₀ of MAXIMUM graph distance from r₀!
      have hm_pos : 1 ≤ m := by omega
      -- Define distance d(x) := minimal length of an adj-walk from r₀ to x!
      have hreach_len : ∀ x : V, ∃ d : ℕ, ∃ p : Fin (d + 1) → V,
          p 0 = r₀ ∧ p ⟨d, Nat.lt_succ_self d⟩ = x ∧ ∀ i : Fin d, adj (p i.castSucc) (p i.succ) := by
        intro x
        induction hconn x with
        | refl => exact ⟨0, fun _ => r₀, rfl, rfl, fun i => Fin.elim0 i⟩
        | @tail b c _ hbc ihb =>
          obtain ⟨d, p, hp0, hpd, hstep⟩ := ihb
          refine ⟨d + 1, fun i => if h : i.1 ≤ d then p ⟨i.1, Nat.lt_succ_of_le h⟩ else c, ?_, ?_, ?_⟩
          · simp [hp0]
          · simp
          · intro i
            by_cases hi : i.1 < d
            · have h1 : i.castSucc.1 ≤ d := by simp; omega
              have h2 : i.succ.1 ≤ d := by simp; omega
              simp only [h1, h2, ↓reduceDIte]
              exact hstep ⟨i.1, hi⟩
            · have hi_eq : i.1 = d := by omega
              have h1 : i.castSucc.1 ≤ d := by simp; omega
              have h2 : ¬ i.succ.1 ≤ d := by simp; omega
              simp only [h1, h2, ↓reduceDIte]
              have heq : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
                Fin.ext (by simp [hi_eq])
              rw [heq, hpd]; exact hbc
      let distV : V → ℕ := fun x => Nat.find (hreach_len x)
      have hdist_spec : ∀ x : V, ∃ p : Fin (distV x + 1) → V,
          p 0 = r₀ ∧ p ⟨distV x, Nat.lt_succ_self _⟩ = x ∧
          ∀ i : Fin (distV x), adj (p i.castSucc) (p i.succ) := fun x => Nat.find_spec (hreach_len x)
      have hdist_min : ∀ (x : V) (d : ℕ) (p : Fin (d + 1) → V),
          p 0 = r₀ → p ⟨d, Nat.lt_succ_self d⟩ = x → (∀ i : Fin d, adj (p i.castSucc) (p i.succ)) →
          distV x ≤ d := fun x d p h0 hd hs => Nat.find_min' (hreach_len x) ⟨p, h0, hd, hs⟩
      have hdist0 : distV r₀ = 0 :=
        Nat.eq_zero_of_le_zero (hdist_min r₀ 0 (fun _ => r₀) rfl rfl (fun i => Fin.elim0 i))
      have hdist_pos : ∀ x : V, x ≠ r₀ → 1 ≤ distV x := fun x hx => by
        by_contra h0; push Not at h0
        have hd0 : distV x = 0 := by omega
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec x
        have heq : (⟨distV x, Nat.lt_succ_self _⟩ : Fin (distV x + 1)) = 0 := Fin.ext hd0
        exact hx (hpd.symm.trans ((congrArg p heq).trans hp0))
      -- Pick x_max maximizing distV over V!
      obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) distV ⟨r₀, Finset.mem_univ r₀⟩
      have hxmax_ne : x_max ≠ r₀ := by
        intro hEq
        have hgt : ∃ y : V, y ≠ r₀ := by
          by_contra hall; push Not at hall
          have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
          omega
        obtain ⟨y, hy⟩ := hgt
        have := hx_max y (Finset.mem_univ y)
        rw [hEq, hdist0] at this
        have := hdist_pos y hy
        omega
      -- Every vertex y ≠ x_max has a shortest path from r₀ that NEVER visits x_max!
      let V' := {y : V // y ≠ x_max}
      let E_inc : Finset E := Finset.univ.filter (fun e => u e = x_max ∨ v e = x_max)
      let E' := {e : E // e ∉ E_inc}
      have hV'_card : Fintype.card V' = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardV]; omega
      let r₀' : V' := ⟨r₀, hxmax_ne.symm⟩
      let u' : E' → V' := fun e => ⟨u e.1, fun h => e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)⟩
      let v' : E' → V' := fun e => ⟨v e.1, fun h => e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)⟩
      have hconn' : ∀ y : V', Relation.ReflTransGen
          (fun a b : V' => ∃ e : E', (u' e = a ∧ v' e = b) ∨ (u' e = b ∧ v' e = a)) r₀' y := by
        intro ⟨y, hy_ne⟩
        obtain ⟨p, hp0, hpd, hstep⟩ := hdist_spec y
        -- Prove p j ≠ x_max for every j : Fin (distV y + 1)!
        have hp_ne : ∀ j : Fin (distV y + 1), p j ≠ x_max := by
          intro j hEq
          by_cases hlast : j.1 = distV y
          · have : j = ⟨distV y, Nat.lt_succ_self _⟩ := Fin.ext hlast
            rw [this, hpd] at hEq; exact hy_ne hEq
          · have hlt : j.1 < distV y := by omega
            have hle_j : distV x_max ≤ j.1 :=
              hdist_min x_max j.1 (fun t => p ⟨t.1, by omega⟩) (by simpa using hp0)
                (by simpa using hEq) (fun t => hstep ⟨t.1, by omega⟩)
            have hmax_y := hx_max y (Finset.mem_univ y)
            omega
        -- Induct along j = 0, ..., distV y!
        have hwalk : ∀ (j : ℕ) (hj : j < distV y + 1),
            Relation.ReflTransGen
              (fun a b : V' => ∃ e : E', (u' e = a ∧ v' e = b) ∨ (u' e = b ∧ v' e = a))
              r₀' ⟨p ⟨j, hj⟩, hp_ne ⟨j, hj⟩⟩ := by
          intro j
          induction j with
          | zero =>
            intro hj
            have hsub : (⟨p ⟨0, hj⟩, hp_ne ⟨0, hj⟩⟩ : V') = r₀' := Subtype.ext hp0
            rw [hsub]
          | succ j ihj =>
            intro hj
            have hprev := ihj (by omega)
            obtain ⟨e, he⟩ := hstep ⟨j, by omega⟩
            have he_not : e ∉ E_inc := by
              intro hmem
              rcases (Finset.mem_filter.mp hmem).2 with hu | hv
              · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hp_ne ⟨j, by omega⟩ (h1.symm.trans hu)
                · exact hp_ne ⟨j + 1, hj⟩ (h1.symm.trans hu)
              · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hp_ne ⟨j + 1, hj⟩ (h2.symm.trans hv)
                · exact hp_ne ⟨j, by omega⟩ (h2.symm.trans hv)
            refine Relation.ReflTransGen.tail hprev ⟨⟨e, he_not⟩, ?_⟩
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        have hfin := hwalk (distV y) (Nat.lt_succ_self _)
        have hsub : (⟨p ⟨distV y, Nat.lt_succ_self _⟩, hp_ne ⟨distV y, Nat.lt_succ_self _⟩⟩ : V') = ⟨y, hy_ne⟩ :=
          Subtype.ext hpd
        rwa [hsub] at hfin
      -- There is at least one edge e₀ ∈ E_inc connecting x_max to some neighbor y₀ ≠ x_max!
      have hex_edge : ∃ e₀ ∈ E_inc, ∃ y₀ : V',
          (u e₀ = x_max ∧ v e₀ = y₀.1) ∨ (u e₀ = y₀.1 ∧ v e₀ = x_max) := by
        obtain ⟨p, hp0, hpd, hstep⟩ := hdist_spec x_max
        have hd_pos : 1 ≤ distV x_max := hdist_pos x_max hxmax_ne
        let idx : Fin (distV x_max) := ⟨distV x_max - 1, by omega⟩
        obtain ⟨e₀, he₀⟩ := hstep idx
        have hsucc_eq : p idx.succ = x_max := by
          have : idx.succ = ⟨distV x_max, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp [idx]; omega)
          rw [this, hpd]
        have hprev_ne : p idx.castSucc ≠ x_max := by
          intro hEq
          have hle := hdist_min x_max (distV x_max - 1) (fun t => p ⟨t.1, by omega⟩)
            (by simpa using hp0) (by simpa [idx] using hEq) (fun t => hstep ⟨t.1, by omega⟩)
          omega
        rw [hsucc_eq] at he₀
        refine ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inr h; exact Or.inl h]⟩,
          ⟨p idx.castSucc, hprev_ne⟩, ?_⟩
        rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      obtain ⟨e₀, he₀_inc, y₀, he₀_ends⟩ := hex_edge
      -- Factor sum over ψ : V → Fin k into (ψ' : V' → Fin k) × (a : Fin k) via Equiv!
      let eSplit : (V → Fin k) ≃ ((V' → Fin k) × Fin k) :=
        { toFun := fun ψ => (fun y => ψ y.1, ψ x_max)
          invFun := fun p x => if h : x = x_max then p.2 else p.1 ⟨x, h⟩
          left_inv := fun ψ => funext fun x => by by_cases h : x = x_max <;> simp [h]
          right_inv := fun ⟨ψ', a⟩ => by
            ext x
            · simp [x.2]
            · simp }
      have hcard_E_split : Fintype.card E = Fintype.card E' + E_inc.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
        have hle : E_inc.card ≤ Fintype.card E := Finset.card_le_univ E_inc
        omega
      have hE_inc_pos : 1 ≤ E_inc.card := Finset.card_pos.mpr ⟨e₀, he₀_inc⟩
      -- Every connected graph on m vertices has at least m - 1 edges:
      have hE'_ge : m - 1 ≤ Fintype.card E' := by
        have hgrow : ∀ (t : ℕ), t ≤ m →
            ∃ (S : Finset V') (T : Finset E'), S.card = t ∧ T.card = t - 1 ∧
              (∀ e ∈ T, u' e ∈ S ∧ v' e ∈ S) ∧ (t = 0 ∨ r₀' ∈ S) := by
          intro t
          induction t with
          | zero => intro _; exact ⟨∅, ∅, rfl, rfl, by simp, Or.inl rfl⟩
          | succ t iht =>
            intro htm
            by_cases ht0 : t = 0
            · subst ht0; exact ⟨{r₀'}, ∅, by simp, by simp, by simp, Or.inr (by simp)⟩
            · obtain ⟨S, T, hSc, hTc, hTS, hSr⟩ := iht (by omega)
              have hrS : r₀' ∈ S := hSr.resolve_left ht0
              have hlt : S.card < Fintype.card V' := by omega
              obtain ⟨z, hz_not⟩ : ∃ z : V', z ∉ S := by
                by_contra hall; push Not at hall
                have hsub : Finset.univ ⊆ S := fun z _ => hall z
                have := Finset.card_le_card hsub
                rw [Finset.card_univ] at this; omega
              have hcross : ∃ e : E', ∃ w : V', w ∉ S ∧
                  ((u' e ∈ S ∧ v' e = w) ∨ (v' e ∈ S ∧ u' e = w)) := by
                have hstep_cross : ∀ b : V',
                    Relation.ReflTransGen (fun a b : V' => ∃ e : E', (u' e = a ∧ v' e = b) ∨ (u' e = b ∧ v' e = a)) r₀' b →
                    b ∉ S → ∃ e : E', ∃ w : V', w ∉ S ∧ ((u' e ∈ S ∧ v' e = w) ∨ (v' e ∈ S ∧ u' e = w)) := by
                  intro b hpath
                  induction hpath with
                  | refl => intro hnot; exact (hnot hrS).elim
                  | @tail x y _ hxy ihx =>
                    intro hy_not
                    by_cases hxS : x ∈ S
                    · obtain ⟨e, he⟩ := hxy
                      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨e, v' e, hy_not, Or.inl ⟨hxS, rfl⟩⟩
                      · exact ⟨e, u' e, hy_not, Or.inr ⟨hxS, rfl⟩⟩
                    · exact ihx hxS
                exact hstep_cross z (hconn' z) hz_not
              obtain ⟨e_new, w_new, hw_not, he_cross⟩ := hcross
              have he_notT : e_new ∉ T := fun h => by
                have ⟨huS, hvS⟩ := hTS e_new h
                rcases he_cross with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hw_not (by assumption)
              refine ⟨insert w_new S, insert e_new T, by rw [Finset.card_insert_of_notMem hw_not, hSc],
                by rw [Finset.card_insert_of_notMem he_notT, hTc]; omega, ?_, Or.inr (Finset.mem_insert_of_mem hrS)⟩
              intro e he
              rcases Finset.mem_insert.mp he with rfl | heT
              · rcases he_cross with ⟨huS, rfl⟩ | ⟨hvS, rfl⟩
                · exact ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self _ _⟩
                · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvS⟩
              · exact ⟨Finset.mem_insert_of_mem (hTS e heT).1, Finset.mem_insert_of_mem (hTS e heT).2⟩
        obtain ⟨_, T, _, hTc, _, _⟩ := hgrow m le_rfl
        have := Finset.card_le_univ T
        omega
      -- Now evaluate the sum by splitting off x_max!
      have hsum_eq : (∑ ψ : V → Fin k, w (ψ r₀) * ∏ e : E, ‖B (ψ (u e)) (ψ (v e))‖) =
          ∑ ψ' : V' → Fin k, w (ψ' r₀') *
            (∏ e : E', ‖B (ψ' (u' e)) (ψ' (v' e))‖) *
            (∑ a : Fin k, ∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖) := by
        rw [Fintype.sum_equiv eSplit _ (fun p => w (eSplit.symm p r₀) * ∏ e : E, ‖B (eSplit.symm p (u e)) (eSplit.symm p (v e))‖) (fun ψ => by simp)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ψ' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsplit_prod : (∏ e : E, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖) =
            (∏ e : E', ‖B (ψ' (u' e)) (ψ' (v' e))‖) *
            (∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖) := by
          have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset E)
            (fun e => e ∈ E_inc) (fun e => ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖)).symm
          rw [mul_comm] at h1
          rw [h1]
          congr 1
          · symm
            refine Finset.prod_bij (fun (e : E') _ => e.1) ?_ ?_ ?_ ?_
            · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
            · intro e _
              have hu_ne : u e.1 ≠ x_max := (u' e).2
              have hv_ne : v e.1 ≠ x_max := (v' e).2
              simp [eSplit, hu_ne, hv_ne, u', v']
          · refine Finset.prod_congr (by ext e; simp) fun _ _ => rfl
        have hr0_eq : eSplit.symm (ψ', a) r₀ = ψ' r₀' := by simp [eSplit, r₀', hxmax_ne.symm]
        rw [hr0_eq, hsplit_prod]; ring
      -- Bound the inner sum over a : Fin k by M_row * M_entry ^ (E_inc.card - 1)!
      have hinner : ∀ ψ' : V' → Fin k,
          (∑ a : Fin k, ∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖) ≤
            M_row * M_entry ^ (E_inc.card - 1) := by
        intro ψ'
        have hpt : ∀ a : Fin k,
            (∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖) ≤
            ‖B (ψ' y₀) a‖ * M_entry ^ (E_inc.card - 1) := fun a => by
          rw [← Finset.mul_prod_erase E_inc _ he₀_inc]
          have he0_norm : ‖B (eSplit.symm (ψ', a) (u e₀)) (eSplit.symm (ψ', a) (v e₀))‖ = ‖B (ψ' y₀) a‖ := by
            rcases he₀_ends with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
            · have h1 : eSplit.symm (ψ', a) (u e₀) = a := by simp [eSplit, hu0]
              have h2 : eSplit.symm (ψ', a) (v e₀) = ψ' y₀ := by simp [eSplit, hv0, y₀.2]
              rw [h1, h2]
              have hsym : B a (ψ' y₀) = B (ψ' y₀) a := by
                have := congrFun (congrFun hB_symm (ψ' y₀)) a
                simpa [Matrix.transpose_apply] using this
              rw [hsym]
            · have h1 : eSplit.symm (ψ', a) (u e₀) = ψ' y₀ := by simp [eSplit, hu0, y₀.2]
              have h2 : eSplit.symm (ψ', a) (v e₀) = a := by simp [eSplit, hv0]
              rw [h1, h2]
          rw [he0_norm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ∏ e ∈ E_inc.erase e₀, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖
              ≤ ∏ _e ∈ E_inc.erase e₀, M_entry := by
                gcongr with _ _; exact hentry _ _
            _ = M_entry ^ (E_inc.card - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem he₀_inc]
        calc ∑ a : Fin k, ∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖
            ≤ ∑ a : Fin k, (‖B (ψ' y₀) a‖ * M_entry ^ (E_inc.card - 1)) :=
              Finset.sum_le_sum fun a _ => hpt a
          _ = (∑ a : Fin k, ‖B (ψ' y₀) a‖) * M_entry ^ (E_inc.card - 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ M_row * M_entry ^ (E_inc.card - 1) :=
              mul_le_mul_of_nonneg_right (hrow (ψ' y₀)) (pow_nonneg hMe_nn _)
      rw [hsum_eq]
      have hstep_bd :
          (∑ ψ' : V' → Fin k, w (ψ' r₀') * (∏ e : E', ‖B (ψ' (u' e)) (ψ' (v' e))‖) *
            (∑ a : Fin k, ∏ e ∈ E_inc, ‖B (eSplit.symm (ψ', a) (u e)) (eSplit.symm (ψ', a) (v e))‖)) ≤
          (∑ ψ' : V' → Fin k, w (ψ' r₀') * (∏ e : E', ‖B (ψ' (u' e)) (ψ' (v' e))‖)) *
            (M_row * M_entry ^ (E_inc.card - 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ψ' _ => ?_
        exact mul_le_mul_of_nonneg_left (hinner ψ')
          (mul_nonneg (hw _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      have hIH := ih hV'_card r₀' u' v' hconn'
      have hexp_eq : Fintype.card E - m = (Fintype.card E' - (m - 1)) + (E_inc.card - 1) := by omega
      have hpow_row : M_row ^ (m - 1) * M_row = M_row ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      calc _ ≤ ((∑ a : Fin k, w a) * M_row ^ (m - 1) * M_entry ^ (Fintype.card E' - (m - 1))) *
              (M_row * M_entry ^ (E_inc.card - 1)) :=
            hstep_bd.trans (mul_le_mul_of_nonneg_right hIH (mul_nonneg hMr (pow_nonneg hMe_nn _)))
        _ = (∑ a : Fin k, w a) * (M_row ^ (m - 1) * M_row) *
              (M_entry ^ (Fintype.card E' - (m - 1)) * M_entry ^ (E_inc.card - 1)) := by ring
        _ = (∑ a : Fin k, w a) * M_row ^ m * M_entry ^ (Fintype.card E - m) := by
            rw [hpow_row, ← pow_add, ← hexp_eq]

/-- **Item (1) (`paper.tex` line 734) — Leaf-bearing connected multigraph bound:**
    If `π` is connected, loop-free, and has a degree-`1` block `U₁ ∈ π.parts` (`U₁.card = 1`),
    then `‖homWeight B π‖ ≤ M_row ^ (q - 1) * ∑ a, ‖∑ b, B a b‖` (provided `0 ≤ M_entry ≤ 1`,
    `1 ≤ M_row`). In particular, if `∀ a, ∑ b, B a b = 0`, then `homWeight B π = 0` identically! -/
lemma homWeight_leaf_bound {k q : ℕ} (_hq : 1 ≤ q) (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) (hB_diag : ∀ a, B a a = 0)
    {M_row M_entry : ℝ} (hMr : 1 ≤ M_row) (hMe_nn : 0 ≤ M_entry) (hMe_le : M_entry ≤ 1)
    (hrow : ∀ a : Fin k, (∑ b : Fin k, ‖B a b‖) ≤ M_row)
    (hentry : ∀ a b : Fin k, ‖B a b‖ ≤ M_entry)
    (π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)))
    (hconn : IsConnectedPart π)
    (U₁ : Finset (Fin q × Fin 2)) (hU₁ : U₁ ∈ π.parts) (hcard1 : U₁.card = 1) :
    ‖homWeight B π‖ ≤ M_row ^ (q - 1) * ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ := by
  classical
  -- If π has any self-loop, homWeight B π = 0 and the bound is trivial!
  by_cases hloop : ∃ m₀ : Fin q, π.part (m₀, 0) = π.part (m₀, 1)
  · obtain ⟨m₀, hm₀⟩ := hloop
    rw [homWeight_eq_zero_of_loop B hB_diag π m₀ hm₀, norm_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  push Not at hloop
  obtain ⟨⟨m₀, s₀⟩, hU₁_eq⟩ := Finset.card_eq_one.mp hcard1
  let U₁_sub : {U // U ∈ π.parts} := ⟨U₁, hU₁⟩
  let s₁ : Fin 2 := if s₀ = 0 then 1 else 0
  have hs_ne : s₀ ≠ s₁ := by fin_cases s₀ <;> decide
  let U₂_sub : {U // U ∈ π.parts} := ⟨π.part (m₀, s₁), π.part_mem.mpr (Finset.mem_univ _)⟩
  have hU₁_part : π.part (m₀, s₀) = U₁ := finpart_part_eq_of_mem π hU₁ (hU₁_eq ▸ Finset.mem_singleton_self _)
  have hU₁₂_ne : U₁_sub ≠ U₂_sub := by
    intro hEq
    have hp : U₁ = π.part (m₀, s₁) := congrArg Subtype.val hEq
    have hsame : π.part (m₀, s₀) = π.part (m₀, s₁) := hU₁_part.trans hp
    fin_cases s₀
    · exact hloop m₀ hsame
    · exact hloop m₀ hsame.symm
  -- No other endpoint (m, s) ≠ (m₀, s₀) lies in U₁!
  have huniq_U₁ : ∀ (m : Fin q) (s : Fin 2), π.part (m, s) = U₁ ↔ (m = m₀ ∧ s = s₀) := fun m s => by
    constructor
    · intro h
      have hmem : (m, s) ∈ U₁ := by rw [← h]; exact π.mem_part (Finset.mem_univ _)
      rw [hU₁_eq, Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem
    · rintro ⟨rfl, rfl⟩; exact hU₁_part
  -- Split vertex assignments ψ into ψ' on V' = {U // U ≠ U₁_sub} and a = ψ U₁_sub!
  let V := {U // U ∈ π.parts}
  let V' := {x : V // x ≠ U₁_sub}
  let eSplit : (V → Fin k) ≃ ((V' → Fin k) × Fin k) :=
    { toFun := fun ψ => (fun y => ψ y.1, ψ U₁_sub)
      invFun := fun p x => if h : x = U₁_sub then p.2 else p.1 ⟨x, h⟩
      left_inv := fun ψ => funext fun x => by by_cases h : x = U₁_sub <;> simp [h]
      right_inv := fun ⟨ψ', a⟩ => by ext x; simp [x.2]; simp }
  let u₀ : Fin q → V := fun m => ⟨π.part (m, 0), π.part_mem.mpr (Finset.mem_univ _)⟩
  let u₁ : Fin q → V := fun m => ⟨π.part (m, 1), π.part_mem.mpr (Finset.mem_univ _)⟩
  let E' := {m : Fin q // m ≠ m₀}
  have hu₀_ne : ∀ m : E', u₀ m.1 ≠ U₁_sub := fun m h => m.2 ((huniq_U₁ m.1 0).mp (congrArg Subtype.val h)).1
  have hu₁_ne : ∀ m : E', u₁ m.1 ≠ U₁_sub := fun m h => m.2 ((huniq_U₁ m.1 1).mp (congrArg Subtype.val h)).1
  let u₀' : E' → V' := fun m => ⟨u₀ m.1, hu₀_ne m⟩
  let u₁' : E' → V' := fun m => ⟨u₁ m.1, hu₁_ne m⟩
  let r₀' : V' := ⟨U₂_sub, hU₁₂_ne.symm⟩
  -- Rewrite homWeight by summing over a = ψ U₁_sub first!
  have hrew : homWeight B π =
      ∑ ψ' : V' → Fin k,
        (∑ a : Fin k, B (ψ' r₀') a) *
          ∏ m : E', B (ψ' (u₀' m)) (ψ' (u₁' m)) := by
    rw [homWeight_eq_vertex_sum,
      Fintype.sum_equiv eSplit _ (fun p => ∏ m : Fin q, B (eSplit.symm p (u₀ m)) (eSplit.symm p (u₁ m))) (fun ψ => by simp [u₀, u₁]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ψ' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    congr 1
    · fin_cases s₀
      · have h0 : u₀ m₀ = U₁_sub := Subtype.ext hU₁_part
        have h1 : u₁ m₀ = U₂_sub := rfl
        have ha : eSplit.symm (ψ', a) (u₀ m₀) = a := by simp [eSplit, h0]
        have hb : eSplit.symm (ψ', a) (u₁ m₀) = ψ' r₀' := by simp [eSplit, h1, r₀', hU₁₂_ne.symm]
        rw [ha, hb]
        have hsym := congrFun (congrFun hB_symm (ψ' r₀')) a
        simpa [Matrix.transpose_apply] using hsym
      · have h0 : u₀ m₀ = U₂_sub := rfl
        have h1 : u₁ m₀ = U₁_sub := Subtype.ext hU₁_part
        have ha : eSplit.symm (ψ', a) (u₀ m₀) = ψ' r₀' := by simp [eSplit, h0, r₀', hU₁₂_ne.symm]
        have hb : eSplit.symm (ψ', a) (u₁ m₀) = a := by simp [eSplit, h1]
        rw [ha, hb]
    · refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro m _; exact ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩, by ext; rfl⟩
      · intro m hm
        have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
        have h0 : u₀ m ≠ U₁_sub := hu₀_ne ⟨m, hne⟩
        have h1 : u₁ m ≠ U₁_sub := hu₁_ne ⟨m, hne⟩
        simp [eSplit, h0, h1, u₀', u₁']
  -- Now prove V' is connected to r₀' via E'!
  have hconn' : ∀ x : V', Relation.ReflTransGen
      (fun a b : V' => ∃ m : E', (u₀' m = a ∧ u₁' m = b) ∨ (u₀' m = b ∧ u₁' m = a)) r₀' x := by
    intro ⟨⟨W, hW⟩, hW_ne⟩
    have hW_nonempty : W.Nonempty := finpart_nonempty π hW
    obtain ⟨⟨mx, sx⟩, hmx⟩ := hW_nonempty
    by_cases hxr : (⟨⟨W, hW⟩, hW_ne⟩ : V') = r₀'
    · rw [hxr]
    · -- Since W ≠ U₁ and W ≠ U₂, (mx, sx) cannot have mx = m₀!
      have hmx_ne' : mx ≠ m₀ := by
        intro hEq
        rw [hEq] at hmx
        have hpx : π.part (m₀, sx) = W := finpart_part_eq_of_mem π hW hmx
        by_cases hs : sx = s₀
        · subst hs; exact hW_ne (Subtype.ext (hpx.symm.trans hU₁_part))
        · have hs1 : sx = s₁ := by fin_cases s₀ <;> fin_cases sx <;> simp_all [s₁]
          subst hs1; exact hxr (Subtype.ext (Subtype.ext hpx.symm))
      -- Every edge path in Fin q from m₀ to mx via partEdgeAdj: take the FIRST step out of m₀, which must share U₂ (since U₁ has card 1)!
      -- Induct on hconn m₀ mx: for any m ≠ m₀ reachable from m₀, both u₀' ⟨m, _⟩ and u₁' ⟨m, _⟩ are reachable from r₀' in V'!
      have hreach_edge : ∀ m : Fin q,
          Relation.ReflTransGen (partEdgeAdj π) m₀ m →
          ∀ (hm : m ≠ m₀),
            Relation.ReflTransGen (fun a b : V' => ∃ e : E', (u₀' e = a ∧ u₁' e = b) ∨ (u₀' e = b ∧ u₁' e = a))
              r₀' (u₀' ⟨m, hm⟩) ∧
            Relation.ReflTransGen (fun a b : V' => ∃ e : E', (u₀' e = a ∧ u₁' e = b) ∨ (u₀' e = b ∧ u₁' e = a))
              r₀' (u₁' ⟨m, hm⟩) := by
        intro m hp
        induction hp with
        | refl => intro hm; exact (hm rfl).elim
        | @tail a b _ hab iha =>
          intro hb
          obtain ⟨sa, sb, hshared⟩ := hab
          have hstep_b : ∀ s : Fin 2,
              Relation.ReflTransGen (fun x y : V' => ∃ e : E', (u₀' e = x ∧ u₁' e = y) ∨ (u₀' e = y ∧ u₁' e = x))
                r₀' (if s = 0 then u₀' ⟨b, hb⟩ else u₁' ⟨b, hb⟩) →
              Relation.ReflTransGen (fun x y : V' => ∃ e : E', (u₀' e = x ∧ u₁' e = y) ∨ (u₀' e = y ∧ u₁' e = x))
                r₀' (u₀' ⟨b, hb⟩) ∧
              Relation.ReflTransGen (fun x y : V' => ∃ e : E', (u₀' e = x ∧ u₁' e = y) ∨ (u₀' e = y ∧ u₁' e = x))
                r₀' (u₁' ⟨b, hb⟩) := fun s hs => by
            fin_cases s
            · dsimp at hs
              exact ⟨hs, Relation.ReflTransGen.tail hs ⟨⟨b, hb⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
            · dsimp at hs
              exact ⟨Relation.ReflTransGen.tail hs ⟨⟨b, hb⟩, Or.inr ⟨rfl, rfl⟩⟩, hs⟩
          by_cases ha0 : a = m₀
          · subst ha0
            -- Since b ≠ m₀, (b, sb) ∉ U₁, so sa ≠ s₀, hence sa = s₁, hence π.part (b, sb) = U₂!
            have hsa_ne : sa ≠ s₀ := fun h => by
              subst h
              have : π.part (b, sb) = U₁ := hshared.symm.trans hU₁_part
              exact hb ((huniq_U₁ b sb).mp this).1
            have hsa1 : sa = s₁ := by fin_cases s₀ <;> fin_cases sa <;> simp_all [s₁]
            subst hsa1
            refine hstep_b sb ?_
            have heq : (if sb = 0 then u₀' ⟨b, hb⟩ else u₁' ⟨b, hb⟩) = r₀' := by
              fin_cases sb <;> exact Subtype.ext (Subtype.ext hshared.symm)
            rw [heq]
          · obtain ⟨ha0', ha1'⟩ := iha ha0
            refine hstep_b sb ?_
            have hshared' : (if sb = 0 then u₀' ⟨b, hb⟩ else u₁' ⟨b, hb⟩) =
                (if sa = 0 then u₀' ⟨a, ha0⟩ else u₁' ⟨a, ha0⟩) := by
              fin_cases sa <;> fin_cases sb <;> exact Subtype.ext (Subtype.ext hshared.symm)
            rw [hshared']
            fin_cases sa
            · exact ha0'
            · exact ha1'
      obtain ⟨h0, h1⟩ := hreach_edge mx (hconn m₀ mx) hmx_ne'
      have hpx : π.part (mx, sx) = W := finpart_part_eq_of_mem π hW hmx
      fin_cases sx
      · have : u₀' ⟨mx, hmx_ne'⟩ = ⟨⟨W, hW⟩, hW_ne⟩ := Subtype.ext (Subtype.ext hpx)
        rwa [← this]
      · have : u₁' ⟨mx, hmx_ne'⟩ = ⟨⟨W, hW⟩, hW_ne⟩ := Subtype.ext (Subtype.ext hpx)
        rwa [← this]
  -- Apply triangle inequality + connected_multigraph_root_bound!
  have htri : ‖∑ ψ' : V' → Fin k, (∑ a : Fin k, B (ψ' r₀') a) * ∏ m : E', B (ψ' (u₀' m)) (ψ' (u₁' m))‖ ≤
      ∑ ψ' : V' → Fin k, ‖∑ a : Fin k, B (ψ' r₀') a‖ * ∏ m : E', ‖B (ψ' (u₀' m)) (ψ' (u₁' m))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ' _ => ?_)
    rw [norm_mul, norm_prod]
  have hbd := connected_multigraph_root_bound B hB_symm (by linarith) hMe_nn hrow hentry
    (fun a => ‖∑ b : Fin k, B a b‖) (fun _ => norm_nonneg _) (Fintype.card V') rfl r₀' u₀' u₁' hconn'
  have hcardV'_le : Fintype.card V' - 1 ≤ q - 1 := by
    -- Every block in V' has size ≥ 1, plus U₁ has size 1, and sum of block sizes = 2 q, wait:
    -- Even better: V' is connected on E' with |E'| = q - 1, wait: could |V'| > q?
    -- No! Every edge in E' has 2 endpoints and V' is connected, so |V'| ≤ |E'| + 1 = q!
    -- Wait: let's prove |V'| ≤ q directly: |V'| = |π.parts| - 1, and |π.parts| ≤ q + 1 (since G_π is connected on q edges)!
    -- Wait: ∑_{U ∈ π.parts} |U| = 2 q, and for a connected graph on v vertices and q edges, v ≤ q + 1!
    -- Let's prove Fintype.card V' ≤ q directly via the fact that every block in V' ≠ r₀' has a first-visit edge, or simply:
    -- Notice by `connected_multigraph_root_bound`, wait: we ALREADY know for any connected graph on v' vertices and e' edges, v' ≤ e' + 1!
    -- Prove it in 8 lines: every vertex in V' \ {r₀'} has dist ≥ 1, or just sum of degrees... wait: degrees could be 1!
    -- Induct on S ⊆ V' or map each z ∈ V' \ {r₀'} to its last edge on shortest path? Two vertices could share a last edge only if one is an endpoint of the other... wait, directed away from r₀', the last edge on a shortest path to z has d(other) = d(z) - 1 < d(z), so z is the UNIQUE endpoint of higher distance! Thus z ↦ last_edge(z) is INJECTIVE from V' \ {r₀'} into E'!!
    -- WHOA!! 10 LINES!!
    have hcardE' : Fintype.card E' = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hV'_le_E' : Fintype.card V' ≤ Fintype.card E' + 1 := by
      -- Map every z ∈ V' \ {r₀'} to the last edge on a shortest path from r₀' to z!
      let adj' : V' → V' → Prop := fun a b => ∃ e : E', (u₀' e = a ∧ u₁' e = b) ∨ (u₀' e = b ∧ u₁' e = a)
      have hreach : ∀ x : V', ∃ d : ℕ, ∃ p : Fin (d + 1) → V',
          p 0 = r₀' ∧ p ⟨d, Nat.lt_succ_self d⟩ = x ∧ ∀ i : Fin d, adj' (p i.castSucc) (p i.succ) := by
        intro x
        induction hconn' x with
        | refl => exact ⟨0, fun _ => r₀', rfl, rfl, fun i => Fin.elim0 i⟩
        | @tail b c _ hbc ihb =>
          obtain ⟨d, p, hp0, hpd, hs⟩ := ihb
          refine ⟨d + 1, fun i => if h : i.1 ≤ d then p ⟨i.1, Nat.lt_succ_of_le h⟩ else c,
            by simp [hp0], by simp, fun i => ?_⟩
          by_cases hi : i.1 < d
          · have h1 : i.castSucc.1 ≤ d := by simp; omega
            have h2 : i.succ.1 ≤ d := by simp; omega
            simp only [h1, h2, ↓reduceDIte]; exact hs ⟨i.1, hi⟩
          · have hi_eq : i.1 = d := by omega
            have h1 : i.castSucc.1 ≤ d := by simp; omega
            have h2 : ¬ i.succ.1 ≤ d := by simp; omega
            simp only [h1, h2, ↓reduceDIte]
            have heq : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
              Fin.ext (by simp [hi_eq])
            rw [heq, hpd]; exact hbc
      let dist' : V' → ℕ := fun x => Nat.find (hreach x)
      have hlast : ∀ z : {x : V' // x ≠ r₀'}, ∃ e : E',
          ((u₀' e = z.1 ∧ dist' (u₁' e) < dist' z.1) ∨ (u₁' e = z.1 ∧ dist' (u₀' e) < dist' z.1)) := by
        intro ⟨z, hz⟩
        set dz := Nat.find (hreach z) with hdz
        have hspec : ∃ p : Fin (dz + 1) → V', p 0 = r₀' ∧ p ⟨dz, Nat.lt_succ_self dz⟩ = z ∧
            ∀ i : Fin dz, adj' (p i.castSucc) (p i.succ) := Nat.find_spec (hreach z)
        obtain ⟨p, hp0, hpd, hs⟩ := hspec
        have hd_pos : 1 ≤ dz := by
          by_contra h0; push Not at h0
          have hd0 : dz = 0 := by omega
          have heq : (⟨dz, Nat.lt_succ_self _⟩ : Fin (dz + 1)) = 0 := Fin.ext hd0
          exact hz (hpd.symm.trans ((congrArg p heq).trans hp0))
        let idx : Fin dz := ⟨dz - 1, by omega⟩
        obtain ⟨e, he⟩ := hs idx
        have hsucc : p idx.succ = z := by
          have : idx.succ = ⟨dz, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp [idx]; omega)
          rw [this, hpd]
        have hprev_lt : dist' (p idx.castSucc) < dist' z := by
          have hle : dist' (p idx.castSucc) ≤ dz - 1 :=
            Nat.find_min' (hreach (p idx.castSucc))
              ⟨fun t => p ⟨t.1, by omega⟩, by simpa using hp0, by rfl, fun t => hs ⟨t.1, by omega⟩⟩
          have hdz' : dist' z = dz := hdz.symm
          omega
        rw [hsucc] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨e, Or.inr ⟨h2, h1.symm ▸ hprev_lt⟩⟩
        · exact ⟨e, Or.inl ⟨h1, h2.symm ▸ hprev_lt⟩⟩
      let f : {x : V' // x ≠ r₀'} → E' := fun z => (hlast z).choose
      have hf_inj : Function.Injective f := fun z₁ z₂ hEq => by
        have h1 := (hlast z₁).choose_spec
        have h2 := (hlast z₂).choose_spec
        change ((u₀' (f z₁) = z₁.1 ∧ dist' (u₁' (f z₁)) < dist' z₁.1) ∨
          (u₁' (f z₁) = z₁.1 ∧ dist' (u₀' (f z₁)) < dist' z₁.1)) at h1
        change ((u₀' (f z₂) = z₂.1 ∧ dist' (u₁' (f z₂)) < dist' z₂.1) ∨
          (u₁' (f z₂) = z₂.1 ∧ dist' (u₀' (f z₂)) < dist' z₂.1)) at h2
        rw [hEq] at h1
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Subtype.ext (ha1.symm.trans ha2)
        · exfalso; rw [ha1] at hb2; rw [ha2] at hb1; omega
        · exfalso; rw [ha1] at hb2; rw [ha2] at hb1; omega
        · exact Subtype.ext (ha1.symm.trans ha2)
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard_le
      omega
    omega
  calc ‖homWeight B π‖
      ≤ (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * M_row ^ (Fintype.card V' - 1) *
          M_entry ^ (Fintype.card E' - (Fintype.card V' - 1)) := by rw [hrew]; exact htri.trans hbd
    _ ≤ (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * M_row ^ (q - 1) * 1 := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMr hcardV'_le)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (pow_le_one₀ hMe_nn hMe_le) (pow_nonneg hMe_nn _)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _))
    _ = M_row ^ (q - 1) * ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ := by ring

/-- **Item (2) (`paper.tex` line 735) — Excess connected multigraph bound (`q ≥ v + 1`):**
    If `π` is connected on `Fin q × Fin 2` (`q ≥ 1`) with `π.parts.card + 1 ≤ q`, then
    `‖homWeight B π‖ ≤ (k : ℝ) * M_row ^ (q - 1) * M_entry ^ 2` (when `1 ≤ M_row` and `0 ≤ M_entry ≤ 1`). -/
lemma homWeight_excess_bound {k q : ℕ} (hq : 1 ≤ q) (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) {M_row M_entry : ℝ} (hMr : 1 ≤ M_row) (hMe_nn : 0 ≤ M_entry) (hMe_le : M_entry ≤ 1)
    (hrow : ∀ a : Fin k, (∑ b : Fin k, ‖B a b‖) ≤ M_row)
    (hentry : ∀ a b : Fin k, ‖B a b‖ ≤ M_entry)
    (π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)))
    (hconn : IsConnectedPart π) (hexcess : π.parts.card + 1 ≤ q) :
    ‖homWeight B π‖ ≤ (k : ℝ) * M_row ^ (q - 1) * M_entry ^ 2 := by
  let V := {U // U ∈ π.parts}
  let m0 : Fin q := ⟨0, by omega⟩
  let r₀ : V := ⟨π.part (m0, 0), π.part_mem.mpr (Finset.mem_univ _)⟩
  let u₀ : Fin q → V := fun m => ⟨π.part (m, 0), π.part_mem.mpr (Finset.mem_univ _)⟩
  let u₁ : Fin q → V := fun m => ⟨π.part (m, 1), π.part_mem.mpr (Finset.mem_univ _)⟩
  have hconnV : ∀ x : V, Relation.ReflTransGen
      (fun a b : V => ∃ m : Fin q, (u₀ m = a ∧ u₁ m = b) ∨ (u₀ m = b ∧ u₁ m = a)) r₀ x := by
    intro ⟨W, hW⟩
    have hne : W.Nonempty := finpart_nonempty π hW
    obtain ⟨⟨mx, sx⟩, hmx⟩ := hne
    have hreach : ∀ m : Fin q, Relation.ReflTransGen (partEdgeAdj π) m0 m →
        Relation.ReflTransGen (fun a b : V => ∃ e : Fin q, (u₀ e = a ∧ u₁ e = b) ∨ (u₀ e = b ∧ u₁ e = a)) r₀ (u₀ m) ∧
        Relation.ReflTransGen (fun a b : V => ∃ e : Fin q, (u₀ e = a ∧ u₁ e = b) ∨ (u₀ e = b ∧ u₁ e = a)) r₀ (u₁ m) := by
      intro m hp
      induction hp with
      | refl => exact ⟨.refl, Relation.ReflTransGen.single ⟨m0, Or.inl ⟨rfl, rfl⟩⟩⟩
      | @tail a b _ hab iha =>
        obtain ⟨sa, sb, hsh⟩ := hab
        have ha : Relation.ReflTransGen (fun x y : V => ∃ e : Fin q, (u₀ e = x ∧ u₁ e = y) ∨ (u₀ e = y ∧ u₁ e = x))
            r₀ (if sa = 0 then u₀ a else u₁ a) := by fin_cases sa; exact iha.1; exact iha.2
        have hEq : (if sb = 0 then u₀ b else u₁ b) = (if sa = 0 then u₀ a else u₁ a) := by
          fin_cases sa <;> fin_cases sb <;> exact Subtype.ext hsh.symm
        rw [← hEq] at ha
        fin_cases sb
        · dsimp at ha
          exact ⟨ha, Relation.ReflTransGen.tail ha ⟨b, Or.inl ⟨rfl, rfl⟩⟩⟩
        · dsimp at ha
          exact ⟨Relation.ReflTransGen.tail ha ⟨b, Or.inr ⟨rfl, rfl⟩⟩, ha⟩
    obtain ⟨h0, h1⟩ := hreach mx (hconn m0 mx)
    have hpx : π.part (mx, sx) = W := finpart_part_eq_of_mem π hW hmx
    fin_cases sx
    · have : u₀ mx = ⟨W, hW⟩ := Subtype.ext hpx; rwa [← this]
    · have : u₁ mx = ⟨W, hW⟩ := Subtype.ext hpx; rwa [← this]
  have htri : ‖∑ ψ : V → Fin k, ∏ m : Fin q, B (ψ (u₀ m)) (ψ (u₁ m))‖ ≤
      ∑ ψ : V → Fin k, (1 : ℝ) * ∏ m : Fin q, ‖B (ψ (u₀ m)) (ψ (u₁ m))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
    rw [one_mul, norm_prod]
  have hbd := connected_multigraph_root_bound B hB_symm (by linarith) hMe_nn hrow hentry
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (Fintype.card V) rfl r₀ u₀ u₁ hconnV
  have hcardV : Fintype.card V = π.parts.card := Fintype.card_coe π.parts
  rw [hcardV, Fintype.card_fin] at hbd
  have hsum1 : (∑ _a : Fin k, (1 : ℝ)) = (k : ℝ) := by simp
  rw [hsum1] at hbd
  have hpow_row : M_row ^ (π.parts.card - 1) ≤ M_row ^ (q - 1) :=
    pow_le_pow_right₀ hMr (by omega)
  have hpow_ent : M_entry ^ (q - (π.parts.card - 1)) ≤ M_entry ^ 2 := by
    have h2 : 2 ≤ q - (π.parts.card - 1) := by
      have hv_pos : 1 ≤ π.parts.card := by
        rw [← hcardV]; exact Fintype.card_pos_iff.mpr ⟨r₀⟩
      omega
    exact pow_le_pow_of_le_one hMe_nn hMe_le h2
  calc ‖homWeight B π‖
      ≤ (k : ℝ) * M_row ^ (π.parts.card - 1) * M_entry ^ (q - (π.parts.card - 1)) := by
        rw [homWeight_eq_vertex_sum]; exact htri.trans hbd
    _ ≤ (k : ℝ) * M_row ^ (q - 1) * M_entry ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_row (Nat.cast_nonneg k)) hpow_ent
          (pow_nonneg hMe_nn _) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by linarith) _))

/-- Helper: trace of `B ^ q` equals the cyclic product sum `∑ f : Fin q → Fin k, ∏ t, B (f t) (f (t + 1))`. -/
lemma trace_pow_eq_cycle_sum {k q : ℕ} (hq : 1 ≤ q) (B : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.trace (B ^ q) = ∑ f : Fin q → Fin k, ∏ t : Fin q, B (f t) (f ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) := by
  -- Prove entrywise: (B ^ n) a b = ∑ g : Fin (n - 1) → Fin k, ... by induction on n ≥ 1!
  have hpow_entry : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : Fin k),
      (B ^ n) a b = ∑ g : Fin (n - 1) → Fin k,
        ∏ t : Fin n, B (if h0 : t.1 = 0 then a else g ⟨t.1 - 1, by omega⟩)
          (if h1 : t.1 + 1 = n then b else g ⟨t.1, by omega⟩) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ihn =>
      intro _ a b
      by_cases hn0 : n = 0
      · subst hn0
        change (B ^ 1) a b = ∑ g : Fin 0 → Fin k,
          ∏ t : Fin 1, B (if h0 : t.1 = 0 then a else g ⟨t.1 - 1, by omega⟩)
            (if h1 : t.1 + 1 = 1 then b else g ⟨t.1, by omega⟩)
        rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
        simp
      · have hn1 : 1 ≤ n := by omega
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [ihn hn1]
        have hstep : ∀ c : Fin k,
            (∑ g : Fin (n - 1) → Fin k,
              ∏ t : Fin n, B (if h0 : t.1 = 0 then a else g ⟨t.1 - 1, by omega⟩)
                (if h1 : t.1 + 1 = n then c else g ⟨t.1, by omega⟩)) * B c b =
            ∑ g : Fin (n - 1) → Fin k,
              (∏ t : Fin n, B (if h0 : t.1 = 0 then a else g ⟨t.1 - 1, by omega⟩)
                (if h1 : t.1 + 1 = n then c else g ⟨t.1, by omega⟩)) * B c b := fun _ => Finset.sum_mul _ _ _
        simp_rw [hstep]
        -- Biject (c : Fin k) × (g : Fin (n - 1) → Fin k) with (h : Fin n → Fin k)!
        let eC : (Fin k × (Fin (n - 1) → Fin k)) ≃ (Fin n → Fin k) :=
          { toFun := fun ⟨c, g⟩ i => if hi : i.1 < n - 1 then g ⟨i.1, hi⟩ else c
            invFun := fun h => (h ⟨n - 1, by omega⟩, fun i => h ⟨i.1, by omega⟩)
            left_inv := fun ⟨c, g⟩ => by
              apply Prod.ext
              · simp
              · funext i; simp [i.2]
            right_inv := fun h => funext fun i => by
              by_cases hi : i.1 < n - 1
              · simp [hi]
              · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                simp [heq] }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eC _ _ fun ⟨c, g⟩ => ?_
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          congr 1
          · by_cases ht0 : t.1 = 0
            · simp [ht0]
            · have hlt : t.1 - 1 < n - 1 := by omega
              simp [ht0, eC, hlt]
          · by_cases ht1 : t.1 + 1 = n
            · have hlt : ¬ t.1 < n - 1 := by omega
              simp [ht1, eC, hlt]
            · have hne : t.1 ≠ n := by omega
              have hlt : t.1 < n - 1 := by omega
              simp [ht1, hne, eC, hlt]
        · have hne0 : ¬ n = 0 := hn0
          simp [eC, hne0]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hpow_entry q hq]
  let eF : (Fin k × (Fin (q - 1) → Fin k)) ≃ (Fin q → Fin k) :=
    { toFun := fun ⟨a, g⟩ t => if h0 : t.1 = 0 then a else g ⟨t.1 - 1, by omega⟩
      invFun := fun f => (f ⟨0, by omega⟩, fun i => f ⟨i.1 + 1, by omega⟩)
      left_inv := fun ⟨a, g⟩ => by
        apply Prod.ext
        · simp
        · funext i; simp
      right_inv := fun f => funext fun t => by
        by_cases h0 : t.1 = 0
        · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; simp [hteq]
        · have hteq : (⟨t.1 - 1 + 1, by omega⟩ : Fin q) = t := Fin.ext (by dsimp; omega)
          simp [h0, hteq] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eF _ _ fun ⟨a, g⟩ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  by_cases hlast : t.1 + 1 = q
  · simp [hlast, eF]
  · have hmod : (t.1 + 1) % q = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hlast, eF, hmod]

/-- **Item (3) (`paper.tex` line 736) — Cycle identity (`q = v ≥ 2`, all degrees `≥ 2`):**
    Every connected loop-free partition `π` of `Fin q × Fin 2` with `2 ≤ q`, `π.parts.card = q`,
    and `∀ U ∈ π.parts, 2 ≤ U.card` is a `q`-cycle, so `homWeight B π = Matrix.trace (B ^ q)`. -/
lemma homWeight_cycle_eq_trace {k q : ℕ} (hq : 2 ≤ q) (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B)
    (π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)))
    (hconn : IsConnectedPart π)
    (hloop : ∀ m : Fin q, π.part (m, 0) ≠ π.part (m, 1))
    (hcardV : π.parts.card = q)
    (hdeg2 : ∀ U ∈ π.parts, 2 ≤ U.card) :
    homWeight B π = Matrix.trace (B ^ q) := by
  classical
  -- Step 1: Every block U ∈ π.parts has EXACTLY card 2 (since ∑ U.card = 2q = 2 * π.parts.card)!
  have hsum_card : ∑ U ∈ π.parts, U.card = 2 * q := by
    have hbi : (Finset.univ : Finset (Fin q × Fin 2)) = π.parts.biUnion id := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
      exact ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x), π.mem_part (Finset.mem_univ x)⟩
    have hc := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at hc
    simp only [id_eq] at hc; linarith
  have hcard2 : ∀ U ∈ π.parts, U.card = 2 := by
    intro U hU
    by_contra hne
    have hgt : 3 ≤ U.card := by have := hdeg2 U hU; omega
    have hge : 2 * q + 1 ≤ ∑ W ∈ π.parts, W.card := by
      rw [← Finset.add_sum_erase _ _ hU]
      have hrest : 2 * (π.parts.erase U).card ≤ ∑ W ∈ π.parts.erase U, W.card := by
        calc 2 * (π.parts.erase U).card = ∑ _W ∈ π.parts.erase U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ W ∈ π.parts.erase U, W.card := Finset.sum_le_sum fun W hW => hdeg2 W (Finset.mem_of_mem_erase hW)
      have her : (π.parts.erase U).card = q - 1 := by rw [Finset.card_erase_of_mem hU, hcardV]
      omega
    omega
  -- Step 2: Define the unique partner involution `partner : (Fin q × Fin 2) → (Fin q × Fin 2)`
  -- swapping the two elements inside each size-2 block of π, and `flip : (m, s) ↦ (m, 1 - s)`.
  -- Then `step := flip ∘ partner` is a bijection on `Fin q × Fin 2` whose orbits of length `q`
  -- trace the cycle! Even cleaner: `step x = flip (partner x)` maps an oriented edge `(m, s)`
  -- (meaning start at `π.part (m, s)`, end at `π.part (m, 1-s)`) to the next oriented edge
  -- leaving `π.part (m, 1-s)` via `partner (m, 1-s)`!
  let flip : Fin q × Fin 2 → Fin q × Fin 2 := fun x => (x.1, if x.2 = 0 then 1 else 0)
  have hflip_inv : ∀ x, flip (flip x) = x := fun ⟨m, s⟩ => by fin_cases s <;> rfl
  have hflip_ne : ∀ x, flip x ≠ x := fun ⟨m, s⟩ h => by
    have := congrArg Prod.snd h; fin_cases s <;> simp_all [flip]
  have hex_part : ∀ x : Fin q × Fin 2, ∃ y : Fin q × Fin 2, y ∈ π.part x ∧ y ≠ x := fun x => by
    have h2 := hcard2 (π.part x) (π.part_mem.mpr (Finset.mem_univ x))
    have h1 : 1 < (π.part x).card := by omega
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne h1 x
    exact ⟨y, hy, hne⟩
  let mateBlock : Fin q × Fin 2 → Fin q × Fin 2 := fun x => (hex_part x).choose
  have hmate_mem : ∀ x, mateBlock x ∈ π.part x := fun x => (hex_part x).choose_spec.1
  have hmate_ne : ∀ x, mateBlock x ≠ x := fun x => (hex_part x).choose_spec.2
  have hmate_part : ∀ x, π.part (mateBlock x) = π.part x := fun x =>
    finpart_part_eq_of_mem π (π.part_mem.mpr (Finset.mem_univ x)) (hmate_mem x)
  have hmate_uniq : ∀ x y, y ∈ π.part x → y ≠ x → y = mateBlock x := fun x y hy hne => by
    have h2 := hcard2 (π.part x) (π.part_mem.mpr (Finset.mem_univ x))
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp h2
    have hx : x ∈ ({a, b} : Finset _) := hpair ▸ π.mem_part (Finset.mem_univ x)
    have hm : mateBlock x ∈ ({a, b} : Finset _) := hpair ▸ hmate_mem x
    have hy' : y ∈ ({a, b} : Finset _) := hpair ▸ hy
    have hmn : mateBlock x ≠ x := hmate_ne x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hm hy'
    rcases hx with hxa | hxb <;> rcases hm with hma | hmb <;> rcases hy' with hya | hyb <;> simp_all
  have hmate_inv : ∀ x, mateBlock (mateBlock x) = x := fun x =>
    (hmate_uniq (mateBlock x) x (by rw [hmate_part]; exact π.mem_part (Finset.mem_univ x)) (hmate_ne x).symm).symm
  have hmate_diff_edge : ∀ x : Fin q × Fin 2, (mateBlock x).1 ≠ x.1 := fun ⟨m, s⟩ hEq => by
    have hne := hmate_ne (m, s)
    have hfl : mateBlock (m, s) = flip (m, s) := by
      rcases h : mateBlock (m, s) with ⟨m', s'⟩
      rw [h] at hEq hne; dsimp at hEq; subst hEq
      fin_cases s <;> fin_cases s' <;> simp_all [flip]
    have hp := hmate_part (m, s)
    rw [hfl] at hp
    fin_cases s
    · exact hloop m hp.symm
    · exact hloop m hp
  -- Step function `step x := mateBlock (flip x)`: starts at vertex `π.part x`, crosses edge `x.1` to
  -- `π.part (flip x)`, and picks the other edge leaving `π.part (flip x)`!
  let step : Fin q × Fin 2 → Fin q × Fin 2 := fun x => mateBlock (flip x)
  have hstep_bij : Function.Bijective step := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x => flip (mateBlock x), ?_, ?_⟩
    · intro x; dsimp [step]; rw [hmate_inv, hflip_inv]
    · intro x; dsimp [step]; rw [hflip_inv, hmate_inv]
  -- Start at x₀ := (⟨0, by omega⟩, 0) and iterate step!
  let x₀ : Fin q × Fin 2 := (⟨0, by omega⟩, 0)
  let orb : ℕ → Fin q × Fin 2 := fun t => step^[t] x₀
  -- Every visited edge set S_orb := { (orb t).1 | t < q } is closed under partEdgeAdj!
  -- First find the minimal period p ≥ 1 of orb!
  have hper_ex : ∃ p : ℕ, 1 ≤ p ∧ orb p = x₀ := by
    have hnot_inj : ¬ Function.Injective (fun i : Fin (2 * q + 1) => orb i.1) := fun hinj => by
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle; omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨i, j, hEq, hne⟩ := hnot_inj
    have hcancel : ∀ a b : ℕ, a < b → orb a = orb b → orb (b - a) = x₀ := fun a b hab h => by
      have h1 : step^[a] (orb (b - a)) = step^[a] x₀ := by
        dsimp [orb]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact h.symm
      exact (hstep_bij.1.iterate a) h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hEq⟩
    · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hEq.symm⟩
  let p : ℕ := Nat.find hper_ex
  have hp_ge1 : 1 ≤ p := (Nat.find_spec hper_ex).1
  have hp_eq : orb p = x₀ := (Nat.find_spec hper_ex).2
  -- Show the set of edges E_orb := Finset.image (fun t : Fin p => (orb t.1).1) univ is closed under partEdgeAdj!
  let E_orb : Finset (Fin q) := Finset.univ.image (fun t : Fin p => (orb t.1).1)
  have hclosed : ∀ a ∈ E_orb, ∀ b : Fin q, partEdgeAdj π a b → b ∈ E_orb := by
    intro a ha b ⟨sa, sb, hsh⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hba : b = (orb t.1).1
    · rwa [hba]
    · -- Since (b, sb) ∈ π.part ((orb t).1, sa) and b ≠ (orb t).1, (b, sb) = mateBlock ((orb t).1, sa)!
      have hmb : (b, sb) = mateBlock ((orb t.1).1, sa) :=
        hmate_uniq ((orb t.1).1, sa) (b, sb)
          (by rw [hsh]; exact π.mem_part (Finset.mem_univ _))
          (fun h => hba (congrArg Prod.fst h))
      -- Case 1: sa = (orb t).2 → then mateBlock (orb t) = flip (orb (t - 1))!
      -- Case 2: sa ≠ (orb t).2 → then ((orb t).1, sa) = flip (orb t), so mateBlock (flip (orb t)) = orb (t + 1)!
      by_cases hsa : sa = (orb t.1).2
      · have h1 : ((orb t.1).1, sa) = orb t.1 := Prod.ext rfl hsa
        rw [h1] at hmb
        let t_prev : Fin p := ⟨if t.1 = 0 then p - 1 else t.1 - 1, by split_ifs <;> omega⟩
        have hstep_prev : step (orb t_prev.1) = orb t.1 := by
          dsimp [orb, t_prev]
          split_ifs with ht0
          · rw [← Function.iterate_succ_apply' step (p - 1) x₀, show (p - 1).succ = p by omega]
            simpa [ht0, orb] using hp_eq
          · rw [← Function.iterate_succ_apply' step (t.1 - 1) x₀, show (t.1 - 1).succ = t.1 by omega]
        have hfl_prev : flip (orb t_prev.1) = mateBlock (orb t.1) := by
          rw [← hstep_prev]; dsimp [step]; rw [hmate_inv]
        have hb_eq : b = (orb t_prev.1).1 := by
          have := congrArg Prod.fst (hmb.trans hfl_prev.symm)
          simpa [flip] using this
        rw [hb_eq]; exact Finset.mem_image.mpr ⟨t_prev, Finset.mem_univ _, rfl⟩
      · have h1 : ((orb t.1).1, sa) = flip (orb t.1) := by
          rcases h : orb t.1 with ⟨m, s⟩
          simp only [h] at hsa ⊢
          fin_cases s <;> fin_cases sa <;> simp_all [flip]
        rw [h1] at hmb
        let t_next : Fin p := ⟨(t.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
        have hstep_next : orb t_next.1 = step (orb t.1) := by
          by_cases hlast : t.1 + 1 = p
          · have hmod : (t.1 + 1) % p = 0 := by rw [hlast, Nat.mod_self]
            dsimp [t_next, orb]
            rw [hmod, Function.iterate_zero_apply, ← Function.iterate_succ_apply' step t.1 x₀,
              show t.1.succ = p by omega]
            exact hp_eq.symm
          · have hmod : (t.1 + 1) % p = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            dsimp [t_next, orb]; rw [hmod, Function.iterate_succ_apply']
        have hb_eq : b = (orb t_next.1).1 := by
          rw [hstep_next]; exact congrArg Prod.fst hmb
        rw [hb_eq]; exact Finset.mem_image.mpr ⟨t_next, Finset.mem_univ _, rfl⟩
  -- By connectedness, E_orb = Finset.univ!
  have hE_orb_univ : E_orb = Finset.univ := by
    ext m; simp only [Finset.mem_univ, iff_true]
    have h0 : x₀.1 ∈ E_orb := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hrec : ∀ a : Fin q, Relation.ReflTransGen (partEdgeAdj π) x₀.1 a → a ∈ E_orb := by
      intro a hp
      induction hp with
      | refl => exact h0
      | @tail u v _ huv ihu => exact hclosed u ihu v huv
    exact hrec m (hconn x₀.1 m)
  -- Therefore q = |E_orb| ≤ p!
  have hq_le_p : q ≤ p := by
    have h1 := Finset.card_image_le (f := fun t : Fin p => (orb t.1).1) (s := Finset.univ)
    rw [← Finset.card_fin q, ← hE_orb_univ]
    simpa [E_orb] using h1
  -- Also the orbit NEVER visits both (m, 0) and (m, 1) of the same edge unless... wait:
  -- Could p > q? Let's check! If orb t₁ and orb t₂ have the SAME edge (orb t₁).1 = (orb t₂).1 with t₁ < t₂ < p:
  -- Then orb t₂ = flip (orb t₁) (since orb t₁ ≠ orb t₂ by minimality of p)!
  -- Look at the vertices along the orbit: `v_t := π.part (orb t)`.
  -- Note `step (flip x) = mateBlock (flip (flip x)) = mateBlock x`, which is `step⁻¹ x` flipped!
  -- Wait: if `orb t₂ = flip (orb t₁)`, then by induction `orb (t₂ + j) = flip (orb (t₁ - j))`?
  -- No, check `step (flip (step y)) = mateBlock (flip (flip (mateBlock (flip y)))) = mateBlock (mateBlock (flip y)) = flip y`!
  -- YES!! `step (flip (step y)) = flip y`! So if `orb (t₁ + d) = flip (orb t₁)`:
  -- - If `d` is odd (`d = 2 r + 1`), then `orb (t₁ + r + 1) = flip (orb (t₁ + r))`!
  --   WAIT: `orb (t₁ + r + 1) = step (orb (t₁ + r)) = mateBlock (flip (orb (t₁ + r)))`, so `mateBlock (flip y) = flip y`, CONTRADICTING `hmate_ne`!!
  -- - If `d` is even (`d = 2 r`), then `orb (t₁ + r) = flip (orb (t₁ + r))`, CONTRADICTING `hflip_ne`!!
  -- WHOA!! WHAT A 10-LINE GEM!! `orb t` NEVER visits `flip (orb s)` for ANY `t, s`!!
  have hno_flip : ∀ d : ℕ, ∀ x : Fin q × Fin 2, step^[d] x ≠ flip x := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hEq
      match d with
      | 0 => exact hflip_ne x hEq.symm
      | 1 =>
        dsimp [step] at hEq
        exact hmate_ne (flip x) hEq
      | d + 2 =>
        have hback : step (flip (step x)) = flip x := by
          dsimp [step]; rw [hflip_inv, hmate_inv]
        have h1 : step (step^[d + 1] x) = step (flip (step x)) := by
          rw [← Function.iterate_succ_apply' step (d + 1) x, hEq, hback]
        have h2 : step^[d] (step x) = flip (step x) := by
          rw [← Function.iterate_succ_apply step d x]
          exact hstep_bij.1 h1
        exact ih d (by omega) (step x) h2
  -- Therefore `t ↦ (orb t.1).1 : Fin p → Fin q` is INJECTIVE!!
  have hedge_inj : Function.Injective (fun t : Fin p => (orb t.1).1) := by
    intro t₁ t₂ hEq
    by_contra hne
    have hval_ne : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hne
    have horb_ne : orb t₁.1 ≠ orb t₂.1 := fun h => by
      have hcancel : ∀ a b : ℕ, a < b → b < p → orb a = orb b → False := fun a b hab hbp h' => by
        have h1 : step^[a] (orb (b - a)) = step^[a] x₀ := by
          dsimp [orb]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact h'.symm
        have hper : orb (b - a) = x₀ := (hstep_bij.1.iterate a) h1
        have hmin := Nat.find_min hper_ex (show b - a < p by omega)
        exact hmin ⟨by omega, hper⟩
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hcancel t₁.1 t₂.1 hlt t₂.2 h
      · exact hcancel t₂.1 t₁.1 hgt t₁.2 h.symm
    have hfl : orb t₂.1 = flip (orb t₁.1) := by
      dsimp only at hEq
      rcases h1 : orb t₁.1 with ⟨m₁, s₁⟩
      rcases h2 : orb t₂.1 with ⟨m₂, s₂⟩
      rw [h1, h2] at hEq horb_ne
      change m₁ = m₂ at hEq; subst hEq
      fin_cases s₁ <;> fin_cases s₂
      · exact (horb_ne rfl).elim
      · rfl
      · rfl
      · exact (horb_ne rfl).elim
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : step^[t₂.1 - t₁.1] (orb t₁.1) = flip (orb t₁.1) := by
        dsimp [orb]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hfl
      exact hno_flip (t₂.1 - t₁.1) (orb t₁.1) this
    · have : step^[t₁.1 - t₂.1] (orb t₂.1) = flip (orb t₂.1) := by
        dsimp [orb]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
        change orb t₁.1 = flip (orb t₂.1); rw [hfl, hflip_inv]
      exact hno_flip (t₁.1 - t₂.1) (orb t₂.1) this
  have hp_le_q : p ≤ q := by
    have := Fintype.card_le_of_injective _ hedge_inj
    simpa using this
  have hp_eq_q : p = q := le_antisymm hp_le_q hq_le_p
  -- Now `t : Fin q ↦ ⟨π.part (orb t.1), _⟩ : {U // U ∈ π.parts}` is a BIJECTION!
  -- Because for each t : Fin q, the block π.part (orb t.1) contains orb t.1 and mateBlock (orb t.1) = flip (orb (t - 1)),
  -- and every edge (orb t.1).1 joins vertex `v t = π.part (orb t.1)` to `v (t + 1) = π.part (orb (t + 1)) = π.part (flip (orb t.1))`!
  let V := {U // U ∈ π.parts}
  let vmap : Fin q → V := fun t => ⟨π.part (orb t.1), π.part_mem.mpr (Finset.mem_univ _)⟩
  have hvmap_inj : Function.Injective vmap := by
    intro t₁ t₂ hEq
    have hp_eq' : π.part (orb t₁.1) = π.part (orb t₂.1) := congrArg Subtype.val hEq
    have hmem : orb t₂.1 ∈ π.part (orb t₁.1) := by rw [hp_eq']; exact π.mem_part (Finset.mem_univ _)
    by_cases hsame : orb t₂.1 = orb t₁.1
    · have hfst : (orb t₁.1).1 = (orb t₂.1).1 := congrArg Prod.fst hsame.symm
      have hval : (⟨t₁.1, by omega⟩ : Fin p) = ⟨t₂.1, by omega⟩ := hedge_inj hfst
      exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hval)
    · have hmb : orb t₂.1 = mateBlock (orb t₁.1) := hmate_uniq _ _ hmem hsame
      -- Wait: mateBlock (orb t₁) = flip (orb (t₁ - 1)), which contradicts hno_flip!
      let t_prev : Fin q := ⟨if t₁.1 = 0 then q - 1 else t₁.1 - 1, by split_ifs <;> omega⟩
      have hstep_prev : step (orb t_prev.1) = orb t₁.1 := by
        dsimp [orb, t_prev]
        split_ifs with ht0
        · rw [← Function.iterate_succ_apply' step (q - 1) x₀, show (q - 1).succ = p by omega]
          simpa [ht0, orb] using hp_eq
        · rw [← Function.iterate_succ_apply' step (t₁.1 - 1) x₀, show (t₁.1 - 1).succ = t₁.1 by omega]
      have hfl_prev : flip (orb t_prev.1) = mateBlock (orb t₁.1) := by
        rw [← hstep_prev]; dsimp [step]; rw [hmate_inv]
      have hcontra : orb t₂.1 = flip (orb t_prev.1) := hmb.trans hfl_prev.symm
      rcases le_or_gt t_prev.1 t₂.1 with hle | hgt
      · have : step^[t₂.1 - t_prev.1] (orb t_prev.1) = flip (orb t_prev.1) := by
          dsimp [orb]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact hcontra
        exact (hno_flip _ _ this).elim
      · have : step^[t_prev.1 - t₂.1] (orb t₂.1) = flip (orb t₂.1) := by
          dsimp [orb]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
          change orb t_prev.1 = flip (orb t₂.1); rw [hcontra, hflip_inv]
        exact (hno_flip _ _ this).elim
  have hvmap_bij : Function.Bijective vmap :=
    (Fintype.bijective_iff_injective_and_card vmap).mpr ⟨hvmap_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcardV]⟩
  let eV : Fin q ≃ V := Equiv.ofBijective vmap hvmap_bij
  let emap : Fin q → Fin q := fun t => (orb t.1).1
  have hemap_inj : Function.Injective emap := fun t₁ t₂ h => by
    have hval : (⟨t₁.1, by omega⟩ : Fin p) = ⟨t₂.1, by omega⟩ := hedge_inj h
    exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hval)
  let eE : Fin q ≃ Fin q := Equiv.ofBijective emap
    ((Fintype.bijective_iff_injective_and_card emap).mpr ⟨hemap_inj, rfl⟩)
  -- Reindex both vertex sum (via eV) and edge product (via eE)!
  rw [homWeight_eq_vertex_sum, trace_pow_eq_cycle_sum (by omega) B]
  refine Fintype.sum_equiv (Equiv.arrowCongr eV.symm (Equiv.refl (Fin k))) _ _ fun ψ => ?_
  symm
  refine Fintype.prod_equiv eE _ _ fun t => ?_
  dsimp [eE, emap, Equiv.arrowCongr]
  have hnext_part : π.part (flip (orb t.1)) = π.part (orb ((t.1 + 1) % q)) := by
    have hstep_next : orb ((t.1 + 1) % q) = step (orb t.1) := by
      by_cases hlast : t.1 + 1 = q
      · rw [hlast, Nat.mod_self]; dsimp [orb]
        rw [← Function.iterate_succ_apply' step t.1 x₀, show t.1.succ = p by omega]
        exact hp_eq.symm
      · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [orb]
        exact Function.iterate_succ_apply' step t.1 x₀
    rw [hstep_next]; dsimp [step]; exact (hmate_part _).symm
  rcases horb : orb t.1 with ⟨m, s⟩
  have h1 : ψ (vmap t) = ψ ⟨π.part (m, s), π.part_mem.mpr (Finset.mem_univ _)⟩ := by
    dsimp [vmap]; congr 1; exact Subtype.ext (by dsimp only; rw [horb])
  have h2 : ψ (vmap ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) =
      ψ ⟨π.part (flip (m, s)), π.part_mem.mpr (Finset.mem_univ _)⟩ := by
    dsimp [vmap]; congr 1; exact Subtype.ext (by dsimp only; rw [← horb, hnext_part])
  change B (ψ (vmap t)) (ψ (vmap ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩)) =
    B (ψ ⟨π.part (m, 0), π.part_mem.mpr (Finset.mem_univ _)⟩)
      (ψ ⟨π.part (m, 1), π.part_mem.mpr (Finset.mem_univ _)⟩)
  rw [h1, h2]
  fin_cases s
  · rfl
  · dsimp [flip]
    have hsym := congrFun (congrFun hB_symm (ψ ⟨π.part (m, 0), π.part_mem.mpr (Finset.mem_univ _)⟩))
      (ψ ⟨π.part (m, 1), π.part_mem.mpr (Finset.mem_univ _)⟩)
    simpa [Matrix.transpose_apply] using hsym

/-- Real symmetric spectral trace bounds: if `B` is real symmetric with `matOpNorm B ≤ 1`,
    then `|tr(B^v)| ≤ tr(B^2)` for all `v ≥ 2` and `|tr(B^v)| ≤ tr(B^4)` for all `v ≥ 4`. -/
lemma abs_trace_pow_le_real_symm {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB_symm : Bᵀ = B) (hnorm : matOpNorm B ≤ 1) :
    (∀ v : ℕ, 2 ≤ v → |Matrix.trace (B ^ v)| ≤ Matrix.trace (B ^ 2)) ∧
    (∀ v : ℕ, 4 ≤ v → |Matrix.trace (B ^ v)| ≤ Matrix.trace (B ^ 4)) := by
  have hHerm : B.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let lam : Fin k → ℝ := hHerm.eigenvalues
  let U : Matrix (Fin k) (Fin k) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hspec : B = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
  have hUU : star U * U = 1 := by
    simp [U]
  have hpow_tr : ∀ v : ℕ, Matrix.trace (B ^ v) = ∑ i : Fin k, lam i ^ v := by
    intro v
    have hpow : B ^ v = U * Matrix.diagonal (fun i => lam i ^ v) * star U := by
      induction v with
      | zero =>
        simp only [pow_zero]
        have h1 : Matrix.diagonal (fun _ : Fin k => (1 : ℝ)) = 1 := Matrix.diagonal_one
        rw [h1, mul_one]
        simp [U]
      | succ v ih =>
        rw [pow_succ, ih, hspec]
        calc U * Matrix.diagonal (fun i => lam i ^ v) * star U * (U * Matrix.diagonal lam * star U)
            = U * Matrix.diagonal (fun i => lam i ^ v) * (star U * U) * Matrix.diagonal lam * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => lam i ^ v) * Matrix.diagonal lam) * star U := by
              rw [hUU, mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => lam i ^ (v + 1)) * star U := by
              have hdiag_eq : Matrix.diagonal (fun i => lam i ^ v * lam i) = Matrix.diagonal (fun i => lam i ^ (v + 1)) := rfl
              rw [Matrix.diagonal_mul_diagonal, hdiag_eq]
    rw [hpow, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  -- Bound |lam i| ≤ matOpNorm B ≤ 1!
  have hlam_le : ∀ i : Fin k, |lam i| ≤ 1 := by
    intro i
    have heig := hHerm.mulVec_eigenvectorBasis i
    let v : Fin k → ℝ := fun j => (hHerm.eigenvectorBasis i) j
    have hv_norm : ∑ j : Fin k, (v j) ^ 2 = 1 := by
      have h1 := hHerm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ j : Fin k, ‖v j‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) B) (hHerm.eigenvectorBasis i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hlhs : ∑ j : Fin k, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B (hHerm.eigenvectorBasis i)) j‖ ^ 2 = lam i ^ 2 := by
      have hrew : ∀ j : Fin k, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B (hHerm.eigenvectorBasis i)) j‖ ^ 2 =
          lam i ^ 2 * (v j) ^ 2 := fun j => by
        have hj : (B.mulVec v) j = lam i * v j := by
          have := congrFun heig j
          simpa [v, lam, Pi.smul_apply, smul_eq_mul] using this
        change ‖(B.mulVec v) j‖ ^ 2 = lam i ^ 2 * (v j) ^ 2
        rw [hj, Real.norm_eq_abs, sq_abs, mul_pow]
      simp_rw [hrew, ← Finset.mul_sum, hv_norm, mul_one]
    have hrhs : ∑ j : Fin k, ‖(hHerm.eigenvectorBasis i) j‖ ^ 2 = 1 := by
      simpa [v, Real.norm_eq_abs, sq_abs] using hv_norm
    rw [hlhs, hrhs, mul_one, ← matOpNorm_eq_toEuclideanCLM] at hsq
    have hle1 : lam i ^ 2 ≤ 1 := hsq.trans (by nlinarith [matOpNorm_nonneg B])
    rw [← sq_abs] at hle1
    nlinarith [abs_nonneg (lam i)]
  constructor
  · intro v hv
    rw [hpow_tr v, hpow_tr 2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_pow, show |lam i| ^ v = |lam i| ^ (v - 2) * |lam i| ^ 2 by rw [← pow_add, Nat.sub_add_cancel hv],
      sq_abs]
    calc |lam i| ^ (v - 2) * lam i ^ 2 ≤ 1 * lam i ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hlam_le i)) (sq_nonneg _)
      _ = lam i ^ 2 := one_mul _
  · intro v hv
    rw [hpow_tr v, hpow_tr 4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_pow, show |lam i| ^ v = |lam i| ^ (v - 4) * |lam i| ^ 4 by rw [← pow_add, Nat.sub_add_cancel hv]]
    have h4 : |lam i| ^ 4 = lam i ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4]
    calc |lam i| ^ (v - 4) * lam i ^ 4 ≤ 1 * lam i ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hlam_le i))
            (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) 2)
      _ = lam i ^ 4 := one_mul _

/-- Elementary bound `tr(B^2) ≤ k * M_row * M_entry` for symmetric `B`. -/
lemma trace_sq_le_row_entry {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB_symm : Bᵀ = B) {M_row M_entry : ℝ} (hMe_nn : 0 ≤ M_entry)
    (hrow : ∀ a : Fin k, (∑ b : Fin k, |B a b|) ≤ M_row)
    (hentry : ∀ a b : Fin k, |B a b| ≤ M_entry) :
    Matrix.trace (B ^ 2) ≤ (k : ℝ) * M_row * M_entry := by
  have htr : Matrix.trace (B ^ 2) = ∑ a : Fin k, ∑ b : Fin k, (B a b) ^ 2 := by
    rw [sq, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsym := congrFun (congrFun hB_symm b) a
    rw [Matrix.transpose_apply] at hsym
    rw [hsym, sq]
  rw [htr]
  calc ∑ a : Fin k, ∑ b : Fin k, (B a b) ^ 2
      ≤ ∑ a : Fin k, ∑ b : Fin k, |B a b| * M_entry := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (hentry a b) (abs_nonneg _)
    _ = ∑ a : Fin k, (∑ b : Fin k, |B a b|) * M_entry :=
        Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _a : Fin k, M_row * M_entry :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hrow a) hMe_nn
    _ = (k : ℝ) * M_row * M_entry := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Unified bounds on `tildeL (B_R.map ofReal) q`:
    1. Universal bound (all `q ≥ 1`): `‖tildeL B q‖ ≤ C_q * (H_row + k / r)`.
    2. High-order bound (`q ≥ 4`): `‖tildeL B q‖ ≤ C_q * (H_row + k / r^2 + tr(B_R^4))`. -/
lemma norm_tildeL_bounds (q : ℕ) (hq : 1 ≤ q) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ {k : ℕ} (B_R : Matrix (Fin k) (Fin k) ℝ) {r : ℝ},
        1 ≤ r → B_Rᵀ = B_R → (∀ a, B_R a a = 0) →
        matOpNorm B_R ≤ 1 →
        (∀ a : Fin k, (∑ b : Fin k, |B_R a b|) ≤ 2) →
        (∀ a b : Fin k, |B_R a b| ≤ 1 / r) →
        let H_row : ℝ := ∑ a : Fin k, |∑ b : Fin k, B_R a b|
        ‖tildeL (B_R.map Complex.ofReal) q‖ ≤ C_q * (H_row + (k : ℝ) / r) ∧
        (4 ≤ q → ‖tildeL (B_R.map Complex.ofReal) q‖ ≤
          C_q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4))) := by
  classical
  let N_part : ℝ := ((Fintype.card (Finpartition (Finset.univ : Finset (Fin q × Fin 2))) : ℕ) : ℝ)
  let C_q : ℝ := (N_part + 1) * ((2 * q).factorial : ℝ) * (2 : ℝ) ^ q
  refine ⟨C_q, by positivity, ?_⟩
  intro k B_R r hr hsym hdiag hop hrow hentry H_row
  let B := B_R.map Complex.ofReal
  have hr_pos : 0 < r := by linarith
  have hB_symm : Bᵀ = B := by
    ext a b; exact congrArg Complex.ofReal (congrFun (congrFun hsym a) b)
  have hB_diag : ∀ a, B a a = 0 := fun a => by simp [B, hdiag a]
  have hB_row : ∀ a : Fin k, (∑ b : Fin k, ‖B a b‖) ≤ 2 := fun a => by
    simpa [B, Real.norm_eq_abs] using hrow a
  have hB_ent : ∀ a b : Fin k, ‖B a b‖ ≤ 1 / r := fun a b => by
    simpa [B, Real.norm_eq_abs] using hentry a b
  have hH_row_eq : (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) = H_row := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (∑ b : Fin k, B a b) = ((∑ b : Fin k, B_R a b : ℝ) : ℂ) := by simp [B]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htr2_le : Matrix.trace (B_R ^ 2) ≤ 2 * ((k : ℝ) / r) := by
    have := trace_sq_le_row_entry B_R hsym (by positivity) hrow hentry
    linarith [show (k : ℝ) * 2 * (1 / r) = 2 * ((k : ℝ) / r) by ring]
  have ⟨htr_ge2, htr_ge4⟩ := abs_trace_pow_le_real_symm B_R hsym hop
  have htr4_nn : 0 ≤ Matrix.trace (B_R ^ 4) := by
    have h0 := htr_ge4 4 le_rfl
    linarith [abs_nonneg (Matrix.trace (B_R ^ 4))]
  have htr_map : ∀ v : ℕ, Matrix.trace (B ^ v) = ((Matrix.trace (B_R ^ v) : ℝ) : ℂ) := fun v => by
    have hpow : B ^ v = (B_R ^ v).map Complex.ofReal := by
      induction v with
      | zero => ext a b; simp [B, Matrix.one_apply]; split_ifs <;> simp
      | succ v ih =>
        rw [pow_succ, pow_succ, ih]
        ext a b; simp [B, Matrix.mul_apply]
    rw [hpow, Matrix.trace, Matrix.trace]; simp
  have hmu_le : ∀ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
      ‖(partMu π : ℂ)‖ ≤ ((2 * q).factorial : ℝ) := fun π => by
    have hnat : (∏ U ∈ π.parts, (U.card - 1).factorial) ≤ (2 * q).factorial := by
      -- Since ∑ U, U.card = 2q, ∏ (U.card - 1)! ≤ ∏ U.card! ≤ (∑ U.card)! = (2q)!
      have hprod_le : ∀ (s : Finset (Finset (Fin q × Fin 2))),
          (∏ U ∈ s, U.card.factorial) ≤ (∑ U ∈ s, U.card).factorial := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert U t hU iht =>
          rw [Finset.prod_insert hU, Finset.sum_insert hU]
          calc U.card.factorial * ∏ W ∈ t, W.card.factorial
              ≤ U.card.factorial * (∑ W ∈ t, W.card).factorial := Nat.mul_le_mul_left _ iht
            _ ≤ (U.card + ∑ W ∈ t, W.card).factorial := by
                have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right U.card (∑ W ∈ t, W.card))
                rw [Nat.add_sub_cancel_left] at hch
                have hpos : 1 ≤ (U.card + ∑ W ∈ t, W.card).choose U.card :=
                  Nat.choose_pos (Nat.le_add_right _ _)
                rw [← hch, mul_assoc]
                exact Nat.le_mul_of_pos_left _ hpos
      have h1 : (∏ U ∈ π.parts, (U.card - 1).factorial) ≤ ∏ U ∈ π.parts, U.card.factorial := by
        gcongr with U _; exact Nat.sub_le _ _
      have hsum : ∑ U ∈ π.parts, U.card = 2 * q := by
        have hbi : (Finset.univ : Finset (Fin q × Fin 2)) = π.parts.biUnion id := by
          ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
          exact ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x), π.mem_part (Finset.mem_univ x)⟩
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at hc
        simp only [id_eq] at hc; linarith
      exact h1.trans ((hprod_le π.parts).trans (by rw [hsum]))
    have habs : |(partMu π : ℝ)| = ((∏ U ∈ π.parts, (U.card - 1).factorial : ℕ) : ℝ) := by
      unfold partMu; push_cast
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun U _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnorm : ‖(partMu π : ℂ)‖ = |(partMu π : ℝ)| := by
      rw [← Complex.ofReal_intCast (partMu π), Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, habs]; exact Nat.cast_le.mpr hnat
  -- Bound each connected partition π!
  have hpi_bd : ∀ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
      IsConnectedPart π →
      ‖homWeight B π‖ ≤ (2 : ℝ) ^ q * (H_row + (k : ℝ) / r) ∧
      (4 ≤ q → ‖homWeight B π‖ ≤ (2 : ℝ) ^ q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4))) := by
    intro π hconn
    by_cases hloop : ∃ m₀ : Fin q, π.part (m₀, 0) = π.part (m₀, 1)
    · obtain ⟨m₀, hm₀⟩ := hloop
      rw [homWeight_eq_zero_of_loop B hB_diag π m₀ hm₀, norm_zero]
      exact ⟨by positivity, fun _ => by positivity⟩
    push Not at hloop
    by_cases hleaf : ∃ U₁ ∈ π.parts, U₁.card = 1
    · obtain ⟨U₁, hU₁, hcard1⟩ := hleaf
      have hl := homWeight_leaf_bound hq B hB_symm hB_diag (by norm_num : (1 : ℝ) ≤ 2)
        (by positivity) (div_le_one_of_le₀ hr hr_pos.le) hB_row hB_ent π hconn U₁ hU₁ hcard1
      rw [hH_row_eq] at hl
      have h2le : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      constructor
      · exact hl.trans (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) / r by positivity, show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity])
      · intro _; exact hl.trans (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) / r ^ 2 by positivity, show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity])
    · -- No leaf: every block U ∈ π.parts has U.card ≥ 2!
      push Not at hleaf
      have hdeg2 : ∀ U ∈ π.parts, 2 ≤ U.card := fun U hU => by
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr
          (finpart_nonempty π hU)
        have hne1 := hleaf U hU
        omega
      have hsum_card : ∑ U ∈ π.parts, U.card = 2 * q := by
        have hbi : (Finset.univ : Finset (Fin q × Fin 2)) = π.parts.biUnion id := by
          ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
          exact ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x), π.mem_part (Finset.mem_univ x)⟩
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at hc
        simp only [id_eq] at hc; linarith
      have hv_le_q : π.parts.card ≤ q := by
        have h2v : 2 * π.parts.card ≤ ∑ U ∈ π.parts, U.card := by
          calc 2 * π.parts.card = ∑ _U ∈ π.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ U ∈ π.parts, U.card := Finset.sum_le_sum hdeg2
        omega
      by_cases hexcess : π.parts.card + 1 ≤ q
      · have hex := homWeight_excess_bound hq B hB_symm (by norm_num : (1 : ℝ) ≤ 2)
          (by positivity) (div_le_one_of_le₀ hr hr_pos.le) hB_row hB_ent π hconn hexcess
        have h2le : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        have hdiv : (k : ℝ) * (2 : ℝ) ^ (q - 1) * (1 / r) ^ 2 ≤ (2 : ℝ) ^ q * ((k : ℝ) / r ^ 2) := by
          rw [show (k : ℝ) * (2 : ℝ) ^ (q - 1) * (1 / r) ^ 2 = (2 : ℝ) ^ (q - 1) * ((k : ℝ) / r ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
        have hr2_le : (k : ℝ) / r ^ 2 ≤ (k : ℝ) / r :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hr_pos (by nlinarith)
        constructor
        · exact hex.trans (hdiv.trans (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity]))
        · intro _; exact hex.trans (hdiv.trans (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity]))
      · -- Zero excess: π.parts.card = q and every block has card 2!
        have hv_eq : π.parts.card = q := by omega
        -- Cannot have q = 1 (since a 1-edge loop-free partition has 2 blocks, contradicting π.parts.card = 1)!
        have hq2 : 2 ≤ q := by
          by_contra hlt; push Not at hlt
          have hq1 : q = 1 := by omega
          subst hq1
          have hne01 := hloop ⟨0, by omega⟩
          have h2le : 2 ≤ π.parts.card := by
            have hsub : ({π.part (⟨0, by omega⟩, 0), π.part (⟨0, by omega⟩, 1)} : Finset _) ⊆ π.parts := by
              intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
              rcases hU with rfl | rfl <;> exact π.part_mem.mpr (Finset.mem_univ _)
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne01] at this; exact this
          omega
        rw [homWeight_cycle_eq_trace hq2 B hB_symm π hconn hloop hv_eq hdeg2, htr_map,
          Complex.norm_real, Real.norm_eq_abs]
        have h2q_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
        constructor
        · have h1 := (htr_ge2 q hq2).trans htr2_le
          have h2 : 2 * ((k : ℝ) / r) ≤ (2 : ℝ) ^ q * ((k : ℝ) / r) :=
            mul_le_mul_of_nonneg_right h2q_ge2 (by positivity)
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity]
        · intro hq4
          have h1 := htr_ge4 q hq4
          have h2q_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := by linarith
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) / r ^ 2 by positivity]
  -- Sum over all π ∈ Finpartition (Fin q × Fin 2)!
  have hfac_ge1 : (1 : ℝ) ≤ ((2 ^ q * q.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) q) (Nat.factorial_pos q)
  have hinv_le1 : ‖((2 ^ q * q.factorial : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hfac_ge1
  unfold tildeL
  have hq0 : q ≠ 0 := by omega
  simp only [hq0, ↓reduceIte, norm_mul]
  constructor
  · calc ‖((2 ^ q * q.factorial : ℕ) : ℂ)⁻¹‖ *
          ‖∑ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖
        ≤ 1 * ∑ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            ‖if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖ :=
          mul_le_mul hinv_le1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ∑ _π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            (((2 * q).factorial : ℝ) * ((2 : ℝ) ^ q * (H_row + (k : ℝ) / r))) := by
          rw [one_mul]; refine Finset.sum_le_sum fun π _ => ?_
          split_ifs with hc
          · rw [norm_mul]
            exact mul_le_mul (hmu_le π) (hpi_bd π hc).1 (norm_nonneg _) (Nat.cast_nonneg _)
          · rw [norm_zero]; positivity
      _ = N_part * (((2 * q).factorial : ℝ) * ((2 : ℝ) ^ q * (H_row + (k : ℝ) / r))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ C_q * (H_row + (k : ℝ) / r) := by
          dsimp [C_q]; nlinarith [show (0 : ℝ) ≤ ((2 * q).factorial : ℝ) * (2 : ℝ) ^ q * (H_row + (k : ℝ) / r) by positivity]
  · intro hq4
    calc ‖((2 ^ q * q.factorial : ℕ) : ℂ)⁻¹‖ *
          ‖∑ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖
        ≤ 1 * ∑ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            ‖if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖ :=
          mul_le_mul hinv_le1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ∑ _π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            (((2 * q).factorial : ℝ) * ((2 : ℝ) ^ q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4)))) := by
          rw [one_mul]; refine Finset.sum_le_sum fun π _ => ?_
          split_ifs with hc
          · rw [norm_mul]
            exact mul_le_mul (hmu_le π) ((hpi_bd π hc).2 hq4) (norm_nonneg _) (Nat.cast_nonneg _)
          · rw [norm_zero]; positivity
      _ = N_part * (((2 * q).factorial : ℝ) * ((2 : ℝ) ^ q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ C_q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4)) := by
          dsimp [C_q]
          nlinarith [show (0 : ℝ) ≤ ((2 * q).factorial : ℝ) * (2 : ℝ) ^ q * (H_row + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4)) by positivity]

/-! ### Part 3: Explicit Orders `i = 1, 2, 3` (`paper.tex` lines 739–750) -/

/-- Exact order-1 cumulant: `tildeL B 1 = (1 / 2) * ∑ a b, B a b`. -/
lemma tildeL_one_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) (hB_diag : ∀ a, B a a = 0) :
    tildeL B 1 = (1 / 2 : ℂ) * ∑ a : Fin k, ∑ b : Fin k, B a b := by
  have h1 := matchingPolyCoeff_eq_bell_exp_tildeL (j := 1) le_rfl B hB_symm hB_diag
  have hrhs : ∑ c ∈ Finset.Icc 1 1, ((c.factorial : ℂ)⁻¹) *
      ∑ α ∈ posComp c 1, ∏ r : Fin c, tildeL B (α r) = tildeL B 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hpc : posComp 1 1 = {fun _ => 1} := by
      ext α; simp only [mem_posComp, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro ⟨_, h⟩; funext i; fin_cases i; exact h
      · rintro rfl; exact ⟨fun _ => le_rfl, rfl⟩
    rw [hpc, Finset.sum_singleton, Fin.prod_univ_one]; simp
  rw [hrhs] at h1
  rw [← h1, matchingPolyCoeff_eq_mobius_hom B hB_symm hB_diag]
  -- By finpartition_mobius_inj backward: ∑ π, μ(π) homWeight = ∑ φ injective, B_{φ(0,0), φ(0,1)} = ∑ a b, B a b!
  have hmob := (finpartition_mobius_inj (Finset.univ : Finset (Fin 1 × Fin 2))
    (fun φ : Fin 1 × Fin 2 → Fin k => B (φ (0, 0)) (φ (0, 1)))).symm
  have hrew : (∑ π : Finpartition (Finset.univ : Finset (Fin 1 × Fin 2)), (partMu π : ℂ) * homWeight B π) =
      ∑ φ : Fin 1 × Fin 2 → Fin k, if Set.InjOn φ ((Finset.univ : Finset (Fin 1 × Fin 2)) : Set _) then
        B (φ (0, 0)) (φ (0, 1)) else 0 := by
    simp only [homWeight, Fin.prod_univ_one]
    exact hmob
  rw [hrew]
  -- Since B a a = 0, injective φ : Fin 1 × Fin 2 → Fin k sums to ∑ a b, B a b!
  let e2 : (Fin 1 × Fin 2 → Fin k) ≃ (Fin k × Fin k) :=
    { toFun := fun φ => (φ (0, 0), φ (0, 1))
      invFun := fun p ⟨_, s⟩ => if s = 0 then p.1 else p.2
      left_inv := fun φ => funext fun ⟨m, s⟩ => by fin_cases m; fin_cases s <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e2 _ (fun p : Fin k × Fin k => B p.1 p.2) (fun φ => by
    dsimp [e2]
    by_cases hne : φ (0, 0) = φ (0, 1)
    · have hni : ¬ Set.InjOn φ ((Finset.univ : Finset (Fin 1 × Fin 2)) : Set _) := fun hinj => by
        have := hinj (Finset.mem_coe.mpr (Finset.mem_univ (0, 0))) (Finset.mem_coe.mpr (Finset.mem_univ (0, 1))) hne
        simp at this
      simp only [hni, ↓reduceIte]; rw [hne, hB_diag]
    · have hi : Set.InjOn φ ((Finset.univ : Finset (Fin 1 × Fin 2)) : Set _) := fun x _ y _ hxy => by
        rcases x with ⟨mx, sx⟩; rcases y with ⟨my, sy⟩
        fin_cases mx; fin_cases my; fin_cases sx <;> fin_cases sy <;> simp_all
      simp only [hi, ↓reduceIte])]
  rw [Fintype.sum_prod_type]
  norm_num

/-- Exact order-2 cumulant (`paper.tex` line 742):
    `tildeL B 2 = (1 / 4) * tr(B^2) - (1 / 2) * ∑ a, (∑ b, B a b)^2`. -/
lemma tildeL_two_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) (hB_diag : ∀ a, B a a = 0) :
    tildeL B 2 = (1 / 4 : ℂ) * Matrix.trace (B ^ 2) - (1 / 2 : ℂ) * ∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2 := by
  have h2 := matchingPolyCoeff_eq_bell_exp_tildeL (j := 2) (by norm_num) B hB_symm hB_diag
  -- Expand RHS of h2 = tildeL B 2 + (1 / 2) * (tildeL B 1)^2!
  have hrhs : ∑ c ∈ Finset.Icc 1 2, ((c.factorial : ℂ)⁻¹) *
      ∑ α ∈ posComp c 2, ∏ r : Fin c, tildeL B (α r) =
      tildeL B 2 + (1 / 2 : ℂ) * (tildeL B 1) ^ 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have hpc1 : posComp 1 2 = {fun _ => 2} := by
      ext α; simp only [mem_posComp, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro ⟨_, h⟩; funext i; fin_cases i; exact h
      · rintro rfl; exact ⟨fun _ => by norm_num, rfl⟩
    have hpc2 : posComp 2 2 = {fun _ => 1} := by
      ext α; simp only [mem_posComp, Finset.mem_singleton, Fin.sum_univ_two]
      constructor
      · intro ⟨h1, h2⟩
        have ha0 := h1 0; have ha1 := h1 1
        funext i; fin_cases i <;> dsimp <;> omega
      · rintro rfl; exact ⟨fun _ => le_rfl, by norm_num⟩
    rw [hpc1, hpc2, Finset.sum_singleton, Finset.sum_singleton, Fin.prod_univ_one, Fin.prod_univ_two]
    norm_num; ring
  rw [hrhs] at h2
  -- Compute matchingPolyCoeff B 2 via finpartition_mobius_inj: 8 * matchingPolyCoeff B 2 = ∑_{a,b,c,d distinct} B_{ab} B_{cd}!
  have hmob := (finpartition_mobius_inj (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun φ : Fin 2 × Fin 2 → Fin k => B (φ (0, 0)) (φ (0, 1)) * B (φ (1, 0)) (φ (1, 1)))).symm
  have hmc2 : matchingPolyCoeff B 2 =
      (1 / 8 : ℂ) * ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then B a b * B c d else 0 := by
    rw [matchingPolyCoeff_eq_mobius_hom B hB_symm hB_diag]
    have hrew : (∑ π : Finpartition (Finset.univ : Finset (Fin 2 × Fin 2)), (partMu π : ℂ) * homWeight B π) =
        ∑ φ : Fin 2 × Fin 2 → Fin k,
          if Set.InjOn φ ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set _) then
            B (φ (0, 0)) (φ (0, 1)) * B (φ (1, 0)) (φ (1, 1)) else 0 := by
      simp only [homWeight, Fin.prod_univ_two]
      exact hmob
    rw [hrew]
    let e4 : (Fin 2 × Fin 2 → Fin k) ≃ ((Fin k × Fin k) × (Fin k × Fin k)) :=
      { toFun := fun φ => ((φ (0, 0), φ (0, 1)), (φ (1, 0), φ (1, 1)))
        invFun := fun p ⟨m, s⟩ =>
          if m = 0 then (if s = 0 then p.1.1 else p.1.2)
          else (if s = 0 then p.2.1 else p.2.2)
        left_inv := fun φ => funext fun ⟨m, s⟩ => by fin_cases m <;> fin_cases s <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.sum_equiv e4 _ (fun p : (Fin k × Fin k) × (Fin k × Fin k) =>
        if p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
        then B p.1.1 p.1.2 * B p.2.1 p.2.2 else 0) (fun φ => by
      dsimp [e4]
      have hiff : Set.InjOn φ ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set _) ↔
          (φ (0, 0) ≠ φ (0, 1) ∧ φ (0, 0) ≠ φ (1, 0) ∧ φ (0, 0) ≠ φ (1, 1) ∧
           φ (0, 1) ≠ φ (1, 0) ∧ φ (0, 1) ≠ φ (1, 1) ∧ φ (1, 0) ≠ φ (1, 1)) := by
        constructor
        · intro hinj
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (intro h; have := hinj (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) h; simp at this)
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩ x _ y _ hxy
          rcases x with ⟨mx, sx⟩; rcases y with ⟨my, sy⟩
          fin_cases mx <;> fin_cases my <;> fin_cases sx <;> fin_cases sy <;>
            first | rfl | exact (h1 hxy).elim | exact (h1 hxy.symm).elim |
              exact (h2 hxy).elim | exact (h2 hxy.symm).elim |
              exact (h3 hxy).elim | exact (h3 hxy.symm).elim |
              exact (h4 hxy).elim | exact (h4 hxy.symm).elim |
              exact (h5 hxy).elim | exact (h5 hxy.symm).elim |
              exact (h6 hxy).elim | exact (h6 hxy.symm).elim
      simp only [hiff])]
    simp only [Fintype.sum_prod_type]
    norm_num
  -- Inclusion-exclusion on (a,b,c,d) with B a a = 0 and Bᵀ = B:
  -- S₁² = (∑_{a,b} B a b)² = ∑_{disj} + 4 * (∑_a (∑_b B a b)² - tr B²) + 2 * tr B²!
  have htr2 : Matrix.trace (B ^ 2) = ∑ a : Fin k, ∑ b : Fin k, B a b ^ 2 := by
    rw [sq, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsym := congrFun (congrFun hB_symm b) a
    rw [Matrix.transpose_apply] at hsym
    rw [hsym, sq]
  have hS1_sq : (∑ a : Fin k, ∑ b : Fin k, B a b) ^ 2 =
      (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then B a b * B c d else 0) +
      4 * (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - 2 * Matrix.trace (B ^ 2) := by
    -- Express every term as a 4-fold sum over (a,b,c,d) and compare pointwise using B x x = 0 and Bᵀ = B!
    have hsym : ∀ x y : Fin k, B x y = B y x := fun x y => by
      have := congrFun (congrFun hB_symm y) x; simpa [Matrix.transpose_apply] using this
    have hLHS : (∑ a : Fin k, ∑ b : Fin k, B a b) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k, B a b * B c d := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
    have hstar : ∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, B a b * B a c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    have h4star : 4 * (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - 2 * Matrix.trace (B ^ 2) =
        ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          ((if a = c ∧ b ≠ d then B a b * B c d else 0) +
           (if a = d ∧ b ≠ c then B a b * B c d else 0) +
           (if b = c ∧ a ≠ d then B a b * B c d else 0) +
           (if b = d ∧ a ≠ c then B a b * B c d else 0) +
           (if a = c ∧ b = d then B a b * B c d else 0) +
           (if a = d ∧ b = c then B a b * B c d else 0)) := by
      have hterm1 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if a = c ∧ b ≠ d then B a b * B c d else 0) =
          (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - Matrix.trace (B ^ 2) := by
        rw [hstar, htr2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [eq_sub_iff_add_eq]
          have hsum_eq : ∑ d : Fin k, B a b * B a d =
              (∑ d : Fin k, if b ≠ d then B a b * B a d else 0) + B a b ^ 2 := by
            rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun d => B a b * B a d) (a := b) (Finset.mem_univ b)]
            rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun d => if b ≠ d then B a b * B a d else 0) (a := b) (Finset.mem_univ b)]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
            rw [add_comm, sq]
            exact congrArg (· + B a b * B a b)
              (Finset.sum_congr rfl fun d hd => by simp [(Finset.mem_erase.mp hd).1.symm])
          rw [hsum_eq]
          refine congrArg (· + B a b ^ 2) (Finset.sum_congr rfl fun d _ => by simp)
        · intro c _ hca; exact Finset.sum_eq_zero fun d _ => by simp [hca.symm]
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hterm2 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if a = d ∧ b ≠ c then B a b * B c d else 0) =
          (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - Matrix.trace (B ^ 2) := by
        rw [← hterm1]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
          rw [hsym d c]
      have hterm3 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if b = c ∧ a ≠ d then B a b * B c d else 0) =
          (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - Matrix.trace (B ^ 2) := by
        rw [← hterm1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hsym b a]
      have hterm4 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if b = d ∧ a ≠ c then B a b * B c d else 0) =
          (∑ a : Fin k, (∑ b : Fin k, B a b) ^ 2) - Matrix.trace (B ^ 2) := by
        rw [← hterm2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hsym b a]
      have hterm5 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if a = c ∧ b = d then B a b * B c d else 0) = Matrix.trace (B ^ 2) := by
        rw [htr2]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [sq]
          · intro d _ hdb; simp [hdb.symm]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro c _ hca; exact Finset.sum_eq_zero fun d _ => by simp [hca.symm]
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hterm6 : (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
          if a = d ∧ b = c then B a b * B c d else 0) = Matrix.trace (B ^ 2) := by
        rw [← hterm5]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hsym d c]
      simp only [Finset.sum_add_distrib]
      rw [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6]; ring
    rw [hLHS, add_sub_assoc, h4star]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hab : a = b
    · subst hab; simp [hB_diag]
    · by_cases hcd : c = d
      · subst hcd; simp [hB_diag]
      · by_cases hac : a = c
        · subst hac
          by_cases hbd : b = d
          · subst hbd; simp [hab, Ne.symm hab]
          · simp [hab, hcd, hbd, Ne.symm hab]
        · by_cases had : a = d
          · subst had
            by_cases hbc : b = c
            · subst hbc; simp [hab, Ne.symm hab]
            · simp [hab, hcd, hac, hbc, Ne.symm hab]
          · by_cases hbc : b = c
            · subst hbc; simp [hab, hcd, had]
            · by_cases hbd : b = d
              · subst hbd; simp [hab, hcd, hac, hbc]
              · simp [hab, hcd, hac, had, hbc, hbd]
  rw [hmc2, tildeL_one_eq B hB_symm hB_diag] at h2
  have hsolve : tildeL B 2 =
      (1 / 8 : ℂ) * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then B a b * B c d else 0) -
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ∑ a : Fin k, ∑ b : Fin k, B a b) ^ 2 := by
    linear_combination -h2
  rw [hsolve]
  linear_combination -(1 / 8 : ℂ) * hS1_sq

/-- Canonical triangle partition on `Fin 3 × Fin 2` parameterized by `(s₁, s₂, b) : Fin 2 × Fin 2 × Fin 2`. -/
private def triPart (s₁ s₂ b : Fin 2) : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)) :=
  let flip2 : Fin 2 → Fin 2 := fun s => if s = 0 then 1 else 0
  let C : Finset (Fin 3 × Fin 2) := {(1, s₁), (2, s₂)}
  let xA : Fin 3 × Fin 2 := if b = 0 then (1, flip2 s₁) else (2, flip2 s₂)
  let xD : Fin 3 × Fin 2 := if b = 0 then (2, flip2 s₂) else (1, flip2 s₁)
  let A : Finset (Fin 3 × Fin 2) := {(0, 0), xA}
  let D : Finset (Fin 3 × Fin 2) := {(0, 1), xD}
  have hflip2_ne : ∀ s : Fin 2, flip2 s ≠ s := fun s => by fin_cases s <;> decide
  have hflip2_or : ∀ s s₀ : Fin 2, s = s₀ ∨ s = flip2 s₀ := fun s s₀ => by
    fin_cases s <;> fin_cases s₀ <;> simp [flip2]
  have hxA_ne0 : xA.1 ≠ 0 := by fin_cases b <;> simp [xA]
  have hxD_ne0 : xD.1 ≠ 0 := by fin_cases b <;> simp [xD]
  have hxAD_ne : xA.1 ≠ xD.1 := by fin_cases b <;> simp [xA, xD]
  have hxA_notC : xA ∉ C := by
    fin_cases b
    · intro h
      change (1, flip2 s₁) ∈ ({(1, s₁), (2, s₂)} : Finset _) at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hflip2_ne s₁ h2
      · exact absurd h1 (by decide)
    · intro h
      change (2, flip2 s₂) ∈ ({(1, s₁), (2, s₂)} : Finset _) at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact hflip2_ne s₂ h2
  have hxD_notC : xD ∉ C := by
    fin_cases b
    · intro h
      change (2, flip2 s₂) ∈ ({(1, s₁), (2, s₂)} : Finset _) at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact hflip2_ne s₂ h2
    · intro h
      change (1, flip2 s₁) ∈ ({(1, s₁), (2, s₂)} : Finset _) at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hflip2_ne s₁ h2
      · exact absurd h1 (by decide)
  have hdisj_AD : Disjoint A D := Finset.disjoint_left.mpr fun z hzA hzD => by
    simp only [A, D, Finset.mem_insert, Finset.mem_singleton] at hzA hzD
    rcases hzA with rfl | rfl <;> rcases hzD with h | h
    · exact absurd h (by decide)
    · exact hxD_ne0 (congrArg Prod.fst h).symm
    · exact hxA_ne0 (congrArg Prod.fst h)
    · exact hxAD_ne (congrArg Prod.fst h)
  have hdisj_AC : Disjoint A C := Finset.disjoint_left.mpr fun z hzA hzC => by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with rfl | rfl
    · simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hzC
      rcases hzC with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact hxA_notC hzC
  have hdisj_DC : Disjoint D C := Finset.disjoint_left.mpr fun z hzD hzC => by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
    rcases hzD with rfl | rfl
    · simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hzC
      rcases hzC with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact hxD_notC hzC
  { parts := {A, D, C}
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro U hU V hV hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hU hV
      rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_AD
      · exact hdisj_AC
      · exact hdisj_AD.symm
      · exact (hne rfl).elim
      · exact hdisj_DC
      · exact hdisj_AC.symm
      · exact hdisj_DC.symm
      · exact (hne rfl).elim
    sup_parts := by
      ext ⟨m, s⟩
      simp only [Finset.mem_univ, Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      fin_cases m
      · fin_cases s
        · exact ⟨A, Or.inl rfl, Finset.mem_insert_self _ _⟩
        · exact ⟨D, Or.inr (Or.inl rfl), Finset.mem_insert_self _ _⟩
      · rcases hflip2_or s s₁ with rfl | rfl
        · exact ⟨C, Or.inr (Or.inr rfl), Finset.mem_insert_self _ _⟩
        · fin_cases b
          · exact ⟨A, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨D, Or.inr (Or.inl rfl), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · rcases hflip2_or s s₂ with rfl | rfl
        · exact ⟨C, Or.inr (Or.inr rfl), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · fin_cases b
          · exact ⟨D, Or.inr (Or.inl rfl), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨A, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.insert_nonempty _ _).ne_empty.symm,
        (Finset.insert_nonempty _ _).ne_empty.symm,
        (Finset.insert_nonempty _ _).ne_empty.symm⟩ }

/-- Predicate characterizing the 8 triangle partitions on `Fin 3 × Fin 2`. -/
private def IsTriPart3 (π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2))) : Prop :=
  IsConnectedPart π ∧ (∀ m : Fin 3, π.part (m, 0) ≠ π.part (m, 1)) ∧
  π.parts.card = 3 ∧ (∀ U ∈ π.parts, U.card = 2)

private lemma card_triPart3_eq_eight [DecidablePred IsTriPart3] :
    (Finset.univ.filter IsTriPart3).card = 8 := by
  classical
  let flip2 : Fin 2 → Fin 2 := fun s => if s = 0 then 1 else 0
  let mkTri : Fin 2 × Fin 2 × Fin 2 → Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)) :=
    fun ⟨s₁, s₂, b⟩ => triPart s₁ s₂ b
  have hmk_tri : ∀ t : Fin 2 × Fin 2 × Fin 2, IsTriPart3 (mkTri t) := by
    intro ⟨s₁, s₂, b⟩
    let C : Finset (Fin 3 × Fin 2) := {(1, s₁), (2, s₂)}
    let xA : Fin 3 × Fin 2 := if b = 0 then (1, flip2 s₁) else (2, flip2 s₂)
    let xD : Fin 3 × Fin 2 := if b = 0 then (2, flip2 s₂) else (1, flip2 s₁)
    let A : Finset (Fin 3 × Fin 2) := {(0, 0), xA}
    let D : Finset (Fin 3 × Fin 2) := {(0, 1), xD}
    have hparts_def : (mkTri (s₁, s₂, b)).parts = {A, D, C} := rfl
    have hxA_ne0 : xA.1 ≠ 0 := by fin_cases b <;> simp [xA]
    have hxD_ne0 : xD.1 ≠ 0 := by fin_cases b <;> simp [xD]
    have hA_ne_D : A ≠ D := fun h => by
      have hmem : (0, 0) ∈ D := h ▸ Finset.mem_insert_self _ _
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact absurd h1 (by decide)
      · exact hxD_ne0 (congrArg Prod.fst h2).symm
    have hA_ne_C : A ≠ C := fun h => by
      have hmem : (0, 0) ∈ C := h ▸ Finset.mem_insert_self _ _
      simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    have hD_ne_C : D ≠ C := fun h => by
      have hmem : (0, 1) ∈ C := h ▸ Finset.mem_insert_self _ _
      simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    have hparts_card : (mkTri (s₁, s₂, b)).parts.card = 3 := by
      rw [hparts_def, Finset.card_insert_of_notMem (by simp [hA_ne_D, hA_ne_C]),
        Finset.card_insert_of_notMem (by simp [hD_ne_C]), Finset.card_singleton]
    have hcard2 : ∀ U ∈ (mkTri (s₁, s₂, b)).parts, U.card = 2 := by
      intro U hU
      rw [hparts_def] at hU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl
      · exact Finset.card_pair (fun h => hxA_ne0 (congrArg Prod.fst h).symm)
      · exact Finset.card_pair (fun h => hxD_ne0 (congrArg Prod.fst h).symm)
      · exact Finset.card_pair (fun h => absurd (congrArg Prod.fst h) (by simp))
    have hloop : ∀ m : Fin 3, (mkTri (s₁, s₂, b)).part (m, 0) ≠ (mkTri (s₁, s₂, b)).part (m, 1) := by
      intro m hEq
      have hmem1 : (m, 1) ∈ (mkTri (s₁, s₂, b)).part (m, 0) := by
        rw [hEq]; exact (mkTri (s₁, s₂, b)).mem_part (Finset.mem_univ _)
      have hmem0 : (m, 0) ∈ (mkTri (s₁, s₂, b)).part (m, 0) := (mkTri (s₁, s₂, b)).mem_part (Finset.mem_univ _)
      have hU : (mkTri (s₁, s₂, b)).part (m, 0) ∈ ({A, D, C} : Finset _) :=
        (mkTri (s₁, s₂, b)).part_mem.mpr (Finset.mem_univ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with hU | hU | hU
      · rw [hU] at hmem0 hmem1
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
        rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
        · exact absurd (congrArg Prod.snd h1) (by simp)
        · have hm0 : m = 0 := congrArg Prod.fst h0
          exact hxA_ne0 (hm0 ▸ (congrArg Prod.fst h1).symm)
        · exact absurd (congrArg Prod.snd h1) (by simp)
        · exact absurd (congrArg Prod.snd (h0.trans h1.symm)) (by simp)
      · rw [hU] at hmem0 hmem1
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
        rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
        · exact absurd (congrArg Prod.snd h0) (by simp)
        · exact absurd (congrArg Prod.snd h0) (by simp)
        · have hm0 : m = 0 := congrArg Prod.fst h1
          exact hxD_ne0 (hm0 ▸ (congrArg Prod.fst h0).symm)
        · exact absurd (congrArg Prod.snd (h0.trans h1.symm)) (by simp)
      · rw [hU] at hmem0 hmem1
        simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem0 hmem1
        rcases hmem0 with ⟨hm0, hs0⟩ | ⟨hm0, hs0⟩ <;> rcases hmem1 with ⟨hm1, hs1⟩ | ⟨hm1, hs1⟩
        · exact absurd (hs0.trans hs1.symm) (by decide)
        · exact absurd (hm0.symm.trans hm1) (by decide)
        · exact absurd (hm0.symm.trans hm1) (by decide)
        · exact absurd (hs0.trans hs1.symm) (by decide)
    have hconn : IsConnectedPart (mkTri (s₁, s₂, b)) := by
      have hadj : ∀ m₁ m₂ : Fin 3, partEdgeAdj (mkTri (s₁, s₂, b)) m₁ m₂ := by
        intro m₁ m₂
        have hex : ∃ U ∈ (mkTri (s₁, s₂, b)).parts, ∃ a₁ a₂ : Fin 2, (m₁, a₁) ∈ U ∧ (m₂, a₂) ∈ U := by
          have hA_in : A ∈ (mkTri (s₁, s₂, b)).parts := by rw [hparts_def]; exact Finset.mem_insert_self _ _
          have hD_in : D ∈ (mkTri (s₁, s₂, b)).parts := by rw [hparts_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hC_in : C ∈ (mkTri (s₁, s₂, b)).parts := by rw [hparts_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          fin_cases m₁ <;> fin_cases m₂
          · exact ⟨A, hA_in, 0, 0, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · fin_cases b
            · exact ⟨A, hA_in, 0, flip2 s₁, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact ⟨D, hD_in, 1, flip2 s₁, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · fin_cases b
            · exact ⟨D, hD_in, 1, flip2 s₂, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact ⟨A, hA_in, 0, flip2 s₂, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · fin_cases b
            · exact ⟨A, hA_in, flip2 s₁, 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
            · exact ⟨D, hD_in, flip2 s₁, 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
          · exact ⟨C, hC_in, s₁, s₁, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · exact ⟨C, hC_in, s₁, s₂, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · fin_cases b
            · exact ⟨D, hD_in, flip2 s₂, 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
            · exact ⟨A, hA_in, flip2 s₂, 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
          · exact ⟨C, hC_in, s₂, s₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩
          · exact ⟨C, hC_in, s₂, s₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        obtain ⟨U, hU, a₁, a₂, h1, h2⟩ := hex
        exact ⟨a₁, a₂, (finpart_part_eq_of_mem (mkTri (s₁, s₂, b)) hU h1).trans
          (finpart_part_eq_of_mem (mkTri (s₁, s₂, b)) hU h2).symm⟩
      intro m₁ m₂; exact Relation.ReflTransGen.single (hadj m₁ m₂)
    exact ⟨hconn, hloop, hparts_card, hcard2⟩
  rw [show (8 : ℕ) = Fintype.card (Fin 2 × Fin 2 × Fin 2) by decide, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun t _ => mkTri t) ?_ ?_ ?_
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_tri t⟩
  · intro ⟨s₁, s₂, b⟩ _ ⟨s₁', s₂', b'⟩ _ hEq
    have hpartA : (mkTri (s₁, s₂, b)).part (0, 0) = (mkTri (s₁', s₂', b')).part (0, 0) := by rw [hEq]
    have hA_eq : (mkTri (s₁, s₂, b)).part (0, 0) = {(0, 0), if b = 0 then (1, flip2 s₁) else (2, flip2 s₂)} :=
      finpart_part_eq_of_mem (triPart s₁ s₂ b) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hA'_eq : (mkTri (s₁', s₂', b')).part (0, 0) = {(0, 0), if b' = 0 then (1, flip2 s₁') else (2, flip2 s₂')} :=
      finpart_part_eq_of_mem (triPart s₁' s₂' b') (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hpartC : ({(1, s₁), (2, s₂)} : Finset (Fin 3 × Fin 2)) = {(1, s₁'), (2, s₂')} := by
      have hC_in : ({(1, s₁), (2, s₂)} : Finset (Fin 3 × Fin 2)) ∈ (triPart s₁' s₂' b').parts := by
        change _ ∈ (mkTri (s₁', s₂', b')).parts
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [triPart, Finset.mem_insert, Finset.mem_singleton] at hC_in
      rcases hC_in with h | h | h
      · exfalso
        have hmem : (0, 0) ∈ ({(1, s₁), (2, s₂)} : Finset (Fin 3 × Fin 2)) := h ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · exfalso
        have hmem : (0, 1) ∈ ({(1, s₁), (2, s₂)} : Finset (Fin 3 × Fin 2)) := h ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      · exact h
    have hs1 : s₁ = s₁' := by
      have hmem : (1, s₁) ∈ ({(1, s₁'), (2, s₂')} : Finset (Fin 3 × Fin 2)) := hpartC ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (by decide)
    have hs2 : s₂ = s₂' := by
      have hmem : (2, s₂) ∈ ({(1, s₁'), (2, s₂')} : Finset (Fin 3 × Fin 2)) :=
        hpartC ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact h
    have hb : b = b' := by
      rw [hA_eq, hA'_eq] at hpartA
      fin_cases b <;> fin_cases b'
      · rfl
      · exfalso
        have hmem : (1, flip2 s₁) ∈ ({(0, 0), (2, flip2 s₂')} : Finset (Fin 3 × Fin 2)) :=
          hpartA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · exfalso
        have hmem : (2, flip2 s₂) ∈ ({(0, 0), (1, flip2 s₁')} : Finset (Fin 3 × Fin 2)) :=
          hpartA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rfl
    exact Prod.ext hs1 (Prod.ext hs2 hb)
  · intro π hπ
    obtain ⟨_, hloop, hcard3, hcard2⟩ := (Finset.mem_filter.mp hπ).2
    let A := π.part (0, 0)
    let D := π.part (0, 1)
    have hAD : A ≠ D := hloop 0
    have hA_mem : A ∈ π.parts := π.part_mem.mpr (Finset.mem_univ _)
    have hD_mem : D ∈ π.parts := π.part_mem.mpr (Finset.mem_univ _)
    have hC_ex : ∃ C ∈ π.parts, C ≠ A ∧ C ≠ D := by
      have hsub : ({A, D} : Finset _) ⊂ π.parts := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun U hU => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hU
          rcases hU with rfl | rfl <;> assumption, fun hEq => by
          have := congrArg Finset.card hEq
          rw [Finset.card_pair hAD, hcard3] at this; omega⟩
      obtain ⟨C, hC, hnot⟩ := Finset.exists_of_ssubset hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨C, hC, hnot.1, hnot.2⟩
    obtain ⟨C, hC_mem, hCA, hCD⟩ := hC_ex
    have hparts_eq : π.parts = {A, D, C} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl <;> assumption
      · rw [hcard3, Finset.card_insert_of_notMem (by simp [hAD, hCA.symm]),
          Finset.card_insert_of_notMem (by simp [hCD.symm]), Finset.card_singleton]
    have hnot_in_C : ∀ s : Fin 2, (0, s) ∉ C := fun s hs => by
      have hp := finpart_part_eq_of_mem π hC_mem hs
      fin_cases s
      · exact hCA hp.symm
      · exact hCD hp.symm
    have hC_form : ∃ s₁ s₂ : Fin 2, C = {(1, s₁), (2, s₂)} := by
      obtain ⟨x, y, hxy, hC2⟩ := Finset.card_eq_two.mp (hcard2 C hC_mem)
      have hxm : x ∈ C := hC2 ▸ Finset.mem_insert_self _ _
      have hym : y ∈ C := hC2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hdiff_e : x.1 ≠ y.1 := fun h => by
        rcases x with ⟨mx, sx⟩; rcases y with ⟨my, sy⟩; dsimp at h; subst h
        have hne_s : sx ≠ sy := fun hs => hxy (Prod.ext rfl hs)
        have hp1 := finpart_part_eq_of_mem π hC_mem hxm
        have hp2 := finpart_part_eq_of_mem π hC_mem hym
        fin_cases sx <;> fin_cases sy
        · exact (hne_s rfl).elim
        · exact hloop mx (hp1.trans hp2.symm)
        · exact hloop mx (hp2.trans hp1.symm)
        · exact (hne_s rfl).elim
      have hx0 : x.1 ≠ 0 := fun h => hnot_in_C x.2 (by rcases x with ⟨mx, sx⟩; dsimp at h; subst h; exact hxm)
      have hy0 : y.1 ≠ 0 := fun h => hnot_in_C y.2 (by rcases y with ⟨my, sy⟩; dsimp at h; subst h; exact hym)
      rcases x with ⟨mx, sx⟩; rcases y with ⟨my, sy⟩
      dsimp at hdiff_e hx0 hy0
      fin_cases mx <;> fin_cases my
      · exact absurd rfl hx0
      · exact absurd rfl hx0
      · exact absurd rfl hx0
      · exact absurd rfl hy0
      · exact absurd rfl hdiff_e
      · exact ⟨sx, sy, hC2⟩
      · exact absurd rfl hy0
      · exact ⟨sy, sx, by rw [hC2, Finset.pair_comm]; rfl⟩
      · exact absurd rfl hdiff_e
    obtain ⟨s₁, s₂, hC_eq⟩ := hC_form
    have h1f_notC : (1, flip2 s₁) ∉ C := by
      rw [hC_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => by fin_cases s₁ <;> simp [flip2] at h, fun h => absurd h.1 (by decide)⟩
    have h2f_notC : (2, flip2 s₂) ∉ C := by
      rw [hC_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by fin_cases s₂ <;> simp [flip2] at h⟩
    have h1f_in : π.part (1, flip2 s₁) = A ∨ π.part (1, flip2 s₁) = D := by
      have hmem := π.part_mem.mpr (Finset.mem_univ (1, flip2 s₁))
      rw [hparts_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h1f_notC (h ▸ π.mem_part (Finset.mem_univ _))).elim
    have h2f_in : π.part (2, flip2 s₂) = A ∨ π.part (2, flip2 s₂) = D := by
      have hmem := π.part_mem.mpr (Finset.mem_univ (2, flip2 s₂))
      rw [hparts_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h2f_notC (h ▸ π.mem_part (Finset.mem_univ _))).elim
    have hA_eq_of : ∀ z : Fin 3 × Fin 2, z ∈ A → z ≠ (0, 0) → A = {(0, 0), z} := fun z hz hne => by
      have h00 : (0, 0) ∈ A := π.mem_part (Finset.mem_univ (0, 0))
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · rw [hcard2 A hA_mem, Finset.card_pair hne.symm]
    have hD_eq_of : ∀ z : Fin 3 × Fin 2, z ∈ D → z ≠ (0, 1) → D = {(0, 1), z} := fun z hz hne => by
      have h01 : (0, 1) ∈ D := π.mem_part (Finset.mem_univ (0, 1))
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · rw [hcard2 D hD_mem, Finset.card_pair hne.symm]
    rcases h1f_in with h1A | h1D
    · have hA_eq : A = {(0, 0), (1, flip2 s₁)} :=
        hA_eq_of _ (h1A ▸ π.mem_part (Finset.mem_univ _)) (fun h => absurd (congrArg Prod.fst h) (by simp))
      have h2D : π.part (2, flip2 s₂) = D := h2f_in.resolve_left fun h2A => by
        have hmem : (2, flip2 s₂) ∈ A := h2A ▸ π.mem_part (Finset.mem_univ _)
        rw [hA_eq] at hmem; simp at hmem
      have hD_eq : D = {(0, 1), (2, flip2 s₂)} :=
        hD_eq_of _ (h2D ▸ π.mem_part (Finset.mem_univ _)) (fun h => absurd (congrArg Prod.fst h) (by simp))
      refine ⟨(s₁, s₂, 0), Finset.mem_univ _, ?_⟩
      ext U; simp only [mkTri, triPart, ↓reduceIte, hparts_eq, hA_eq, hD_eq, hC_eq]; rfl
    · have hD_eq : D = {(0, 1), (1, flip2 s₁)} :=
        hD_eq_of _ (h1D ▸ π.mem_part (Finset.mem_univ _)) (fun h => absurd (congrArg Prod.fst h) (by simp))
      have h2A : π.part (2, flip2 s₂) = A := h2f_in.resolve_right fun h2D => by
        have hmem : (2, flip2 s₂) ∈ D := h2D ▸ π.mem_part (Finset.mem_univ _)
        rw [hD_eq] at hmem; simp at hmem
      have hA_eq : A = {(0, 0), (2, flip2 s₂)} :=
        hA_eq_of _ (h2A ▸ π.mem_part (Finset.mem_univ _)) (fun h => absurd (congrArg Prod.fst h) (by simp))
      refine ⟨(s₁, s₂, 1), Finset.mem_univ _, ?_⟩
      ext U; simp only [mkTri, triPart, Fin.reduceEq, ↓reduceIte, hparts_eq, hA_eq, hD_eq, hC_eq]; rfl

private lemma exists_card_finpart3_bound :
    ∃ N_nat : ℕ, ∀ s : Finset (Finpartition (Finset.univ : Finset (Fin 3 × Fin 2))), s.card ≤ N_nat :=
  ⟨Fintype.card _, fun s => Finset.card_le_univ s⟩

/-- **Order-3 cumulant (`paper.tex` line 749)**:
    there exists a universal constant `C₃ > 0` such that for every real symmetric zero-diagonal `B_R`
    with `‖B_R‖ ≤ 1`, row `ℓ¹ ≤ 2`, entry `≤ 1/r` (`r ≥ 1`),
    `‖tildeL (B_R.map ofReal) 3 - (-(1/6) * tr(B_R^3))‖ ≤ C₃ * (H_row + k / r^2)`. -/
lemma tildeL_three_approx :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ {k : ℕ} (B_R : Matrix (Fin k) (Fin k) ℝ) {r : ℝ},
        1 ≤ r → B_Rᵀ = B_R → (∀ a, B_R a a = 0) →
        matOpNorm B_R ≤ 1 →
        (∀ a : Fin k, (∑ b : Fin k, |B_R a b|) ≤ 2) →
        (∀ a b : Fin k, |B_R a b| ≤ 1 / r) →
        let H_row : ℝ := ∑ a : Fin k, |∑ b : Fin k, B_R a b|
        ‖tildeL (B_R.map Complex.ofReal) 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ))‖ ≤
          C₃ * (H_row + (k : ℝ) / r ^ 2) := by
  classical
  obtain ⟨N_nat, hN_nat⟩ := exists_card_finpart3_bound
  let N_part : ℝ := (N_nat : ℝ)
  let C₃ : ℝ := (N_part + 1) * ((6).factorial : ℝ) * 8
  refine ⟨C₃, by positivity, ?_⟩
  intro k B_R r hr hsym hdiag hop hrow hentry H_row
  let B := B_R.map Complex.ofReal
  have hr_pos : 0 < r := by linarith
  have hB_symm : Bᵀ = B := by ext a b; exact congrArg Complex.ofReal (congrFun (congrFun hsym a) b)
  have hB_diag : ∀ a, B a a = 0 := fun a => by simp [B, hdiag a]
  have hB_row : ∀ a : Fin k, (∑ b : Fin k, ‖B a b‖) ≤ 2 := fun a => by simpa [B, Real.norm_eq_abs] using hrow a
  have hB_ent : ∀ a b : Fin k, ‖B a b‖ ≤ 1 / r := fun a b => by simpa [B, Real.norm_eq_abs] using hentry a b
  have hH_row_eq : (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) = H_row := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (∑ b : Fin k, B a b) = ((∑ b : Fin k, B_R a b : ℝ) : ℂ) := by simp [B]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have htr3_map : Matrix.trace (B ^ 3) = ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ) := by
    have hpow : B ^ 3 = (B_R ^ 3).map Complex.ofReal := by
      simp only [pow_succ, pow_zero, one_mul]
      ext a b; simp [B, Matrix.mul_apply]
    rw [hpow, Matrix.trace, Matrix.trace]; simp
  have htri_card8 : (Finset.univ.filter IsTriPart3).card = 8 := card_triPart3_eq_eight
  -- Every IsTriPart3 has partMu = -1 and homWeight = tr(B^3)!
  have htri_val : ∀ π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)),
      IsTriPart3 π → (partMu π : ℂ) * homWeight B π = -Matrix.trace (B ^ 3) := by
    intro π ⟨hconn, hloop, hcard3, hcard2⟩
    have hmu : partMu π = -1 := by
      unfold partMu
      have hprod : ∏ U ∈ π.parts, (-1 : ℤ) ^ (U.card - 1) * ((U.card - 1).factorial : ℤ) =
          ∏ _U ∈ π.parts, (-1 : ℤ) :=
        Finset.prod_congr rfl fun U hU => by rw [hcard2 U hU]; norm_num
      rw [hprod, Finset.prod_const, hcard3]; norm_num
    rw [hmu, homWeight_cycle_eq_trace (by norm_num) B hB_symm π hconn hloop hcard3
      (fun U hU => le_of_eq (hcard2 U hU).symm)]
    simp
  -- Split tildeL B 3 into IsTriPart3 (which sums to -(1/6) tr B^3!) + rest!
  have hsplit : tildeL B 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ)) =
      ((48 : ℕ) : ℂ)⁻¹ *
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)) => ¬ IsTriPart3 π),
          if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0 := by
    unfold tildeL
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show 2 ^ 3 * Nat.factorial 3 = 48 by decide]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsTriPart3]
    have htri_sum : (∑ π ∈ Finset.univ.filter IsTriPart3,
        if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0) =
        -(8 : ℂ) * Matrix.trace (B ^ 3) := by
      have h1 : ∀ π ∈ Finset.univ.filter IsTriPart3,
          (if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0) = -Matrix.trace (B ^ 3) := fun π hπ => by
        have ht := (Finset.mem_filter.mp hπ).2
        simp only [ht.1, ↓reduceIte]
        exact htri_val π ht
      rw [Finset.sum_congr rfl h1, Finset.sum_const, htri_card8, nsmul_eq_mul]; ring
    rw [htri_sum, htr3_map]; push_cast; ring
  rw [hsplit, norm_mul]
  have h48 : ‖((48 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by norm_num
  have hmu_le : ∀ π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)),
      ‖(partMu π : ℂ)‖ ≤ ((6).factorial : ℝ) := fun π => by
    have hnat : (∏ U ∈ π.parts, (U.card - 1).factorial) ≤ (6).factorial := by
      have hprod_le : ∀ (s : Finset (Finset (Fin 3 × Fin 2))),
          (∏ U ∈ s, U.card.factorial) ≤ (∑ U ∈ s, U.card).factorial := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert U t hU iht =>
          rw [Finset.prod_insert hU, Finset.sum_insert hU]
          calc U.card.factorial * ∏ W ∈ t, W.card.factorial
              ≤ U.card.factorial * (∑ W ∈ t, W.card).factorial := Nat.mul_le_mul_left _ iht
            _ ≤ (U.card + ∑ W ∈ t, W.card).factorial := by
                have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right U.card (∑ W ∈ t, W.card))
                rw [Nat.add_sub_cancel_left] at hch
                have hpos : 1 ≤ (U.card + ∑ W ∈ t, W.card).choose U.card :=
                  Nat.choose_pos (Nat.le_add_right _ _)
                rw [← hch, mul_assoc]
                exact Nat.le_mul_of_pos_left _ hpos
      have h1 : (∏ U ∈ π.parts, (U.card - 1).factorial) ≤ ∏ U ∈ π.parts, U.card.factorial := by
        gcongr with U _; exact Nat.sub_le _ _
      have hsum : ∑ U ∈ π.parts, U.card = 6 := by
        have hbi : (Finset.univ : Finset (Fin 3 × Fin 2)) = π.parts.biUnion id := by
          ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
          exact ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x), π.mem_part (Finset.mem_univ x)⟩
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at hc
        simp only [id_eq] at hc; linarith
      exact h1.trans ((hprod_le π.parts).trans (by rw [hsum]))
    have habs : |(partMu π : ℝ)| = ((∏ U ∈ π.parts, (U.card - 1).factorial : ℕ) : ℝ) := by
      unfold partMu; push_cast; rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun U _ => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnorm : ‖(partMu π : ℂ)‖ = |(partMu π : ℝ)| := by
      rw [← Complex.ofReal_intCast (partMu π), Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, habs]; exact Nat.cast_le.mpr hnat
  have hnon_tri : ∀ π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)),
      ¬ IsTriPart3 π → IsConnectedPart π →
      ‖homWeight B π‖ ≤ 8 * (H_row + (k : ℝ) / r ^ 2) := by
    intro π hnt hconn
    by_cases hloop : ∃ m₀ : Fin 3, π.part (m₀, 0) = π.part (m₀, 1)
    · obtain ⟨m₀, hm₀⟩ := hloop
      rw [homWeight_eq_zero_of_loop B hB_diag π m₀ hm₀, norm_zero]
      have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    push Not at hloop
    by_cases hleaf : ∃ U₁ ∈ π.parts, U₁.card = 1
    · obtain ⟨U₁, hU₁, hcard1⟩ := hleaf
      have hl := homWeight_leaf_bound (by norm_num) B hB_symm hB_diag (by norm_num : (1 : ℝ) ≤ 2)
        (by positivity) (div_le_one_of_le₀ hr hr_pos.le) hB_row hB_ent π hconn U₁ hU₁ hcard1
      rw [hH_row_eq] at hl
      have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hkr2_nn : (0 : ℝ) ≤ (k : ℝ) / r ^ 2 := by positivity
      have h2pow : (2 : ℝ) ^ (3 - 1) = 4 := by norm_num
      rw [h2pow] at hl
      linarith only [hl, hH_nn, hkr2_nn]
    · push Not at hleaf
      have hdeg2 : ∀ U ∈ π.parts, 2 ≤ U.card := fun U hU => by
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr
          (finpart_nonempty π hU)
        have hne1 := hleaf U hU; omega
      have hsum_card : ∑ U ∈ π.parts, U.card = 6 := by
        have hbi : (Finset.univ : Finset (Fin 3 × Fin 2)) = π.parts.biUnion id := by
          ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
          exact ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x), π.mem_part (Finset.mem_univ x)⟩
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at hc
        simp only [id_eq] at hc; linarith
      have hv_le : π.parts.card ≤ 3 := by
        have h2v : 2 * π.parts.card ≤ ∑ U ∈ π.parts, U.card := by
          calc 2 * π.parts.card = ∑ _U ∈ π.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ U ∈ π.parts, U.card := Finset.sum_le_sum hdeg2
        omega
      have hexcess : π.parts.card + 1 ≤ 3 := by
        by_contra hlt; push Not at hlt
        have hv3 : π.parts.card = 3 := by omega
        have hc2 : ∀ U ∈ π.parts, U.card = 2 := by
          intro U hU; by_contra hne
          have hgt : 3 ≤ U.card := by have := hdeg2 U hU; omega
          have hge : 7 ≤ ∑ W ∈ π.parts, W.card := by
            rw [← Finset.add_sum_erase _ _ hU]
            have hrest : 2 * (π.parts.erase U).card ≤ ∑ W ∈ π.parts.erase U, W.card := by
              calc 2 * (π.parts.erase U).card = ∑ _W ∈ π.parts.erase U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ W ∈ π.parts.erase U, W.card := Finset.sum_le_sum fun W hW => hdeg2 W (Finset.mem_of_mem_erase hW)
            have her : (π.parts.erase U).card = 2 := by rw [Finset.card_erase_of_mem hU, hv3]
            omega
          omega
        exact hnt ⟨hconn, hloop, hv3, hc2⟩
      have hex := homWeight_excess_bound (by norm_num) B hB_symm (by norm_num : (1 : ℝ) ≤ 2)
        (by positivity) (div_le_one_of_le₀ hr hr_pos.le) hB_row hB_ent π hconn hexcess
      have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hkr2_nn : (0 : ℝ) ≤ (k : ℝ) / r ^ 2 := by positivity
      have hrew : (k : ℝ) * (2 : ℝ) ^ (3 - 1) * (1 / r) ^ 2 = 4 * ((k : ℝ) / r ^ 2) := by ring
      rw [hrew] at hex
      linarith only [hex, hH_nn, hkr2_nn]
  have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ‖((48 : ℕ) : ℂ)⁻¹‖ *
        ‖∑ π ∈ Finset.univ.filter (fun π => ¬ IsTriPart3 π),
          if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖
      ≤ 1 * ∑ π ∈ Finset.univ.filter (fun π => ¬ IsTriPart3 π),
          ‖if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0‖ :=
        mul_le_mul h48 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ∑ _π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin 3 × Fin 2)) => ¬ IsTriPart3 π),
          (((6).factorial : ℝ) * (8 * (H_row + (k : ℝ) / r ^ 2))) := by
        rw [one_mul]; refine Finset.sum_le_sum fun π hπ => ?_
        split_ifs with hc
        · rw [norm_mul]
          exact mul_le_mul (hmu_le π) (hnon_tri π (Finset.mem_filter.mp hπ).2 hc) (norm_nonneg _) (Nat.cast_nonneg _)
        · rw [norm_zero]; positivity
    _ ≤ N_part * (((6).factorial : ℝ) * (8 * (H_row + (k : ℝ) / r ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Nat.cast_le.mpr (hN_nat _)
    _ ≤ C₃ * (H_row + (k : ℝ) / r ^ 2) := by
        have hpos : 0 ≤ ((6).factorial : ℝ) * 8 * (H_row + (k : ℝ) / r ^ 2) := by positivity
        have hrew1 : N_part * (((6).factorial : ℝ) * (8 * (H_row + (k : ℝ) / r ^ 2))) =
            N_part * (((6).factorial : ℝ) * 8 * (H_row + (k : ℝ) / r ^ 2)) := by ring
        have hrew2 : C₃ * (H_row + (k : ℝ) / r ^ 2) =
            (N_part + 1) * (((6).factorial : ℝ) * 8 * (H_row + (k : ℝ) / r ^ 2)) := by dsimp [C₃]; ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_right (by linarith) hpos

/-- Explicit `tr B^2` expansion (`paper.tex` lines 744–748):
    `|tr(B^2) - k / r| ≤ 4 + D_def / r^2` (with `D_def = 0` giving `|tr(B^2) - k / r| ≤ 4`). -/
lemma trace_centeredAdjMat_sq_approx {k : ℕ} (hk : 2 ≤ k) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {r : ℝ} (hr : 1 ≤ r) (hrk : r ≤ (k : ℝ) - 1)
    (hdeg_le : ∀ v : Fin k, (F.degree v : ℝ) ≤ r) :
    let D_def : ℝ := ∑ v : Fin k, (r - (F.degree v : ℝ))
    |Matrix.trace (centeredAdjMat F r ^ 2) - (k : ℝ) / r| ≤ 4 + D_def / r ^ 2 := by
  intro D_def
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_pos : 0 < r := by linarith
  have htr : Matrix.trace (centeredAdjMat F r ^ 2) =
      ∑ a : Fin k, ∑ b : Fin k, (centeredAdjMat F r a b) ^ 2 := by
    rw [sq, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsym := congrFun (congrFun (centeredAdjMat_symm F r) b) a
    rw [Matrix.transpose_apply] at hsym
    rw [hsym, sq]
  -- Compute exact inner sum over b for each vertex a!
  have hrow_sq : ∀ a : Fin k,
      (∑ b : Fin k, (centeredAdjMat F r a b) ^ 2) =
        (((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) - 2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r)) *
          (F.degree a : ℝ) + ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), centeredAdjMat_diag, zero_pow (by norm_num), zero_add]
    have hpt : ∀ b ∈ Finset.univ.erase a,
        (centeredAdjMat F r a b) ^ 2 =
          (if F.Adj a b then (1 : ℝ) else 0) *
            (((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) - 2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r)) +
          1 / (k : ℝ) ^ 2 := fun b hb => by
      have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp only [centeredAdjMat, Matrix.of_apply, hne, ↓reduceIte]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdeg : ∑ b ∈ Finset.univ.erase a, (if F.Adj a b then (1 : ℝ) else 0) = (F.degree a : ℝ) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase a).filter (fun b => F.Adj a b) = F.neighborFinset a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨(F.ne_of_adj h).symm, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : (∑ _b ∈ Finset.univ.erase a, (1 / (k : ℝ) ^ 2)) = ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hdeg, hcard]; ring
  rw [htr]
  simp_rw [hrow_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_deg : (∑ a : Fin k, (F.degree a : ℝ)) = (k : ℝ) * r - D_def := by
    dsimp [D_def]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_deg]
  -- Simplify difference from k / r!
  have hdiff : (((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) - 2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r)) *
      ((k : ℝ) * r - D_def) + (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ) ^ 2) - (k : ℝ) / r =
      -(2 / r) + 1 / ((k : ℝ) * r) - ((k : ℝ) - 1) / (k : ℝ) +
      (2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2)) * D_def := by
    field_simp [hk_pos.ne', hr_pos.ne']; ring
  rw [hdiff]
  have hD_nn : 0 ≤ D_def := Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hdeg_le a)
  have h1 : |-(2 / r)| ≤ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact div_le_self (by norm_num) hr
  have h2 : |1 / ((k : ℝ) * r)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) (by positivity)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3 : |-(((k : ℝ) - 1) / (k : ℝ))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (div_nonneg (by linarith) hk_pos.le)]
    exact (div_le_one hk_pos).mpr (by linarith)
  have h4 : |(2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2)) * D_def| ≤
      D_def / r ^ 2 := by
    rw [abs_mul, abs_of_nonneg hD_nn]
    have hcoeff : |2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2)| ≤ 1 / r ^ 2 := by
      have hfac : 2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) =
          (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r ^ 2)) * (2 * r - ((k : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hr_pos.ne']
      have hpref_nn : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      rw [hfac, abs_mul, abs_of_nonneg hpref_nn]
      have habs_mid : |2 * r - ((k : ℝ) - 1)| ≤ (k : ℝ) - 1 := by
        rw [abs_le]; constructor <;> linarith
      calc (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r ^ 2)) * |2 * r - ((k : ℝ) - 1)|
          ≤ (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r ^ 2)) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left habs_mid hpref_nn
        _ = ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) := by ring
        _ ≤ (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ = 1 / r ^ 2 := by field_simp [hk_pos.ne', hr_pos.ne']
    calc |2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2)| * D_def
        ≤ (1 / r ^ 2) * D_def := mul_le_mul_of_nonneg_right hcoeff hD_nn
      _ = D_def / r ^ 2 := by ring
  have htri1 := abs_add_le (-(2 / r) + 1 / ((k : ℝ) * r) - ((k : ℝ) - 1) / (k : ℝ))
    ((2 * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * r) - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * r ^ 2)) * D_def)
  have htri2 := abs_add_le (-(2 / r) + 1 / ((k : ℝ) * r)) (-(((k : ℝ) - 1) / (k : ℝ)))
  have htri3 := abs_add_le (-(2 / r)) (1 / ((k : ℝ) * r))
  have hsub_eq : |-(2 / r) + 1 / ((k : ℝ) * r) - ((k : ℝ) - 1) / (k : ℝ)| =
      |-(2 / r) + 1 / ((k : ℝ) * r) + -(((k : ℝ) - 1) / (k : ℝ))| := by rw [sub_eq_add_neg]
  linarith

/-! ### Part 4: Deterministic `tr B^3` and `tr B^4` Bounds & Main Proposition 3.4 -/

/-- PSD trace monotonicity: if `P, Q` are real symmetric PSD with `(Q - P).PosSemidef`,
    then `tr(P^2) ≤ tr(Q^2)`. -/
lemma trace_sq_mono_posSemidef {k : ℕ} {P Q : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hQP : (Q - P).PosSemidef) :
    Matrix.trace (P ^ 2) ≤ Matrix.trace (Q ^ 2) := by
  have hdiff : Matrix.trace (Q ^ 2) - Matrix.trace (P ^ 2) = Matrix.trace ((Q - P) * (Q + P)) := by
    have h1 : (Q - P) * (Q + P) = Q ^ 2 - P ^ 2 + (Q * P - P * Q) := by
      rw [sq, sq]; noncomm_ring
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Q P, sub_self, add_zero]
  have hsum_psd : (Q + P).PosSemidef := hQ.add hP
  -- Diagonalize Q - P = U * diag(d) * Uᵀ with d ≥ 0, then tr((Q - P)(Q + P)) = ∑ i, d i * ((Q+P) u_i, u_i) ≥ 0!
  have hHerm : (Q - P).IsHermitian := hQP.isHermitian
  let d : Fin k → ℝ := hHerm.eigenvalues
  let U : Matrix (Fin k) (Fin k) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hspec : Q - P = U * Matrix.diagonal d * star U := by
    simpa [U, d, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
  have hnonneg : 0 ≤ Matrix.trace ((Q - P) * (Q + P)) := by
    rw [hspec, Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      have hdi : 0 ≤ d i := hQP.eigenvalues_nonneg i
      have hquad : 0 ≤ (star U * (Q + P) * U) i i := by
        let v : Fin k → ℝ := fun j => U j i
        have heq : (star U * (Q + P) * U) i i = star v ⬝ᵥ ((Q + P).mulVec v) := by
          simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, dotProduct, Matrix.mulVec,
            Finset.sum_mul, Finset.mul_sum, v]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [heq]
        have h1 := hsum_psd.2 (Finsupp.equivFunOnFinite.symm v)
        have hv : ∀ j : Fin k, (Finsupp.equivFunOnFinite.symm v) j = v j := fun j =>
          congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) j
        have h2 : (Finsupp.equivFunOnFinite.symm v).sum (fun i xi =>
            (Finsupp.equivFunOnFinite.symm v).sum (fun j xj => star xi * (Q + P) i j * xj)) =
            star v ⬝ᵥ (Q + P).mulVec v := by
          rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
          simp only [hv, dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finsupp.sum_fintype _ _ (fun j => by rw [mul_zero])]
          refine Finset.sum_congr rfl fun j _ => by simp only [hv]; ring
        rw [← h2]; exact h1
      exact mul_nonneg hquad hdi
    · intro j _ hji; simp [Matrix.diagonal_apply_ne d hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  linarith

/-- Elementary Schatten-`S_4` inequality for real symmetric matrices:
    `tr((A + B)^4) ≤ 8 * (tr(A^4) + tr(B^4))`. -/
lemma trace_add_pow_four_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    Matrix.trace ((A + B) ^ 4) ≤ 8 * (Matrix.trace (A ^ 4) + Matrix.trace (B ^ 4)) := by
  have hsq_psd : ∀ M : Matrix (Fin k) (Fin k) ℝ, Mᵀ = M → (M ^ 2).PosSemidef := fun M hM => by
    have hH : M.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have heq : M ^ 2 = Mᴴ * M := by rw [sq, hH.eq]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self M
  have hAB_sym : (A + B)ᵀ = A + B := by rw [Matrix.transpose_add, hA, hB]
  have hsub_sym : (A - B)ᵀ = A - B := by rw [Matrix.transpose_sub, hA, hB]
  have h1 : ((2 : ℝ) • (A ^ 2 + B ^ 2) - (A + B) ^ 2).PosSemidef := by
    have heq : (2 : ℝ) • (A ^ 2 + B ^ 2) - (A + B) ^ 2 = (A - B) ^ 2 := by
      simp only [sq, two_smul]; noncomm_ring
    rw [heq]; exact hsq_psd (A - B) hsub_sym
  have h2 : Matrix.trace (((A + B) ^ 2) ^ 2) ≤ Matrix.trace (((2 : ℝ) • (A ^ 2 + B ^ 2)) ^ 2) :=
    trace_sq_mono_posSemidef (hsq_psd (A + B) hAB_sym)
      (((hsq_psd A hA).add (hsq_psd B hB)).smul (by norm_num : (0 : ℝ) ≤ 2)) h1
  have h3 : Matrix.trace ((A ^ 2 + B ^ 2) ^ 2) ≤ 2 * (Matrix.trace (A ^ 4) + Matrix.trace (B ^ 4)) := by
    have hA2_sym : (A ^ 2)ᵀ = A ^ 2 := by rw [sq, Matrix.transpose_mul, hA]
    have hB2_sym : (B ^ 2)ᵀ = B ^ 2 := by rw [sq, Matrix.transpose_mul, hB]
    have hdiff_sym : (A ^ 2 - B ^ 2)ᵀ = A ^ 2 - B ^ 2 := by rw [Matrix.transpose_sub, hA2_sym, hB2_sym]
    have hnn : 0 ≤ Matrix.trace ((A ^ 2 - B ^ 2) ^ 2) := by
      rw [sq, Matrix.trace_mul_comm, Matrix.trace]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      have hsym := congrFun (congrFun hdiff_sym j) i
      rw [Matrix.transpose_apply] at hsym
      rw [← hsym, ← sq]; exact sq_nonneg _
    have hpar : Matrix.trace ((A ^ 2 + B ^ 2) ^ 2) + Matrix.trace ((A ^ 2 - B ^ 2) ^ 2) =
        2 * (Matrix.trace (A ^ 4) + Matrix.trace (B ^ 4)) := by
      have hid : (A ^ 2 + B ^ 2) ^ 2 + (A ^ 2 - B ^ 2) ^ 2 = (2 : ℝ) • (A ^ 4 + B ^ 4) := by
        simp only [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, two_smul]; noncomm_ring
      rw [← Matrix.trace_add, hid, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    linarith
  have h4 : Matrix.trace (((2 : ℝ) • (A ^ 2 + B ^ 2)) ^ 2) = 4 * Matrix.trace ((A ^ 2 + B ^ 2) ^ 2) := by
    rw [sq ((2 : ℝ) • (A ^ 2 + B ^ 2)), Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq (A ^ 2 + B ^ 2),
      Matrix.trace_smul, smul_eq_mul]; norm_num
  have hpow4 : (A + B) ^ 4 = ((A + B) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [hpow4]; linarith

/-- **Deterministic `tr B^3` and `tr B^4` bounds (`paper.tex` line 678 & line 753):**
    For any simple graph `F` on `Fin k` (`k ≥ 2`) with `∀ v, F.degree v ≤ r` (`r > 0`),
    writing `B = centeredAdjMat F r` and `G = r⁻¹ • graphAdjMat F`:
    1. `|tr(B^3) - ((k - 1)/k)^3 * tr(G^3)| ≤ 32`,
    2. `-(32 : ℝ) ≤ tr(B^3)`,
    3. `tr(B^4) ≤ 128 * (1 + tr(G^4))`. -/
theorem prop_3_4_trace_B3_B4_bounds {k : ℕ} (hk : 2 ≤ k)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] {r : ℝ} (hr : 0 < r)
    (hdeg_le : ∀ v : Fin k, (F.degree v : ℝ) ≤ r) :
    let B := centeredAdjMat F r
    let G := r⁻¹ • graphAdjMat F
    |Matrix.trace (B ^ 3) - (((k : ℝ) - 1) / (k : ℝ)) ^ 3 * Matrix.trace (G ^ 3)| ≤ 32 ∧
    -(32 : ℝ) ≤ Matrix.trace (B ^ 3) ∧
    Matrix.trace (B ^ 4) ≤ 128 * (1 + Matrix.trace (G ^ 4)) := by
  intro B G
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let α : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  have hα_nn : 0 ≤ α := by
    dsimp [α]; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_nonneg (by linarith) hk_pos.le
  have hα_le1 : α ≤ 1 := by dsimp [α]; exact (div_le_one hk_pos).mpr (by linarith)
  let G_mat : Matrix (Fin k) (Fin k) ℝ := α • G
  let I_mat : Matrix (Fin k) (Fin k) ℝ := ((k : ℝ)⁻¹) • (1 : Matrix (Fin k) (Fin k) ℝ)
  let J_mat : Matrix (Fin k) (Fin k) ℝ := ((k : ℝ)⁻¹) • Matrix.of (fun _ _ : Fin k => (1 : ℝ))
  have hB_eq : B = G_mat + (I_mat - J_mat) := by
    have h1 := centeredAdjMat_eq_decomp F r
    change B = G_mat + I_mat - J_mat at h1
    rw [h1, add_sub_assoc]
  -- Nonnegativity and row-sum ≤ 1 of G and G_mat!
  have hG_nn : ∀ a b : Fin k, 0 ≤ G a b := fun a b => by
    dsimp [G, graphAdjMat]; split_ifs <;> positivity
  have hG_row : ∀ a : Fin k, ∑ b : Fin k, G a b ≤ 1 := fun a => by
    have hsum : ∑ b : Fin k, G a b = r⁻¹ * (F.degree a : ℝ) := by
      have h1 : ∀ b : Fin k, G a b = r⁻¹ * (if F.Adj a b then (1 : ℝ) else 0) := fun b => by
        simp [G, graphAdjMat]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun b => F.Adj a b) = F.neighborFinset a := by
        ext b; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsum, ← div_eq_inv_mul]; exact (div_le_one hr).mpr (hdeg_le a)
  have hG_pow_nn : ∀ (p : ℕ) (a b : Fin k), 0 ≤ (G ^ p) a b := fun p => by
    induction p with
    | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ p ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hG_nn c b)
  have hG_pow_row : ∀ (p : ℕ) (a : Fin k), ∑ b : Fin k, (G ^ p) a b ≤ 1 := fun p => by
    induction p with
    | zero => intro a; simp [Matrix.one_apply]
    | succ p ih =>
      intro a
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ c : Fin k, ∑ b : Fin k, (G ^ p) a c * G c b
          = ∑ c : Fin k, (G ^ p) a c * ∑ b : Fin k, G c b :=
            Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ c : Fin k, (G ^ p) a c * 1 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hG_row c) (hG_pow_nn p a c)
        _ = ∑ c : Fin k, (G ^ p) a c := by simp
        _ ≤ 1 := ih a
  -- Key trace bounds on monomials of G, I_mat, J_mat!
  have hJ_sq : J_mat * J_mat = J_mat := by
    ext a b
    simp only [J_mat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have htr_G_J : ∀ p : ℕ, 0 ≤ Matrix.trace (G ^ p * J_mat) ∧ Matrix.trace (G ^ p * J_mat) ≤ 1 := fun p => by
    have heq : Matrix.trace (G ^ p * J_mat) = ((k : ℝ)⁻¹) * ∑ a : Fin k, ∑ b : Fin k, (G ^ p) a b := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [J_mat]; ring
    rw [heq]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hG_pow_nn p a b)
    · calc ((k : ℝ)⁻¹) * ∑ a : Fin k, ∑ b : Fin k, (G ^ p) a b
          ≤ ((k : ℝ)⁻¹) * ∑ _a : Fin k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hG_pow_row p a) (inv_nonneg.mpr hk_pos.le)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hk_pos.ne']
  have htr_G_diag : ∀ p : ℕ, 0 ≤ Matrix.trace (G ^ p) ∧ Matrix.trace (G ^ p) ≤ (k : ℝ) := fun p => by
    constructor
    · rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hG_pow_nn p a a
    · rw [Matrix.trace]
      calc ∑ a : Fin k, (G ^ p) a a
          ≤ ∑ a : Fin k, ∑ b : Fin k, (G ^ p) a b :=
            Finset.sum_le_sum fun a _ => Finset.single_le_sum (fun b _ => hG_pow_nn p a b) (Finset.mem_univ a)
        _ ≤ ∑ _a : Fin k, (1 : ℝ) := Finset.sum_le_sum fun a _ => hG_pow_row p a
        _ = (k : ℝ) := by simp
  -- Step 1: Expand B^3 = (G_mat + E)^3 where E = I_mat - J_mat!
  -- Notice I_mat commutes with everything and J_mat^2 = J_mat!
  -- Let's expand tr((G_mat + I_mat - J_mat)^3) - tr(G_mat^3) directly!
  have htr_Gmat3 : Matrix.trace (G_mat ^ 3) = α ^ 3 * Matrix.trace (G ^ 3) := by
    have : G_mat ^ 3 = (α ^ 3) • (G ^ 3) := by dsimp [G_mat]; rw [smul_pow]
    rw [this, Matrix.trace_smul, smul_eq_mul]
  have htr_B3_diff : |Matrix.trace (B ^ 3) - α ^ 3 * Matrix.trace (G ^ 3)| ≤ 32 := by
    -- Write E := I_mat - J_mat. By cyclic invariance of trace:
    -- tr((G_mat + E)^3) - tr(G_mat^3) = 3 tr(G_mat^2 E) + 3 tr(G_mat E^2) + tr(E^3)!
    let E : Matrix (Fin k) (Fin k) ℝ := I_mat - J_mat
    have hE_exp : Matrix.trace ((G_mat + E) ^ 3) - Matrix.trace (G_mat ^ 3) =
        3 * Matrix.trace (G_mat ^ 2 * E) + 3 * Matrix.trace (G_mat * E ^ 2) + Matrix.trace (E ^ 3) := by
      have hexp : (G_mat + E) ^ 3 = G_mat ^ 3 + (G_mat ^ 2 * E + G_mat * E * G_mat + E * G_mat ^ 2) +
          (G_mat * E ^ 2 + E * G_mat * E + E ^ 2 * G_mat) + E ^ 3 := by
        simp only [pow_succ, pow_zero, one_mul]; noncomm_ring
      rw [hexp]
      simp only [Matrix.trace_add]
      have hc1 : Matrix.trace (G_mat * E * G_mat) = Matrix.trace (G_mat ^ 2 * E) := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sq]
      have hc2 : Matrix.trace (E * G_mat ^ 2) = Matrix.trace (G_mat ^ 2 * E) := Matrix.trace_mul_comm _ _
      have hc3 : Matrix.trace (E * G_mat * E) = Matrix.trace (G_mat * E ^ 2) := by
        calc Matrix.trace (E * G_mat * E) = Matrix.trace (E * (E * G_mat)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (E ^ 2 * G_mat) := by rw [← Matrix.mul_assoc, sq]
          _ = Matrix.trace (G_mat * E ^ 2) := Matrix.trace_mul_comm _ _
      have hc4 : Matrix.trace (E ^ 2 * G_mat) = Matrix.trace (G_mat * E ^ 2) := Matrix.trace_mul_comm _ _
      rw [hc1, hc2, hc3, hc4]; ring
    -- Compute E^2 and E^3 explicitly using I_mat * M = (1/k) M and J_mat^2 = J_mat!
    have hIM : ∀ M : Matrix (Fin k) (Fin k) ℝ, I_mat * M = ((k : ℝ)⁻¹) • M := fun M => by
      show ((k : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) * M = _
      rw [Matrix.smul_mul, Matrix.one_mul]
    have hMI : ∀ M : Matrix (Fin k) (Fin k) ℝ, M * I_mat = ((k : ℝ)⁻¹) • M := fun M => by
      show M * ((k : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) = _
      rw [Matrix.mul_smul, Matrix.mul_one]
    have hE2 : E ^ 2 = ((k : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - 2 * (k : ℝ)⁻¹) • J_mat := by
      rw [sq]
      show (I_mat - J_mat) * (I_mat - J_mat) = _
      rw [sub_mul, mul_sub, mul_sub, hIM, hMI, hIM, hJ_sq]
      ext a b; simp [I_mat, smul_eq_mul]; ring
    have hE3 : E ^ 3 = ((k : ℝ)⁻¹ ^ 3) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        (-(1 - 3 * (k : ℝ)⁻¹ + 3 * (k : ℝ)⁻¹ ^ 2)) • J_mat := by
      rw [pow_succ, hE2]
      show (_ + _) * (I_mat - J_mat) = _
      rw [mul_sub, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.one_mul, hMI, Matrix.smul_mul, hJ_sq]
      ext a b; simp [I_mat, J_mat, smul_eq_mul]; ring
    -- Bound each of the 3 traces!
    have h1 : |Matrix.trace (G_mat ^ 2 * E)| ≤ 2 := by
      have heq : Matrix.trace (G_mat ^ 2 * E) = α ^ 2 * ((k : ℝ)⁻¹ * Matrix.trace (G ^ 2) - Matrix.trace (G ^ 2 * J_mat)) := by
        dsimp [E, G_mat, I_mat]
        rw [smul_pow, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg α)]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      have ha : 0 ≤ (k : ℝ)⁻¹ * Matrix.trace (G ^ 2) ∧ (k : ℝ)⁻¹ * Matrix.trace (G ^ 2) ≤ 1 := by
        have ⟨hnn, hle⟩ := htr_G_diag 2
        exact ⟨mul_nonneg (inv_nonneg.mpr hk_pos.le) hnn,
          (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hk_pos.le)).trans (le_of_eq (inv_mul_cancel₀ hk_pos.ne'))⟩
      have hb := htr_G_J 2
      have hsub : |(k : ℝ)⁻¹ * Matrix.trace (G ^ 2) - Matrix.trace (G ^ 2 * J_mat)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have h2 : |Matrix.trace (G_mat * E ^ 2)| ≤ 2 := by
      have heq : Matrix.trace (G_mat * E ^ 2) =
          α * ((k : ℝ)⁻¹ ^ 2 * Matrix.trace G + (1 - 2 * (k : ℝ)⁻¹) * Matrix.trace (G * J_mat)) := by
        rw [hE2]
        show Matrix.trace ((α • G) * _) = _
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [heq, abs_mul, abs_of_nonneg hα_nn]
      have hGtr0 : Matrix.trace G = 0 := by
        rw [Matrix.trace]; refine Finset.sum_eq_zero fun a _ => by simp [G, graphAdjMat]
      rw [hGtr0, mul_zero, zero_add]
      have hGJ := htr_G_J 1
      rw [pow_one] at hGJ
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hinv_le : (k : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hk_pos (by norm_num)]; linarith
      have hc_le : |1 - 2 * (k : ℝ)⁻¹| ≤ 1 := by rw [abs_le]; constructor <;> linarith [inv_nonneg.mpr hk_pos.le]
      have hprod : |(1 - 2 * (k : ℝ)⁻¹) * Matrix.trace (G * J_mat)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hGJ.1]; nlinarith
      nlinarith
    have h3 : |Matrix.trace (E ^ 3)| ≤ 4 := by
      rw [hE3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have htr1 : Matrix.trace (1 : Matrix (Fin k) (Fin k) ℝ) = (k : ℝ) := by simp [Matrix.trace]
      have htrJ : Matrix.trace J_mat = 1 := by
        rw [Matrix.trace]; simp only [J_mat, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
      rw [htr1, htrJ, mul_one]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hinv_le : (k : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hk_pos (by norm_num)]; linarith
      have hinv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
      have h1_eq : (k : ℝ)⁻¹ ^ 3 * (k : ℝ) = (k : ℝ)⁻¹ ^ 2 := by field_simp [hk_pos.ne']
      rw [h1_eq]
      rw [abs_le]; constructor <;> nlinarith
    rw [hB_eq, ← htr_Gmat3, hE_exp]
    have htri := (abs_add_le (3 * Matrix.trace (G_mat ^ 2 * E) + 3 * Matrix.trace (G_mat * E ^ 2))
      (Matrix.trace (E ^ 3))).trans
      (add_le_add (abs_add_le (3 * Matrix.trace (G_mat ^ 2 * E)) (3 * Matrix.trace (G_mat * E ^ 2))) le_rfl)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    linarith
  -- Step 2: tr(B^3) ≥ -32 (since G ≥ 0 ⇒ tr(G^3) ≥ 0)!
  have htr_B3_lo : -(32 : ℝ) ≤ Matrix.trace (B ^ 3) := by
    have hnn : 0 ≤ α ^ 3 * Matrix.trace (G ^ 3) := mul_nonneg (pow_nonneg hα_nn 3) (htr_G_diag 3).1
    linarith [(abs_le.mp htr_B3_diff).1]
  -- Step 3: tr(B^4) ≤ 128 * (1 + tr(G^4)) via trace_add_pow_four_le!
  have hG_sym : Gᵀ = G := by
    ext a b; simp [G, graphAdjMat, F.adj_comm b a]
  have hGmat_sym : G_matᵀ = G_mat := by
    show (α • G)ᵀ = α • G; rw [Matrix.transpose_smul, hG_sym]
  have hI_sym : I_matᵀ = I_mat := by
    show ((k : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hJ_sym : J_matᵀ = J_mat := by ext a b; simp [J_mat]
  have htr_B4 : Matrix.trace (B ^ 4) ≤ 128 * (1 + Matrix.trace (G ^ 4)) := by
    have h1 := trace_add_pow_four_le G_mat (I_mat + (-J_mat)) hGmat_sym
      (by rw [Matrix.transpose_add, Matrix.transpose_neg, hI_sym, hJ_sym])
    have h2 := trace_add_pow_four_le I_mat (-J_mat) hI_sym (by rw [Matrix.transpose_neg, hJ_sym])
    have hB_rew : B = G_mat + (I_mat + (-J_mat)) := by rw [hB_eq, sub_eq_add_neg]
    have htr_Gmat4 : Matrix.trace (G_mat ^ 4) ≤ Matrix.trace (G ^ 4) := by
      have : G_mat ^ 4 = (α ^ 4) • (G ^ 4) := by dsimp [G_mat]; rw [smul_pow]
      rw [this, Matrix.trace_smul, smul_eq_mul]
      have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_nn hα_le1
      have hG4_nn : 0 ≤ Matrix.trace (G ^ 4) := (htr_G_diag 4).1
      nlinarith
    have htr_I4 : Matrix.trace (I_mat ^ 4) ≤ 1 := by
      have : I_mat ^ 4 = ((k : ℝ)⁻¹ ^ 4) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        dsimp [I_mat]; rw [smul_pow, one_pow]
      rw [this, Matrix.trace_smul, smul_eq_mul, show Matrix.trace (1 : Matrix (Fin k) (Fin k) ℝ) = (k : ℝ) by simp [Matrix.trace]]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : (k : ℝ)⁻¹ ^ 4 * (k : ℝ) = ((k : ℝ) ^ 3)⁻¹ := by field_simp [hk_pos.ne']
      rw [this]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1)
    have htr_J4 : Matrix.trace ((-J_mat) ^ 4) = 1 := by
      have hneg : (-J_mat) ^ 4 = J_mat ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq (-J_mat), neg_mul_neg, ← sq]
      have hJ4 : J_mat ^ 4 = J_mat := by
        calc J_mat ^ 4 = J_mat * (J_mat * (J_mat * J_mat)) := by
              simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
          _ = J_mat := by rw [hJ_sq, hJ_sq, hJ_sq]
      rw [hneg, hJ4, Matrix.trace]
      simp only [J_mat, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    rw [hB_rew]
    have hG4_nn : 0 ≤ Matrix.trace (G ^ 4) := (htr_G_diag 4).1
    linarith
  exact ⟨htr_B3_diff, htr_B3_lo, htr_B4⟩

set_option maxHeartbeats 1200000 in
/-- **Proposition 3.4 — Slightly Non-Regular Direct Trace Expansion (`prop:direct-trace-pm`, `eq:direct-trace-nonreg`)**:
    Fix `κ ∈ (0, 1/2]` and `Δ₀, C₁ > 0`. There exist `N₀, C_err` (depending only on `κ, Δ₀, C₁`)
    such that for every `N ≥ N₀`, even `k = 2m` with `N/2 ≤ k ≤ 2N`, integer `r` with
    `N^κ ≤ r ≤ √N`, `0 ≤ H ≤ √N`, and every real simple graph `F` on `Fin (2m)` with
    `∀ v, 0 ≤ r - deg_F(v) ≤ Δ₀`, `∑ v, (r - deg_F(v)) ≤ C₁ H r`, and `‖B‖ ≤ 2 r^{-1/3}`
    (where `B = centeredAdjMat F r`), we have `0 < graphPmCount F` and
    `|log(graphPmCount F) - (k * λ_r - (1/6) * tr(B^3))| ≤ C_err * (1 + H + k / r^2 + tr(B^4))`. -/
theorem prop_3_4_direct_trace_nonreg
    {κ Δ₀ C₁ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / 2) (hΔ₀ : 0 < Δ₀) (hC₁ : 0 < C₁) :
    ∃ (N₀ : ℕ) (C_err : ℝ), 0 < C_err ∧
      ∀ (N m r : ℕ) (H : ℝ) (F : SimpleGraph (Fin (2 * m))) [DecidableRel F.Adj],
        N₀ ≤ N →
        (N : ℝ) / 2 ≤ ((2 * m : ℕ) : ℝ) → ((2 * m : ℕ) : ℝ) ≤ 2 * (N : ℝ) →
        (N : ℝ) ^ κ ≤ (r : ℝ) → (r : ℝ) ≤ Real.sqrt (N : ℝ) →
        0 ≤ H → H ≤ Real.sqrt (N : ℝ) →
        (∀ v : Fin (2 * m), (F.degree v : ℝ) ≤ (r : ℝ)) →
        (∀ v : Fin (2 * m), (r : ℝ) - (F.degree v : ℝ) ≤ Δ₀) →
        (∑ v : Fin (2 * m), ((r : ℝ) - (F.degree v : ℝ))) ≤ C₁ * H * (r : ℝ) →
        matOpNorm (centeredAdjMat F (r : ℝ)) ≤ 2 * (r : ℝ) ^ (-(1 / 3 : ℝ)) →
        0 < graphPmCount F ∧
        |Real.log (graphPmCount F : ℝ) -
          (((2 * m : ℕ) : ℝ) * (gRate r - gRate (r - 1)) -
            (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat F (r : ℝ) ^ 3))| ≤
          C_err * (1 + H + ((2 * m : ℕ) : ℝ) / ((r : ℝ) ^ 2) +
            Matrix.trace (centeredAdjMat F (r : ℝ) ^ 4)) := by
  classical
  -- Fix canonical η, L, C₀ from Theorem 3.2!
  let C₀ : ℝ := max 1 (max Δ₀ C₁)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η : ℝ := min (1 / 100000) (1 / (100 * (Nat.ceil (4 / κ) : ℝ)))
  have hceil_pos : (0 : ℝ) < (Nat.ceil (4 / κ) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (by norm_num) hκ_pos)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 100000 := min_le_left _ _
  have hη_le2 : η ≤ 1 / (100 * (Nat.ceil (4 / κ) : ℝ)) := min_le_right _ _
  let L : ℕ := max 4 (Nat.ceil (5 / (κ * η)))
  have hL_ge4 : 4 ≤ L := le_max_left _ _
  have hL_trunc : Nat.ceil (5 / (κ * η)) ≤ L := le_max_right _ _
  -- Obtain N₁ from Theorem 3.2(iii) and N₂ from theorem_3_2_cauchy_truncation!
  obtain ⟨N₁, hpart3⟩ := theorem_3_2_part_iii hκ_pos hκ_le hC₀_pos hη_pos hη_le1 hη_le2 (1 / 16) (by norm_num)
  obtain ⟨N₂, htrunc⟩ := theorem_3_2_cauchy_truncation hκ_pos hκ_le hC₀_pos hη_pos hη_le1 hη_le2 hL_trunc
  -- Obtain uniform constants for tildeL (q = 1..L), tildeL_three_approx, and kappaCumulant (i = 1..L)!
  have hC_tilde_ex : ∃ C_tl : ℝ, 1 ≤ C_tl ∧
      ∀ q ∈ Finset.Icc 1 L, ∀ {k : ℕ} (B_R : Matrix (Fin k) (Fin k) ℝ) {r : ℝ},
        1 ≤ r → B_Rᵀ = B_R → (∀ a, B_R a a = 0) → matOpNorm B_R ≤ 1 →
        (∀ a, ∑ b, |B_R a b| ≤ 2) → (∀ a b, |B_R a b| ≤ 1 / r) →
        ‖tildeL (B_R.map Complex.ofReal) q‖ ≤ C_tl * ((∑ a, |∑ b, B_R a b|) + (k : ℝ) / r) ∧
        (4 ≤ q → ‖tildeL (B_R.map Complex.ofReal) q‖ ≤
          C_tl * ((∑ a, |∑ b, B_R a b|) + (k : ℝ) / r ^ 2 + Matrix.trace (B_R ^ 4))) := by
    let getC : ℕ → ℝ := fun q => if hq : 1 ≤ q then (norm_tildeL_bounds q hq).choose else 1
    refine ⟨max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ getC),
      le_max_left _ _, ?_⟩
    intro q hq k B_R r hr hsym hdiag hop hrow hentry
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hle_max : getC q ≤ max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ getC) :=
      le_trans (Finset.le_sup' getC hq) (le_max_right _ _)
    have hspec := (norm_tildeL_bounds q hq1).choose_spec.2 B_R hr hsym hdiag hop hrow hentry
    have hCq_eq : getC q = (norm_tildeL_bounds q hq1).choose := by simp [getC, hq1]
    rw [hCq_eq] at hle_max
    have hH_nn : 0 ≤ ∑ a : Fin k, |∑ b : Fin k, B_R a b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hr_pos : 0 < r := by linarith
    have htr4_nn : 0 ≤ Matrix.trace (B_R ^ 4) := by
      have := (abs_trace_pow_le_real_symm B_R hsym hop).2 4 le_rfl
      linarith [abs_nonneg (Matrix.trace (B_R ^ 4))]
    exact ⟨hspec.1.trans (mul_le_mul_of_nonneg_right hle_max (by positivity)),
      fun hq4 => (hspec.2 hq4).trans (mul_le_mul_of_nonneg_right hle_max (by positivity))⟩
  obtain ⟨C_tl, hCtl_ge1, hCtl⟩ := hC_tilde_ex
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := tildeL_three_approx
  have hC_kap_ex : ∃ C_kap : ℝ, 1 ≤ C_kap ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ (k χ : ℕ) (j : Fin χ → ℕ),
        4 * i ≤ k → 1 ≤ χ → χ ≤ i → j ∈ posComp χ i →
        |kappaCumulant k χ j| ≤ C_kap * (k : ℝ) ^ (1 - (χ : ℤ)) := by
    let getK : ℕ → ℝ := fun i => if hi : 1 ≤ i then (abs_kappaCumulant_le i hi).choose else 1
    refine ⟨max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ getK),
      le_max_left _ _, ?_⟩
    intro i hi k χ j hk4 hχ1 hχi hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hle_max : getK i ≤ max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ getK) :=
      le_trans (Finset.le_sup' getK hi) (le_max_right _ _)
    have hspec := (abs_kappaCumulant_le i hi1).choose_spec.2 k χ j hk4 hχ1 hχi hj
    have hKi_eq : getK i = (abs_kappaCumulant_le i hi1).choose := by simp [getK, hi1]
    rw [hKi_eq] at hle_max
    exact hspec.trans (mul_le_mul_of_nonneg_right hle_max (zpow_nonneg (Nat.cast_nonneg k) _))
  obtain ⟨C_kap, hCkap_ge1, hCkap⟩ := hC_kap_ex
  -- Choose N₀ large enough so that:
  -- N ≥ max N₁ N₂, k ≥ max (8 * L^2 + 32) 100, r ≥ 8 (so 2 r^{-1/3} ≤ 1), r ≤ k - 1!
  let N_r8 : ℕ := Nat.ceil ((8 : ℝ) ^ (1 / κ)) + 1
  let N₀ : ℕ := max (max N₁ N₂) (max (16 * L ^ 2 + 64) (max N_r8 100))
  -- Explicit C_err depending only on L, C_tl, C₃, C_kap, C₀, Δ₀, C₁!
  let B_comp : ℝ := C_kap * ((L : ℝ) ^ L) * (C_tl * (2 * C₁ + 1)) ^ L
  let C_err : ℝ := 100 + 20 * C₁ + 20 * Δ₀ * C₁ + 20 * C₃ * (C₁ + 1) +
    (L : ℝ) * (20 * C_tl * (C₁ + 1) + 20 * (L : ℝ) * B_comp * (C₁ + 1))
  refine ⟨N₀, C_err, by positivity, ?_⟩
  intro N m r H F _ hN hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hdeg_le hdeg_ge hD_def hop
  let k : ℕ := 2 * m
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_16L2 : 16 * L ^ 2 + 64 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_100 : 100 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_ge_8L2 : 8 * L ^ 2 + 32 ≤ k := by
    have h1 : (16 * L ^ 2 + 64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_16L2
    have h2 : (8 * L ^ 2 + 32 : ℝ) ≤ (k : ℝ) := by dsimp [k]; linarith
    exact_mod_cast h2
  have hk_ge_8L : 8 * L + 16 ≤ k := by
    have hL1 : L ≤ L ^ 2 := by nlinarith
    omega
  have hm_ge_L : L + 4 ≤ m := by dsimp [k] at hk_ge_8L; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Prove r ≥ 8 (hence r ≥ 2, r ≥ 1, and 2 r^{-1/3} ≤ 1)!
  have hr_ge8 : (8 : ℝ) ≤ (r : ℝ) := by
    have hNr : N_r8 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hN)
    have h1 : (8 : ℝ) ^ (1 / κ) ≤ (N : ℝ) := by
      have h2 : (8 : ℝ) ^ (1 / κ) ≤ (N_r8 : ℝ) := by dsimp [N_r8]; push_cast; linarith [Nat.le_ceil ((8 : ℝ) ^ (1 / κ))]
      exact h2.trans (by exact_mod_cast hNr)
    have hpow : (8 : ℝ) = ((8 : ℝ) ^ (1 / κ)) ^ κ := by
      rw [← Real.rpow_mul (by norm_num)]; field_simp [hκ_pos.ne']; simp
    rw [hpow]
    exact (Real.rpow_le_rpow (by positivity) h1 hκ_pos.le).trans hr_lo
  have hr_ge2 : 2 ≤ r := by exact_mod_cast (show (2 : ℝ) ≤ (r : ℝ) by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_le_k1 : (r : ℝ) ≤ (k : ℝ) - 1 := by
    have hN100_R : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 10 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    dsimp [k]; linarith
  have hop1 : matOpNorm (centeredAdjMat F (r : ℝ)) ≤ 1 := by
    have hr3 : (r : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hr_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hr_pos _) (by norm_num),
        show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      have h8 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h8]; exact Real.rpow_le_rpow (by norm_num) hr_ge8 (by norm_num)
    linarith
  -- Apply Theorem 3.2(iii) and Cauchy truncation to B := centeredAdjMatC F r!
  let B_R := centeredAdjMat F (r : ℝ)
  let B := B_R.map Complex.ofReal
  have hB_zf : IsComplexZeroFreeMat B (r : ℝ) H C₀ :=
    centeredAdjMatC_isComplexZeroFreeMat F hr_pos hr_le_k1 hH_nn hΔ₀.le hC₁.le hdeg_le hdeg_ge hD_def hop
  have ⟨hW_ne, hlogW0, hW_exp, hlogW_diff, _⟩ :=
    hpart3 N m (r : ℝ) H B hN1 hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB_zf
  have htrunc_bd := htrunc N m (r : ℝ) H B hN2 hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB_zf
  let logWB : ℂ → ℂ := fun t =>
    ∫ s in (0 : ℝ)..1, (deriv (normPmPoly B) ((s : ℂ) * t) * t) / normPmPoly B ((s : ℂ) * t)
  change logWB 0 = 0 at hlogW0
  change ‖logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / (i.factorial : ℂ)‖ ≤
    ((N : ℝ)⁻¹) ^ 4 at htrunc_bd
  have hRw_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ η := Real.one_le_rpow (by linarith) hη_pos.le
  have hW0 : normPmPoly B 0 = 1 := by
    rw [normPmPoly_eq_sum_invGammaCoeff, Finset.sum_eq_single 0]
    · have hcoeff0 : matchingPolyCoeff B 0 = 1 := by
        unfold matchingPolyCoeff
        have h1 : (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter (fun S => IsMatching S ∧ S.card = 0) = {∅} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ⟨by simp, by simp⟩, h⟩⟩
        rw [h1, Finset.sum_singleton]; simp
      simp [invGammaCoeff, hcoeff0]
    · intro i _ hi0; simp [zero_pow hi0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  have ⟨hW1_im, hW1_re_pos, hlog_W1_eq⟩ :=
    real_log_normPmPoly_eq_re_logWB B_R hRw_ge1 hW_ne logWB hW_exp hW0
  -- Deduce 0 < graphPmCount F and exact decomposition of log(graphPmCount F)!
  have hpm_eqC := graphPmCount_eq_normPmPoly (m := m) (by omega) F hr_pos
  have hbase_pos : 0 < ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) *
      ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m := by
    have h1 : 0 < ∏ j ∈ Finset.range m, (2 * j + 1) := Finset.prod_pos fun j _ => by omega
    have h2 : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hpm_eqR : (graphPmCount F : ℝ) =
      (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) *
        (normPmPoly B 1).re := by
    have hre := congrArg Complex.re hpm_eqC
    have hmul_im : (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℂ) *
        ((((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hmul_re : (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℂ) *
        ((((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m : ℝ) : ℂ)).re =
        ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m := by
      norm_cast
    rw [Complex.natCast_re, Complex.mul_re, hmul_re, hmul_im, zero_mul, sub_zero] at hre
    exact hre
  have hpm_pos_R : (0 : ℝ) < (graphPmCount F : ℝ) := by rw [hpm_eqR]; exact mul_pos hbase_pos hW1_re_pos
  have hpm_pos : 0 < graphPmCount F := by exact_mod_cast hpm_pos_R
  refine ⟨hpm_pos, ?_⟩
  -- Rewrite log(graphPmCount F) = log(base) + Re(logWB 1)!
  have hlog_pm : Real.log (graphPmCount F : ℝ) =
      Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) +
        (logWB 1).re := by
    rw [hpm_eqR, Real.log_mul hbase_pos.ne' hW1_re_pos.ne', hlog_W1_eq]
  -- Extract Taylor coefficients c i := iteratedDeriv i logWB 0 / i! and verify the logWB recursion!
  let c : ℕ → ℂ := fun i => iteratedDeriv i logWB 0 / (i.factorial : ℂ)
  have hc0 : c 0 = 0 := by simp [c, hlogW0]
  have hrec_c : ∀ n < L, ((n + 1 : ℕ) : ℂ) * ((invGammaCoeff (2 * m) (n + 1) : ℂ) * matchingPolyCoeff B (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) *
        ((invGammaCoeff (2 * m) (n - j) : ℂ) * matchingPolyCoeff B (n - j)) := by
    have hW_diff : DifferentiableOn ℂ (normPmPoly B) (Metric.ball (0 : ℂ) ((r : ℝ) ^ η)) :=
      (by unfold normPmPoly; fun_prop : Differentiable ℂ (normPmPoly B)).differentiableOn
    have htexp := taylor_exp_recursion (show (0 : ℝ) < (r : ℝ) ^ η by positivity)
      hlogW_diff hW_diff (fun z hz => hW_exp z (Metric.ball_subset_closedBall hz))
    intro n hn
    -- Compute iteratedDeriv q (normPmPoly B) 0 / q! = invGammaCoeff (2m) q * matchingPolyCoeff B q for q ≤ m!
    have hW_deriv : ∀ q ≤ m, iteratedDeriv q (normPmPoly B) 0 / (q.factorial : ℂ) =
        (invGammaCoeff (2 * m) q : ℂ) * matchingPolyCoeff B q := by
      intro q hqm
      -- normPmPoly B z = Polynomial.eval z P where P = ∑ i ∈ range (m + 1), C (d_i) * X^i!
      let P : Polynomial ℂ := ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((invGammaCoeff (2 * m) i : ℂ) * matchingPolyCoeff B i) * Polynomial.X ^ i
      have hPeval : normPmPoly B = fun z => Polynomial.eval z P := funext fun z => by
        rw [normPmPoly_eq_sum_invGammaCoeff]
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [hPeval]
      have hpoly_hasDeriv : ∀ (Q : Polynomial ℂ) (z : ℂ),
          HasDerivAt (fun w => Polynomial.eval w Q) (Polynomial.eval z (Polynomial.derivative Q)) z := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q ihp ihq =>
          intro z
          have hev : (fun w => Polynomial.eval w (p + q)) = (fun w => Polynomial.eval w p + Polynomial.eval w q) :=
            funext fun w => Polynomial.eval_add
          rw [hev, Polynomial.derivative_add, Polynomial.eval_add]
          exact (ihp z).add (ihq z)
        | monomial d a =>
          intro z
          have h1 : (fun w : ℂ => Polynomial.eval w (Polynomial.monomial d a)) = fun w => a * w ^ d :=
            funext fun w => Polynomial.eval_monomial
          rw [h1, Polynomial.derivative_monomial, Polynomial.eval_monomial]
          have hd := (hasDerivAt_pow d z).const_mul a
          convert hd using 1
          cases d with
          | zero => simp
          | succ d => push_cast; ring
      have hderiv_poly : ∀ (s : ℕ) (Q : Polynomial ℂ),
          iteratedDeriv s (fun z => Polynomial.eval z Q) 0 = (Q.coeff s) * (s.factorial : ℂ) := by
        intro s
        induction s with
        | zero => intro Q; simp [Polynomial.coeff_zero_eq_eval_zero]
        | succ s ihs =>
          intro Q
          have h1 : deriv (fun z => Polynomial.eval z Q) = fun z => Polynomial.eval z (Polynomial.derivative Q) :=
            funext fun z => (hpoly_hasDeriv Q z).deriv
          rw [iteratedDeriv_succ', h1, ihs (Polynomial.derivative Q), Polynomial.coeff_derivative,
            Nat.factorial_succ]
          push_cast; ring
      rw [hderiv_poly q P, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))]
      simp only [P, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq; simp [hiq.symm]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hstep := htexp n
    rw [← hW_deriv (n + 1) (by omega), hstep]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := by rw [Finset.mem_range] at hj; omega
    rw [← hW_deriv (n - j) (by omega)]
  have hcum := logWB_coeff_eq_cumulant_sum (by omega : L ≤ m) B (centeredAdjMatC_symm F (r : ℝ))
    (centeredAdjMatC_diag F (r : ℝ)) c hc0 hrec_c
  -- Bound the individual quantities H_row, D_def, B_R properties!
  let H_row : ℝ := ∑ a : Fin (2 * m), |∑ b : Fin (2 * m), B_R a b|
  let D_def : ℝ := ∑ v : Fin (2 * m), ((r : ℝ) - (F.degree v : ℝ))
  have hD_nn : 0 ≤ D_def := Finset.sum_nonneg fun v _ => sub_nonneg.mpr (hdeg_le v)
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hH_row_eq : H_row = (((k : ℝ) - 1) / ((k : ℝ) * (r : ℝ))) * D_def := by
    dsimp [H_row, D_def, B_R]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [centeredAdjMat_rowSum_eq F hr_pos.ne' hk_pos.ne' a, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg hk1_nn (mul_pos hk_pos hr_pos).le),
      abs_of_nonneg (sub_nonneg.mpr (hdeg_le a))]
  have hH_row_le : H_row ≤ C₁ * H := by
    rw [hH_row_eq]
    have hfrac : ((k : ℝ) - 1) / ((k : ℝ) * (r : ℝ)) ≤ 1 / (r : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hk_pos hr_pos) hr_pos]; nlinarith
    calc (((k : ℝ) - 1) / ((k : ℝ) * (r : ℝ))) * D_def
        ≤ (1 / (r : ℝ)) * (C₁ * H * (r : ℝ)) := mul_le_mul hfrac hD_def hD_nn (by positivity)
      _ = C₁ * H := by field_simp [hr_pos.ne']
  have hH_le_kr : H ≤ 2 * ((k : ℝ) / (r : ℝ)) := by
    have hHr : H * (r : ℝ) ≤ (N : ℝ) := by
      calc H * (r : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul hH_hi hr_hi hr_pos.le (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    rw [show 2 * ((k : ℝ) / (r : ℝ)) = (2 * (k : ℝ)) / (r : ℝ) by ring, le_div_iff₀ hr_pos]
    dsimp [k] at hk_lo ⊢; linarith
  have hHrow_le_kr : H_row ≤ 2 * C₁ * ((k : ℝ) / (r : ℝ)) :=
    hH_row_le.trans (by nlinarith)
  have hB_row : ∀ a : Fin (2 * m), ∑ b : Fin (2 * m), |B_R a b| ≤ 2 := fun a =>
    centeredAdjMat_rowSum_abs_le F hr_pos hr_le_k1 a (hdeg_le a)
  have hB_ent : ∀ a b : Fin (2 * m), |B_R a b| ≤ 1 / (r : ℝ) := fun a b =>
    centeredAdjMat_entry_le F hr_pos hr_le_k1 a b
  have hB_sym : B_Rᵀ = B_R := centeredAdjMat_symm F (r : ℝ)
  have hB_diag : ∀ a, B_R a a = 0 := centeredAdjMat_diag F (r : ℝ)
  have htr4_nn : 0 ≤ Matrix.trace (B_R ^ 4) := by
    have := (abs_trace_pow_le_real_symm B_R hB_sym hop1).2 4 le_rfl
    linarith [abs_nonneg (Matrix.trace (B_R ^ 4))]
  -- Helper: bound the disconnected (χ ≥ 2) sum at ANY order i ∈ [2, L] by (L * B_comp) * (H_row + k / r^2)!
  have hdisc_bd : ∀ i ∈ Finset.Icc 2 L,
      ‖∑ χ ∈ Finset.Icc 2 i, ((χ.factorial : ℂ)⁻¹) *
        ∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)‖ ≤
      (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiL : i ≤ L := (Finset.mem_Icc.mp hi).2
    refine (norm_sum_le _ _).trans ?_
    have hterm_χ : ∀ χ ∈ Finset.Icc 2 i,
        ‖((χ.factorial : ℂ)⁻¹) * ∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) *
          ∏ q : Fin χ, tildeL B (j q)‖ ≤
        B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
      intro χ hχ
      have hχ2 : 2 ≤ χ := (Finset.mem_Icc.mp hχ).1
      have hχi : χ ≤ i := (Finset.mem_Icc.mp hχ).2
      rw [norm_mul]
      have hfac_le1 : ‖((χ.factorial : ℂ)⁻¹)‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos χ)
      have hpc_card : ((posComp χ i).card : ℝ) ≤ (L : ℝ) ^ L := by
        let emb : (posComp χ i) → (Fin χ → Fin i) := fun ⟨α, hα⟩ q =>
          ⟨α q - 1, by
            have h1 := (mem_posComp.mp hα).1 q
            have hle : α q ≤ ∑ t : Fin χ, α t :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
            rw [(mem_posComp.mp hα).2] at hle; omega⟩
        have hemb_inj : Function.Injective emb := by
          rintro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ hEq
          apply Subtype.ext; funext q
          have h1 : 1 ≤ α₁ q := (mem_posComp.mp hα₁).1 q
          have h2 : 1 ≤ α₂ q := (mem_posComp.mp hα₂).1 q
          have hq : α₁ q - 1 = α₂ q - 1 := congrArg Fin.val (congrFun hEq q)
          change α₁ q = α₂ q
          rw [← Nat.sub_add_cancel h1, hq, Nat.sub_add_cancel h2]
        have hnat : (posComp χ i).card ≤ i ^ χ := by
          have := Fintype.card_le_of_injective emb hemb_inj
          simpa using this
        have hnat2 : i ^ χ ≤ L ^ L :=
          (Nat.pow_le_pow_left hiL χ).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat.trans hnat2
      have hterm_j : ∀ j ∈ posComp χ i,
          ‖(kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)‖ ≤
          C_kap * (C_tl * (2 * C₁ + 1)) ^ L * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
        intro j hj
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
        have hkap := hCkap i (Finset.mem_Icc.mpr ⟨by omega, hiL⟩) (2 * m) χ j
          (by dsimp [k] at hk_ge_8L; omega) (by omega) hχi hj
        have hprod_le : (∏ q : Fin χ, ‖tildeL B (j q)‖) ≤
            (C_tl * (2 * C₁ + 1)) ^ χ * ((k : ℝ) / (r : ℝ)) ^ χ := by
          have hpt : ∀ q : Fin χ, ‖tildeL B (j q)‖ ≤ (C_tl * (2 * C₁ + 1)) * ((k : ℝ) / (r : ℝ)) := fun q => by
            have hjq1 : 1 ≤ j q := (mem_posComp.mp hj).1 q
            have hjqL : j q ≤ L := by
              have hle : j q ≤ ∑ t : Fin χ, j t :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
              rw [(mem_posComp.mp hj).2] at hle; omega
            have h1 := (hCtl (j q) (Finset.mem_Icc.mpr ⟨hjq1, hjqL⟩) B_R (by linarith) hB_sym hB_diag hop1 hB_row hB_ent).1
            calc ‖tildeL B (j q)‖ ≤ C_tl * (H_row + (k : ℝ) / (r : ℝ)) := h1
              _ ≤ C_tl * (2 * C₁ * ((k : ℝ) / (r : ℝ)) + (k : ℝ) / (r : ℝ)) := by gcongr
              _ = (C_tl * (2 * C₁ + 1)) * ((k : ℝ) / (r : ℝ)) := by ring
          calc ∏ q : Fin χ, ‖tildeL B (j q)‖
              ≤ ∏ _q : Fin χ, ((C_tl * (2 * C₁ + 1)) * ((k : ℝ) / (r : ℝ))) := by
                gcongr with q _; exact hpt q
            _ = (C_tl * (2 * C₁ + 1)) ^ χ * ((k : ℝ) / (r : ℝ)) ^ χ := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        have hk_pow : (k : ℝ) ^ (1 - (χ : ℤ)) * ((k : ℝ) / (r : ℝ)) ^ χ ≤ (k : ℝ) / (r : ℝ) ^ 2 := by
          have h1 : (k : ℝ) ^ (1 - (χ : ℤ)) = (k : ℝ) / (k : ℝ) ^ χ := by
            rw [zpow_sub₀ hk_pos.ne', zpow_one, zpow_natCast]
          rw [h1, div_pow]
          have h2 : ((k : ℝ) / (k : ℝ) ^ χ) * ((k : ℝ) ^ χ / (r : ℝ) ^ χ) = (k : ℝ) / (r : ℝ) ^ χ := by
            have hkpow_ne : (k : ℝ) ^ χ ≠ 0 := (pow_pos hk_pos χ).ne'
            field_simp [hkpow_ne, (pow_pos hr_pos χ).ne']
          rw [h2]
          exact div_le_div_of_nonneg_left hk_pos.le (pow_pos hr_pos 2)
            (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (r : ℝ)) hχ2)
        have hbase_ge1 : (1 : ℝ) ≤ C_tl * (2 * C₁ + 1) := by nlinarith
        have hpow_C : (C_tl * (2 * C₁ + 1)) ^ χ ≤ (C_tl * (2 * C₁ + 1)) ^ L :=
          pow_le_pow_right₀ hbase_ge1 (by omega)
        have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc |kappaCumulant (2 * m) χ j| * ∏ q : Fin χ, ‖tildeL B (j q)‖
            ≤ (C_kap * (k : ℝ) ^ (1 - (χ : ℤ))) * ((C_tl * (2 * C₁ + 1)) ^ χ * ((k : ℝ) / (r : ℝ)) ^ χ) :=
              mul_le_mul hkap hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = C_kap * (C_tl * (2 * C₁ + 1)) ^ χ * ((k : ℝ) ^ (1 - (χ : ℤ)) * ((k : ℝ) / (r : ℝ)) ^ χ) := by ring
          _ ≤ C_kap * (C_tl * (2 * C₁ + 1)) ^ L * ((k : ℝ) / (r : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_C (by positivity)) hk_pow (by positivity) (by positivity)
          _ ≤ C_kap * (C_tl * (2 * C₁ + 1)) ^ L * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
              nlinarith [show (0 : ℝ) ≤ C_kap * (C_tl * (2 * C₁ + 1)) ^ L by positivity]
      calc ‖((χ.factorial : ℂ)⁻¹)‖ * ‖∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)‖
          ≤ 1 * ∑ j ∈ posComp χ i, ‖(kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)‖ :=
            mul_le_mul hfac_le1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ _j ∈ posComp χ i, (C_kap * (C_tl * (2 * C₁ + 1)) ^ L * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
            rw [one_mul]; exact Finset.sum_le_sum hterm_j
        _ = ((posComp χ i).card : ℝ) * (C_kap * (C_tl * (2 * C₁ + 1)) ^ L * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) ^ L * (C_kap * (C_tl * (2 * C₁ + 1)) ^ L * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
            have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
            exact mul_le_mul_of_nonneg_right hpc_card (by positivity)
        _ = B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by dsimp [B_comp]; ring
    calc ∑ χ ∈ Finset.Icc 2 i, ‖((χ.factorial : ℂ)⁻¹) * ∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) *
            ∏ q : Fin χ, tildeL B (j q)‖
        ≤ ∑ _χ ∈ Finset.Icc 2 i, (B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm_χ
      _ = ((Finset.Icc 2 i).card : ℝ) * (B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
          have hcard : ((Finset.Icc 2 i).card : ℝ) ≤ (L : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : i + 1 - 2 ≤ L)
          have hH_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by ring
  -- Helper: split c i = invGammaCoeff k i * tildeL B i + (χ ≥ 2 sum) for 1 ≤ i ≤ L!
  have hc_split : ∀ i ∈ Finset.Icc 1 L,
      c i = (invGammaCoeff (2 * m) i : ℂ) * tildeL B i +
        ∑ χ ∈ Finset.Icc 2 i, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q) := by
    intro i hi
    rw [hcum i hi]
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hIcc : Finset.Icc 1 i = insert 1 (Finset.Icc 2 i) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    have hpc1 : posComp 1 i = {fun _ => i} := by
      ext α; simp only [mem_posComp, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro ⟨_, h⟩; funext q; fin_cases q; exact h
      · rintro rfl; exact ⟨fun _ => hi1, rfl⟩
    rw [hpc1, Finset.sum_singleton, Fin.prod_univ_one]
    have hkap1 : kappaCumulant (2 * m) 1 (fun _ => i) = invGammaCoeff (2 * m) i := by
      unfold kappaCumulant
      have huniq : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) =
          {Finpartition.indiscrete (by simp : (Finset.univ : Finset (Fin 1)) ≠ ⊥)} := by
        ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext U
        simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
        constructor
        · intro hU
          have hne := finpart_nonempty π hU
          obtain ⟨x, hx⟩ := hne
          ext y; simp only [Finset.mem_univ, iff_true]
          have : y = x := Subsingleton.elim y x
          rwa [this]
        · rintro rfl
          have h0 := π.part_mem.mpr (Finset.mem_univ (0 : Fin 1))
          have hsub : π.part (0 : Fin 1) = Finset.univ := by
            ext y; simp only [Finset.mem_univ, iff_true]
            have : y = 0 := Subsingleton.elim y 0
            rw [this]; exact π.mem_part (Finset.mem_univ _)
          rwa [hsub] at h0
      rw [huniq, Finset.sum_singleton]
      simp [Finpartition.indiscrete_parts]
    rw [hkap1]; simp
  -- Elementary bound on invGammaCoeff k i for 1 ≤ i ≤ L: 1 ≤ a_i ≤ 1 + 4 i^2 / k ≤ 2!
  have ha_bd : ∀ i ≤ L, 1 ≤ invGammaCoeff (2 * m) i ∧ invGammaCoeff (2 * m) i - 1 ≤ 4 * (i : ℝ) ^ 2 / (k : ℝ) := by
    intro i hiL
    unfold invGammaCoeff
    have hden_pos : 0 < ∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun j hj => Nat.cast_pos.mpr (by rw [Finset.mem_range] at hj; dsimp [k] at hk_ge_8L; omega)
    have hden_le : ∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ i := by
      calc ∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ)
          ≤ ∏ _j ∈ Finset.range i, ((2 * m : ℕ) : ℝ) := by
            gcongr with j _; exact_mod_cast (by omega : 2 * m - 2 * j - 1 ≤ 2 * m)
        _ = ((2 * m : ℕ) : ℝ) ^ i := by rw [Finset.prod_const, Finset.card_range]
    constructor
    · exact (one_le_div hden_pos).mpr hden_le
    · -- Bernoulli lower bound on ∏_{j < i} (1 - (2j+1)/k) ≥ 1 - i^2 / k ≥ 1/2!
      have hrat : (∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ^ i =
          ∏ j ∈ Finset.range i, (1 - ((2 * j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [show ((2 * m : ℕ) : ℝ) ^ i = ∏ _j ∈ Finset.range i, ((2 * m : ℕ) : ℝ) by
              rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hlt : 2 * j + 1 ≤ 2 * m := by dsimp [k] at hk_ge_8L; omega
        rw [show 2 * m - 2 * j - 1 = 2 * m - (2 * j + 1) by omega, Nat.cast_sub hlt]
        have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
        dsimp [k]; field_simp [h2m_ne]
      have hbern : ∀ n ≤ L, 1 - (n : ℝ) ^ 2 / (k : ℝ) ≤ ∏ j ∈ Finset.range n, (1 - ((2 * j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hnL
          rw [Finset.prod_range_succ]
          have h1 := ihn (by omega)
          have hfac_nn : 0 ≤ 1 - ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ) := by
            have : (2 * n + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp [k] at hk_ge_8L; omega : 2 * n + 1 ≤ k)
            rw [sub_nonneg, div_le_one hk_pos]; push_cast at this ⊢; linarith
          calc 1 - ((n + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)
              ≤ (1 - (n : ℝ) ^ 2 / (k : ℝ)) * (1 - ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ)) := by
                have hdiff : (1 - (n : ℝ) ^ 2 / (k : ℝ)) * (1 - ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ)) -
                    (1 - ((n + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) =
                    (n : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
                  push_cast; field_simp [hk_pos.ne']; ring
                have hnn : 0 ≤ (n : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by positivity
                linarith
            _ ≤ (∏ j ∈ Finset.range n, (1 - ((2 * j + 1 : ℕ) : ℝ) / (k : ℝ))) *
                (1 - ((2 * n + 1 : ℕ) : ℝ) / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hfac_nn
      have hprod_lo : 1 - (i : ℝ) ^ 2 / (k : ℝ) ≤
          (∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ^ i := by
        rw [hrat]; exact hbern i hiL
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (i : ℝ) ^ 2 / (k : ℝ) := by
        have hi_sq : (i : ℝ) ^ 2 ≤ (k : ℝ) / 2 := by
          have hk8 : (8 * L ^ 2 + 32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_8L2
          have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hiL
          nlinarith
        have hdiv : (i : ℝ) ^ 2 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
        linarith
      have hinv : invGammaCoeff (2 * m) i ≤ (1 - (i : ℝ) ^ 2 / (k : ℝ))⁻¹ := by
        unfold invGammaCoeff
        rw [show ((2 * m : ℕ) : ℝ) ^ i / ∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ) =
            ((∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ^ i)⁻¹ by
          rw [inv_div]]
        exact inv_anti₀ (by linarith) hprod_lo
      have hdiff : (1 - (i : ℝ) ^ 2 / (k : ℝ))⁻¹ - 1 ≤ 4 * (i : ℝ) ^ 2 / (k : ℝ) := by
        have hpos : 0 < 1 - (i : ℝ) ^ 2 / (k : ℝ) := by linarith
        have hki_ne : (k : ℝ) - (i : ℝ) ^ 2 ≠ 0 := by
          have : (i : ℝ) ^ 2 / (k : ℝ) < 1 := by linarith
          rw [div_lt_one hk_pos] at this; linarith
        have heq : (1 - (i : ℝ) ^ 2 / (k : ℝ))⁻¹ - 1 = ((i : ℝ) ^ 2 / (k : ℝ)) / (1 - (i : ℝ) ^ 2 / (k : ℝ)) := by
          field_simp [hk_pos.ne', hpos.ne', hki_ne]; ring
        rw [heq, div_le_iff₀ hpos, show 4 * (i : ℝ) ^ 2 / (k : ℝ) = 4 * ((i : ℝ) ^ 2 / (k : ℝ)) by ring]
        have : 0 ≤ (i : ℝ) ^ 2 / (k : ℝ) := by positivity
        nlinarith
      change invGammaCoeff (2 * m) i - 1 ≤ 4 * (i : ℝ) ^ 2 / (k : ℝ)
      linarith
  have ha_le2 : ∀ i ≤ L, invGammaCoeff (2 * m) i ≤ 2 := fun i hiL => by
    have ⟨_, h2⟩ := ha_bd i hiL
    have hk8 : (8 * L ^ 2 + 32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_8L2
    have hiR : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hiL
    have h4 : 4 * (i : ℝ) ^ 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; nlinarith
    linarith
  -- Bound orders i = 1, 2, 3, and 4 ≤ i ≤ L!
  have hHrow_nn : 0 ≤ H_row := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Order i = 1: ‖c 1‖ ≤ H_row ≤ C₁ * H!
  have hc1_bd : ‖c 1‖ ≤ 2 * H_row := by
    rw [hc_split 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have hemp : Finset.Icc 2 1 = ∅ := by ext x; simp
    rw [hemp, Finset.sum_empty, add_zero, tildeL_one_eq B (centeredAdjMatC_symm F (r : ℝ)) (centeredAdjMatC_diag F (r : ℝ)),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ha_bd 1 (by omega)).1])]
    have hsum_bd : ‖∑ a : Fin (2 * m), ∑ b : Fin (2 * m), B a b‖ ≤ H_row := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (∑ b : Fin (2 * m), B a b) = ((∑ b : Fin (2 * m), B_R a b : ℝ) : ℂ) := by simp [B]
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have ha1 := ha_le2 1 (by omega)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc invGammaCoeff (2 * m) 1 * ((1 / 2 : ℝ) * ‖∑ a : Fin (2 * m), ∑ b : Fin (2 * m), B a b‖)
        ≤ 2 * ((1 / 2 : ℝ) * H_row) := by gcongr
      _ ≤ 2 * H_row := by linarith
  -- Order i = 2: ‖c 2 - k / (4 r)‖ ≤ 10 + Δ₀ * H_row + C₁ * H + L * B_comp * (H_row + k / r^2)!
  have hc2_bd : ‖c 2 - (((k : ℝ) / (4 * (r : ℝ)) : ℝ) : ℂ)‖ ≤
      10 + Δ₀ * H_row + C₁ * H + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    rw [hc_split 2 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩),
      tildeL_two_eq B (centeredAdjMatC_symm F (r : ℝ)) (centeredAdjMatC_diag F (r : ℝ))]
    have htr2_map : Matrix.trace (B ^ 2) = ((Matrix.trace (B_R ^ 2) : ℝ) : ℂ) := by
      have hpow : B ^ 2 = (B_R ^ 2).map Complex.ofReal := by
        rw [sq, sq]; ext a b; simp [B, Matrix.mul_apply]
      rw [hpow, Matrix.trace, Matrix.trace]; simp
    have hrow2_map : (∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B a b) ^ 2) =
        ((∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun a _ => by simp [B]
    rw [htr2_map, hrow2_map]
    -- Split (a₂ * ((1/4) tr B^2 - (1/2) ‖B 1‖₂²) + disc₂) - k / (4 r)!
    have hrew : (invGammaCoeff (2 * m) 2 : ℂ) * ((1 / 4 : ℂ) * ((Matrix.trace (B_R ^ 2) : ℝ) : ℂ) -
        (1 / 2 : ℂ) * ((∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2 : ℝ) : ℂ)) +
        (∑ χ ∈ Finset.Icc 2 2, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ 2, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)) -
        (((k : ℝ) / (4 * (r : ℝ)) : ℝ) : ℂ) =
        (((invGammaCoeff (2 * m) 2 - 1) * (Matrix.trace (B_R ^ 2) / 4) +
          (Matrix.trace (B_R ^ 2) - (k : ℝ) / (r : ℝ)) / 4 -
          invGammaCoeff (2 * m) 2 * (∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2) / 2 : ℝ) : ℂ) +
        (∑ χ ∈ Finset.Icc 2 2, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ 2, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)) := by
      push_cast; ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hdisc_bd 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
    rw [Complex.norm_real, Real.norm_eq_abs]
    have htr2_pos : 0 ≤ Matrix.trace (B_R ^ 2) := by
      have := (abs_trace_pow_le_real_symm B_R hB_sym hop1).1 2 le_rfl
      linarith [abs_nonneg (Matrix.trace (B_R ^ 2))]
    have htr2_le : Matrix.trace (B_R ^ 2) ≤ 2 * ((k : ℝ) / (r : ℝ)) := by
      have := trace_sq_le_row_entry B_R hB_sym (by positivity) hB_row hB_ent
      linarith [show ((2 * m : ℕ) : ℝ) * 2 * (1 / (r : ℝ)) = 2 * ((k : ℝ) / (r : ℝ)) by dsimp [k]; ring]
    have ha2 := ha_bd 2 (by omega)
    have hpart1 : |(invGammaCoeff (2 * m) 2 - 1) * (Matrix.trace (B_R ^ 2) / 4)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [ha2.1]) (by linarith))]
      calc (invGammaCoeff (2 * m) 2 - 1) * (Matrix.trace (B_R ^ 2) / 4)
          ≤ (4 * (2 : ℝ) ^ 2 / (k : ℝ)) * (2 * ((k : ℝ) / (r : ℝ)) / 4) :=
            mul_le_mul ha2.2 (by linarith) (by linarith) (by positivity)
        _ = 8 / (r : ℝ) := by field_simp [hk_pos.ne', hr_pos.ne']; ring
        _ ≤ 1 := (div_le_one hr_pos).mpr hr_ge8
    have hpart2 : |(Matrix.trace (B_R ^ 2) - (k : ℝ) / (r : ℝ)) / 4| ≤ 1 + C₁ * H := by
      have hsq := trace_centeredAdjMat_sq_approx (by dsimp [k] at hk_ge_8L; omega) F (by linarith) hr_le_k1 hdeg_le
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hDr : D_def / (r : ℝ) ^ 2 ≤ C₁ * H := by
        calc D_def / (r : ℝ) ^ 2 ≤ (C₁ * H * (r : ℝ)) / (r : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hD_def (sq_nonneg _)
          _ = C₁ * H / (r : ℝ) := by field_simp [hr_pos.ne']
          _ ≤ C₁ * H := div_le_self (by positivity) (by linarith)
      dsimp [B_R, k] at hsq ⊢
      linarith
    have hpart3 : |invGammaCoeff (2 * m) 2 * (∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2) / 2| ≤
        Δ₀ * H_row := by
      have hsum_nn : 0 ≤ ∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [(ha_bd 2 (by omega)).1]) hsum_nn) (by norm_num))]
      have hrow_inf : ∀ a : Fin (2 * m), |∑ b : Fin (2 * m), B_R a b| ≤ Δ₀ := fun a => by
        rw [centeredAdjMat_rowSum_eq F hr_pos.ne' hk_pos.ne' a, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg hk1_nn (mul_pos hk_pos hr_pos).le),
          abs_of_nonneg (sub_nonneg.mpr (hdeg_le a))]
        have hfrac : (((2 * m : ℕ) : ℝ) - 1) / (((2 * m : ℕ) : ℝ) * (r : ℝ)) ≤ 1 := by
          rw [div_le_one (mul_pos (by dsimp [k] at hk_pos; exact hk_pos) hr_pos)]
          nlinarith [show (1 : ℝ) ≤ (r : ℝ) by linarith]
        calc _ ≤ 1 * Δ₀ := mul_le_mul hfrac (hdeg_ge a) (sub_nonneg.mpr (hdeg_le a)) zero_le_one
          _ = Δ₀ := one_mul _
      have hsq_le : ∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2 ≤ Δ₀ * H_row := by
        dsimp [H_row]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hrow_inf a) (abs_nonneg _)
      have ha2_le2 := ha_le2 2 (by omega)
      nlinarith
    have htri := (abs_sub
      ((invGammaCoeff (2 * m) 2 - 1) * (Matrix.trace (B_R ^ 2) / 4) +
        (Matrix.trace (B_R ^ 2) - (k : ℝ) / (r : ℝ)) / 4)
      (invGammaCoeff (2 * m) 2 * (∑ a : Fin (2 * m), (∑ b : Fin (2 * m), B_R a b) ^ 2) / 2)).trans
      (add_le_add (abs_add_le
        ((invGammaCoeff (2 * m) 2 - 1) * (Matrix.trace (B_R ^ 2) / 4))
        ((Matrix.trace (B_R ^ 2) - (k : ℝ) / (r : ℝ)) / 4)) le_rfl)
    linarith
  -- Order i = 3: ‖c 3 - (-(1/6) tr B^3)‖ ≤ 5 + 2 * C₃ * (H_row + k / r^2) + L * B_comp * (H_row + k / r^2)!
  have hc3_bd : ‖c 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ))‖ ≤
      5 + 2 * C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2) + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    rw [hc_split 3 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)]
    have hrew : (invGammaCoeff (2 * m) 3 : ℂ) * tildeL B 3 +
        (∑ χ ∈ Finset.Icc 2 3, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ 3, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)) -
        (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ)) =
        (((invGammaCoeff (2 * m) 3 - 1) * (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3)) : ℝ) : ℂ) +
        (invGammaCoeff (2 * m) 3 : ℂ) * (tildeL B 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ))) +
        (∑ χ ∈ Finset.Icc 2 3, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ 3, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q)) := by
      push_cast; ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (hdisc_bd 3 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)))
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_nonneg (by linarith [(ha_bd 3 (by omega)).1])]
      have htr3_le : |Matrix.trace (B_R ^ 3)| ≤ 2 * ((k : ℝ) / (r : ℝ)) := by
        have h1 := (abs_trace_pow_le_real_symm B_R hB_sym hop1).1 3 (by norm_num)
        have h2 := trace_sq_le_row_entry B_R hB_sym (by positivity) hB_row hB_ent
        linarith [show ((2 * m : ℕ) : ℝ) * 2 * (1 / (r : ℝ)) = 2 * ((k : ℝ) / (r : ℝ)) by dsimp [k]; ring]
      have ha3 := (ha_bd 3 (by omega)).2
      calc (invGammaCoeff (2 * m) 3 - 1) * ((1 / 6 : ℝ) * |Matrix.trace (B_R ^ 3)|)
          ≤ (4 * (3 : ℝ) ^ 2 / (k : ℝ)) * ((1 / 6 : ℝ) * (2 * ((k : ℝ) / (r : ℝ)))) :=
            mul_le_mul ha3 (mul_le_mul_of_nonneg_left htr3_le (by norm_num)) (by positivity) (by positivity)
        _ = 12 / (r : ℝ) := by field_simp [hk_pos.ne', hr_pos.ne']; ring
        _ ≤ 5 := by rw [div_le_iff₀ hr_pos]; linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ha_bd 3 (by omega)).1])]
      have h3 := hC₃ B_R (by linarith) hB_sym hB_diag hop1 hB_row hB_ent
      have ha3 := ha_le2 3 (by omega)
      calc invGammaCoeff (2 * m) 3 * ‖tildeL B 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ))‖
          ≤ 2 * (C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := mul_le_mul ha3 h3 (norm_nonneg _) (by norm_num)
        _ = 2 * C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by ring
  -- Orders 4 ≤ i ≤ L: ‖c i‖ ≤ 2 * C_tl * (H_row + k / r^2 + tr B^4) + L * B_comp * (H_row + k / r^2)!
  have hc_hi_bd : ∀ i ∈ Finset.Icc 4 L,
      ‖c i‖ ≤ 2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) +
        (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    intro i hi
    have hi4 : 4 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiL : i ≤ L := (Finset.mem_Icc.mp hi).2
    rw [hc_split i (Finset.mem_Icc.mpr ⟨by omega, hiL⟩)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hdisc_bd i (Finset.mem_Icc.mpr ⟨by omega, hiL⟩)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ha_bd i hiL).1])]
    have htl := (hCtl i (Finset.mem_Icc.mpr ⟨by omega, hiL⟩) B_R (by linarith) hB_sym hB_diag hop1 hB_row hB_ent).2 hi4
    calc invGammaCoeff (2 * m) i * ‖tildeL B i‖
        ≤ 2 * (C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4))) :=
          mul_le_mul (ha_le2 i hiL) htl (norm_nonneg _) (by norm_num)
      _ = 2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) := by ring
  -- Combine Stirling base + lambda_r_asymp + Cauchy truncation + orders 1..L!
  have hstirl := stirling_pm_base (m := m) (r := r) (by omega) (by omega)
  have hlam := lambda_r_asymp hr_ge2
  have hre_trunc : |(logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re| ≤ 1 := by
    have h1 : (logWB 1 - ∑ i ∈ Finset.range (L + 1), c i).re =
        (logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re := by simp [Complex.re_sum]
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN4 : ((N : ℝ)⁻¹) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hN_ge1)
    rw [← h1]
    exact ((Complex.abs_re_le_norm _).trans htrunc_bd).trans hN4
  have hsum_split : ∑ i ∈ Finset.range (L + 1), (c i).re =
      (c 1).re + (c 2).re + (c 3).re + ∑ i ∈ Finset.Icc 4 L, (c i).re := by
    have hrange : Finset.range (L + 1) = {0, 1, 2, 3} ∪ Finset.Icc 4 L := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1, 2, 3} : Finset ℕ) (Finset.Icc 4 L) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [Finset.mem_Icc] at hx2; omega
    rw [hrange, Finset.sum_union hdisj]
    have h0123 : ∑ i ∈ ({0, 1, 2, 3} : Finset ℕ), (c i).re = (c 0).re + (c 1).re + (c 2).re + (c 3).re := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [h0123, hc0, Complex.zero_re, zero_add]
  -- Assemble the full difference cleanly!
  have hdiff_id : Real.log (graphPmCount F : ℝ) -
      ((k : ℝ) * (gRate r - gRate (r - 1)) - (1 / 6 : ℝ) * Matrix.trace (B_R ^ 3)) =
      (Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
      (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
      ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re) +
      (c 1).re +
      ((c 2).re - (k : ℝ) / (4 * (r : ℝ))) +
      ((c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))) +
      ∑ i ∈ Finset.Icc 4 L, (c i).re := by
    rw [hlog_pm, hsum_split]
    have hk2m : (k : ℝ) = 2 * (m : ℝ) := by dsimp [k]; push_cast; ring
    rw [hk2m]; ring
  have hk_lam : |(k : ℝ) * ((gRate r - gRate (r - 1)) -
      ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ))))| ≤ 2 * ((k : ℝ) / (r : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos hk_pos]
    calc (k : ℝ) * |(gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))|
        ≤ (k : ℝ) * (2 / (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlam hk_pos.le
      _ = 2 * ((k : ℝ) / (r : ℝ) ^ 2) := by ring
  have hre1 : |(c 1).re| ≤ 2 * H_row := (Complex.abs_re_le_norm _).trans hc1_bd
  have hre2 : |(c 2).re - (k : ℝ) / (4 * (r : ℝ))| ≤
      10 + Δ₀ * H_row + C₁ * H + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    have h1 : (c 2 - (((k : ℝ) / (4 * (r : ℝ)) : ℝ) : ℂ)).re = (c 2).re - (k : ℝ) / (4 * (r : ℝ)) := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [← h1]; exact (Complex.abs_re_le_norm _).trans hc2_bd
  have hre3 : |(c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))| ≤
      5 + 2 * C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2) + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2) := by
    have h1 : (c 3 - (-(1 / 6 : ℂ) * ((Matrix.trace (B_R ^ 3) : ℝ) : ℂ))).re =
        (c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3)) := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    rw [← h1]; exact (Complex.abs_re_le_norm _).trans hc3_bd
  have hre_hi : |∑ i ∈ Finset.Icc 4 L, (c i).re| ≤
      (L : ℝ) * (2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) +
        (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.Icc 4 L, |(c i).re|
        ≤ ∑ _i ∈ Finset.Icc 4 L, (2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) +
            (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun i hi => (Complex.abs_re_le_norm _).trans (hc_hi_bd i hi)
      _ = ((Finset.Icc 4 L).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * _ := by
          have hcard : ((Finset.Icc 4 L).card : ℝ) ≤ (L : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - 4 ≤ L)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- Final triangle inequality!
  change |Real.log (graphPmCount F : ℝ) -
      ((k : ℝ) * (gRate r - gRate (r - 1)) - (1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))| ≤
    C_err * (1 + H + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4))
  rw [hdiff_id]
  have htri_all : |Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1) -
      (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
      ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re) +
      (c 1).re +
      ((c 2).re - (k : ℝ) / (4 * (r : ℝ))) +
      ((c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))) +
      ∑ i ∈ Finset.Icc 4 L, (c i).re| ≤
      |Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)| +
      |(k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ))))| +
      |(logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re| +
      |(c 1).re| +
      |(c 2).re - (k : ℝ) / (4 * (r : ℝ))| +
      |(c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))| +
      |∑ i ∈ Finset.Icc 4 L, (c i).re| := by
    have h1 := abs_add_le
      ((Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
        (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
        ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re) +
        (c 1).re +
        ((c 2).re - (k : ℝ) / (4 * (r : ℝ))) +
        ((c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))))
      (∑ i ∈ Finset.Icc 4 L, (c i).re)
    have h2 := abs_add_le
      ((Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
        (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
        ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re) +
        (c 1).re +
        ((c 2).re - (k : ℝ) / (4 * (r : ℝ))))
      ((c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3)))
    have h3 := abs_add_le
      ((Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
        (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
        ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re) +
        (c 1).re)
      ((c 2).re - (k : ℝ) / (4 * (r : ℝ)))
    have h4 := abs_add_le
      ((Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
        (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))) +
        ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re))
      ((c 1).re)
    have h5 := abs_add_le
      ((Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)) -
        (k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))))
      ((logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re)
    have h6 := abs_sub
      (Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1))
      ((k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))))
    linarith
  have hL_ge4_R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
  have hBcomp_nn : 0 ≤ B_comp := by positivity
  have hkr2_nn : 0 ≤ (k : ℝ) / (r : ℝ) ^ 2 := by positivity
  -- Bound each coefficient against C_err * (1 + H + k/r^2 + tr(B^4))!
  refine htri_all.trans ?_
  have hstep1 :
      |Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (r : ℝ) - 1)| +
      |(k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ))))| +
      |(logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re| +
      |(c 1).re| +
      |(c 2).re - (k : ℝ) / (4 * (r : ℝ))| +
      |(c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))| +
      |∑ i ∈ Finset.Icc 4 L, (c i).re| ≤
      24 + (3 * C₁ + Δ₀ * C₁ + 2 * C₃ * C₁ + 2 * (L : ℝ) * C_tl * C₁ +
        ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * C₁) * H +
      (2 + 2 * C₃ + 2 * (L : ℝ) * C_tl + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp) * ((k : ℝ) / (r : ℝ) ^ 2) +
      (2 * (L : ℝ) * C_tl) * Matrix.trace (B_R ^ 4) := by
    have hH1 : Δ₀ * H_row ≤ Δ₀ * C₁ * H := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH_row_le hΔ₀.le
    have hH2 : 2 * C₃ * H_row ≤ 2 * C₃ * C₁ * H := by
      rw [mul_assoc (2 * C₃)]; exact mul_le_mul_of_nonneg_left hH_row_le (by positivity)
    have hH3 : 2 * (L : ℝ) * C_tl * H_row ≤ 2 * (L : ℝ) * C_tl * C₁ * H := by
      rw [mul_assoc (2 * (L : ℝ) * C_tl)]; exact mul_le_mul_of_nonneg_left hH_row_le (by positivity)
    have hH4 : ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * H_row ≤
        ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * C₁ * H := by
      rw [mul_assoc (((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp)]
      exact mul_le_mul_of_nonneg_left hH_row_le (by positivity)
    have hsum_terms :
        |Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
          (m : ℝ) * (Real.log (r : ℝ) - 1)| +
        |(k : ℝ) * ((gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ))))| +
        |(logWB 1).re - ∑ i ∈ Finset.range (L + 1), (c i).re| +
        |(c 1).re| +
        |(c 2).re - (k : ℝ) / (4 * (r : ℝ))| +
        |(c 3).re - (-(1 / 6 : ℝ) * Matrix.trace (B_R ^ 3))| +
        |∑ i ∈ Finset.Icc 4 L, (c i).re| ≤
        8 + 2 * ((k : ℝ) / (r : ℝ) ^ 2) + 1 + 2 * H_row +
        (10 + Δ₀ * H_row + C₁ * H + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) +
        (5 + 2 * C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2) + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) +
        (L : ℝ) * (2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) +
          (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hstirl hk_lam) hre_trunc) hre1) hre2) hre3) hre_hi
    have halg :
        8 + 2 * ((k : ℝ) / (r : ℝ) ^ 2) + 1 + 2 * H_row +
        (10 + Δ₀ * H_row + C₁ * H + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) +
        (5 + 2 * C₃ * (H_row + (k : ℝ) / (r : ℝ) ^ 2) + (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) +
        (L : ℝ) * (2 * C_tl * (H_row + (k : ℝ) / (r : ℝ) ^ 2 + Matrix.trace (B_R ^ 4)) +
          (L : ℝ) * B_comp * (H_row + (k : ℝ) / (r : ℝ) ^ 2)) =
        24 + (2 * H_row + C₁ * H + Δ₀ * H_row + 2 * C₃ * H_row + 2 * (L : ℝ) * C_tl * H_row +
          ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * H_row) +
        (2 + 2 * C₃ + 2 * (L : ℝ) * C_tl + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp) * ((k : ℝ) / (r : ℝ) ^ 2) +
        (2 * (L : ℝ) * C_tl) * Matrix.trace (B_R ^ 4) := by ring
    have hH_comb :
        2 * H_row + C₁ * H + Δ₀ * H_row + 2 * C₃ * H_row + 2 * (L : ℝ) * C_tl * H_row +
          ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * H_row ≤
        (3 * C₁ + Δ₀ * C₁ + 2 * C₃ * C₁ + 2 * (L : ℝ) * C_tl * C₁ +
          ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * C₁) * H := by
      linarith only [hH_row_le, hH1, hH2, hH3, hH4]
    linarith only [hsum_terms, halg, hH_comb]
  refine hstep1.trans ?_
  have hL2_ge : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge4_R]
  have hB1 : 0 ≤ (L : ℝ) * B_comp := by positivity
  have hB2 : 0 ≤ (L : ℝ) ^ 2 * B_comp := by positivity
  have hT1 : 0 ≤ (L : ℝ) * C_tl := by positivity
  have hC1_nn : 0 ≤ C₁ := hC₁.le
  have hC3_nn : 0 ≤ C₃ := hC₃_pos.le
  have hD_nn0 : 0 ≤ Δ₀ := hΔ₀.le
  have hLB_le : ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp ≤ 3 * ((L : ℝ) ^ 2 * B_comp) := by
    nlinarith only [hL2_ge, hBcomp_nn]
  have hLBC_le : ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * C₁ ≤ 3 * ((L : ℝ) ^ 2 * B_comp * C₁) := by
    have := mul_le_mul_of_nonneg_right hLB_le hC1_nn
    linarith only [this]
  have hc1_le : (24 : ℝ) ≤ C_err := by
    have : 0 ≤ 20 * C₁ + 20 * Δ₀ * C₁ + 20 * C₃ * (C₁ + 1) +
        (L : ℝ) * (20 * C_tl * (C₁ + 1) + 20 * (L : ℝ) * B_comp * (C₁ + 1)) := by positivity
    dsimp [C_err]; linarith only [this]
  have hcH_le : 3 * C₁ + Δ₀ * C₁ + 2 * C₃ * C₁ + 2 * (L : ℝ) * C_tl * C₁ +
      ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp * C₁ ≤ C_err := by
    have hexp : C_err = 100 + 20 * C₁ + 20 * (Δ₀ * C₁) + 20 * (C₃ * C₁) + 20 * C₃ +
        20 * ((L : ℝ) * C_tl * C₁) + 20 * ((L : ℝ) * C_tl) +
        20 * ((L : ℝ) ^ 2 * B_comp * C₁) + 20 * ((L : ℝ) ^ 2 * B_comp) := by dsimp [C_err]; ring
    have h0 : 0 ≤ Δ₀ * C₁ := mul_nonneg hD_nn0 hC1_nn
    have h1 : 0 ≤ C₃ * C₁ := mul_nonneg hC3_nn hC1_nn
    have h2 : 0 ≤ (L : ℝ) * C_tl * C₁ := mul_nonneg hT1 hC1_nn
    have h3 : 0 ≤ (L : ℝ) ^ 2 * B_comp * C₁ := mul_nonneg hB2 hC1_nn
    linarith only [hexp, hLBC_le, hC1_nn, hC3_nn, hT1, hB2, h0, h1, h2, h3]
  have hckr_le : 2 + 2 * C₃ + 2 * (L : ℝ) * C_tl + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * B_comp ≤ C_err := by
    have hexp : C_err = 100 + 20 * C₁ + 20 * (Δ₀ * C₁) + 20 * (C₃ * C₁) + 20 * C₃ +
        20 * ((L : ℝ) * C_tl * C₁) + 20 * ((L : ℝ) * C_tl) +
        20 * ((L : ℝ) ^ 2 * B_comp * C₁) + 20 * ((L : ℝ) ^ 2 * B_comp) := by dsimp [C_err]; ring
    have h0 : 0 ≤ Δ₀ * C₁ := mul_nonneg hD_nn0 hC1_nn
    have h1 : 0 ≤ C₃ * C₁ := mul_nonneg hC3_nn hC1_nn
    have h2 : 0 ≤ (L : ℝ) * C_tl * C₁ := mul_nonneg hT1 hC1_nn
    have h3 : 0 ≤ (L : ℝ) ^ 2 * B_comp * C₁ := mul_nonneg hB2 hC1_nn
    linarith only [hexp, hLB_le, hC1_nn, hC3_nn, hT1, hB2, h0, h1, h2, h3]
  have hctr_le : 2 * (L : ℝ) * C_tl ≤ C_err := by
    have hexp : C_err = 100 + 20 * C₁ + 20 * (Δ₀ * C₁) + 20 * (C₃ * C₁) + 20 * C₃ +
        20 * ((L : ℝ) * C_tl * C₁) + 20 * ((L : ℝ) * C_tl) +
        20 * ((L : ℝ) ^ 2 * B_comp * C₁) + 20 * ((L : ℝ) ^ 2 * B_comp) := by dsimp [C_err]; ring
    have h0 : 0 ≤ Δ₀ * C₁ := mul_nonneg hD_nn0 hC1_nn
    have h1 : 0 ≤ C₃ * C₁ := mul_nonneg hC3_nn hC1_nn
    have h2 : 0 ≤ (L : ℝ) * C_tl * C₁ := mul_nonneg hT1 hC1_nn
    have h3 : 0 ≤ (L : ℝ) ^ 2 * B_comp * C₁ := mul_nonneg hB2 hC1_nn
    linarith only [hexp, hC1_nn, hC3_nn, hT1, hB2, h0, h1, h2, h3]
  have hfin1 := mul_le_mul_of_nonneg_right hcH_le hH_nn
  have hfin2 := mul_le_mul_of_nonneg_right hckr_le hkr2_nn
  have hfin3 := mul_le_mul_of_nonneg_right hctr_le htr4_nn
  linarith only [hc1_le, hfin1, hfin2, hfin3]

/-- **Proposition 3.4 — Exact `r`-Regular Direct Trace Expansion (`prop:direct-trace-pm`, `eq:direct-trace-reg`)**:
    When `F` is exact `r`-regular (`∀ v, F.degree v = r`), applying `prop_3_4_direct_trace_nonreg`
    with `H = 0`, `Δ₀ = 1`, `C₁ = 1` eliminates the `H` term completely:
    `0 < graphPmCount F` and
    `|log(graphPmCount F) - (k * λ_r - (1/6) * tr(B^3))| ≤ C_err * (1 + k / r^2 + tr(B^4))`. -/
theorem prop_3_4_direct_trace_reg
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / 2) :
    ∃ (N₀ : ℕ) (C_err : ℝ), 0 < C_err ∧
      ∀ (N m r : ℕ) (F : SimpleGraph (Fin (2 * m))) [DecidableRel F.Adj],
        N₀ ≤ N →
        (N : ℝ) / 2 ≤ ((2 * m : ℕ) : ℝ) → ((2 * m : ℕ) : ℝ) ≤ 2 * (N : ℝ) →
        (N : ℝ) ^ κ ≤ (r : ℝ) → (r : ℝ) ≤ Real.sqrt (N : ℝ) →
        (∀ v : Fin (2 * m), F.degree v = r) →
        matOpNorm (centeredAdjMat F (r : ℝ)) ≤ 2 * (r : ℝ) ^ (-(1 / 3 : ℝ)) →
        0 < graphPmCount F ∧
        |Real.log (graphPmCount F : ℝ) -
          (((2 * m : ℕ) : ℝ) * (gRate r - gRate (r - 1)) -
            (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat F (r : ℝ) ^ 3))| ≤
          C_err * (1 + ((2 * m : ℕ) : ℝ) / ((r : ℝ) ^ 2) +
            Matrix.trace (centeredAdjMat F (r : ℝ) ^ 4)) := by
  obtain ⟨N₀, C_err, hC_pos, hnonreg⟩ :=
    prop_3_4_direct_trace_nonreg hκ_pos hκ_le (Δ₀ := 1) (C₁ := 1) zero_lt_one zero_lt_one
  refine ⟨N₀, C_err, hC_pos, fun N m r F _ hN hk_lo hk_hi hr_lo hr_hi hreg hop => ?_⟩
  have hdeg_le : ∀ v : Fin (2 * m), (F.degree v : ℝ) ≤ (r : ℝ) := fun v => by rw [hreg v]
  have hdeg_ge : ∀ v : Fin (2 * m), (r : ℝ) - (F.degree v : ℝ) ≤ 1 := fun v => by rw [hreg v, sub_self]; norm_num
  have hD_def : ∑ v : Fin (2 * m), ((r : ℝ) - (F.degree v : ℝ)) ≤ 1 * 0 * (r : ℝ) := by
    simp [hreg]
  have h := hnonreg N m r 0 F hN hk_lo hk_hi hr_lo hr_hi le_rfl (Real.sqrt_nonneg _)
    hdeg_le hdeg_ge hD_def hop
  simpa using h

end StsE2E
