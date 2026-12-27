module

public import StsE2E.DenseRatioAndTriangles
public import StsE2E.LinearAlgebraAndReserveBijection

/-!
# Ambient-Graph Sinkhorn Scaling and Root-Free Comparison (`StsE2E.SinkhornScaling`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete Lean 4.37.0 formalization of Paper 18 v2 Appendix A.3 Part 1 (`lem:app-inv-sup`,
`prop:app-scaling`, `lem:app-root-free`):
- General `ℓ^∞` vector/matrix norms and `ℓ^∞ → ℓ^∞` vs `ℓ² → ℓ²` bounds.
- Elementary 12-line rank-1 spectral gap for symmetric perturbations of `uniformProj m`
  (`symm_rank_one_spectral_gap`), yielding:
  - Invertibility of `1 + K` with `‖(1 + K)⁻¹‖ ≤ 2` and `‖(1 + K)⁻¹‖_{∞→∞} ≤ 21 j`
    (`general_resolvent_bounds`).
- General ambient Sinkhorn Banach contraction (`general_sinkhorn_scaling`):
  - Convergence of the deterministic iteration `u^{(0)} = 0`, `u^{(t+1)} = Φ(u^{(t)})` to a unique
    fixed point `f = 1 + u ∈ [1/2, 2]^m` with `f ⊙ (K f) = 1`;
  - Global uniqueness among ALL positive multipliers via the elementary monotonicity identity
    `(exp x - exp y)(x - y) ≥ 0` (`sinkhorn_positive_unique`);
  - Quantitative `ℓ^∞`, `ℓ²`, `ℓ¹`, and spectral bounds (`‖u‖_∞`, `‖u‖`, `‖u + a‖`, `‖u + a‖_1`,
    `‖W - uniformProj m‖`).
- Ambient graph `G_x = A_{-x} + P_x`, `K_x = G_x / h`, `a_x = K_x 1 - 1`, and instantiation to:
  - **Lemma A.12 (`lemma_A12_inv_sup`)**;
  - **Proposition A.13 (`prop_A13_scaling`)**;
  - **Lemma A.14 (`lemma_A14_root_free`)** (root-free scaling `f^0 = 1 + u^0`, comparison
    `‖u - u^0_{-x}‖_∞ ≤ C j / h`, and all three root-averaged moments).
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

/-! ### Part 1: Finite-Dimensional `ℓ^∞`, `ℓ¹`, `ℓ²`, and `ℓ^∞ → ℓ^∞` Matrix Norms -/

/-- `ℓ^∞` norm of a vector on `Fin m` (`0` when `m = 0`). -/
def vecInfNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i => |v i|)
  else 0

/-- `ℓ¹` norm of a vector on `Fin m`. -/
def vecL1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

/-- `ℓ²` norm of a vector on `Fin m`. -/
noncomputable def vecL2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, v i ^ 2)

/-- Induced `ℓ^∞ → ℓ^∞` operator norm `max_i ∑_j |M_{ij}|` of a real `m × m` matrix. -/
def matInfNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i => ∑ j : Fin m, |M i j|)
  else 0

/-- Row-sum excess `a_i = (K 1)_i - 1`. -/
def rowExcess {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin m, K i j) - 1

lemma vecInfNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecInfNorm v := by
  unfold vecInfNorm; split_ifs with h
  · exact le_trans (abs_nonneg (v ⟨0, h⟩))
      (Finset.le_sup' (fun i : Fin m => |v i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma abs_le_vecInfNorm {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ vecInfNorm v := by
  have hm : 0 < m := Fin.pos i
  unfold vecInfNorm; rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact Finset.le_sup' (fun j : Fin m => |v j|) (Finset.mem_univ i)

lemma vecInfNorm_le {m : ℕ} {v : Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin m, |v i| ≤ B) : vecInfNorm v ≤ B := by
  unfold vecInfNorm; split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ => hv i
  · exact hB

lemma vecInfNorm_eq_norm {m : ℕ} (v : Fin m → ℝ) : vecInfNorm v = ‖v‖ := by
  apply le_antisymm
  · refine vecInfNorm_le (norm_nonneg v) fun i => ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  · rw [pi_norm_le_iff_of_nonneg (vecInfNorm_nonneg v)]
    intro i; simpa [Real.norm_eq_abs] using abs_le_vecInfNorm v i

lemma vecInfNorm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v :=
  vecInfNorm_le (add_nonneg (vecInfNorm_nonneg u) (vecInfNorm_nonneg v)) fun i =>
    (abs_add_le (u i) (v i)).trans (add_le_add (abs_le_vecInfNorm u i) (abs_le_vecInfNorm v i))

lemma vecL2Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecL2Norm v :=
  Real.sqrt_nonneg _

lemma vecL2Norm_sq {m : ℕ} (v : Fin m → ℝ) : vecL2Norm v ^ 2 = ∑ i : Fin m, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma vecL2Norm_eq_euclid {m : ℕ} (v : Fin m → ℝ) :
    vecL2Norm v = ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ := by
  rw [vecL2Norm, EuclideanSpace.norm_eq]
  congr 1; apply Finset.sum_congr rfl; intro i _
  change v i ^ 2 = |v i| ^ 2; exact (sq_abs _).symm

lemma vecL2Norm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm_eq_euclid, vecL2Norm_eq_euclid, vecL2Norm_eq_euclid]
  exact norm_add_le _ _

lemma vecL2Norm_mulVec_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    vecL2Norm (M.mulVec v) ≤ matOpNorm M * vecL2Norm v := by
  rw [vecL2Norm_eq_euclid, vecL2Norm_eq_euclid, matOpNorm_eq_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
    ((WithLp.equiv 2 (Fin m → ℝ)).symm v)

private lemma symm_schur_matOpNorm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hsym : Mᵀ = M) (hrow : ∀ i : Fin m, ∑ j : Fin m, |M i j| ≤ R) :
    matOpNorm M ≤ R := by
  rw [matOpNorm_eq_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun w => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ ^ 2 ≤ (R * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt : ∀ i : Fin m, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w i‖ ^ 2 ≤
        R * ∑ j : Fin m, |M i j| * ‖w j‖ ^ 2 := fun i => by
      have h1 : |∑ j : Fin m, M i j * w j| ≤ ∑ j : Fin m, Real.sqrt |M i j| * (Real.sqrt |M i j| * |w j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j => Real.sqrt |M i j|) (fun j => Real.sqrt |M i j| * |w j|)
      have hL : (∑ j : Fin m, Real.sqrt |M i j| ^ 2) = ∑ j : Fin m, |M i j| :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
      have hR' : (∑ j : Fin m, (Real.sqrt |M i j| * |w j|) ^ 2) = ∑ j : Fin m, |M i j| * ‖w j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs]
      rw [hL, hR'] at hcs
      have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w i‖ ^ 2 = |∑ j : Fin m, M i j * w j| ^ 2 := by
        change |(∑ j : Fin m, M i j * w j)| ^ 2 = _; rfl
      rw [hnorm]
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hcs.trans ?_)
      exact mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    calc ∑ i : Fin m, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w i‖ ^ 2
        ≤ ∑ i : Fin m, R * ∑ j : Fin m, |M i j| * ‖w j‖ ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = R * ∑ j : Fin m, (∑ i : Fin m, |M j i|) * ‖w j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          have hs : M i j = M j i := congrFun (congrFun hsym j) i
          rw [hs]
      _ ≤ R * ∑ j : Fin m, R * ‖w j‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)) hR
      _ = R ^ 2 * ∑ j : Fin m, ‖w j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M w), mul_nonneg hR (norm_nonneg w)]

private lemma kDegConst_pos_local : 0 < kDegConst := by
  unfold kDegConst bernsteinConst; positivity

lemma vecL1Norm_le_sqrt_mul_vecL2Norm {m : ℕ} (v : Fin m → ℝ) :
    vecL1Norm v ≤ Real.sqrt (m : ℝ) * vecL2Norm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have hnn : 0 ≤ vecL1Norm v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : vecL1Norm v ^ 2 ≤ (Real.sqrt (m : ℝ) * vecL2Norm v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), vecL2Norm_sq]
    exact hcs
  nlinarith [sq_nonneg (vecL1Norm v - Real.sqrt (m : ℝ) * vecL2Norm v),
    mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (vecL2Norm_nonneg v)]

lemma vecL2Norm_le_sqrt_mul_vecInfNorm {m : ℕ} (v : Fin m → ℝ) :
    vecL2Norm v ≤ Real.sqrt (m : ℝ) * vecInfNorm v := by
  have hsq : ∑ i : Fin m, v i ^ 2 ≤ (m : ℝ) * vecInfNorm v ^ 2 := by
    calc ∑ i : Fin m, v i ^ 2
        ≤ ∑ _i : Fin m, vecInfNorm v ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_vecInfNorm v i) 2
      _ = (m : ℝ) * vecInfNorm v ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc vecL2Norm v = Real.sqrt (∑ i : Fin m, v i ^ 2) := rfl
    _ ≤ Real.sqrt ((m : ℝ) * vecInfNorm v ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (m : ℝ) * Real.sqrt (vecInfNorm v ^ 2) := Real.sqrt_mul (Nat.cast_nonneg m) _
    _ = Real.sqrt (m : ℝ) * vecInfNorm v := by rw [Real.sqrt_sq (vecInfNorm_nonneg v)]

lemma matInfNorm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ matInfNorm M := by
  unfold matInfNorm; split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.le_sup' (fun i : Fin m => ∑ j : Fin m, |M i j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma row_abs_sum_le_matInfNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    ∑ j : Fin m, |M i j| ≤ matInfNorm M := by
  have hm : 0 < m := Fin.pos i
  unfold matInfNorm; rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact Finset.le_sup' (fun k : Fin m => ∑ j : Fin m, |M k j|) (Finset.mem_univ i)

lemma matInfNorm_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i : Fin m, ∑ j : Fin m, |M i j| ≤ B) : matInfNorm M ≤ B := by
  unfold matInfNorm; split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ => hM i
  · exact hB

lemma vecInfNorm_mulVec_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    vecInfNorm (M.mulVec v) ≤ matInfNorm M * vecInfNorm v := by
  refine vecInfNorm_le (mul_nonneg (matInfNorm_nonneg M) (vecInfNorm_nonneg v)) fun i => ?_
  calc |(M.mulVec v) i| = |∑ j : Fin m, M i j * v j| := rfl
    _ ≤ ∑ j : Fin m, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |M i j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin m, |M i j| * vecInfNorm v := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (abs_le_vecInfNorm v j) (abs_nonneg _)
    _ = (∑ j : Fin m, |M i j|) * vecInfNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm M * vecInfNorm v :=
        mul_le_mul_of_nonneg_right (row_abs_sum_le_matInfNorm M i) (vecInfNorm_nonneg v)

lemma matInfNorm_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  refine matInfNorm_le (add_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B)) fun i => ?_
  calc ∑ j : Fin m, |(A + B) i j|
      ≤ ∑ j : Fin m, (|A i j| + |B i j|) := Finset.sum_le_sum fun j _ => abs_add_le _ _
    _ = (∑ j : Fin m, |A i j|) + (∑ j : Fin m, |B i j|) := Finset.sum_add_distrib
    _ ≤ matInfNorm A + matInfNorm B :=
        add_le_add (row_abs_sum_le_matInfNorm A i) (row_abs_sum_le_matInfNorm B i)

lemma matInfNorm_sub_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matInfNorm (A - B) ≤ matInfNorm A + matInfNorm B := by
  refine matInfNorm_le (add_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B)) fun i => ?_
  calc ∑ j : Fin m, |(A - B) i j|
      ≤ ∑ j : Fin m, (|A i j| + |B i j|) := Finset.sum_le_sum fun j _ => abs_sub _ _
    _ = (∑ j : Fin m, |A i j|) + (∑ j : Fin m, |B i j|) := Finset.sum_add_distrib
    _ ≤ matInfNorm A + matInfNorm B :=
        add_le_add (row_abs_sum_le_matInfNorm A i) (row_abs_sum_le_matInfNorm B i)

lemma matInfNorm_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    matInfNorm (c • A) = |c| * matInfNorm A := by
  apply le_antisymm
  · refine matInfNorm_le (mul_nonneg (abs_nonneg c) (matInfNorm_nonneg A)) fun i => ?_
    simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row_abs_sum_le_matInfNorm A i) (abs_nonneg c)
  · by_cases hm : 0 < m
    · have hle : ∀ i : Fin m, |c| * (∑ j : Fin m, |A i j|) ≤ matInfNorm (c • A) := fun i => by
        have := row_abs_sum_le_matInfNorm (c • A) i
        simpa only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum] using this
      simp only [matInfNorm, dite_eq_left_of_eq_true (eq_true hm)] at hle ⊢
      by_cases hc : c = 0
      · subst hc; simp
      · have hc_pos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hc_pos]
        exact Finset.sup'_le _ _ fun i _ => (le_div_iff₀' hc_pos).mpr (hle i)
    · simp only [matInfNorm, dite_eq_right_of_eq_false (eq_false hm)]; simp

lemma matInfNorm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  refine matInfNorm_le (mul_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B)) fun i => ?_
  calc ∑ j : Fin m, |(A * B) i j|
      = ∑ j : Fin m, |∑ k : Fin m, A i k * B k j| := rfl
    _ ≤ ∑ j : Fin m, ∑ k : Fin m, |A i k| * |B k j| := Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul])
    _ = ∑ k : Fin m, |A i k| * ∑ j : Fin m, |B k j| := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin m, |A i k| * matInfNorm B := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (row_abs_sum_le_matInfNorm B k) (abs_nonneg _)
    _ = (∑ k : Fin m, |A i k|) * matInfNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm A * matInfNorm B :=
        mul_le_mul_of_nonneg_right (row_abs_sum_le_matInfNorm A i) (matInfNorm_nonneg B)

lemma matInfNorm_one_le {m : ℕ} : matInfNorm (1 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 := by
  refine matInfNorm_le (by norm_num) fun i => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

lemma matInfNorm_pow_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) :
    matInfNorm (A ^ r) ≤ matInfNorm A ^ r := by
  induction r with
  | zero => simpa using matInfNorm_one_le (m := m)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matInfNorm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (matInfNorm_nonneg A))

/-- `‖M‖_{∞→∞} ≤ √m * ‖M‖_2` for any real `m × m` matrix. -/
lemma matInfNorm_le_sqrt_mul_matOpNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matInfNorm M ≤ Real.sqrt (m : ℝ) * matOpNorm M := by
  refine matInfNorm_le (mul_nonneg (Real.sqrt_nonneg _) (matOpNorm_nonneg M)) fun i => ?_
  -- Let `s_j = sign(M_{ij}) ∈ {-1, 1}`, so `‖s‖_2 = √m` and `(M s)_i = ∑_j |M_{ij}| ≤ ‖M s‖_2 ≤ ‖M‖_2 √m`!
  let s : Fin m → ℝ := fun j => if 0 ≤ M i j then 1 else -1
  have hs_norm : vecL2Norm s = Real.sqrt (m : ℝ) := by
    unfold vecL2Norm; congr 1
    have h1 : ∀ j : Fin m, s j ^ 2 = 1 := fun j => by dsimp only [s]; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrow_eq : (M.mulVec s) i = ∑ j : Fin m, |M i j| := by
    change ∑ j : Fin m, M i j * s j = ∑ j : Fin m, |M i j|
    apply Finset.sum_congr rfl; intro j _
    dsimp only [s]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hle_l2 : |(M.mulVec s) i| ≤ vecL2Norm (M.mulVec s) := by
    unfold vecL2Norm
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc ∑ j : Fin m, |M i j| = |(M.mulVec s) i| := by
        rw [hrow_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    _ ≤ vecL2Norm (M.mulVec s) := hle_l2
    _ ≤ matOpNorm M * vecL2Norm s := vecL2Norm_mulVec_le M s
    _ = Real.sqrt (m : ℝ) * matOpNorm M := by rw [hs_norm]; ring

/-! ### Part 2: Elementary Rank-1 Spectral Gap & General Resolvent Bounds (Lemma A.12) -/

/-- **Elementary Rank-1 Spectral Gap:**
    For any real symmetric `m × m` matrix `K` (`m ≥ 1`) with `‖K - uniformProj m‖ ≤ ε ≤ 1/4`,
    `K` has a unique top eigenvalue `λ₁ ∈ [1 - ε, 1 + ε]` and every other eigenvalue satisfies
    `|λ_i| ≤ ε`! (12-line inner-product proof, zero external Weyl machinery!) -/
theorem symm_rank_one_spectral_gap {m : ℕ} (hm : 1 ≤ m) {K : Matrix (Fin m) (Fin m) ℝ}
    (hK_sym : Kᵀ = K) {ε : ℝ} (_hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hE : matOpNorm (K - uniformProj m) ≤ ε) :
    have hHerm : K.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hK_sym
    ∃ i₁ : Fin m,
      1 - ε ≤ hHerm.eigenvalues i₁ ∧ hHerm.eigenvalues i₁ ≤ 1 + ε ∧
      ∀ i : Fin m, i ≠ i₁ → |hHerm.eigenvalues i| ≤ ε := by
  have hHerm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hK_sym
  set b := hHerm.eigenvectorBasis
  set lam := hHerm.eigenvalues
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let e0 : EuclideanSpace ℝ (Fin m) :=
    (WithLp.equiv 2 (Fin m → ℝ)).symm (fun _ => (Real.sqrt (m : ℝ))⁻¹)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ _a : Fin m, ‖e0 _a‖ ^ 2 = 1 := by
      have ht : ∀ a : Fin m, ‖e0 a‖ ^ 2 = (m : ℝ)⁻¹ := fun a => by
        change |(Real.sqrt (m : ℝ))⁻¹| ^ 2 = (m : ℝ)⁻¹
        rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)), inv_pow,
          Real.sq_sqrt (le_of_lt hm_pos)]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hm_pos)]
    rw [hsum, Real.sqrt_one]
  -- Exact action of `uniformProj m` on any `w : EuclideanSpace ℝ (Fin m)`:
  -- `⟨w, Π w⟩ = ⟨w, e0⟩^2`!
  have hPi_quad : ∀ w : EuclideanSpace ℝ (Fin m),
      @inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) (uniformProj m) w) =
      (@inner ℝ _ _ e0 w) ^ 2 := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ a : Fin m, (∑ c : Fin m, (1 / (m : ℝ)) * w c) * w a =
      (∑ a : Fin m, w a * (Real.sqrt (m : ℝ))⁻¹) ^ 2
    have hL : ∑ a : Fin m, (∑ c : Fin m, (1 / (m : ℝ)) * w c) * w a =
        (m : ℝ)⁻¹ * (∑ a : Fin m, w a) ^ 2 := by
      simp_rw [← Finset.mul_sum]; ring
    have hR : (∑ a : Fin m, w a * (Real.sqrt (m : ℝ))⁻¹) ^ 2 =
        (m : ℝ)⁻¹ * (∑ a : Fin m, w a) ^ 2 := by
      rw [← Finset.sum_mul, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
    rw [hL, hR]
  -- Exact spectral quadratic form `⟨w, K w⟩ = ∑ i, lam i * ⟨b i, w⟩^2`!
  have hK_quad : ∀ w : EuclideanSpace ℝ (Fin m),
      @inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) K w) =
      ∑ i : Fin m, lam i * (@inner ℝ _ _ (b i) w) ^ 2 := by
    intro w
    have hw := (b.sum_repr' w).symm
    have hK_b : ∀ i : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) K (b i) = lam i • b i := fun i => by
      ext a
      change (K.mulVec (fun x => b i x)) a = lam i * b i a
      exact congrFun (hHerm.mulVec_eigenvectorBasis i) a
    have hKw : Matrix.toEuclideanCLM (𝕜 := ℝ) K w = ∑ i : Fin m, (lam i * @inner ℝ _ _ (b i) w) • b i := by
      conv_lhs => rw [hw]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, hK_b i, smul_smul, mul_comm]
    rw [hKw, inner_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_smul_right, real_inner_comm w (b i)]; ring
  -- Also `|⟨w, (K - Π) w⟩| ≤ ε * ‖w‖^2` for every `w`!
  have hE_quad : ∀ w : EuclideanSpace ℝ (Fin m),
      |@inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) K w) - (@inner ℝ _ _ e0 w) ^ 2| ≤
      ε * ‖w‖ ^ 2 := by
    intro w
    have hsub : @inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) K w) - (@inner ℝ _ _ e0 w) ^ 2 =
        @inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) w) := by
      rw [← hPi_quad w, map_sub]
      exact (inner_sub_right _ _ _).symm
    rw [hsub]
    have hcs := abs_real_inner_le_norm w (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) w)
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) w‖ ≤
        matOpNorm (K - uniformProj m) * ‖w‖ := by
      rw [matOpNorm_eq_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ w
    calc |@inner ℝ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) w)|
        ≤ ‖w‖ * (matOpNorm (K - uniformProj m) * ‖w‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg w))
      _ = matOpNorm (K - uniformProj m) * ‖w‖ ^ 2 := by ring
      _ ≤ ε * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
  -- Step 1: Pick `i₁` maximizing `lam i`.
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ lam hne
  have hparseval : ∀ w : EuclideanSpace ℝ (Fin m), ∑ i : Fin m, (@inner ℝ _ _ (b i) w) ^ 2 = ‖w‖ ^ 2 := fun w => by
    have h := b.sum_sq_norm_inner_right w
    simpa [Real.norm_eq_abs, sq_abs] using h
  -- Lower bound `lam i₁ ≥ 1 - ε` from `e0`:
  have hlam1_ge : 1 - ε ≤ lam i₁ := by
    have h1 := hE_quad e0
    rw [he0_norm, one_pow, mul_one, real_inner_self_eq_norm_sq, he0_norm, one_pow, one_pow] at h1
    have h2 : 1 - ε ≤ @inner ℝ _ _ e0 (Matrix.toEuclideanCLM (𝕜 := ℝ) K e0) := by linarith [(abs_le.mp h1).1]
    have h3 : @inner ℝ _ _ e0 (Matrix.toEuclideanCLM (𝕜 := ℝ) K e0) ≤ lam i₁ := by
      rw [hK_quad e0]
      calc ∑ i : Fin m, lam i * (@inner ℝ _ _ (b i) e0) ^ 2
          ≤ ∑ i : Fin m, lam i₁ * (@inner ℝ _ _ (b i) e0) ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hi₁_max i (Finset.mem_univ i)) (sq_nonneg _)
        _ = lam i₁ * ∑ i : Fin m, (@inner ℝ _ _ (b i) e0) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = lam i₁ := by rw [hparseval e0, he0_norm, one_pow, mul_one]
    linarith
  -- Upper bound `lam i₁ ≤ 1 + ε` from `b i₁`:
  have hlam1_le : lam i₁ ≤ 1 + ε := by
    have hbn : ‖b i₁‖ = 1 := b.orthonormal.1 i₁
    have h1 := hE_quad (b i₁)
    rw [hbn, one_pow, mul_one] at h1
    have hinner_K : @inner ℝ _ _ (b i₁) (Matrix.toEuclideanCLM (𝕜 := ℝ) K (b i₁)) = lam i₁ := by
      rw [hK_quad (b i₁), Finset.sum_eq_single i₁]
      · rw [real_inner_self_eq_norm_sq, hbn, one_pow, one_pow, mul_one]
      · intro j _ hji
        have h0 : @inner ℝ _ _ (b j) (b i₁) = 0 := b.orthonormal.2 hji
        rw [h0]; ring
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hcs : (@inner ℝ _ _ e0 (b i₁)) ^ 2 ≤ 1 := by
      have h := abs_real_inner_le_norm e0 (b i₁)
      rw [he0_norm, hbn, mul_one] at h
      rw [← sq_abs]; nlinarith [abs_nonneg (@inner ℝ _ _ e0 (b i₁))]
    rw [hinner_K] at h1
    linarith [(abs_le.mp h1).2]
  -- Step 2: For every `i ≠ i₁`, `|lam i| ≤ ε`!
  refine ⟨i₁, hlam1_ge, hlam1_le, fun i hi => ?_⟩
  have hbn : ‖b i‖ = 1 := b.orthonormal.1 i
  have hinner_K : @inner ℝ _ _ (b i) (Matrix.toEuclideanCLM (𝕜 := ℝ) K (b i)) = lam i := by
    rw [hK_quad (b i), Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, hbn, one_pow, one_pow, mul_one]
    · intro j _ hji; rw [b.orthonormal.2 hji]; ring
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hlow : -ε ≤ lam i := by
    have h1 := hE_quad (b i)
    rw [hbn, one_pow, mul_one, hinner_K] at h1
    nlinarith [(abs_le.mp h1).1, sq_nonneg (@inner ℝ _ _ e0 (b i))]
  have hhigh : lam i ≤ ε := by
    set c1 := @inner ℝ _ _ e0 (b i)
    set c2 := @inner ℝ _ _ e0 (b i₁)
    let u : EuclideanSpace ℝ (Fin m) := c1 • b i₁ - c2 • b i
    have hu_orth : @inner ℝ _ _ e0 u = 0 := by
      dsimp only [u]; rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have hu_norm : ‖u‖ ^ 2 = c1 ^ 2 + c2 ^ 2 := by
      have h1 : ∀ j : Fin m, @inner ℝ _ _ (b j) u =
          if j = i₁ then c1 else if j = i then -c2 else 0 := by
        intro j; dsimp only [u]; rw [inner_sub_right, inner_smul_right, inner_smul_right]
        by_cases hj1 : j = i₁
        · rw [hj1, ite_eq_left_of_eq_true _ _ (eq_true rfl), real_inner_self_eq_norm_sq,
            b.orthonormal.1 i₁, one_pow, mul_one, b.orthonormal.2 hi.symm, mul_zero, sub_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj1), b.orthonormal.2 hj1, mul_zero, zero_sub]
          by_cases hji : j = i
          · rw [hji, ite_eq_left_of_eq_true _ _ (eq_true rfl), real_inner_self_eq_norm_sq,
              hbn, one_pow, mul_one]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hji), b.orthonormal.2 hji, mul_zero, neg_zero]
      rw [← hparseval u]
      simp_rw [h1]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₁), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i,
          (if j = i₁ then c1 else if j = i then -c2 else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [hj1, hji]
      rw [hrest]; ring
    have hu_K : @inner ℝ _ _ u (Matrix.toEuclideanCLM (𝕜 := ℝ) K u) = lam i₁ * c1 ^ 2 + lam i * c2 ^ 2 := by
      have h1 : ∀ j : Fin m, @inner ℝ _ _ (b j) u =
          if j = i₁ then c1 else if j = i then -c2 else 0 := by
        intro j; dsimp only [u]; rw [inner_sub_right, inner_smul_right, inner_smul_right]
        by_cases hj1 : j = i₁
        · rw [hj1, ite_eq_left_of_eq_true _ _ (eq_true rfl), real_inner_self_eq_norm_sq,
            b.orthonormal.1 i₁, one_pow, mul_one, b.orthonormal.2 hi.symm, mul_zero, sub_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj1), b.orthonormal.2 hj1, mul_zero, zero_sub]
          by_cases hji : j = i
          · rw [hji, ite_eq_left_of_eq_true _ _ (eq_true rfl), real_inner_self_eq_norm_sq,
              hbn, one_pow, mul_one]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hji), b.orthonormal.2 hji, mul_zero, neg_zero]
      rw [hK_quad u]
      simp_rw [h1]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₁), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i,
          lam j * (if j = i₁ then c1 else if j = i then -c2 else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [hj1, hji]
      rw [hrest]; ring
    by_cases hc2 : c2 = 0
    · -- Then `b i₁ ⊥ e0`, impossible since `lam i₁ ≥ 3/4 > 1/4 ≥ ε`!
      have h1 := hE_quad (b i₁)
      have hbn1 : ‖b i₁‖ = 1 := b.orthonormal.1 i₁
      have hinner_K1 : @inner ℝ _ _ (b i₁) (Matrix.toEuclideanCLM (𝕜 := ℝ) K (b i₁)) = lam i₁ := by
        rw [hK_quad (b i₁), Finset.sum_eq_single i₁]
        · rw [real_inner_self_eq_norm_sq, hbn1, one_pow, one_pow, mul_one]
        · intro j _ hji; rw [b.orthonormal.2 hji]; ring
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [hbn1, one_pow, mul_one, hinner_K1] at h1
      change |lam i₁ - c2 ^ 2| ≤ ε at h1
      rw [hc2] at h1; linarith [(abs_le.mp h1).2]
    · have h1 := hE_quad u
      rw [hu_orth, hu_norm, hu_K, zero_pow (by norm_num), sub_zero] at h1
      have hle : lam i₁ * c1 ^ 2 + lam i * c2 ^ 2 ≤ ε * (c1 ^ 2 + c2 ^ 2) := (abs_le.mp h1).2
      have hc2_pos : 0 < c2 ^ 2 := sq_pos_of_ne_zero hc2
      have hterm1 : ε * c1 ^ 2 ≤ lam i₁ * c1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c1)
      nlinarith
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- **General Resolvent Bounds (Abstract Lemma A.12(ii)):**
    For any symmetric nonnegative `m × m` matrix `K` (`m ≥ 1`) satisfying `‖K - uniformProj m‖ ≤ ε ≤ 1/4`,
    `‖K 1 - 1‖_∞ ≤ η`, `2 j (η + 2 ε) ≤ 1/2` (`j ≥ 1`), and `√m (2 ε)^{2j} ≤ 1`:
    1. `1 + K` is invertible (`IsUnit (1 + K).det`);
    2. `‖(1 + K)⁻¹‖_2 ≤ 2`;
    3. `‖(1 + K)⁻¹‖_{∞→∞} ≤ 21 * j`! -/
theorem general_resolvent_bounds {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK_sym : Kᵀ = K) (hK_nn : ∀ a b : Fin m, 0 ≤ K a b)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hη : 0 ≤ η)
    (hE : matOpNorm (K - uniformProj m) ≤ ε)
    (ha_inf : vecInfNorm (rowExcess K) ≤ η)
    (hj_small : 2 * (j : ℝ) * (η + 2 * ε) ≤ 1 / 2)
    (htail : Real.sqrt (m : ℝ) * (2 * ε) ^ (2 * j) ≤ 1) :
    IsUnit (1 + K).det ∧
    matOpNorm (1 + K)⁻¹ ≤ 2 ∧
    matInfNorm (1 + K)⁻¹ ≤ 21 * (j : ℝ) := by
  have hHerm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hK_sym
  obtain ⟨i₁, hlam1_ge, hlam1_le, hlam_rest⟩ :=
    symm_rank_one_spectral_gap hm hK_sym hε hε4 hE
  set b := hHerm.eigenvectorBasis
  set lam := hHerm.eigenvalues
  have hlam_ge : ∀ i : Fin m, 3 / 4 ≤ 1 + lam i := fun i => by
    by_cases hi : i = i₁
    · subst hi; linarith
    · linarith [(abs_le.mp (hlam_rest i hi)).1]
  -- Construct the explicit inverse `R` via spectral expansion: `R a c = ∑ i, (1 + lam i)⁻¹ * b i a * b i c`!
  let R : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a c => ∑ i : Fin m, (1 + lam i)⁻¹ * b i a * b i c
  have hK_b : ∀ i : Fin m, K.mulVec (fun a => b i a) = (lam i) • (fun a => b i a) := fun i => by
    ext a
    have hv := congrFun (hHerm.mulVec_eigenvectorBasis i) a
    simpa [b, lam] using hv
  have hR_b : ∀ i : Fin m, R.mulVec (fun a => b i a) = (1 + lam i)⁻¹ • (fun a => b i a) := fun i => by
    ext a
    change ∑ c : Fin m, (∑ k : Fin m, (1 + lam k)⁻¹ * b k a * b k c) * b i c = (1 + lam i)⁻¹ * b i a
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have h1 : ∑ c : Fin m, (1 + lam i)⁻¹ * b i a * b i c * b i c =
          (1 + lam i)⁻¹ * b i a * ∑ c : Fin m, b i c * b i c := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      have hnorm : ∑ c : Fin m, b i c * b i c = 1 := by
        have h := b.orthonormal.1 i
        rw [EuclideanSpace.norm_eq] at h
        have hsq := congrArg (fun x => x ^ 2) h
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
        simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
      rw [h1, hnorm, mul_one]
    · intro k _ hki
      have h1 : ∑ c : Fin m, (1 + lam k)⁻¹ * b k a * b k c * b i c =
          (1 + lam k)⁻¹ * b k a * ∑ c : Fin m, b k c * b i c := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      have horth : ∑ c : Fin m, b k c * b i c = 0 := by
        have h : @inner ℝ _ _ (b k) (b i) = 0 := b.orthonormal.2 hki
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
      rw [h1, horth, mul_zero]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hmul_id : (1 + K) * R = 1 := by
    -- Check on the orthonormal basis `b i`: `((1 + K) * R) (b i) = b i`!
    have hbasis : ∀ i : Fin m, ((1 + K) * R).mulVec (fun a => b i a) = (fun a => b i a) := fun i => by
      rw [← Matrix.mulVec_mulVec, hR_b i]
      have hsm : (1 + K).mulVec ((1 + lam i)⁻¹ • fun a => b i a) =
          (1 + lam i)⁻¹ • (1 + K).mulVec (fun a => b i a) := Matrix.mulVec_smul (1 + K) _ _
      rw [hsm, Matrix.add_mulVec, Matrix.one_mulVec, hK_b i]
      ext a; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hpos : 0 < 1 + lam i := by linarith [hlam_ge i]
      field_simp [ne_of_gt hpos]
    ext a c
    -- Express `e_c` in the orthonormal basis `b`:
    let ec : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm (fun x => if x = c then 1 else 0)
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 + K) * R) ec = ec := by
      rw [← b.sum_repr' ec, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul]; congr 1
      ext x; exact congrFun (hbasis i) x
    have ha := congrFun (congrArg WithLp.ofLp hclm) a
    have hL : (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 + K) * R) ec) a = ((1 + K) * R) a c := by
      change ∑ x : Fin m, ((1 + K) * R) a x * (if x = c then 1 else 0) = ((1 + K) * R) a c
      rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hxc; simp [hxc]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hR' : ec a = (1 : Matrix (Fin m) (Fin m) ℝ) a c := by
      change (if a = c then (1 : ℝ) else 0) = (1 : Matrix (Fin m) (Fin m) ℝ) a c
      by_cases hac : a = c <;> simp [hac, Matrix.one_apply]
    rw [← hL, ← hR']; exact ha
  have hunit : IsUnit (1 + K).det := by
    have hdet : (1 + K).det * R.det = 1 := by rw [← Matrix.det_mul, hmul_id, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨R.det, hdet⟩
  have hinv_eq : (1 + K)⁻¹ = R := by
    have h1 := Matrix.nonsing_inv_mul (1 + K) hunit
    calc (1 + K)⁻¹ = (1 + K)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 + K)⁻¹ * ((1 + K) * R) := by rw [hmul_id]
      _ = ((1 + K)⁻¹ * (1 + K)) * R := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R := by rw [h1]
      _ = R := Matrix.one_mul R
  -- Helper: spectral operator norm bound for any matrix `M` diagonalized by `b` with eigenvalues `μ`!
  have hdiag_opNorm : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ) (B : ℝ),
      0 ≤ B → (∀ i : Fin m, M.mulVec (fun a => b i a) = (μ i) • (fun a => b i a)) →
      (∀ i : Fin m, |μ i| ≤ B) → matOpNorm M ≤ B := by
    intro M μ B hB hMb hμB
    rw [matOpNorm_eq_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun w => ?_
    have hMw : Matrix.toEuclideanCLM (𝕜 := ℝ) M w = ∑ i : Fin m, (μ i * @inner ℝ _ _ (b i) w) • b i := by
      conv_lhs => rw [← b.sum_repr' w]
      rw [map_sum]; apply Finset.sum_congr rfl; intro i _
      rw [map_smul]; have hbi : Matrix.toEuclideanCLM (𝕜 := ℝ) M (b i) = μ i • b i := by
        ext a; exact congrFun (hMb i) a
      rw [hbi, smul_smul, mul_comm]
    have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ ^ 2 =
        ∑ i : Fin m, (μ i * @inner ℝ _ _ (b i) w) ^ 2 := by
      rw [hMw]
      have h1 : ∀ k : Fin m, @inner ℝ _ _ (b k) (∑ i : Fin m, (μ i * @inner ℝ _ _ (b i) w) • b i) =
          μ k * @inner ℝ _ _ (b k) w := fun k => by
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
        · intro i _ hik; rw [inner_smul_right, b.orthonormal.2 hik.symm, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have h2 := b.sum_sq_norm_inner_right (∑ i : Fin m, (μ i * @inner ℝ _ _ (b i) w) • b i)
      simp_rw [h1, Real.norm_eq_abs, sq_abs] at h2
      exact h2.symm
    have hparseval : ∑ i : Fin m, (@inner ℝ _ _ (b i) w) ^ 2 = ‖w‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right w
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ ^ 2 ≤ (B * ‖w‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, ← hparseval, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs (μ i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hμB i) 2
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M w), mul_nonneg hB (norm_nonneg w)]
  have hop_R : matOpNorm R ≤ 2 := by
    refine hdiag_opNorm R (fun i => (1 + lam i)⁻¹) 2 (by norm_num) hR_b fun i => ?_
    have hpos : 0 < 1 + lam i := by linarith [hlam_ge i]
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos (by norm_num)]
    linarith [hlam_ge i]
  -- Now prove `matInfNorm R ≤ 21 * j` via the rank-1 projection `P1 = v₁ v₁^T`!
  let P1 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a c => b i₁ a * b i₁ c
  have hP1_b : ∀ i : Fin m, P1.mulVec (fun a => b i a) =
      (if i = i₁ then (1 : ℝ) else 0) • (fun a => b i a) := fun i => by
    ext a
    change ∑ c : Fin m, b i₁ a * b i₁ c * b i c = (if i = i₁ then (1 : ℝ) else 0) * b i a
    have h1 : ∑ c : Fin m, b i₁ a * b i₁ c * b i c = b i₁ a * ∑ c : Fin m, b i₁ c * b i c := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    rw [h1]
    by_cases hi : i = i₁
    · subst hi
      have hnorm : ∑ c : Fin m, b i c * b i c = 1 := by
        have h := b.orthonormal.1 i; rw [EuclideanSpace.norm_eq] at h
        have hsq := congrArg (fun x => x ^ 2) h
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
        simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
      rw [hnorm, mul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
    · have horth : ∑ c : Fin m, b i₁ c * b i c = 0 := by
        have h : @inner ℝ _ _ (b i₁) (b i) = 0 := b.orthonormal.2 (Ne.symm hi)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
      rw [horth, mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hi), zero_mul]
  have hKpow_b : ∀ (r : ℕ) (i : Fin m),
      (K ^ r).mulVec (fun a => b i a) = (lam i ^ r) • (fun a => b i a) := by
    intro r; induction r with
    | zero => intro i; simp
    | succ r ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih i, Matrix.mulVec_smul K, hK_b i, smul_smul, pow_succ', mul_comm]
  set lam1 := lam i₁
  have hlam1_pos : 0 < lam1 := by linarith
  -- Bound `matInfNorm K ≤ 1 + η`, `(1 + η) / lam1 ≤ 1 + η + 2 ε`, and `((1 + η) / lam1)^{2j} ≤ 2`!
  have hK_inf : matInfNorm K ≤ 1 + η := by
    refine matInfNorm_le (by linarith) fun i => ?_
    have hnn : ∑ c : Fin m, |K i c| = ∑ c : Fin m, K i c :=
      Finset.sum_congr rfl fun c _ => abs_of_nonneg (hK_nn i c)
    rw [hnn]
    have h1 := (abs_le.mp (abs_le_vecInfNorm (rowExcess K) i)).2
    have h2 : rowExcess K i ≤ η := h1.trans ha_inf
    unfold rowExcess at h2; linarith
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hη_le : η ≤ 1 / 4 := by nlinarith
  have hratio_le : (1 + η) / lam1 ≤ 1 + η + 2 * ε := by
    rw [div_le_iff₀ hlam1_pos]
    have h1 : (1 + η + 2 * ε) * (1 - ε) ≤ (1 + η + 2 * ε) * lam1 :=
      mul_le_mul_of_nonneg_left hlam1_ge (by linarith)
    nlinarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    -- `exp(1/2)^2 = exp 1 < 3 < 4 = 2^2`!
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hpow_le2 : ∀ r : ℕ, r ≤ 2 * j → (1 + η + 2 * ε) ^ r ≤ 2 := fun r hr => by
    have h1 : 1 + η + 2 * ε ≤ Real.exp (η + 2 * ε) := by linarith [Real.add_one_le_exp (η + 2 * ε)]
    calc (1 + η + 2 * ε) ^ r ≤ (Real.exp (η + 2 * ε)) ^ r := pow_le_pow_left₀ (by linarith) h1 r
      _ = Real.exp ((r : ℝ) * (η + 2 * ε)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by
          have hr' : (r : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hr
          nlinarith)
      _ ≤ 2 := hexp_half
  -- Bound `matInfNorm P1 ≤ 3`:
  have hP1_inf : matInfNorm P1 ≤ 3 := by
    let D := (lam1⁻¹ • K) ^ (2 * j) - P1
    have hD_op : matOpNorm D ≤ (2 * ε) ^ (2 * j) := by
      refine hdiag_opNorm D (fun i => (lam1⁻¹ * lam i) ^ (2 * j) - if i = i₁ then 1 else 0)
        ((2 * ε) ^ (2 * j)) (by positivity) ?_ ?_
      · intro i
        dsimp only [D]
        rw [Matrix.sub_mulVec, smul_pow, Matrix.smul_mulVec, hKpow_b (2 * j) i, hP1_b i]
        ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
      · intro i
        by_cases hi : i = i₁
        · subst hi
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), inv_mul_cancel₀ (ne_of_gt hlam1_pos),
            one_pow, sub_self, abs_zero]; positivity
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), sub_zero, abs_pow, abs_mul,
            abs_of_pos (inv_pos.mpr hlam1_pos)]
          apply pow_le_pow_left₀ (by positivity)
          have h1 : lam1⁻¹ * |lam i| ≤ (3 / 4 : ℝ)⁻¹ * ε := by
            have hinv : lam1⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
            exact mul_le_mul hinv (hlam_rest i hi) (abs_nonneg _) (by positivity)
          linarith
    have hD_inf : matInfNorm D ≤ 1 :=
      (matInfNorm_le_sqrt_mul_matOpNorm D).trans
        ((mul_le_mul_of_nonneg_left hD_op (Real.sqrt_nonneg _)).trans htail)
    have hpow_inf : matInfNorm ((lam1⁻¹ • K) ^ (2 * j)) ≤ 2 := by
      refine (matInfNorm_pow_le _ (2 * j)).trans ?_
      rw [matInfNorm_smul, abs_of_pos (inv_pos.mpr hlam1_pos)]
      have h1 : lam1⁻¹ * matInfNorm K ≤ 1 + η + 2 * ε := by
        calc lam1⁻¹ * matInfNorm K ≤ lam1⁻¹ * (1 + η) := mul_le_mul_of_nonneg_left hK_inf (by positivity)
          _ = (1 + η) / lam1 := by rw [div_eq_inv_mul]
          _ ≤ 1 + η + 2 * ε := hratio_le
      exact (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (le_of_lt hlam1_pos)) (matInfNorm_nonneg K)) h1 (2 * j)).trans
        (hpow_le2 (2 * j) le_rfl)
    have hP1_eq : P1 = (lam1⁻¹ • K) ^ (2 * j) - D := by dsimp only [D]; abel
    rw [hP1_eq]
    exact (matInfNorm_sub_le _ _).trans (by linarith)
  -- Exact telescoping expansion of `R`:
  -- `R = (1 + lam1)⁻¹ • P1 + ∑_{r < 2j} (-1)^r • (K^r - lam1^r • P1) + Tail`
  -- where `Tail = R * (K * (1 - P1)) ^ (2 * j)`!
  let sumMain : Matrix (Fin m) (Fin m) ℝ :=
    ∑ r ∈ Finset.range (2 * j), ((-1 : ℝ) ^ r) • (K ^ r - (lam1 ^ r) • P1)
  let tailMat : Matrix (Fin m) (Fin m) ℝ := R - ((1 + lam1)⁻¹ • P1 + sumMain)
  have htail_b : ∀ i : Fin m, tailMat.mulVec (fun a => b i a) =
      (if i = i₁ then (0 : ℝ) else (1 + lam i)⁻¹ * lam i ^ (2 * j)) • (fun a => b i a) := by
    intro i
    have hsum_b : sumMain.mulVec (fun a => b i a) =
        (∑ r ∈ Finset.range (2 * j), (-1 : ℝ) ^ r * (lam i ^ r - lam1 ^ r * if i = i₁ then 1 else 0)) •
          (fun a => b i a) := by
      dsimp only [sumMain]
      -- Expand `mulVec` of a finite sum of matrices!
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
          (∑ r ∈ s, f r).mulVec v = ∑ r ∈ s, (f r).mulVec v := by
        intro s f v; ext a; simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hlin]
      have hterm : ∀ r : ℕ, (((-1 : ℝ) ^ r) • (K ^ r - (lam1 ^ r) • P1)).mulVec (fun a => b i a) =
          ((-1 : ℝ) ^ r * (lam i ^ r - lam1 ^ r * if i = i₁ then 1 else 0)) • (fun a => b i a) := fun r => by
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hKpow_b r i, Matrix.smul_mulVec, hP1_b i]
        ext a; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      simp_rw [hterm]
      ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    dsimp only [tailMat]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hR_b i, hP1_b i, hsum_b]
    ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = i₁
    · subst hi
      dsimp only [lam1]
      simp only [↓reduceIte, mul_one, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_mul]
      ring
    · simp only [hi, ↓reduceIte, mul_zero, sub_zero]
      have hgeom : ∑ r ∈ Finset.range (2 * j), (-1 : ℝ) ^ r * lam i ^ r =
          (1 - (-lam i) ^ (2 * j)) / (1 + lam i) := by
        have h1 : ∀ r : ℕ, (-1 : ℝ) ^ r * lam i ^ r = (-lam i) ^ r := fun r => by
          rw [← mul_pow]; ring
        simp_rw [h1]
        have hne : -lam i ≠ 1 := by linarith [hlam_ge i]
        have hg := geom_sum_eq hne (2 * j)
        rw [hg]; field_simp [show -lam i - 1 ≠ 0 by linarith [hlam_ge i],
          show (1 : ℝ) + lam i ≠ 0 by linarith [hlam_ge i]]; ring
      have heven : (-lam i) ^ (2 * j) = lam i ^ (2 * j) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [hgeom, heven]
      have hpos : 0 < 1 + lam i := by linarith [hlam_ge i]
      field_simp [ne_of_gt hpos]; ring
  have htail_op : matOpNorm tailMat ≤ 2 * (2 * ε) ^ (2 * j) := by
    refine hdiag_opNorm tailMat _ (2 * (2 * ε) ^ (2 * j)) (by positivity) htail_b fun i => ?_
    by_cases hi : i = i₁
    · simp only [hi, ↓reduceIte, abs_zero]; positivity
    · simp only [hi, ↓reduceIte, abs_mul, abs_pow]
      have hpos : 0 < 1 + lam i := by linarith [hlam_ge i]
      have h1 : |(1 + lam i)⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos (by norm_num)]; linarith [hlam_ge i]
      have h2 : |lam i| ^ (2 * j) ≤ (2 * ε) ^ (2 * j) :=
        pow_le_pow_left₀ (abs_nonneg _) ((hlam_rest i hi).trans (by linarith)) (2 * j)
      exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have htail_inf : matInfNorm tailMat ≤ 2 := by
    calc matInfNorm tailMat ≤ Real.sqrt (m : ℝ) * matOpNorm tailMat := matInfNorm_le_sqrt_mul_matOpNorm _
      _ ≤ Real.sqrt (m : ℝ) * (2 * (2 * ε) ^ (2 * j)) :=
          mul_le_mul_of_nonneg_left htail_op (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (m : ℝ) * (2 * ε) ^ (2 * j)) := by ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by ring
  have hsum_inf : matInfNorm sumMain ≤ 16 * (j : ℝ) := by
    have htri : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin m) (Fin m) ℝ),
        matInfNorm (∑ r ∈ s, f r) ≤ ∑ r ∈ s, matInfNorm (f r) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [matInfNorm]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (matInfNorm_add_le _ _).trans (add_le_add (le_refl _) ih)
    refine (htri _ _).trans ?_
    calc ∑ r ∈ Finset.range (2 * j), matInfNorm (((-1 : ℝ) ^ r) • (K ^ r - (lam1 ^ r) • P1))
        ≤ ∑ _r ∈ Finset.range (2 * j), (8 : ℝ) := by
          apply Finset.sum_le_sum; intro r hr
          have hr_le : r ≤ 2 * j := le_of_lt (Finset.mem_range.mp hr)
          rw [matInfNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine (matInfNorm_sub_le _ _).trans ?_
          have h1 : matInfNorm (K ^ r) ≤ 2 :=
            (matInfNorm_pow_le K r).trans
              ((pow_le_pow_left₀ (matInfNorm_nonneg K) (hK_inf.trans (by linarith)) r).trans (hpow_le2 r hr_le))
          have h2 : matInfNorm ((lam1 ^ r) • P1) ≤ 6 := by
            rw [matInfNorm_smul, abs_of_pos (pow_pos hlam1_pos r)]
            have hlam_p : lam1 ^ r ≤ 2 :=
              (pow_le_pow_left₀ (le_of_lt hlam1_pos) (hlam1_le.trans (by linarith)) r).trans (hpow_le2 r hr_le)
            nlinarith [matInfNorm_nonneg P1]
          linarith
      _ = 16 * (j : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hR_inf : matInfNorm R ≤ 21 * (j : ℝ) := by
    have hR_eq : R = ((1 + lam1)⁻¹ • P1 + sumMain) + tailMat := by dsimp only [tailMat]; abel
    rw [hR_eq]
    have h1 : matInfNorm ((1 + lam1)⁻¹ • P1) ≤ 3 := by
      rw [matInfNorm_smul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 + lam1))]
      have hinv1 : (1 + lam1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [matInfNorm_nonneg P1]
    have hle : matInfNorm ((1 + lam1)⁻¹ • P1 + sumMain + tailMat) ≤
        matInfNorm ((1 + lam1)⁻¹ • P1) + matInfNorm sumMain + matInfNorm tailMat :=
      (matInfNorm_add_le _ _).trans (add_le_add (matInfNorm_add_le _ _) le_rfl)
    linarith
  rw [hinv_eq]
  exact ⟨hunit, hop_R, hR_inf⟩

/-! ### Part 3: General Ambient Sinkhorn Scaling (Abstract Proposition A.13) -/

/-- Exact uniqueness of positive symmetric Sinkhorn scalings via monotonicity of `exp`
    (zero second derivatives, 15 lines of pure algebra!). -/
theorem sinkhorn_positive_unique {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hK_sym : Kᵀ = K) (hK_nn : ∀ a b : Fin m, 0 ≤ K a b)
    {ε η : ℝ} (_hε : 0 ≤ ε) (_hη : 0 ≤ η) (hgap : ε + η < 1)
    (hE : matOpNorm (K - uniformProj m) ≤ ε)
    (ha_inf : vecInfNorm (rowExcess K) ≤ η)
    {f₁ f₂ : Fin m → ℝ}
    (hf1_pos : ∀ i, 0 < f₁ i) (hf2_pos : ∀ i, 0 < f₂ i)
    (hf1_eq : ∀ i, f₁ i * (K.mulVec f₁) i = 1)
    (hf2_eq : ∀ i, f₂ i * (K.mulVec f₂) i = 1) :
    f₁ = f₂ := by
  let v₁ : Fin m → ℝ := fun i => Real.log (f₁ i)
  let v₂ : Fin m → ℝ := fun i => Real.log (f₂ i)
  let z : Fin m → ℝ := fun i => v₂ i - v₁ i
  -- Exact identity: `∑_{a,b} K_{ab} (exp(v₂ a + v₂ b) - exp(v₁ a + v₁ b)) ((v₂ a + v₂ b) - (v₁ a + v₁ b)) = 0`!
  have hsum0 : ∑ a : Fin m, ∑ b : Fin m,
      K a b * (Real.exp (v₂ a + v₂ b) - Real.exp (v₁ a + v₁ b)) * ((v₂ a + v₂ b) - (v₁ a + v₁ b)) = 0 := by
    have hterm : ∀ a b : Fin m,
        K a b * (Real.exp (v₂ a + v₂ b) - Real.exp (v₁ a + v₁ b)) * ((v₂ a + v₂ b) - (v₁ a + v₁ b)) =
        K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z a + K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z b := by
      intro a b
      rw [Real.exp_add, Real.exp_add, Real.exp_log (hf2_pos a), Real.exp_log (hf2_pos b),
          Real.exp_log (hf1_pos a), Real.exp_log (hf1_pos b)]
      dsimp only [z]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hpart1 : ∑ a : Fin m, ∑ b : Fin m, K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z a = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have hfactor : ∑ b : Fin m, K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z a =
          (f₂ a * (K.mulVec f₂) a - f₁ a * (K.mulVec f₁) a) * z a := by
        change _ = (f₂ a * (∑ b, K a b * f₂ b) - f₁ a * (∑ b, K a b * f₁ b)) * z a
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [hfactor, hf2_eq a, hf1_eq a, sub_self, zero_mul]
    have hpart2 : ∑ a : Fin m, ∑ b : Fin m, K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z b = 0 := by
      rw [Finset.sum_comm]
      have hsym : ∀ b a : Fin m, K a b = K b a := fun b a => congrFun (congrFun hK_sym b) a
      have hrew : ∑ b : Fin m, ∑ a : Fin m, K a b * (f₂ a * f₂ b - f₁ a * f₁ b) * z b =
          ∑ b : Fin m, ∑ a : Fin m, K b a * (f₂ b * f₂ a - f₁ b * f₁ a) * z b :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hsym b a]; ring
      rw [hrew]; exact hpart1
    rw [hpart1, hpart2, add_zero]
  -- Every summand is `≥ 0`, hence every summand is `= 0`, so `K a b * (z a + z b)^2 = 0`!
  have hnn_term : ∀ a b : Fin m,
      0 ≤ K a b * (Real.exp (v₂ a + v₂ b) - Real.exp (v₁ a + v₁ b)) * ((v₂ a + v₂ b) - (v₁ a + v₁ b)) := by
    intro a b
    have hmono : 0 ≤ (Real.exp (v₂ a + v₂ b) - Real.exp (v₁ a + v₁ b)) * ((v₂ a + v₂ b) - (v₁ a + v₁ b)) := by
      rcases le_total (v₁ a + v₁ b) (v₂ a + v₂ b) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)) (sub_nonpos.mpr hle)
    rw [mul_assoc]; exact mul_nonneg (hK_nn a b) hmono
  have hzero_pair : ∀ a b : Fin m, K a b * (z a + z b) ^ 2 = 0 := by
    intro a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => Finset.sum_nonneg fun b' _ => hnn_term a' b')).mp
      hsum0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnn_term a b')).mp h1 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp h2 with hKa | hdiff
    · rcases mul_eq_zero.mp hKa with hK0 | hexp0
      · rw [hK0, zero_mul]
      · have heq : v₂ a + v₂ b = v₁ a + v₁ b := Real.exp_injective (sub_eq_zero.mp hexp0)
        have hz : z a + z b = 0 := by dsimp only [z]; linarith
        rw [hz]; ring
    · have hz : z a + z b = 0 := by dsimp only [z]; linarith
      rw [hz]; ring
  -- Summing `(1/2) K_{ab} (z_a + z_b)^2 = 0` gives `∑_a (K 1)_a z_a^2 + z^T K z = 0`!
  have hquad0 : ∑ a : Fin m, (∑ b : Fin m, K a b) * z a ^ 2 +
      ∑ a : Fin m, ∑ b : Fin m, z a * K a b * z b = 0 := by
    have hsym : ∀ a b : Fin m, K b a = K a b := fun a b => congrFun (congrFun hK_sym a) b
    have htot : ∑ a : Fin m, ∑ b : Fin m, K a b * (z a + z b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hzero_pair a b
    have hexp : ∑ a : Fin m, ∑ b : Fin m, K a b * (z a + z b) ^ 2 =
        2 * (∑ a : Fin m, (∑ b : Fin m, K a b) * z a ^ 2 +
          ∑ a : Fin m, ∑ b : Fin m, z a * K a b * z b) := by
      have h1 : ∀ a b : Fin m, K a b * (z a + z b) ^ 2 =
          K a b * z a ^ 2 + K a b * z b ^ 2 + 2 * (z a * K a b * z b) := fun a b => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : ∑ a : Fin m, ∑ b : Fin m, K a b * z b ^ 2 =
          ∑ a : Fin m, ∑ b : Fin m, K a b * z a ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
        rw [hsym b a]
      simp_rw [← Finset.sum_mul]
      rw [h2]; simp_rw [← Finset.sum_mul]; ring
    linarith
  -- Lower bound: `(K 1)_a ≥ 1 - η` and `z^T K z ≥ -ε ‖z‖^2`, so `(1 - η - ε) ‖z‖^2 ≤ 0`!
  have hdiag_ge : (1 - η) * ∑ a : Fin m, z a ^ 2 ≤ ∑ a : Fin m, (∑ b : Fin m, K a b) * z a ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 := (abs_le.mp (abs_le_vecInfNorm (rowExcess K) a)).1
    have h2 : -η ≤ rowExcess K a := le_trans (neg_le_neg ha_inf) h1
    unfold rowExcess at h2; linarith
  have hK_ge : -ε * ∑ a : Fin m, z a ^ 2 ≤ ∑ a : Fin m, ∑ b : Fin m, z a * K a b * z b := by
    let zv : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm z
    have hnorm : ‖zv‖ ^ 2 = ∑ a : Fin m, z a ^ 2 := by
      rw [← vecL2Norm_eq_euclid, vecL2Norm_sq]
    have hPi_nn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, z a * (uniformProj m) a b * z b := by
      have h1 : ∑ a : Fin m, ∑ b : Fin m, z a * (uniformProj m) a b * z b =
          (1 / (m : ℝ)) * (∑ a : Fin m, z a) ^ 2 := by
        simp only [uniformProj, Matrix.of_apply]
        have ha : ∀ a : Fin m, ∑ b : Fin m, z a * (1 / (m : ℝ)) * z b =
            (1 / (m : ℝ)) * z a * ∑ b : Fin m, z b := fun a => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
        simp_rw [ha, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [h1]; positivity
    have hE_le : |∑ a : Fin m, ∑ b : Fin m, z a * (K - uniformProj m) a b * z b| ≤
        ε * ∑ a : Fin m, z a ^ 2 := by
      have hinner : ∑ a : Fin m, ∑ b : Fin m, z a * (K - uniformProj m) a b * z b =
          @inner ℝ _ _ zv (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) zv) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change _ = ∑ a : Fin m, (∑ b : Fin m, (K - uniformProj m) a b * z b) * z a
        apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [hinner, ← hnorm]
      have hcs := abs_real_inner_le_norm zv (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) zv)
      have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) zv‖ ≤
          matOpNorm (K - uniformProj m) * ‖zv‖ := by
        rw [matOpNorm_eq_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ zv
      calc |@inner ℝ _ _ zv (Matrix.toEuclideanCLM (𝕜 := ℝ) (K - uniformProj m) zv)|
          ≤ matOpNorm (K - uniformProj m) * ‖zv‖ ^ 2 := by
            have := hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg zv)); linarith
        _ ≤ ε * ‖zv‖ ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
    have hsplit : ∑ a : Fin m, ∑ b : Fin m, z a * K a b * z b =
        (∑ a : Fin m, ∑ b : Fin m, z a * (uniformProj m) a b * z b) +
        (∑ a : Fin m, ∑ b : Fin m, z a * (K - uniformProj m) a b * z b) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      simp [Matrix.sub_apply]; ring
    linarith [(abs_le.mp hE_le).1]
  have hsum_sq0 : ∑ a : Fin m, z a ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ a : Fin m, z a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  funext a
  have hza : z a ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum_sq0 a (Finset.mem_univ a)
  have hza0 : z a = 0 := sq_eq_zero_iff.mp hza
  exact Real.log_injOn_pos (hf1_pos a) (hf2_pos a) (by dsimp only [z] at hza0; linarith)

/-- One step of the deterministic Sinkhorn multiplier iteration (`eq:app-sinkhorn-iter`):
    `Φ(u) = (1 + K)⁻¹ (-a - u ⊙ (a + K u))`. -/
noncomputable def sinkhornIterStep {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ :=
  let a := rowExcess K
  (1 + K)⁻¹.mulVec (fun i => -a i - u i * (a i + (K.mulVec u) i))

private lemma general_sinkhorn_fixed_point {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK_sym : Kᵀ = K) (hK_nn : ∀ a b : Fin m, 0 ≤ K a b)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hη : 0 ≤ η)
    (hE : matOpNorm (K - uniformProj m) ≤ ε)
    (ha_inf : vecInfNorm (rowExcess K) ≤ η)
    (hj_small : 2 * (j : ℝ) * (η + 2 * ε) ≤ 1 / 2)
    (htail : Real.sqrt (m : ℝ) * (2 * ε) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 * η ≤ 1) :
    let a := rowExcess K
    let r_ball := 42 * (j : ℝ) * η
    ∃ u : Fin m → ℝ,
      Filter.Tendsto (fun t => (sinkhornIterStep K)^[t] 0) Filter.atTop (nhds u) ∧
      sinkhornIterStep K u = u ∧
      vecInfNorm u ≤ r_ball ∧
      (∀ i : Fin m, (1 / 2 : ℝ) ≤ 1 + u i ∧ 1 + u i ≤ 2) ∧
      (∀ i : Fin m, (1 + u i) * (K.mulVec (fun k => 1 + u k)) i = 1) ∧
      (∀ f : Fin m → ℝ, (∀ i, 0 < f i) → (∀ i, f i * (K.mulVec f) i = 1) → f = fun i => 1 + u i) ∧
      (∀ i : Fin m, u i + (K.mulVec u) i = -a i - u i * (a i + (K.mulVec u) i)) := by
  intro a r_ball
  obtain ⟨hunit, _, hinf_inv⟩ :=
    general_resolvent_bounds hm hj hK_sym hK_nn hε hε4 hη hE ha_inf hj_small htail
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  set M_inv : ℝ := 21 * (j : ℝ)
  have hMinv_ge1 : 1 ≤ M_inv := by dsimp only [M_inv]; linarith
  have hr_eq : r_ball = 2 * M_inv * η := by dsimp only [r_ball, M_inv]; ring
  have hr_nn : 0 ≤ r_ball := by dsimp only [r_ball]; positivity
  have hr_le8 : r_ball ≤ 1 / 8 := by
    have h1 : 16 * M_inv * r_ball = 32 * M_inv ^ 2 * η := by rw [hr_eq]; ring
    nlinarith
  have hη_le4 : η ≤ 1 / 4 := by nlinarith
  have hK_inf : matInfNorm K ≤ 2 := by
    refine matInfNorm_le (by norm_num) fun i => ?_
    have hnn : ∑ c : Fin m, |K i c| = ∑ c : Fin m, K i c :=
      Finset.sum_congr rfl fun c _ => abs_of_nonneg (hK_nn i c)
    rw [hnn]
    have h1 := (abs_le.mp (abs_le_vecInfNorm a i)).2.trans ha_inf
    dsimp only [a, rowExcess] at h1; linarith
  let Φ := sinkhornIterStep K
  have hΦ_ball : ∀ u : Fin m → ℝ, vecInfNorm u ≤ r_ball → vecInfNorm (Φ u) ≤ r_ball := by
    intro u hu
    refine (vecInfNorm_mulVec_le (1 + K)⁻¹ _).trans ?_
    have hinner : vecInfNorm (fun i => -a i - u i * (a i + (K.mulVec u) i)) ≤
        η + r_ball * (η + 2 * r_ball) := by
      refine vecInfNorm_le (by positivity) fun i => ?_
      have hai : |a i| ≤ η := (abs_le_vecInfNorm a i).trans ha_inf
      have hui : |u i| ≤ r_ball := (abs_le_vecInfNorm u i).trans hu
      have hKui : |(K.mulVec u) i| ≤ 2 * r_ball :=
        (abs_le_vecInfNorm (K.mulVec u) i).trans
          ((vecInfNorm_mulVec_le K u).trans (mul_le_mul hK_inf hu (vecInfNorm_nonneg u) (by norm_num)))
      calc |-a i - u i * (a i + (K.mulVec u) i)|
          ≤ |-a i| + |u i * (a i + (K.mulVec u) i)| := abs_sub _ _
        _ = |a i| + |u i| * |a i + (K.mulVec u) i| := by rw [abs_neg, abs_mul]
        _ ≤ η + r_ball * (η + 2 * r_ball) := by
            have hsum : |a i + (K.mulVec u) i| ≤ η + 2 * r_ball :=
              (abs_add_le _ _).trans (add_le_add hai hKui)
            exact add_le_add hai (mul_le_mul hui hsum (abs_nonneg _) hr_nn)
    have h1 := mul_le_mul hinf_inv hinner (vecInfNorm_nonneg _) (by positivity)
    have hsmall : M_inv * (r_ball * (η + 2 * r_ball)) ≤ r_ball / 2 := by
      have h2 : M_inv * (η + 2 * r_ball) ≤ 1 / 2 := by
        have h3 : M_inv * η = r_ball / 2 := by rw [hr_eq]; ring
        have h4 : 2 * M_inv * r_ball ≤ 1 / 8 := by
          have : 16 * M_inv * r_ball = 32 * M_inv ^ 2 * η := by rw [hr_eq]; ring
          linarith
        linarith
      nlinarith
    linarith [h1, hsmall, show M_inv * η = r_ball / 2 by rw [hr_eq]; ring]
  have hΦ_contr : ∀ u v : Fin m → ℝ, vecInfNorm u ≤ r_ball → vecInfNorm v ≤ r_ball →
      vecInfNorm (Φ u - Φ v) ≤ (1 / 2 : ℝ) * vecInfNorm (u - v) := by
    intro u v hu hv
    have hdiff : Φ u - Φ v = (1 + K)⁻¹.mulVec (fun i =>
        -(u i - v i) * (a i + (K.mulVec u) i) - v i * (K.mulVec (u - v)) i) := by
      ext i
      change ((1 + K)⁻¹.mulVec _ i) - ((1 + K)⁻¹.mulVec _ i) = _
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      congr 1; ext k; simp only [Pi.sub_apply]
      have hKsub : (K.mulVec u) k - (K.mulVec v) k = (K.mulVec (u - v)) k := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      have hK_eq : (K.mulVec v) k = (K.mulVec u) k - (K.mulVec (u - v)) k := by linarith
      rw [hK_eq]; ring
    rw [hdiff]
    refine (vecInfNorm_mulVec_le (1 + K)⁻¹ _).trans ?_
    have hinner : vecInfNorm (fun i => -(u i - v i) * (a i + (K.mulVec u) i) - v i * (K.mulVec (u - v)) i) ≤
        (η + 4 * r_ball) * vecInfNorm (u - v) := by
      refine vecInfNorm_le (mul_nonneg (by linarith) (vecInfNorm_nonneg _)) fun i => ?_
      have hai : |a i| ≤ η := (abs_le_vecInfNorm a i).trans ha_inf
      have hvi : |v i| ≤ r_ball := (abs_le_vecInfNorm v i).trans hv
      have hdu : |u i - v i| ≤ vecInfNorm (u - v) := abs_le_vecInfNorm (u - v) i
      have hKui : |(K.mulVec u) i| ≤ 2 * r_ball :=
        (abs_le_vecInfNorm (K.mulVec u) i).trans
          ((vecInfNorm_mulVec_le K u).trans (mul_le_mul hK_inf hu (vecInfNorm_nonneg u) (by norm_num)))
      have hKdu : |(K.mulVec (u - v)) i| ≤ 2 * vecInfNorm (u - v) :=
        (abs_le_vecInfNorm (K.mulVec (u - v)) i).trans
          ((vecInfNorm_mulVec_le K (u - v)).trans
            (mul_le_mul_of_nonneg_right hK_inf (vecInfNorm_nonneg _)))
      calc |-(u i - v i) * (a i + (K.mulVec u) i) - v i * (K.mulVec (u - v)) i|
          ≤ |-(u i - v i) * (a i + (K.mulVec u) i)| + |v i * (K.mulVec (u - v)) i| := abs_sub _ _
        _ = |u i - v i| * |a i + (K.mulVec u) i| + |v i| * |(K.mulVec (u - v)) i| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ vecInfNorm (u - v) * (η + 2 * r_ball) + r_ball * (2 * vecInfNorm (u - v)) := by
            have h1 := mul_le_mul hdu ((abs_add_le _ _).trans (add_le_add hai hKui))
              (abs_nonneg _) (vecInfNorm_nonneg _)
            have h2 := mul_le_mul hvi hKdu (abs_nonneg _) hr_nn
            exact add_le_add h1 h2
        _ = (η + 4 * r_ball) * vecInfNorm (u - v) := by ring
    have hcoef : M_inv * (η + 4 * r_ball) ≤ 1 / 2 := by
      have h1 : M_inv * η = r_ball / 2 := by rw [hr_eq]; ring
      have h2 : 4 * M_inv * r_ball ≤ 1 / 4 := by
        have : 16 * M_inv * r_ball = 32 * M_inv ^ 2 * η := by rw [hr_eq]; ring
        linarith
      linarith
    calc matInfNorm (1 + K)⁻¹ * vecInfNorm _
        ≤ M_inv * ((η + 4 * r_ball) * vecInfNorm (u - v)) :=
          mul_le_mul hinf_inv hinner (vecInfNorm_nonneg _) (by positivity)
      _ = (M_inv * (η + 4 * r_ball)) * vecInfNorm (u - v) := by ring
      _ ≤ (1 / 2 : ℝ) * vecInfNorm (u - v) :=
          mul_le_mul_of_nonneg_right hcoef (vecInfNorm_nonneg _)
  -- Step 2: Convergence of `seq t := Φ^[t] 0` to `u ∈ B_∞(0, r_ball)` with `Φ u = u`!
  let seq : ℕ → (Fin m → ℝ) := fun t => Φ^[t] 0
  have hseq_ball : ∀ t : ℕ, vecInfNorm (seq t) ≤ r_ball := by
    intro t; induction t with
    | zero =>
      dsimp only [seq]; simp only [Function.iterate_zero, id_eq]
      exact vecInfNorm_le hr_nn fun i => by simp [hr_nn]
    | succ t ih =>
      dsimp only [seq] at ih ⊢; rw [Function.iterate_succ_apply']; exact hΦ_ball _ ih
  have hseq_step : ∀ t : ℕ, dist (seq t) (seq (t + 1)) ≤ r_ball * (1 / 2 : ℝ) ^ t := by
    intro t; induction t with
    | zero =>
      rw [pow_zero, mul_one, dist_eq_norm]
      have h0 : seq 0 = 0 := rfl
      rw [h0, zero_sub, norm_neg, ← vecInfNorm_eq_norm]
      exact hseq_ball 1
    | succ t ih =>
      rw [dist_eq_norm, ← vecInfNorm_eq_norm] at ih ⊢
      have h1 : seq (t + 1) - seq (t + 2) = Φ (seq t) - Φ (seq (t + 1)) :=
        congrArg₂ (· - ·) (Function.iterate_succ_apply' Φ t 0) (Function.iterate_succ_apply' Φ (t + 1) 0)
      rw [h1, pow_succ]
      calc vecInfNorm (Φ (seq t) - Φ (seq (t + 1)))
          ≤ (1 / 2 : ℝ) * vecInfNorm (seq t - seq (t + 1)) := hΦ_contr _ _ (hseq_ball t) (hseq_ball (t + 1))
        _ ≤ (1 / 2 : ℝ) * (r_ball * (1 / 2 : ℝ) ^ t) := by linarith
        _ = r_ball * ((1 / 2 : ℝ) ^ t * (1 / 2 : ℝ)) := by ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2) r_ball (by norm_num) hseq_step
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_ball : vecInfNorm u ≤ r_ball := by
    rw [vecInfNorm_eq_norm]
    exact le_of_tendsto (hu_lim.norm) (Filter.Eventually.of_forall fun t => by
      rw [← vecInfNorm_eq_norm]; exact hseq_ball t)
  have hu_fix : Φ u = u := by
    have hlim_succ : Filter.Tendsto (fun t => seq (t + 1)) Filter.atTop (nhds u) :=
      hu_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim_Φ : Filter.Tendsto (fun t => Φ (seq t)) Filter.atTop (nhds (Φ u)) := by
      rw [Metric.tendsto_atTop] at hu_lim ⊢
      intro δ hδ
      obtain ⟨N0, hN0⟩ := hu_lim (2 * δ) (by linarith)
      refine ⟨N0, fun t ht => ?_⟩
      rw [dist_eq_norm, ← vecInfNorm_eq_norm]
      have hle := hΦ_contr (seq t) u (hseq_ball t) hu_ball
      have hdist : vecInfNorm (seq t - u) < 2 * δ := by
        rw [vecInfNorm_eq_norm, ← dist_eq_norm]; exact hN0 t ht
      linarith
    have hseq_eq : (fun t => seq (t + 1)) = (fun t => Φ (seq t)) := by
      funext t; dsimp only [seq]; exact Function.iterate_succ_apply' Φ t 0
    rw [hseq_eq] at hlim_succ
    exact tendsto_nhds_unique hlim_Φ hlim_succ
  -- Step 3: Verify `f = 1 + u ∈ [1/2, 2]^m`, `f ⊙ (K f) = 1`, and global positive uniqueness!
  have hf_bounds : ∀ i : Fin m, (1 / 2 : ℝ) ≤ 1 + u i ∧ 1 + u i ≤ 2 := fun i => by
    have h1 := abs_le.mp ((abs_le_vecInfNorm u i).trans hu_ball)
    constructor <;> linarith
  have hlin_eq : ∀ i : Fin m, u i + (K.mulVec u) i = -a i - u i * (a i + (K.mulVec u) i) := by
    have hmul : (1 + K).mulVec u = fun i => -a i - u i * (a i + (K.mulVec u) i) := by
      conv_lhs => rw [← hu_fix]
      dsimp only [Φ, sinkhornIterStep]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 + K) hunit, Matrix.one_mulVec]
    intro i
    have hi := congrFun hmul i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hi
    exact hi
  have hf_eq : ∀ i : Fin m, (1 + u i) * (K.mulVec (fun k => 1 + u k)) i = 1 := fun i => by
    have hK1u : (K.mulVec (fun k => 1 + u k)) i = 1 + a i + (K.mulVec u) i := by
      change ∑ k : Fin m, K i k * (1 + u k) = 1 + ((∑ k : Fin m, K i k) - 1) + ∑ k : Fin m, K i k * u k
      have h1 : ∀ k : Fin m, K i k * (1 + u k) = K i k + K i k * u k := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib]; ring
    rw [hK1u]; linarith [hlin_eq i]
  have hf_uniq : ∀ f : Fin m → ℝ, (∀ i, 0 < f i) → (∀ i, f i * (K.mulVec f) i = 1) →
      f = fun i => 1 + u i := fun f hf_pos hf_s =>
    sinkhorn_positive_unique hK_sym hK_nn hε hη (by linarith) hE ha_inf hf_pos
      (fun i => by linarith [(hf_bounds i).1]) hf_s hf_eq
  exact ⟨u, hu_lim, hu_fix, hu_ball, hf_bounds, hf_eq, hf_uniq, hlin_eq⟩

private lemma general_sinkhorn_W_opNorm {m : ℕ} (hm : 1 ≤ m)
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hE : matOpNorm (K - uniformProj m) ≤ ε)
    {u : Fin m → ℝ} (hf_bounds : ∀ i : Fin m, (1 / 2 : ℝ) ≤ 1 + u i ∧ 1 + u i ≤ 2) :
    let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => (1 + u i) * K i k * (1 + u k)
    matOpNorm (W - uniformProj m) ≤ 4 * ε + 3 * vecL2Norm u / Real.sqrt (m : ℝ) := by
  intro W
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let Df : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => 1 + u i)
  let R1 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => (u i + u k + u i * u k) / (m : ℝ)
  have hsplit : W - uniformProj m = Df * (K - uniformProj m) * Df + R1 := by
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Df, Matrix.diagonal_apply,
      W, R1, uniformProj, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro x _ hxi; simp [hxi.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro x _ hxk; simp [hxk]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hDf_sym : Dfᵀ = Df := by
    ext i k
    simp only [Matrix.transpose_apply, Df, Matrix.diagonal_apply]
    by_cases h : i = k <;> simp [h, eq_comm]
  have hDf_op : matOpNorm Df ≤ 2 := by
    apply symm_schur_matOpNorm (by norm_num) hDf_sym
    intro i; rw [Finset.sum_eq_single i]
    · dsimp only [Df]; rw [Matrix.diagonal_apply_eq, abs_of_pos (by linarith [(hf_bounds i).1])]
      exact (hf_bounds i).2
    · intro k _ hki; simp [Df, hki.symm]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have h1 : matOpNorm (Df * (K - uniformProj m) * Df) ≤ 4 * ε := by
    have ha := matOpNorm_mul_le (Df * (K - uniformProj m)) Df
    have hb := matOpNorm_mul_le Df (K - uniformProj m)
    have hc : matOpNorm (Df * (K - uniformProj m)) ≤ 2 * ε :=
      hb.trans (mul_le_mul hDf_op hE (matOpNorm_nonneg _) (by norm_num))
    exact ha.trans ((mul_le_mul hc hDf_op (matOpNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have hR1_op : matOpNorm R1 ≤ 3 * vecL2Norm u / Real.sqrt (m : ℝ) := by
    rw [matOpNorm_eq_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [vecL2Norm_nonneg u]) fun w => ?_
    let x : Fin m → ℝ := fun k => w k
    have hw_eq : ‖w‖ = vecL2Norm x := (vecL2Norm_eq_euclid x).symm
    have hRw_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R1 w‖ = vecL2Norm (R1.mulVec x) :=
      (vecL2Norm_eq_euclid (R1.mulVec x)).symm
    rw [hw_eq, hRw_eq]
    have hmul : R1.mulVec x =
        (fun i => ((m : ℝ)⁻¹ * ∑ k : Fin m, x k) * u i) +
        (fun i => ((m : ℝ)⁻¹ * ∑ k : Fin m, u k * x k) * (1 + u i)) := by
      ext i; simp only [Pi.add_apply]
      change ∑ k : Fin m, (u i + u k + u i * u k) / (m : ℝ) * x k = _
      have h1 : ∀ k : Fin m, (u i + u k + u i * u k) / (m : ℝ) * x k =
          (m : ℝ)⁻¹ * u i * x k + (m : ℝ)⁻¹ * (1 + u i) * (u k * x k) := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hscale : ∀ (c : ℝ) (v : Fin m → ℝ), vecL2Norm (fun i => c * v i) = |c| * vecL2Norm v := fun c v => by
      unfold vecL2Norm
      have h1 : ∑ i : Fin m, (c * v i) ^ 2 = c ^ 2 * ∑ i : Fin m, v i ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have hcs1 : |∑ k : Fin m, x k| ≤ Real.sqrt (m : ℝ) * vecL2Norm x :=
      (Finset.abs_sum_le_sum_abs _ _).trans (vecL1Norm_le_sqrt_mul_vecL2Norm x)
    have hcs2 : |∑ k : Fin m, u k * x k| ≤ vecL2Norm u * vecL2Norm x := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun k => |u k|) (fun k => |x k|)
      simp_rw [sq_abs] at h1
      have h2 : |∑ k : Fin m, u k * x k| ≤ ∑ k : Fin m, |u k| * |x k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul])
      have hsq : |∑ k : Fin m, u k * x k| ^ 2 ≤ (vecL2Norm u * vecL2Norm x) ^ 2 := by
        rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
        exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
      nlinarith only [hsq, abs_nonneg (∑ k : Fin m, u k * x k),
        mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg x)]
    have hf_l2 : vecL2Norm (fun i => 1 + u i) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hsq : ∑ i : Fin m, (1 + u i) ^ 2 ≤ 4 * (m : ℝ) := by
        calc ∑ i : Fin m, (1 + u i) ^ 2 ≤ ∑ _i : Fin m, (2 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith only [(hf_bounds i).1]) (hf_bounds i).2 2
          _ = 4 * (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc vecL2Norm (fun i => 1 + u i) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hmul]
    refine (vecL2Norm_add_le _ _).trans ?_
    rw [hscale, hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    have hsp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hterm1 : (m : ℝ)⁻¹ * |∑ k : Fin m, x k| * vecL2Norm u ≤
        (vecL2Norm u / Real.sqrt (m : ℝ)) * vecL2Norm x := by
      have h1 : (m : ℝ)⁻¹ * |∑ k : Fin m, x k| ≤ vecL2Norm x / Real.sqrt (m : ℝ) := by
        have ha := mul_le_mul_of_nonneg_left hcs1 (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
        have hrew : (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * vecL2Norm x) = vecL2Norm x / Real.sqrt (m : ℝ) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hsp]
          rw [Real.sq_sqrt (le_of_lt hm_pos)]
        exact ha.trans_eq hrew
      exact (mul_le_mul_of_nonneg_right h1 (vecL2Norm_nonneg u)).trans_eq (by ring)
    have hterm2 : (m : ℝ)⁻¹ * |∑ k : Fin m, u k * x k| * vecL2Norm (fun i => 1 + u i) ≤
        (2 * vecL2Norm u / Real.sqrt (m : ℝ)) * vecL2Norm x := by
      have h1 : (m : ℝ)⁻¹ * |∑ k : Fin m, u k * x k| * vecL2Norm (fun i => 1 + u i) ≤
          (m : ℝ)⁻¹ * (vecL2Norm u * vecL2Norm x) * (2 * Real.sqrt (m : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hcs2 (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
        exact mul_le_mul ha hf_l2 (vecL2Norm_nonneg _) (by positivity [vecL2Norm_nonneg u, vecL2Norm_nonneg x])
      have hrew : (m : ℝ)⁻¹ * (vecL2Norm u * vecL2Norm x) * (2 * Real.sqrt (m : ℝ)) =
          (2 * vecL2Norm u / Real.sqrt (m : ℝ)) * vecL2Norm x := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hsp]
        rw [Real.sq_sqrt (le_of_lt hm_pos)]; ring
      exact h1.trans_eq hrew
    have hsum : (vecL2Norm u / Real.sqrt (m : ℝ)) * vecL2Norm x +
        (2 * vecL2Norm u / Real.sqrt (m : ℝ)) * vecL2Norm x =
        3 * vecL2Norm u / Real.sqrt (m : ℝ) * vecL2Norm x := by ring
    linarith only [hterm1, hterm2, hsum]
  rw [hsplit]
  exact (matOpNorm_add_le _ _).trans (add_le_add h1 hR1_op)

/-- **General Ambient-Graph Sinkhorn Scaling Theorem (Abstract Proposition A.13):**
    Under the resolvent hypotheses of `general_resolvent_bounds` plus `16 * M_inv * r_ball ≤ 1`
    (with `M_inv = 21 * j`, `r_ball = 2 * M_inv * η ≤ 1/8`), the iteration `u^{(0)} = 0`,
    `u^{(t+1)} = Φ(u^{(t)})` converges to the UNIQUE positive Sinkhorn multiplier `f = 1 + u`,
    satisfying `f ∈ [1/2, 2]^m`, `f ⊙ (K f) = 1`, and ALL five quantitative estimates of
    Proposition A.13 (`‖u‖_∞`, `‖u‖`, `|ū|`, `‖u + a‖`, `‖u + a‖_1`, `‖W - uniformProj m‖`)! -/
theorem general_sinkhorn_scaling {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK_sym : Kᵀ = K) (hK_nn : ∀ a b : Fin m, 0 ≤ K a b)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hη : 0 ≤ η)
    (hE : matOpNorm (K - uniformProj m) ≤ ε)
    (ha_inf : vecInfNorm (rowExcess K) ≤ η)
    (hj_small : 2 * (j : ℝ) * (η + 2 * ε) ≤ 1 / 2)
    (htail : Real.sqrt (m : ℝ) * (2 * ε) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 * η ≤ 1) :
    let a := rowExcess K
    let r_ball := 42 * (j : ℝ) * η
    ∃ u : Fin m → ℝ,
      Filter.Tendsto (fun t => (sinkhornIterStep K)^[t] 0) Filter.atTop (nhds u) ∧
      sinkhornIterStep K u = u ∧
      vecInfNorm u ≤ r_ball ∧
      (∀ i : Fin m, (1 / 2 : ℝ) ≤ 1 + u i ∧ 1 + u i ≤ 2) ∧
      (∀ i : Fin m, (1 + u i) * (K.mulVec (fun k => 1 + u k)) i = 1) ∧
      (∀ f : Fin m → ℝ, (∀ i, 0 < f i) → (∀ i, f i * (K.mulVec f) i = 1) → f = fun i => 1 + u i) ∧
      vecL2Norm u ≤ 4 * vecL2Norm a ∧
      (let ubar := (m : ℝ)⁻¹ * ∑ i : Fin m, u i
       let abar := (m : ℝ)⁻¹ * ∑ i : Fin m, a i
       |ubar| ≤ |abar| / 2 + (vecL2Norm u * vecL2Norm a + 2 * vecL2Norm u ^ 2) / (m : ℝ) ∧
       vecL2Norm (K.mulVec u) ≤ Real.sqrt (m : ℝ) * |ubar| + ε * vecL2Norm u ∧
       vecL2Norm (u + a) ≤ vecL2Norm (K.mulVec u) + r_ball * (vecL2Norm a + vecL2Norm (K.mulVec u)) ∧
       vecL1Norm (u + a) ≤ Real.sqrt (m : ℝ) * vecL2Norm (K.mulVec u) +
         vecL2Norm u * (vecL2Norm a + vecL2Norm (K.mulVec u))) ∧
      (let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => (1 + u i) * K i k * (1 + u k)
       matOpNorm (W - uniformProj m) ≤ 4 * ε + 3 * vecL2Norm u / Real.sqrt (m : ℝ)) := by
  intro a r_ball
  obtain ⟨_, hop_inv, _⟩ :=
    general_resolvent_bounds hm hj hK_sym hK_nn hε hε4 hη hE ha_inf hj_small htail
  obtain ⟨u, hu_lim, hu_fix, hu_ball, hf_bounds, hf_eq, hf_uniq, hlin_eq⟩ :=
    general_sinkhorn_fixed_point hm hj hK_sym hK_nn hε hε4 hη hE ha_inf hj_small htail hcontr
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  set M_inv : ℝ := 21 * (j : ℝ)
  have hr_eq : r_ball = 2 * M_inv * η := by dsimp only [r_ball, M_inv]; ring
  have hr_nn : 0 ≤ r_ball := by dsimp only [r_ball]; positivity
  have hr_le8 : r_ball ≤ 1 / 8 := by
    have h1 : 16 * M_inv * r_ball = 32 * M_inv ^ 2 * η := by rw [hr_eq]; ring
    have hM1 : 1 ≤ M_inv := by dsimp only [M_inv]; linarith
    nlinarith
  have hK_op : matOpNorm K ≤ 2 := by
    have hPi_op : matOpNorm (uniformProj m) ≤ 1 := by
      apply symm_schur_matOpNorm (by norm_num) (by ext i k; simp [uniformProj])
      intro i
      simp only [uniformProj, Matrix.of_apply, one_div, abs_inv, abs_of_pos hm_pos,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hm_pos), le_refl]
    have h1 : K = (K - uniformProj m) + uniformProj m := by abel
    rw [h1]
    exact (matOpNorm_add_le _ _).trans (by linarith)
  -- Step 4: `ℓ²` bound `vecL2Norm u ≤ 4 * vecL2Norm a`!
  have hu_l2 : vecL2Norm u ≤ 4 * vecL2Norm a := by
    have h1 : vecL2Norm u ≤ 2 * vecL2Norm (fun i => -a i - u i * (a i + (K.mulVec u) i)) := by
      conv_lhs => rw [← hu_fix]
      exact (vecL2Norm_mulVec_le (1 + K)⁻¹ _).trans
        (mul_le_mul_of_nonneg_right hop_inv (vecL2Norm_nonneg _))
    have hprod_l2 : ∀ (x y : Fin m → ℝ), vecL2Norm (fun i => x i * y i) ≤ vecInfNorm x * vecL2Norm y := by
      intro x y
      have hsq : ∑ i : Fin m, (x i * y i) ^ 2 ≤ vecInfNorm x ^ 2 * ∑ i : Fin m, y i ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
        rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs (x i)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_vecInfNorm x i) 2
      calc vecL2Norm (fun i => x i * y i) = Real.sqrt (∑ i : Fin m, (x i * y i) ^ 2) := rfl
        _ ≤ Real.sqrt (vecInfNorm x ^ 2 * ∑ i : Fin m, y i ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (vecInfNorm x ^ 2) * Real.sqrt (∑ i : Fin m, y i ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = vecInfNorm x * vecL2Norm y := by rw [Real.sqrt_sq (vecInfNorm_nonneg x)]; rfl
    have hinner_l2 : vecL2Norm (fun i => -a i - u i * (a i + (K.mulVec u) i)) ≤
        (1 + r_ball) * vecL2Norm a + 2 * r_ball * vecL2Norm u := by
      have hrew : (fun i => -a i - u i * (a i + (K.mulVec u) i)) =
          (fun i => -(a i)) + (fun i => -(u i * a i)) + (fun i => -(u i * (K.mulVec u) i)) := by
        ext i; simp only [Pi.add_apply]; ring
      rw [hrew]
      have hneg : ∀ w : Fin m → ℝ, vecL2Norm (fun i => -w i) = vecL2Norm w := fun w => by
        unfold vecL2Norm; congr 1; apply Finset.sum_congr rfl; intro i _; ring
      have hKu_l2 : vecL2Norm (K.mulVec u) ≤ 2 * vecL2Norm u :=
        (vecL2Norm_mulVec_le K u).trans (mul_le_mul_of_nonneg_right hK_op (vecL2Norm_nonneg u))
      have htri : vecL2Norm (((fun i => -(a i)) + fun i => -(u i * a i)) + fun i => -(u i * (K.mulVec u) i)) ≤
          vecL2Norm (fun i => -(a i)) + vecL2Norm (fun i => -(u i * a i)) +
          vecL2Norm (fun i => -(u i * (K.mulVec u) i)) :=
        (vecL2Norm_add_le _ _).trans (add_le_add (vecL2Norm_add_le _ _) le_rfl)
      rw [hneg, hneg, hneg] at htri
      have h1' : vecL2Norm (fun i => u i * a i) ≤ r_ball * vecL2Norm a :=
        (hprod_l2 u a).trans (mul_le_mul_of_nonneg_right hu_ball (vecL2Norm_nonneg a))
      have h2' : vecL2Norm (fun i => u i * (K.mulVec u) i) ≤ 2 * r_ball * vecL2Norm u :=
        (hprod_l2 u (K.mulVec u)).trans
          ((mul_le_mul hu_ball hKu_l2 (vecL2Norm_nonneg _) hr_nn).trans_eq (by ring))
      linarith
    have hcoef : 4 * r_ball ≤ 1 / 2 := by linarith
    nlinarith [vecL2Norm_nonneg u, vecL2Norm_nonneg a]
  -- Step 5: Average equation `2 ubar + abar + (2/m) u^T a + (1/m) u^T K u = 0`, `‖K u‖`, `‖u + a‖`, `‖u + a‖_1`!
  let ubar : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, u i
  let abar : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, a i
  have havg_eq : 2 * ubar + abar + 2 * (m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i) +
      (m : ℝ)⁻¹ * (∑ i : Fin m, u i * (K.mulVec u) i) = 0 := by
    have hsum0 : ∑ i : Fin m, (u i + (K.mulVec u) i + a i + u i * a i + u i * (K.mulVec u) i) = 0 :=
      Finset.sum_eq_zero fun i _ => by linarith [hlin_eq i]
    have h1Ku : ∑ i : Fin m, (K.mulVec u) i = ∑ i : Fin m, u i + ∑ i : Fin m, u i * a i := by
      change ∑ i : Fin m, ∑ k : Fin m, K i k * u k = _
      rw [Finset.sum_comm]
      have hsym : ∀ k i : Fin m, K i k = K k i := fun k i => congrFun (congrFun hK_sym k) i
      have hrow : ∀ k : Fin m, ∑ i : Fin m, K i k * u k = u k + u k * a k := fun k => by
        rw [← Finset.sum_mul]
        have h1 : ∑ i : Fin m, K i k = 1 + a k := by
          simp_rw [hsym k]; dsimp only [a, rowExcess]; ring
        rw [h1]; ring
      simp_rw [hrow, Finset.sum_add_distrib]
    simp_rw [Finset.sum_add_distrib] at hsum0
    rw [h1Ku] at hsum0
    dsimp only [ubar, abar]
    have hmul := congrArg (fun x => (m : ℝ)⁻¹ * x) hsum0
    simp only [mul_zero] at hmul
    linarith
  have hubar_le : |ubar| ≤ |abar| / 2 + (vecL2Norm u * vecL2Norm a + 2 * vecL2Norm u ^ 2) / (m : ℝ) := by
    have hcs_ua : |∑ i : Fin m, u i * a i| ≤ vecL2Norm u * vecL2Norm a := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun i => |u i|) (fun i => |a i|)
      simp_rw [sq_abs] at h1
      have h2 : |∑ i : Fin m, u i * a i| ≤ ∑ i : Fin m, |u i| * |a i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      have hsq : |∑ i : Fin m, u i * a i| ^ 2 ≤ (vecL2Norm u * vecL2Norm a) ^ 2 := by
        rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
        exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
      nlinarith [abs_nonneg (∑ i : Fin m, u i * a i), mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg a)]
    have hcs_uKu : |∑ i : Fin m, u i * (K.mulVec u) i| ≤ 2 * vecL2Norm u ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun i => |u i|) (fun i => |(K.mulVec u) i|)
      simp_rw [sq_abs] at h1
      have h2 : |∑ i : Fin m, u i * (K.mulVec u) i| ≤ ∑ i : Fin m, |u i| * |(K.mulVec u) i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      have hsq : |∑ i : Fin m, u i * (K.mulVec u) i| ^ 2 ≤ (vecL2Norm u * vecL2Norm (K.mulVec u)) ^ 2 := by
        rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
        exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
      have hKu := (vecL2Norm_mulVec_le K u).trans (mul_le_mul_of_nonneg_right hK_op (vecL2Norm_nonneg u))
      have h3 : |∑ i : Fin m, u i * (K.mulVec u) i| ≤ vecL2Norm u * vecL2Norm (K.mulVec u) := by
        nlinarith [abs_nonneg (∑ i : Fin m, u i * (K.mulVec u) i),
          mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg (K.mulVec u))]
      nlinarith [vecL2Norm_nonneg u]
    have hrew : ubar = -(abar / 2) - (m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i) -
        (2 * (m : ℝ))⁻¹ * (∑ i : Fin m, u i * (K.mulVec u) i) := by
      field_simp [ne_of_gt hm_pos] at havg_eq ⊢; linarith
    rw [hrew]
    have htri : |-(abar / 2) - (m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i) -
        (2 * (m : ℝ))⁻¹ * (∑ i : Fin m, u i * (K.mulVec u) i)| ≤
        |abar| / 2 + (m : ℝ)⁻¹ * |∑ i : Fin m, u i * a i| +
        (2 * (m : ℝ))⁻¹ * |∑ i : Fin m, u i * (K.mulVec u) i| := by
      have h1 := abs_sub (-(abar / 2) - (m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i))
        ((2 * (m : ℝ))⁻¹ * (∑ i : Fin m, u i * (K.mulVec u) i))
      have h2 := abs_sub (-(abar / 2)) ((m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i))
      have h2a : |-(abar / 2)| = |abar| / 2 := by
        rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2b : |(m : ℝ)⁻¹ * (∑ i : Fin m, u i * a i)| = (m : ℝ)⁻¹ * |∑ i : Fin m, u i * a i| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      have h1b : |(2 * (m : ℝ))⁻¹ * (∑ i : Fin m, u i * (K.mulVec u) i)| =
          (2 * (m : ℝ))⁻¹ * |∑ i : Fin m, u i * (K.mulVec u) i| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (m : ℝ)))]
      linarith
    have hdiv1 : (m : ℝ)⁻¹ * |∑ i : Fin m, u i * a i| ≤ (vecL2Norm u * vecL2Norm a) / (m : ℝ) := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hcs_ua (by positivity)
    have hdiv2 : (2 * (m : ℝ))⁻¹ * |∑ i : Fin m, u i * (K.mulVec u) i| ≤ (vecL2Norm u ^ 2) / (m : ℝ) := by
      rw [div_eq_inv_mul]
      have h1 := mul_le_mul_of_nonneg_left hcs_uKu (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ))⁻¹)
      have h2 : (2 * (m : ℝ))⁻¹ * (2 * vecL2Norm u ^ 2) = (m : ℝ)⁻¹ * vecL2Norm u ^ 2 := by
        field_simp [ne_of_gt hm_pos]
      exact h1.trans_eq h2
    have hdiv3 : (vecL2Norm u * vecL2Norm a + 2 * vecL2Norm u ^ 2) / (m : ℝ) =
        (vecL2Norm u * vecL2Norm a) / (m : ℝ) + 2 * ((vecL2Norm u ^ 2) / (m : ℝ)) := by ring
    rw [hdiv3]
    have hnn : 0 ≤ (vecL2Norm u ^ 2) / (m : ℝ) := div_nonneg (sq_nonneg (vecL2Norm u)) (le_of_lt hm_pos)
    linarith
  have hKu_sharp : vecL2Norm (K.mulVec u) ≤ Real.sqrt (m : ℝ) * |ubar| + ε * vecL2Norm u := by
    have hsplit : K.mulVec u = (uniformProj m).mulVec u + (K - uniformProj m).mulVec u := by
      rw [Matrix.sub_mulVec]; abel
    rw [hsplit]
    refine (vecL2Norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hconst : (uniformProj m).mulVec u = fun _ => ubar := by
        ext i; change ∑ k : Fin m, (1 / (m : ℝ)) * u k = (m : ℝ)⁻¹ * ∑ k : Fin m, u k
        rw [← Finset.mul_sum, one_div]
      rw [hconst]; unfold vecL2Norm
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs]
    · exact (vecL2Norm_mulVec_le (K - uniformProj m) u).trans
        (mul_le_mul_of_nonneg_right hE (vecL2Norm_nonneg u))
  have hua_l2 : vecL2Norm (u + a) ≤ vecL2Norm (K.mulVec u) + r_ball * (vecL2Norm a + vecL2Norm (K.mulVec u)) := by
    have hrew : u + a = (fun i => -(K.mulVec u) i) + (fun i => -(u i * (a i + (K.mulVec u) i))) := by
      ext i; simp only [Pi.add_apply]; linarith [hlin_eq i]
    rw [hrew]
    have hneg : ∀ w : Fin m → ℝ, vecL2Norm (fun i => -w i) = vecL2Norm w := fun w => by
      unfold vecL2Norm; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    refine (vecL2Norm_add_le _ _).trans ?_
    rw [hneg, hneg]
    have hprod_l2 : vecL2Norm (fun i => u i * (a i + (K.mulVec u) i)) ≤
        r_ball * vecL2Norm (a + K.mulVec u) := by
      have hsq : ∑ i : Fin m, (u i * (a i + (K.mulVec u) i)) ^ 2 ≤
          r_ball ^ 2 * ∑ i : Fin m, (a i + (K.mulVec u) i) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
        rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs (u i)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_le_vecInfNorm u i).trans hu_ball) 2
      calc vecL2Norm (fun i => u i * (a i + (K.mulVec u) i))
          ≤ Real.sqrt (r_ball ^ 2 * ∑ i : Fin m, (a i + (K.mulVec u) i) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = r_ball * vecL2Norm (a + K.mulVec u) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_nn]; rfl
    have hsum := vecL2Norm_add_le a (K.mulVec u)
    nlinarith
  have hua_l1 : vecL1Norm (u + a) ≤ Real.sqrt (m : ℝ) * vecL2Norm (K.mulVec u) +
      vecL2Norm u * (vecL2Norm a + vecL2Norm (K.mulVec u)) := by
    have hpt : ∀ i : Fin m, |(u + a) i| ≤ |(K.mulVec u) i| + |u i| * |(a + K.mulVec u) i| := fun i => by
      have h1 : (u + a) i = -(K.mulVec u) i - u i * (a i + (K.mulVec u) i) := by
        simp only [Pi.add_apply]; linarith [hlin_eq i]
      rw [h1]
      exact (abs_sub _ _).trans (by rw [abs_neg, abs_mul]; rfl)
    calc vecL1Norm (u + a)
        ≤ ∑ i : Fin m, (|(K.mulVec u) i| + |u i| * |(a + K.mulVec u) i|) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = vecL1Norm (K.mulVec u) + ∑ i : Fin m, |u i| * |(a + K.mulVec u) i| := Finset.sum_add_distrib
      _ ≤ Real.sqrt (m : ℝ) * vecL2Norm (K.mulVec u) + vecL2Norm u * vecL2Norm (a + K.mulVec u) := by
          refine add_le_add (vecL1Norm_le_sqrt_mul_vecL2Norm _) ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
            (fun i => |u i|) (fun i => |(a + K.mulVec u) i|)
          simp_rw [sq_abs] at hcs
          have hnn : 0 ≤ ∑ i : Fin m, |u i| * |(a + K.mulVec u) i| :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
          have hsq : (∑ i : Fin m, |u i| * |(a + K.mulVec u) i|) ^ 2 ≤
              (vecL2Norm u * vecL2Norm (a + K.mulVec u)) ^ 2 := by
            rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]; exact hcs
          nlinarith [mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg (a + K.mulVec u))]
      _ ≤ Real.sqrt (m : ℝ) * vecL2Norm (K.mulVec u) +
          vecL2Norm u * (vecL2Norm a + vecL2Norm (K.mulVec u)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (vecL2Norm_add_le a (K.mulVec u)) (vecL2Norm_nonneg u))
  -- Step 6: Spectral norm `‖W - uniformProj m‖ ≤ 4 ε + 3 ‖u‖ / √m`!
  have hW_op := general_sinkhorn_W_opNorm hm hε hE hf_bounds
  exact ⟨u, hu_lim, hu_fix, hu_ball, hf_bounds, hf_eq, hf_uniq, hu_l2,
    ⟨hubar_le, hKu_sharp, hua_l2, hua_l1⟩, hW_op⟩

/-! ### Part 4: Ambient Graph `G_x = A_{-x} + P_x`, Lemma A.12, Proposition A.13, and Lemma A.14 -/

/-- Canonical embedding `Fin (N - 1) ↪ Fin N` skipping root vertex `x` (when `1 ≤ N`). -/
def offRoot {N : ℕ} (hN : 1 ≤ N) (x : Fin N) (k : Fin (N - 1)) : Fin N :=
  let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
  e ((e.symm x).succAbove k)

lemma offRoot_ne {N : ℕ} (hN : 1 ≤ N) (x : Fin N) (k : Fin (N - 1)) : offRoot hN x k ≠ x := by
  unfold offRoot
  intro h
  have := (finCongr (Nat.sub_add_cancel hN)).injective
    (h.trans ((finCongr (Nat.sub_add_cancel hN)).apply_symm_apply x).symm)
  exact Fin.succAbove_ne _ k this

lemma offRoot_injective {N : ℕ} (hN : 1 ≤ N) (x : Fin N) : Function.Injective (offRoot hN x) := by
  intro k₁ k₂ h
  unfold offRoot at h
  exact Fin.succAbove_right_injective ((finCongr (Nat.sub_add_cancel hN)).injective h)

lemma offRoot_surj_ne {N : ℕ} (hN : 1 ≤ N) (x y : Fin N) (hyx : y ≠ x) :
    ∃ k : Fin (N - 1), offRoot hN x k = y := by
  let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
  have hne : e.symm y ≠ e.symm x := fun h => hyx (e.symm.injective h)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  refine ⟨k, ?_⟩
  change e ((e.symm x).succAbove k) = y
  rw [hk, e.apply_symm_apply]

lemma sum_offRoot_eq_sum_erase {N : ℕ} (hN : 1 ≤ N) (x : Fin N) (g : Fin N → ℝ) :
    ∑ k : Fin (N - 1), g (offRoot hN x k) = ∑ y ∈ Finset.univ.erase x, g y := by
  refine Finset.sum_bij (fun k _ => offRoot hN x k)
    (fun k _ => Finset.mem_erase.mpr ⟨offRoot_ne hN x k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => offRoot_injective hN x h)
    (fun y hy => by
      obtain ⟨k, hk⟩ := offRoot_surj_ne hN x y (Finset.ne_of_mem_erase hy)
      exact ⟨k, Finset.mem_univ _, hk⟩)
    (fun _ _ => rfl)

/-- The link-matching adjacency indicator `P_x(u, v) ∈ {0, 1}` on `Fin N`: `1` iff `{x, u, v} ∈ P.1`. -/
def linkMatEntry {N i : ℕ} (P : PackingLevel N i) (x u v : Fin N) : ℝ :=
  if (linkMatching N P.1 x).Adj u v then 1 else 0

lemma linkMatEntry_symm {N i : ℕ} (P : PackingLevel N i) (x u v : Fin N) :
    linkMatEntry P x u v = linkMatEntry P x v u := by
  unfold linkMatEntry; simp [SimpleGraph.adj_comm]

lemma linkMatEntry_nonneg {N i : ℕ} (P : PackingLevel N i) (x u v : Fin N) :
    0 ≤ linkMatEntry P x u v := by
  unfold linkMatEntry; split_ifs <;> norm_num

/-- Row sum of `P_x` at `u ≠ x`: `1` if `u ∈ S_x` (i.e. `¬(leaveGraph N P.1).Adj x u`), `0` if `u ∈ U_x`! -/
lemma linkMatEntry_row_sum {N i : ℕ} (P : PackingLevel N i) {x u : Fin N} (hux : u ≠ x) :
    ∑ v : Fin N, linkMatEntry P x u v = if (leaveGraph N P.1).Adj x u then 0 else 1 := by
  by_cases hadj : (leaveGraph N P.1).Adj x u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
    apply Finset.sum_eq_zero; intro v _
    unfold linkMatEntry
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hadj.2 {x, u, v} h.2.2.2 ⟨by simp, by simp⟩)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hadj)]
    -- Since `u ≠ x` and `¬Adj x u`, there exists a unique block `{x, u, m} ∈ P.1`!
    have hex : ∃ B ∈ P.1, x ∈ B ∧ u ∈ B := by
      by_contra hnone; push Not at hnone
      exact hadj ⟨hux.symm, fun B hB ⟨hxB, huB⟩ => hnone B hB hxB huB⟩
    obtain ⟨B, hBP, hxB, huB⟩ := hex
    obtain ⟨a, b, c, hab, hac, hbc, hBeq⟩ := Finset.card_eq_three.mp (P.2.1.1 B hBP)
    have hex_m : ∃ m : Fin N, (linkMatching N P.1 x).Adj u m := by
      have hx' : x ∈ ({a, b, c} : Finset (Fin N)) := hBeq ▸ hxB
      have hu' : u ∈ ({a, b, c} : Finset (Fin N)) := hBeq ▸ huB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hu'
      rcases hx' with hx' | hx' | hx' <;> rcases hu' with hu' | hu' | hu'
      · rw [hx', hu'] at hux; exact (hux rfl).elim
      · rw [hx', hu']; exact ⟨c, hbc, hab.symm, hac.symm, hBeq ▸ hBP⟩
      · rw [hx', hu']; refine ⟨b, hbc.symm, hac.symm, hab.symm, ?_⟩
        have hs : ({a, c, b} : Finset (Fin N)) = {a, b, c} := by ext w; simp; tauto
        rw [hs, ← hBeq]; exact hBP
      · rw [hx', hu']; refine ⟨c, hac, hab, hbc.symm, ?_⟩
        have hs : ({b, a, c} : Finset (Fin N)) = {a, b, c} := by ext w; simp; tauto
        rw [hs, ← hBeq]; exact hBP
      · rw [hx', hu'] at hux; exact (hux rfl).elim
      · rw [hx', hu']; refine ⟨a, hac.symm, hbc.symm, hab, ?_⟩
        have hs : ({b, c, a} : Finset (Fin N)) = {a, b, c} := by ext w; simp; tauto
        rw [hs, ← hBeq]; exact hBP
      · rw [hx', hu']; refine ⟨b, hab, hac, hbc, ?_⟩
        have hs : ({c, a, b} : Finset (Fin N)) = {a, b, c} := by ext w; simp; tauto
        rw [hs, ← hBeq]; exact hBP
      · rw [hx', hu']; refine ⟨a, hab.symm, hbc, hac, ?_⟩
        have hs : ({c, b, a} : Finset (Fin N)) = {a, b, c} := by ext w; simp; tauto
        rw [hs, ← hBeq]; exact hBP
      · rw [hx', hu'] at hux; exact (hux rfl).elim
    obtain ⟨m, hm⟩ := hex_m
    rw [Finset.sum_eq_single m]
    · unfold linkMatEntry; exact ite_eq_left_of_eq_true _ _ (eq_true hm)
    · intro v _ hvm; unfold linkMatEntry
      exact ite_eq_right_of_eq_false _ _ (eq_false fun hv =>
        hvm (linkMatching_unique_neighbor P.2.1 hv hm))
    · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Ambient graph `G_x = A_{-x} + P_x` on `Fin (N - 1)` (indexed via `offRoot hN x`). -/
def ambientGraphMat {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun a b =>
    leaveAdj P (offRoot hN x a) (offRoot hN x b) +
    linkMatEntry P x (offRoot hN x a) (offRoot hN x b)

/-- Normalized ambient kernel `K_x = G_x / h` on `Fin (N - 1)`. -/
noncomputable def ambientKernel {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  h⁻¹ • ambientGraphMat hN P x

/-- Root-free leave kernel `K^0 = A / h` on `Fin N`. -/
noncomputable def rootFreeKernel {N i : ℕ} (P : PackingLevel N i) (h : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  h⁻¹ • Matrix.of (leaveAdj P)

lemma ambientKernel_symm {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ) :
    (ambientKernel hN P x h)ᵀ = ambientKernel hN P x h := by
  ext a b
  simp [ambientKernel, ambientGraphMat, leaveAdj_symm, linkMatEntry_symm]

lemma ambientKernel_nonneg {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) {h : ℝ}
    (hh : 0 ≤ h) (a b : Fin (N - 1)) : 0 ≤ ambientKernel hN P x h a b := by
  simp only [ambientKernel, Matrix.smul_apply, smul_eq_mul, ambientGraphMat, Matrix.of_apply]
  exact mul_nonneg (inv_nonneg.mpr hh) (add_nonneg (leaveAdj_nonneg P _ _) (linkMatEntry_nonneg P x _ _))

/-- Exact row-excess formula (`eq:app-ax-delta`):
    `a_{x, y} = (d_y - h + 1_{y ∈ S_x} - A_{xy}) / h`! -/
lemma ambientKernel_rowExcess {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (a : Fin (N - 1)) :
    let y := offRoot hN x a
    rowExcess (ambientKernel hN P x h) a =
      (((leaveGraph N P.1).degree y : ℝ) - h +
        (if (leaveGraph N P.1).Adj x y then 0 else 1) - leaveAdj P x y) / h := by
  intro y
  unfold rowExcess ambientKernel ambientGraphMat
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_offRoot_eq_sum_erase hN x (fun z => leaveAdj P y z),
      sum_offRoot_eq_sum_erase hN x (fun z => linkMatEntry P x y z)]
  have h1 : ∑ z ∈ Finset.univ.erase x, leaveAdj P y z =
      ((leaveGraph N P.1).degree y : ℝ) - leaveAdj P x y := by
    have hfull := leaveAdj_row_sum P y
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), leaveAdj_symm P y x] at hfull
    linarith
  have h2 : ∑ z ∈ Finset.univ.erase x, linkMatEntry P x y z =
      if (leaveGraph N P.1).Adj x y then 0 else 1 := by
    have hfull := linkMatEntry_row_sum P (offRoot_ne hN x a)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at hfull
    have hx0 : linkMatEntry P x y x = 0 := by
      unfold linkMatEntry; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2.2.1 rfl)]
    rw [hx0, add_zero] at hfull; exact hfull
  rw [h1, h2]
  field_simp [ne_of_gt hh]; ring

private lemma ambientKernel_M1_opNorm {N i : ℕ} (hN1 : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h B : ℝ} (hB : 0 ≤ B)
    (hspec : matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N) ≤ B) :
    matOpNorm (Matrix.of fun a b : Fin (N - 1) =>
      leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) - h / (N : ℝ)) ≤ B := by
  let M1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Matrix.of fun a b => leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) - h / (N : ℝ)
  change matOpNorm M1 ≤ B
  rw [matOpNorm_eq_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun w => ?_
  let v : Fin (N - 1) → ℝ := fun b => w b
  have hw_eq : ‖w‖ = vecL2Norm v := (vecL2Norm_eq_euclid v).symm
  have hMw_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M1 w‖ = vecL2Norm (M1.mulVec v) :=
    (vecL2Norm_eq_euclid (M1.mulVec v)).symm
  rw [hw_eq, hMw_eq]
  let v' : Fin N → ℝ := fun u =>
    if hu : u = x then 0 else v (offRoot_surj_ne hN1 x u hu).choose
  have hv'_off : ∀ b : Fin (N - 1), v' (offRoot hN1 x b) = v b := fun b => by
    dsimp only [v']
    rw [dite_eq_right_of_eq_false (eq_false (offRoot_ne hN1 x b))]
    congr 1; exact offRoot_injective hN1 x (offRoot_surj_ne hN1 x (offRoot hN1 x b) (offRoot_ne hN1 x b)).choose_spec
  have hv'_norm : vecL2Norm v' = vecL2Norm v := by
    unfold vecL2Norm; congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have hx0 : v' x = 0 := by dsimp only [v']; exact dite_eq_left_of_eq_true (eq_true rfl)
    rw [hx0, zero_pow (by norm_num), add_zero, ← sum_offRoot_eq_sum_erase hN1 x (fun u => v' u ^ 2)]
    apply Finset.sum_congr rfl; intro b _; rw [hv'_off b]
  have hmul_eq : ∀ a : Fin (N - 1), (M1.mulVec v) a =
      ((Matrix.of (leaveAdj P) - h • uniformProj N).mulVec v') (offRoot hN1 x a) := fun a => by
    change ∑ b : Fin (N - 1), (leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) - h / (N : ℝ)) * v b =
      ∑ u : Fin N, (leaveAdj P (offRoot hN1 x a) u - h * (1 / (N : ℝ))) * v' u
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have hx0 : v' x = 0 := by dsimp only [v']; exact dite_eq_left_of_eq_true (eq_true rfl)
    rw [hx0, mul_zero, add_zero, ← sum_offRoot_eq_sum_erase hN1 x]
    apply Finset.sum_congr rfl; intro b _; rw [hv'_off b]; ring
  have hle : vecL2Norm (M1.mulVec v) ≤ vecL2Norm ((Matrix.of (leaveAdj P) - h • uniformProj N).mulVec v') := by
    unfold vecL2Norm; apply Real.sqrt_le_sqrt
    simp_rw [hmul_eq]
    rw [sum_offRoot_eq_sum_erase hN1 x (fun u => ((Matrix.of (leaveAdj P) - h • uniformProj N).mulVec v') u ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  calc vecL2Norm (M1.mulVec v)
      ≤ vecL2Norm ((Matrix.of (leaveAdj P) - h • uniformProj N).mulVec v') := hle
    _ ≤ matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N) * vecL2Norm v' := vecL2Norm_mulVec_le _ _
    _ ≤ B * vecL2Norm v := by
        rw [hv'_norm]; exact mul_le_mul_of_nonneg_right hspec (vecL2Norm_nonneg v)

/-- Spectral norm of `ambientKernel - uniformProj (N - 1)` on any configuration with
    `‖A - h Π‖ ≤ C_spec √h`: bounded by `(scale * cSpecConst + 3) / √h`! -/
lemma ambientKernel_spec_bound {N i : ℕ} (hN : 100 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ (N : ℝ)) (hscale : 1 ≤ scale)
    (hspec : matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N) ≤ scale * cSpecConst * Real.sqrt h) :
    matOpNorm (ambientKernel (by omega) P x h - uniformProj (N - 1)) ≤
      (scale * cSpecConst + 3) / Real.sqrt h := by
  have hN1 : 1 ≤ N := by omega
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by linarith only [hh]
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  -- Split `K_x - Π_L = h⁻¹ (A_{-x} - (h/N) J_L) + h⁻¹ P_x + (1/N - 1/L) J_L`!
  let M1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Matrix.of fun a b => leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) - h / (N : ℝ)
  let M2 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Matrix.of fun a b => linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b)
  let M3 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    ((1 / (N : ℝ)) - 1 / ((N - 1 : ℕ) : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))
  have hdecomp : ambientKernel hN1 P x h - uniformProj (N - 1) = (h⁻¹ • M1 + h⁻¹ • M2) + M3 := by
    ext a b
    simp only [ambientKernel, ambientGraphMat, uniformProj, M1, M2, M3,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [ne_of_gt hh_pos, ne_of_gt hN_pos, ne_of_gt hL_pos]; ring
  have hM1 : matOpNorm M1 ≤ scale * cSpecConst * Real.sqrt h :=
    ambientKernel_M1_opNorm hN1 P x (by positivity [cSpecConst_pos]) hspec
  have hM2 : matOpNorm M2 ≤ 1 := by
    apply symm_schur_matOpNorm (by norm_num) (by ext a b; simp [M2, linkMatEntry_symm])
    intro a
    have hnn : ∑ b : Fin (N - 1), |M2 a b| = ∑ b : Fin (N - 1), linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b) :=
      Finset.sum_congr rfl fun b _ => abs_of_nonneg (linkMatEntry_nonneg P x _ _)
    rw [hnn, sum_offRoot_eq_sum_erase hN1 x]
    have hfull := linkMatEntry_row_sum P (offRoot_ne hN1 x a)
    have hle : ∑ z ∈ Finset.univ.erase x, linkMatEntry P x (offRoot hN1 x a) z ≤
        ∑ z : Fin N, linkMatEntry P x (offRoot hN1 x a) z :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => linkMatEntry_nonneg P x _ _
    rw [hfull] at hle; split_ifs at hle <;> linarith only [hle]
  have hM3 : matOpNorm M3 ≤ 1 / Real.sqrt h := by
    have hrow : |1 / (N : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)| * ((N - 1 : ℕ) : ℝ) = 1 / (N : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
      rw [hcast]
      have h1 : (N : ℝ) - 1 ≠ 0 := by linarith only [hN100]
      have hprod_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith only [hN100]
      have hneg : 1 / (N : ℝ) - 1 / ((N : ℝ) - 1) = -1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
        field_simp [ne_of_gt hN_pos, h1]; ring
      rw [hneg, abs_div, abs_neg, abs_one, abs_of_pos hprod_pos]
      field_simp [ne_of_gt hN_pos, h1]
    have hschur : matOpNorm M3 ≤ 1 / (N : ℝ) := by
      apply symm_schur_matOpNorm (by positivity) (by ext a b; simp [M3])
      intro a
      simp only [M3, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm, hrow]
    have hsh_le : Real.sqrt h ≤ (N : ℝ) := by
      have h1 : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
      have hsq := Real.sq_sqrt (le_of_lt hh_pos)
      nlinarith only [h1, hsq, hh_le]
    exact hschur.trans (one_div_le_one_div_of_le hsh_pos hsh_le)
  rw [hdecomp]
  have htri : matOpNorm ((h⁻¹ • M1 + h⁻¹ • M2) + M3) ≤
      matOpNorm (h⁻¹ • M1) + matOpNorm (h⁻¹ • M2) + matOpNorm M3 :=
    (matOpNorm_add_le (h⁻¹ • M1 + h⁻¹ • M2) M3).trans
      (add_le_add (matOpNorm_add_le (h⁻¹ • M1) (h⁻¹ • M2)) le_rfl)
  rw [matOpNorm_smul, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)] at htri
  have h1 : h⁻¹ * matOpNorm M1 ≤ scale * cSpecConst / Real.sqrt h := by
    calc h⁻¹ * matOpNorm M1 ≤ h⁻¹ * (scale * cSpecConst * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ = scale * cSpecConst / Real.sqrt h := by
          field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
          rw [Real.sq_sqrt (le_of_lt hh_pos)]; ring
  have h2 : h⁻¹ * matOpNorm M2 ≤ 1 / Real.sqrt h := by
    have hle : h⁻¹ ≤ 1 / Real.sqrt h := by
      rw [one_div, inv_le_inv₀ hh_pos hsh_pos]
      have h1' : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
      have hsq := Real.sq_sqrt (le_of_lt hh_pos)
      nlinarith only [h1', hsq]
    calc h⁻¹ * matOpNorm M2 ≤ h⁻¹ * 1 := mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ ≤ 1 / Real.sqrt h := by linarith only [hle]
  have hsum : scale * cSpecConst / Real.sqrt h + 1 / Real.sqrt h + 1 / Real.sqrt h ≤
      (scale * cSpecConst + 3) / Real.sqrt h := by
    have hnn : (0 : ℝ) ≤ 1 / Real.sqrt h := div_nonneg (by norm_num) (le_of_lt hsh_pos)
    have hrew : (scale * cSpecConst + 3) / Real.sqrt h =
        scale * cSpecConst / Real.sqrt h + 3 * (1 / Real.sqrt h) := by ring
    linarith only [hnn, hrew]
  linarith only [htri, h1, h2, hM3, hsum]

private lemma prop_A13_kernel_prep {N i : ℕ} (hN : 100 ≤ N)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ (N : ℝ)) (hscale : 1 ≤ scale)
    {P : PackingLevel N i} (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (x : Fin N) :
    let Kx := ambientKernel (by omega) P x h
    let ax := rowExcess Kx
    let C3 := scale * cSpecConst + 3
    let ε := C3 / Real.sqrt h
    let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
    let δ_off : Fin (N - 1) → ℝ := fun a =>
      (((leaveGraph N P.1).degree (offRoot (by omega) x a) : ℝ) - h) / h
    matOpNorm (Kx - uniformProj (N - 1)) ≤ ε ∧
    vecInfNorm ax ≤ η ∧
    vecL2Norm ax ≤ C3 * Real.sqrt ((N : ℝ) / h) ∧
    vecL2Norm (ax - δ_off) ≤ Real.sqrt (N : ℝ) / h ∧
    vecL1Norm (ax - δ_off) ≤ (N : ℝ) / h ∧
    |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), ax a| ≤ 16 / h := by
  intro Kx ax C3 ε η δ_off
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ N - 1 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hL1
  have hL_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hh_pos : 0 < h := by linarith
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hA_eq : leaveAdjMat ((packingLevelEquivColoredZero N i) P) = Matrix.of (leaveAdj P) := by
    ext a b; simp only [Matrix.of_apply]; exact (leaveAdj_eq_leaveAdjMat P a b).symm
  have hspec_A : matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N) ≤ scale * cSpecConst * Real.sqrt h := by
    have := hT.2.1; rwa [hA_eq] at this
  have hE : matOpNorm (Kx - uniformProj (N - 1)) ≤ ε :=
    ambientKernel_spec_bound hN P x hh hh_le hscale hspec_A
  have hax_diff : ∀ a : Fin (N - 1), |ax a - δ_off a| ≤ 1 / h := fun a => by
    have hrow := ambientKernel_rowExcess hN1 P x hh_pos a
    dsimp only [ax, δ_off]
    rw [hrow]
    have hsub : (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h +
        (if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then 0 else 1) -
        leaveAdj P x (offRoot hN1 x a)) / h -
        (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h) / h =
        ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then 0 else 1) -
          leaveAdj P x (offRoot hN1 x a)) / h := by ring
    rw [hsub, abs_div, abs_of_pos hh_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hh_pos)
    unfold leaveAdj; split_ifs <;> norm_num
  have ha_inf : vecInfNorm ax ≤ η := by
    refine vecInfNorm_le (by dsimp only [η]; positivity [kDegConst_pos_local]) fun a => ?_
    have h1 := hT.1 (offRoot hN1 x a)
    have hδ : |δ_off a| ≤ scale * kDegConst * Real.sqrt (Real.log (N : ℝ) / h) := by
      dsimp only [δ_off]
      rw [abs_div, abs_of_pos hh_pos]
      calc |((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h| / h
          ≤ scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) / h :=
            div_le_div_of_nonneg_right h1 (le_of_lt hh_pos)
        _ = scale * kDegConst * Real.sqrt (Real.log (N : ℝ) / h) := by
            rw [Real.sqrt_mul (le_of_lt hh_pos), Real.sqrt_div (by linarith)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hh_pos)]
    have hinv_h : 1 / h ≤ Real.sqrt (Real.log (N : ℝ) / h) := by
      have h1 : 1 / h ≤ 1 / Real.sqrt h := by
        rw [one_div, one_div, inv_le_inv₀ hh_pos hsh_pos]
        have : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
        nlinarith [Real.sq_sqrt (le_of_lt hh_pos)]
      have h2 : 1 / Real.sqrt h ≤ Real.sqrt (Real.log (N : ℝ) / h) := by
        rw [Real.sqrt_div (by linarith)]
        apply div_le_div_of_nonneg_right _ (le_of_lt hsh_pos)
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogN_ge1
      linarith
    have htri : |ax a| ≤ |δ_off a| + |ax a - δ_off a| := by
      have := abs_add_le (δ_off a) (ax a - δ_off a); simpa using this
    dsimp only [η]; linarith [hax_diff a]
  have hδ_l2 : vecL2Norm δ_off ≤ scale * cSpecConst * Real.sqrt ((N : ℝ) / h) := by
    have hsq : ∑ a : Fin (N - 1), δ_off a ^ 2 ≤ (scale * cSpecConst) ^ 2 * ((N : ℝ) / h) := by
      calc ∑ a : Fin (N - 1), δ_off a ^ 2
          = (h ^ 2)⁻¹ * ∑ a : Fin (N - 1), (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            dsimp only [δ_off]; rw [div_pow]; ring
        _ ≤ (h ^ 2)⁻¹ * ∑ v : Fin N, (((leaveGraph N P.1).degree v : ℝ) - h) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [sum_offRoot_eq_sum_erase hN1 x (fun v => (((leaveGraph N P.1).degree v : ℝ) - h) ^ 2)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ (h ^ 2)⁻¹ * ((scale * cSpecConst) ^ 2 * (N : ℝ) * h) :=
            mul_le_mul_of_nonneg_left hT.2.2.1 (by positivity)
        _ = (scale * cSpecConst) ^ 2 * ((N : ℝ) / h) := by field_simp [ne_of_gt hh_pos]
    calc vecL2Norm δ_off ≤ Real.sqrt ((scale * cSpecConst) ^ 2 * ((N : ℝ) / h)) := Real.sqrt_le_sqrt hsq
      _ = scale * cSpecConst * Real.sqrt ((N : ℝ) / h) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [cSpecConst_pos])]
  have hdiff_l2 : vecL2Norm (ax - δ_off) ≤ Real.sqrt (N : ℝ) / h := by
    have hsq : ∑ a : Fin (N - 1), (ax a - δ_off a) ^ 2 ≤ (N : ℝ) / h ^ 2 := by
      calc ∑ a : Fin (N - 1), (ax a - δ_off a) ^ 2
          ≤ ∑ _a : Fin (N - 1), (1 / h) ^ 2 := Finset.sum_le_sum fun a _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hax_diff a) 2
        _ = ((N - 1 : ℕ) : ℝ) / h ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
        _ ≤ (N : ℝ) / h ^ 2 := div_le_div_of_nonneg_right hL_le (sq_nonneg h)
    calc vecL2Norm (ax - δ_off) ≤ Real.sqrt ((N : ℝ) / h ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (N : ℝ) / h := by rw [Real.sqrt_div (le_of_lt hN_pos), Real.sqrt_sq (le_of_lt hh_pos)]
  have hdiff_l1 : vecL1Norm (ax - δ_off) ≤ (N : ℝ) / h := by
    unfold vecL1Norm
    calc ∑ a : Fin (N - 1), |(ax - δ_off) a| ≤ ∑ _a : Fin (N - 1), (1 / h) :=
          Finset.sum_le_sum fun a _ => hax_diff a
      _ = ((N - 1 : ℕ) : ℝ) / h := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, div_eq_mul_inv]
      _ ≤ (N : ℝ) / h := div_le_div_of_nonneg_right hL_le (le_of_lt hh_pos)
  have ha_l2 : vecL2Norm ax ≤ C3 * Real.sqrt ((N : ℝ) / h) := by
    have hrew : ax = δ_off + (ax - δ_off) := by abel
    rw [hrew]
    have h1 : Real.sqrt (N : ℝ) / h ≤ Real.sqrt ((N : ℝ) / h) := by
      rw [Real.sqrt_div (le_of_lt hN_pos)]
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsh_pos
      have : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
      nlinarith [Real.sq_sqrt (le_of_lt hh_pos)]
    dsimp only [C3]
    exact (vecL2Norm_add_le _ _).trans (by linarith [Real.sqrt_nonneg ((N : ℝ) / h)])
  have habar_le : |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), ax a| ≤ 16 / h := by
    have hsum_ax : |∑ a : Fin (N - 1), ax a| ≤ 8 * (N : ℝ) / h := by
      have h1 : ∑ a : Fin (N - 1), ax a =
          ((∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h) +
            (h - ((leaveGraph N P.1).degree x : ℝ)) +
            ∑ a : Fin (N - 1), ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) -
              leaveAdj P x (offRoot hN1 x a))) / h := by
        have hrow := fun a => ambientKernel_rowExcess hN1 P x hh_pos a
        dsimp only at hrow
        dsimp only [ax, Kx]
        simp_rw [hrow]
        rw [← Finset.sum_div]
        congr 1
        have hsplit : ∑ a : Fin (N - 1), (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h +
            (if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then 0 else 1) -
            leaveAdj P x (offRoot hN1 x a)) =
            (∑ a : Fin (N - 1), (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h)) +
            ∑ a : Fin (N - 1), ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then 0 else 1) -
              leaveAdj P x (offRoot hN1 x a)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring
        rw [hsplit, sum_offRoot_eq_sum_erase hN1 x (fun y => ((leaveGraph N P.1).degree y : ℝ) - h)]
        have herase : ∑ y ∈ Finset.univ.erase x, (((leaveGraph N P.1).degree y : ℝ) - h) =
            (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h) +
            (h - ((leaveGraph N P.1).degree x : ℝ)) := by
          have hfull : ∑ v : Fin N, (((leaveGraph N P.1).degree v : ℝ) - h) =
              ∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at hfull
          linarith
        rw [herase]
      rw [h1, abs_div, abs_of_pos hh_pos]
      apply div_le_div_of_nonneg_right _ (le_of_lt hh_pos)
      have hdx : |h - ((leaveGraph N P.1).degree x : ℝ)| ≤ h := by
        rw [abs_sub_comm]; exact (hT.1 x).trans hdeg_small
      have hrem : |∑ a : Fin (N - 1), ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) -
          leaveAdj P x (offRoot hN1 x a))| ≤ (N : ℝ) := by
        calc |∑ a : Fin (N - 1), _| ≤ ∑ a : Fin (N - 1), |((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) -
              leaveAdj P x (offRoot hN1 x a))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin (N - 1), (1 : ℝ) := Finset.sum_le_sum fun a _ => by
              unfold leaveAdj; split_ifs <;> norm_num
          _ = ((N - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ ≤ (N : ℝ) := hL_le
      have htri : |(∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h) +
            (h - ((leaveGraph N P.1).degree x : ℝ)) +
            (∑ a : Fin (N - 1), ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) -
              leaveAdj P x (offRoot hN1 x a)))| ≤
          |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| +
          |h - ((leaveGraph N P.1).degree x : ℝ)| +
          |∑ a : Fin (N - 1), ((if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) -
            leaveAdj P x (offRoot hN1 x a))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, hdeg_sum_tot, hdx, hrem, hh, hh_le, hN100]
    have hL_ge : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN1, Nat.cast_one]; linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    calc ((N - 1 : ℕ) : ℝ)⁻¹ * |∑ a : Fin (N - 1), ax a|
        ≤ ((N : ℝ) / 2)⁻¹ * (8 * (N : ℝ) / h) :=
          mul_le_mul (inv_anti₀ (by positivity) hL_ge) hsum_ax (abs_nonneg _) (by positivity)
      _ = 16 / h := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
  exact ⟨hE, ha_inf, ha_l2, hdiff_l2, hdiff_l1, habar_le⟩

/-- **Lemma A.12 (`lem:app-inv-sup`) + Proposition A.13 (`prop:app-scaling`) on `TypicalEvent`:**
    Instantiates `general_resolvent_bounds` and `general_sinkhorn_scaling` to the ambient graph
    `K_x = (A_{-x} + P_x) / h` on ANY typical packing (`TypicalEvent h scale P`) with total degree
    within `6` of `N * h` (exact `= 0` on `Ω_i`, exact `= 6` on `Ω_{i+1}`!). -/
theorem prop_A13_ambient_sinkhorn {N i j : ℕ} (hN : 100 ≤ N) (hj : 1 ≤ j)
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
    let Kx := ambientKernel (by omega) P x h
    let ax := rowExcess Kx
    let C3 := scale * cSpecConst + 3
    let ε := C3 / Real.sqrt h
    let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
    let δ_off : Fin (N - 1) → ℝ := fun a =>
      (((leaveGraph N P.1).degree (offRoot (by omega) x a) : ℝ) - h) / h
    -- Lemma A.12(i)-(ii):
    matOpNorm (Kx - uniformProj (N - 1)) ≤ ε ∧
    vecInfNorm ax ≤ η ∧
    vecL2Norm ax ≤ C3 * Real.sqrt ((N : ℝ) / h) ∧
    IsUnit (1 + Kx).det ∧
    matOpNorm (1 + Kx)⁻¹ ≤ 2 ∧
    matInfNorm (1 + Kx)⁻¹ ≤ 21 * (j : ℝ) ∧
    -- Proposition A.13:
    ∃ u : Fin (N - 1) → ℝ,
      Filter.Tendsto (fun t => (sinkhornIterStep Kx)^[t] 0) Filter.atTop (nhds u) ∧
      sinkhornIterStep Kx u = u ∧
      vecInfNorm u ≤ 42 * (j : ℝ) * η ∧
      (∀ a : Fin (N - 1), (1 / 2 : ℝ) ≤ 1 + u a ∧ 1 + u a ≤ 2) ∧
      (∀ a : Fin (N - 1), (1 + u a) * (Kx.mulVec (fun b => 1 + u b)) a = 1) ∧
      (∀ f : Fin (N - 1) → ℝ, (∀ a, 0 < f a) → (∀ a, f a * (Kx.mulVec f) a = 1) → f = fun a => 1 + u a) ∧
      vecL2Norm u ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) ∧
      vecL2Norm (u + δ_off) ≤
        (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (N : ℝ) / h ∧
      vecL1Norm (u + δ_off) ≤ 500 * C3 ^ 3 * (N : ℝ) / h ∧
      (let Wx : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
          Matrix.of fun a b => (1 + u a) * Kx a b * (1 + u b)
       matOpNorm (Wx - uniformProj (N - 1)) ≤ 28 * C3 / Real.sqrt h) := by
  intro Kx ax C3 ε η δ_off
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ N - 1 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hC3_ge3 : 3 ≤ C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  obtain ⟨hE, ha_inf, ha_l2, hdiff_l2, hdiff_l1, habar_le⟩ :=
    prop_A13_kernel_prep hN hh hh_le hscale hT hdeg_sum_tot hdeg_small x
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity [kDegConst_pos_local]
  obtain ⟨hunit, hop_inv, hinf_inv⟩ := general_resolvent_bounds hL1 hj
    (ambientKernel_symm hN1 P x h) (ambientKernel_nonneg hN1 P x (le_of_lt hh_pos))
    hε_nn hε4 hη_nn hE ha_inf hj_small htail
  obtain ⟨u, hlim, hfix, hu_inf, hf_b, hf_e, hf_u, hu_l2_a, ⟨hubar, hKu, hua_l2, hua_l1⟩, hW_op⟩ :=
    general_sinkhorn_scaling hL1 hj
      (ambientKernel_symm hN1 P x h) (ambientKernel_nonneg hN1 P x (le_of_lt hh_pos))
      hε_nn hε4 hη_nn hE ha_inf hj_small htail hcontr
  have hu_l2 : vecL2Norm u ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) := by linarith [hu_l2_a, ha_l2]
  -- Bound `vecL2Norm (Kx.mulVec u) ≤ 84 * C3^2 * √N / h`:
  have hL_ge : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN1, Nat.cast_one]; linarith
  have hL_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hKu_le : vecL2Norm (Kx.mulVec u) ≤ 84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
    have hsqN : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hL_le
    have hquad : vecL2Norm u * vecL2Norm ax + 2 * vecL2Norm u ^ 2 ≤ 36 * C3 ^ 2 * ((N : ℝ) / h) := by
      have h1 : vecL2Norm u * vecL2Norm ax ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) :=
        mul_le_mul hu_l2 ha_l2 (vecL2Norm_nonneg _) (by positivity)
      have h2 : vecL2Norm u ^ 2 ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) ^ 2 :=
        pow_le_pow_left₀ (vecL2Norm_nonneg _) hu_l2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
      have h1' : (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) =
          4 * C3 ^ 2 * ((N : ℝ) / h) := by
        calc _ = 4 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) := by ring
          _ = 4 * C3 ^ 2 * ((N : ℝ) / h) := by rw [Real.mul_self_sqrt (by positivity)]
      linarith
    have hubar_num : |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), u a| ≤ 80 * C3 ^ 2 / h := by
      have h2 : (vecL2Norm u * vecL2Norm ax + 2 * vecL2Norm u ^ 2) / ((N - 1 : ℕ) : ℝ) ≤ 72 * C3 ^ 2 / h := by
        calc (vecL2Norm u * vecL2Norm ax + 2 * vecL2Norm u ^ 2) / ((N - 1 : ℕ) : ℝ)
            ≤ (36 * C3 ^ 2 * ((N : ℝ) / h)) / ((N : ℝ) / 2) :=
              div_le_div₀ (by positivity) hquad (by positivity) hL_ge
          _ = 72 * C3 ^ 2 / h := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
      have h8 : 8 / h ≤ 8 * C3 ^ 2 / h :=
        div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hh_pos)
      have hhalf : |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), ax a| / 2 ≤ 8 / h := by
        calc _ ≤ (16 / h) / 2 := div_le_div_of_nonneg_right habar_le (by norm_num)
          _ = 8 / h := by ring
      linarith only [hubar, hhalf, h2, h8,
        show 8 * C3 ^ 2 / h + 72 * C3 ^ 2 / h = 80 * C3 ^ 2 / h by ring]
    have hterm1 : Real.sqrt ((N - 1 : ℕ) : ℝ) * |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), u a| ≤
        80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      calc Real.sqrt ((N - 1 : ℕ) : ℝ) * |((N - 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (N - 1), u a|
          ≤ Real.sqrt (N : ℝ) * (80 * C3 ^ 2 / h) := mul_le_mul hsqN hubar_num (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = 80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by ring
    have hterm2 : ε * vecL2Norm u ≤ 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      calc ε * vecL2Norm u ≤ (C3 / Real.sqrt h) * (4 * C3 * Real.sqrt ((N : ℝ) / h)) :=
            mul_le_mul_of_nonneg_left hu_l2 hε_nn
        _ = 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
            rw [Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hh_pos)]
    linarith only [hKu, hterm1, hterm2,
      show 80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h + 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h =
        84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h by ring]
  -- Deduce `vecL2Norm (u + δ_off)` and `vecL1Norm (u + δ_off)` and `matOpNorm (Wx - Π_L)`:
  have hr_le8 : 42 * (j : ℝ) * η ≤ 1 / 8 := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith only [hj1, hcontr, hη_nn]
  have hu_delta_l2 : vecL2Norm (u + δ_off) ≤
      (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
        Real.sqrt (N : ℝ) / h := by
    have hrew : u + δ_off = (u + ax) + (-(ax - δ_off)) := by abel
    have hneg : vecL2Norm (-(ax - δ_off)) = vecL2Norm (ax - δ_off) := by
      unfold vecL2Norm; congr 1; apply Finset.sum_congr rfl; intro a _
      simp only [Pi.neg_apply, neg_sq]
    have h1 : vecL2Norm (u + δ_off) ≤ vecL2Norm (u + ax) + vecL2Norm (ax - δ_off) := by
      rw [hrew]; exact (vecL2Norm_add_le _ _).trans (by rw [hneg])
    have hr_ax : (42 * (j : ℝ) * η) * vecL2Norm ax ≤
        42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h := by
      calc (42 * (j : ℝ) * η) * vecL2Norm ax
          ≤ (42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h))) *
            (C3 * Real.sqrt ((N : ℝ) / h)) := mul_le_mul_of_nonneg_left ha_l2 (by positivity [kDegConst_pos_local])
        _ = 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h := by
            rw [Real.sqrt_div (by linarith), Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hh_pos)]
    have hr_Ku : (1 + 42 * (j : ℝ) * η) * vecL2Norm (Kx.mulVec u) ≤ 95 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      have h9 : (1 + 42 * (j : ℝ) * η) ≤ 9 / 8 := by linarith
      calc (1 + 42 * (j : ℝ) * η) * vecL2Norm (Kx.mulVec u)
          ≤ (9 / 8 : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul h9 hKu_le (vecL2Norm_nonneg _) (by norm_num)
        _ ≤ 95 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
            have hnn : 0 ≤ C3 ^ 2 * Real.sqrt (N : ℝ) / h := by positivity
            have hA : (9 / 8 : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) = (189 / 2) * (C3 ^ 2 * Real.sqrt (N : ℝ) / h) := by ring
            have hB : 95 * C3 ^ 2 * Real.sqrt (N : ℝ) / h = 95 * (C3 ^ 2 * Real.sqrt (N : ℝ) / h) := by ring
            rw [hA, hB]; linarith
    have hdiff_le : Real.sqrt (N : ℝ) / h ≤ 5 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      have hnn : 0 ≤ Real.sqrt (N : ℝ) / h := by positivity
      have h5 : (1 : ℝ) ≤ 5 * C3 ^ 2 := by nlinarith only [hC3_ge3]
      have hmul := mul_le_mul_of_nonneg_right h5 hnn
      calc Real.sqrt (N : ℝ) / h = 1 * (Real.sqrt (N : ℝ) / h) := (one_mul _).symm
        _ ≤ 5 * C3 ^ 2 * (Real.sqrt (N : ℝ) / h) := hmul
        _ = 5 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by ring
    have hua_rew : vecL2Norm (Kx.mulVec u) + 42 * (j : ℝ) * η * (vecL2Norm ax + vecL2Norm (Kx.mulVec u)) =
        (1 + 42 * (j : ℝ) * η) * vecL2Norm (Kx.mulVec u) + (42 * (j : ℝ) * η) * vecL2Norm ax := by ring
    rw [hua_rew] at hua_l2
    have hsum_eq : 95 * C3 ^ 2 * Real.sqrt (N : ℝ) / h +
        42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h +
        5 * C3 ^ 2 * Real.sqrt (N : ℝ) / h =
        (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (N : ℝ) / h := by ring
    linarith only [h1, hua_l2, hdiff_l2, hr_ax, hr_Ku, hdiff_le, hsum_eq]
  have hu_delta_l1 : vecL1Norm (u + δ_off) ≤ 500 * C3 ^ 3 * (N : ℝ) / h := by
    have htri : vecL1Norm (u + δ_off) ≤ vecL1Norm (u + ax) + vecL1Norm (ax - δ_off) := by
      unfold vecL1Norm; rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro a _
      have h1 : (u + δ_off) a = (u + ax) a - (ax - δ_off) a := by simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [h1]; exact abs_sub _ _
    have ht1 : Real.sqrt ((N - 1 : ℕ) : ℝ) * vecL2Norm (Kx.mulVec u) ≤ 84 * C3 ^ 2 * (N : ℝ) / h := by
      calc Real.sqrt ((N - 1 : ℕ) : ℝ) * vecL2Norm (Kx.mulVec u)
          ≤ Real.sqrt (N : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul (Real.sqrt_le_sqrt hL_le) hKu_le (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)
        _ = 84 * C3 ^ 2 * (N : ℝ) / h := by
            rw [show Real.sqrt (N : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) =
              84 * C3 ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / h by ring,
              Real.mul_self_sqrt (le_of_lt hN_pos)]
    have ht2 : vecL2Norm u * vecL2Norm ax ≤ 4 * C3 ^ 2 * (N : ℝ) / h := by
      calc vecL2Norm u * vecL2Norm ax
          ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) :=
            mul_le_mul hu_l2 ha_l2 (vecL2Norm_nonneg _) (by positivity)
        _ = 4 * C3 ^ 2 * (N : ℝ) / h := by
            rw [show (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) =
              4 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) by ring,
              Real.mul_self_sqrt (by positivity)]; ring
    have ht3 : vecL2Norm u * vecL2Norm (Kx.mulVec u) ≤ 336 * C3 ^ 3 * (N : ℝ) / h := by
      have hsh1 : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
      calc vecL2Norm u * vecL2Norm (Kx.mulVec u)
          ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul hu_l2 hKu_le (vecL2Norm_nonneg _) (by positivity)
        _ = (336 * C3 ^ 3 * (N : ℝ) / h) / Real.sqrt h := by
            rw [Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hN_pos)]; ring
        _ ≤ 336 * C3 ^ 3 * (N : ℝ) / h := div_le_self (by positivity) hsh1
    have hC3_23 : C3 ^ 2 ≤ C3 ^ 3 := by
      calc C3 ^ 2 = C3 ^ 2 * 1 := (mul_one _).symm
        _ ≤ C3 ^ 2 * C3 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C3)
        _ = C3 ^ 3 := by ring
    have hC3_13 : 1 ≤ C3 ^ 3 := by
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ C3 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hNh_nn : 0 ≤ (N : ℝ) / h := by positivity
    have h84 : 84 * C3 ^ 2 * (N : ℝ) / h ≤ 84 * C3 ^ 3 * (N : ℝ) / h := by
      have := mul_le_mul_of_nonneg_right hC3_23 hNh_nn; linarith [show 84 * C3 ^ 2 * (N : ℝ) / h = 84 * (C3 ^ 2 * ((N : ℝ) / h)) by ring, show 84 * C3 ^ 3 * (N : ℝ) / h = 84 * (C3 ^ 3 * ((N : ℝ) / h)) by ring]
    have h4 : 4 * C3 ^ 2 * (N : ℝ) / h ≤ 4 * C3 ^ 3 * (N : ℝ) / h := by
      have := mul_le_mul_of_nonneg_right hC3_23 hNh_nn; linarith [show 4 * C3 ^ 2 * (N : ℝ) / h = 4 * (C3 ^ 2 * ((N : ℝ) / h)) by ring, show 4 * C3 ^ 3 * (N : ℝ) / h = 4 * (C3 ^ 3 * ((N : ℝ) / h)) by ring]
    have h1 : (N : ℝ) / h ≤ C3 ^ 3 * (N : ℝ) / h := by
      have := mul_le_mul_of_nonneg_right hC3_13 hNh_nn; linarith [show C3 ^ 3 * (N : ℝ) / h = C3 ^ 3 * ((N : ℝ) / h) by ring]
    have hmul_sum : vecL2Norm u * (vecL2Norm ax + vecL2Norm (Kx.mulVec u)) =
        vecL2Norm u * vecL2Norm ax + vecL2Norm u * vecL2Norm (Kx.mulVec u) := by ring
    rw [hmul_sum] at hua_l1
    have hC3N_nn : 0 ≤ C3 ^ 3 * (N : ℝ) / h := by positivity
    have h425 : 84 * C3 ^ 3 * (N : ℝ) / h + 4 * C3 ^ 3 * (N : ℝ) / h +
        336 * C3 ^ 3 * (N : ℝ) / h + C3 ^ 3 * (N : ℝ) / h = 425 * (C3 ^ 3 * (N : ℝ) / h) := by ring
    have h500 : 500 * C3 ^ 3 * (N : ℝ) / h = 500 * (C3 ^ 3 * (N : ℝ) / h) := by ring
    linarith only [htri, hua_l1, hdiff_l1, ht1, ht2, ht3, h84, h4, h1, hC3N_nn, h425, h500]
  have hW_clean : matOpNorm ((Matrix.of fun a b => (1 + u a) * Kx a b * (1 + u b)) - uniformProj (N - 1)) ≤
      28 * C3 / Real.sqrt h := by
    have hsqrt_L : Real.sqrt (N : ℝ) / 2 ≤ Real.sqrt ((N - 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) / 4 ≤ ((N - 1 : ℕ) : ℝ) := by linarith
      calc Real.sqrt (N : ℝ) / 2 = Real.sqrt ((N : ℝ) / 4) := by
            rw [Real.sqrt_div (le_of_lt hN_pos),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ ≤ Real.sqrt ((N - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
    have hterm : 3 * vecL2Norm u / Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ 24 * C3 / Real.sqrt h := by
      calc 3 * vecL2Norm u / Real.sqrt ((N - 1 : ℕ) : ℝ)
          ≤ (3 * (4 * C3 * Real.sqrt ((N : ℝ) / h))) / (Real.sqrt (N : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hsqrt_L
        _ = 24 * C3 / Real.sqrt h := by
            rw [Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hN_pos), ne_of_gt hsh_pos]; ring
    dsimp only [ε] at hW_op
    linarith only [hW_op, hterm,
      show 4 * (C3 / Real.sqrt h) + 24 * C3 / Real.sqrt h = 28 * C3 / Real.sqrt h by ring]
  exact ⟨hE, ha_inf, ha_l2, hunit, hop_inv, hinf_inv,
    ⟨u, hlim, hfix, hu_inf, hf_b, hf_e, hf_u, hu_l2, hu_delta_l2, hu_delta_l1, hW_clean⟩⟩

private lemma rootFree_sinkhorn_part1 {N i j : ℕ} (hN : 100 ≤ N) (hj : 1 ≤ j)
    {h scale : ℝ} (hh : 1 ≤ h) (hscale : 1 ≤ scale)
    {P : PackingLevel N i} (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hε4 : (scale * cSpecConst + 3) / Real.sqrt h ≤ 1 / 4)
    (hj_small : 2 * (j : ℝ) *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) +
        2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ≤ 1 / 2)
    (htailN : Real.sqrt (N : ℝ) * (2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1) :
    let K0 := rootFreeKernel P h
    let C3 := scale * cSpecConst + 3
    let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
    let δ : Fin N → ℝ := fun v => (((leaveGraph N P.1).degree v : ℝ) - h) / h
    ∃ u0 : Fin N → ℝ,
      vecInfNorm u0 ≤ 42 * (j : ℝ) * η ∧
      (∀ v : Fin N, (1 / 2 : ℝ) ≤ 1 + u0 v ∧ 1 + u0 v ≤ 2) ∧
      (∀ v : Fin N, (1 + u0 v) * (K0.mulVec (fun w => 1 + u0 w)) v = 1) ∧
      vecL2Norm u0 ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) ∧
      vecL2Norm (u0 + δ) ≤
        (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (N : ℝ) / h ∧
      vecL1Norm (u0 + δ) ≤ 500 * C3 ^ 3 * (N : ℝ) / h := by
  intro K0 C3 η δ
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hC3_ge3 : 3 ≤ C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hK0_sym : K0ᵀ = K0 := by ext a b; simp [K0, rootFreeKernel, leaveAdj_symm]
  have hK0_nn : ∀ a b : Fin N, 0 ≤ K0 a b := fun a b => by
    simp only [K0, rootFreeKernel, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hh_pos)) (leaveAdj_nonneg P a b)
  have hK0_row : rowExcess K0 = δ := by
    ext v; unfold rowExcess K0 rootFreeKernel; dsimp only [δ]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum, leaveAdj_row_sum]
    field_simp [ne_of_gt hh_pos]
  have hA_eq : leaveAdjMat ((packingLevelEquivColoredZero N i) P) = Matrix.of (leaveAdj P) := by
    ext a b; simp only [Matrix.of_apply]; exact (leaveAdj_eq_leaveAdjMat P a b).symm
  have hE0 : matOpNorm (K0 - uniformProj N) ≤ C3 / Real.sqrt h := by
    have hrew : K0 - uniformProj N = h⁻¹ • (Matrix.of (leaveAdj P) - h • uniformProj N) := by
      ext a b; simp only [K0, rootFreeKernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      field_simp [ne_of_gt hh_pos]
    rw [hrew, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
    have hsp := hT.2.1; rw [hA_eq] at hsp
    calc h⁻¹ * matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N)
        ≤ h⁻¹ * (scale * cSpecConst * Real.sqrt h) := mul_le_mul_of_nonneg_left hsp (by positivity)
      _ = scale * cSpecConst / Real.sqrt h := by
          field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
          rw [Real.sq_sqrt (le_of_lt hh_pos)]; ring
      _ ≤ C3 / Real.sqrt h := div_le_div_of_nonneg_right (by dsimp only [C3]; linarith) (le_of_lt hsh_pos)
  have hδ_inf : vecInfNorm (rowExcess K0) ≤ η := by
    rw [hK0_row]
    refine vecInfNorm_le (by dsimp only [η]; positivity [kDegConst_pos_local]) fun v => ?_
    dsimp only [δ]; rw [abs_div, abs_of_pos hh_pos]
    calc |((leaveGraph N P.1).degree v : ℝ) - h| / h
        ≤ scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) / h :=
          div_le_div_of_nonneg_right (hT.1 v) (le_of_lt hh_pos)
      _ = scale * kDegConst * Real.sqrt (Real.log (N : ℝ) / h) := by
          rw [Real.sqrt_mul (le_of_lt hh_pos), Real.sqrt_div (by linarith)]
          field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
          rw [Real.sq_sqrt (le_of_lt hh_pos)]
      _ ≤ η := by dsimp only [η]; nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ) / h)]
  have hδ_l2 : vecL2Norm δ ≤ C3 * Real.sqrt ((N : ℝ) / h) := by
    have hsq : ∑ v : Fin N, δ v ^ 2 ≤ (scale * cSpecConst) ^ 2 * ((N : ℝ) / h) := by
      calc ∑ v : Fin N, δ v ^ 2
          = (h ^ 2)⁻¹ * ∑ v : Fin N, (((leaveGraph N P.1).degree v : ℝ) - h) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; dsimp only [δ]; rw [div_pow]; ring
        _ ≤ (h ^ 2)⁻¹ * ((scale * cSpecConst) ^ 2 * (N : ℝ) * h) :=
            mul_le_mul_of_nonneg_left hT.2.2.1 (by positivity)
        _ = (scale * cSpecConst) ^ 2 * ((N : ℝ) / h) := by field_simp [ne_of_gt hh_pos]
    calc vecL2Norm δ ≤ Real.sqrt ((scale * cSpecConst) ^ 2 * ((N : ℝ) / h)) := Real.sqrt_le_sqrt hsq
      _ = scale * cSpecConst * Real.sqrt ((N : ℝ) / h) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [cSpecConst_pos])]
      _ ≤ C3 * Real.sqrt ((N : ℝ) / h) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C3]; linarith) (Real.sqrt_nonneg _)
  have hε_nn : 0 ≤ C3 / Real.sqrt h := by positivity
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity [kDegConst_pos_local]
  obtain ⟨u0, _, _, hu0_inf, hf0_b, hf0_e, _, hu0_l2_a, ⟨hu0bar, hK0u0, hu0d_l2, hu0d_l1⟩, _⟩ :=
    general_sinkhorn_scaling hN1 hj hK0_sym hK0_nn hε_nn hε4 hη_nn hE0 hδ_inf hj_small htailN hcontr
  rw [hK0_row] at hu0_l2_a hu0bar hu0d_l2 hu0d_l1
  have hu0_l2 : vecL2Norm u0 ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) := by linarith [hu0_l2_a, hδ_l2]
  have hδbar : |(N : ℝ)⁻¹ * ∑ v : Fin N, δ v| ≤ 1 / h := by
    have hsum : ∑ v : Fin N, δ v = (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h) / h := by
      dsimp only [δ]; rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), abs_div, abs_of_pos hh_pos]
    calc (N : ℝ)⁻¹ * (|∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| / h)
        ≤ (N : ℝ)⁻¹ * (6 / h) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdeg_sum_tot (le_of_lt hh_pos)) (by positivity)
      _ ≤ 1 / h := by
          rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc]
          have : (N : ℝ)⁻¹ * 6 ≤ 1 := by rw [inv_mul_le_iff₀ hN_pos]; linarith
          nlinarith [inv_nonneg.mpr (le_of_lt hh_pos)]
  have hK0u0_le : vecL2Norm (K0.mulVec u0) ≤ 84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
    have hquad : vecL2Norm u0 * vecL2Norm δ + 2 * vecL2Norm u0 ^ 2 ≤ 36 * C3 ^ 2 * ((N : ℝ) / h) := by
      have h1 : vecL2Norm u0 * vecL2Norm δ ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) :=
        mul_le_mul hu0_l2 hδ_l2 (vecL2Norm_nonneg _) (by positivity)
      have h2 : vecL2Norm u0 ^ 2 ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) ^ 2 :=
        pow_le_pow_left₀ (vecL2Norm_nonneg _) hu0_l2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
      have h1' : (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) = 4 * C3 ^ 2 * ((N : ℝ) / h) := by
        calc _ = 4 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) := by ring
          _ = 4 * C3 ^ 2 * ((N : ℝ) / h) := by rw [Real.mul_self_sqrt (by positivity)]
      linarith
    have hubar_num : |(N : ℝ)⁻¹ * ∑ v : Fin N, u0 v| ≤ 80 * C3 ^ 2 / h := by
      have h2 : (vecL2Norm u0 * vecL2Norm δ + 2 * vecL2Norm u0 ^ 2) / (N : ℝ) ≤ 36 * C3 ^ 2 / h := by
        calc _ ≤ (36 * C3 ^ 2 * ((N : ℝ) / h)) / (N : ℝ) := div_le_div_of_nonneg_right hquad (le_of_lt hN_pos)
          _ = 36 * C3 ^ 2 / h := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]
      have hhalf : |(N : ℝ)⁻¹ * ∑ v : Fin N, δ v| / 2 ≤ 1 / (2 * h) := by
        calc _ ≤ (1 / h) / 2 := div_le_div_of_nonneg_right hδbar (by norm_num)
          _ = 1 / (2 * h) := by ring
      have h1 : 1 / (2 * h) ≤ 44 * C3 ^ 2 / h := by
        rw [div_le_div_iff₀ (by positivity) hh_pos]
        have h88 : (1 : ℝ) ≤ 88 * C3 ^ 2 := by nlinarith only [hC3_ge3]
        nlinarith only [h88, hh_pos]
      linarith only [hu0bar, hhalf, h2, h1,
        show 44 * C3 ^ 2 / h + 36 * C3 ^ 2 / h = 80 * C3 ^ 2 / h by ring]
    have ht1 : Real.sqrt (N : ℝ) * |(N : ℝ)⁻¹ * ∑ v : Fin N, u0 v| ≤ 80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      calc _ ≤ Real.sqrt (N : ℝ) * (80 * C3 ^ 2 / h) := mul_le_mul_of_nonneg_left hubar_num (Real.sqrt_nonneg _)
        _ = 80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by ring
    have ht2 : (C3 / Real.sqrt h) * vecL2Norm u0 ≤ 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      calc _ ≤ (C3 / Real.sqrt h) * (4 * C3 * Real.sqrt ((N : ℝ) / h)) := mul_le_mul_of_nonneg_left hu0_l2 hε_nn
        _ = 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
            rw [Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hh_pos)]
    linarith only [hK0u0, ht1, ht2,
      show 80 * C3 ^ 2 * Real.sqrt (N : ℝ) / h + 4 * C3 ^ 2 * Real.sqrt (N : ℝ) / h =
        84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h by ring]
  have hr_le8 : 42 * (j : ℝ) * η ≤ 1 / 8 := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith only [hj1, hcontr, hη_nn]
  have hu0d_l2_clean : vecL2Norm (u0 + δ) ≤
      (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
        Real.sqrt (N : ℝ) / h := by
    have hr_d : (42 * (j : ℝ) * η) * vecL2Norm δ ≤
        42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h := by
      calc _ ≤ (42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h))) *
            (C3 * Real.sqrt ((N : ℝ) / h)) := mul_le_mul_of_nonneg_left hδ_l2 (by positivity [kDegConst_pos_local])
        _ = 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h := by
            rw [Real.sqrt_div (by linarith), Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hh_pos)]
    have hr_Ku : (1 + 42 * (j : ℝ) * η) * vecL2Norm (K0.mulVec u0) ≤ 100 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
      calc _ ≤ (9 / 8 : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul (by linarith) hK0u0_le (vecL2Norm_nonneg _) (by norm_num)
        _ ≤ 100 * C3 ^ 2 * Real.sqrt (N : ℝ) / h := by
            have hnn : 0 ≤ C3 ^ 2 * Real.sqrt (N : ℝ) / h := by positivity
            have hA : (9 / 8 : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) = (189 / 2) * (C3 ^ 2 * Real.sqrt (N : ℝ) / h) := by ring
            have hB : 100 * C3 ^ 2 * Real.sqrt (N : ℝ) / h = 100 * (C3 ^ 2 * Real.sqrt (N : ℝ) / h) := by ring
            rw [hA, hB]; linarith
    have hrew : vecL2Norm (K0.mulVec u0) + 42 * (j : ℝ) * η * (vecL2Norm δ + vecL2Norm (K0.mulVec u0)) =
        (1 + 42 * (j : ℝ) * η) * vecL2Norm (K0.mulVec u0) + (42 * (j : ℝ) * η) * vecL2Norm δ := by ring
    rw [hrew] at hu0d_l2
    have hsum_eq : 100 * C3 ^ 2 * Real.sqrt (N : ℝ) / h +
        42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (N : ℝ) / h =
        (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (N : ℝ) / h := by ring
    linarith [hu0d_l2, hr_d, hr_Ku, hsum_eq]
  have hu0d_l1_clean : vecL1Norm (u0 + δ) ≤ 500 * C3 ^ 3 * (N : ℝ) / h := by
    have ht1 : Real.sqrt (N : ℝ) * vecL2Norm (K0.mulVec u0) ≤ 84 * C3 ^ 2 * (N : ℝ) / h := by
      calc _ ≤ Real.sqrt (N : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul_of_nonneg_left hK0u0_le (Real.sqrt_nonneg _)
        _ = 84 * C3 ^ 2 * (N : ℝ) / h := by
            rw [show Real.sqrt (N : ℝ) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) =
              84 * C3 ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / h by ring,
              Real.mul_self_sqrt (le_of_lt hN_pos)]
    have ht2 : vecL2Norm u0 * vecL2Norm δ ≤ 4 * C3 ^ 2 * (N : ℝ) / h := by
      calc _ ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) :=
            mul_le_mul hu0_l2 hδ_l2 (vecL2Norm_nonneg _) (by positivity)
        _ = 4 * C3 ^ 2 * (N : ℝ) / h := by
            rw [show (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) =
              4 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) by ring,
              Real.mul_self_sqrt (by positivity)]; ring
    have ht3 : vecL2Norm u0 * vecL2Norm (K0.mulVec u0) ≤ 336 * C3 ^ 3 * (N : ℝ) / h := by
      have hsh1 : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh
      calc _ ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (84 * C3 ^ 2 * Real.sqrt (N : ℝ) / h) :=
            mul_le_mul hu0_l2 hK0u0_le (vecL2Norm_nonneg _) (by positivity)
        _ = (336 * C3 ^ 3 * (N : ℝ) / h) / Real.sqrt h := by
            rw [Real.sqrt_div (le_of_lt hN_pos)]
            field_simp [ne_of_gt hh_pos, ne_of_gt hsh_pos]
            rw [Real.sq_sqrt (le_of_lt hN_pos)]; ring
        _ ≤ 336 * C3 ^ 3 * (N : ℝ) / h := div_le_self (by positivity) hsh1
    have hC3_23 : C3 ^ 2 ≤ C3 ^ 3 := by
      calc C3 ^ 2 = C3 ^ 2 * 1 := (mul_one _).symm
        _ ≤ C3 ^ 2 * C3 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C3)
        _ = C3 ^ 3 := by ring
    have hNh_nn : 0 ≤ (N : ℝ) / h := by positivity
    have h84 : 84 * C3 ^ 2 * (N : ℝ) / h ≤ 84 * C3 ^ 3 * (N : ℝ) / h := by
      have := mul_le_mul_of_nonneg_right hC3_23 hNh_nn
      linarith [show 84 * C3 ^ 2 * (N : ℝ) / h = 84 * (C3 ^ 2 * ((N : ℝ) / h)) by ring,
        show 84 * C3 ^ 3 * (N : ℝ) / h = 84 * (C3 ^ 3 * ((N : ℝ) / h)) by ring]
    have h4 : 4 * C3 ^ 2 * (N : ℝ) / h ≤ 4 * C3 ^ 3 * (N : ℝ) / h := by
      have := mul_le_mul_of_nonneg_right hC3_23 hNh_nn
      linarith [show 4 * C3 ^ 2 * (N : ℝ) / h = 4 * (C3 ^ 2 * ((N : ℝ) / h)) by ring,
        show 4 * C3 ^ 3 * (N : ℝ) / h = 4 * (C3 ^ 3 * ((N : ℝ) / h)) by ring]
    have hmul_sum : vecL2Norm u0 * (vecL2Norm δ + vecL2Norm (K0.mulVec u0)) =
        vecL2Norm u0 * vecL2Norm δ + vecL2Norm u0 * vecL2Norm (K0.mulVec u0) := by ring
    rw [hmul_sum] at hu0d_l1
    have hC3N_nn : 0 ≤ C3 ^ 3 * (N : ℝ) / h := by positivity
    have h424 : 84 * C3 ^ 3 * (N : ℝ) / h + 4 * C3 ^ 3 * (N : ℝ) / h + 336 * C3 ^ 3 * (N : ℝ) / h =
        424 * (C3 ^ 3 * (N : ℝ) / h) := by ring
    have h500 : 500 * C3 ^ 3 * (N : ℝ) / h = 500 * (C3 ^ 3 * (N : ℝ) / h) := by ring
    linarith only [hu0d_l1, ht1, ht2, ht3, h84, h4, hC3N_nn, h424, h500]
  exact ⟨u0, hu0_inf, hf0_b, hf0_e, hu0_l2, hu0d_l2_clean, hu0d_l1_clean⟩

private lemma rootFree_sinkhorn_compare {N i j : ℕ} (hN : 100 ≤ N) (hj : 1 ≤ j)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ (N : ℝ)) (hscale : 1 ≤ scale)
    {P : PackingLevel N i} (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (hε4 : (scale * cSpecConst + 3) / Real.sqrt h ≤ 1 / 4)
    (hj_small : 2 * (j : ℝ) *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) +
        2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ≤ 1 / 2)
    (htailN : Real.sqrt (N : ℝ) * (2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1)
    {u0 : Fin N → ℝ}
    (hu0_inf : vecInfNorm u0 ≤ 42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)))
    (hf0_b : ∀ v : Fin N, (1 / 2 : ℝ) ≤ 1 + u0 v ∧ 1 + u0 v ≤ 2)
    (hf0_e : ∀ v : Fin N, (1 + u0 v) * ((rootFreeKernel P h).mulVec (fun w => 1 + u0 w)) v = 1)
    (x : Fin N) (ux : Fin (N - 1) → ℝ)
    (hux_inf : vecInfNorm ux ≤ 42 * (j : ℝ) * ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)))
    (hux_eq : ∀ a : Fin (N - 1), (1 + ux a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + ux b)) a = 1) :
    vecInfNorm (fun a => ux a - u0 (offRoot (by omega) x a)) ≤ 336 * (j : ℝ) / h := by
  have hN1 : 1 ≤ N := by omega
  have hh_pos : 0 < h := by linarith
  let K0 := rootFreeKernel P h
  let C3 := scale * cSpecConst + 3
  let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity [kDegConst_pos_local]
  have htailL : Real.sqrt ((N - 1 : ℕ) : ℝ) * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1))
      (by dsimp only [C3]; positivity [cSpecConst_pos])).trans htailN
  obtain ⟨_, hax_inf, _, hunit_x, _, hinf_inv_x, _⟩ :=
    prop_A13_ambient_sinkhorn hN hj hh hh_le hscale hT hdeg_sum_tot hdeg_small x hε4 hj_small htailL hcontr
  set Kx := ambientKernel hN1 P x h
  let u0_off : Fin (N - 1) → ℝ := fun a => u0 (offRoot hN1 x a)
  have hu0_off_inf : vecInfNorm u0_off ≤ 42 * (j : ℝ) * η :=
    vecInfNorm_le (mul_nonneg (by positivity) hη_nn) fun a => (abs_le_vecInfNorm u0 _).trans hu0_inf
  have hres_eq : (1 + Kx).mulVec (ux - u0_off) = fun a =>
      (1 - (1 + u0_off a) * (Kx.mulVec (fun b => 1 + u0_off b)) a) -
      (ux a - u0_off a) * (rowExcess Kx a + (Kx.mulVec ux) a) -
      u0_off a * (Kx.mulVec (ux - u0_off)) a := by
    ext a
    have h1 : (1 + ux a) * (Kx.mulVec (fun b => 1 + ux b)) a = 1 := hux_eq a
    have hK_1 : ∀ w : Fin (N - 1) → ℝ,
        (Kx.mulVec (fun b => 1 + w b)) a = 1 + rowExcess Kx a + (Kx.mulVec w) a := fun w => by
      change ∑ b : Fin (N - 1), Kx a b * (1 + w b) =
        1 + ((∑ b : Fin (N - 1), Kx a b) - 1) + ∑ b : Fin (N - 1), Kx a b * w b
      have ht : ∀ b : Fin (N - 1), Kx a b * (1 + w b) = Kx a b + Kx a b * w b := fun b => by ring
      simp_rw [ht, Finset.sum_add_distrib]; ring
    have hKsub : (Kx.mulVec (ux - u0_off)) a = (Kx.mulVec ux) a - (Kx.mulVec u0_off) a := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hK_1 ux] at h1
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, hKsub, hK_1 u0_off]
    linarith
  have hmul_inv : ux - u0_off = (1 + Kx)⁻¹.mulVec ((1 + Kx).mulVec (ux - u0_off)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (1 + Kx) hunit_x, Matrix.one_mulVec]
  have hres_pt : ∀ a : Fin (N - 1), |1 - (1 + u0_off a) * (Kx.mulVec (fun b => 1 + u0_off b)) a| ≤ 8 / h := by
    intro a
    set y := offRoot hN1 x a
    have hy0 := hf0_e y
    have hdiff_K : |(K0.mulVec (fun w => 1 + u0 w)) y - (Kx.mulVec (fun b => 1 + u0_off b)) a| ≤ 4 / h := by
      have hK0_y : (K0.mulVec (fun w => 1 + u0 w)) y =
          h⁻¹ * (leaveAdj P y x * (1 + u0 x)) +
          h⁻¹ * ∑ b : Fin (N - 1), leaveAdj P y (offRoot hN1 x b) * (1 + u0_off b) := by
        change ∑ w : Fin N, (h⁻¹ * leaveAdj P y w) * (1 + u0 w) = _
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
            ← sum_offRoot_eq_sum_erase hN1 x (fun w => (h⁻¹ * leaveAdj P y w) * (1 + u0 w))]
        simp_rw [mul_assoc, ← Finset.mul_sum]; dsimp only [u0_off]; ring
      have hKx_a : (Kx.mulVec (fun b => 1 + u0_off b)) a =
          h⁻¹ * ∑ b : Fin (N - 1), leaveAdj P y (offRoot hN1 x b) * (1 + u0_off b) +
          h⁻¹ * ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b) := by
        change ∑ b : Fin (N - 1), (h⁻¹ * (leaveAdj P y (offRoot hN1 x b) +
          linkMatEntry P x y (offRoot hN1 x b))) * (1 + u0_off b) = _
        have ht : ∀ b : Fin (N - 1), (h⁻¹ * (leaveAdj P y (offRoot hN1 x b) +
            linkMatEntry P x y (offRoot hN1 x b))) * (1 + u0_off b) =
            h⁻¹ * (leaveAdj P y (offRoot hN1 x b) * (1 + u0_off b)) +
            h⁻¹ * (linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b)) := fun b => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hK0_y, hKx_a]
      have hsub : h⁻¹ * (leaveAdj P y x * (1 + u0 x)) +
          h⁻¹ * ∑ b : Fin (N - 1), leaveAdj P y (offRoot hN1 x b) * (1 + u0_off b) -
          (h⁻¹ * ∑ b : Fin (N - 1), leaveAdj P y (offRoot hN1 x b) * (1 + u0_off b) +
           h⁻¹ * ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b)) =
          h⁻¹ * (leaveAdj P y x * (1 + u0 x) -
            ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b)) := by ring
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hh_pos), div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : |leaveAdj P y x * (1 + u0 x)| ≤ 2 := by
        rw [abs_of_nonneg (mul_nonneg (leaveAdj_nonneg P y x) (by linarith [(hf0_b x).1]))]
        nlinarith [leaveAdj_le_one P y x, (hf0_b x).2, (hf0_b x).1]
      have h2 : |∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b)| ≤ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun b _ =>
          mul_nonneg (linkMatEntry_nonneg P x y _) (by linarith [(hf0_b (offRoot hN1 x b)).1]))]
        calc ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * (1 + u0_off b)
            ≤ ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) * 2 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf0_b _).2 (linkMatEntry_nonneg P x y _)
          _ = 2 * ∑ b : Fin (N - 1), linkMatEntry P x y (offRoot hN1 x b) := by rw [← Finset.sum_mul]; ring
          _ ≤ 2 * ∑ z : Fin N, linkMatEntry P x y z := by
              rw [sum_offRoot_eq_sum_erase hN1 x]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => linkMatEntry_nonneg P x y _) (by norm_num)
          _ ≤ 2 := by
              rw [linkMatEntry_row_sum P (offRoot_ne hN1 x a)]; split_ifs <;> norm_num
      exact (abs_sub _ _).trans (by linarith)
    have hrew : 1 - (1 + u0_off a) * (Kx.mulVec (fun b => 1 + u0_off b)) a =
        (1 + u0 y) * ((K0.mulVec (fun w => 1 + u0 w)) y - (Kx.mulVec (fun b => 1 + u0_off b)) a) := by
      dsimp only [u0_off, y]; linarith [hy0]
    rw [hrew, abs_mul, abs_of_pos (by linarith [(hf0_b y).1])]
    calc (1 + u0 y) * |(K0.mulVec (fun w => 1 + u0 w)) y - (Kx.mulVec (fun b => 1 + u0_off b)) a|
        ≤ 2 * (4 / h) := mul_le_mul (hf0_b y).2 hdiff_K (abs_nonneg _) (by norm_num)
      _ = 8 / h := by ring
  have hKx_inf : matInfNorm Kx ≤ 2 := by
    refine matInfNorm_le (by norm_num) fun a => ?_
    have hnn : ∑ b : Fin (N - 1), |Kx a b| = ∑ b : Fin (N - 1), Kx a b :=
      Finset.sum_congr rfl fun b _ => abs_of_nonneg (ambientKernel_nonneg hN1 P x (le_of_lt hh_pos) a b)
    rw [hnn]
    have h1 := (abs_le.mp ((abs_le_vecInfNorm (rowExcess Kx) a).trans hax_inf)).2
    have hη4 : η ≤ 1 / 4 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    unfold rowExcess at h1; linarith
  have hstep : vecInfNorm (ux - u0_off) ≤
      21 * (j : ℝ) * (8 / h + (η + 4 * (42 * (j : ℝ) * η)) * vecInfNorm (ux - u0_off)) := by
    conv_lhs => rw [hmul_inv]
    refine (vecInfNorm_mulVec_le (1 + Kx)⁻¹ _).trans ?_
    have hrhs_inf : vecInfNorm ((1 + Kx).mulVec (ux - u0_off)) ≤
        8 / h + (η + 4 * (42 * (j : ℝ) * η)) * vecInfNorm (ux - u0_off) := by
      rw [hres_eq]
      refine vecInfNorm_le (by positivity [vecInfNorm_nonneg (ux - u0_off)]) fun a => ?_
      have h1 := hres_pt a
      have ha_i : |rowExcess Kx a| ≤ η := (abs_le_vecInfNorm _ a).trans hax_inf
      have hKux : |(Kx.mulVec ux) a| ≤ 2 * (42 * (j : ℝ) * η) :=
        (abs_le_vecInfNorm _ a).trans ((vecInfNorm_mulVec_le Kx ux).trans
          (mul_le_mul hKx_inf hux_inf (vecInfNorm_nonneg _) (by norm_num)))
      have hKdu : |(Kx.mulVec (ux - u0_off)) a| ≤ 2 * vecInfNorm (ux - u0_off) :=
        (abs_le_vecInfNorm _ a).trans ((vecInfNorm_mulVec_le Kx _).trans
          (mul_le_mul_of_nonneg_right hKx_inf (vecInfNorm_nonneg _)))
      have hu0i : |u0_off a| ≤ 42 * (j : ℝ) * η := (abs_le_vecInfNorm _ a).trans hu0_off_inf
      have hdui : |ux a - u0_off a| ≤ vecInfNorm (ux - u0_off) := abs_le_vecInfNorm (ux - u0_off) a
      have htri : |1 - (1 + u0_off a) * (Kx.mulVec (fun b => 1 + u0_off b)) a -
            (ux a - u0_off a) * (rowExcess Kx a + (Kx.mulVec ux) a) -
            u0_off a * (Kx.mulVec (ux - u0_off)) a| ≤
          |1 - (1 + u0_off a) * (Kx.mulVec (fun b => 1 + u0_off b)) a| +
          |(ux a - u0_off a) * (rowExcess Kx a + (Kx.mulVec ux) a)| +
          |u0_off a * (Kx.mulVec (ux - u0_off)) a| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_mul, abs_mul] at htri
      have hp1 := mul_le_mul hdui ((abs_add_le _ _).trans (add_le_add ha_i hKux)) (abs_nonneg _) (vecInfNorm_nonneg _)
      have hp2 := mul_le_mul hu0i hKdu (abs_nonneg _) (by positivity)
      linarith only [htri, h1, hp1, hp2,
        show vecInfNorm (ux - u0_off) * (η + 2 * (42 * (j : ℝ) * η)) +
          42 * (j : ℝ) * η * (2 * vecInfNorm (ux - u0_off)) =
          (η + 4 * (42 * (j : ℝ) * η)) * vecInfNorm (ux - u0_off) by ring]
    exact mul_le_mul hinf_inv_x hrhs_inf (vecInfNorm_nonneg _) (by positivity)
  have hcoef : 21 * (j : ℝ) * (η + 4 * (42 * (j : ℝ) * η)) ≤ 1 / 2 := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith only [hj1, hcontr, hη_nn]
  have hdu_nn := vecInfNorm_nonneg (ux - u0_off)
  have hdist : 21 * (j : ℝ) * (8 / h + (η + 4 * (42 * (j : ℝ) * η)) * vecInfNorm (ux - u0_off)) =
      168 * (j : ℝ) / h + (21 * (j : ℝ) * (η + 4 * (42 * (j : ℝ) * η))) * vecInfNorm (ux - u0_off) := by ring
  rw [hdist] at hstep
  have hhalf := mul_le_mul_of_nonneg_right hcoef hdu_nn
  change vecInfNorm (ux - u0_off) ≤ 336 * (j : ℝ) / h
  linarith only [hstep, hhalf, show 2 * (168 * (j : ℝ) / h) = 336 * (j : ℝ) / h by ring]

/-- **Lemma A.14 (`lem:app-root-free`):**
    Root-free Sinkhorn scaling `f^0 = 1 + u^0` for `K^0 = A / h` on `Fin N`, pointwise sup-norm
    comparison `‖u_x - u^0_{-x}‖_∞ ≤ 336 * j / h` for EVERY root `x`, and ALL THREE root-averaged
    moments over `x ∈ Fin N`! -/
theorem lemma_A14_root_free {N i j : ℕ} (hN : 100 ≤ N) (hj : 1 ≤ j)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ (N : ℝ)) (hscale : 1 ≤ scale)
    {P : PackingLevel N i} (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (hε4 : (scale * cSpecConst + 3) / Real.sqrt h ≤ 1 / 4)
    (hj_small : 2 * (j : ℝ) *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h) +
        2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ≤ 1 / 2)
    (htailN : Real.sqrt (N : ℝ) * (2 * ((scale * cSpecConst + 3) / Real.sqrt h)) ^ (2 * j) ≤ 1)
    (hcontr : 32 * (21 * (j : ℝ)) ^ 2 *
      ((scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)) ≤ 1) :
    let K0 := rootFreeKernel P h
    let C3 := scale * cSpecConst + 3
    let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
    let δ : Fin N → ℝ := fun v => (((leaveGraph N P.1).degree v : ℝ) - h) / h
    ∃ u0 : Fin N → ℝ,
      vecInfNorm u0 ≤ 42 * (j : ℝ) * η ∧
      (∀ v : Fin N, (1 / 2 : ℝ) ≤ 1 + u0 v ∧ 1 + u0 v ≤ 2) ∧
      (∀ v : Fin N, (1 + u0 v) * (K0.mulVec (fun w => 1 + u0 w)) v = 1) ∧
      vecL2Norm u0 ≤ 4 * C3 * Real.sqrt ((N : ℝ) / h) ∧
      vecL2Norm (u0 + δ) ≤
        (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (N : ℝ) / h ∧
      vecL1Norm (u0 + δ) ≤ 500 * C3 ^ 3 * (N : ℝ) / h ∧
      -- Comparison `‖u_x - u0_{-x}‖_∞ ≤ 336 j / h` for ANY ambient fixed point `u_x` at ANY root `x`:
      (∀ (x : Fin N) (ux : Fin (N - 1) → ℝ),
        vecInfNorm ux ≤ 42 * (j : ℝ) * η →
        (∀ a : Fin (N - 1), (1 + ux a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + ux b)) a = 1) →
        vecInfNorm (fun a => ux a - u0 (offRoot (by omega) x a)) ≤ 336 * (j : ℝ) / h) ∧
      -- All three root-averaged moments (`eq:app-root-avg-u`):
      (∀ (ux : Fin N → Fin (N - 1) → ℝ),
        (∀ x, vecInfNorm (ux x) ≤ 42 * (j : ℝ) * η) →
        (∀ x a, (1 + ux x a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + ux x b)) a = 1) →
        ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot (by omega) x a)), ux x a ^ 2 ≤
          64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h) ∧
        ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot (by omega) x a)), |ux x a + δ (offRoot (by omega) x a)| ≤
          1000 * C3 ^ 3 + 672 * (j : ℝ)) ∧
        ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot (by omega) x a)), (ux x a + δ (offRoot (by omega) x a)) ^ 2 ≤
          4 * (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) ^ 2 / h +
          4 * (336 * (j : ℝ)) ^ 2 / h)) := by
  intro K0 C3 η δ
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh_pos : 0 < h := by linarith
  obtain ⟨u0, hu0_inf, hf0_b, hf0_e, hu0_l2, hu0d_l2_clean, hu0d_l1_clean⟩ :=
    rootFree_sinkhorn_part1 hN hj hh hscale hT hdeg_sum_tot hε4 hj_small htailN hcontr
  have hcmp : ∀ (x : Fin N) (ux : Fin (N - 1) → ℝ),
      vecInfNorm ux ≤ 42 * (j : ℝ) * η →
      (∀ a : Fin (N - 1), (1 + ux a) * ((ambientKernel hN1 P x h).mulVec (fun b => 1 + ux b)) a = 1) →
      vecInfNorm (fun a => ux a - u0 (offRoot hN1 x a)) ≤ 336 * (j : ℝ) / h :=
    fun x ux hux_inf hux_eq =>
      rootFree_sinkhorn_compare hN hj hh hh_le hscale hT hdeg_sum_tot hdeg_small hε4 hj_small htailN hcontr
        hu0_inf hf0_b hf0_e x ux hux_inf hux_eq
  -- Step 3: All three root-averaged moments (`eq:app-root-avg-u`)!
  refine ⟨u0, hu0_inf, hf0_b, hf0_e, hu0_l2, hu0d_l2_clean, hu0d_l1_clean, hcmp, ?_⟩
  intro ux hux_inf hux_eq
  have hdeg_le : ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h := fun v => by
    have := (le_abs_self _).trans (hT.1 v); linarith
  -- Double-counting helper: `∑ x, ∑_{a : Adj x (offRoot x a)} g (offRoot x a) = ∑ y, d_y * g y ≤ 2 h ∑ y, g y` (for `g ≥ 0`)!
  have havg_root : ∀ g : Fin N → ℝ, (∀ y, 0 ≤ g y) →
      (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
        (leaveGraph N P.1).Adj x (offRoot hN1 x a)), g (offRoot hN1 x a) ≤
      (2 * h / (N : ℝ)) * ∑ y : Fin N, g y := by
    intro g hg
    have hrew : ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
        (leaveGraph N P.1).Adj x (offRoot hN1 x a)), g (offRoot hN1 x a) =
        ∑ y : Fin N, ((leaveGraph N P.1).degree y : ℝ) * g y := by
      have hinner : ∀ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), g (offRoot hN1 x a) =
          ∑ y : Fin N, leaveAdj P x y * g y := fun x => by
        rw [Finset.sum_filter]
        have hite : ∀ a : Fin (N - 1),
            (if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then g (offRoot hN1 x a) else 0) =
            leaveAdj P x (offRoot hN1 x a) * g (offRoot hN1 x a) := fun a => by
          unfold leaveAdj; split_ifs <;> ring
        simp_rw [hite, sum_offRoot_eq_sum_erase hN1 x (fun y => leaveAdj P x y * g y)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), leaveAdj_diag, zero_mul, add_zero]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      simp_rw [leaveAdj_symm P _ y, ← Finset.sum_mul, leaveAdj_row_sum]
    rw [hrew]
    calc (N : ℝ)⁻¹ * ∑ y : Fin N, ((leaveGraph N P.1).degree y : ℝ) * g y
        ≤ (N : ℝ)⁻¹ * ∑ y : Fin N, (2 * h) * g y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hdeg_le y) (hg y)) (by positivity)
      _ = (2 * h / (N : ℝ)) * ∑ y : Fin N, g y := by rw [← Finset.mul_sum]; ring
  have hdiff_x : ∀ x a, |ux x a - u0 (offRoot hN1 x a)| ≤ 336 * (j : ℝ) / h := fun x a =>
    (abs_le_vecInfNorm _ a).trans (hcmp x (ux x) (hux_inf x) (hux_eq x))
  refine ⟨?_, ?_, ?_⟩
  · -- Moment 1: `E_x[∑_{y ∈ U_x} u_y^2] ≤ 64 C3^2 + 4 (336 j)^2 / h`!
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), ux x a ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)),
            (2 * u0 (offRoot hN1 x a) ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro a _
          have hd := hdiff_x x a
          have hsq : (ux x a - u0 (offRoot hN1 x a)) ^ 2 ≤ (336 * (j : ℝ) / h) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
          nlinarith [sq_nonneg (ux x a - 2 * u0 (offRoot hN1 x a))]
      _ ≤ (2 * h / (N : ℝ)) * ∑ y : Fin N, (2 * u0 y ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) :=
          havg_root (fun y => 2 * u0 y ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) (fun y => by positivity)
      _ = (4 * h / (N : ℝ)) * (vecL2Norm u0 ^ 2) + 4 * (336 * (j : ℝ)) ^ 2 / h := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← vecL2Norm_sq]
          field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
      _ ≤ 64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h := by
          have h1 : vecL2Norm u0 ^ 2 ≤ 16 * C3 ^ 2 * ((N : ℝ) / h) := by
            have := pow_le_pow_left₀ (vecL2Norm_nonneg _) hu0_l2 2
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
          have h2 : (4 * h / (N : ℝ)) * vecL2Norm u0 ^ 2 ≤ 64 * C3 ^ 2 := by
            calc _ ≤ (4 * h / (N : ℝ)) * (16 * C3 ^ 2 * ((N : ℝ) / h)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 64 * C3 ^ 2 := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
          linarith
  · -- Moment 2: `E_x[∑_{y ∈ U_x} |u_y + δ_y/h|] ≤ 1000 C3^3 + 672 j`!
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |ux x a + δ (offRoot hN1 x a)|
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)),
            (|u0 (offRoot hN1 x a) + δ (offRoot hN1 x a)| + 336 * (j : ℝ) / h) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro a _
          have htri : |ux x a + δ (offRoot hN1 x a)| ≤
              |u0 (offRoot hN1 x a) + δ (offRoot hN1 x a)| + |ux x a - u0 (offRoot hN1 x a)| := by
            have h1 : ux x a + δ (offRoot hN1 x a) =
                (u0 (offRoot hN1 x a) + δ (offRoot hN1 x a)) + (ux x a - u0 (offRoot hN1 x a)) := by ring
            rw [h1]; exact abs_add_le _ _
          linarith [hdiff_x x a]
      _ ≤ (2 * h / (N : ℝ)) * ∑ y : Fin N, (|u0 y + δ y| + 336 * (j : ℝ) / h) :=
          havg_root (fun y => |u0 y + δ y| + 336 * (j : ℝ) / h) (fun y => by positivity)
      _ = (2 * h / (N : ℝ)) * vecL1Norm (u0 + δ) + 672 * (j : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hl1 : ∑ y : Fin N, |u0 y + δ y| = vecL1Norm (u0 + δ) := rfl
          rw [hl1]
          field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
      _ ≤ 1000 * C3 ^ 3 + 672 * (j : ℝ) := by
          have h1 : (2 * h / (N : ℝ)) * vecL1Norm (u0 + δ) ≤ 1000 * C3 ^ 3 := by
            calc _ ≤ (2 * h / (N : ℝ)) * (500 * C3 ^ 3 * (N : ℝ) / h) :=
                  mul_le_mul_of_nonneg_left hu0d_l1_clean (by positivity)
              _ = 1000 * C3 ^ 3 := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
          linarith
  · -- Moment 3: `E_x[∑_{y ∈ U_x} (u_y + δ_y/h)^2] = Õ(1/h)`!
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), (ux x a + δ (offRoot hN1 x a)) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)),
            (2 * (u0 (offRoot hN1 x a) + δ (offRoot hN1 x a)) ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro a _
          have hsq : (ux x a - u0 (offRoot hN1 x a)) ^ 2 ≤ (336 * (j : ℝ) / h) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_x x a) 2
          nlinarith [sq_nonneg ((ux x a + δ (offRoot hN1 x a)) - 2 * (u0 (offRoot hN1 x a) + δ (offRoot hN1 x a)))]
      _ ≤ (2 * h / (N : ℝ)) * ∑ y : Fin N, (2 * (u0 y + δ y) ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) :=
          havg_root (fun y => 2 * (u0 y + δ y) ^ 2 + 2 * (336 * (j : ℝ) / h) ^ 2) (fun y => by positivity)
      _ = (4 * h / (N : ℝ)) * vecL2Norm (u0 + δ) ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hl2 : ∑ y : Fin N, (u0 y + δ y) ^ 2 = vecL2Norm (u0 + δ) ^ 2 := by
            rw [vecL2Norm_sq]; rfl
          rw [hl2]
          field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]; ring
      _ ≤ 4 * (100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))) ^ 2 / h +
          4 * (336 * (j : ℝ)) ^ 2 / h := by
          set K := 100 * C3 ^ 2 + 42 * (j : ℝ) * (scale * kDegConst + 1) * C3 * Real.sqrt (Real.log (N : ℝ))
          have h1 : vecL2Norm (u0 + δ) ^ 2 ≤ K ^ 2 * (N : ℝ) / h ^ 2 := by
            have := pow_le_pow_left₀ (vecL2Norm_nonneg _) hu0d_l2_clean 2
            rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hN_pos)] at this; exact this
          have h2 : (4 * h / (N : ℝ)) * vecL2Norm (u0 + δ) ^ 2 ≤ 4 * K ^ 2 / h := by
            calc _ ≤ (4 * h / (N : ℝ)) * (K ^ 2 * (N : ℝ) / h ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 4 * K ^ 2 / h := by field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]
          linarith

end StsE2E
