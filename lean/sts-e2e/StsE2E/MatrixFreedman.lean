module

public import StsE2E.AlternatingCycleAndGurvits
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Golden–Thompson Inequality and Tropp's Matrix Freedman Inequality (`StsE2E.MatrixFreedman`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves from first principles in Lean 4:
1. **Cauchy–Binet & Compound Matrices (`compoundMat_mul`):** Exact multiplicativity of `r × r`
   compound matrices `C_r(A * B) = C_r(A) * C_r(B)` and orthogonal diagonalization
   `‖C_r(H)‖ = max_{|K|=r} ∏_{i ∈ K} λ_i(H)` for real symmetric PSD `H`.
2. **Dyadic Norm Submultiplicativity (`matOpNorm_symm_mul_pow_two_le`):**
   `‖P * Q‖^{2^k} ≤ ‖P^{2^k} * Q^{2^k}‖` for all real symmetric `P, Q`.
3. **Symmetric Lie–Trotter Product Formula (`lie_trotter_symm`):**
   `(exp(A / (2m)) * exp(B / m) * exp(A / (2m)))^m → exp(A + B)`.
4. **Weak Log-Majorization (`weak_log_majorization_sum_le`):**
   `∀ r, ∏_{i < r} a_i ≤ ∏_{i < r} b_i → ∑ a_i ≤ ∑ b_i` for sorted positive `a, b`.
5. **Golden–Thompson Inequality (`golden_thompson_trace_le`):**
   `Matrix.trace (matExp (A + B)) ≤ Matrix.trace (matExp A * matExp B)` for all real symmetric
   matrices `A, B`.
6. **Tropp's Matrix Freedman Inequality (`tropp_matrix_freedman_scalar_var`):**
   Exact finite-filtration matrix martingale tail
   `ℙ(‖S_m‖ ≥ u) ≤ 2 n exp(-(u^2 / 2) / (σ^2 + R u / 3))` under deterministic scalar variance proxy
   `E[X_k^2 | F_{k-1}] ⪯ v_k I`, `‖X_k‖ ≤ R`, `σ^2 = ∑ v_k`.
-/

@[expose] public section

namespace StsE2E

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Finset

/-! ### Part 1: Matrix Exponential on Real Matrices & Spectral Properties -/

noncomputable local instance instNormedAlgebraRatMatrix {n : ℕ} :
    NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- Real matrix exponential `exp(A)` computed in the L2 operator norm Banach algebra. -/
noncomputable def matExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp A

lemma matOpNorm_eq_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm A = ‖A‖ := rfl

private lemma matOpNorm_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm Aᵀ = matOpNorm A := by
  have h : ∀ M : Matrix (Fin n) (Fin n) ℝ, matOpNorm Mᵀ ≤ matOpNorm M := fun M => by
    have hsq : matOpNorm Mᵀ ^ 2 ≤ matOpNorm M * matOpNorm Mᵀ := by
      have h1 : matOpNorm Mᵀ ^ 2 = matOpNorm (M * Mᵀ) := by
        change ‖star M‖ ^ 2 = ‖M * star M‖
        rw [sq, ← CStarRing.norm_star_mul_self (x := star M), star_star]
      rw [h1]
      exact matOpNorm_mul_le M Mᵀ
    by_cases h0 : matOpNorm Mᵀ = 0
    · rw [h0]; exact matOpNorm_nonneg M
    · have hpos : 0 < matOpNorm Mᵀ := lt_of_le_of_ne (matOpNorm_nonneg Mᵀ) (Ne.symm h0)
      nlinarith
  exact le_antisymm (h A) (by simpa using h Aᵀ)

private lemma matOpNorm_mul_transpose_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A * Aᵀ) = matOpNorm A ^ 2 := by
  have h1 : matOpNorm Aᵀ ^ 2 = matOpNorm (A * Aᵀ) := by
    change ‖star A‖ ^ 2 = ‖A * star A‖
    rw [sq, ← CStarRing.norm_star_mul_self (x := star A), star_star]
  rw [← h1, matOpNorm_transpose_eq]

lemma matExp_zero {n : ℕ} : matExp (0 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  NormedSpace.exp_zero

lemma matExp_add_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B :=
  NormedSpace.exp_add_of_commute h

lemma matExp_nsmul {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matExp ((m : ℝ) • A) = matExp A ^ m := by
  induction m with
  | zero => simp [matExp_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul, matExp_add_of_commute, ih, pow_succ]
    simp [Commute, SemiconjBy]

lemma matExp_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (matExp A)ᵀ = matExp Aᵀ := by
  have hcont : Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun X Y => ?_)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 : (X - Y)ᵀ = Xᵀ - Yᵀ := Matrix.transpose_sub X Y
    rw [← h1]
    exact (matOpNorm_transpose_eq (X - Y)).le
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := { toFun := Matrix.transpose
                       map_add' := Matrix.transpose_add
                       map_smul' := Matrix.transpose_smul }
      cont := hcont }
  change trCLM (NormedSpace.exp A) = NormedSpace.exp Aᵀ
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
  dsimp only
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
    have h := (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ) A).of_norm
    have hconv0 : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k) =
        (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
      funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (A ^ k)]; simp
    rwa [hconv0] at h
  have hconv : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (A ^ k)]; simp
  have hconvT : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • Aᵀ ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Aᵀ ^ k) := by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (Aᵀ ^ k)]; simp
  rw [hconv, hconvT]
  have hmap := trCLM.map_tsum hsumm
  simp only [trCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.transpose_smul] at hmap
  change (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k)ᵀ = _
  rw [hmap]
  congr 1; funext k; congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ', Matrix.transpose_mul, ih]

lemma matExp_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (matExp A).IsHermitian := by
  have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  rw [Matrix.IsHermitian]
  change (matExp A)ᵀ = matExp A
  rw [matExp_transpose, hAt]

lemma matExp_diagonal {n : ℕ} (d : Fin n → ℝ) :
    matExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  have hcont : ∀ i j : Fin n, Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) := fun i j => by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun X Y => ?_)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact abs_entry_le_matOpNorm (X - Y) i j
  ext i j
  let evCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toLinearMap := { toFun := fun M => M i j
                       map_add' := fun _ _ => rfl
                       map_smul' := fun _ _ => rfl }
      cont := hcont i j }
  change evCLM (NormedSpace.exp (Matrix.diagonal d)) = _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
  dsimp only
  have hconv : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • Matrix.diagonal d ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Matrix.diagonal d ^ k) := by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (Matrix.diagonal d ^ k)]; simp
  rw [hconv]
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Matrix.diagonal d ^ k) := by
    rw [← hconv]
    exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
      (Matrix.diagonal d)).of_norm
  rw [evCLM.map_tsum hsumm]
  have hev : ∀ M : Matrix (Fin n) (Fin n) ℝ, evCLM M = M i j := fun _ => rfl
  simp_rw [hev, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_pow, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := ℝ)]
    dsimp only
    congr 1; funext k
    rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (d i ^ k)]; simp [smul_eq_mul]
  · simp [hij]

lemma matExp_conj_orthogonal {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℝ)
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) :
    matExp (U * A * Uᵀ) = U * matExp A * Uᵀ := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => U * X * Uᵀ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  let conjCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := { toFun := fun X => U * X * Uᵀ
                       map_add' := fun X Y => by simp [mul_add, add_mul]
                       map_smul' := fun c X => by simp }
      cont := hcont }
  change NormedSpace.exp (U * A * Uᵀ) = conjCLM (NormedSpace.exp A)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
  dsimp only
  have hconv : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (fun k : ℕ => (k.factorial : ℚ)⁻¹ • X ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • X ^ k) := fun X => by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (X ^ k)]; simp
  rw [hconv, hconv]
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
    rw [← hconv]
    exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ) A).of_norm
  rw [conjCLM.map_tsum hsumm]
  congr 1; funext k
  simp only [conjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  induction k with
  | zero => simp [hU]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      U * A ^ k * Uᵀ * (U * A * Uᵀ)
          = U * A ^ k * (Uᵀ * U) * A * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ k * A) * Uᵀ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma matExp_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    matExp A = U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ := by
  intro U
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [matExp_conj_orthogonal U _ hU1 hU2, matExp_diagonal]

lemma trace_matExp_eq_sum_exp_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    Matrix.trace (matExp A) = ∑ i : Fin n, Real.exp (hA.eigenvalues i) := by
  rw [matExp_spectral hA]
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]

lemma matExp_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (matExp A).PosSemidef := by
  rw [matExp_spectral hA]
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hD : (Matrix.diagonal (fun i : Fin n => Real.exp (hA.eigenvalues i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => (Real.exp_pos _).le
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U

lemma matOpNorm_matExp_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (matExp A) ≤ Real.exp (matOpNorm A) := by
  change ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ), Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := ℝ)]
  dsimp only
  have hconv1 : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (A ^ k)]; simp
  have hconv2 : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • (‖A‖ : ℝ) ^ k) =
      (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (‖A‖ : ℝ) ^ k) := by
    funext k; rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) ((‖A‖ : ℝ) ^ k)]; simp
  rw [hconv1, hconv2]
  have hsumm1 : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • A ^ k‖) := by
    have h := NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ) A
    have hEq : (fun k : ℕ => ‖(k.factorial : ℚ)⁻¹ • A ^ k‖) =
        (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • A ^ k‖) :=
      funext fun k => congrArg norm (congr_fun hconv1 k)
    exact hEq ▸ h
  have hsumm2 : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (‖A‖ : ℝ) ^ k) := by
    have h := (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (𝔸 := ℝ) (‖A‖ : ℝ)).of_norm
    exact hconv2 ▸ h
  refine (norm_tsum_le_tsum_norm hsumm1).trans (hsumm1.tsum_le_tsum (fun k => ?_) hsumm2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero]; exact matOpNorm_one_le
  · exact matOpNorm_pow_le A (by omega)

/-- First-order Taylor remainder for `matExp`: if `‖A‖ ≤ 1`, then
    `‖matExp A - (1 + A)‖ ≤ ‖A‖^2`. -/
lemma matOpNorm_matExp_sub_one_add_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : matOpNorm A ≤ 1) :
    matOpNorm (matExp A - (1 + A)) ≤ matOpNorm A ^ 2 := by
  have hexp_tsum : matExp A = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k := by
    change NormedSpace.exp A = _
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
    dsimp only
    congr 1; funext k
    rw [← algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹) (A ^ k)]; simp
  have hsumm_norm : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • A ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial ‖A‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hk : k = 0
    · subst hk; simp only [pow_zero]; exact matOpNorm_one_le
    · exact matOpNorm_pow_le A (by omega)
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := hsumm_norm.of_norm
  have hhead : ∑ i ∈ Finset.range 2, (i.factorial : ℝ)⁻¹ • A ^ i = 1 + A := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul]
  have hle_term : ∀ k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2)‖ ≤
      ‖A‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ 2 := by
      have h1 : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ (k + 2) := matOpNorm_pow_le A (by omega)
      have h2 : ‖A‖ ^ (k + 2) ≤ ‖A‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hA (by omega)
      exact h1.trans h2
    have hfac : (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
      have hnat : ∀ m : ℕ, 2 ^ (m + 1) ≤ (m + 2).factorial := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ, Nat.factorial_succ]
          calc
            2 ^ (m + 1) * 2 ≤ (m + 2).factorial * 2 := Nat.mul_le_mul_right 2 ih
            _ ≤ (m + 2).factorial * (m + 3) := Nat.mul_le_mul_left _ (by omega)
            _ = (m + 3) * (m + 2).factorial := Nat.mul_comm _ _
      exact_mod_cast hnat k
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hfac
    calc
      ((k + 2).factorial : ℝ)⁻¹ * ‖A ^ (k + 2)‖
          ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖A‖ ^ 2 := mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := mul_comm _ _
  have hfin_le : ∀ N : ℕ, ‖(∑ k ∈ Finset.range (2 + N), (k.factorial : ℝ)⁻¹ • A ^ k) - (1 + A)‖ ≤
      ‖A‖ ^ 2 := by
    intro N
    have hsplit : (∑ k ∈ Finset.range (2 + N), (k.factorial : ℝ)⁻¹ • A ^ k) - (1 + A) =
        ∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2) := by
      rw [Finset.sum_range_add, hhead]
      have hshift : ∑ k ∈ Finset.range N, ((2 + k).factorial : ℝ)⁻¹ • A ^ (2 + k) =
          ∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2) :=
        Finset.sum_congr rfl fun k _ => by rw [add_comm 2 k]
      rw [hshift]; ext i j; simp
    rw [hsplit]
    calc
      ‖∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2)‖
          ≤ ∑ k ∈ Finset.range N, ‖((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ‖A‖ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ => hle_term k
      _ = ‖A‖ ^ 2 * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖A‖ ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hgeom_sum : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ M := by
            intro M
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hgeom_sum N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      _ = ‖A‖ ^ 2 := mul_one _
  have htend : Filter.Tendsto
      (fun N : ℕ => ‖(∑ k ∈ Finset.range (2 + N), (k.factorial : ℝ)⁻¹ • A ^ k) - (1 + A)‖)
      Filter.atTop (nhds ‖matExp A - (1 + A)‖) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • A ^ k)
        Filter.atTop (nhds (matExp A)) := by
      rw [hexp_tsum]; exact hsumm.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 + N), (k.factorial : ℝ)⁻¹ • A ^ k)
        Filter.atTop (nhds (matExp A)) :=
      h1.comp (Filter.tendsto_add_atTop_nat 2 |>.congr fun N => add_comm N 2)
    exact (h2.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin_le)

/-! ### Part 2: Dyadic Symmetric Norm Submultiplicativity `‖P Q‖^{2^k} ≤ ‖P^{2^k} Q^{2^k}‖` -/

lemma matOpNorm_symm_mul_sq_le {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Qᵀ = Q) :
    matOpNorm (P * Q) ^ 2 ≤ matOpNorm (P ^ 2 * Q ^ 2) := by
  have hQP2Q_herm : (Q * P ^ 2 * Q).IsHermitian := by
    rw [Matrix.IsHermitian]; change (Q * P ^ 2 * Q)ᵀ = Q * P ^ 2 * Q
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sq, Matrix.transpose_mul, hP, hQ]
    simp only [Matrix.mul_assoc]
  have hsq_eq : matOpNorm (P * Q) ^ 2 = matOpNorm (Q * P ^ 2 * Q) := by
    have h1 : matOpNorm (P * Q) ^ 2 = matOpNorm ((P * Q)ᵀ * (P * Q)) := by
      change ‖P * Q‖ ^ 2 = ‖star (P * Q) * (P * Q)‖
      rw [sq, CStarRing.norm_star_mul_self]
    rw [h1, Matrix.transpose_mul, hP, hQ]
    congr 1; rw [sq]; simp only [Matrix.mul_assoc]
  rw [hsq_eq]
  by_cases hn : n = 0
  · subst hn
    have h0 : Q * P ^ 2 * Q = 0 := by ext i; exact Fin.elim0 i
    rw [h0, matOpNorm_zero]; exact matOpNorm_nonneg _
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin n => |hQP2Q_herm.eigenvalues i|) hnonempty
    set lam0 := hQP2Q_herm.eigenvalues i₀
    have hnorm_le : matOpNorm (Q * P ^ 2 * Q) ≤ |lam0| := by
      let U : Matrix (Fin n) (Fin n) ℝ := (hQP2Q_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      let lam := hQP2Q_herm.eigenvalues
      have hspec : Q * P ^ 2 * Q = U * Matrix.diagonal lam * Uᵀ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hQP2Q_herm.spectral_theorem
      have hU_op : matOpNorm U ≤ 1 := by
        have hsq : matOpNorm U ^ 2 ≤ 1 := by
          change ‖U‖ ^ 2 ≤ 1
          rw [sq, ← CStarRing.norm_star_mul_self]
          have : star U * U = 1 := Unitary.coe_star_mul_self hQP2Q_herm.eigenvectorUnitary
          rw [this]; exact matOpNorm_one_le
        nlinarith [matOpNorm_nonneg U]
      have hUt_op : matOpNorm Uᵀ ≤ 1 := by
        rw [matOpNorm_transpose_eq]; exact hU_op
      have hD_op : matOpNorm (Matrix.diagonal lam) ≤ |lam0| := by
        change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam)‖ ≤ |lam0|
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
        have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam)) v =
            WithLp.toLp 2 ((Matrix.diagonal lam).mulVec (WithLp.ofLp v)) := rfl
        rw [happly, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq (abs_nonneg lam0),
          ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
        have hle := hi₀ i (Finset.mem_univ i)
        have hsq : lam i ^ 2 ≤ lam0 ^ 2 := by
          rw [← sq_abs (lam i), ← sq_abs lam0]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [hspec]
      calc
        matOpNorm (U * Matrix.diagonal lam * Uᵀ)
            ≤ matOpNorm U * matOpNorm (Matrix.diagonal lam) * matOpNorm Uᵀ :=
              (matOpNorm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
        _ ≤ 1 * |lam0| * 1 := by
              have h1 : matOpNorm U * matOpNorm (Matrix.diagonal lam) ≤ 1 * |lam0| :=
                mul_le_mul hU_op hD_op (matOpNorm_nonneg _) zero_le_one
              exact mul_le_mul h1 hUt_op (matOpNorm_nonneg _) (by positivity)
        _ = |lam0| := by ring
    by_cases hlam0 : lam0 = 0
    · rw [hlam0, abs_zero] at hnorm_le; exact hnorm_le.trans (matOpNorm_nonneg _)
    · let v : Fin n → ℝ := WithLp.ofLp (hQP2Q_herm.eigenvectorBasis i₀)
      have hv_eig : (Q * P ^ 2 * Q).mulVec v = lam0 • v := by
        simpa [v, lam0] using hQP2Q_herm.mulVec_eigenvectorBasis i₀
      have hv_ne : v ≠ 0 := by
        intro h0
        have hnorm1 : ‖hQP2Q_herm.eigenvectorBasis i₀‖ = 1 :=
          hQP2Q_herm.eigenvectorBasis.orthonormal.1 i₀
        have : hQP2Q_herm.eigenvectorBasis i₀ = 0 := by
          ext i; exact congr_fun h0 i
        rw [this, norm_zero] at hnorm1; norm_num at hnorm1
      let u : Fin n → ℝ := (P ^ 2 * Q).mulVec v
      have hu_ne : u ≠ 0 := by
        intro h0
        have h1 : (Q * P ^ 2 * Q).mulVec v = Q.mulVec u := by
          dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h0, Matrix.mulVec_zero, hv_eig] at h1
        have : v = 0 := (smul_eq_zero.mp h1).resolve_left hlam0
        exact hv_ne this
      have hu_eig : (P ^ 2 * Q ^ 2).mulVec u = lam0 • u := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, show P ^ 2 * Q ^ 2 * (P ^ 2 * Q) = (P ^ 2 * Q) * (Q * P ^ 2 * Q) by
          rw [sq Q]; simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul]
      have hact := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (P ^ 2 * Q ^ 2))
        (WithLp.toLp 2 u)
      have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (P ^ 2 * Q ^ 2)) (WithLp.toLp 2 u) =
          lam0 • WithLp.toLp 2 u := by
        change WithLp.toLp 2 ((P ^ 2 * Q ^ 2).mulVec u) = _
        rw [hu_eig]; rfl
      rw [happly, norm_smul, Real.norm_eq_abs] at hact
      have hunorm_pos : 0 < ‖WithLp.toLp 2 u‖ := by
        rw [norm_pos_iff]
        intro h0; apply hu_ne; ext i; exact congr_fun (congrArg WithLp.ofLp h0) i
      exact hnorm_le.trans (le_of_mul_le_mul_right hact hunorm_pos)

lemma matOpNorm_symm_mul_pow_two_le {n : ℕ} (k : ℕ) :
    ∀ (P Q : Matrix (Fin n) (Fin n) ℝ), Pᵀ = P → Qᵀ = Q →
      matOpNorm (P * Q) ^ (2 ^ k) ≤ matOpNorm (P ^ (2 ^ k) * Q ^ (2 ^ k)) := by
  induction k with
  | zero => intro P Q _ _; simp
  | succ k ih =>
    intro P Q hP hQ
    have hP2 : (P ^ 2)ᵀ = P ^ 2 := by rw [sq, Matrix.transpose_mul, hP]
    have hQ2 : (Q ^ 2)ᵀ = Q ^ 2 := by rw [sq, Matrix.transpose_mul, hQ]
    calc
      matOpNorm (P * Q) ^ (2 ^ (k + 1))
          = (matOpNorm (P * Q) ^ 2) ^ (2 ^ k) := by rw [pow_succ', ← pow_mul]
      _ ≤ matOpNorm (P ^ 2 * Q ^ 2) ^ (2 ^ k) :=
          pow_le_pow_left₀ (sq_nonneg _) (matOpNorm_symm_mul_sq_le P Q hP hQ) (2 ^ k)
      _ ≤ matOpNorm ((P ^ 2) ^ (2 ^ k) * (Q ^ 2) ^ (2 ^ k)) := ih (P ^ 2) (Q ^ 2) hP2 hQ2
      _ = matOpNorm (P ^ (2 ^ (k + 1)) * Q ^ (2 ^ (k + 1))) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ']

/-! ### Part 3: Compound Matrices, Cauchy–Binet, and PSD Compound Operator Norm -/

abbrev SubsetIdx (n r : ℕ) := { s : Finset (Fin n) // s ∈ Finset.powersetCard r Finset.univ }

def subsetEmb {n r : ℕ} (K : SubsetIdx n r) : Fin r ↪o Fin n :=
  K.1.orderEmbOfFin (Finset.mem_powersetCard.mp K.2).2

/-- Reindex `SubsetIdx n r` by `Fin (n.choose r)` so we can apply `matOpNorm` / `matOpNorm_symm_mul_pow_two_le`! -/
noncomputable def subsetFinEquiv (n r : ℕ) : Fin (Nat.choose n r) ≃ SubsetIdx n r :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])).symm

/-- The `r`-th compound matrix `C_r(A)` indexed by `Fin (n.choose r)`. -/
noncomputable def compoundMat {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (Nat.choose n r)) (Fin (Nat.choose n r)) ℝ :=
  Matrix.of fun a b =>
    (A.submatrix (subsetEmb (subsetFinEquiv n r a)) (subsetEmb (subsetFinEquiv n r b))).det

/-- **Cauchy–Binet identity**:
    `det(X * Y) = ∑ K : SubsetIdx n r, det(X[:, K]) * det(Y[K, :])`. -/
theorem cauchy_binet_det {n r : ℕ} (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) :
    (X * Y).det =
      ∑ K : SubsetIdx n r,
        (X.submatrix id (subsetEmb K)).det * (Y.submatrix (subsetEmb K) id).det := by
  classical
  -- Step 1: Expand det(X * Y) = ∑ φ : Fin r → Fin n, (∏ i, X i (φ i)) * det(Y.submatrix φ id)
  have hexp : (X * Y).det =
      ∑ φ : Fin r → Fin n, (∏ i : Fin r, X i (φ i)) * (Y.submatrix φ id).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, (X * Y)ᵀ (σ i) i =
          ∑ φ : Fin r → Fin n, (∏ i : Fin r, X i (φ i)) *
            ((Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, Y (φ i) (σ i)) := by
      intro σ
      have hprod : ∏ i : Fin r, (X * Y)ᵀ (σ i) i =
          ∑ φ : Fin r → Fin n, ∏ i : Fin r, (X i (φ i) * Y (φ i) (σ i)) := by
        simp only [Matrix.transpose_apply, Matrix.mul_apply]
        exact Fintype.prod_sum (fun i l => X i l * Y l (σ i))
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp only [Units.smul_def, zsmul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [hexp]
  -- Step 2: Drop non-injective φ
  set Inj := (Finset.univ : Finset (Fin r → Fin n)).filter Function.Injective
  have hdrop : ∑ φ : Fin r → Fin n, (∏ i : Fin r, X i (φ i)) * (Y.submatrix φ id).det =
      ∑ φ ∈ Inj, (∏ i : Fin r, X i (φ i)) * (Y.submatrix φ id).det := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun φ _ hφ => ?_
    simp only [Inj, Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hφ
    obtain ⟨i₁, i₂, heq, hne⟩ := hφ
    have hdet0 : (Y.submatrix φ id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [heq])
    rw [hdet0, mul_zero]
  rw [hdrop]
  -- Step 3: Biject (K, τ) : SubsetIdx n r × Perm (Fin r) with Inj via (K, τ) ↦ subsetEmb K ∘ τ!
  have hrhs_expand :
      ∑ K : SubsetIdx n r, (X.submatrix id (subsetEmb K)).det * (Y.submatrix (subsetEmb K) id).det =
      ∑ p : SubsetIdx n r × Equiv.Perm (Fin r),
        (∏ i : Fin r, X i (subsetEmb p.1 (p.2 i))) *
        (Y.submatrix (subsetEmb p.1 ∘ p.2) id).det := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Matrix.det_transpose (X.submatrix id (subsetEmb K)), Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hperm : (Y.submatrix (subsetEmb K ∘ τ) id).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Y.submatrix (subsetEmb K) id).det := by
      have h1 : Y.submatrix (subsetEmb K ∘ τ) id = (Y.submatrix (subsetEmb K) id).submatrix τ id := rfl
      rw [h1, Matrix.det_permute]
    rw [hperm]; ring
  rw [hrhs_expand]
  symm
  refine Finset.sum_nbij (fun p : SubsetIdx n r × Equiv.Perm (Fin r) => (subsetEmb p.1 ∘ p.2 : Fin r → Fin n))
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subsetEmb p.1).injective.comp p.2.injective⟩)
    (fun p₁ _ p₂ _ heq => ?_)
    (fun φ hφ => ?_)
    (fun p _ => rfl)
  · -- Injectivity of (K, τ) ↦ subsetEmb K ∘ τ
    dsimp only at heq
    have hK_eq : p₁.1 = p₂.1 := by
      apply Subtype.ext
      have himg : ∀ p : SubsetIdx n r × Equiv.Perm (Fin r),
          Finset.univ.image (subsetEmb p.1 ∘ p.2) = p.1.1 := by
        intro p; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
        · intro hx
          have hmem : x ∈ Set.range (subsetEmb p.1) := by
            dsimp [subsetEmb]; rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨j, hj⟩ := hmem
          exact ⟨p.2.symm j, by simp [hj]⟩
      rw [← himg p₁, ← himg p₂, heq]
    rcases p₁ with ⟨K₁, τ₁⟩; rcases p₂ with ⟨K₂, τ₂⟩; dsimp at hK_eq; subst hK_eq
    refine Prod.ext rfl (Equiv.ext fun i => ?_)
    exact (subsetEmb K₁).injective (congr_fun heq i)
  · -- Surjectivity onto Inj
    have hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    have hmem : Finset.univ.image φ ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    let K : SubsetIdx n r := ⟨Finset.univ.image φ, hmem⟩
    have hrange : ∀ i : Fin r, ∃ j : Fin r, subsetEmb K j = φ i := fun i => by
      have h1 : φ i ∈ Set.range (subsetEmb K) := by
        dsimp [subsetEmb]; rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact h1
    let f : Fin r → Fin r := fun i => Classical.choose (hrange i)
    have hf_spec : ∀ i, subsetEmb K (f i) = φ i := fun i => Classical.choose_spec (hrange i)
    have hf_inj : Function.Injective f := fun i₁ i₂ h =>
      hinj (by rw [← hf_spec i₁, ← hf_spec i₂, h])
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨(K, τ), Finset.mem_univ _, ?_⟩
    funext i; exact hf_spec i

lemma compoundMat_mul {n : ℕ} (r : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    compoundMat r (A * B) = compoundMat r A * compoundMat r B := by
  ext a b
  simp only [compoundMat, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix (subsetEmb (subsetFinEquiv n r a)) (subsetEmb (subsetFinEquiv n r b)) =
      A.submatrix (subsetEmb (subsetFinEquiv n r a)) id *
      B.submatrix id (subsetEmb (subsetFinEquiv n r b)) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, cauchy_binet_det]
  symm
  exact Fintype.sum_equiv (subsetFinEquiv n r) _ _ fun c => rfl

lemma compoundMat_one {n : ℕ} (r : ℕ) :
    compoundMat r (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext a b
  simp only [compoundMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (subsetEmb (subsetFinEquiv n r a))
        (subsetEmb (subsetFinEquiv n r a)) = 1 := by
      ext i j; simp [Matrix.one_apply, (subsetEmb _).injective.eq_iff]
    rw [h1, Matrix.det_one]
  · simp only [hab, ↓reduceIte]
    have hne : (subsetFinEquiv n r a).1 ≠ (subsetFinEquiv n r b).1 := fun h =>
      hab ((subsetFinEquiv n r).injective (Subtype.ext h))
    -- Two distinct subsets of the same cardinality r have an element in a \ b → zero row!
    have hex : ∃ i : Fin r, subsetEmb (subsetFinEquiv n r a) i ∉ (subsetFinEquiv n r b).1 := by
      by_contra hall; push Not at hall
      have hsub : (subsetFinEquiv n r a).1 ⊆ (subsetFinEquiv n r b).1 := by
        intro x hx
        have hmem : x ∈ Set.range (subsetEmb (subsetFinEquiv n r a)) := by
          dsimp [subsetEmb]; rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hmem
        exact hall i
      have hcard : (subsetFinEquiv n r a).1.card = (subsetFinEquiv n r b).1.card := by
        rw [(Finset.mem_powersetCard.mp (subsetFinEquiv n r a).2).2,
          (Finset.mem_powersetCard.mp (subsetFinEquiv n r b).2).2]
      exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    have hne' : subsetEmb (subsetFinEquiv n r a) i₀ ≠ subsetEmb (subsetFinEquiv n r b) j := fun h =>
      hi₀ (h ▸ Finset.orderEmbOfFin_mem _ _ _)
    simp [hne']

lemma compoundMat_transpose {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (compoundMat r A)ᵀ = compoundMat r Aᵀ := by
  ext a b
  simp only [compoundMat, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Matrix.det_transpose]
  rfl

lemma compoundMat_pow {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    compoundMat r (A ^ m) = (compoundMat r A) ^ m := by
  induction m with
  | zero => simp [compoundMat_one]
  | succ m ih => rw [pow_succ, pow_succ, compoundMat_mul, ih]

lemma compoundMat_diagonal {n : ℕ} (r : ℕ) (d : Fin n → ℝ) :
    compoundMat r (Matrix.diagonal d) =
      Matrix.diagonal (fun a : Fin (Nat.choose n r) => ∏ i ∈ (subsetFinEquiv n r a).1, d i) := by
  ext a b
  simp only [compoundMat, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have hsub : (Matrix.diagonal d).submatrix (subsetEmb (subsetFinEquiv n r a))
        (subsetEmb (subsetFinEquiv n r a)) =
        Matrix.diagonal (fun i : Fin r => d (subsetEmb (subsetFinEquiv n r a) i)) := by
      ext i j; simp [Matrix.diagonal_apply, (subsetEmb _).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
    refine Finset.prod_nbij (fun i : Fin r => subsetEmb (subsetFinEquiv n r a) i)
      (fun i _ => Finset.orderEmbOfFin_mem _ _ _)
      (fun i₁ _ i₂ _ h => (subsetEmb _).injective h)
      (fun x hx => by
        have : x ∈ Set.range (subsetEmb (subsetFinEquiv n r a)) := by
          dsimp [subsetEmb]; rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := this; exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · simp only [hab, ↓reduceIte]
    have hne : (subsetFinEquiv n r a).1 ≠ (subsetFinEquiv n r b).1 := fun h =>
      hab ((subsetFinEquiv n r).injective (Subtype.ext h))
    have hex : ∃ i : Fin r, subsetEmb (subsetFinEquiv n r a) i ∉ (subsetFinEquiv n r b).1 := by
      by_contra hall; push Not at hall
      have hsub : (subsetFinEquiv n r a).1 ⊆ (subsetFinEquiv n r b).1 := by
        intro x hx
        have hmem : x ∈ Set.range (subsetEmb (subsetFinEquiv n r a)) := by
          dsimp [subsetEmb]; rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hmem; exact hall i
      have hcard : (subsetFinEquiv n r a).1.card = (subsetFinEquiv n r b).1.card := by
        rw [(Finset.mem_powersetCard.mp (subsetFinEquiv n r a).2).2,
          (Finset.mem_powersetCard.mp (subsetFinEquiv n r b).2).2]
      exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    have hne' : subsetEmb (subsetFinEquiv n r a) i₀ ≠ subsetEmb (subsetFinEquiv n r b) j := fun h =>
      hi₀ (h ▸ Finset.orderEmbOfFin_mem _ _ _)
    simp [hne']

/-- Operator norm of `compoundMat r H` for a real symmetric PSD matrix `H`:
    `matOpNorm (compoundMat r H) = max_{|K| = r} ∏_{i ∈ K} hH.eigenvalues i` (for `r ≤ n`). -/
lemma matOpNorm_compoundMat_psd {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hnn : ∀ i, 0 ≤ hH.eigenvalues i) {r : ℕ} (hr : r ≤ n) :
    ∀ K : Finset (Fin n), K.card = r →
      (∏ i ∈ K, hH.eigenvalues i) ≤ matOpNorm (compoundMat r H) ∧
      (∀ (M : ℝ), (∀ K' : Finset (Fin n), K'.card = r → ∏ i ∈ K', hH.eigenvalues i ≤ M) →
        matOpNorm (compoundMat r H) ≤ M) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let CU := compoundMat r U
  have hCU1 : CU * CUᵀ = 1 := by
    dsimp [CU]; rw [compoundMat_transpose, ← compoundMat_mul, hU1, compoundMat_one]
  have hCU2 : CUᵀ * CU = 1 := by
    dsimp [CU]; rw [compoundMat_transpose, ← compoundMat_mul, hU2, compoundMat_one]
  let diagProd : Fin (Nat.choose n r) → ℝ := fun a => ∏ i ∈ (subsetFinEquiv n r a).1, hH.eigenvalues i
  have hCH : compoundMat r H = CU * Matrix.diagonal diagProd * CUᵀ := by
    conv_lhs => rw [hspec]
    rw [compoundMat_mul, compoundMat_mul, compoundMat_diagonal, ← compoundMat_transpose]
  have hCU_op : matOpNorm CU ≤ 1 := by
    have hsq : matOpNorm CU ^ 2 ≤ 1 := by
      change ‖CU‖ ^ 2 ≤ 1
      rw [sq, ← CStarRing.norm_star_mul_self]
      have : star CU * CU = 1 := hCU2
      rw [this]; exact matOpNorm_one_le
    nlinarith [matOpNorm_nonneg CU]
  have hCUt_op : matOpNorm CUᵀ ≤ 1 := by
    rw [matOpNorm_transpose_eq]; exact hCU_op
  have hnorm_eq : matOpNorm (compoundMat r H) = matOpNorm (Matrix.diagonal diagProd) := by
    have h1 : matOpNorm (compoundMat r H) ≤ matOpNorm (Matrix.diagonal diagProd) := by
      rw [hCH]
      calc
        matOpNorm (CU * Matrix.diagonal diagProd * CUᵀ)
            ≤ matOpNorm CU * matOpNorm (Matrix.diagonal diagProd) * matOpNorm CUᵀ :=
              (matOpNorm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
        _ ≤ 1 * matOpNorm (Matrix.diagonal diagProd) * 1 := by
              have ha : matOpNorm CU * matOpNorm (Matrix.diagonal diagProd) ≤
                  1 * matOpNorm (Matrix.diagonal diagProd) :=
                mul_le_mul_of_nonneg_right hCU_op (matOpNorm_nonneg _)
              exact mul_le_mul ha hCUt_op (matOpNorm_nonneg _)
                (mul_nonneg zero_le_one (matOpNorm_nonneg _))
        _ = matOpNorm (Matrix.diagonal diagProd) := by ring
    have h2 : matOpNorm (Matrix.diagonal diagProd) ≤ matOpNorm (compoundMat r H) := by
      have hinv : Matrix.diagonal diagProd = CUᵀ * compoundMat r H * CU := by
        rw [hCH, Matrix.mul_assoc, Matrix.mul_assoc, hCU2, Matrix.mul_one, ← Matrix.mul_assoc,
          hCU2, Matrix.one_mul]
      rw [hinv]
      calc
        matOpNorm (CUᵀ * compoundMat r H * CU)
            ≤ matOpNorm CUᵀ * matOpNorm (compoundMat r H) * matOpNorm CU :=
              (matOpNorm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
        _ ≤ 1 * matOpNorm (compoundMat r H) * 1 := by
              have ha : matOpNorm CUᵀ * matOpNorm (compoundMat r H) ≤
                  1 * matOpNorm (compoundMat r H) :=
                mul_le_mul_of_nonneg_right hCUt_op (matOpNorm_nonneg _)
              exact mul_le_mul ha hCU_op (matOpNorm_nonneg _)
                (mul_nonneg zero_le_one (matOpNorm_nonneg _))
        _ = matOpNorm (compoundMat r H) := by ring
    exact le_antisymm h1 h2
  intro K hK
  constructor
  · have hKmem : K ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK⟩
    let a : Fin (Nat.choose n r) := (subsetFinEquiv n r).symm ⟨K, hKmem⟩
    have ha : diagProd a = ∏ i ∈ K, hH.eigenvalues i := by
      dsimp [diagProd, a]; simp
    have hnn_a : 0 ≤ diagProd a := by
      rw [ha]; exact Finset.prod_nonneg fun i _ => hnn i
    rw [← ha, hnorm_eq]
    have hent := abs_entry_le_matOpNorm (Matrix.diagonal diagProd) a a
    simp only [Matrix.diagonal_apply_eq, abs_of_nonneg hnn_a] at hent
    exact hent
  · intro M hM
    rw [hnorm_eq]
    have hMnn : 0 ≤ M := by
      have hpos : 0 < Nat.choose n r := Nat.choose_pos hr
      have ha0 := hM (subsetFinEquiv n r ⟨0, hpos⟩).1
        (Finset.mem_powersetCard.mp (subsetFinEquiv n r ⟨0, hpos⟩).2).2
      exact (Finset.prod_nonneg fun i _ => hnn i).trans ha0
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal diagProd)‖ ≤ M
    refine ContinuousLinearMap.opNorm_le_bound _ hMnn fun v => ?_
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal diagProd)) v =
        WithLp.toLp 2 ((Matrix.diagonal diagProd).mulVec (WithLp.ofLp v)) := rfl
    rw [happly, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq hMnn,
      ← Real.sqrt_mul (sq_nonneg M)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    have hnn_a : 0 ≤ diagProd a := Finset.prod_nonneg fun i _ => hnn i
    have hle_a : diagProd a ≤ M :=
      hM (subsetFinEquiv n r a).1 (Finset.mem_powersetCard.mp (subsetFinEquiv n r a).2).2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn_a hle_a 2) (sq_nonneg _)

/-- Continuity of `compoundMat r : Matrix (Fin n) (Fin n) ℝ → Matrix ... ℝ`! -/
lemma continuous_compoundMat {n : ℕ} (r : ℕ) :
    Continuous (compoundMat (n := n) r) := by
  -- Entrywise continuity implies continuity in finite-dimensional normed space (equivalence of norms)
  have hcont_entry : ∀ a b : Fin (Nat.choose n r),
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => compoundMat r A a b) := by
    intro a b
    have hent : ∀ i j : Fin n, Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) := fun i j =>
      (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact abs_entry_le_matOpNorm (X - Y) i j).continuous
    unfold compoundMat
    simp only [Matrix.of_apply, Matrix.det_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    fun_prop
  -- Bound matOpNorm X ≤ ∑ a, ∑ b, |X a b| (Frobenius ≤ L1) to upgrade entrywise continuity!
  have hop_le_sum : ∀ X : Matrix (Fin (Nat.choose n r)) (Fin (Nat.choose n r)) ℝ,
      ‖X‖ ≤ ∑ a, ∑ b, |X a b| := by
    intro X
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ ≤ ∑ a, ∑ b, |X a b|
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) X) v =
        WithLp.toLp 2 (X.mulVec (WithLp.ofLp v)) := rfl
    rw [happly, PiLp.norm_eq_of_L2]
    have hv_entry : ∀ b, |WithLp.ofLp v b| ≤ ‖v‖ := fun b => by
      rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      simpa [sq_abs] using Finset.single_le_sum (f := fun j => ‖WithLp.ofLp v j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hrow : ∀ a, |(X.mulVec (WithLp.ofLp v)) a| ≤ (∑ b, |X a b|) * ‖v‖ := fun a => by
      simp only [Matrix.mulVec, dotProduct]
      calc
        |∑ b, X a b * WithLp.ofLp v b| ≤ ∑ b, |X a b * WithLp.ofLp v b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, |X a b| * |WithLp.ofLp v b| := Finset.sum_congr rfl fun b _ => abs_mul _ _
        _ ≤ ∑ b, |X a b| * ‖v‖ := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hv_entry b) (abs_nonneg _)
        _ = (∑ b, |X a b|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    have hsq : ∑ a, |(X.mulVec (WithLp.ofLp v)) a| ^ 2 ≤ ((∑ a, ∑ b, |X a b|) * ‖v‖) ^ 2 := by
      have h1 : ∑ a, |(X.mulVec (WithLp.ofLp v)) a| ^ 2 ≤
          (∑ a, |(X.mulVec (WithLp.ofLp v)) a|) ^ 2 := by
        have hsum_sq : ∀ (s : Finset (Fin (Nat.choose n r))) (f : Fin (Nat.choose n r) → ℝ),
            (∀ i ∈ s, 0 ≤ f i) → ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
            have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            have h2 : 0 ≤ 2 * f x * ∑ i ∈ s, f i :=
              mul_nonneg (mul_nonneg (by norm_num) (hf x (Finset.mem_insert_self _ _)))
                (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
            linarith
        exact hsum_sq Finset.univ _ (fun _ _ => abs_nonneg _)
      have h2 : ∑ a, |(X.mulVec (WithLp.ofLp v)) a| ≤ (∑ a, ∑ b, |X a b|) * ‖v‖ := by
        calc
          ∑ a, |(X.mulVec (WithLp.ofLp v)) a| ≤ ∑ a, (∑ b, |X a b|) * ‖v‖ :=
            Finset.sum_le_sum fun a _ => hrow a
          _ = (∑ a, ∑ b, |X a b|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h2 2)
    have hle_rhs : 0 ≤ (∑ a, ∑ b, |X a b|) * ‖v‖ :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_sq hle_rhs]
    refine Real.sqrt_le_sqrt ?_
    simpa [Real.norm_eq_abs] using hsq
  rw [Metric.continuous_iff]
  intro A ε hε
  by_cases hcard : Nat.choose n r = 0
  · refine ⟨1, zero_lt_one, fun B _ => ?_⟩
    have h0 : compoundMat r B - compoundMat r A = 0 := by
      ext a; exact absurd a.2 (by omega)
    rw [dist_eq_norm, h0, norm_zero]; exact hε
  · let N2 : ℝ := ((Nat.choose n r : ℝ) ^ 2)
    have hN2_pos : 0 < N2 := by dsimp [N2]; positivity
    have hδ_each : ∀ p : Fin (Nat.choose n r) × Fin (Nat.choose n r),
        ∃ δ > 0, ∀ B, dist B A < δ → |compoundMat r B p.1 p.2 - compoundMat r A p.1 p.2| < ε / (2 * N2) := by
      intro p
      have hc := Metric.continuous_iff.mp (hcont_entry p.1 p.2) A (ε / (2 * N2)) (by positivity)
      simpa [Real.dist_eq] using hc
    choose δ hδ_pos hδ using hδ_each
    have hnonempty : (Finset.univ : Finset (Fin (Nat.choose n r) × Fin (Nat.choose n r))).Nonempty := by
      have hpos : 0 < Nat.choose n r := Nat.pos_of_ne_zero hcard
      exact ⟨(⟨0, hpos⟩, ⟨0, hpos⟩), Finset.mem_univ _⟩
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ δ hnonempty
    refine ⟨δ p₀, hδ_pos p₀, fun B hB => ?_⟩
    rw [dist_eq_norm]
    refine (hop_le_sum (compoundMat r B - compoundMat r A)).trans_lt ?_
    have hsum : ∑ a, ∑ b, |(compoundMat r B - compoundMat r A) a b| ≤
        ∑ _a : Fin (Nat.choose n r), ∑ _b : Fin (Nat.choose n r), (ε / (2 * N2)) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hlt : dist B A < δ (a, b) := lt_of_lt_of_le hB (hp₀ (a, b) (Finset.mem_univ _))
      exact (hδ (a, b) B hlt).le
    refine hsum.trans_lt ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hval : (Nat.choose n r : ℝ) * ((Nat.choose n r : ℝ) * (ε / (2 * N2))) = ε / 2 := by
      dsimp [N2]; field_simp
    linarith

/-! ### Part 4: Symmetric Lie–Trotter Product Formula & Weak Log-Majorization -/

/-- Telescoping matrix power difference bound:
    `‖X^m - Y^m‖ ≤ m * M^(m-1) * ‖X - Y‖` whenever `‖X‖ ≤ M`, `‖Y‖ ≤ M` (`M ≥ 1`). -/
lemma matOpNorm_pow_sub_pow_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hX : matOpNorm X ≤ M) (hY : matOpNorm Y ≤ M) :
    ∀ m : ℕ, matOpNorm (X ^ m - Y ^ m) ≤ (m : ℝ) * M ^ m * matOpNorm (X - Y) := by
  intro m
  induction m with
  | zero => simp [matOpNorm_zero]
  | succ m ih =>
    have hsplit : X ^ (m + 1) - Y ^ (m + 1) = X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hsplit]
    have hXm : matOpNorm (X ^ m) ≤ M ^ m := by
      by_cases hm : m = 0
      · subst hm; simp only [pow_zero]; exact matOpNorm_one_le
      · exact (matOpNorm_pow_le X (by omega)).trans (pow_le_pow_left₀ (matOpNorm_nonneg _) hX m)
    have hMnn : 0 ≤ M := by linarith
    calc
      matOpNorm (X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y)
          ≤ matOpNorm (X ^ m * (X - Y)) + matOpNorm ((X ^ m - Y ^ m) * Y) := matOpNorm_add_le _ _
      _ ≤ matOpNorm (X ^ m) * matOpNorm (X - Y) + matOpNorm (X ^ m - Y ^ m) * matOpNorm Y :=
          add_le_add (matOpNorm_mul_le _ _) (matOpNorm_mul_le _ _)
      _ ≤ M ^ m * matOpNorm (X - Y) + ((m : ℝ) * M ^ m * matOpNorm (X - Y)) * M :=
          add_le_add (mul_le_mul_of_nonneg_right hXm (matOpNorm_nonneg _))
            (mul_le_mul ih hY (matOpNorm_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hMnn m)) (matOpNorm_nonneg _)))
      _ ≤ M ^ (m + 1) * matOpNorm (X - Y) + (m : ℝ) * M ^ (m + 1) * matOpNorm (X - Y) := by
          have hpow : M ^ m ≤ M ^ (m + 1) := by
            rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) m]
          have h1 : M ^ m * matOpNorm (X - Y) ≤ M ^ (m + 1) * matOpNorm (X - Y) :=
            mul_le_mul_of_nonneg_right hpow (matOpNorm_nonneg _)
          have h2 : ((m : ℝ) * M ^ m * matOpNorm (X - Y)) * M = (m : ℝ) * M ^ (m + 1) * matOpNorm (X - Y) := by
            rw [pow_succ]; ring
          linarith
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * matOpNorm (X - Y) := by push_cast; ring

/-- **Symmetric Lie–Trotter Product Formula** along powers of `2`:
    `((exp(A / 2^{k+1}) * exp(B / 2^k) * exp(A / 2^{k+1}))^(2^k)) → exp(A + B)`. -/
theorem lie_trotter_symm_dyadic {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        (matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) *
         matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) *
         matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) ^ (2 ^ k))
      Filter.atTop (nhds (matExp (A + B))) := by
  let C : ℝ := matOpNorm A + matOpNorm B + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [matOpNorm_nonneg A, matOpNorm_nonneg B]
  -- Bound the norm difference by O(2^{-k}) for all 2^k ≥ C!
  have hbound : ∀ k : ℕ, C ≤ ((2 ^ k : ℕ) : ℝ) →
      matOpNorm ((matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) *
         matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) *
         matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) ^ (2 ^ k) - matExp (A + B)) ≤
      (20 * C ^ 2 * Real.exp (2 * C)) / ((2 ^ k : ℕ) : ℝ) := by
    intro k hk
    set m : ℕ := 2 ^ k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have h2m : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (m : ℝ) := by dsimp [m]; rw [pow_succ]; push_cast; ring
    let X := matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) *
      matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) *
      matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)
    let Y := matExp (((m : ℝ)⁻¹) • (A + B))
    have hYm : Y ^ m = matExp (A + B) := by
      rw [← matExp_nsmul, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    -- Norms of small scalings are ≤ 1
    have hA_sm : matOpNorm (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) ≤ C / (2 * (m : ℝ)) := by
      rw [h2m, matOpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [matOpNorm_nonneg B]) (by positivity)
    have hB_sm : matOpNorm (((m : ℝ)⁻¹) • B) ≤ C / (m : ℝ) := by
      rw [matOpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [matOpNorm_nonneg A]) hm_pos.le
    have hAB_sm : matOpNorm (((m : ℝ)⁻¹) • (A + B)) ≤ C / (m : ℝ) := by
      rw [matOpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      exact (matOpNorm_add_le A B).trans (by dsimp [C]; linarith)
    have hCm1 : C / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hk
    have hC2m_eq : C / (2 * (m : ℝ)) = (C / (m : ℝ)) / 2 := by ring
    have hA_le_half : matOpNorm (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) ≤ 1 / 2 := by
      linarith [hA_sm, hC2m_eq, hCm1]
    have hA_le_Cm : matOpNorm (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) ≤ C / (m : ℝ) := by
      have hCmnn : 0 ≤ C / (m : ℝ) := by positivity
      linarith [hA_sm, hC2m_eq]
    have hA_le1 : matOpNorm (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) ≤ 1 := by linarith [hA_le_half]
    have hB_le1 : matOpNorm (((m : ℝ)⁻¹) • B) ≤ 1 := hB_sm.trans hCm1
    have hAB_le1 : matOpNorm (((m : ℝ)⁻¹) • (A + B)) ≤ 1 := hAB_sm.trans hCm1
    -- Norms of X, Y ≤ exp(2 C / m)
    have hX_norm : matOpNorm X ≤ Real.exp (2 * C / (m : ℝ)) := by
      dsimp [X]
      calc
        matOpNorm _ ≤ matOpNorm (matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) *
            matOpNorm (matExp (((m : ℝ)⁻¹) • B)) *
            matOpNorm (matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) :=
          (matOpNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
        _ ≤ Real.exp (C / (2 * (m : ℝ))) * Real.exp (C / (m : ℝ)) * Real.exp (C / (2 * (m : ℝ))) := by
          have h1 := (matOpNorm_matExp_le _).trans (Real.exp_le_exp.mpr hA_sm)
          have h2 := (matOpNorm_matExp_le _).trans (Real.exp_le_exp.mpr hB_sm)
          have h12 := mul_le_mul h1 h2 (matOpNorm_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul h12 h1 (matOpNorm_nonneg _) (by positivity)
        _ = Real.exp (2 * C / (m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hY_norm : matOpNorm Y ≤ Real.exp (2 * C / (m : ℝ)) := by
      refine (matOpNorm_matExp_le _).trans (Real.exp_le_exp.mpr (hAB_sm.trans ?_))
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    -- Difference ‖X - Y‖ ≤ 20 * C^2 / m^2 via first-order Taylor of each exponential!
    let Ea := matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)
    let Eb := matExp (((m : ℝ)⁻¹) • B)
    let Aa := ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A
    let Bb := ((m : ℝ)⁻¹) • B
    let Ra := Ea - (1 + Aa)
    let Rb := Eb - (1 + Bb)
    let Ry := Y - (1 + ((m : ℝ)⁻¹) • (A + B))
    have hRa : matOpNorm Ra ≤ (C / (m : ℝ)) ^ 2 :=
      (matOpNorm_matExp_sub_one_add_le Aa hA_le1).trans
        (pow_le_pow_left₀ (matOpNorm_nonneg _) hA_le_Cm 2)
    have hRb : matOpNorm Rb ≤ (C / (m : ℝ)) ^ 2 :=
      (matOpNorm_matExp_sub_one_add_le Bb hB_le1).trans
        (pow_le_pow_left₀ (matOpNorm_nonneg _) hB_sm 2)
    have hRy : matOpNorm Ry ≤ (C / (m : ℝ)) ^ 2 :=
      (matOpNorm_matExp_sub_one_add_le _ hAB_le1).trans
        (pow_le_pow_left₀ (matOpNorm_nonneg _) hAB_sm 2)
    have hEa_le : matOpNorm Ea ≤ 3 := by
      have h1 := (matOpNorm_matExp_le Aa).trans (Real.exp_le_exp.mpr hA_le1)
      linarith [Real.exp_one_lt_d9]
    have hEb_le : matOpNorm Eb ≤ 3 := by
      have h1 := (matOpNorm_matExp_le Bb).trans (Real.exp_le_exp.mpr hB_le1)
      linarith [Real.exp_one_lt_d9]
    have hAa_le : matOpNorm Aa ≤ C / (m : ℝ) := hA_le_Cm
    have h1_le : matOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := matOpNorm_one_le
    have h1Aa_le : matOpNorm (1 + Aa) ≤ 2 :=
      (matOpNorm_add_le 1 Aa).trans (by linarith [h1_le, hA_le1])
    have h1Bb_le : matOpNorm (1 + Bb) ≤ 2 :=
      (matOpNorm_add_le 1 Bb).trans (by linarith [h1_le, hB_le1])
    have hlin_eq : (1 + Aa) * (1 + Bb) * (1 + Aa) - (1 + ((m : ℝ)⁻¹) • (A + B)) =
        Aa * Bb + Bb * Aa + Aa * Aa + Aa * Bb * Aa := by
      have h2Aa : Aa + Aa = ((m : ℝ)⁻¹) • A := by
        dsimp [Aa]; rw [h2m, ← add_smul]; congr 1; field_simp; ring
      rw [smul_add, ← h2Aa]
      noncomm_ring
    have hX_decomp : X - Y =
        Ra * Eb * Ea + (1 + Aa) * Rb * Ea + (1 + Aa) * (1 + Bb) * Ra +
        (Aa * Bb + Bb * Aa + Aa * Aa + Aa * Bb * Aa) - Ry := by
      have hY_eq : Y = (1 + ((m : ℝ)⁻¹) • (A + B)) + Ry := by dsimp [Ry]; abel
      have hX_eq : X - (1 + Aa) * (1 + Bb) * (1 + Aa) =
          Ra * Eb * Ea + (1 + Aa) * Rb * Ea + (1 + Aa) * (1 + Bb) * Ra := by
        change Ea * Eb * Ea - (1 + Aa) * (1 + Bb) * (1 + Aa) = _
        have h1 : Ea * Eb * Ea - (1 + Aa) * Eb * Ea = Ra * Eb * Ea := by
          rw [← sub_mul, ← sub_mul]
        have h2 : (1 + Aa) * Eb * Ea - (1 + Aa) * (1 + Bb) * Ea = (1 + Aa) * Rb * Ea := by
          rw [← sub_mul, ← mul_sub]
        have h3 : (1 + Aa) * (1 + Bb) * Ea - (1 + Aa) * (1 + Bb) * (1 + Aa) =
            (1 + Aa) * (1 + Bb) * Ra := by
          rw [← mul_sub]
        calc
          Ea * Eb * Ea - (1 + Aa) * (1 + Bb) * (1 + Aa)
              = (Ea * Eb * Ea - (1 + Aa) * Eb * Ea) +
                ((1 + Aa) * Eb * Ea - (1 + Aa) * (1 + Bb) * Ea) +
                ((1 + Aa) * (1 + Bb) * Ea - (1 + Aa) * (1 + Bb) * (1 + Aa)) := by abel
          _ = Ra * Eb * Ea + (1 + Aa) * Rb * Ea + (1 + Aa) * (1 + Bb) * Ra := by rw [h1, h2, h3]
      calc
        X - Y = (X - (1 + Aa) * (1 + Bb) * (1 + Aa)) +
            ((1 + Aa) * (1 + Bb) * (1 + Aa) - (1 + ((m : ℝ)⁻¹) • (A + B))) - Ry := by
              rw [hY_eq]; abel
        _ = _ := by rw [hX_eq, hlin_eq]
    have hXY : matOpNorm (X - Y) ≤ 20 * (C / (m : ℝ)) ^ 2 := by
      rw [hX_decomp]
      have ht1 : matOpNorm (Ra * Eb * Ea) ≤ 9 * (C / (m : ℝ)) ^ 2 := by
        calc
          matOpNorm (Ra * Eb * Ea) ≤ matOpNorm Ra * matOpNorm Eb * matOpNorm Ea :=
            (matOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
          _ ≤ (C / (m : ℝ)) ^ 2 * 3 * 3 := by
            have ha := mul_le_mul hRa hEb_le (matOpNorm_nonneg _) (by positivity)
            exact mul_le_mul ha hEa_le (matOpNorm_nonneg _) (by positivity)
          _ = 9 * (C / (m : ℝ)) ^ 2 := by ring
      have ht2 : matOpNorm ((1 + Aa) * Rb * Ea) ≤ 6 * (C / (m : ℝ)) ^ 2 := by
        calc
          matOpNorm ((1 + Aa) * Rb * Ea) ≤ matOpNorm (1 + Aa) * matOpNorm Rb * matOpNorm Ea :=
            (matOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
          _ ≤ 2 * (C / (m : ℝ)) ^ 2 * 3 := by
            have ha := mul_le_mul h1Aa_le hRb (matOpNorm_nonneg _) (by norm_num)
            exact mul_le_mul ha hEa_le (matOpNorm_nonneg _) (by positivity)
          _ = 6 * (C / (m : ℝ)) ^ 2 := by ring
      have ht3 : matOpNorm ((1 + Aa) * (1 + Bb) * Ra) ≤ 4 * (C / (m : ℝ)) ^ 2 := by
        calc
          matOpNorm ((1 + Aa) * (1 + Bb) * Ra) ≤ matOpNorm (1 + Aa) * matOpNorm (1 + Bb) * matOpNorm Ra :=
            (matOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
          _ ≤ 2 * 2 * (C / (m : ℝ)) ^ 2 := by
            have ha := mul_le_mul h1Aa_le h1Bb_le (matOpNorm_nonneg _) (by norm_num)
            exact mul_le_mul ha hRa (matOpNorm_nonneg _) (by norm_num)
          _ = 4 * (C / (m : ℝ)) ^ 2 := by ring
      have ht4 : matOpNorm (Aa * Bb) ≤ (C / (m : ℝ)) ^ 2 :=
        (matOpNorm_mul_le _ _).trans (by
          rw [sq]; exact mul_le_mul hAa_le hB_sm (matOpNorm_nonneg _) (by positivity))
      have ht5 : matOpNorm (Bb * Aa) ≤ (C / (m : ℝ)) ^ 2 :=
        (matOpNorm_mul_le _ _).trans (by
          rw [sq]; exact mul_le_mul hB_sm hAa_le (matOpNorm_nonneg _) (by positivity))
      have ht6 : matOpNorm (Aa * Aa) ≤ (C / (m : ℝ)) ^ 2 :=
        (matOpNorm_mul_le _ _).trans (by
          rw [sq]; exact mul_le_mul hAa_le hAa_le (matOpNorm_nonneg _) (by positivity))
      have ht7 : matOpNorm (Aa * Bb * Aa) ≤ (C / (m : ℝ)) ^ 2 := by
        have h1 : matOpNorm (Aa * Bb * Aa) ≤ (C / (m : ℝ)) ^ 2 * 1 :=
          (matOpNorm_mul_le _ _).trans (mul_le_mul ht4 hA_le1 (matOpNorm_nonneg _) (by positivity))
        linarith
      -- Wait: 9 + 6 + 4 + 1 + 1 + 1 + 1 + 1 = 24! Let's check: wait we had 20 in target, let's check tighter!
      -- Notice ht1 used 3 * 3 = 9, but matOpNorm Aa ≤ C / (2m) ≤ 1/2 so matOpNorm Ea ≤ exp(1/2) ≤ 2!
      -- Let's just use hEa_le2 : matOpNorm Ea ≤ 2 (since exp(1/2) < 2 as (exp 1) < 3 < 4 ⇒ exp(1/2) < 2)!
      have hEa_le2 : matOpNorm Ea ≤ 2 := by
        have h2 := (matOpNorm_matExp_le Aa).trans (Real.exp_le_exp.mpr hA_le_half)
        have h3 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      have ht1' : matOpNorm (Ra * Eb * Ea) ≤ 6 * (C / (m : ℝ)) ^ 2 := by
        calc
          matOpNorm (Ra * Eb * Ea) ≤ matOpNorm Ra * matOpNorm Eb * matOpNorm Ea :=
            (matOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
          _ ≤ (C / (m : ℝ)) ^ 2 * 3 * 2 := by
            have ha := mul_le_mul hRa hEb_le (matOpNorm_nonneg _) (by positivity)
            exact mul_le_mul ha hEa_le2 (matOpNorm_nonneg _) (by positivity)
          _ = 6 * (C / (m : ℝ)) ^ 2 := by ring
      have ht2' : matOpNorm ((1 + Aa) * Rb * Ea) ≤ 4 * (C / (m : ℝ)) ^ 2 := by
        calc
          matOpNorm ((1 + Aa) * Rb * Ea) ≤ matOpNorm (1 + Aa) * matOpNorm Rb * matOpNorm Ea :=
            (matOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
          _ ≤ 2 * (C / (m : ℝ)) ^ 2 * 2 := by
            have ha := mul_le_mul h1Aa_le hRb (matOpNorm_nonneg _) (by norm_num)
            exact mul_le_mul ha hEa_le2 (matOpNorm_nonneg _) (by positivity)
          _ = 4 * (C / (m : ℝ)) ^ 2 := by ring
      -- Now 6 + 4 + 4 + 1 + 1 + 1 + 1 + 1 = 19 ≤ 20!
      have hadd := matOpNorm_sub_le
        (Ra * Eb * Ea + (1 + Aa) * Rb * Ea + (1 + Aa) * (1 + Bb) * Ra +
          (Aa * Bb + Bb * Aa + Aa * Aa + Aa * Bb * Aa)) Ry
      have hsum1 := matOpNorm_add_le
        (Ra * Eb * Ea + (1 + Aa) * Rb * Ea + (1 + Aa) * (1 + Bb) * Ra)
        (Aa * Bb + Bb * Aa + Aa * Aa + Aa * Bb * Aa)
      have hsum2 := matOpNorm_add_le (Ra * Eb * Ea + (1 + Aa) * Rb * Ea) ((1 + Aa) * (1 + Bb) * Ra)
      have hsum3 := matOpNorm_add_le (Ra * Eb * Ea) ((1 + Aa) * Rb * Ea)
      have hsum4 := matOpNorm_add_le (Aa * Bb + Bb * Aa + Aa * Aa) (Aa * Bb * Aa)
      have hsum5 := matOpNorm_add_le (Aa * Bb + Bb * Aa) (Aa * Aa)
      have hsum6 := matOpNorm_add_le (Aa * Bb) (Bb * Aa)
      linarith
    -- Apply telescoping bound!
    rw [← hYm]
    have hM1 : 1 ≤ Real.exp (2 * C / (m : ℝ)) := Real.one_le_exp (by positivity)
    have htel := matOpNorm_pow_sub_pow_le X Y hM1 hX_norm hY_norm m
    have hexp_pow : Real.exp (2 * C / (m : ℝ)) ^ m = Real.exp (2 * C) := by
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hm_pos.ne']
    rw [hexp_pow] at htel
    calc
      matOpNorm (X ^ m - Y ^ m)
          ≤ (m : ℝ) * Real.exp (2 * C) * matOpNorm (X - Y) := htel
      _ ≤ (m : ℝ) * Real.exp (2 * C) * (20 * (C / (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hXY (by positivity)
      _ = (20 * C ^ 2 * Real.exp (2 * C)) / (m : ℝ) := by field_simp
  -- Conclude Tendsto via Metric.tendsto_atTop!
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K0 : ℕ := Nat.ceil (max C (20 * C ^ 2 * Real.exp (2 * C) / ε)) + 1
  refine ⟨K0, fun k hk => ?_⟩
  have h2k_ge : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := k))
  have hk_ge_K0 : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0_gt : max C (20 * C ^ 2 * Real.exp (2 * C) / ε) < (K0 : ℝ) := by
    dsimp [K0]; push_cast
    linarith [Nat.le_ceil (max C (20 * C ^ 2 * Real.exp (2 * C) / ε))]
  have hC_le : C ≤ ((2 ^ k : ℕ) : ℝ) := (le_max_left _ _).trans (hK0_gt.le.trans (hk_ge_K0.trans h2k_ge))
  have hdiv_lt : 20 * C ^ 2 * Real.exp (2 * C) / ε < ((2 ^ k : ℕ) : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK0_gt (hk_ge_K0.trans h2k_ge))
  rw [dist_eq_norm]
  refine (hbound k hC_le).trans_lt ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ))]
  have := (div_lt_iff₀ hε).mp hdiv_lt
  linarith

/-- **Weak Log-Majorization**: If `a_0 ≥ ... ≥ a_{n-1} > 0` and `b_0 ≥ ... ≥ b_{n-1} > 0`
    satisfy `∏_{i < r} a_i ≤ ∏_{i < r} b_i` for every `1 ≤ r ≤ n`, then `∑_i a_i ≤ ∑_i b_i`. -/
theorem weak_log_majorization_sum_le {n : ℕ} (a b : Fin n → ℝ)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (ha_anti : Antitone a)
    (hmaj : ∀ r : ℕ, r ≤ n →
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), a i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i) :
    ∑ i : Fin n, a i ≤ ∑ i : Fin n, b i := by
  let x : Fin n → ℝ := fun i => Real.log (a i)
  let y : Fin n → ℝ := fun i => Real.log (b i)
  -- Step 1: Partial sums S r := ∑_{i < r} (x i - y i) ≤ 0 for all r ≤ n!
  let S : ℕ → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), (x i - y i)
  have hS_le : ∀ r ≤ n, S r ≤ 0 := by
    intro r hr
    have h1 := hmaj r hr
    have hp_a : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), a i :=
      Finset.prod_pos fun i _ => ha_pos i
    have hp_b : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i :=
      Finset.prod_pos fun i _ => hb_pos i
    have hlog := Real.log_le_log hp_a h1
    rw [Real.log_prod (fun i _ => (ha_pos i).ne'), Real.log_prod (fun i _ => (hb_pos i).ne')] at hlog
    dsimp [S, x, y]
    rw [Finset.sum_sub_distrib]
    linarith
  -- Step 2: By convexity of exp, a i - b i ≤ a i * (x i - y i)!
  have hconv : ∀ i : Fin n, a i - b i ≤ a i * (x i - y i) := by
    intro i
    have h1 := Real.add_one_le_exp (y i - x i)
    have hexp : Real.exp (y i - x i) = b i / a i := by
      rw [Real.exp_sub, Real.exp_log (hb_pos i), Real.exp_log (ha_pos i)]
    rw [hexp] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (ha_pos i).le
    rw [mul_div_cancel₀ _ (ha_pos i).ne'] at hmul
    linarith
  -- Step 3: Abel summation by parts proves ∑_{i < m} a i * (x i - y i) ≤ 0 for all m ≤ n!
  have habel : ∀ m : ℕ, ∀ hmn : m ≤ n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), a i * (x i - y i) ≤
        if hm : 0 < m then a ⟨m - 1, by omega⟩ * S m else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by simp
      have hS_step : S (m + 1) = S m + (x ⟨m, hm⟩ - y ⟨m, hm⟩) := by
        dsimp [S]; rw [hfilt, Finset.sum_insert hnotmem, add_comm]
      rw [hfilt, Finset.sum_insert hnotmem]
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hm0 : m = 0
      · subst hm0
        have hempty : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
        have hS0 : S 0 = 0 := by dsimp [S]; rw [hempty, Finset.sum_empty]
        have hS1 : S (0 + 1) = x ⟨0, hm⟩ - y ⟨0, hm⟩ := by rw [hS_step, hS0, zero_add]
        rw [hempty, Finset.sum_empty, add_zero, hS1]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hih := ih (by omega)
        simp only [hmpos, ↓reduceDIte] at hih
        have hanti : a ⟨m, hm⟩ ≤ a ⟨m - 1, by omega⟩ := ha_anti (by show m - 1 ≤ m; omega)
        have hSm : S m ≤ 0 := hS_le m (by omega)
        have hdiff_le : a ⟨m - 1, by omega⟩ * S m ≤ a ⟨m, hm⟩ * S m := by nlinarith
        rw [hS_step]
        linarith
  -- Conclude ∑ a i - ∑ b i ≤ 0!
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
      ext i; simp
    have h1 := habel n le_rfl
    rw [hall] at h1
    simp only [hn_pos, ↓reduceDIte] at h1
    have h2 : a ⟨n - 1, by omega⟩ * S n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (ha_pos _).le (hS_le n le_rfl)
    have h3 : ∑ i : Fin n, (a i - b i) ≤ ∑ i : Fin n, a i * (x i - y i) :=
      Finset.sum_le_sum fun i _ => hconv i
    rw [Finset.sum_sub_distrib] at h3
    linarith

/-! ### Part 5: Golden–Thompson Inequality (`tr exp(A + B) ≤ tr(exp(A) exp(B))`) -/

/-- **Golden–Thompson Inequality:**
    For ALL real symmetric `n × n` matrices `A, B`,
    `Matrix.trace (matExp (A + B)) ≤ Matrix.trace (matExp A * matExp B)`. -/
theorem golden_thompson_trace_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (matExp (A + B)) ≤ Matrix.trace (matExp A * matExp B) := by
  have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB
  have hAB : (A + B).IsHermitian := hA.add hB
  -- Define H₁ = exp(A + B) and H₂ = exp(B/2) * exp(A) * exp(B/2) (both real symmetric PD!)
  let H₁ : Matrix (Fin n) (Fin n) ℝ := matExp (A + B)
  let H₂ : Matrix (Fin n) (Fin n) ℝ := matExp ((1 / 2 : ℝ) • B) * matExp A * matExp ((1 / 2 : ℝ) • B)
  have hB2_herm : ((1 / 2 : ℝ) • B).IsHermitian := by
    rw [Matrix.IsHermitian]; change ((1 / 2 : ℝ) • B)ᵀ = (1 / 2 : ℝ) • B
    rw [Matrix.transpose_smul, hBt]
  have hH₁_herm : H₁.IsHermitian := matExp_isHermitian hAB
  have hH₂_herm : H₂.IsHermitian := by
    rw [Matrix.IsHermitian]; change H₂ᵀ = H₂
    dsimp [H₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, matExp_transpose, matExp_transpose, hAt,
      Matrix.transpose_smul, hBt, Matrix.mul_assoc]
  -- Step 1: For every r ≤ n, matOpNorm (compoundMat r H₁) ≤ matOpNorm (compoundMat r H₂)!
  have hcomp_le : ∀ r : ℕ, r ≤ n →
      matOpNorm (compoundMat r H₁) ≤ matOpNorm (compoundMat r H₂) := by
    intro r _hr
    -- For every k : ℕ, let P_k = exp(A / 2^{k+1}), Q_k = exp(B / 2^{k+1}), M_k = P_k * Q_k^2 * P_k!
    have hstep_k : ∀ k : ℕ,
        matOpNorm (compoundMat r ((matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) *
          matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) *
          matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) ^ (2 ^ k))) ≤
        matOpNorm (compoundMat r H₂) := by
      intro k
      let P := matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)
      let Q := matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • B)
      have hP_sym : Pᵀ = P := by dsimp [P]; rw [matExp_transpose, Matrix.transpose_smul, hAt]
      have hQ_sym : Qᵀ = Q := by dsimp [Q]; rw [matExp_transpose, Matrix.transpose_smul, hBt]
      have hQ2 : Q * Q = matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) := by
        dsimp [Q]
        rw [← matExp_add_of_commute (by simp [Commute, SemiconjBy]), ← add_smul]
        congr 2; rw [pow_succ]; push_cast
        have hpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]; ring
      have hP_pow : P ^ (2 ^ k) = matExp ((1 / 2 : ℝ) • A) := by
        dsimp [P]; rw [← matExp_nsmul, smul_smul]; congr 1
        rw [pow_succ]; push_cast; field_simp
      have hQ_pow : Q ^ (2 ^ k) = matExp ((1 / 2 : ℝ) • B) := by
        dsimp [Q]; rw [← matExp_nsmul, smul_smul]; congr 1
        rw [pow_succ]; push_cast; field_simp
      let CP := compoundMat r P
      let CQ := compoundMat r Q
      have hCP_sym : CPᵀ = CP := by dsimp [CP]; rw [compoundMat_transpose, hP_sym]
      have hCQ_sym : CQᵀ = CQ := by dsimp [CQ]; rw [compoundMat_transpose, hQ_sym]
      -- Notice M_k = P * Q^2 * P = (P * Q) * (P * Q)ᵀ, so C_r(M_k) = (CP * CQ) * (CP * CQ)ᵀ!
      have hCM : compoundMat r (P * matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) * P) =
          (CP * CQ) * (CP * CQ)ᵀ := by
        rw [← hQ2, Matrix.transpose_mul, hCP_sym, hCQ_sym]
        simp only [CP, CQ, ← compoundMat_mul, Matrix.mul_assoc]
      have hCM_norm : matOpNorm (compoundMat r (P * matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) * P)) =
          matOpNorm (CP * CQ) ^ 2 := by
        rw [hCM, matOpNorm_mul_transpose_self]
      -- And matOpNorm (C_r(M_k^{2^k})) ≤ matOpNorm (C_r(M_k))^{2^k} = (‖CP * CQ‖^{2^k})^2!
      have hpow_le : matOpNorm (compoundMat r ((P * matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) * P) ^ (2 ^ k))) ≤
          (matOpNorm (CP * CQ) ^ (2 ^ k)) ^ 2 := by
        rw [compoundMat_pow]
        have h1 := matOpNorm_pow_le (k := 2 ^ k)
          (compoundMat r (P * matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) * P)) Nat.one_le_two_pow
        rw [hCM_norm, ← pow_mul, mul_comm 2, pow_mul] at h1
        exact h1
      -- Apply dyadic symmetric submultiplicativity to CP, CQ!
      have hdyad := matOpNorm_symm_mul_pow_two_le k CP CQ hCP_sym hCQ_sym
      -- Now (‖CP^{2^k} * CQ^{2^k}‖)^2 = ‖CQ^{2^k} * CP^{2^{k+1}} * CQ^{2^k}‖ = ‖C_r(H₂)‖!
      have hbase_eq : matOpNorm (CP ^ (2 ^ k) * CQ ^ (2 ^ k)) ^ 2 = matOpNorm (compoundMat r H₂) := by
        change ‖CP ^ (2 ^ k) * CQ ^ (2 ^ k)‖ ^ 2 = ‖compoundMat r H₂‖
        rw [sq, ← CStarRing.norm_star_mul_self]
        congr 1
        have hstar : star (CP ^ (2 ^ k) * CQ ^ (2 ^ k)) = CQ ^ (2 ^ k) * CP ^ (2 ^ k) := by
          change (CP ^ (2 ^ k) * CQ ^ (2 ^ k))ᵀ = _
          rw [Matrix.transpose_mul, ← compoundMat_pow, ← compoundMat_pow, compoundMat_transpose,
            compoundMat_transpose]
          have hPp : (P ^ (2 ^ k))ᵀ = P ^ (2 ^ k) := by rw [hP_pow, matExp_transpose, Matrix.transpose_smul, hAt]
          have hQp : (Q ^ (2 ^ k))ᵀ = Q ^ (2 ^ k) := by rw [hQ_pow, matExp_transpose, Matrix.transpose_smul, hBt]
          rw [hPp, hQp, compoundMat_pow, compoundMat_pow]
        rw [hstar]
        have hA_eq : matExp ((1 / 2 : ℝ) • A) * matExp ((1 / 2 : ℝ) • A) = matExp A := by
          rw [← matExp_add_of_commute (by simp [Commute, SemiconjBy]), ← add_smul]; norm_num
        dsimp [H₂, CP, CQ]
        rw [← compoundMat_pow, ← compoundMat_pow, hP_pow, hQ_pow]
        simp only [← compoundMat_mul, Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (matExp ((1 / 2 : ℝ) • A)) (matExp ((1 / 2 : ℝ) • A)), hA_eq]
      calc
        matOpNorm (compoundMat r ((P * matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) * P) ^ (2 ^ k)))
            ≤ (matOpNorm (CP * CQ) ^ (2 ^ k)) ^ 2 := hpow_le
        _ ≤ matOpNorm (CP ^ (2 ^ k) * CQ ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (matOpNorm_nonneg _) _) hdyad 2
        _ = matOpNorm (compoundMat r H₂) := hbase_eq
    -- Pass to the limit k → ∞ via Lie–Trotter + continuity of compoundMat r and norm!
    have htend : Filter.Tendsto
        (fun k : ℕ => matOpNorm (compoundMat r ((matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A) *
          matExp (((2 ^ k : ℕ) : ℝ)⁻¹ • B) *
          matExp (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • A)) ^ (2 ^ k))))
        Filter.atTop (nhds (matOpNorm (compoundMat r H₁))) :=
      (continuous_norm.comp (continuous_compoundMat r)).continuousAt.tendsto.comp
        (lie_trotter_symm_dyadic A B)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hstep_k)
  -- Step 2: Eigenvalues of H₁ and H₂ are strictly positive, and sorted eigenvalues satisfy
  -- weak log-majorization!
  have hH₁_pos : ∀ i : Fin n, 0 < hH₁_herm.eigenvalues i := by
    intro i
    have hpd := matExp_posSemidef hAB
    -- Better: compute directly from exp(λ) > 0 via dotProduct with eigenvector!
    let v := hH₁_herm.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hH₁_herm.eigenvectorBasis.orthonormal.1 i
    have hv_ne : WithLp.ofLp v ≠ 0 := by
      intro h0; have : v = 0 := by ext j; exact congr_fun h0 j
      rw [this, norm_zero] at hv1; norm_num at hv1
    have hquad : dotProduct (WithLp.ofLp v) (H₁.mulVec (WithLp.ofLp v)) = hH₁_herm.eigenvalues i := by
      have heig : H₁.mulVec (WithLp.ofLp v) = hH₁_herm.eigenvalues i • WithLp.ofLp v :=
        hH₁_herm.mulVec_eigenvectorBasis i
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hv_dot : dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = 1 := by
        have h := orthonormal_iff_ite.mp hH₁_herm.eigenvectorBasis.orthonormal i i
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h; simpa using h
      rw [hv_dot, mul_one]
    rw [← hquad]
    -- Using matExp_spectral hAB: dotProduct x (H₁ *ᵥ x) = ∑ j, exp(λ_j) * (Uᵀ x)_j^2 > 0!
    rw [show H₁ = matExp (A + B) from rfl, matExp_spectral hAB]
    set U : Matrix (Fin n) (Fin n) ℝ := (hAB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let y : Fin n → ℝ := Uᵀ.mulVec (WithLp.ofLp v)
    have hy_ne : y ≠ 0 := by
      intro h0
      have hU1 : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hAB.eigenvectorUnitary
      have := congrArg U.mulVec h0
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv_ne this
    have hsum_eq : dotProduct (WithLp.ofLp v)
        ((U * Matrix.diagonal (fun j => Real.exp (hAB.eigenvalues j)) * Uᵀ).mulVec (WithLp.ofLp v)) =
        ∑ j : Fin n, Real.exp (hAB.eigenvalues j) * (y j) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal, y, sq]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, y j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ _, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hj₀)⟩
  have hH₂_pos : ∀ i : Fin n, 0 < hH₂_herm.eigenvalues i := by
    intro i
    let v := hH₂_herm.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hH₂_herm.eigenvectorBasis.orthonormal.1 i
    have hv_ne : WithLp.ofLp v ≠ 0 := by
      intro h0; have : v = 0 := by ext j; exact congr_fun h0 j
      rw [this, norm_zero] at hv1; norm_num at hv1
    have hquad : dotProduct (WithLp.ofLp v) (H₂.mulVec (WithLp.ofLp v)) = hH₂_herm.eigenvalues i := by
      have heig : H₂.mulVec (WithLp.ofLp v) = hH₂_herm.eigenvalues i • WithLp.ofLp v :=
        hH₂_herm.mulVec_eigenvectorBasis i
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hv_dot : dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = 1 := by
        have h := orthonormal_iff_ite.mp hH₂_herm.eigenvectorBasis.orthonormal i i
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h; simpa using h
      rw [hv_dot, mul_one]
    rw [← hquad]
    let w : Fin n → ℝ := (matExp ((1 / 2 : ℝ) • B)).mulVec (WithLp.ofLp v)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hinv : matExp ((-(1 / 2 : ℝ)) • B) * matExp ((1 / 2 : ℝ) • B) = 1 := by
        rw [← matExp_add_of_commute (by simp [Commute, SemiconjBy]),
          ← add_smul]; norm_num [matExp_zero]
      have := congrArg (matExp ((-(1 / 2 : ℝ)) • B)).mulVec h0
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv_ne this
    have hB2_t : (matExp ((1 / 2 : ℝ) • B))ᵀ = matExp ((1 / 2 : ℝ) • B) := by
      rw [matExp_transpose, Matrix.transpose_smul, hBt]
    have hrew : dotProduct (WithLp.ofLp v) (H₂.mulVec (WithLp.ofLp v)) =
        dotProduct w ((matExp A).mulVec w) := by
      dsimp [H₂, w]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hB2_t, ← Matrix.mulVec_mulVec]
    rw [hrew, matExp_spectral hA]
    set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let y : Fin n → ℝ := Uᵀ.mulVec w
    have hy_ne : y ≠ 0 := by
      intro h0
      have hU1 : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
      have := congrArg U.mulVec h0
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hw_ne this
    have hsum_eq : dotProduct w ((U * Matrix.diagonal (fun j => Real.exp (hA.eigenvalues j)) * Uᵀ).mulVec w) =
        ∑ j : Fin n, Real.exp (hA.eigenvalues j) * (y j) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal, y, sq]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, y j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ _, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hj₀)⟩
  -- Step 3: Sort eigenvalues of H₁ and H₂ in decreasing order using Tuple.sort!
  let σ₁ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual (hH₁_herm.eigenvalues i))
  let σ₂ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual (hH₂_herm.eigenvalues i))
  let a : Fin n → ℝ := fun i => hH₁_herm.eigenvalues (σ₁ i)
  let b : Fin n → ℝ := fun i => hH₂_herm.eigenvalues (σ₂ i)
  have ha_anti : Antitone a := fun i j hij =>
    Tuple.monotone_sort (fun l : Fin n => OrderDual.toDual (hH₁_herm.eigenvalues l)) hij
  have hb_anti : Antitone b := fun i j hij =>
    Tuple.monotone_sort (fun l : Fin n => OrderDual.toDual (hH₂_herm.eigenvalues l)) hij
  -- For any r ≤ n, the maximum r-subset product of b is attained on the first r indices {0, ..., r-1}!
  have hb_max_prod : ∀ r ≤ n, ∀ K' : Finset (Fin n), K'.card = r →
      (∏ j ∈ K', hH₂_herm.eigenvalues j) ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i := by
    intro r hr K' hK'
    let S : Finset (Fin n) := K'.image σ₂.symm
    have hS_card : S.card = r := by rw [Finset.card_image_of_injective _ σ₂.symm.injective, hK']
    have hprod_S : ∏ j ∈ K', hH₂_herm.eigenvalues j = ∏ i ∈ S, b i := by
      dsimp [S, b]
      rw [Finset.prod_image (fun x _ y _ h => σ₂.symm.injective h)]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hprod_S]
    -- Compare sorted embedding of S against identity on {0, ..., r-1}: orderEmbOfFin S j ≥ j!
    let emb := S.orderEmbOfFin hS_card
    have hemb_ge_nat : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : emb ⟨k, by omega⟩ < emb ⟨k + 1, hk⟩ :=
          emb.strictMono (by show k < k + 1; omega)
        have h1 : k ≤ (emb ⟨k, by omega⟩).1 := ih (by omega)
        have h2 : (emb ⟨k, by omega⟩).1 < (emb ⟨k + 1, hk⟩).1 := hlt
        omega
    have hemb_ge : ∀ j : Fin r, (⟨j.1, by omega⟩ : Fin n) ≤ emb j := fun j =>
      hemb_ge_nat j.1 j.2
    have hprod_emb : ∏ i ∈ S, b i = ∏ j : Fin r, b (emb j) := by
      symm; refine Finset.prod_nbij (fun j : Fin r => emb j)
        (fun j _ => Finset.orderEmbOfFin_mem _ _ _)
        (fun _ _ _ _ h => emb.injective h)
        (fun x hx => by
          have : x ∈ Set.range emb := by dsimp [emb]; rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨j, rfl⟩ := this; exact ⟨j, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hprod_top : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i =
        ∏ j : Fin r, b ⟨j.1, by omega⟩ := by
      symm; refine Finset.prod_nbij (fun j : Fin r => (⟨j.1, by omega⟩ : Fin n))
        (fun j _ => by simp [j.2])
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_emb, hprod_top]
    exact Finset.prod_le_prod₀ (fun j _ => (hH₂_pos _).le) fun j _ => hb_anti (hemb_ge j)
  -- Therefore ∏_{i < r} a i ≤ matOpNorm (compoundMat r H₁) ≤ matOpNorm (compoundMat r H₂) ≤ ∏_{i < r} b i!
  have hmaj : ∀ r ≤ n,
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), a i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i := by
    intro r hr
    let K : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => i.1 < r)).image σ₁
    have hK_card : K.card = r := by
      rw [Finset.card_image_of_injective _ σ₁.injective]
      have hcard_filt : (Finset.univ.filter (fun i : Fin n => i.1 < r)).card = r := by
        have hbij : (Finset.univ : Finset (Fin r)).card =
            (Finset.univ.filter (fun i : Fin n => i.1 < r)).card := by
          refine Finset.card_nbij (fun j : Fin r => (⟨j.1, by omega⟩ : Fin n))
            (fun j _ => by simp [j.2])
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_fin]
      exact hcard_filt
    have hprod_a : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), a i =
        ∏ j ∈ K, hH₁_herm.eigenvalues j := by
      dsimp [K, a]
      rw [Finset.prod_image (fun x _ y _ h => σ₁.injective h)]
    rw [hprod_a]
    have h1 := (matOpNorm_compoundMat_psd hH₁_herm (fun i => (hH₁_pos i).le) hr K hK_card).1
    have h2 := hcomp_le r hr
    have h3 := (matOpNorm_compoundMat_psd hH₂_herm (fun i => (hH₂_pos i).le) hr K hK_card).2
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), b i) (hb_max_prod r hr)
    exact h1.trans (h2.trans h3)
  -- Apply weak log-majorization and convert sums of eigenvalues back to traces!
  have hsum_le : ∑ i : Fin n, a i ≤ ∑ i : Fin n, b i :=
    weak_log_majorization_sum_le a b (fun i => hH₁_pos _) (fun i => hH₂_pos _) ha_anti hmaj
  have htr1 : Matrix.trace H₁ = ∑ i : Fin n, a i := by
    have h1 : Matrix.trace H₁ = ∑ i : Fin n, hH₁_herm.eigenvalues i := by
      have hspec : H₁ = (hH₁_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal hH₁_herm.eigenvalues *
          (hH₁_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH₁_herm.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle]
      have hU2 : (hH₁_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          (hH₁_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH₁_herm.eigenvectorUnitary
      rw [hU2, Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1]; exact (Equiv.sum_comp σ₁ hH₁_herm.eigenvalues).symm
  have htr2 : Matrix.trace H₂ = ∑ i : Fin n, b i := by
    have h1 : Matrix.trace H₂ = ∑ i : Fin n, hH₂_herm.eigenvalues i := by
      have hspec : H₂ = (hH₂_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal hH₂_herm.eigenvalues *
          (hH₂_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH₂_herm.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle]
      have hU2 : (hH₂_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          (hH₂_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH₂_herm.eigenvectorUnitary
      rw [hU2, Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1]; exact (Equiv.sum_comp σ₂ hH₂_herm.eigenvalues).symm
  have htr2_eq : Matrix.trace H₂ = Matrix.trace (matExp A * matExp B) := by
    dsimp [H₂]
    have hB_eq : matExp ((1 / 2 : ℝ) • B) * matExp ((1 / 2 : ℝ) • B) = matExp B := by
      rw [← matExp_add_of_commute (by simp [Commute, SemiconjBy]), ← add_smul]; norm_num
    rw [Matrix.trace_mul_cycle, hB_eq, Matrix.trace_mul_comm]
  rw [← htr2_eq, htr1, htr2]
  exact hsum_le

/-! ### Part 6: Tropp's Matrix Freedman Inequality (Exact Deterministic Scalar Variance Proxy) -/

/-- Scalar Bennett quadratic bound: for all `R > 0`, `θ > 0`, and `x ∈ [-R, R]`,
    `exp(θ x) ≤ 1 + θ x + ((exp(θ R) - 1 - θ R) / R^2) * x^2`. -/
lemma scalar_bennett_exp_le {R θ x : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hx : |x| ≤ R) :
    Real.exp (θ * x) ≤ 1 + θ * x + ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * x ^ 2 := by
  -- Term-by-term comparison of ∑_{k≥2} (θ x)^k / k! ≤ (x/R)^2 * ∑_{k≥2} (θ R)^k / k!
  have hsum_x : HasSum (fun k : ℕ => (θ * x) ^ k / (k.factorial : ℝ)) (Real.exp (θ * x)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
    exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℝ) (θ * x)).of_norm.hasSum
  have hsum_R : HasSum (fun k : ℕ => (θ * R) ^ k / (k.factorial : ℝ)) (Real.exp (θ * R)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
    exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℝ) (θ * R)).of_norm.hasSum
  have htail_x : Real.exp (θ * x) - (1 + θ * x) =
      ∑' k : ℕ, (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    have h := hsum_x.summable.sum_add_tsum_nat_add 2
    rw [hsum_x.tsum_eq] at h
    have h2 : ∑ i ∈ Finset.range 2, (θ * x) ^ i / (i.factorial : ℝ) = 1 + θ * x := by
      simp [Finset.sum_range_succ]
    linarith
  have htail_R : Real.exp (θ * R) - 1 - θ * R =
      ∑' k : ℕ, (θ * R) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    have h := hsum_R.summable.sum_add_tsum_nat_add 2
    rw [hsum_R.tsum_eq] at h
    have h2 : ∑ i ∈ Finset.range 2, (θ * R) ^ i / (i.factorial : ℝ) = 1 + θ * R := by
      simp [Finset.sum_range_succ]
    linarith
  suffices h : Real.exp (θ * x) - (1 + θ * x) ≤ (x ^ 2 / R ^ 2) * (Real.exp (θ * R) - 1 - θ * R) by
    have hrew : ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * x ^ 2 =
        (x ^ 2 / R ^ 2) * (Real.exp (θ * R) - 1 - θ * R) := by ring
    linarith
  rw [htail_x, htail_R, ← tsum_mul_left]
  have hs1 : Summable (fun k : ℕ => (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
    hsum_x.summable.comp_injective (add_left_injective 2)
  have hs2 : Summable (fun k : ℕ => (x ^ 2 / R ^ 2) * ((θ * R) ^ (k + 2) / ((k + 2).factorial : ℝ))) :=
    (hsum_R.summable.comp_injective (add_left_injective 2)).mul_left _
  refine hs1.tsum_le_tsum (fun k => ?_) hs2
  have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
  have hpow_le : (θ * x) ^ (k + 2) ≤ (x ^ 2 / R ^ 2) * (θ * R) ^ (k + 2) := by
    have h1 : (θ * x) ^ (k + 2) ≤ |(θ * x) ^ (k + 2)| := le_abs_self _
    rw [abs_pow, abs_mul, abs_of_pos hθ] at h1
    have h2 : (θ * |x|) ^ (k + 2) = θ ^ (k + 2) * (|x| ^ 2 * |x| ^ k) := by
      rw [mul_pow, pow_add]; ring
    have h3 : (x ^ 2 / R ^ 2) * (θ * R) ^ (k + 2) = θ ^ (k + 2) * (|x| ^ 2 * R ^ k) := by
      rw [mul_pow, pow_add, sq_abs]; field_simp [hR.ne']; ring
    rw [h2] at h1; rw [h3]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (sq_nonneg _)) (by positivity))
  calc
    (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ ((x ^ 2 / R ^ 2) * (θ * R) ^ (k + 2)) / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow_le hfac_pos.le
    _ = (x ^ 2 / R ^ 2) * ((θ * R) ^ (k + 2) / ((k + 2).factorial : ℝ)) := by ring

/-- Matrix Bennett Loewner bound: for any real symmetric `X` with `‖X‖ ≤ R` (`R > 0`) and `θ > 0`,
    `matExp (θ • X) ≤ 1 + θ • X + ψ • X^2` in Loewner order, where `ψ = (exp(θ R) - 1 - θ R) / R^2`. -/
lemma matrix_bennett_loewner_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hnorm : matOpNorm X ≤ R) :
    let ψ : ℝ := (Real.exp (θ * R) - 1 - θ * R) / R ^ 2
    ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • X + ψ • X ^ 2 - matExp (θ • X)).PosSemidef := by
  intro ψ
  set U : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hX.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hspec : X = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hX.spectral_theorem
  have hX2 : X ^ 2 = U * Matrix.diagonal (fun i => lam i ^ 2) * Uᵀ := by
    rw [sq, hspec]
    have h1 : U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
        U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp [Matrix.diagonal_apply, sq]
  have hsmul_diag : ∀ (c : ℝ) (d : Fin n → ℝ),
      c • Matrix.diagonal d = Matrix.diagonal (fun i => c * d i) := fun c d => by
    ext i j; simp [Matrix.diagonal_apply]
  have hExp : matExp (θ • X) = U * Matrix.diagonal (fun i => Real.exp (θ * lam i)) * Uᵀ := by
    have hθX : θ • X = U * Matrix.diagonal (fun i => θ * lam i) * Uᵀ := by
      rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
    rw [hθX, matExp_conj_orthogonal U _ hU1 hU2, matExp_diagonal]
  have h1_diag : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hdiff : (1 : Matrix (Fin n) (Fin n) ℝ) + θ • X + ψ • X ^ 2 - matExp (θ • X) =
      U * Matrix.diagonal (fun i => 1 + θ * lam i + ψ * lam i ^ 2 -
        Real.exp (θ * lam i)) * Uᵀ := by
    have hθX : θ • X = U * Matrix.diagonal (fun i => θ * lam i) * Uᵀ := by
      rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
    have hψX2 : ψ • X ^ 2 = U * Matrix.diagonal (fun i => ψ * lam i ^ 2) * Uᵀ := by
      rw [hX2, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
    rw [hExp, hψX2, hθX]
    conv_lhs => rw [h1_diag]
    rw [← add_mul, ← mul_add, ← add_mul, ← mul_add, ← sub_mul, ← mul_sub]
    congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiff]
  -- Every eigenvalue of X satisfies |lam i| ≤ matOpNorm X ≤ R!
  have heig_le : ∀ i : Fin n, |lam i| ≤ R := by
    intro i
    let v : Fin n → ℝ := WithLp.ofLp (hX.eigenvectorBasis i)
    have hv1 : ‖hX.eigenvectorBasis i‖ = 1 := hX.eigenvectorBasis.orthonormal.1 i
    have hact := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) X)
      (hX.eigenvectorBasis i)
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) X) (hX.eigenvectorBasis i) =
        lam i • hX.eigenvectorBasis i := by
      change WithLp.toLp 2 (X.mulVec v) = _
      rw [hX.mulVec_eigenvectorBasis i]; rfl
    rw [happly, norm_smul, Real.norm_eq_abs, hv1, mul_one, mul_one] at hact
    exact hact.trans hnorm
  have hD : (Matrix.diagonal (fun i => 1 + θ * lam i + ψ * lam i ^ 2 -
      Real.exp (θ * lam i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => show (0 : ℝ) ≤ _ by
      linarith [scalar_bennett_exp_le hR hθ (heig_le i)]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U

/-- Monotonicity of `tr(P * A)` in Loewner order for PSD `P`: if `P.PosSemidef` and `(B - A).PosSemidef`,
    then `Matrix.trace (P * A) ≤ Matrix.trace (P * B)`. -/
lemma trace_mul_le_of_posSemidef {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hAB : (B - A).PosSemidef) :
    Matrix.trace (P * A) ≤ Matrix.trace (P * B) := by
  suffices h : 0 ≤ Matrix.trace (P * (B - A)) by
    rw [mul_sub, Matrix.trace_sub] at h; linarith
  -- Diagonalize P = U diag(λ) Uᵀ (λ ≥ 0): tr(P D) = ∑ i, λ_i * (Uᵀ D U)_{ii} ≥ 0!
  have hPherm : P.IsHermitian := hP.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hPherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hPherm.eigenvalues
  have hspec : P = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hPherm.spectral_theorem
  have htr_eq : Matrix.trace (P * (B - A)) =
      Matrix.trace (Matrix.diagonal lam * (Uᵀ * (B - A) * U)) := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr_eq]
  have hdiag_tr : Matrix.trace (Matrix.diagonal lam * (Uᵀ * (B - A) * U)) =
      ∑ i : Fin n, lam i * (Uᵀ * (B - A) * U) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [hdiag_tr]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hP.eigenvalues_nonneg i) ?_
  have hconj : (Uᵀ * (B - A) * U).PosSemidef := by
    have := hAB.conjTranspose_mul_mul_same U
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  exact hconj.diag_nonneg

/-- Elementary Bennett-to-Bernstein scalar inequality:
    for all `a ≥ 0`, `(1 + a) log(1 + a) - a ≥ a^2 / (2 + 2 a / 3)`. -/
lemma bennett_h_ge_bernstein {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 / (2 + 2 * a / 3) ≤ (1 + a) * Real.log (1 + a) - a := by
  -- Define φ(t) = (1 + t) log(1 + t) - t - t^2 / (2 + 2 t / 3); φ(0) = 0 and φ'(t) ≥ 0 for t ≥ 0!
  -- Actually check φ'(t) = log(1 + t) - t * (4 + 2 t / 3) / (2 + 2 t / 3)^2!
  -- Even simpler: show g(t) = log(1 + t) - (t * (1 + t / 6) / (1 + t / 3)^2) ≥ 0 via g(0) = 0 and
  -- g'(t) = 1/(1+t) - (1 + t/3 + t^2/18 - ... ) = t^2 / (9 (1+t) (1 + t/3)^3) ≥ 0!
  -- Let's check exact derivative of h(t) = t^2 / (2 + 2 t / 3) = (3/2) * t^2 / (3 + t):
  -- h'(t) = (3/2) * (2t(3+t) - t^2) / (3+t)^2 = (3/2) * (6t + t^2) / (3+t)^2.
  -- Check g(t) := log(1 + t) - (3/2) * (6t + t^2) / (3 + t)^2:
  -- g'(t) = 1/(1+t) - (3/2) * ((6 + 2t)(3+t)^2 - 2(6t + t^2)(3+t)) / (3+t)^4
  --       = 1/(1+t) - (3/2) * ((6 + 2t)(3+t) - 2(6t + t^2)) / (3+t)^3
  --       = 1/(1+t) - (3/2) * (18 + 12t + 2t^2 - 12t - 2t^2) / (3+t)^3
  --       = 1/(1+t) - 27 / (3+t)^3
  --       = ((3+t)^3 - 27(1+t)) / ((1+t)(3+t)^3)
  --       = (t^3 + 9t^2) / ((1+t)(3+t)^3) ≥ 0!!
  -- WHOA! Look how clean that derivative is: (t^3 + 9 t^2) / ((1+t)(3+t)^3) ≥ 0!
  let φ : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 + 2 * t / 3)
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (3 / 2 : ℝ) * (6 * t + t ^ 2) / (3 + t) ^ 2
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g ((t ^ 3 + 9 * t ^ 2) / ((1 + t) * (3 + t) ^ 3)) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by linarith
    have h3t : (3 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
      simpa using this
    have hd2 : HasDerivAt (fun s => (3 / 2 : ℝ) * (6 * s + s ^ 2) / (3 + s) ^ 2)
        (27 / (3 + t) ^ 3) t := by
      have hnum : HasDerivAt (fun s => (3 / 2 : ℝ) * (6 * s + s ^ 2))
          ((3 / 2 : ℝ) * (6 + 2 * t)) t := by
        have h := ((hasDerivAt_id t).const_mul (6 : ℝ)).add ((hasDerivAt_pow 2 t))
        simpa [mul_comm] using h.const_mul (3 / 2 : ℝ)
      have hden : HasDerivAt (fun s => (3 + s) ^ 2) (2 * (3 + t)) t := by
        have h := ((hasDerivAt_id t).const_add (3 : ℝ)).pow 2
        convert h using 1
        · funext s; simp
        · simp
      have hdiv := hnum.div hden (pow_ne_zero 2 h3t)
      convert hdiv using 1
      field_simp [h3t]; ring
    convert hd1.sub hd2 using 1
    field_simp [h1t, h3t]; ring
  have hg_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_deriv s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
          rw [(hg_deriv s hs0).deriv]
          positivity)
    have h0 : g 0 = 0 := by dsimp [g]; simp
    rw [← h0]; exact hmono (Set.self_mem_Ici) ht ht
  have hφ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt φ (g t) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by linarith
    have h3t : (3 + t) ≠ 0 := by linarith
    have h2t : (2 + 2 * t / 3) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
      have ha' : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      have hb' : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ha'.log h1t
      have hm := ha'.mul hb'
      convert hm using 1
      field_simp [h1t]
    have hd2 : HasDerivAt (fun s => s ^ 2 / (2 + 2 * s / 3))
        ((3 / 2 : ℝ) * (6 * t + t ^ 2) / (3 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun s => 2 + 2 * s / 3) (2 / 3) t := by
        have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).div_const 3).const_add (2 : ℝ)
        convert h using 1
        · funext s; simp
        · ring
      have hdiv := hnum.div hden h2t
      convert hdiv using 1
      field_simp [h2t, h3t]; ring
    have hsub : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s - s ^ 2 / (2 + 2 * s / 3))
        (Real.log (1 + t) + 1 - 1 - (3 / 2 : ℝ) * (6 * t + t ^ 2) / (3 + t) ^ 2) t :=
      (hd1.sub (hasDerivAt_id t)).sub hd2
    convert hsub using 1
    dsimp [g]; ring
  have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hφ_deriv s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        rw [(hφ_deriv s hs0).deriv]; exact hg_nonneg s hs0)
  have h0 : φ 0 = 0 := by dsimp [φ]; simp
  have ha_ge := hφ_mono Set.self_mem_Ici ha ha
  rw [h0] at ha_ge
  dsimp [φ] at ha_ge
  linarith

/-- **Tropp's Matrix Freedman Inequality** (exact constant `2 n exp(-(u^2 / 2) / (σ^2 + R u / 3))`
    for finite-filtration matrix martingales with deterministic scalar conditional variance proxy):
    Given a finite probability space `(Ω, w)` (`w ≥ 0`, `∑ w = 1`), adapted real symmetric matrix
    increments `X : Fin m → Ω → Matrix (Fin n) (Fin n) ℝ` with `‖X k ω‖ ≤ R`, zero conditional
    expectation given `hist k : Ω → H k`, and deterministic scalar variance proxy
    `E[X_k^2 | hist k] ⪯ v k • I`, the partial sum `S ω = ∑ k, X k ω` obeys
    `ℙ(‖S‖ ≥ u) ≤ 2 * n * exp(-(u^2 / 2) / (σ^2 + R u / 3))` where `σ^2 = ∑ k, v k`. -/
theorem tropp_matrix_freedman_scalar_var {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n m : ℕ} (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (H : Fin m → Type*) [∀ k, DecidableEq (H k)] (hist : ∀ k : Fin m, Ω → H k)
    (X : Fin m → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hX_herm : ∀ k ω, (X k ω).IsHermitian)
    -- Adaptedness: partial sum S_k = ∑_{j < k} X_j depends only on hist k!
    (hadapt : ∀ (k : Fin m) (ω₁ ω₂ : Ω), hist k ω₁ = hist k ω₂ →
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k.1), X j ω₁) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k.1), X j ω₂))
    -- Martingale difference: fiberwise weighted sum of X k vanishes!
    (hmean : ∀ (k : Fin m) (h : H k),
      ∑ ω ∈ Finset.univ.filter (fun ω => hist k ω = h), w ω • X k ω = 0)
    {R : ℝ} (hR : 0 < R) (hX_bound : ∀ k ω, matOpNorm (X k ω) ≤ R)
    (v : Fin m → ℝ) (hv_nn : ∀ k, 0 ≤ v k)
    -- Deterministic scalar conditional variance proxy: E[X_k^2 | hist k] ⪯ v_k I!
    (hvar : ∀ (k : Fin m) (h : H k),
      let fib := Finset.univ.filter (fun ω => hist k ω = h)
      ((v k * ∑ ω ∈ fib, w ω) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ∑ ω ∈ fib, w ω • (X k ω) ^ 2).PosSemidef)
    {u : ℝ} (hu : 0 < u) :
    let σ_sq : ℝ := ∑ k : Fin m, v k
    ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (∑ k : Fin m, X k ω)), w ω ≤
      2 * (n : ℝ) * Real.exp (-(u ^ 2 / 2) / (σ_sq + R * u / 3)) := by
  classical
  intro σ_sq
  -- First prove one-sided MGF bound: for ANY θ > 0 and ANY sign sgn ∈ {1, -1},
  -- ∑ ω, w ω * tr(exp(θ * sgn • S ω)) ≤ n * exp(ψ(θ) * σ_sq)!
  have hmgf : ∀ (θ : ℝ), 0 < θ → ∀ (sgn : ℝ), |sgn| = 1 →
      let ψ : ℝ := (Real.exp (θ * R) - 1 - θ * R) / R ^ 2
      ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) • ∑ k : Fin m, X k ω)) ≤
        (n : ℝ) * Real.exp (ψ * σ_sq) := by
    intro θ hθ sgn hsgn ψ
    -- Induct on prefix length r = 0, 1, ..., m!
    have hind : ∀ r : ℕ, r ≤ m →
        ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) •
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), X j ω)) ≤
        (n : ℝ) * Real.exp (ψ * ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), v j) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hempty : Finset.univ.filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
        simp only [hempty, Finset.sum_empty, smul_zero, matExp_zero, Matrix.trace_one,
          Fintype.card_fin, mul_zero, Real.exp_zero, mul_one, ← Finset.sum_mul, hw_sum, one_mul,
          le_refl]
      | succ r ih =>
        intro hr
        let k : Fin m := ⟨r, hr⟩
        let pref := Finset.univ.filter (fun j : Fin m => j.1 < r)
        have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < r + 1) = insert k pref := by
          ext j; simp only [pref, k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hk_not : k ∉ pref := by simp [pref, k]
        let S_prev : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => ∑ j ∈ pref, X j ω
        have hS_herm : ∀ ω, ((θ * sgn) • S_prev ω).IsHermitian := fun ω => by
          have h1 : (S_prev ω).IsHermitian := by
            rw [Matrix.IsHermitian]; change (∑ j ∈ pref, X j ω)ᵀ = ∑ j ∈ pref, X j ω
            rw [Matrix.transpose_sum]
            refine Finset.sum_congr rfl fun j _ => by simpa [Matrix.IsHermitian] using hX_herm j ω
          rw [Matrix.IsHermitian]; change ((θ * sgn) • S_prev ω)ᵀ = (θ * sgn) • S_prev ω
          rw [Matrix.transpose_smul, show (S_prev ω)ᵀ = S_prev ω from by simpa [Matrix.IsHermitian] using h1]
        have hXk_herm : ∀ ω, ((θ * sgn) • X k ω).IsHermitian := fun ω => by
          rw [Matrix.IsHermitian]; change ((θ * sgn) • X k ω)ᵀ = (θ * sgn) • X k ω
          rw [Matrix.transpose_smul]; congr 1; simpa [Matrix.IsHermitian] using hX_herm k ω
        -- Step A: Apply Golden–Thompson pointwise to (θ sgn) • S_prev ω + (θ sgn) • X k ω!
        have hgt_sum :
            ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) •
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r + 1), X j ω)) ≤
            ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω) *
              matExp ((θ * sgn) • X k ω)) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw_nn ω)
          rw [hfilt, Finset.sum_insert hk_not, smul_add, add_comm]
          exact golden_thompson_trace_le _ _ (hS_herm ω) (hXk_herm ω)
        -- Step B: Group by fiber h = hist k ω and apply matrix Bennett Loewner bound!
        have hfib_step :
            ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω) *
              matExp ((θ * sgn) • X k ω)) ≤
            Real.exp (ψ * v k) *
              ∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω)) := by
          let imgs : Finset (H k) := Finset.univ.image (hist k)
          rw [← Finset.sum_fiberwise_of_maps_to (g := hist k) (t := imgs)
            (fun ω _ => Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)]
          conv_rhs =>
            rw [← Finset.sum_fiberwise_of_maps_to (g := hist k) (t := imgs)
              (fun ω _ => Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩), Finset.mul_sum]
          refine Finset.sum_le_sum fun h hh => ?_
          set fib := Finset.univ.filter (fun ω => hist k ω = h)
          obtain ⟨ω₀, _, hω₀⟩ := Finset.mem_image.mp hh
          have hS_const : ∀ ω ∈ fib, S_prev ω = S_prev ω₀ := fun ω hω =>
            hadapt k ω ω₀ ((Finset.mem_filter.mp hω).2.trans hω₀.symm)
          let P : Matrix (Fin n) (Fin n) ℝ := matExp ((θ * sgn) • S_prev ω₀)
          have hP_psd : P.PosSemidef := matExp_posSemidef (hS_herm ω₀)
          -- Factor P out of the fiber sum!
          have hlhs_eq : ∑ ω ∈ fib, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω) *
              matExp ((θ * sgn) • X k ω)) =
              Matrix.trace (P * ∑ ω ∈ fib, w ω • matExp ((θ * sgn) • X k ω)) := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [hS_const ω hω, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          have hrhs_eq : Real.exp (ψ * v k) * ∑ ω ∈ fib, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω)) =
              Matrix.trace (P * ((Real.exp (ψ * v k) * ∑ ω ∈ fib, w ω) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
            have hcongr : ∑ ω ∈ fib, w ω * Matrix.trace (matExp ((θ * sgn) • S_prev ω)) =
                (∑ ω ∈ fib, w ω) * Matrix.trace P := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω hω => by rw [hS_const ω hω]
            rw [hcongr]; ring
          rw [hlhs_eq, hrhs_eq]
          refine trace_mul_le_of_posSemidef hP_psd ?_
          -- Prove Loewner bound: ∑_{ω ∈ fib} w ω • exp((θ sgn) X_k) ⪯ (exp(ψ v_k) ∑ w) • I!
          have hben : (∑ ω ∈ fib, w ω • ((1 : Matrix (Fin n) (Fin n) ℝ) +
              (θ * sgn) • X k ω + ψ • (X k ω) ^ 2) -
              ∑ ω ∈ fib, w ω • matExp ((θ * sgn) • X k ω)).PosSemidef := by
            rw [← Finset.sum_sub_distrib]
            have hpos_each : ∀ ω ∈ fib, (w ω • ((1 : Matrix (Fin n) (Fin n) ℝ) +
                (θ * sgn) • X k ω + ψ • (X k ω) ^ 2 - matExp ((θ * sgn) • X k ω))).PosSemidef := by
              intro ω _
              have hsX_herm : (sgn • X k ω).IsHermitian := by
                rw [Matrix.IsHermitian]; change (sgn • X k ω)ᵀ = sgn • X k ω
                rw [Matrix.transpose_smul]; congr 1; simpa [Matrix.IsHermitian] using hX_herm k ω
              have hsX_norm : matOpNorm (sgn • X k ω) ≤ R := by
                rw [matOpNorm_smul, Real.norm_eq_abs, hsgn, one_mul]; exact hX_bound k ω
              have hmb := matrix_bennett_loewner_le hsX_herm hR hθ hsX_norm
              have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
              have hsq : (sgn • X k ω) ^ 2 = (X k ω) ^ 2 := by
                rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hsgn2, one_smul]
              have hsm : θ • (sgn • X k ω) = (θ * sgn) • X k ω := by rw [smul_smul]
              rw [hsq, hsm] at hmb
              exact hmb.smul (hw_nn ω)
            have hsum_psd : ∀ (s : Finset Ω) (F : Ω → Matrix (Fin n) (Fin n) ℝ),
                (∀ ω ∈ s, (F ω).PosSemidef) → (∑ ω ∈ s, F ω).PosSemidef := by
              intro s F hF
              induction s using Finset.induction_on with
              | empty => simp [Matrix.PosSemidef.zero]
              | insert x s hx ihs =>
                rw [Finset.sum_insert hx]
                exact (hF x (Finset.mem_insert_self _ _)).add
                  (ihs fun y hy => hF y (Finset.mem_insert_of_mem hy))
            have hcongr : ∑ ω ∈ fib, (w ω • ((1 : Matrix (Fin n) (Fin n) ℝ) +
                (θ * sgn) • X k ω + ψ • (X k ω) ^ 2) - w ω • matExp ((θ * sgn) • X k ω)) =
                ∑ ω ∈ fib, w ω • ((1 : Matrix (Fin n) (Fin n) ℝ) +
                  (θ * sgn) • X k ω + ψ • (X k ω) ^ 2 - matExp ((θ * sgn) • X k ω)) :=
              Finset.sum_congr rfl fun ω _ => (smul_sub _ _ _).symm
            rw [hcongr]
            exact hsum_psd fib _ hpos_each
          have hlin_eval : ∑ ω ∈ fib, w ω • ((1 : Matrix (Fin n) (Fin n) ℝ) +
              (θ * sgn) • X k ω + ψ • (X k ω) ^ 2) =
              (∑ ω ∈ fib, w ω) • (1 : Matrix (Fin n) (Fin n) ℝ) +
              ψ • ∑ ω ∈ fib, w ω • (X k ω) ^ 2 := by
            simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
            have h0 : ∑ ω ∈ fib, w ω • (θ * sgn) • X k ω = 0 := by
              have h1 : ∑ ω ∈ fib, w ω • (θ * sgn) • X k ω = (θ * sgn) • ∑ ω ∈ fib, w ω • X k ω := by
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ω _ => by rw [smul_smul, smul_smul, mul_comm]
              rw [h1, hmean k h, smul_zero]
            have h2 : ∑ ω ∈ fib, w ω • ψ • (X k ω) ^ 2 = ψ • ∑ ω ∈ fib, w ω • (X k ω) ^ 2 := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ω _ => by rw [smul_smul, smul_smul, mul_comm]
            rw [h0, add_zero, h2]
          have hψ_nn : 0 ≤ ψ := by
            dsimp [ψ]
            have h1 := Real.add_one_le_exp (θ * R)
            exact div_nonneg (by linarith) (sq_nonneg R)
          have hvar_scaled : ((ψ * v k * ∑ ω ∈ fib, w ω) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              ψ • ∑ ω ∈ fib, w ω • (X k ω) ^ 2).PosSemidef := by
            have := (hvar k h).smul hψ_nn
            rwa [smul_sub, smul_smul, ← mul_assoc] at this
          have hexp_ge : ((Real.exp (ψ * v k) - (1 + ψ * v k)) * ∑ ω ∈ fib, w ω) •
              (1 : Matrix (Fin n) (Fin n) ℝ) |>.PosSemidef := by
            have h1 := Real.add_one_le_exp (ψ * v k)
            have h2 : 0 ≤ (Real.exp (ψ * v k) - (1 + ψ * v k)) * ∑ ω ∈ fib, w ω :=
              mul_nonneg (by linarith) (Finset.sum_nonneg fun ω _ => hw_nn ω)
            exact Matrix.PosSemidef.one.smul h2
          -- Sum the three PSD matrices: hben + hvar_scaled + hexp_ge!
          have htot := (hben.add hvar_scaled).add hexp_ge
          convert htot using 1
          rw [hlin_eval]
          simp only [sub_smul, add_smul, mul_smul, one_smul]
          abel
        -- Combine with induction hypothesis!
        have hsum_v : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r + 1), v j =
            v k + ∑ j ∈ pref, v j := by
          rw [hfilt, Finset.sum_insert hk_not]
        rw [hsum_v, mul_add, Real.exp_add]
        calc
          _ ≤ Real.exp (ψ * v k) * ((n : ℝ) * Real.exp (ψ * ∑ j ∈ pref, v j)) :=
            hgt_sum.trans (hfib_step.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le))
          _ = (n : ℝ) * (Real.exp (ψ * v k) * Real.exp (ψ * ∑ j ∈ pref, v j)) := by ring
    have hall : Finset.univ.filter (fun j : Fin m => j.1 < m) = Finset.univ := by ext j; simp
    simpa [hall, σ_sq] using hind m le_rfl
  -- Step 2: Markov on ‖S ω‖ ≥ u via max(λ_max(S ω), λ_max(-S ω)) ≥ u!
  let S : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => ∑ k : Fin m, X k ω
  have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω => by
    rw [Matrix.IsHermitian]; change (∑ k : Fin m, X k ω)ᵀ = ∑ k : Fin m, X k ω
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ => by simpa [Matrix.IsHermitian] using hX_herm k ω
  have hexp_ge_of_norm : ∀ (θ : ℝ), 0 < θ → ∀ ω : Ω, u ≤ matOpNorm (S ω) →
      Real.exp (θ * u) ≤ Matrix.trace (matExp (θ • S ω)) + Matrix.trace (matExp ((-θ) • S ω)) := by
    intro θ hθ ω hge
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : S ω = 0 := by ext i; exact Fin.elim0 i
      rw [h0, matOpNorm_zero] at hge; linarith
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      -- Since S ω is real symmetric, matOpNorm (S ω) ≤ max_i |λ_i| ⇒ ∃ i₀, u ≤ |λ_{i₀}|!
      have hex : ∃ i₀ : Fin n, u ≤ |(hS_herm ω).eigenvalues i₀| := by
        by_contra hall; push Not at hall
        have hmax : matOpNorm (S ω) < u := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
            (fun i => |(hS_herm ω).eigenvalues i|) ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
          let lam : Fin n → ℝ := (hS_herm ω).eigenvalues
          have hnorm_le : matOpNorm (S ω) ≤ |lam i₀| := by
            let U : Matrix (Fin n) (Fin n) ℝ := ((hS_herm ω).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
            have hspec : S ω = U * Matrix.diagonal lam * Uᵀ := by
              simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
                (hS_herm ω).spectral_theorem
            have hU_op : matOpNorm U ≤ 1 := by
              have hsq : matOpNorm U ^ 2 ≤ 1 := by
                change ‖U‖ ^ 2 ≤ 1; rw [sq, ← CStarRing.norm_star_mul_self]
                have : star U * U = 1 := Unitary.coe_star_mul_self (hS_herm ω).eigenvectorUnitary
                rw [this]; exact matOpNorm_one_le
              nlinarith [matOpNorm_nonneg U]
            have hUt_op : matOpNorm Uᵀ ≤ 1 := by
              rw [matOpNorm_transpose_eq]; exact hU_op
            have hD_op : matOpNorm (Matrix.diagonal lam) ≤ |lam i₀| := by
              change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam)‖ ≤ _
              refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
              have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam)) v =
                  WithLp.toLp 2 ((Matrix.diagonal lam).mulVec (WithLp.ofLp v)) := rfl
              rw [happly, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq (abs_nonneg _),
                ← Real.sqrt_mul (sq_nonneg _)]
              refine Real.sqrt_le_sqrt ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
              simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
              have hsq : lam i ^ 2 ≤ lam i₀ ^ 2 := by
                rw [← sq_abs (lam i), ← sq_abs (lam i₀)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            rw [hspec]
            calc
              matOpNorm (U * Matrix.diagonal lam * Uᵀ)
                  ≤ matOpNorm U * matOpNorm (Matrix.diagonal lam) * matOpNorm Uᵀ :=
                    (matOpNorm_mul_le _ _).trans
                      (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
              _ ≤ 1 * |lam i₀| * 1 := by
                    have h1 := mul_le_mul hU_op hD_op (matOpNorm_nonneg _) zero_le_one
                    exact mul_le_mul h1 hUt_op (matOpNorm_nonneg _) (by positivity)
              _ = |lam i₀| := by ring
          exact lt_of_le_of_lt hnorm_le (hall i₀)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hsmul_diag : ∀ (c : ℝ) (d : Fin n → ℝ),
          c • Matrix.diagonal d = Matrix.diagonal (fun i => c * d i) := fun c d => by
        ext i j; simp [Matrix.diagonal_apply]
      have htr_pos : Matrix.trace (matExp (θ • S ω)) =
          ∑ i : Fin n, Real.exp (θ * (hS_herm ω).eigenvalues i) := by
        set U : Matrix (Fin n) (Fin n) ℝ := ((hS_herm ω).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
        let lam : Fin n → ℝ := (hS_herm ω).eigenvalues
        have hU1 : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (hS_herm ω).eigenvectorUnitary
        have hU2 : Uᵀ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (hS_herm ω).eigenvectorUnitary
        have hspec : θ • S ω = U * Matrix.diagonal (fun i => θ * lam i) * Uᵀ := by
          have hs : S ω = U * Matrix.diagonal lam * Uᵀ := by
            simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (hS_herm ω).spectral_theorem
          rw [hs, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
        rw [hspec, matExp_conj_orthogonal U _ hU1 hU2, matExp_diagonal, Matrix.trace_mul_cycle,
          hU2, Matrix.one_mul, Matrix.trace_diagonal]
      have htr_neg : Matrix.trace (matExp ((-θ) • S ω)) =
          ∑ i : Fin n, Real.exp ((-θ) * (hS_herm ω).eigenvalues i) := by
        set U : Matrix (Fin n) (Fin n) ℝ := ((hS_herm ω).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
        let lam : Fin n → ℝ := (hS_herm ω).eigenvalues
        have hU1 : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (hS_herm ω).eigenvectorUnitary
        have hU2 : Uᵀ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (hS_herm ω).eigenvectorUnitary
        have hspec : (-θ) • S ω = U * Matrix.diagonal (fun i => (-θ) * lam i) * Uᵀ := by
          have hs : S ω = U * Matrix.diagonal lam * Uᵀ := by
            simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (hS_herm ω).spectral_theorem
          rw [hs, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
        rw [hspec, matExp_conj_orthogonal U _ hU1 hU2, matExp_diagonal, Matrix.trace_mul_cycle,
          hU2, Matrix.one_mul, Matrix.trace_diagonal]
      rw [htr_pos, htr_neg]
      have hnn1 : 0 ≤ ∑ i : Fin n, Real.exp (θ * (hS_herm ω).eigenvalues i) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      have hnn2 : 0 ≤ ∑ i : Fin n, Real.exp ((-θ) * (hS_herm ω).eigenvalues i) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      rcases le_total 0 ((hS_herm ω).eigenvalues i₀) with hge0 | hle0
      · rw [abs_of_nonneg hge0] at hi₀
        have h1 : Real.exp (θ * u) ≤ Real.exp (θ * (hS_herm ω).eigenvalues i₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀ hθ.le)
        have h2 := Finset.single_le_sum (f := fun i => Real.exp (θ * (hS_herm ω).eigenvalues i))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
        linarith
      · rw [abs_of_nonpos hle0] at hi₀
        have h1 : Real.exp (θ * u) ≤ Real.exp ((-θ) * (hS_herm ω).eigenvalues i₀) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 := Finset.single_le_sum (f := fun i => Real.exp ((-θ) * (hS_herm ω).eigenvalues i))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
        linarith
  -- Step 3: Markov inequality for ANY θ > 0 gives ℙ(‖S‖ ≥ u) ≤ 2 n exp(-θ u + ψ(θ) σ_sq)!
  have hmarkov : ∀ θ : ℝ, 0 < θ →
      ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), w ω ≤
        2 * (n : ℝ) * Real.exp (-θ * u + ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq) := by
    intro θ hθ
    have h1 : Real.exp (θ * u) *
        ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), w ω ≤
        2 * (n : ℝ) * Real.exp (((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq) := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), Real.exp (θ * u) * w ω
            ≤ ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)),
                w ω * (Matrix.trace (matExp (θ • S ω)) + Matrix.trace (matExp ((-θ) • S ω))) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              rw [mul_comm (Real.exp (θ * u))]
              exact mul_le_mul_of_nonneg_left
                (hexp_ge_of_norm θ hθ ω (Finset.mem_filter.mp hω).2) (hw_nn ω)
        _ ≤ ∑ ω : Ω,
              w ω * (Matrix.trace (matExp (θ • S ω)) + Matrix.trace (matExp ((-θ) • S ω))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => ?_
              have hp1 : 0 ≤ Matrix.trace (matExp (θ • S ω)) := by
                have hA : (θ • S ω).IsHermitian := by
                  rw [Matrix.IsHermitian]; change (θ • S ω)ᵀ = θ • S ω
                  rw [Matrix.transpose_smul]; congr 1; simpa [Matrix.IsHermitian] using hS_herm ω
                rw [trace_matExp_eq_sum_exp_eigenvalues hA]
                exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
              have hp2 : 0 ≤ Matrix.trace (matExp ((-θ) • S ω)) := by
                have hA : ((-θ) • S ω).IsHermitian := by
                  rw [Matrix.IsHermitian]; change ((-θ) • S ω)ᵀ = (-θ) • S ω
                  rw [Matrix.transpose_smul]; congr 1; simpa [Matrix.IsHermitian] using hS_herm ω
                rw [trace_matExp_eq_sum_exp_eigenvalues hA]
                exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
              exact mul_nonneg (hw_nn ω) (add_nonneg hp1 hp2)
        _ = (∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * 1) • S ω))) +
            (∑ ω : Ω, w ω * Matrix.trace (matExp ((θ * (-1)) • S ω))) := by
              simp_rw [mul_add, Finset.sum_add_distrib, mul_one, mul_neg_one]
        _ ≤ (n : ℝ) * Real.exp (((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq) +
            (n : ℝ) * Real.exp (((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq) :=
              add_le_add (hmgf θ hθ 1 (by norm_num)) (hmgf θ hθ (-1) (by norm_num))
        _ = 2 * (n : ℝ) * Real.exp (((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq) := by ring
    have hdiv := div_le_div_of_nonneg_right h1 (Real.exp_pos (θ * u)).le
    rw [mul_div_cancel_left₀ _ (Real.exp_pos (θ * u)).ne'] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  -- Step 4: Optimize θ! Handle σ_sq = 0 vs σ_sq > 0 cleanly!
  have hσ_nn : 0 ≤ σ_sq := Finset.sum_nonneg fun k _ => hv_nn k
  by_cases hσ0 : σ_sq = 0
  · -- When σ_sq = 0, take θ → ∞ (so exp(-θ u) → 0)!
    have h0 : ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), w ω = 0 := by
      have hnn : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), w ω :=
        Finset.sum_nonneg fun ω _ => hw_nn ω
      have hle0 : ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ matOpNorm (S ω)), w ω ≤ 0 := by
        have htend : Filter.Tendsto (fun θ : ℝ => 2 * (n : ℝ) * Real.exp (-θ * u))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun θ : ℝ => -θ * u) Filter.atTop Filter.atBot := by
            have : (fun θ : ℝ => -θ * u) = (fun θ : ℝ => (-u) * θ) := by funext θ; ring
            rw [this]
            exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (n : ℝ))
        refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun θ hθ => ?_⟩)
        have hm := hmarkov θ (by linarith)
        simpa [hσ0] using hm
      linarith
    rw [h0]; positivity
  · have hσ_pos : 0 < σ_sq := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
    -- Plug in θ = (1 / R) * log(1 + R u / σ_sq) > 0!
    set a : ℝ := R * u / σ_sq
    have ha_pos : 0 < a := by dsimp [a]; positivity
    set θ : ℝ := Real.log (1 + a) / R
    have hθ_pos : 0 < θ := div_pos (Real.log_pos (by linarith)) hR
    have hθR : θ * R = Real.log (1 + a) := div_mul_cancel₀ _ hR.ne'
    have hexp_eval : -θ * u + ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) * σ_sq =
        -(σ_sq / R ^ 2) * ((1 + a) * Real.log (1 + a) - a) := by
      rw [hθR, Real.exp_log (by linarith)]
      dsimp [θ, a]
      field_simp [hR.ne', hσ_pos.ne']; ring
    have hbern := bennett_h_ge_bernstein ha_pos.le
    have hle_exp : -(σ_sq / R ^ 2) * ((1 + a) * Real.log (1 + a) - a) ≤
        -(u ^ 2 / 2) / (σ_sq + R * u / 3) := by
      have h1 : (σ_sq / R ^ 2) * (a ^ 2 / (2 + 2 * a / 3)) = (u ^ 2 / 2) / (σ_sq + R * u / 3) := by
        dsimp [a]; field_simp [hR.ne', hσ_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hbern (show 0 ≤ σ_sq / R ^ 2 by positivity)
      rw [neg_div, neg_mul]
      linarith
    refine (hmarkov θ hθ_pos).trans ?_
    rw [hexp_eval]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) (by positivity)

end StsE2E
