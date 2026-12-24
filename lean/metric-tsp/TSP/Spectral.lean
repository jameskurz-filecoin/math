module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix Finset Unitary
namespace TSP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signed (A : Matrix ι ι ℝ) := 1 - (2 : ℝ) • A

/-- Hadamard (the singleton-block Fischer inequality), including singular matrices. -/
theorem hadamard {A : Matrix ι ι ℝ} (ha : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  by_cases h : A.det = 0
  · rw [h]
    exact prod_nonneg fun _ _ => ha.diag_nonneg
  have hp := ha.posDef_iff_det_ne_zero.mpr h
  let w := fun i => (Real.sqrt (A i i))⁻¹
  let D := diagonal w
  let B := D * A * Dᴴ
  have hb : B.PosSemidef := ha.mul_mul_conjTranspose_same D
  have hw (i) : w i * A i i * w i = 1 := by
    have hi : 0 < A i i := hp.diag_pos
    dsimp [w]
    field_simp
    rw [Real.sq_sqrt hi.le]
  have ht : B.trace = Fintype.card ι := by
    have hb' (i) : B i i = 1 := by
      simpa [B, D, mul_diagonal, diagonal_mul] using hw i
    simp [trace, diag_apply, hb']
  have hs : ∑ i, (hb.1.eigenvalues i - 1) = 0 := by
    rw [sum_sub_distrib]
    rw [hb.1.trace_eq_sum_eigenvalues] at ht
    simpa using sub_eq_zero.mpr ht
  have hd : B.det ≤ 1 := by
    rw [hb.1.det_eq_prod_eigenvalues]
    calc
      _ ≤ ∏ i, Real.exp (hb.1.eigenvalues i - 1) := by
        apply Finset.prod_le_prod₀
        · exact fun i _ => hb.eigenvalues_nonneg i
        · intro i _
          simpa using Real.add_one_le_exp (hb.1.eigenvalues i - 1)
      _ = 1 := by rw [← Real.exp_sum, hs, Real.exp_zero]
  have he : B.det * (∏ i, A i i) = A.det := by
    simp only [B, D, det_mul, det_conjTranspose, star_trivial, det_diagonal]
    have hw' : (∏ i, w i) * (∏ i, A i i) * (∏ i, w i) = 1 := by
      simp [← prod_mul_distrib, hw]
    linear_combination A.det * hw'
  rw [← he]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => ha.diag_nonneg) hd

/-- With trace at most one a negative signed factor forces all other factors positive.
In particular the signed determinant in the heavy residual case is nonpositive. -/
theorem signed_psd_or_nonpos {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (ht : A.trace ≤ 1) : (signed A).PosSemidef ∨ (signed A).det ≤ 0 := by
  let e := ha.1.eigenvalues
  let U := ha.1.eigenvectorUnitary
  let D := diagonal (fun i => 1 - 2 * e i)
  have he : signed A = (↑U : Matrix ι ι ℝ) * D * star (↑U : Matrix ι ι ℝ) := by
    have he' : D = 1 - (2:ℝ) • diagonal e := by
      rw [← diagonal_smul, ← diagonal_one, diagonal_sub]; rfl
    rw [he', Matrix.mul_sub, Matrix.sub_mul, mul_one, mul_star_self_of_mem U.prop,
      Matrix.mul_smul, Matrix.smul_mul]
    unfold signed
    congr 2
    simpa [conjStarAlgAut_apply, U, e] using ha.1.spectral_theorem
  rw [he]
  by_cases h : ∀ i, 0 ≤ 1 - 2 * e i
  · left
    have hp : D.PosSemidef := posSemidef_diagonal_iff.mpr h
    exact hp.mul_mul_conjTranspose_same U.val
  right
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, star_mul_self_of_mem U.prop, det_one, one_mul]
  dsimp [D]
  rw [det_diagonal, ← mul_prod_erase _ _ (mem_univ i)]
  apply mul_nonpos_of_nonpos_of_nonneg hi.le
  apply prod_nonneg
  intro j hj
  have hsum : ∑ k, e k ≤ 1 := by
    rw [ha.1.trace_eq_sum_eigenvalues] at ht
    exact ht
  have hj' := single_le_sum (f := e) (fun k _ => ha.eigenvalues_nonneg k) hj
  linarith [add_sum_erase univ e (mem_univ i)]

/-- Removing a forced unit direction reverses the determinant sign. -/
theorem reflect_det (R : Matrix ι ι ℝ) (q : ι → ℝ)
    (hu : q ⬝ᵥ q = 1) (hn : R *ᵥ q = 0) :
    (signed (R + vecMulVec q q)).det = -(signed R).det := by
  have hr : (signed (vecMulVec q q)).det = -1 := by
    have h : signed (vecMulVec q q) =
        1 + replicateCol Unit ((-2:ℝ) • q) * replicateRow Unit q := by
      ext i j
      simp [signed, Matrix.mul_apply, vecMulVec, sub_eq_add_neg, mul_assoc]
    rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
    norm_num
  have he : signed (R + vecMulVec q q) = signed R * signed (vecMulVec q q) := by
    simp [signed, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
      mul_vecMulVec, hn, sub_add_eq_sub_sub]
  rw [he, det_mul, hr, mul_neg_one]

end TSP
