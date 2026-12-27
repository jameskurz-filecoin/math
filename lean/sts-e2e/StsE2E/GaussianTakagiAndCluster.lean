module

public import StsE2E.Defs
public import StsE2E.PermanentAndBregman
public import StsE2E.LinearAlgebraAndReserveBijection
public import StsE2E.AlternatingCycleAndGurvits
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Complex Gaussian Takagi Completion & Zero-Free Matching Polynomial (`StsE2E.GaussianTakagiAndCluster`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves the complex analytic foundations of Section 3.1 of Paper 18 (`v2`) unconditionally from
first principles:
- **Part 0:** Complex `ℓ²` operator norm (`cMatOpNorm`), Frobenius norm (`cMatFrobNorm`), Neumann
  series inverse, convergent matrix logarithm `matLogOneAdd`, and holomorphic determinant branch
  `detInvSqrtOneAdd`.
- **Part 1 (Lemma 3.1 — `lem:gaussian-completion`):** Constructive Takagi factorization
  `S = U Σ Uᵀ` via the `2k × 2k` real-symmetric antilinear map `T_S(v) = S v̄`, norm and symmetry
  bounds for `Γ = (I + Ω P_diag)⁻¹ Ω`, and the complex Gaussian completion identity
  `eq:gaussian-completion` for all entire functions of sub-Gaussian growth.
- **Part 2 (Theorem 3.2 — `thm:complex-zerofree`):** Complex-tilt, nonzero-shift zero-free
  matching polynomial `R_B(z)`, normalized perfect-matching polynomial `W_B(t) = E_X[R_B(t/X)]`,
  Brydges–Kennedy–Abdesselam–Rivasseau (BKAR) forest interpolation, saddle-point zero-free disc,
  and Cauchy Taylor truncation `log W_B(1) = ∑_{i=1}^L [t^i] log W_B(t) + O(N^{-4})`.
-/

@[expose] public section

namespace StsE2E

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator
open Finset MeasureTheory

/-! ### Part 0: Complex `ℓ²` Operator Norm, Frobenius Norm, Neumann Series & Matrix Logarithm -/

/-- Complex `ℓ² → ℓ²` operator norm on `k × k` complex matrices, wrapped cleanly to avoid norm
    instance clashes. -/
noncomputable def cMatOpNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ‖A‖

/-- Complex Frobenius (Hilbert–Schmidt) norm `√(∑ i j, ‖A i j‖^2)`. -/
noncomputable def cMatFrobNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin k, ∑ j : Fin k, ‖A i j‖ ^ 2)

/-- Euclidean `ℓ²` squared norm of a complex vector `x : Fin k → ℂ`. -/
noncomputable def cVecNormSq {k : ℕ} (x : Fin k → ℂ) : ℝ :=
  ∑ i : Fin k, ‖x i‖ ^ 2

/-- Euclidean `ℓ²` norm of a complex vector `x : Fin k → ℂ`. -/
noncomputable def cVecNorm {k : ℕ} (x : Fin k → ℂ) : ℝ :=
  Real.sqrt (cVecNormSq x)

lemma cVecNormSq_nonneg {k : ℕ} (x : Fin k → ℂ) : 0 ≤ cVecNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cVecNorm_nonneg {k : ℕ} (x : Fin k → ℂ) : 0 ≤ cVecNorm x :=
  Real.sqrt_nonneg _

lemma cVecNorm_sq {k : ℕ} (x : Fin k → ℂ) : cVecNorm x ^ 2 = cVecNormSq x :=
  Real.sq_sqrt (cVecNormSq_nonneg x)

lemma cMatOpNorm_nonneg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : 0 ≤ cMatOpNorm A :=
  norm_nonneg A

lemma cMatOpNorm_zero {k : ℕ} : cMatOpNorm (0 : Matrix (Fin k) (Fin k) ℂ) = 0 :=
  norm_zero

lemma cMatOpNorm_neg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : cMatOpNorm (-A) = cMatOpNorm A :=
  norm_neg A

lemma cMatOpNorm_add_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (A + B) ≤ cMatOpNorm A + cMatOpNorm B :=
  norm_add_le A B

lemma cMatOpNorm_sub_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (A - B) ≤ cMatOpNorm A + cMatOpNorm B :=
  norm_sub_le A B

lemma cMatOpNorm_mul_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (A * B) ≤ cMatOpNorm A * cMatOpNorm B :=
  norm_mul_le A B

lemma cMatOpNorm_smul {k : ℕ} (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (c • A) = ‖c‖ * cMatOpNorm A :=
  norm_smul c A

lemma cMatOpNorm_pow_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (m : ℕ) (hm : 1 ≤ m) :
    cMatOpNorm (A ^ m) ≤ cMatOpNorm A ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [pow_succ, pow_succ]
      exact (cMatOpNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (cMatOpNorm_nonneg A))

lemma cMatOpNorm_one_le {k : ℕ} : cMatOpNorm (1 : Matrix (Fin k) (Fin k) ℂ) ≤ 1 := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp [one_mul]

lemma cMatOpNorm_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm Aᴴ = cMatOpNorm A := by
  have h : ∀ M : Matrix (Fin k) (Fin k) ℂ, cMatOpNorm Mᴴ ≤ cMatOpNorm M := fun M => by
    have hsq : cMatOpNorm Mᴴ ^ 2 ≤ cMatOpNorm M * cMatOpNorm Mᴴ := by
      have h1 : cMatOpNorm Mᴴ ^ 2 = cMatOpNorm (M * Mᴴ) := by
        change ‖star M‖ ^ 2 = ‖M * star M‖
        rw [sq, ← CStarRing.norm_star_mul_self (x := star M), star_star]
      rw [h1]
      exact cMatOpNorm_mul_le M Mᴴ
    by_cases h0 : cMatOpNorm Mᴴ = 0
    · rw [h0]; exact cMatOpNorm_nonneg M
    · have hpos : 0 < cMatOpNorm Mᴴ := lt_of_le_of_ne (cMatOpNorm_nonneg Mᴴ) (Ne.symm h0)
      nlinarith
  exact le_antisymm (h A) (by simpa using h Aᴴ)

lemma cMatOpNorm_star_mul_self {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (Aᴴ * A) = cMatOpNorm A ^ 2 := by
  change ‖star A * A‖ = ‖A‖ ^ 2
  rw [sq, CStarRing.norm_star_mul_self]

lemma cMatOpNorm_mul_star_self {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (A * Aᴴ) = cMatOpNorm A ^ 2 := by
  have h := cMatOpNorm_star_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, cMatOpNorm_conjTranspose] at h
  exact h

/-- `ℓ²` action bound: `cVecNorm (A.mulVec x) ≤ cMatOpNorm A * cVecNorm x`. -/
lemma cVecNorm_mulVec_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) :
    cVecNorm (A.mulVec x) ≤ cMatOpNorm A * cVecNorm x := by
  have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
    (WithLp.toLp 2 x)
  have hnorm : ∀ y : Fin k → ℂ, ‖WithLp.toLp 2 y‖ = cVecNorm y := fun y => by
    rw [PiLp.norm_eq_of_L2]; rfl
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (A.mulVec x) := rfl
  rw [happly, hnorm, hnorm] at h
  exact h

/-- Characterization of `cMatOpNorm A` as tightest `ℓ²` operator bound. -/
lemma cMatOpNorm_le_of_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : Fin k → ℂ, cVecNorm (A.mulVec x) ≤ C * cVecNorm x) :
    cMatOpNorm A ≤ C := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hnorm : ∀ y : Fin k → ℂ, ‖WithLp.toLp 2 y‖ = cVecNorm y := fun y => by
    rw [PiLp.norm_eq_of_L2]; rfl
  have hv := hbound (WithLp.ofLp v)
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v =
      WithLp.toLp 2 (A.mulVec (WithLp.ofLp v)) := rfl
  rw [happly, hnorm]
  have hveq : ‖v‖ = cVecNorm (WithLp.ofLp v) := by rw [← hnorm]
  rw [hveq]
  exact hv

lemma cMatOpNorm_map_conj {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (A.map star) = cMatOpNorm A := by
  have hle : ∀ M : Matrix (Fin k) (Fin k) ℂ, cMatOpNorm (M.map star) ≤ cMatOpNorm M := fun M => by
    refine cMatOpNorm_le_of_mulVec _ (cMatOpNorm_nonneg M) fun x => ?_
    have hmul : (M.map star).mulVec x = fun i => star (M.mulVec (fun j => star (x j)) i) := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    have hnorm_conj : ∀ y : Fin k → ℂ, cVecNorm (fun i => star (y i)) = cVecNorm y := fun y => by
      unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun i _ => by simp
    rw [hmul, hnorm_conj]
    calc
      cVecNorm (M.mulVec (fun j => star (x j)))
          ≤ cMatOpNorm M * cVecNorm (fun j => star (x j)) := cVecNorm_mulVec_le M _
      _ = cMatOpNorm M * cVecNorm x := by rw [hnorm_conj]
  refine le_antisymm (hle A) ?_
  have h2 := hle (A.map star)
  have hinv : (A.map star).map star = A := by ext i j; simp
  rwa [hinv] at h2

lemma cMatOpNorm_transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm Aᵀ = cMatOpNorm A := by
  have h : Aᵀ = Aᴴ.map star := by ext i j; simp
  rw [h, cMatOpNorm_map_conj, cMatOpNorm_conjTranspose]

lemma cMatOpNorm_diagonal_le {k : ℕ} (d : Fin k → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i, ‖d i‖ ≤ M) :
    cMatOpNorm (Matrix.diagonal d) ≤ M := by
  refine cMatOpNorm_le_of_mulVec _ hM fun x => ?_
  unfold cVecNorm cVecNormSq
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

lemma cMatOpNorm_diagonal_eq_sup {k : ℕ} (d : Fin k → ℂ) :
    cMatOpNorm (Matrix.diagonal d) = ((Finset.univ.sup (fun i : Fin k => ‖d i‖₊) : NNReal) : ℝ) := by
  have hle : cMatOpNorm (Matrix.diagonal d) ≤ ((Finset.univ.sup (fun i : Fin k => ‖d i‖₊) : NNReal) : ℝ) :=
    cMatOpNorm_diagonal_le d (NNReal.coe_nonneg _) fun i =>
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin k => ‖d i‖₊) (Finset.mem_univ i))
  refine le_antisymm hle ?_
  rw [← NNReal.coe_mk (cMatOpNorm (Matrix.diagonal d)) (cMatOpNorm_nonneg _), NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]; dsimp
  let e : Fin k → ℂ := Pi.single i 1
  have he : cVecNorm e = 1 := by
    unfold cVecNorm cVecNormSq e
    have hsum : ∑ j : Fin k, ‖(Pi.single i (1 : ℂ) : Fin k → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.sqrt_one]
  have hmul : cVecNorm ((Matrix.diagonal d).mulVec e) = ‖d i‖ := by
    unfold cVecNorm cVecNormSq e
    have hsum : ∑ j : Fin k, ‖((Matrix.diagonal d).mulVec (Pi.single i (1 : ℂ))) j‖ ^ 2 = ‖d i‖ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mulVec_diagonal]
      · intro j _ hji; simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.sqrt_sq (norm_nonneg _)]
  have h := cVecNorm_mulVec_le (Matrix.diagonal d) e
  rw [he, mul_one, hmul] at h
  exact h

/-- Left or right multiplication by a complex unitary matrix preserves `cMatOpNorm`. -/
lemma cMatOpNorm_unitary_mul {k : ℕ} (U A : Matrix (Fin k) (Fin k) ℂ)
    (hU : Uᴴ * U = 1) : cMatOpNorm (U * A) = cMatOpNorm A := by
  have hsq : cMatOpNorm (U * A) ^ 2 = cMatOpNorm A ^ 2 := by
    rw [← cMatOpNorm_star_mul_self, ← cMatOpNorm_star_mul_self, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]
  nlinarith [cMatOpNorm_nonneg (U * A), cMatOpNorm_nonneg A]

lemma cMatOpNorm_mul_unitary {k : ℕ} (A U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U * Uᴴ = 1) : cMatOpNorm (A * U) = cMatOpNorm A := by
  have hsq : cMatOpNorm (A * U) ^ 2 = cMatOpNorm A ^ 2 := by
    rw [← cMatOpNorm_mul_star_self, ← cMatOpNorm_mul_star_self, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ Aᴴ, hU, Matrix.one_mul]
  nlinarith [cMatOpNorm_nonneg (A * U), cMatOpNorm_nonneg A]

/-- Complex entry bound from `cMatOpNorm`. -/
lemma norm_entry_le_cMatOpNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    ‖A i j‖ ≤ cMatOpNorm A := by
  let e : Fin k → ℂ := Pi.single j 1
  have he : cVecNorm e = 1 := by
    unfold cVecNorm cVecNormSq e
    have hsum : ∑ l : Fin k, ‖(Pi.single j (1 : ℂ) : Fin k → ℂ) l‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.sqrt_one]
  have hcol : A.mulVec e = fun l => A l j := by
    funext l; simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have h1 : ‖A i j‖ ≤ cVecNorm (A.mulVec e) := by
    rw [hcol]; unfold cVecNorm cVecNormSq
    rw [← Real.sqrt_sq (norm_nonneg (A i j))]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun l => ‖A l j‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := cVecNorm_mulVec_le A e
  rw [he, mul_one] at h2
  exact h1.trans h2

/-- Frobenius norm basic properties and submultiplicativity `‖A B‖_F ≤ ‖A‖_op ‖B‖_F`. -/
lemma cMatFrobNorm_nonneg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : 0 ≤ cMatFrobNorm A :=
  Real.sqrt_nonneg _

lemma cMatFrobNorm_sq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatFrobNorm A ^ 2 = ∑ i : Fin k, ∑ j : Fin k, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma cMatFrobNorm_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatFrobNorm Aᴴ = cMatFrobNorm A := by
  unfold cMatFrobNorm; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

lemma cMatFrobNorm_mul_le_op_frob {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    cMatFrobNorm (A * B) ≤ cMatOpNorm A * cMatFrobNorm B := by
  have hsq : cMatFrobNorm (A * B) ^ 2 ≤ (cMatOpNorm A * cMatFrobNorm B) ^ 2 := by
    rw [mul_pow, cMatFrobNorm_sq, cMatFrobNorm_sq]
    have hcomm1 : (∑ i : Fin k, ∑ j : Fin k, ‖(A * B) i j‖ ^ 2) =
        ∑ j : Fin k, ∑ i : Fin k, ‖(A * B) i j‖ ^ 2 := Finset.sum_comm
    have hcomm2 : (∑ i : Fin k, ∑ j : Fin k, ‖B i j‖ ^ 2) =
        ∑ j : Fin k, ∑ i : Fin k, ‖B i j‖ ^ 2 := Finset.sum_comm
    rw [hcomm1, hcomm2]
    have hlhs : ∑ j : Fin k, ∑ i : Fin k, ‖(A * B) i j‖ ^ 2 =
        ∑ j : Fin k, cVecNorm (A.mulVec (fun r => B r j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cVecNorm_sq]; unfold cVecNormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hrhs : cMatOpNorm A ^ 2 * ∑ j : Fin k, ∑ i : Fin k, ‖B i j‖ ^ 2 =
        ∑ j : Fin k, cMatOpNorm A ^ 2 * cVecNorm (fun r => B r j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [cVecNorm_sq]; rfl
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cVecNorm_nonneg _) (cVecNorm_mulVec_le A _) 2
  nlinarith [cMatFrobNorm_nonneg (A * B),
    mul_nonneg (cMatOpNorm_nonneg A) (cMatFrobNorm_nonneg B)]

lemma cMatFrobNorm_mul_le_frob_op {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    cMatFrobNorm (A * B) ≤ cMatFrobNorm A * cMatOpNorm B := by
  rw [← cMatFrobNorm_conjTranspose, Matrix.conjTranspose_mul]
  calc
    cMatFrobNorm (Bᴴ * Aᴴ) ≤ cMatOpNorm Bᴴ * cMatFrobNorm Aᴴ :=
      cMatFrobNorm_mul_le_op_frob Bᴴ Aᴴ
    _ = cMatFrobNorm A * cMatOpNorm B := by
      rw [cMatOpNorm_conjTranspose, cMatFrobNorm_conjTranspose, mul_comm]

lemma cMatFrobNorm_unitary_mul {k : ℕ} (U A : Matrix (Fin k) (Fin k) ℂ)
    (hU : Uᴴ * U = 1) (_hU' : U * Uᴴ = 1) : cMatFrobNorm (U * A) = cMatFrobNorm A := by
  have h1 : cMatOpNorm U ≤ 1 := by
    have hsq : cMatOpNorm U ^ 2 ≤ 1 := by
      rw [← cMatOpNorm_star_mul_self, hU]; exact cMatOpNorm_one_le
    nlinarith [cMatOpNorm_nonneg U]
  have h2 : cMatOpNorm Uᴴ ≤ 1 := by rwa [cMatOpNorm_conjTranspose]
  have ha : cMatFrobNorm (U * A) ≤ cMatFrobNorm A :=
    (cMatFrobNorm_mul_le_op_frob U A).trans (by nlinarith [cMatFrobNorm_nonneg A])
  have hb : cMatFrobNorm A ≤ cMatFrobNorm (U * A) := by
    have : A = Uᴴ * (U * A) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    conv_lhs => rw [this]
    exact (cMatFrobNorm_mul_le_op_frob Uᴴ (U * A)).trans (by nlinarith [cMatFrobNorm_nonneg (U * A)])
  exact le_antisymm ha hb

lemma cMatFrobNorm_mul_unitary {k : ℕ} (A U : Matrix (Fin k) (Fin k) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) : cMatFrobNorm (A * U) = cMatFrobNorm A := by
  rw [← cMatFrobNorm_conjTranspose, Matrix.conjTranspose_mul,
    cMatFrobNorm_unitary_mul Uᴴ Aᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
      (by rwa [Matrix.conjTranspose_conjTranspose]),
    cMatFrobNorm_conjTranspose]

/-- Complex real-matrix embedding preserves operator norm: `cMatOpNorm (A.map ofReal) = matOpNorm A`. -/
lemma cMatOpNorm_ofReal {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    cMatOpNorm (A.map Complex.ofReal) = matOpNorm A := by
  have hle1 : cMatOpNorm (A.map Complex.ofReal) ≤ matOpNorm A := by
    refine cMatOpNorm_le_of_mulVec _ (matOpNorm_nonneg A) fun x => ?_
    let xr : Fin k → ℝ := fun i => (x i).re
    let xi : Fin k → ℝ := fun i => (x i).im
    have hmul : ∀ i, ((A.map Complex.ofReal).mulVec x) i =
        ((A.mulVec xr i : ℝ) : ℂ) + ((A.mulVec xi i : ℝ) : ℂ) * Complex.I := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      apply Complex.ext
      · simp [xr, Complex.re_sum]
      · simp [xi, Complex.im_sum]
    have hsq_lhs : cVecNorm ((A.map Complex.ofReal).mulVec x) ^ 2 =
        (∑ i : Fin k, (A.mulVec xr i) ^ 2) + (∑ i : Fin k, (A.mulVec xi i) ^ 2) := by
      rw [cVecNorm_sq]; unfold cVecNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmul i, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hsq_x : cVecNorm x ^ 2 = (∑ i : Fin k, (xr i) ^ 2) + (∑ i : Fin k, (xi i) ^ 2) := by
      rw [cVecNorm_sq]; unfold cVecNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [xr, xi, sq]
    have hreal : ∀ y : Fin k → ℝ, ∑ i : Fin k, (A.mulVec y i) ^ 2 ≤
        matOpNorm A ^ 2 * ∑ i : Fin k, (y i) ^ 2 := fun y => by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 y)
      have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 y)‖ ^ 2 =
          ∑ i : Fin k, (A.mulVec y i) ^ 2 := by
        have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 y) =
            WithLp.toLp 2 (A.mulVec y) := rfl
        rw [happly, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp
      have h2 : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin k, (y i) ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, h1, h2] at hsq
      exact hsq
    have htot : cVecNorm ((A.map Complex.ofReal).mulVec x) ^ 2 ≤ (matOpNorm A * cVecNorm x) ^ 2 := by
      rw [hsq_lhs, mul_pow, hsq_x, mul_add]
      exact add_le_add (hreal xr) (hreal xi)
    nlinarith [cVecNorm_nonneg ((A.map Complex.ofReal).mulVec x),
      mul_nonneg (matOpNorm_nonneg A) (cVecNorm_nonneg x)]
  refine le_antisymm hle1 ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ cMatOpNorm (A.map Complex.ofReal)
  refine ContinuousLinearMap.opNorm_le_bound _ (cMatOpNorm_nonneg _) fun v => ?_
  let y : Fin k → ℝ := WithLp.ofLp v
  have h := cVecNorm_mulVec_le (A.map Complex.ofReal) (fun i => (y i : ℂ))
  have hmul : (A.map Complex.ofReal).mulVec (fun i => (y i : ℂ)) =
      fun i => ((A.mulVec y i : ℝ) : ℂ) := by
    funext i; simp [Matrix.mulVec, dotProduct]
  have hn1 : cVecNorm (fun i => ((A.mulVec y i : ℝ) : ℂ)) =
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) v‖ := by
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v = WithLp.toLp 2 (A.mulVec y) := rfl
    rw [happly, PiLp.norm_eq_of_L2]; unfold cVecNorm cVecNormSq
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp
  have hn2 : cVecNorm (fun i => (y i : ℂ)) = ‖v‖ := by
    rw [PiLp.norm_eq_of_L2]; unfold cVecNorm cVecNormSq
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [y]
  rw [hmul, hn1, hn2] at h
  exact h

/-- **Neumann series inverse** for `1 + A` when `cMatOpNorm A < 1`:
    `1 + A` is invertible with `(1 + A)⁻¹ = ∑' m, (-A)^m` and `‖(1 + A)⁻¹‖ ≤ (1 - ‖A‖)⁻¹`. -/
theorem neumann_inv_one_add {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : cMatOpNorm A < 1) :
    let S : Matrix (Fin k) (Fin k) ℂ := ∑' m : ℕ, (-A) ^ m
    (1 + A) * S = 1 ∧ S * (1 + A) = 1 ∧
      cMatOpNorm S ≤ (1 - cMatOpNorm A)⁻¹ := by
  have hsumm_norm : Summable (fun m : ℕ => ‖(-A : Matrix (Fin k) (Fin k) ℂ) ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (summable_geometric_of_lt_one (cMatOpNorm_nonneg A) hA)
    by_cases hm : m = 0
    · subst hm; simp only [pow_zero]; exact cMatOpNorm_one_le
    · exact (cMatOpNorm_pow_le (-A) m (by omega)).trans (by rw [cMatOpNorm_neg])
  have hsumm : Summable (fun m : ℕ => (-A : Matrix (Fin k) (Fin k) ℂ) ^ m) :=
    hsumm_norm.of_norm
  set S : Matrix (Fin k) (Fin k) ℂ := ∑' m : ℕ, (-A) ^ m
  -- Partial sum telescoping: (1 + A) * ∑_{m < N} (-A)^m = 1 - (-A)^N → 1
  have htel_left : ∀ N : ℕ, (1 + A) * (∑ m ∈ Finset.range N, (-A) ^ m) = 1 - (-A) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      rw [add_mul, one_mul, neg_mul]
      abel
  have htel_right : ∀ N : ℕ, (∑ m ∈ Finset.range N, (-A) ^ m) * (1 + A) = 1 - (-A) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      rw [mul_add, mul_one, mul_neg]
      abel
  have htend_pow : Filter.Tendsto (fun N : ℕ => (-A : Matrix (Fin k) (Fin k) ℂ) ^ N)
      Filter.atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  have htend_sum : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (-A) ^ m)
      Filter.atTop (nhds S) :=
    hsumm.hasSum.tendsto_sum_nat
  have hleft : (1 + A) * S = 1 := by
    have h1 : Filter.Tendsto (fun N => (1 + A) * ∑ m ∈ Finset.range N, (-A) ^ m)
        Filter.atTop (nhds ((1 + A) * S)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend_sum
    have h2 : Filter.Tendsto (fun N => (1 : Matrix (Fin k) (Fin k) ℂ) - (-A) ^ N)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub htend_pow
    simp_rw [htel_left] at h1
    simpa using tendsto_nhds_unique h1 h2
  have hright : S * (1 + A) = 1 := by
    have h1 : Filter.Tendsto (fun N => (∑ m ∈ Finset.range N, (-A) ^ m) * (1 + A))
        Filter.atTop (nhds (S * (1 + A))) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp htend_sum
    have h2 : Filter.Tendsto (fun N => (1 : Matrix (Fin k) (Fin k) ℂ) - (-A) ^ N)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub htend_pow
    simp_rw [htel_right] at h1
    simpa using tendsto_nhds_unique h1 h2
  have hnorm_S : cMatOpNorm S ≤ (1 - cMatOpNorm A)⁻¹ := by
    calc
      ‖S‖ ≤ ∑' m : ℕ, ‖(-A : Matrix (Fin k) (Fin k) ℂ) ^ m‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' m : ℕ, cMatOpNorm A ^ m :=
          hsumm_norm.tsum_le_tsum (fun m => by
            by_cases hm : m = 0
            · subst hm; simp only [pow_zero]; exact cMatOpNorm_one_le
            · exact (cMatOpNorm_pow_le (-A) m (by omega)).trans (by rw [cMatOpNorm_neg]))
            (summable_geometric_of_lt_one (cMatOpNorm_nonneg A) hA)
      _ = (1 - cMatOpNorm A)⁻¹ := tsum_geometric_of_lt_one (cMatOpNorm_nonneg A) hA
  exact ⟨hleft, hright, hnorm_S⟩

lemma isUnit_one_add_of_cMatOpNorm_lt_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : cMatOpNorm A < 1) : IsUnit (1 + A) := by
  obtain ⟨hl, hr, _⟩ := neumann_inv_one_add A hA
  exact ⟨⟨1 + A, ∑' m : ℕ, (-A) ^ m, hl, hr⟩, rfl⟩

lemma inv_one_add_eq_neumann {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : cMatOpNorm A < 1) :
    (1 + A)⁻¹ = ∑' m : ℕ, (-A) ^ m := by
  obtain ⟨hl, _, _⟩ := neumann_inv_one_add A hA
  have hdet : IsUnit (1 + A).det := by
    have h1 : (1 + A).det * (∑' m : ℕ, (-A) ^ m).det = 1 := by
      rw [← Matrix.det_mul, hl, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hinv_mul : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul _ hdet
  calc
    (1 + A)⁻¹ = (1 + A)⁻¹ * ((1 + A) * ∑' m : ℕ, (-A) ^ m) := by rw [hl, Matrix.mul_one]
    _ = ((1 + A)⁻¹ * (1 + A)) * ∑' m : ℕ, (-A) ^ m := (Matrix.mul_assoc _ _ _).symm
    _ = ∑' m : ℕ, (-A) ^ m := by rw [hinv_mul, Matrix.one_mul]

lemma cMatOpNorm_inv_one_add_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : cMatOpNorm A < 1) :
    cMatOpNorm (1 + A)⁻¹ ≤ (1 - cMatOpNorm A)⁻¹ := by
  rw [inv_one_add_eq_neumann A hA]
  exact (neumann_inv_one_add A hA).2.2

/-- Convergent matrix logarithm series `Log(I + A) := ∑_{m=1}^∞ ((-1)^{m-1} / m) A^m` (eq. 508). -/
noncomputable def matLogOneAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑' m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) • A ^ (m + 1)

/-- Holomorphic determinant branch `det(I + A)^{-1/2} := exp[-½ tr Log(I + A)]` (eq. 510). -/
noncomputable def detInvSqrtOneAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd A))

lemma summable_matLogOneAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : cMatOpNorm A < 1) :
    Summable (fun m : ℕ => (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) • A ^ (m + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (cMatOpNorm_nonneg A) hA).mul_left (cMatOpNorm A))
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
    exact_mod_cast Nat.succ_pos m
  have h2 : cMatOpNorm (A ^ (m + 1)) ≤ cMatOpNorm A ^ (m + 1) :=
    cMatOpNorm_pow_le A (m + 1) (Nat.succ_pos m)
  calc
    1 / ((m + 1 : ℕ) : ℝ) * cMatOpNorm (A ^ (m + 1))
        ≤ 1 * cMatOpNorm A ^ (m + 1) :=
          mul_le_mul h1 h2 (cMatOpNorm_nonneg _) zero_le_one
    _ = cMatOpNorm A * cMatOpNorm A ^ m := by rw [one_mul, pow_succ']

/-- Trace of `matLogOneAdd A` equals the series `∑' m, ((-1)^m / (m + 1)) * tr(A^{m+1})`. -/
lemma trace_matLogOneAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : cMatOpNorm A < 1) :
    Matrix.trace (matLogOneAdd A) =
      ∑' m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * Matrix.trace (A ^ (m + 1)) := by
  have hcont : Continuous (Matrix.trace : Matrix (Fin k) (Fin k) ℂ → ℂ) := by
    have hent : ∀ i : Fin k, Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M i i) := fun i =>
      (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact norm_entry_le_cMatOpNorm (M₁ - M₂) i i).continuous
    change Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => ∑ i : Fin k, M i i)
    fun_prop
  let trCLM : Matrix (Fin k) (Fin k) ℂ →L[ℂ] ℂ :=
    { toLinearMap := Matrix.traceLinearMap (Fin k) ℂ ℂ
      cont := hcont }
  have h := trCLM.map_tsum (summable_matLogOneAdd A hA)
  change trCLM (matLogOneAdd A) = _
  rw [matLogOneAdd, h]
  congr 1; funext m
  change Matrix.trace ((((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) • A ^ (m + 1)) = _
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Trace cyclicity on `matLogOneAdd`: `tr Log(I + X * Y) = tr Log(I + Y * X)`. -/
lemma trace_matLogOneAdd_mul_comm {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ)
    (hXY : cMatOpNorm (X * Y) < 1) (hYX : cMatOpNorm (Y * X) < 1) :
    Matrix.trace (matLogOneAdd (X * Y)) = Matrix.trace (matLogOneAdd (Y * X)) := by
  rw [trace_matLogOneAdd (X * Y) hXY, trace_matLogOneAdd (Y * X) hYX]
  congr 1; funext m; congr 1
  have hpow : ∀ n : ℕ, Matrix.trace ((X * Y) ^ (n + 1)) = Matrix.trace ((Y * X) ^ (n + 1)) := by
    intro n
    have hshift : (X * Y) ^ (n + 1) = X * ((Y * X) ^ n * Y) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
    have hshift2 : (Y * X) ^ (n + 1) = ((Y * X) ^ n * Y) * X := by
      rw [pow_succ, Matrix.mul_assoc]
    rw [hshift, Matrix.trace_mul_comm, ← hshift2]
  exact hpow m

lemma detInvSqrtOneAdd_mul_comm {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ)
    (hXY : cMatOpNorm (X * Y) < 1) (hYX : cMatOpNorm (Y * X) < 1) :
    detInvSqrtOneAdd (X * Y) = detInvSqrtOneAdd (Y * X) := by
  unfold detInvSqrtOneAdd
  rw [trace_matLogOneAdd_mul_comm X Y hXY hYX]

/-- Scalar logarithm power series identity: for `|x| < 1`,
    `∑' m : ℕ, ((-1)^m / (m + 1)) * x^(m + 1) = Real.log (1 + x)`. -/
lemma tsum_log_one_add_real {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ, (((-1 : ℝ) ^ m) / ((m + 1 : ℕ) : ℝ)) * x ^ (m + 1) = Real.log (1 + x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])
  -- h : HasSum (fun n => (-x)^(n+1) / (n+1)) (-Real.log (1 - (-x)))
  have hneg := h.neg
  simp only [sub_neg_eq_add, neg_neg] at hneg
  rw [← hneg.tsum_eq]
  congr 1; funext m
  have hxpow : (-x) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
    rw [← mul_pow]; ring
  rw [hxpow, pow_succ]
  push_cast; ring

/-- For a real symmetric matrix `M` with `matOpNorm M < 1`, `detInvSqrtOneAdd (M.map ofReal)`
    equals `∏ i, (1 + λ_i)^{-1/2}` where `λ_i` are the real eigenvalues of `M`. -/
lemma detInvSqrtOneAdd_of_real_symm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hMsym : M.IsHermitian) (hM : matOpNorm M < 1) :
    detInvSqrtOneAdd (M.map Complex.ofReal) =
      ∏ i : Fin k, (((1 + hMsym.eigenvalues i : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hMc : cMatOpNorm (M.map Complex.ofReal) < 1 := by rwa [cMatOpNorm_ofReal]
  unfold detInvSqrtOneAdd
  rw [trace_matLogOneAdd _ hMc]
  -- Eigenvalues λ_i satisfy |λ_i| ≤ matOpNorm M < 1!
  have hspec := hMsym.spectral_theorem
  let U : Matrix (Fin k) (Fin k) ℝ := (hMsym.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let lam : Fin k → ℝ := hMsym.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hMsym.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU_mul' : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hMsym.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hM_diag : M = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  have hmap_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y => by
    ext a b; simp [Matrix.mul_apply]
  have hlam_lt : ∀ i : Fin k, |lam i| < 1 := by
    intro i
    have hdiag_eq : Matrix.diagonal lam = Uᵀ * M * U := by
      rw [hM_diag, Matrix.mul_assoc, Matrix.mul_assoc, hU_mul', Matrix.mul_one,
        ← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
    have hUc : cMatOpNorm ((Matrix.diagonal lam).map Complex.ofReal) ≤ matOpNorm M := by
      rw [hdiag_eq, hmap_mul, hmap_mul]
      have hU1 : (U.map Complex.ofReal)ᴴ * (U.map Complex.ofReal) = 1 := by
        ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
        have := congr_fun (congr_fun hU_mul' a) b
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
          congrArg Complex.ofReal this
      have hU2 : (U.map Complex.ofReal) * (U.map Complex.ofReal)ᴴ = 1 := by
        ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
        have := congr_fun (congr_fun hU_mul a) b
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
          congrArg Complex.ofReal this
      have hUt : (Uᵀ.map Complex.ofReal) = (U.map Complex.ofReal)ᴴ := by ext a b; simp
      rw [hUt, cMatOpNorm_mul_unitary _ _ hU2,
        cMatOpNorm_unitary_mul _ _ (by rwa [Matrix.conjTranspose_conjTranspose]), cMatOpNorm_ofReal]
    have hent := norm_entry_le_cMatOpNorm ((Matrix.diagonal lam).map Complex.ofReal) i i
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs] at hent
    exact lt_of_le_of_lt (hent.trans hUc) hM
  -- tr((M.map ofReal)^{m+1}) = ∑ i, (λ_i)^{m+1}
  have htr_pow : ∀ m : ℕ, Matrix.trace ((M.map Complex.ofReal) ^ (m + 1)) =
      ∑ i : Fin k, ((lam i : ℂ) ^ (m + 1)) := by
    intro m
    have hpow_M : M ^ (m + 1) = U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ := by
      induction m with
      | zero => simpa using hM_diag
      | succ m ih =>
        rw [pow_succ, ih, hM_diag]
        have : U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ *
            (U * Matrix.diagonal lam * Uᵀ) =
            U * (Matrix.diagonal (fun i => lam i ^ (m + 1)) *
              (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
        rw [this, hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2
    have hpow_C : ∀ n : ℕ, (M.map Complex.ofReal) ^ (n + 1) = (M ^ (n + 1)).map Complex.ofReal := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        conv_lhs => rw [pow_succ]
        conv_rhs => rw [pow_succ]
        rw [ih, hmap_mul]
    rw [hpow_C m, hpow_M]
    have htr_R : Matrix.trace (U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ) =
        ∑ i : Fin k, lam i ^ (m + 1) := by
      rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
    have htr_map : Matrix.trace ((U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ).map Complex.ofReal) =
        ((Matrix.trace (U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ) : ℝ) : ℂ) := by
      simp [Matrix.trace]
    rw [htr_map, htr_R]
    push_cast; rfl
  simp_rw [htr_pow, Finset.mul_sum]
  have hsumm_i : ∀ i : Fin k,
      Summable (fun m : ℕ => (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * (lam i : ℂ) ^ (m + 1)) := by
    intro i
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (abs_nonneg _) (hlam_lt i)).mul_left |lam i|)
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
      exact_mod_cast Nat.succ_pos m
    calc
      1 / ((m + 1 : ℕ) : ℝ) * |lam i| ^ (m + 1)
          ≤ 1 * |lam i| ^ (m + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = |lam i| * |lam i| ^ m := by rw [one_mul, pow_succ']
  rw [Summable.tsum_finsetSum (fun i _ => hsumm_i i)]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hlog : (∑' m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * (lam i : ℂ) ^ (m + 1)) =
      ((Real.log (1 + lam i) : ℝ) : ℂ) := by
    rw [← tsum_log_one_add_real (hlam_lt i)]
    have hcast : ∀ m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * (lam i : ℂ) ^ (m + 1) =
        (((((-1 : ℝ) ^ m) / ((m + 1 : ℕ) : ℝ)) * lam i ^ (m + 1) : ℝ) : ℂ) := by
      intro m; push_cast; rfl
    simp_rw [hcast]
    have hsumm_r : Summable (fun m : ℕ => (((-1 : ℝ) ^ m) / ((m + 1 : ℕ) : ℝ)) * lam i ^ (m + 1)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one (abs_nonneg _) (hlam_lt i)).mul_left |lam i|)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)), abs_pow]
      have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
        exact_mod_cast Nat.succ_pos m
      calc
        1 / ((m + 1 : ℕ) : ℝ) * |lam i| ^ (m + 1)
            ≤ 1 * |lam i| ^ (m + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |lam i| * |lam i| ^ m := by rw [one_mul, pow_succ']
    exact (Complex.ofRealCLM.map_tsum hsumm_r).symm
  rw [hlog]
  have h1pos : 0 < 1 + lam i := by linarith [(abs_lt.mp (hlam_lt i)).1]
  rw [show -(1 / 2 : ℂ) * ((Real.log (1 + lam i) : ℝ) : ℂ) =
      ((-(1 / 2 : ℝ) * Real.log (1 + lam i) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos h1pos, mul_comm]

/-! ### Part 1: Constructive Takagi Factorization & Lemma 3.1 (`lem:gaussian-completion`) -/

private lemma matrix_mul_eq_one_comm {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (h : A * B = 1) : B * A = 1 := by
  have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hd : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hB : B = A⁻¹ := by
    calc
      B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul _ hd]

/-- **Takagi Factorization** for every complex symmetric matrix `S = Sᵀ ∈ ℂ^{k × k}`:
    There exist a unitary matrix `U` (`Uᴴ U = U Uᴴ = I`) and real nonnegative singular values
    `σ : Fin k → ℝ` (`σ i ≥ 0`) such that `S = U * diag(σ) * Uᵀ`.
    Consequently, `A_T := U * diag(√σ)` satisfies `A_T A_Tᵀ = S`, `‖A_T‖² = ‖S‖`, and
    `‖A_T A_Tᴴ‖_F = ‖S‖_F`.

    Proof (following `paper.tex` line 518): Form the `2k × 2k` real symmetric matrix
    `M_S = [[Re S, Im S], [Im S, -Re S]]` representing the antilinear map `v ↦ S v̄` on `ℝ^{2k}`.
    Multiplication by `i` (`J(x, y) = (-y, x)`) anticommutes with `M_S`, pairing its positive and
    negative eigenspaces isometrically, so a real orthonormal eigenbasis of `E_+` is complex
    orthonormal; extending by a complex orthonormal basis of `ker(M_S)` yields `U` with `S Ū = U Σ`. -/
theorem takagi_factorization {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) (hS : Sᵀ = S) :
    ∃ (U : Matrix (Fin k) (Fin k) ℂ) (σ : Fin k → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      S = U * Matrix.diagonal (fun i => (σ i : ℂ)) * Uᵀ := by
  classical
  -- Step 1: Build the 2k × 2k real symmetric matrix M on Fin k ⊕ Fin k representing v ↦ S v̄
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (S.map Complex.re) (S.map Complex.im)
      (S.map Complex.im) (-(S.map Complex.re))
  have hS_sym : ∀ i j : Fin k, S j i = S i j := fun i j => by
    have := congr_fun (congr_fun hS i) j; simpa using this
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [M, Matrix.fromBlocks, hS_sym]
  -- Maps Φ : ℝ^{2k} → ℂ^k and J : ℝ^{2k} → ℝ^{2k} (multiplication by I)
  let Φ : (Fin k ⊕ Fin k → ℝ) → (Fin k → ℂ) :=
    fun w i => (w (Sum.inl i) : ℂ) + (w (Sum.inr i) : ℂ) * Complex.I
  let Φinv : (Fin k → ℂ) → (Fin k ⊕ Fin k → ℝ) :=
    fun u a => Sum.elim (fun i => (u i).re) (fun i => (u i).im) a
  let J : (Fin k ⊕ Fin k → ℝ) → (Fin k ⊕ Fin k → ℝ) :=
    fun w a => Sum.elim (fun i => -w (Sum.inr i)) (fun i => w (Sum.inl i)) a
  have hΦ_inv : ∀ u : Fin k → ℂ, Φ (Φinv u) = u := fun u => by
    funext i; exact Complex.re_add_im (u i)
  have hΦ_J : ∀ w, Φ (J w) = fun i => Complex.I * Φ w i := fun w => by
    funext i; apply Complex.ext <;> simp [Φ, J]
  have hJ_J : ∀ w, J (J w) = -w := fun w => by
    funext a; rcases a with i | i <;> simp [J]
  have hM_J : ∀ w, M.mulVec (J w) = -J (M.mulVec w) := fun w => by
    funext a
    rcases a with i | i
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.neg_apply, J, Sum.elim_inl,
        Sum.elim_inr, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply,
        neg_neg]
      have h1 : ∑ x : Fin k, (S i x).re * -w (Sum.inr x) = -(∑ x : Fin k, (S i x).re * w (Sum.inr x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x : Fin k, -(S i x).re * w (Sum.inr x) = -(∑ x : Fin k, (S i x).re * w (Sum.inr x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.neg_apply, J, Sum.elim_inl,
        Sum.elim_inr, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply]
      have h1 : ∑ x : Fin k, (S i x).im * -w (Sum.inr x) = -(∑ x : Fin k, (S i x).im * w (Sum.inr x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x : Fin k, -(S i x).re * w (Sum.inl x) = -(∑ x : Fin k, (S i x).re * w (Sum.inl x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
  have hS_conj_eq : ∀ w, S.mulVec (fun j => star (Φ w j)) = Φ (M.mulVec w) := fun w => by
    funext i
    simp only [Matrix.mulVec, dotProduct, Φ, M, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, Matrix.neg_apply]
    apply Complex.ext
    · simp [Complex.re_sum, Finset.sum_add_distrib]
    · simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ x : Fin k, (S i x).re * -w (Sum.inr x)) = ∑ x : Fin k, -(S i x).re * w (Sum.inr x) :=
        Finset.sum_congr rfl fun _ _ => by ring
      linarith
  -- Complex inner product in terms of real inner products on ℝ^{2k}
  have hinner_C : ∀ w₁ w₂ : Fin k ⊕ Fin k → ℝ,
      (∑ i : Fin k, star (Φ w₁ i) * Φ w₂ i) =
        ((dotProduct w₁ w₂ : ℝ) : ℂ) + ((dotProduct (J w₁) w₂ : ℝ) : ℂ) * Complex.I := by
    intro w₁ w₂
    simp only [dotProduct, Fintype.sum_sum_type, Φ, J, Sum.elim_inl, Sum.elim_inr]
    apply Complex.ext
    · simp [Complex.re_sum, ← Finset.sum_add_distrib]
    · simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
      rw [Finset.sum_add_distrib]
      linarith
  -- Real spectral eigenbasis of M on Fin k ⊕ Fin k
  let evec : (Fin k ⊕ Fin k) → (Fin k ⊕ Fin k → ℝ) := fun r =>
    WithLp.ofLp (hM_herm.eigenvectorBasis r)
  let lam : (Fin k ⊕ Fin k) → ℝ := hM_herm.eigenvalues
  have hevec_mul : ∀ r, M.mulVec (evec r) = lam r • evec r := fun r => by
    have h := hM_herm.mulVec_eigenvectorBasis r
    simpa [evec, lam] using h
  have hevec_ortho : ∀ r s, dotProduct (evec r) (evec s) = if r = s then 1 else 0 := by
    intro r s
    have h := hM_herm.eigenvectorBasis.orthonormal
    have hinner := orthonormal_iff_ite.mp h r s
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [evec, dotProduct_comm] using hinner
  -- Positive-eigenvalue index set P
  let P : Finset (Fin k ⊕ Fin k) := Finset.univ.filter (fun r => 0 < lam r)
  -- For r, s ∈ P, ⟨J (evec r), evec s⟩_ℝ = 0!
  have hJ_ortho_P : ∀ r ∈ P, ∀ s ∈ P, dotProduct (J (evec r)) (evec s) = 0 := by
    intro r hr s hs
    have hlr : 0 < lam r := (Finset.mem_filter.mp hr).2
    have hls : 0 < lam s := (Finset.mem_filter.mp hs).2
    have h1 : dotProduct (M.mulVec (J (evec r))) (evec s) = -(lam r) * dotProduct (J (evec r)) (evec s) := by
      rw [hM_J, hevec_mul]
      have hJsmul : J (lam r • evec r) = lam r • J (evec r) := by
        funext a; rcases a with i | i <;> simp [J]
      rw [hJsmul, neg_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have h2 : dotProduct (M.mulVec (J (evec r))) (evec s) = lam s * dotProduct (J (evec r)) (evec s) := by
      have hsym : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM_herm
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hevec_mul,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
    nlinarith
  -- Therefore {WithLp.toLp 2 (Φ (evec r)) : r ∈ P} is complex-orthonormal in EuclideanSpace ℂ (Fin k)!
  let vP : { r // r ∈ P } → EuclideanSpace ℂ (Fin k) := fun r => WithLp.toLp 2 (Φ (evec r.1))
  have hvP_ortho : Orthonormal ℂ vP := by
    rw [orthonormal_iff_ite]
    intro r s
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin k, Φ (evec s.1) i * star (Φ (evec r.1) i) = if r = s then 1 else 0
    have hcomm : ∑ i : Fin k, Φ (evec s.1) i * star (Φ (evec r.1) i) =
        ∑ i : Fin k, star (Φ (evec r.1) i) * Φ (evec s.1) i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hinner_C, hevec_ortho, hJ_ortho_P r.1 r.2 s.1 s.2]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hrs' : r.1 ≠ s.1 := fun h => hrs (Subtype.ext h)
      simp [hrs, hrs']
  -- Let W = span_ℂ (range vP); extend by an orthonormal basis of Wᗮ!
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := Submodule.span ℂ (Set.range vP)
  let bWperp := stdOrthonormalBasis ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin k)))
  -- Every vector in Wᗮ satisfies S * star u = 0!
  have hWperp_ker : ∀ u : EuclideanSpace ℂ (Fin k), u ∈ Wᗮ →
      S.mulVec (fun j => star (WithLp.ofLp u j)) = 0 := by
    intro u hu
    let w := Φinv (WithLp.ofLp u)
    have hΦw : Φ w = WithLp.ofLp u := hΦ_inv _
    rw [← hΦw, hS_conj_eq]
    -- Show w is orthogonal to every evec t with lam t ≠ 0!
    have hw_orth_P : ∀ r ∈ P, dotProduct (evec r) w = 0 ∧ dotProduct (J (evec r)) w = 0 := by
      intro r hr
      have hmem : vP ⟨r, hr⟩ ∈ W := Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
      have h0 : inner ℂ (vP ⟨r, hr⟩) u = 0 := (Submodule.mem_orthogonal W u).mp hu _ hmem
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      have h0' : ∑ i : Fin k, star (Φ (evec r) i) * Φ w i = 0 := by
        have : ∑ i : Fin k, star (Φ (evec r) i) * Φ w i =
            ∑ i : Fin k, WithLp.ofLp u i * star (Φ (evec r) i) :=
          Finset.sum_congr rfl fun i _ => by rw [hΦw]; ring
        rw [this]; exact h0
      rw [hinner_C] at h0'
      have hre := congrArg Complex.re h0'
      have him := congrArg Complex.im h0'
      simp at hre him
      exact ⟨hre, him⟩
    have hw_orth_nz : ∀ t : Fin k ⊕ Fin k, lam t ≠ 0 → dotProduct (evec t) w = 0 := by
      intro t ht
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · -- lam t < 0: J (evec t) is an eigenvector of M with eigenvalue -lam t > 0!
        have hJt_eig : M.mulVec (J (evec t)) = (-lam t) • J (evec t) := by
          rw [hM_J, hevec_mul]
          funext a; rcases a with i | i <;> simp [J]
        -- Expand J (evec t) in the real orthonormal eigenbasis {evec r}:
        -- only coefficients r ∈ P can be nonzero!
        have hJt_expand : J (evec t) = ∑ r : Fin k ⊕ Fin k, dotProduct (evec r) (J (evec t)) • evec r := by
          have h := hM_herm.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (J (evec t)))
          have h' := congrArg WithLp.ofLp h
          simpa [evec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h'.symm
        have hJt_coeff0 : ∀ r : Fin k ⊕ Fin k, r ∉ P → dotProduct (evec r) (J (evec t)) = 0 := by
          intro r hr
          have hlr : lam r ≤ 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr; exact hr
          have h1 : dotProduct (M.mulVec (evec r)) (J (evec t)) = lam r * dotProduct (evec r) (J (evec t)) := by
            rw [hevec_mul, smul_dotProduct, smul_eq_mul]
          have h2 : dotProduct (M.mulVec (evec r)) (J (evec t)) = (-lam t) * dotProduct (evec r) (J (evec t)) := by
            have hsym : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM_herm
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
              hJt_eig, smul_dotProduct, smul_eq_mul, dotProduct_comm]
          nlinarith
        -- Apply J to both sides: evec t = -J (J (evec t)) = -∑ r ∈ P, c_r • J (evec r)!
        have het : evec t = -(∑ r ∈ P, dotProduct (evec r) (J (evec t)) • J (evec r)) := by
          have h1 : J (J (evec t)) = ∑ r ∈ P, dotProduct (evec r) (J (evec t)) • J (evec r) := by
            have hJ_lin : ∀ (s : Finset (Fin k ⊕ Fin k)) (c : (Fin k ⊕ Fin k) → ℝ)
                (f : (Fin k ⊕ Fin k) → (Fin k ⊕ Fin k → ℝ)),
                J (∑ r ∈ s, c r • f r) = ∑ r ∈ s, c r • J (f r) := by
              intro s c f; funext a; rcases a with i | i <;>
                simp [J, Finset.sum_apply, Finset.sum_neg_distrib]
            have hdrop : ∑ r : Fin k ⊕ Fin k, dotProduct (evec r) (J (evec t)) • evec r =
                ∑ r ∈ P, dotProduct (evec r) (J (evec t)) • evec r := by
              symm; refine Finset.sum_subset (Finset.subset_univ P) fun r _ hr => by
                rw [hJt_coeff0 r hr, zero_smul]
            conv_lhs => rw [hJt_expand, hdrop, hJ_lin]
          rw [hJ_J] at h1
          have := congrArg Neg.neg h1
          simpa using this
        rw [het, neg_dotProduct, sum_dotProduct]
        have hzero : ∑ r ∈ P, dotProduct (dotProduct (evec r) (J (evec t)) • J (evec r)) w = 0 :=
          Finset.sum_eq_zero fun r hr => by rw [smul_dotProduct, (hw_orth_P r hr).2, smul_zero]
        rw [hzero, neg_zero]
      · exact (hw_orth_P t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)).1
    -- Expand w in the eigenbasis {evec t} and apply M:
    have hw_expand : w = ∑ t : Fin k ⊕ Fin k, dotProduct (evec t) w • evec t := by
      have h := hM_herm.eigenvectorBasis.sum_repr' (WithLp.toLp 2 w)
      have h' := congrArg WithLp.ofLp h
      simpa [evec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h'.symm
    have hMw : M.mulVec w = 0 := by
      rw [hw_expand, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Matrix.mulVec_smul, hevec_mul]
      by_cases ht : lam t = 0
      · rw [ht, zero_smul, smul_zero]
      · rw [hw_orth_nz t ht, zero_smul]
    rw [hMw]; funext i; simp [Φ]
  -- Count dimensions: |P| + finrank Wᗮ = k!
  have hW_dim : Module.finrank ℂ W = P.card := by
    have hli := hvP_ortho.linearIndependent
    have hspan : W = Submodule.span ℂ (Set.range vP) := rfl
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hsum_dim : P.card + Module.finrank ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin k))) = k := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace_fin] at h
    exact h
  -- Concatenate the two orthonormal families indexed by {r // r ∈ P} ⊕ Fin (finrank Wᗮ) ≃ Fin k!
  let eqvIdx : ({ r // r ∈ P } ⊕ Fin (Module.finrank ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin k))))) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [hsum_dim])
  let colVec : Fin k → EuclideanSpace ℂ (Fin k) := fun j =>
    Sum.elim vP (fun q => (bWperp q : EuclideanSpace ℂ (Fin k))) (eqvIdx.symm j)
  let σ : Fin k → ℝ := fun j =>
    Sum.elim (fun r : { r // r ∈ P } => lam r.1) (fun _ => 0) (eqvIdx.symm j)
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j => by
    dsimp [σ]
    cases h : eqvIdx.symm j with
    | inl r => exact le_of_lt (Finset.mem_filter.mp r.2).2
    | inr q => exact le_rfl
  have hcol_ortho : Orthonormal ℂ colVec := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp [colVec]
    cases h1 : eqvIdx.symm j₁ with
    | inl r₁ =>
      cases h2 : eqvIdx.symm j₂ with
      | inl r₂ =>
        have hor := orthonormal_iff_ite.mp hvP_ortho r₁ r₂
        simp only [Sum.elim_inl]
        rw [hor]
        by_cases hjj : j₁ = j₂
        · subst hjj; rw [h1] at h2; cases h2; simp
        · have hne : r₁ ≠ r₂ := fun h => hjj (eqvIdx.symm.injective (by rw [h1, h2, h]))
          simp [hjj, hne]
      | inr q₂ =>
        have hne : j₁ ≠ j₂ := fun h => by subst h; rw [h1] at h2; cases h2
        have hmem1 : vP r₁ ∈ W := Submodule.subset_span ⟨r₁, rfl⟩
        have hmem2 : (bWperp q₂ : EuclideanSpace ℂ (Fin k)) ∈ Wᗮ := (bWperp q₂).2
        simp [hne, (Submodule.mem_orthogonal W _).mp hmem2 _ hmem1]
    | inr q₁ =>
      cases h2 : eqvIdx.symm j₂ with
      | inl r₂ =>
        have hne : j₁ ≠ j₂ := fun h => by subst h; rw [h1] at h2; cases h2
        have hmem1 : (bWperp q₁ : EuclideanSpace ℂ (Fin k)) ∈ Wᗮ := (bWperp q₁).2
        have hmem2 : vP r₂ ∈ W := Submodule.subset_span ⟨r₂, rfl⟩
        have h0 : inner ℂ (vP r₂) (bWperp q₁ : EuclideanSpace ℂ (Fin k)) = 0 :=
          (Submodule.mem_orthogonal W _).mp hmem1 _ hmem2
        have h0' : inner ℂ (bWperp q₁ : EuclideanSpace ℂ (Fin k)) (vP r₂) = 0 := by
          rw [← inner_conj_symm, h0, map_zero]
        simp [hne, h0']
      | inr q₂ =>
        have hor := orthonormal_iff_ite.mp bWperp.orthonormal q₁ q₂
        change inner ℂ (bWperp q₁ : EuclideanSpace ℂ (Fin k)) (bWperp q₂ : EuclideanSpace ℂ (Fin k)) = _
        have hin : inner ℂ (bWperp q₁ : EuclideanSpace ℂ (Fin k)) (bWperp q₂ : EuclideanSpace ℂ (Fin k)) =
            inner ℂ (bWperp q₁) (bWperp q₂) := rfl
        rw [hin, hor]
        by_cases hjj : j₁ = j₂
        · subst hjj; rw [h1] at h2; cases h2; simp
        · have hne : q₁ ≠ q₂ := fun h => hjj (eqvIdx.symm.injective (by rw [h1, h2, h]))
          simp [hjj, hne]
  -- Build the unitary matrix U with columns colVec!
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => WithLp.ofLp (colVec j) i
  have hUhU : Uᴴ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hor := orthonormal_iff_ite.mp hcol_ortho j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hor
    have hcomm : ∑ i : Fin k, star (WithLp.ofLp (colVec j₁) i) * WithLp.ofLp (colVec j₂) i =
        ∑ i : Fin k, WithLp.ofLp (colVec j₂) i * star (WithLp.ofLp (colVec j₁) i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; exact hor
  have hUUh : U * Uᴴ = 1 := matrix_mul_eq_one_comm hUhU
  -- Check S * U.map star = U * diagonal σ!
  have hSU : S * U.map star = U * Matrix.diagonal (fun j => (σ j : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.map_apply, U, Matrix.of_apply]
    change (S.mulVec (fun l => star (WithLp.ofLp (colVec j) l))) i =
      WithLp.ofLp (colVec j) i * (σ j : ℂ)
    dsimp [colVec, σ]
    cases h : eqvIdx.symm j with
    | inl r =>
      dsimp [vP]
      change (S.mulVec (fun l => star (Φ (evec r.1) l))) i = Φ (evec r.1) i * (lam r.1 : ℂ)
      rw [hS_conj_eq, hevec_mul]
      simp [Φ]; ring
    | inr q =>
      change (S.mulVec (fun l => star (WithLp.ofLp (bWperp q : EuclideanSpace ℂ (Fin k)) l))) i =
        WithLp.ofLp (bWperp q : EuclideanSpace ℂ (Fin k)) i * (0 : ℂ)
      rw [hWperp_ker _ (bWperp q).2]
      simp
  -- Multiply on the right by Uᵀ using (U.map star) * Uᵀ = (Uᴴ * U)ᵀ = 1!
  have hUstarUt : U.map star * Uᵀ = 1 := by
    have h1 : (Uᴴ * U)ᵀ = 1 := by rw [hUhU, Matrix.transpose_one]
    have h2 : (Uᴴ * U)ᵀ = Uᵀ * U.map star := by
      ext a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [h2] at h1
    exact matrix_mul_eq_one_comm h1
  refine ⟨U, σ, hUhU, hUUh, hσ_nn, ?_⟩
  calc
    S = S * 1 := (Matrix.mul_one S).symm
    _ = S * (U.map star * Uᵀ) := by rw [hUstarUt]
    _ = (S * U.map star) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U * Matrix.diagonal (fun j => (σ j : ℂ)) * Uᵀ := by rw [hSU]

/-- Every complex symmetric matrix `S = Sᵀ` admits a Takagi factor `A_T` satisfying
    `A_T A_Tᵀ = S`, `‖A_T‖² = ‖S‖`, and `‖A_T A_Tᴴ‖_F = ‖S‖_F`. -/
theorem exists_takagi_factor {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) (hS : Sᵀ = S) :
    ∃ A_T : Matrix (Fin k) (Fin k) ℂ,
      A_T * A_Tᵀ = S ∧
      cMatOpNorm A_T ^ 2 = cMatOpNorm S ∧
      cMatFrobNorm (A_T * A_Tᴴ) = cMatFrobNorm S := by
  obtain ⟨U, σ, hUhU, hUUh, hσ, hfac⟩ := takagi_factorization S hS
  let Dsqrt : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (Real.sqrt (σ i) : ℂ))
  let Dσ : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (σ i : ℂ))
  let A_T : Matrix (Fin k) (Fin k) ℂ := U * Dsqrt
  have hDsq : Dsqrt * Dsqrt = Dσ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ i)]
  have hD_tr : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
  have hD_ct : Dsqrtᴴ = Dsqrt := by
    ext i j; simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have hA_mul_tr : A_T * A_Tᵀ = S := by
    dsimp [A_T]
    rw [Matrix.transpose_mul, hD_tr, Matrix.mul_assoc, ← Matrix.mul_assoc Dsqrt Dsqrt Uᵀ,
      hDsq, ← Matrix.mul_assoc, ← hfac]
  have hA_mul_ct : A_T * A_Tᴴ = U * Dσ * Uᴴ := by
    dsimp [A_T]
    rw [Matrix.conjTranspose_mul, hD_ct, Matrix.mul_assoc, ← Matrix.mul_assoc Dsqrt Dsqrt Uᴴ,
      hDsq, ← Matrix.mul_assoc]
  have hUt_unit1 : Uᵀᴴ * Uᵀ = 1 := by
    have : Uᵀᴴ = U.map star := by ext a b; simp
    rw [this]
    have h1 : (Uᴴ * U)ᵀ = 1 := by rw [hUhU, Matrix.transpose_one]
    have h2 : (Uᴴ * U)ᵀ = Uᵀ * U.map star := by
      ext a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [h2] at h1
    exact matrix_mul_eq_one_comm h1
  have hUt_unit2 : Uᵀ * Uᵀᴴ = 1 := matrix_mul_eq_one_comm hUt_unit1
  have hOp : cMatOpNorm A_T ^ 2 = cMatOpNorm S := by
    rw [← cMatOpNorm_mul_star_self, hA_mul_ct, hfac]
    rw [cMatOpNorm_mul_unitary (U * Dσ) Uᴴ (by rwa [Matrix.conjTranspose_conjTranspose]),
      cMatOpNorm_unitary_mul U Dσ hUhU]
    rw [cMatOpNorm_mul_unitary (U * Dσ) Uᵀ hUt_unit2, cMatOpNorm_unitary_mul U Dσ hUhU]
  have hFrob : cMatFrobNorm (A_T * A_Tᴴ) = cMatFrobNorm S := by
    rw [hA_mul_ct, hfac]
    rw [cMatFrobNorm_mul_unitary (U * Dσ) Uᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
      (by rwa [Matrix.conjTranspose_conjTranspose]),
      cMatFrobNorm_unitary_mul U Dσ hUhU hUUh]
    rw [cMatFrobNorm_mul_unitary (U * Dσ) Uᵀ hUt_unit1 hUt_unit2,
      cMatFrobNorm_unitary_mul U Dσ hUhU hUUh]
  exact ⟨A_T, hA_mul_tr, hOp, hFrob⟩

/-- **Lemma 3.1 Part (i):** Invertibility, symmetry, operator norm, and Frobenius norm bounds
    for `Γ = (I + Ω P_diag)⁻¹ Ω`. -/
theorem lemma_3_1_part_i {k : ℕ} (Ω : Matrix (Fin k) (Fin k) ℂ) (hΩsym : Ωᵀ = Ω)
    {δ_cut : ℝ} (hδ_nn : 0 ≤ δ_cut) (hδ_lt : δ_cut < 1 / 16)
    (hΩ_op : cMatOpNorm Ω ≤ δ_cut)
    (w : Fin k → ℂ) (hw : ∀ i, ‖w i‖ ≤ 2) :
    let P_diag : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => w i ^ 2)
    let Γ : Matrix (Fin k) (Fin k) ℂ := (1 + Ω * P_diag)⁻¹ * Ω
    IsUnit (1 + Ω * P_diag) ∧
    Γᵀ = Γ ∧
    cMatOpNorm Γ ≤ 2 * δ_cut ∧
    cMatFrobNorm Γ ≤ 2 * cMatFrobNorm Ω ∧
    cMatFrobNorm (Γ - Ω) ≤ 8 * δ_cut * cMatFrobNorm Ω := by
  intro P_diag Γ
  have hP_op : cMatOpNorm P_diag ≤ 4 :=
    cMatOpNorm_diagonal_le _ (by norm_num) fun i => by
      rw [norm_pow]; nlinarith [hw i, norm_nonneg (w i)]
  have hΩP_op : cMatOpNorm (Ω * P_diag) ≤ 4 * δ_cut :=
    (cMatOpNorm_mul_le Ω P_diag).trans
      ((mul_le_mul hΩ_op hP_op (cMatOpNorm_nonneg _) hδ_nn).trans (by linarith))
  have hΩP_lt : cMatOpNorm (Ω * P_diag) < 1 / 4 := by linarith
  have hΩP_lt1 : cMatOpNorm (Ω * P_diag) < 1 := by linarith
  have hPΩ_op : cMatOpNorm (P_diag * Ω) < 1 := by
    have h1 : cMatOpNorm (P_diag * Ω) ≤ 4 * δ_cut :=
      (cMatOpNorm_mul_le P_diag Ω).trans
        ((mul_le_mul hP_op hΩ_op (cMatOpNorm_nonneg _) (by norm_num)).trans (by linarith))
    linarith
  have hunit : IsUnit (1 + Ω * P_diag) := isUnit_one_add_of_cMatOpNorm_lt_one _ hΩP_lt1
  have hinv_op : cMatOpNorm (1 + Ω * P_diag)⁻¹ ≤ 2 := by
    refine (cMatOpNorm_inv_one_add_le _ hΩP_lt1).trans ?_
    have h1 : (3 / 4 : ℝ) ≤ 1 - cMatOpNorm (Ω * P_diag) := by linarith
    have h2 : (1 - cMatOpNorm (Ω * P_diag))⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    linarith [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  -- Symmetry Γᵀ = Γ
  have hdet1 : IsUnit (1 + Ω * P_diag).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hdet2 : IsUnit (1 + P_diag * Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_cMatOpNorm_lt_one _ hPΩ_op)
  have hΓ_sym : Γᵀ = Γ := by
    have hP_tr : P_diagᵀ = P_diag := Matrix.diagonal_transpose _
    have htr_eq : (1 + Ω * P_diag)ᵀ = 1 + P_diag * Ω := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hP_tr, hΩsym]
    have hinv_tr : ((1 + Ω * P_diag)⁻¹)ᵀ = (1 + P_diag * Ω)⁻¹ := by
      rw [← htr_eq, Matrix.transpose_nonsing_inv]
    have hcomm : Ω * (1 + P_diag * Ω)⁻¹ = (1 + Ω * P_diag)⁻¹ * Ω := by
      have hmid : (1 + Ω * P_diag) * Ω = Ω * (1 + P_diag * Ω) := by
        simp [add_mul, mul_add, Matrix.mul_assoc]
      calc
        Ω * (1 + P_diag * Ω)⁻¹
            = ((1 + Ω * P_diag)⁻¹ * (1 + Ω * P_diag)) * (Ω * (1 + P_diag * Ω)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mul]
        _ = (1 + Ω * P_diag)⁻¹ * ((1 + Ω * P_diag) * Ω) * (1 + P_diag * Ω)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (1 + Ω * P_diag)⁻¹ * (Ω * (1 + P_diag * Ω)) * (1 + P_diag * Ω)⁻¹ := by rw [hmid]
        _ = (1 + Ω * P_diag)⁻¹ * Ω * ((1 + P_diag * Ω) * (1 + P_diag * Ω)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (1 + Ω * P_diag)⁻¹ * Ω := by rw [Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one]
    dsimp [Γ]
    rw [Matrix.transpose_mul, hΩsym, hinv_tr, hcomm]
  -- Operator & Frobenius norm bounds
  have hΓ_op : cMatOpNorm Γ ≤ 2 * δ_cut :=
    (cMatOpNorm_mul_le _ Ω).trans (mul_le_mul hinv_op hΩ_op (cMatOpNorm_nonneg _) (by norm_num))
  have hΓ_frob : cMatFrobNorm Γ ≤ 2 * cMatFrobNorm Ω :=
    (cMatFrobNorm_mul_le_op_frob _ Ω).trans
      (mul_le_mul_of_nonneg_right hinv_op (cMatFrobNorm_nonneg Ω))
  have hΓ_sub : Γ - Ω = -((1 + Ω * P_diag)⁻¹ * (Ω * P_diag) * Ω) := by
    have h1 : (1 + Ω * P_diag)⁻¹ * (1 + Ω * P_diag) = 1 := Matrix.nonsing_inv_mul _ hdet1
    have h2 : (1 + Ω * P_diag)⁻¹ + (1 + Ω * P_diag)⁻¹ * (Ω * P_diag) = 1 := by
      simpa [mul_add] using h1
    have h3 : (1 + Ω * P_diag)⁻¹ - 1 = -((1 + Ω * P_diag)⁻¹ * (Ω * P_diag)) := by
      have := congrArg (fun X => X - 1 - (1 + Ω * P_diag)⁻¹ * (Ω * P_diag)) h2
      abel_nf at this ⊢; exact this
    dsimp [Γ]
    calc
      (1 + Ω * P_diag)⁻¹ * Ω - Ω = ((1 + Ω * P_diag)⁻¹ - 1) * Ω := by
        rw [sub_mul, Matrix.one_mul]
      _ = -((1 + Ω * P_diag)⁻¹ * (Ω * P_diag)) * Ω := by rw [h3]
      _ = -((1 + Ω * P_diag)⁻¹ * (Ω * P_diag) * Ω) := by rw [neg_mul]
  have hΓ_diff_frob : cMatFrobNorm (Γ - Ω) ≤ 8 * δ_cut * cMatFrobNorm Ω := by
    rw [hΓ_sub]
    have hneg_frob : ∀ X : Matrix (Fin k) (Fin k) ℂ, cMatFrobNorm (-X) = cMatFrobNorm X := fun X => by
      unfold cMatFrobNorm; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hneg_frob]
    calc
      cMatFrobNorm (((1 + Ω * P_diag)⁻¹ * (Ω * P_diag)) * Ω)
          ≤ cMatOpNorm ((1 + Ω * P_diag)⁻¹ * (Ω * P_diag)) * cMatFrobNorm Ω :=
            cMatFrobNorm_mul_le_op_frob _ Ω
      _ ≤ (cMatOpNorm (1 + Ω * P_diag)⁻¹ * cMatOpNorm (Ω * P_diag)) * cMatFrobNorm Ω :=
            mul_le_mul_of_nonneg_right (cMatOpNorm_mul_le _ _) (cMatFrobNorm_nonneg Ω)
      _ ≤ (2 * (4 * δ_cut)) * cMatFrobNorm Ω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hinv_op hΩP_op (cMatOpNorm_nonneg _) (by norm_num))
              (cMatFrobNorm_nonneg Ω)
      _ = 8 * δ_cut * cMatFrobNorm Ω := by ring
  exact ⟨hunit, hΓ_sym, hΓ_op, hΓ_frob, hΓ_diff_frob⟩

/-! #### Complex Gaussian Expectation & Exact Completion Identity (Lemma 3.1 Part (ii)) -/

/-- Standard `k`-dimensional real Gaussian expectation `E_{Z ~ N(0, I_k)}[F(Z)]` of a complex
    function `F : (Fin k → ℝ) → ℂ`. -/
noncomputable def gaussExp (k : ℕ) (F : (Fin k → ℝ) → ℂ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
    ∫ z : Fin k → ℝ, F z * (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)

/-- 1D real-variance complex-tilt Gaussian integral:
    for `a > 0` and any `b : ℂ`,
    `(2π)^{-1/2} ∫ x : ℝ, exp(b x - a x^2 / 2) = a^{-1/2} exp(b^2 / (2 a))`. -/
lemma gaussExp_one_quad {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ x : ℝ, Complex.exp (b * (x : ℂ) - (a : ℂ) * (x : ℂ) ^ 2 / 2) =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (b ^ 2 / (2 * (a : ℂ))) := by
  have ha2_pos : 0 < a / 2 := half_pos ha
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsq : ∀ x : ℝ, b * (x : ℂ) - (a : ℂ) * (x : ℂ) ^ 2 / 2 =
      -((a / 2 : ℂ) * ((x : ℂ) - b / (a : ℂ)) ^ 2) + b ^ 2 / (2 * (a : ℂ)) := by
    intro x; field_simp [ha_ne]; ring
  simp_rw [hsq, Complex.exp_add, MeasureTheory.integral_mul_const]
  -- Evaluate ∫ x : ℝ, exp(-(a/2) * (x - c)^2) = √(2π / a) using integral_gaussian_complex + shift!
  -- First shift by real part Re(b/a), then use Cauchy rectangle contour shift for Im(b/a)!
  have hint_shift : ∀ c : ℂ, ∫ x : ℝ, Complex.exp (-((a / 2 : ℂ) * ((x : ℂ) - c) ^ 2)) =
      ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    intro c
    -- Shift real part: substitute u = x - c.re
    have hre_shift : ∫ x : ℝ, Complex.exp (-((a / 2 : ℂ) * ((x : ℂ) - c) ^ 2)) =
        ∫ x : ℝ, Complex.exp (-((a / 2 : ℂ) * ((x : ℂ) - (c.im : ℂ) * Complex.I) ^ 2)) := by
      rw [← MeasureTheory.integral_sub_right_eq_self _ (-c.re)]
      congr 1; funext x; congr 2; congr 1; congr 1
      apply Complex.ext <;> simp
    rw [hre_shift]
    -- Now use Cauchy integral theorem on rectangle [-R, R] × [0, -c.im] and let R → ∞!
    let f : ℂ → ℂ := fun z => Complex.exp (-((a / 2 : ℂ) * z ^ 2))
    have hf_diff : Differentiable ℂ f := by
      dsimp [f]; fun_prop
    have hbase : ∫ x : ℝ, f (x : ℂ) = ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
      have hreal : ∀ x : ℝ, f (x : ℂ) = Complex.ofRealCLM (Real.exp (-(a / 2) * x ^ 2)) := fun x => by
        dsimp [f]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      simp_rw [hreal]
      rw [Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq ha2_pos),
        Complex.ofRealCLM_apply, integral_gaussian (a / 2)]
      congr 1; congr 1; field_simp
    have htop_int : Integrable (fun x : ℝ => f ((x : ℂ) - (c.im : ℂ) * Complex.I)) := by
      have hdom : ∀ x : ℝ, ‖f ((x : ℂ) - (c.im : ℂ) * Complex.I)‖ =
          Real.exp (a / 2 * c.im ^ 2) * Real.exp (-(a / 2) * x ^ 2) := fun x => by
        dsimp [f]
        rw [Complex.norm_exp, ← Real.exp_add]
        congr 1
        have hsq_re : (((x : ℂ) - (c.im : ℂ) * Complex.I) ^ 2).re = x ^ 2 - c.im ^ 2 := by
          rw [sq, Complex.mul_re]; simp; ring
        have hmul_re : (-((a / 2 : ℂ) * ((x : ℂ) - (c.im : ℂ) * Complex.I) ^ 2)).re =
            -(a / 2) * (x ^ 2 - c.im ^ 2) := by
          rw [Complex.neg_re, Complex.mul_re]
          have ha2_re : ((a / 2 : ℂ)).re = a / 2 := by norm_cast
          have ha2_im : ((a / 2 : ℂ)).im = 0 := by norm_cast
          rw [ha2_re, ha2_im, hsq_re]; ring
        rw [hmul_re]; ring
      refine Integrable.mono' ((integrable_exp_neg_mul_sq ha2_pos).const_mul (Real.exp (a / 2 * c.im ^ 2)))
        (hf_diff.continuous.comp (Complex.continuous_ofReal.sub continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (hdom x).le)
    have hbot_int : Integrable (fun x : ℝ => f (x : ℂ)) := by
      have hreal : ∀ x : ℝ, f (x : ℂ) = ((Real.exp (-(a / 2) * x ^ 2) : ℝ) : ℂ) := fun x => by
        dsimp [f]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      simp_rw [hreal]
      exact (integrable_exp_neg_mul_sq ha2_pos).ofReal
    -- Rectangle integral identity for every R > 0:
    have hrect : ∀ R : ℝ,
        (∫ x in (-R)..R, f (x : ℂ)) - (∫ x in (-R)..R, f ((x : ℂ) - (c.im : ℂ) * Complex.I)) =
          Complex.I * (∫ y in (0 : ℝ)..(-c.im), f ((-R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..(-c.im), f ((R : ℂ) + (y : ℂ) * Complex.I)) := by
      intro R
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        ((-R : ℝ) : ℂ) ((R : ℂ) - (c.im : ℂ) * Complex.I) hf_diff.differentiableOn
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_sub, add_zero] at h0
      have hbot_eq : (fun x : ℝ => f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
          (fun x : ℝ => f (x : ℂ)) := by funext x; simp
      have htop_eq : (fun x : ℝ => f ((x : ℂ) + ((-c.im : ℝ) : ℂ) * Complex.I)) =
          (fun x : ℝ => f ((x : ℂ) - (c.im : ℂ) * Complex.I)) := by
        funext x; congr 1; push_cast; ring
      have hleft_eq : (fun y : ℝ => f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          (fun y : ℝ => f ((-R : ℂ) + (y : ℂ) * Complex.I)) := by
        funext y; congr 1; push_cast; ring
      rw [hbot_eq, htop_eq, hleft_eq] at h0
      simp only [smul_eq_mul] at h0
      linear_combination h0
    -- Vertical sides vanish as R → ∞
    have hside_tend : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Filter.Tendsto (fun R : ℝ =>
          ∫ y in (0 : ℝ)..(-c.im), f ((sgn * R : ℂ) + (y : ℂ) * Complex.I))
          Filter.atTop (nhds 0) := by
      intro sgn hsgn
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      refine squeeze_zero_norm (a := fun R => |c.im| * Real.exp (a / 2 * c.im ^ 2) * Real.exp (-(a / 2) * R ^ 2))
        (fun R => ?_) ?_
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := Real.exp (a / 2 * c.im ^ 2) * Real.exp (-(a / 2) * R ^ 2)) fun y hy => ?_).trans
          (le_of_eq ?_)
        · change ‖Complex.exp (-((a / 2 : ℂ) * ((sgn * R : ℂ) + (y : ℂ) * Complex.I) ^ 2))‖ ≤
            Real.exp (a / 2 * c.im ^ 2) * Real.exp (-(a / 2) * R ^ 2)
          rw [Complex.norm_exp, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hre : (-((a / 2 : ℂ) * ((sgn * R : ℂ) + (y : ℂ) * Complex.I) ^ 2)).re =
              -(a / 2) * ((sgn * R) ^ 2 - y ^ 2) := by
            rw [Complex.neg_re, Complex.mul_re]
            have ha2_re : ((a / 2 : ℂ)).re = a / 2 := by norm_cast
            have ha2_im : ((a / 2 : ℂ)).im = 0 := by norm_cast
            have hsq_re : (((sgn * R : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = (sgn * R) ^ 2 - y ^ 2 := by
              rw [sq, Complex.mul_re]; simp; ring
            rw [ha2_re, ha2_im, hsq_re]; ring
          rw [hre, mul_pow, hsgn2, one_mul]
          have hy2 : y ^ 2 ≤ c.im ^ 2 := by
            have habs : |y| ≤ |c.im| := by
              rcases le_total 0 (-c.im) with h | h
              · rw [Set.uIoc_of_le h] at hy
                rw [abs_of_nonneg (le_of_lt hy.1), ← abs_neg, abs_of_nonneg h]; exact hy.2
              · rw [Set.uIoc_of_ge h] at hy
                have hy0 : y ≤ 0 := hy.2
                rw [abs_of_nonpos hy0, ← abs_neg, abs_of_nonpos h]; linarith [hy.1]
            nlinarith [sq_abs y, sq_abs c.im, abs_nonneg y, abs_nonneg c.im]
          nlinarith
        · rw [sub_zero, abs_neg]; ring
      · have h0 : Filter.Tendsto (fun R : ℝ => Real.exp (-(a / 2) * R ^ 2)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun R : ℝ => -(a / 2) * R ^ 2) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
              (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          exact Real.tendsto_exp_atBot.comp h1
        simpa using h0.const_mul (|c.im| * Real.exp (a / 2 * c.im ^ 2))
    have hdiff_tend : Filter.Tendsto (fun R : ℝ =>
        (∫ x in (-R)..R, f (x : ℂ)) - (∫ x in (-R)..R, f ((x : ℂ) - (c.im : ℂ) * Complex.I)))
        Filter.atTop (nhds ((∫ x : ℝ, f (x : ℂ)) - ∫ x : ℝ, f ((x : ℂ) - (c.im : ℂ) * Complex.I))) :=
      (MeasureTheory.intervalIntegral_tendsto_integral hbot_int Filter.tendsto_neg_atTop_atBot
        Filter.tendsto_id).sub
        (MeasureTheory.intervalIntegral_tendsto_integral htop_int Filter.tendsto_neg_atTop_atBot
          Filter.tendsto_id)
    have hzero_tend : Filter.Tendsto (fun R : ℝ =>
        (∫ x in (-R)..R, f (x : ℂ)) - (∫ x in (-R)..R, f ((x : ℂ) - (c.im : ℂ) * Complex.I)))
        Filter.atTop (nhds 0) := by
      simp_rw [hrect]
      have h1 := (hside_tend 1 (Or.inl rfl)).const_mul Complex.I
      have h2 := (hside_tend (-1) (Or.inr rfl)).const_mul Complex.I
      have h1' : Filter.Tendsto (fun R : ℝ => Complex.I * ∫ y in (0 : ℝ)..(-c.im), f ((R : ℂ) + (y : ℂ) * Complex.I))
          Filter.atTop (nhds 0) := by simpa using h1
      have h2' : Filter.Tendsto (fun R : ℝ => Complex.I * ∫ y in (0 : ℝ)..(-c.im), f ((-R : ℂ) + (y : ℂ) * Complex.I))
          Filter.atTop (nhds 0) := by simpa using h2
      simpa using h2'.sub h1'
    have heq : (∫ x : ℝ, f (x : ℂ)) - ∫ x : ℝ, f ((x : ℂ) - (c.im : ℂ) * Complex.I) = 0 :=
      tendsto_nhds_unique hdiff_tend hzero_tend
    rw [← hbase]; exact (sub_eq_zero.mp heq).symm
  rw [hint_shift (b / (a : ℂ))]
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) ha.le, Real.rpow_neg (by positivity),
    Real.rpow_neg ha.le]
  have hpi : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have ha12 : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [hpi, ha12]

/-- Integrability of `z ↦ exp(-c ∑ z_i^2 + L * ‖z‖)` on `Fin k → ℝ` whenever `c > 0`. -/
lemma integrable_exp_neg_quad_add_lin {k : ℕ} {c L : ℝ} (hc : 0 < c) :
    Integrable (fun z : Fin k → ℝ =>
      Real.exp (-c * (∑ i : Fin k, (z i) ^ 2) + L * Real.sqrt (∑ i : Fin k, (z i) ^ 2))) volume := by
  -- Bound L * √S ≤ (c/2) S + L^2 / (2 c), so exponent ≤ -(c/2) S + L^2 / (2 c)
  have hdom : ∀ z : Fin k → ℝ,
      Real.exp (-c * (∑ i : Fin k, (z i) ^ 2) + L * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) ≤
        Real.exp (L ^ 2 / (2 * c)) * ∏ i : Fin k, Real.exp (-(c / 2) * (z i) ^ 2) := by
    intro z
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    set S := ∑ i : Fin k, (z i) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : 0 ≤ (Real.sqrt (c / 2) * Real.sqrt S - |L| / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
    have hsqrtc : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (half_pos hc)
    have hmul : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt (half_pos hc).le
    have hmulS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
    have hcross : |L| * Real.sqrt S ≤ (c / 2) * S + L ^ 2 / (2 * c) := by
      have h1 : (Real.sqrt (c / 2) * Real.sqrt S - |L| / (2 * Real.sqrt (c / 2))) ^ 2 =
          (c / 2) * S - |L| * Real.sqrt S + L ^ 2 / (2 * c) := by
        rw [sub_sq, mul_pow, div_pow, mul_pow, hmul, hmulS, sq_abs]
        have hsqrtc_ne : Real.sqrt (c / 2) ≠ 0 := hsqrtc.ne'
        have hc_ne : c ≠ 0 := hc.ne'
        field_simp [hsqrtc_ne, hc_ne]
      linarith
    have hL : L * Real.sqrt S ≤ |L| * Real.sqrt S :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg _)
    linarith
  have hprod_int : Integrable (fun z : Fin k → ℝ => ∏ i : Fin k, Real.exp (-(c / 2) * (z i) ^ 2)) volume :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (half_pos hc)
  refine Integrable.mono' (hprod_int.const_mul (Real.exp (L ^ 2 / (2 * c)))) ?_ ?_
  · exact (by fun_prop : Continuous (fun z : Fin k → ℝ =>
      Real.exp (-c * (∑ i : Fin k, (z i) ^ 2) + L * Real.sqrt (∑ i : Fin k, (z i) ^ 2)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hdom z

/-- Real-symmetric complex-tilt multivariate Gaussian MGF:
    for real symmetric `M` with `matOpNorm M < 1/4` and any `b : Fin k → ℂ`,
    `gaussExp k (fun z => exp(b ⬝ᵥ z - ½ zᵀ M z)) = det(I + M)^{-1/2} exp(½ bᵀ (I + M)⁻¹ b)`. -/
lemma gaussExp_quad_real {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hMsym : M.IsHermitian) (hM : matOpNorm M < 1 / 4) (b : Fin k → ℂ) :
    gaussExp k (fun z =>
      Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * (M i j : ℂ) * (z j : ℂ))) =
      detInvSqrtOneAdd (M.map Complex.ofReal) *
      Complex.exp ((1 / 2 : ℂ) *
        ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + M.map Complex.ofReal)⁻¹ i j) * b j) := by
  let U : Matrix (Fin k) (Fin k) ℝ := (hMsym.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let lam : Fin k → ℝ := hMsym.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hMsym.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hMsym.eigenvectorUnitary
  have hM_diag : M = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hMsym.spectral_theorem
  have hM1 : matOpNorm M < 1 := by linarith
  -- Eigenvalues satisfy |lam i| < 1/4, so 1 + lam i > 3/4 > 0!
  have hlam_lt : ∀ i : Fin k, |lam i| < 1 / 4 := by
    intro i
    have hv1 : ‖hMsym.eigenvectorBasis i‖ = 1 := hMsym.eigenvectorBasis.orthonormal.1 i
    have hact := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
      (hMsym.eigenvectorBasis i)
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (hMsym.eigenvectorBasis i) =
        lam i • hMsym.eigenvectorBasis i := by
      change WithLp.toLp 2 (M.mulVec (WithLp.ofLp (hMsym.eigenvectorBasis i))) = _
      rw [hMsym.mulVec_eigenvectorBasis i]; rfl
    rw [happly, norm_smul, Real.norm_eq_abs, hv1, mul_one, mul_one] at hact
    exact lt_of_le_of_lt hact hM
  have h1lam_pos : ∀ i : Fin k, 0 < 1 + lam i := fun i => by linarith [(abs_lt.mp (hlam_lt i)).1]
  -- Orthogonal linear equivalence e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) given by y ↦ U *ᵥ y!
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin U) (Matrix.mulVecLin Uᵀ)
      (by apply LinearMap.ext; intro v
          change U.mulVec (Uᵀ.mulVec v) = v
          rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec])
      (by apply LinearMap.ext; intro v
          change Uᵀ.mulVec (U.mulVec v) = v
          rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec])
  have he_det_abs : |LinearMap.det (e.symm : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| = 1 := by
    have hdet : LinearMap.det (e.symm : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = Uᵀ.det :=
      Matrix.det_mulVecLin Uᵀ
    rw [hdet, Matrix.det_transpose]
    have hsq : U.det ^ 2 = 1 := by
      calc U.det ^ 2 = U.det * Uᵀ.det := by rw [sq, Matrix.det_transpose]
        _ = (U * Uᵀ).det := (Matrix.det_mul U Uᵀ).symm
        _ = 1 := by rw [hU1, Matrix.det_one]
    have habs_sq : |U.det| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg U.det]
  have he_mp : MeasurePreserving e volume volume := by
    have he_meas : Measurable (⇑e) := e.toContinuousLinearEquiv.continuous.measurable
    refine ⟨he_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply he_meas hs]
    have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin k → ℝ))) e s
    rw [hpre, he_det_abs, ENNReal.ofReal_one, one_mul]
  -- Change variables z = e y = U *ᵥ y inside gaussExp!
  let F : (Fin k → ℝ) → ℂ := fun z =>
    Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
      (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * (M i j : ℂ) * (z j : ℂ)) *
    (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)
  have hint_change : ∫ z : Fin k → ℝ, F z = ∫ y : Fin k → ℝ, F (U.mulVec y) := by
    have h := he_mp.integral_comp e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding F
    simpa [e, Matrix.mulVecLin_apply] using h.symm
  -- Define rotated vector b' = Uᵀ *ᵥ b (over ℂ)!
  let b' : Fin k → ℂ := fun r => ∑ i : Fin k, (U i r : ℂ) * b i
  -- Algebraic identities under z = U *ᵥ y!
  have hnorm_y : ∀ y : Fin k → ℝ, ∑ i : Fin k, (U.mulVec y i) ^ 2 = ∑ r : Fin k, (y r) ^ 2 := by
    intro y
    have h1 : dotProduct (U.mulVec y) (U.mulVec y) = dotProduct y y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU2,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1
  have hquad_y : ∀ y : Fin k → ℝ,
      (∑ i : Fin k, ∑ j : Fin k, (U.mulVec y i : ℂ) * (M i j : ℂ) * (U.mulVec y j : ℂ)) =
        ∑ r : Fin k, (lam r : ℂ) * (y r : ℂ) ^ 2 := by
    intro y
    have hreal : (∑ i : Fin k, ∑ j : Fin k, U.mulVec y i * M i j * U.mulVec y j) =
        ∑ r : Fin k, lam r * (y r) ^ 2 := by
      have h1 : dotProduct (U.mulVec y) (M.mulVec (U.mulVec y)) =
          dotProduct y ((Matrix.diagonal lam).mulVec y) := by
        have hMU : M * U = U * Matrix.diagonal lam := by
          rw [hM_diag, Matrix.mul_assoc, hU2, Matrix.mul_one]
        rw [Matrix.mulVec_mulVec, hMU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      have h2 : dotProduct (U.mulVec y) (M.mulVec (U.mulVec y)) =
          ∑ i : Fin k, ∑ j : Fin k, U.mulVec y i * M i j * U.mulVec y j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h3 : dotProduct y ((Matrix.diagonal lam).mulVec y) = ∑ r : Fin k, lam r * (y r) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith
    have hcast := congrArg Complex.ofReal hreal
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using hcast
  have hlin_y : ∀ y : Fin k → ℝ,
      ∑ i : Fin k, b i * (U.mulVec y i : ℂ) = ∑ r : Fin k, b' r * (y r : ℂ) := by
    intro y
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      b', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  -- Factor F (U *ᵥ y) = ∏ r, exp(b' r * y r - (1 + lam r) * (y r)^2 / 2)!
  have hF_prod : ∀ y : Fin k → ℝ,
      F (U.mulVec y) = ∏ r : Fin k,
        Complex.exp (b' r * (y r : ℂ) - ((1 + lam r : ℝ) : ℂ) * (y r : ℂ) ^ 2 / 2) := by
    intro y
    dsimp [F]
    rw [hlin_y, hquad_y, hnorm_y, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [Finset.sum_sub_distrib, Finset.mul_sum, neg_div, Finset.sum_div,
      sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  unfold gaussExp
  change (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (∫ z : Fin k → ℝ, F z) = _
  rw [hint_change]
  simp_rw [hF_prod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (r : Fin k) (x : ℝ) => Complex.exp (b' r * (x : ℂ) - ((1 + lam r : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2))]
  -- Distribute (2π)^{-k/2} = ∏_{r : Fin k} (2π)^{-1/2} across the product!
  have hpi_prod : (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) =
      ∏ _r : Fin k, (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hpi_prod, ← Finset.prod_mul_distrib]
  have hcoord : ∀ r : Fin k,
      (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (∫ x : ℝ, Complex.exp (b' r * (x : ℂ) - ((1 + lam r : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2)) =
      (((1 + lam r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (b' r ^ 2 / (2 * ((1 + lam r : ℝ) : ℂ))) := fun r =>
    gaussExp_one_quad (h1lam_pos r) (b' r)
  simp_rw [hcoord, Finset.prod_mul_distrib, ← Complex.exp_sum]
  rw [detInvSqrtOneAdd_of_real_symm M hMsym hM1]
  congr 1
  -- Show ∑ r, b' r ^ 2 / (2 (1 + lam r)) = ½ * ∑ i j, b i * ((1 + M.map ofReal)⁻¹ i j) * b j!
  have hinv_diag : (1 + M.map Complex.ofReal)⁻¹ =
      U.map Complex.ofReal *
        Matrix.diagonal (fun r : Fin k => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
      Uᵀ.map Complex.ofReal := by
    have hmap_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℝ,
        (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y => by
      ext a c; simp [Matrix.mul_apply]
    have hUc1 : U.map Complex.ofReal * Uᵀ.map Complex.ofReal = 1 := by
      rw [← hmap_mul, hU1]; ext a c; simp [Matrix.one_apply, apply_ite Complex.ofReal]
    have hUc2 : Uᵀ.map Complex.ofReal * U.map Complex.ofReal = 1 := by
      rw [← hmap_mul, hU2]; ext a c; simp [Matrix.one_apply, apply_ite Complex.ofReal]
    have hMc : 1 + M.map Complex.ofReal =
        U.map Complex.ofReal * Matrix.diagonal (fun r : Fin k => ((1 + lam r : ℝ) : ℂ)) *
        Uᵀ.map Complex.ofReal := by
      rw [hM_diag, hmap_mul, hmap_mul]
      have h1U : (1 : Matrix (Fin k) (Fin k) ℂ) =
          U.map Complex.ofReal * Matrix.diagonal (fun _ : Fin k => (1 : ℂ)) *
          Uᵀ.map Complex.ofReal := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUc1]
      conv_lhs => rw [h1U]
      rw [← add_mul, ← mul_add]
      congr 2; ext a c
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.map_apply]
      split_ifs <;> push_cast <;> ring
    have hmul_id : (1 + M.map Complex.ofReal) *
        (U.map Complex.ofReal * Matrix.diagonal (fun r : Fin k => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
          Uᵀ.map Complex.ofReal) = 1 := by
      rw [hMc]
      have hassoc : (U.map Complex.ofReal * Matrix.diagonal (fun r => ((1 + lam r : ℝ) : ℂ)) *
          Uᵀ.map Complex.ofReal) *
          (U.map Complex.ofReal * Matrix.diagonal (fun r => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
          Uᵀ.map Complex.ofReal) =
          U.map Complex.ofReal * (Matrix.diagonal (fun r => ((1 + lam r : ℝ) : ℂ)) *
            (Uᵀ.map Complex.ofReal * U.map Complex.ofReal) *
            Matrix.diagonal (fun r => (((1 + lam r : ℝ) : ℂ)⁻¹))) * Uᵀ.map Complex.ofReal := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hUc2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have hdiag1 : Matrix.diagonal (fun r : Fin k =>
          ((1 + lam r : ℝ) : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹)) = 1 := by
        ext a c; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (h1lam_pos a).ne')
        · rfl
      rw [hdiag1, Matrix.mul_one, hUc1]
    have hdet : IsUnit (1 + M.map Complex.ofReal).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_add_of_cMatOpNorm_lt_one _ (by rwa [cMatOpNorm_ofReal]))
    calc
      (1 + M.map Complex.ofReal)⁻¹
          = (1 + M.map Complex.ofReal)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 + M.map Complex.ofReal)⁻¹ * ((1 + M.map Complex.ofReal) *
            (U.map Complex.ofReal * Matrix.diagonal (fun r : Fin k => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
              Uᵀ.map Complex.ofReal)) := by rw [hmul_id]
      _ = ((1 + M.map Complex.ofReal)⁻¹ * (1 + M.map Complex.ofReal)) * _ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  congr 1
  rw [hinv_diag]
  have hquad_rhs : (∑ i : Fin k, ∑ j : Fin k, b i *
      ((U.map Complex.ofReal * Matrix.diagonal (fun r : Fin k => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
        Uᵀ.map Complex.ofReal) i j) * b j) =
      ∑ r : Fin k, b' r ^ 2 * (((1 + lam r : ℝ) : ℂ)⁻¹) := by
    have hent : ∀ i j : Fin k,
        (U.map Complex.ofReal * Matrix.diagonal (fun r : Fin k => (((1 + lam r : ℝ) : ℂ)⁻¹)) *
          Uᵀ.map Complex.ofReal) i j =
        ∑ r : Fin k, (U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ) := by
      intro i j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => by
        simp [Matrix.mul_diagonal, Matrix.map_apply, Matrix.transpose_apply]
    simp_rw [hent, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcomm2 : (∑ j : Fin k, ∑ i : Fin k, ∑ r : Fin k,
        b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j) =
        ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
          b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j := by
      calc ∑ j : Fin k, ∑ i : Fin k, ∑ r : Fin k,
              b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j
          = ∑ j : Fin k, ∑ r : Fin k, ∑ i : Fin k,
              b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin k, ∑ j : Fin k, ∑ i : Fin k,
              b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j := Finset.sum_comm
        _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
              b i * ((U i r : ℂ) * (((1 + lam r : ℝ) : ℂ)⁻¹) * (U j r : ℂ)) * b j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm2]
    -- Wait: let's swap cleanly using sum_comm twice
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [b']
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Elementary Multivariate Polynomial Identity Theorem**:
    If `P : MvPolynomial (Fin d) ℂ` vanishes at every real point `x : Fin d → ℝ` in the open
    box `∀ i, |x i| < r` (`r > 0`), then `P = 0`. -/
lemma mvPoly_eq_zero_of_real_ball : ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℂ) {r : ℝ} (_hr : 0 < r),
    (∀ x : Fin d → ℝ, (∀ i, |x i| < r) → MvPolynomial.eval (fun i => (x i : ℂ)) P = 0) →
    P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P r _ hvan
    have h0 := hvan Fin.elim0 (fun i => Fin.elim0 i)
    have hC : P = MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0) P) :=
      ((MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm_apply_apply P).symm
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]
  | succ d ih =>
    intro P r hr hvan
    -- Apply finSuccEquiv ℂ d : MvPolynomial (Fin (d + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin d) ℂ)
    set Q : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d P
    suffices hQ : Q = 0 by
      have := congrArg (MvPolynomial.finSuccEquiv ℂ d).symm hQ
      simpa [Q] using this
    rw [AddMonoidAlgebra.ext_iff]
    refine Finsupp.ext fun n => ?_
    change Q.coeff n = 0
    -- Show coeff n Q : MvPolynomial (Fin d) ℂ vanishes on the real r-ball!
    refine ih (Q.coeff n) (r := r) hr fun y hy => ?_
    -- Evaluate Q at y to get a univariate polynomial q_y : Polynomial ℂ
    let q : Polynomial ℂ := Q.map (MvPolynomial.eval (fun j => (y j : ℂ)))
    have hq_eval : ∀ t : ℝ, |t| < r → q.eval (t : ℂ) = 0 := by
      intro t ht
      have h1 : q.eval (t : ℂ) =
          MvPolynomial.eval (Fin.cons (t : ℂ) (fun j => (y j : ℂ))) P := by
        have hhom : (Polynomial.aeval (t : ℂ)).comp
            ((Polynomial.mapAlgHom (MvPolynomial.aeval (fun j => (y j : ℂ)))).comp
              (MvPolynomial.finSuccEquiv ℂ d).toAlgHom) =
            MvPolynomial.aeval (Fin.cons (t : ℂ) (fun j => (y j : ℂ))) := by
          refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ ?_ i
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
        have h2 := congrArg (fun g => g P) hhom
        change (Polynomial.aeval (t : ℂ)) ((Polynomial.mapAlgHom (MvPolynomial.aeval (fun j => (y j : ℂ)))) Q) =
            MvPolynomial.eval (Fin.cons (t : ℂ) (fun j => (y j : ℂ))) P
        exact h2
      rw [h1]
      have hcons : Fin.cons (t : ℂ) (fun j => (y j : ℂ)) =
          fun i : Fin (d + 1) => ((Fin.cons (α := fun _ => ℝ) t y i : ℝ) : ℂ) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons]
      refine hvan (Fin.cons t y) fun i => Fin.cases ?_ ?_ i
      · simpa using ht
      · intro j; simpa using hy j
    -- Since q vanishes at t_m = r / (m + 2) for all m : ℕ, q has infinitely many roots, so q = 0!
    have hq0 : q = 0 := by
      by_contra hne
      let seq : ℕ → ℂ := fun m => ((r / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)
      have hseq_inj : Function.Injective seq := by
        intro m₁ m₂ h
        have h' : r / ((m₁ + 2 : ℕ) : ℝ) = r / ((m₂ + 2 : ℕ) : ℝ) := Complex.ofReal_injective h
        have hpos1 : (0 : ℝ) < ((m₁ + 2 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m₂ + 2 : ℕ) : ℝ) := by positivity
        have hmul : r * ((m₂ + 2 : ℕ) : ℝ) = r * ((m₁ + 2 : ℕ) : ℝ) := by
          have := (div_eq_div_iff hpos1.ne' hpos2.ne').mp h'; linarith
        have hcast : ((m₁ + 2 : ℕ) : ℝ) = ((m₂ + 2 : ℕ) : ℝ) :=
          (mul_left_cancel₀ hr.ne' hmul).symm
        have hnat : m₁ + 2 = m₂ + 2 := by exact_mod_cast hcast
        omega
      have hroots : ∀ m : ℕ, seq m ∈ q.roots := fun m => by
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
        refine hq_eval (r / ((m + 2 : ℕ) : ℝ)) ?_
        rw [abs_of_pos (by positivity)]
        rw [div_lt_iff₀ (by positivity)]
        have hge : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
        nlinarith
      -- Contradiction: image of range (q.roots.card + 1) under seq has cardinality > q.roots.card!
      let S : Finset ℂ := (Finset.range (q.roots.card + 1)).image seq
      have hScard : S.card = q.roots.card + 1 := by
        rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range]
      have hsub : S ⊆ q.roots.toFinset := fun z hz => by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        exact Multiset.mem_toFinset.mpr (hroots m)
      have hle : S.card ≤ q.roots.card :=
        (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le q.roots)
      omega
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff n) hq0
    simpa [q] using hcoeff

/-- Uniqueness of convergent power series coefficients on `(-1, 1)`:
    if `∑' m, (t : ℂ)^m * a m = ∑' m, (t : ℂ)^m * b m` for all `t ∈ (0, δ)` (`δ > 0`) with
    geometric bounds `‖a m‖, ‖b m‖ ≤ C * R^m`, then `a m = b m` for every `m`. -/
lemma power_series_coeff_eq {a b : ℕ → ℂ} {C R δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hδR : δ * R < 1)
    (ha : ∀ m, ‖a m‖ ≤ C * R ^ m) (hb : ∀ m, ‖b m‖ ≤ C * R ^ m)
    (heq : ∀ t : ℝ, 0 < t → t < δ →
      ∑' m : ℕ, (t : ℂ) ^ m * a m = ∑' m : ℕ, (t : ℂ) ^ m * b m) :
    ∀ m : ℕ, a m = b m := by
  -- Set c m = a m - b m; induct on m using ∑' m, t^m c m = 0!
  let c : ℕ → ℂ := fun m => a m - b m
  have hc_bound : ∀ m, ‖c m‖ ≤ (2 * C) * R ^ m := fun m => by
    calc
      ‖a m - b m‖ ≤ ‖a m‖ + ‖b m‖ := norm_sub_le _ _
      _ ≤ C * R ^ m + C * R ^ m := add_le_add (ha m) (hb m)
      _ = (2 * C) * R ^ m := by ring
  have hsumm : ∀ t : ℝ, 0 < t → t < δ →
      (Summable fun m : ℕ => (t : ℂ) ^ m * a m) ∧
      (Summable fun m : ℕ => (t : ℂ) ^ m * b m) ∧
      (Summable fun m : ℕ => (t : ℂ) ^ m * c m) := by
    intro t ht0 htδ
    have htR : t * R < 1 := by
      have : t * R ≤ δ * R := mul_le_mul_of_nonneg_right htδ.le hR
      linarith
    have hgeom : Summable (fun m : ℕ => C * (t * R) ^ m) :=
      (summable_geometric_of_lt_one (mul_nonneg ht0.le hR) htR).mul_left C
    have hgeom2 : Summable (fun m : ℕ => (2 * C) * (t * R) ^ m) :=
      (summable_geometric_of_lt_one (mul_nonneg ht0.le hR) htR).mul_left (2 * C)
    refine ⟨Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom),
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom),
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom2)⟩
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
      calc t ^ m * ‖a m‖ ≤ t ^ m * (C * R ^ m) := mul_le_mul_of_nonneg_left (ha m) (by positivity)
        _ = C * (t ^ m * R ^ m) := by ring
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
      calc t ^ m * ‖b m‖ ≤ t ^ m * (C * R ^ m) := mul_le_mul_of_nonneg_left (hb m) (by positivity)
        _ = C * (t ^ m * R ^ m) := by ring
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
      calc t ^ m * ‖c m‖ ≤ t ^ m * ((2 * C) * R ^ m) := mul_le_mul_of_nonneg_left (hc_bound m) (by positivity)
        _ = (2 * C) * (t ^ m * R ^ m) := by ring
  have hc_sum0 : ∀ t : ℝ, 0 < t → t < δ → ∑' m : ℕ, (t : ℂ) ^ m * c m = 0 := by
    intro t ht0 htδ
    obtain ⟨hsa, hsb, _⟩ := hsumm t ht0 htδ
    have hsub : (fun m : ℕ => (t : ℂ) ^ m * c m) =
        fun m => (t : ℂ) ^ m * a m - (t : ℂ) ^ m * b m := funext fun m => by dsimp [c]; ring
    rw [hsub, hsa.tsum_sub hsb, heq t ht0 htδ, sub_self]
  suffices hc0 : ∀ m : ℕ, c m = 0 by intro m; exact sub_eq_zero.mp (hc0 m)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    -- Split off the first m terms (all 0 by ih), divide by t^m, and bound the tail as t → 0⁺!
    have htail_eq : ∀ t : ℝ, 0 < t → t < δ →
        c m = -(∑' j : ℕ, (t : ℂ) ^ (j + 1) * c (m + 1 + j)) := by
      intro t ht0 htδ
      obtain ⟨_, _, hsc⟩ := hsumm t ht0 htδ
      have hsplit := hsc.sum_add_tsum_nat_add (m + 1)
      rw [hc_sum0 t ht0 htδ] at hsplit
      have hhead : ∑ i ∈ Finset.range (m + 1), (t : ℂ) ^ i * c i = (t : ℂ) ^ m * c m := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ i ∈ Finset.range m, (t : ℂ) ^ i * c i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), mul_zero]
        rw [hprev, zero_add]
      rw [hhead] at hsplit
      have hfac : ∑' j : ℕ, (t : ℂ) ^ (j + (m + 1)) * c (j + (m + 1)) =
          (t : ℂ) ^ m * ∑' j : ℕ, (t : ℂ) ^ (j + 1) * c (m + 1 + j) := by
        rw [← tsum_mul_left]
        congr 1; funext j
        have heq2 : j + (m + 1) = m + 1 + j := by omega
        rw [heq2, show m + 1 + j = m + (j + 1) by omega, pow_add, mul_assoc]
      rw [hfac] at hsplit
      have htm_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht0.ne')
      have hzero : (t : ℂ) ^ m * (c m + ∑' j : ℕ, (t : ℂ) ^ (j + 1) * c (m + 1 + j)) = 0 := by
        rw [mul_add]; exact hsplit
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left htm_ne)
    -- Bound ‖c m‖ ≤ t * K for all 0 < t < δ / 2!
    let δ' := δ / 2
    have hδ'0 : 0 < δ' := half_pos hδ
    have hδ'R : δ' * R < 1 := by
      have : δ' * R ≤ δ * R := mul_le_mul_of_nonneg_right (by dsimp [δ']; linarith) hR
      linarith
    have hbound_t : ∀ t : ℝ, 0 < t → t < δ' →
        ‖c m‖ ≤ t * ((2 * C) * R ^ (m + 1) / (1 - δ' * R)) := by
      intro t ht0 htδ'
      have htδ : t < δ := by dsimp [δ'] at htδ'; linarith
      rw [htail_eq t ht0 htδ, norm_neg]
      have hgeom : Summable (fun j : ℕ => (t * ((2 * C) * R ^ (m + 1))) * (δ' * R) ^ j) :=
        (summable_geometric_of_lt_one (mul_nonneg hδ'0.le hR) hδ'R).mul_left _
      have hterm : ∀ j : ℕ, ‖(t : ℂ) ^ (j + 1) * c (m + 1 + j)‖ ≤
          (t * ((2 * C) * R ^ (m + 1))) * (δ' * R) ^ j := by
        intro j
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        calc
          t ^ (j + 1) * ‖c (m + 1 + j)‖
              ≤ t ^ (j + 1) * ((2 * C) * R ^ (m + 1 + j)) :=
                mul_le_mul_of_nonneg_left (hc_bound (m + 1 + j)) (by positivity)
          _ = t * ((2 * C) * R ^ (m + 1)) * (t * R) ^ j := by
                rw [pow_succ', pow_add, mul_pow]; ring
          _ ≤ t * ((2 * C) * R ^ (m + 1)) * (δ' * R) ^ j :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (mul_nonneg ht0.le hR)
                    (mul_le_mul_of_nonneg_right htδ'.le hR) j)
                  (by positivity)
      have hs_norm : Summable (fun j : ℕ => ‖(t : ℂ) ^ (j + 1) * c (m + 1 + j)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
      calc
        ‖∑' j : ℕ, (t : ℂ) ^ (j + 1) * c (m + 1 + j)‖
            ≤ ∑' j : ℕ, ‖(t : ℂ) ^ (j + 1) * c (m + 1 + j)‖ := norm_tsum_le_tsum_norm hs_norm
        _ ≤ ∑' j : ℕ, (t * ((2 * C) * R ^ (m + 1))) * (δ' * R) ^ j :=
            hs_norm.tsum_le_tsum hterm hgeom
        _ = (t * ((2 * C) * R ^ (m + 1))) * (1 - δ' * R)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hδ'0.le hR) hδ'R]
        _ = t * ((2 * C) * R ^ (m + 1) / (1 - δ' * R)) := by rw [div_eq_mul_inv]; ring
    by_contra hne
    have hpos : 0 < ‖c m‖ := norm_pos_iff.mpr hne
    let K := (2 * C) * R ^ (m + 1) / (1 - δ' * R) + 1
    have hKpos : 0 < K := by
      dsimp [K]; have : 0 ≤ (2 * C) * R ^ (m + 1) / (1 - δ' * R) :=
        div_nonneg (by positivity) (by linarith)
      linarith
    let t := min (δ' / 2) (‖c m‖ / (2 * K))
    have ht0 : 0 < t := lt_min (half_pos hδ'0) (by positivity)
    have htδ' : t < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'0)
    have hle1 := hbound_t t ht0 htδ'
    have hle2 : t ≤ ‖c m‖ / (2 * K) := min_le_right _ _
    have hle3 : t * ((2 * C) * R ^ (m + 1) / (1 - δ' * R)) ≤ t * K :=
      mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) ht0.le
    have hle4 : t * K ≤ ‖c m‖ / 2 := by
      have h1 : t * (2 * K) ≤ ‖c m‖ := (le_div_iff₀ (by positivity)).mp hle2
      linarith
    linarith

/-- Helper: every entry of `S^r` is the evaluation of a `MvPolynomial (Fin k × Fin k) ℂ` of
    matrix entries. -/
private lemma exists_mvPoly_matrix_pow_entry {k : ℕ} (r : ℕ) (i j : Fin k) :
    ∃ P : MvPolynomial (Fin k × Fin k) ℂ,
      ∀ S : Matrix (Fin k) (Fin k) ℂ,
        MvPolynomial.eval (fun p : Fin k × Fin k => S p.1 p.2) P = (S ^ r) i j := by
  induction r generalizing i j with
  | zero =>
    refine ⟨if i = j then 1 else 0, fun S => ?_⟩
    by_cases h : i = j <;> simp [h]
  | succ r ih =>
    choose P hP using ih
    refine ⟨∑ l : Fin k, P i l * MvPolynomial.X (l, j), fun S => ?_⟩
    simp only [map_sum, map_mul, hP, MvPolynomial.eval_X, pow_succ, Matrix.mul_apply]

/-- Helper: homogeneous degree-`m` Taylor coefficient of `exp(∑_{r ≥ 1} t^r e_r)` is a polynomial
    in `(e_1, ..., e_m)`! Specifically, given `e : ℕ → (Matrix → ℂ)` where each `e r` is a
    polynomial in the entries of `S`, the `m`-th coefficient `R_m(S)` of
    `exp(e 0 S + ∑_{r ≥ 1} t^r e r S)` is a polynomial in the entries of `S` (times `exp(e 0 S)`). -/
private noncomputable def expSeriesCoeff (e : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 =>
    (((m + 1 : ℕ) : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)

/-- `expSeriesCoeff` is the exact power series of `exp(∑'_{r ≥ 1} t^r e_r)` for small `t`! -/
private lemma hasSum_expSeriesCoeff {e : ℕ → ℂ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (he : ∀ r ≥ 1, ‖e r‖ ≤ B * ρ ^ r) :
    (∀ m : ℕ, ‖expSeriesCoeff e m‖ ≤ ((1 + B) * ρ) ^ m) ∧
    (∀ t : ℂ, ‖t‖ < (2 * (1 + B) * ρ + 1)⁻¹ →
      HasSum (fun m : ℕ => t ^ m * expSeriesCoeff e m)
        (Complex.exp (∑' r : ℕ, t ^ (r + 1) * e (r + 1)))) := by
  -- Step 1: Bound ‖expSeriesCoeff e m‖ ≤ ((1 + B) * ρ)^m by strong induction!
  have hnorm : ∀ m : ℕ, ‖expSeriesCoeff e m‖ ≤ ((1 + B) * ρ) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp [expSeriesCoeff]
      | succ m =>
        rw [expSeriesCoeff, norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ j ∈ Finset.range (m + 1),
            (((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)‖ ≤
            ((m + 1 : ℕ) : ℝ) * ((1 + B) * ρ) ^ (m + 1) := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ j ∈ Finset.range (m + 1),
              ‖(((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)‖ ≤
              ((m + 1 : ℕ) : ℝ) * B * (1 + B) ^ (m - j) * ρ ^ (m + 1) := by
            intro j hj
            have hjm : j < m + 1 := Finset.mem_range.mp hj
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 ≤ m + 1 by omega)
            have h2 := he (j + 1) (Nat.succ_pos j)
            have h3 := ih (m - j) (by omega)
            have hexp : ρ ^ (j + 1) * ρ ^ (m - j) = ρ ^ (m + 1) := by
              rw [← pow_add]; congr 1; omega
            calc
              ((j + 1 : ℕ) : ℝ) * ‖e (j + 1)‖ * ‖expSeriesCoeff e (m - j)‖
                  ≤ ((m + 1 : ℕ) : ℝ) * (B * ρ ^ (j + 1)) * (((1 + B) * ρ) ^ (m - j)) := by
                    have ha := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                    exact mul_le_mul ha h3 (norm_nonneg _) (by positivity)
              _ = ((m + 1 : ℕ) : ℝ) * B * (1 + B) ^ (m - j) * (ρ ^ (j + 1) * ρ ^ (m - j)) := by
                    rw [mul_pow]; ring
              _ = ((m + 1 : ℕ) : ℝ) * B * (1 + B) ^ (m - j) * ρ ^ (m + 1) := by rw [hexp]
          calc
            ∑ j ∈ Finset.range (m + 1), ‖(((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)‖
                ≤ ∑ j ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * B * (1 + B) ^ (m - j) * ρ ^ (m + 1) :=
                  Finset.sum_le_sum hterm
            _ = ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) * (B * ∑ j ∈ Finset.range (m + 1), (1 + B) ^ (m - j)) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) * (1 + B) ^ (m + 1) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  -- B * ∑_{k=0}^m (1 + B)^k = (1 + B)^{m+1} - 1 ≤ (1 + B)^{m+1}!
                  have hrev : ∑ j ∈ Finset.range (m + 1), (1 + B) ^ (m - j) =
                      ∑ k ∈ Finset.range (m + 1), (1 + B) ^ k := by
                    refine Finset.sum_nbij (fun j => m - j)
                      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
                      (fun j₁ hj₁ j₂ hj₂ h => by
                        dsimp only at h
                        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
                      (fun k hk => ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
                        by dsimp only; have := Finset.mem_range.mp hk; omega⟩)
                      (fun _ _ => rfl)
                  rw [hrev]
                  have htel : B * ∑ k ∈ Finset.range (m + 1), (1 + B) ^ k = (1 + B) ^ (m + 1) - 1 := by
                    have hgeom : ∀ N : ℕ, B * ∑ k ∈ Finset.range N, (1 + B) ^ k = (1 + B) ^ N - 1 := by
                      intro N; induction N with
                      | zero => simp
                      | succ N ihN => rw [Finset.sum_range_succ, mul_add, ihN, pow_succ]; ring
                    exact hgeom (m + 1)
                  rw [htel]; linarith
            _ = ((m + 1 : ℕ) : ℝ) * ((1 + B) * ρ) ^ (m + 1) := by rw [mul_pow]; ring
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        calc
          (((m + 1 : ℕ) : ℝ)⁻¹) *
              ‖∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)‖
              ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * ((1 + B) * ρ) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((1 + B) * ρ) ^ (m + 1) := inv_mul_cancel_left₀ hpos.ne' _
  refine ⟨hnorm, fun t ht => ?_⟩
  -- Step 2: Define F(z) = ∑' m, z^m * expSeriesCoeff e m and G(z) = exp(-∑' r, z^{r+1} e_{r+1})!
  -- Show (F * G)' = 0 on ball 0 R₀ via ODE F'(z) = (∑' r, (r+1) z^r e_{r+1}) F(z), hence F(t) = exp(...)!
  let R₀ : ℝ := (2 * (1 + B) * ρ + 1)⁻¹
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hR₀_le : R₀ * ((1 + B) * ρ) < 1 / 2 := by
    dsimp [R₀]
    rw [inv_mul_lt_iff₀ (by positivity)]
    have : 0 < (1 + B) * ρ := by positivity
    linarith
  have hR₀_ρ : R₀ * ρ < 1 / 2 := by
    have : ρ ≤ (1 + B) * ρ := by nlinarith
    have : R₀ * ρ ≤ R₀ * ((1 + B) * ρ) := mul_le_mul_of_nonneg_left this hR₀_pos.le
    linarith
  let F : ℂ → ℂ := fun z => ∑' m : ℕ, z ^ m * expSeriesCoeff e m
  let E : ℂ → ℂ := fun z => ∑' r : ℕ, z ^ (r + 1) * e (r + 1)
  let E' : ℂ → ℂ := fun z => ∑' r : ℕ, ((r + 1 : ℕ) : ℂ) * z ^ r * e (r + 1)
  have hF_summ : ∀ z : ℂ, ‖z‖ < R₀ → Summable (fun m : ℕ => z ^ m * expSeriesCoeff e m) := by
    intro z hz
    have hq : ‖z‖ * ((1 + B) * ρ) < 1 := by
      have : ‖z‖ * ((1 + B) * ρ) ≤ R₀ * ((1 + B) * ρ) :=
        mul_le_mul_of_nonneg_right hz.le (by positivity)
      linarith
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_geometric_of_lt_one (by positivity) hq))
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (hnorm m) (by positivity)
  -- For every z in ball 0 R₀, HasDerivAt F (E' z * F z) z and HasDerivAt E (E' z) z!
  -- Hence HasDerivAt (fun z => F z * Complex.exp (-E z)) 0 z on ball 0 R₀ (convex)!
  have hE_deriv : ∀ z : ℂ, ‖z‖ < R₀ → HasDerivAt E (E' z) z := by
    intro z hz
    -- Uniform Weierstrass M-test on closedBall 0 r₁ with ‖z‖ < r₁ < R₀
    let r₁ := (‖z‖ + R₀) / 2
    have hzr₁ : ‖z‖ < r₁ := by dsimp [r₁]; linarith
    have hr₁R₀ : r₁ < R₀ := by dsimp [r₁]; linarith
    have hr₁_nn : 0 ≤ r₁ := le_trans (norm_nonneg z) hzr₁.le
    have hr₁ρ : r₁ * ρ < 1 / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr₁R₀.le hρ.le) hR₀_ρ
    let u : ℕ → ℝ := fun r => ((r + 1 : ℕ) : ℝ) * (B * ρ) * (r₁ * ρ) ^ r
    have hu_summ : Summable u := by
      have hgeom : Summable (fun r : ℕ => (B * ρ) * ((2 * (r₁ * ρ)) ^ r)) :=
        (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => by dsimp [u]; positivity) (fun r => ?_) hgeom
      dsimp [u]
      have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
        have hnat : r + 1 ≤ 2 ^ r := by
          induction r with
          | zero => norm_num
          | succ r ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
        exact_mod_cast hnat
      have hmul_eq : ((r + 1 : ℕ) : ℝ) * (B * ρ) * (r₁ * ρ) ^ r =
          (B * ρ) * (((r + 1 : ℕ) : ℝ) * (r₁ * ρ) ^ r) := by ring
      rw [hmul_eq, mul_pow (2 : ℝ) (r₁ * ρ) r]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr2 (pow_nonneg (mul_nonneg hr₁_nn hρ.le) r)) (mul_nonneg hB hρ.le)
    have hball : Metric.ball (0 : ℂ) r₁ ∈ nhds z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hzr₁)
    have hderiv_term : ∀ (r : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r₁ →
        HasDerivAt (fun x : ℂ => x ^ (r + 1) * e (r + 1))
          (((r + 1 : ℕ) : ℂ) * w ^ r * e (r + 1)) w := fun r w _ => by
      have h1 := (hasDerivAt_pow (r + 1) w).mul_const (e (r + 1))
      simpa using h1
    have hbound_term : ∀ (r : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r₁ →
        ‖((r + 1 : ℕ) : ℂ) * w ^ r * e (r + 1)‖ ≤ u r := by
      intro r w hw
      have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      dsimp [u]
      have he1 := he (r + 1) (Nat.succ_pos r)
      calc
        ((r + 1 : ℕ) : ℝ) * ‖w‖ ^ r * ‖e (r + 1)‖
            ≤ ((r + 1 : ℕ) : ℝ) * r₁ ^ r * (B * ρ ^ (r + 1)) := by
              have ha : ((r + 1 : ℕ) : ℝ) * ‖w‖ ^ r ≤ ((r + 1 : ℕ) : ℝ) * r₁ ^ r :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le r) (Nat.cast_nonneg _)
              exact mul_le_mul ha he1 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₁_nn r))
        _ = ((r + 1 : ℕ) : ℝ) * (B * ρ) * (r₁ * ρ) ^ r := by rw [pow_succ', mul_pow]; ring
    have hs0 : Summable (fun r : ℕ => (0 : ℂ) ^ (r + 1) * e (r + 1)) := by
      simp [zero_pow (Nat.succ_ne_zero _), summable_zero]
    exact hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
      (convex_ball (0 : ℂ) r₁).isPreconnected hderiv_term hbound_term
      (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hzr₁)) hs0
      (by simpa [Metric.mem_ball, dist_zero_right] using hzr₁)
  have hF_deriv : ∀ z : ℂ, ‖z‖ < R₀ → HasDerivAt F (E' z * F z) z := by
    intro z hz
    let r₁ := (‖z‖ + R₀) / 2
    have hzr₁ : ‖z‖ < r₁ := by dsimp [r₁]; linarith
    have hr₁R₀ : r₁ < R₀ := by dsimp [r₁]; linarith
    have hr₁_nn : 0 ≤ r₁ := le_trans (norm_nonneg z) hzr₁.le
    have hr₁q : r₁ * ((1 + B) * ρ) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr₁R₀.le (by positivity)) hR₀_le
    let u : ℕ → ℝ := fun m => (m : ℝ) * ((1 + B) * ρ) * (r₁ * ((1 + B) * ρ)) ^ (m - 1)
    have hu_summ : Summable u := by
      have hgeom : Summable (fun m : ℕ => ((1 + B) * ρ) * (2 * (r₁ * ((1 + B) * ρ))) ^ (m - 1)) := by
        have h1 : Summable (fun k : ℕ => ((1 + B) * ρ) * (2 * (r₁ * ((1 + B) * ρ))) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
        rw [← summable_nat_add_iff 1]
        simpa using h1
      refine Summable.of_nonneg_of_le (fun _ => by dsimp [u]; positivity) (fun m => ?_) hgeom
      dsimp [u]
      cases m with
      | zero => simp; positivity
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
          have hnat : m + 1 ≤ 2 ^ m := by
            induction m with
            | zero => norm_num
            | succ m ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
          exact_mod_cast hnat
        have hmul_eq : ((m + 1 : ℕ) : ℝ) * ((1 + B) * ρ) * (r₁ * ((1 + B) * ρ)) ^ m =
            ((1 + B) * ρ) * (((m + 1 : ℕ) : ℝ) * (r₁ * ((1 + B) * ρ)) ^ m) := by ring
        rw [hmul_eq, mul_pow (2 : ℝ) (r₁ * ((1 + B) * ρ)) m]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm2 (pow_nonneg (by positivity) m)) (by positivity)
    have hderiv_term : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r₁ →
        HasDerivAt (fun x : ℂ => x ^ m * expSeriesCoeff e m)
          ((m : ℂ) * w ^ (m - 1) * expSeriesCoeff e m) w := fun m w _ => by
      have h1 := (hasDerivAt_pow m w).mul_const (expSeriesCoeff e m)
      simpa using h1
    have hbound_term : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r₁ →
        ‖(m : ℂ) * w ^ (m - 1) * expSeriesCoeff e m‖ ≤ u m := by
      intro m w hw
      have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      cases m with
      | zero => simp [u]
      | succ m =>
        simp only [Nat.add_sub_cancel, norm_mul, Complex.norm_natCast, norm_pow]
        dsimp [u]
        calc
          ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖expSeriesCoeff e (m + 1)‖
              ≤ ((m + 1 : ℕ) : ℝ) * r₁ ^ m * (((1 + B) * ρ) ^ (m + 1)) := by
                have ha : ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m ≤ ((m + 1 : ℕ) : ℝ) * r₁ ^ m :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le m) (Nat.cast_nonneg _)
                exact mul_le_mul ha (hnorm (m + 1)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₁_nn m))
          _ = ((m + 1 : ℕ) : ℝ) * ((1 + B) * ρ) * (r₁ * ((1 + B) * ρ)) ^ m := by
                rw [pow_succ', mul_pow r₁ ((1 + B) * ρ) m]; ring
    have hs0 : Summable (fun m : ℕ => (0 : ℂ) ^ m * expSeriesCoeff e m) := by
      have h0 : ∀ m ≥ 1, (0 : ℂ) ^ m * expSeriesCoeff e m = 0 := fun m hm => by
        rw [zero_pow (by omega), zero_mul]
      exact summable_of_ne_finset_zero (s := {0}) fun m hm => h0 m (by
        simp only [Finset.mem_singleton] at hm; omega)
    have hF' := hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
      (convex_ball (0 : ℂ) r₁).isPreconnected hderiv_term hbound_term
      (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hzr₁)) hs0
      (by simpa [Metric.mem_ball, dist_zero_right] using hzr₁)
    -- Show ∑' m, m * z^{m-1} * expSeriesCoeff e m = E' z * F z via Cauchy product!
    have hcauchy : (∑' m : ℕ, (m : ℂ) * z ^ (m - 1) * expSeriesCoeff e m) = E' z * F z := by
      have hshift : (∑' m : ℕ, (m : ℂ) * z ^ (m - 1) * expSeriesCoeff e m) =
          ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ m * expSeriesCoeff e (m + 1) := by
        have hsumm_d : Summable (fun m : ℕ => (m : ℂ) * z ^ (m - 1) * expSeriesCoeff e m) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun m => hbound_term m z (by simpa [Metric.mem_ball, dist_zero_right] using hzr₁)) hu_summ)
        have h := hsumm_d.tsum_eq_zero_add
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel] at h
        exact h
      rw [hshift]
      -- Each term (m+1) * z^m * expSeriesCoeff e (m+1) = ∑_{j=0}^m ((j+1) z^j e_{j+1}) * (z^{m-j} expSeriesCoeff e (m-j))!
      have hterm_eq : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ m * expSeriesCoeff e (m + 1) =
          ∑ p ∈ Finset.antidiagonal m,
            ((((p.1 + 1 : ℕ) : ℂ) * z ^ p.1 * e (p.1 + 1)) * (z ^ p.2 * expSeriesCoeff e p.2)) := by
        intro m
        rw [expSeriesCoeff]
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [show ((m + 1 : ℕ) : ℂ) * z ^ m * ((((m + 1 : ℕ) : ℂ)⁻¹) *
            ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j)) =
            z ^ m * ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℂ) * e (j + 1)) * expSeriesCoeff e (m - j) by
          field_simp [hm_ne]]
        rw [Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hzpow : z ^ m = z ^ j * z ^ (m - j) := by rw [← pow_add, add_tsub_cancel_of_le hjm]
        rw [hzpow]; ring
      simp_rw [hterm_eq]
      have hE'_norm : Summable (fun r : ℕ => ‖((r + 1 : ℕ) : ℂ) * z ^ r * e (r + 1)‖) := by
        have hr1 : ‖z‖ * ρ < 1 / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz.le hρ.le) hR₀_ρ
        have hgeom : Summable (fun r : ℕ => (B * ρ) * (2 * (‖z‖ * ρ)) ^ r) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hgeom
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
        have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
          have hnat : r + 1 ≤ 2 ^ r := by
            induction r with
            | zero => norm_num
            | succ r ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
          exact_mod_cast hnat
        calc
          ((r + 1 : ℕ) : ℝ) * ‖z‖ ^ r * ‖e (r + 1)‖
              ≤ (2 : ℝ) ^ r * ‖z‖ ^ r * (B * ρ ^ (r + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hr2 (by positivity))
                  (he (r + 1) (Nat.succ_pos r)) (norm_nonneg _) (by positivity)
          _ = (B * ρ) * (2 ^ r * (‖z‖ * ρ) ^ r) := by rw [pow_succ', mul_pow]; ring
      have hF_norm : Summable (fun m : ℕ => ‖z ^ m * expSeriesCoeff e m‖) := by
        have hq : ‖z‖ * ((1 + B) * ρ) < 1 := by
          have := mul_le_mul_of_nonneg_right hz.le (show 0 ≤ (1 + B) * ρ by positivity)
          linarith
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          (summable_geometric_of_lt_one (by positivity) hq)
        rw [norm_mul, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left (hnorm m) (by positivity)
      exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hE'_norm hF_norm).symm
    rwa [hcauchy] at hF'
  -- Now H(z) := F(z) * exp(-E(z)) has derivative 0 on convex ball 0 R₀, so H(t) = H(0) = 1!
  let H : ℂ → ℂ := fun z => F z * Complex.exp (-E z)
  have hH_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R₀, HasDerivAt H 0 z := by
    intro z hz
    have hz' : ‖z‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 := hF_deriv z hz'
    have h2 := (hE_deriv z hz').neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1; ring
  have hH_const : H t = H 0 :=
    (convex_ball (0 : ℂ) R₀).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hH_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [((hH_deriv z hz).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hz)]
        ext; simp)
      (by simpa [Metric.mem_ball, dist_zero_right] using ht)
      (Metric.mem_ball_self hR₀_pos)
  have hH0 : H 0 = 1 := by
    dsimp [H, F, E]
    have hF0 : (∑' m : ℕ, (0 : ℂ) ^ m * expSeriesCoeff e m) = 1 := by
      rw [tsum_eq_single 0]
      · simp [expSeriesCoeff]
      · intro m hm; rw [zero_pow hm, zero_mul]
    have hE0 : (∑' r : ℕ, (0 : ℂ) ^ (r + 1) * e (r + 1)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hF0, hE0, neg_zero, Complex.exp_zero, mul_one]
  have hFt : F t = Complex.exp (E t) := by
    have h1 : F t * Complex.exp (-E t) = 1 := hH_const.trans hH0
    calc
      F t = F t * (Complex.exp (-E t) * Complex.exp (E t)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (F t * Complex.exp (-E t)) * Complex.exp (E t) := (mul_assoc _ _ _).symm
      _ = Complex.exp (E t) := by rw [h1, one_mul]
  rw [← hFt]
  exact (hF_summ t ht).hasSum

set_option maxHeartbeats 800000 in
/-- **Complex-symmetric multivariate Gaussian MGF**:
    for EVERY complex symmetric matrix `S = Sᵀ ∈ ℂ^{k × k}` with `cMatOpNorm S < 1 / 4` and EVERY
    `b : Fin k → ℂ`,
    `gaussExp k (fun z => exp(b ⬝ᵥ z - ½ zᵀ S z)) = det(I + S)^{-1/2} exp(½ bᵀ (I + S)⁻¹ b)`. -/
theorem gaussExp_quad_complex {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) (hS : Sᵀ = S)
    (hSn : cMatOpNorm S < 1 / 4) (b : Fin k → ℂ) :
    gaussExp k (fun z =>
      Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * S i j * (z j : ℂ))) =
      detInvSqrtOneAdd S *
      Complex.exp ((1 / 2 : ℂ) *
        ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + S)⁻¹ i j) * b j) := by
  -- Define L_m(X) and R_m(X) for ANY matrix X ∈ ℂ^{k×k} as the degree-m Taylor coefficients in t of
  -- LHS(t X) and RHS(t X), prove L_m(X) = R_m(X) for all symmetric X via mvPoly_eq_zero_of_real_ball,
  -- and sum at t = 1!
  let Q : Matrix (Fin k) (Fin k) ℂ → (Fin k → ℝ) → ℂ := fun X z =>
    -(1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * X i j * (z j : ℂ)
  let L_coeff : ℕ → Matrix (Fin k) (Fin k) ℂ → ℂ := fun m X =>
    gaussExp k (fun z => ((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
      Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))
  let e_term : Matrix (Fin k) (Fin k) ℂ → ℕ → ℂ := fun X r =>
    if r = 0 then 0 else
      -(1 / 2 : ℂ) * (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) * Matrix.trace (X ^ r) +
      (1 / 2 : ℂ) * ((-1 : ℂ) ^ r) * ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ r) i j) * b j
  let R_coeff : ℕ → Matrix (Fin k) (Fin k) ℂ → ℂ := fun m X =>
    Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2) * expSeriesCoeff (e_term X) m
  -- Step 1: Bound Q X z: |Q X z| ≤ ½ ‖X‖ ∑ (z i)^2!
  have hQ_bound : ∀ (X : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℝ),
      ‖Q X z‖ ≤ (1 / 2 : ℝ) * cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2 := by
    intro X z
    dsimp [Q]
    rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hquad : ‖∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * X i j * (z j : ℂ)‖ ≤
        cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2 := by
      have hvec : (∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * X i j * (z j : ℂ)) =
          ∑ i : Fin k, (z i : ℂ) * (X.mulVec (fun j => (z j : ℂ)) i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvec]
      have hcs : ‖∑ i : Fin k, (z i : ℂ) * (X.mulVec (fun j => (z j : ℂ)) i)‖ ≤
          cVecNorm (fun i => (z i : ℂ)) * cVecNorm (X.mulVec (fun j => (z j : ℂ))) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin k => ‖(z i : ℂ)‖) (fun i : Fin k => ‖X.mulVec (fun j => (z j : ℂ)) i‖)
        simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
      have hznorm : cVecNorm (fun i => (z i : ℂ)) ^ 2 = ∑ i : Fin k, (z i) ^ 2 := by
        rw [cVecNorm_sq]; unfold cVecNormSq
        refine Finset.sum_congr rfl fun i _ => by simp
      calc
        ‖∑ i : Fin k, (z i : ℂ) * (X.mulVec (fun j => (z j : ℂ)) i)‖
            ≤ cVecNorm (fun i => (z i : ℂ)) * cVecNorm (X.mulVec (fun j => (z j : ℂ))) := hcs
        _ ≤ cVecNorm (fun i => (z i : ℂ)) * (cMatOpNorm X * cVecNorm (fun i => (z i : ℂ))) :=
            mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le X _) (cVecNorm_nonneg _)
        _ = cMatOpNorm X * cVecNorm (fun i => (z i : ℂ)) ^ 2 := by ring
        _ = cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2 := by rw [hznorm]
    calc
      (1 / 2 : ℝ) * ‖∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * X i j * (z j : ℂ)‖
          ≤ (1 / 2 : ℝ) * (cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (by norm_num)
      _ = (1 / 2 : ℝ) * cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2 := by ring
  -- Step 2: LHS series converges to LHS(t • X) for all t ∈ ℂ with ‖t‖ * ‖X‖ < 1/2!
  have hLHS_hasSum : ∀ (X : Matrix (Fin k) (Fin k) ℂ) (t : ℂ),
      ‖t‖ * cMatOpNorm X < 1 / 2 →
      HasSum (fun m : ℕ => t ^ m * L_coeff m X)
        (gaussExp k (fun z =>
          Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * ((t • X) i j) * (z j : ℂ)))) := by
    intro X t htX
    -- Dominated convergence on partial sums ∑_{m < N} (t Q X z)^m / m! * exp(bᵀ z - ½ ‖z‖^2)!
    let g_dom : (Fin k → ℝ) → ℝ := fun z =>
      Real.exp (-((1 / 2 - (1 / 2) * (‖t‖ * cMatOpNorm X))) * (∑ i : Fin k, (z i) ^ 2) +
        cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2))
    have hc_pos : 0 < 1 / 2 - (1 / 2) * (‖t‖ * cMatOpNorm X) := by linarith
    have hg_int : Integrable g_dom volume := integrable_exp_neg_quad_add_lin hc_pos
    have hbz_le : ∀ z : Fin k → ℝ, ‖∑ i : Fin k, b i * (z i : ℂ)‖ ≤
        cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2) := by
      intro z
      refine (norm_sum_le _ _).trans ?_
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(z i : ℂ)‖)
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, cVecNorm, cVecNormSq] using h1
    have hterm_dom : ∀ (N : ℕ) (z : Fin k → ℝ),
        ‖(∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤ g_dom z := by
      intro N z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hsum_le : ‖∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))‖ ≤
          Real.exp (‖t * Q X z‖) * ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ := by
        have hfac : (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) =
            (∑ m ∈ Finset.range N, (t * Q X z) ^ m / (m.factorial : ℂ)) *
              Complex.exp (∑ i : Fin k, b i * (z i : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [mul_pow, div_eq_mul_inv]; ring
        rw [hfac, norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        have h1 : ∑ m ∈ Finset.range N, ‖(t * Q X z) ^ m / (m.factorial : ℂ)‖ =
            ∑ m ∈ Finset.range N, ‖t * Q X z‖ ^ m / (m.factorial : ℝ) :=
          Finset.sum_congr rfl fun m _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
        rw [h1]
        exact Real.sum_le_exp_of_nonneg (norm_nonneg _) N
      have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
          Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
      have hexp_q : Real.exp ‖t * Q X z‖ ≤
          Real.exp ((1 / 2) * (‖t‖ * cMatOpNorm X) * ∑ i : Fin k, (z i) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [norm_mul]
        calc
          ‖t‖ * ‖Q X z‖ ≤ ‖t‖ * ((1 / 2 : ℝ) * cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2) :=
            mul_le_mul_of_nonneg_left (hQ_bound X z) (norm_nonneg t)
          _ = (1 / 2) * (‖t‖ * cMatOpNorm X) * ∑ i : Fin k, (z i) ^ 2 := by ring
      calc
        _ ≤ (Real.exp ((1 / 2) * (‖t‖ * cMatOpNorm X) * ∑ i : Fin k, (z i) ^ 2) *
            Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2))) *
            Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (hsum_le.trans (mul_le_mul hexp_q hexp_b (norm_nonneg _) (Real.exp_pos _).le))
            (Real.exp_pos _).le
        _ = g_dom z := by
          dsimp [g_dom]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpt : ∀ z : Fin k → ℝ,
        Filter.Tendsto (fun N : ℕ =>
          (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ))
          Filter.atTop
          (nhds (Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * ((t • X) i j) * (z j : ℂ)) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ))) := by
      intro z
      have hexp_eq : Complex.exp (t * Q X z) * Complex.exp (∑ i : Fin k, b i * (z i : ℂ)) =
          Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * ((t • X) i j) * (z j : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        dsimp [Q]; simp only [Finset.mul_sum]
        rw [sub_eq_add_neg, add_comm]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [← hexp_eq]
      have hser : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (t * Q X z) ^ m / (m.factorial : ℂ))
          Filter.atTop (nhds (Complex.exp (t * Q X z))) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
        exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) (t * Q X z)).of_norm.hasSum.tendsto_sum_nat
      have hrew : (fun N : ℕ =>
          (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) =
          fun N => (∑ m ∈ Finset.range N, (t * Q X z) ^ m / (m.factorial : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ) := by
        funext N; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_pow, div_eq_mul_inv]; ring
      rw [hrew]
      exact (hser.mul_const _).mul_const _
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable (fun z : Fin k → ℝ =>
        (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) volume := by
      intro N
      have hQ_cont : Continuous (Q X) := by
        dsimp [Q]; fun_prop
      have hcont : Continuous (fun z : Fin k → ℝ =>
          (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by fun_prop
      exact hcont.aestronglyMeasurable
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence g_dom hmeas hg_int
      (fun N => Filter.Eventually.of_forall (hterm_dom N)) (Filter.Eventually.of_forall hpt)
    -- Swap finite sum and integral using integrability of each term!
    have hterm_int : ∀ m : ℕ, Integrable (fun z : Fin k → ℝ =>
        (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
        (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) volume := by
      intro m
      have hcont : Continuous (fun z : Fin k → ℝ =>
          (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by
        dsimp [Q]; fun_prop
      -- Bound |Q X z|^m / m! ≤ (2 ‖X‖ / 1)^m * exp(¼ ∑ z_i^2) using x^m / m! ≤ exp(x)!
      let R' : ℝ := max (2 * cMatOpNorm X) 1
      have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hdom_m : ∀ z : Fin k → ℝ,
          ‖(((m.factorial : ℂ)⁻¹) * (Q X z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤
          R' ^ m * Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (z i) ^ 2) +
            cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
        intro z
        rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : ‖Q X z‖ ≤ (R' / 4) * ∑ i : Fin k, (z i) ^ 2 := by
          have : cMatOpNorm X ≤ R' / 2 := by dsimp [R']; linarith [le_max_left (2 * cMatOpNorm X) 1]
          exact (hQ_bound X z).trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have h2 : ((m.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ m ≤ R' ^ m * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) := by
          have hpow : ‖Q X z‖ ^ m ≤ R' ^ m * ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ m := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) m
          have hexp := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) m
          calc
            ((m.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ m
                ≤ ((m.factorial : ℝ)⁻¹) * (R' ^ m * ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ m) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = R' ^ m * (((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ m / (m.factorial : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
            _ ≤ R' ^ m * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
        have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
            Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
        calc
          ((m.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ m * ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ *
              Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2)
              ≤ (R' ^ m * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2 hexp_b (norm_nonneg _) (by positivity))
                  (Real.exp_pos _).le
          _ = R' ^ m * Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (z i) ^ 2) +
                cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
                rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      exact Integrable.mono' ((integrable_exp_neg_quad_add_lin (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (R' ^ m))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom_m)
    have hsum_int : ∀ N : ℕ,
        (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ z : Fin k → ℝ, (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ) =
        ∑ m ∈ Finset.range N, t ^ m * L_coeff m X := by
      intro N
      have hdist : (fun z : Fin k → ℝ =>
          (∑ m ∈ Finset.range N, t ^ m * (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) =
          fun z => ∑ m ∈ Finset.range N, t ^ m * ((((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by
        funext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun m _ => (hterm_int m).const_mul (t ^ m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MeasureTheory.integral_const_mul]; dsimp [L_coeff, gaussExp]; ring
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have htend' := htend.const_mul (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)
      simp_rw [hsum_int] at htend'
      exact htend'
    · -- Summable norm of t^m * L_coeff m X via β = (1/2 + ‖t‖ * ‖X‖) / 2 ∈ (‖t‖ * ‖X‖, 1/2)!
      let α : ℝ := ‖t‖ * cMatOpNorm X
      let β : ℝ := (1 / 2 + α) / 2
      have hα_nn : 0 ≤ α := mul_nonneg (norm_nonneg t) (cMatOpNorm_nonneg X)
      have hβ_pos : 0 < β := by dsimp [β]; linarith
      have hα_lt_β : α < β := by dsimp [β]; linarith
      have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith
      let g_β : (Fin k → ℝ) → ℝ := fun z =>
        Real.exp (-((1 / 2 - β / 2)) * (∑ i : Fin k, (z i) ^ 2) +
          cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2))
      have hgβ_int : Integrable g_β volume := integrable_exp_neg_quad_add_lin (by linarith)
      have hq_lt1 : α / β < 1 := (div_lt_one hβ_pos).mpr hα_lt_β
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one (div_nonneg hα_nn hβ_pos.le) hq_lt1).mul_left
          (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ z : Fin k → ℝ, g_β z))
      dsimp [L_coeff, gaussExp]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hint_le : ‖t ^ m‖ * ‖∫ z : Fin k → ℝ,
          (((m.factorial : ℂ)⁻¹) * (Q X z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤
          (∫ z : Fin k → ℝ, g_β z) * (α / β) ^ m := by
        have hpt_le : ∀ z : Fin k → ℝ,
            ‖t ^ m‖ * ‖(((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
              Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
              (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤
            (α / β) ^ m * g_β z := by
          intro z
          rw [norm_pow, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hS_nn : 0 ≤ ∑ i : Fin k, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hQ1 : ‖t‖ * ‖Q X z‖ ≤ (α / β) * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left (hQ_bound X z) (norm_nonneg t)
            have h2 : ‖t‖ * ((1 / 2 : ℝ) * cMatOpNorm X * ∑ i : Fin k, (z i) ^ 2) =
                (α / β) * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
              dsimp [α]; field_simp [hβ_pos.ne']
            linarith
          have hpow : (‖t‖ * ‖Q X z‖) ^ m / (m.factorial : ℝ) ≤
              (α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
            have h1 : (‖t‖ * ‖Q X z‖) ^ m ≤ (α / β) ^ m * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hQ1 m
            have h2 := Real.pow_div_factorial_le_exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2) (by positivity) m
            calc
              (‖t‖ * ‖Q X z‖) ^ m / (m.factorial : ℝ)
                  ≤ ((α / β) ^ m * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m) / (m.factorial : ℝ) :=
                    div_le_div_of_nonneg_right h1 (by positivity)
              _ = (α / β) ^ m * (((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m / (m.factorial : ℝ)) := by ring
              _ ≤ (α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
          have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
              Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
          have hlhs_eq : ‖t‖ ^ m * (((m.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ m *
              ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ * Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2)) =
              ((‖t‖ * ‖Q X z‖) ^ m / (m.factorial : ℝ)) * ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ *
              Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) := by
            rw [mul_pow, div_eq_mul_inv]; ring
          rw [hlhs_eq]
          calc
            _ ≤ ((α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpow hexp_b (norm_nonneg _) (by positivity))
                (Real.exp_pos _).le
            _ = (α / β) ^ m * g_β z := by
                dsimp [g_β]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        calc
          ‖t ^ m‖ * ‖∫ z : Fin k → ℝ, _‖
              ≤ ‖t ^ m‖ * ∫ z : Fin k → ℝ, ‖(((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
                Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
                (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ :=
                mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (norm_nonneg _)
          _ = ∫ z : Fin k → ℝ, ‖t ^ m‖ * ‖(((m.factorial : ℂ)⁻¹) * (Q X z) ^ m *
                Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
                (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ :=
                (MeasureTheory.integral_const_mul _ _).symm
          _ ≤ ∫ z : Fin k → ℝ, (α / β) ^ m * g_β z :=
                MeasureTheory.integral_mono ((hterm_int m).norm.const_mul _) (hgβ_int.const_mul _) hpt_le
          _ = (∫ z : Fin k → ℝ, g_β z) * (α / β) ^ m := by
                rw [MeasureTheory.integral_const_mul, mul_comm]
      calc
        ‖t ^ m‖ * (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ‖∫ z, _‖)
            = ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (‖t ^ m‖ * ‖∫ z, _‖) := by ring
        _ ≤ ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ((∫ z, g_β z) * (α / β) ^ m) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (∫ z, g_β z) * (α / β) ^ m := by ring
  -- Step 3: RHS series converges to RHS(t • X) for small t!
  let B_const : ℝ := (k : ℝ) + cVecNormSq b + 1
  have hB_pos : 0 < B_const := by dsimp [B_const]; linarith [cVecNormSq_nonneg b, Nat.cast_nonneg (α := ℝ) k]
  have he_bound : ∀ (X : Matrix (Fin k) (Fin k) ℂ) (r : ℕ), 1 ≤ r →
      ‖e_term X r‖ ≤ B_const * (cMatOpNorm X) ^ r := by
    intro X r hr
    dsimp [e_term]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    have htr : ‖Matrix.trace (X ^ r)‖ ≤ (k : ℝ) * cMatOpNorm X ^ r := by
      unfold Matrix.trace Matrix.diag
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ i : Fin k, ‖(X ^ r) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm (X ^ r) :=
          Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm (X ^ r) i i
        _ = (k : ℝ) * cMatOpNorm (X ^ r) := by simp
        _ ≤ (k : ℝ) * cMatOpNorm X ^ r := mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le X r hr) (by positivity)
    have hquad_b : ‖∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ r) i j) * b j‖ ≤
        cVecNormSq b * cMatOpNorm X ^ r := by
      have hvec : (∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ r) i j) * b j) =
          ∑ i : Fin k, b i * ((X ^ r).mulVec b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvec]
      have hcs : ‖∑ i : Fin k, b i * ((X ^ r).mulVec b i)‖ ≤
          cVecNorm b * cVecNorm ((X ^ r).mulVec b) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(X ^ r).mulVec b i‖)
        simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
      calc
        ‖∑ i : Fin k, b i * ((X ^ r).mulVec b i)‖
            ≤ cVecNorm b * cVecNorm ((X ^ r).mulVec b) := hcs
        _ ≤ cVecNorm b * (cMatOpNorm (X ^ r) * cVecNorm b) :=
            mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le (X ^ r) b) (cVecNorm_nonneg b)
        _ = cVecNorm b ^ 2 * cMatOpNorm (X ^ r) := by ring
        _ = cVecNormSq b * cMatOpNorm (X ^ r) := by rw [cVecNorm_sq]
        _ ≤ cVecNormSq b * cMatOpNorm X ^ r :=
            mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le X r hr) (cVecNormSq_nonneg b)
    have h1 : ‖-(1 / 2 : ℂ) * (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) * Matrix.trace (X ^ r)‖ ≤
        (k : ℝ) * cMatOpNorm X ^ r := by
      rw [norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
        norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have hr1 : 1 / (r : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
      have hcoef : (1 / 2 : ℝ) * (1 / (r : ℝ)) ≤ 1 := by linarith
      calc
        (1 / 2 : ℝ) * (1 / (r : ℝ)) * ‖Matrix.trace (X ^ r)‖
            ≤ 1 * ((k : ℝ) * cMatOpNorm X ^ r) := mul_le_mul hcoef htr (norm_nonneg _) zero_le_one
        _ = (k : ℝ) * cMatOpNorm X ^ r := one_mul _
    have h2 : ‖(1 / 2 : ℂ) * ((-1 : ℂ) ^ r) * ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ r) i j) * b j‖ ≤
        cVecNormSq b * cMatOpNorm X ^ r := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
        norm_pow, norm_neg, norm_one, one_pow, mul_one]
      have := mul_le_mul_of_nonneg_left hquad_b (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hnn : 0 ≤ cVecNormSq b * cMatOpNorm X ^ r := mul_nonneg (cVecNormSq_nonneg b) (pow_nonneg (cMatOpNorm_nonneg X) r)
      linarith
    calc
      ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (k : ℝ) * cMatOpNorm X ^ r + cVecNormSq b * cMatOpNorm X ^ r := add_le_add h1 h2
      _ ≤ B_const * cMatOpNorm X ^ r := by
          dsimp [B_const]
          have : 0 ≤ cMatOpNorm X ^ r := pow_nonneg (cMatOpNorm_nonneg X) r
          nlinarith
  have hRHS_hasSum : ∀ (X : Matrix (Fin k) (Fin k) ℂ) (t : ℂ),
      ‖t‖ < (2 * (1 + B_const) * (cMatOpNorm X + 1) + 1)⁻¹ →
      HasSum (fun m : ℕ => t ^ m * R_coeff m X)
        (detInvSqrtOneAdd (t • X) *
          Complex.exp ((1 / 2 : ℂ) *
            ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + t • X)⁻¹ i j) * b j)) := by
    intro X t ht
    have hρ : 0 < cMatOpNorm X + 1 := by linarith [cMatOpNorm_nonneg X]
    have htX_lt1 : cMatOpNorm (t • X) < 1 := by
      rw [cMatOpNorm_smul]
      have hden : 0 < 2 * (1 + B_const) * (cMatOpNorm X + 1) + 1 := by positivity
      have ht_mul : ‖t‖ * (2 * (1 + B_const) * (cMatOpNorm X + 1) + 1) < 1 := by
        rw [inv_eq_one_div] at ht
        exact (lt_div_iff₀ hden).mp ht
      have hge1 : cMatOpNorm X ≤ 2 * (1 + B_const) * (cMatOpNorm X + 1) + 1 := by
        nlinarith [cMatOpNorm_nonneg X]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hge1 (norm_nonneg t)) ht_mul
    have hce := (hasSum_expSeriesCoeff (e := e_term X) hB_pos.le hρ (fun r hr =>
      (he_bound X r hr).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cMatOpNorm_nonneg X) (by linarith) r) hB_pos.le))).2 t ht
    have hce_mul := hce.mul_left (Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2))
    have hrew_lhs : (fun m : ℕ => Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2) *
        (t ^ m * expSeriesCoeff (e_term X) m)) = fun m => t ^ m * R_coeff m X :=
      funext fun m => by dsimp [R_coeff]; ring
    rw [hrew_lhs] at hce_mul
    have hrhs_eq : Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2) *
        Complex.exp (∑' r : ℕ, t ^ (r + 1) * e_term X (r + 1)) =
        detInvSqrtOneAdd (t • X) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + t • X)⁻¹ i j) * b j) := by
      unfold detInvSqrtOneAdd
      rw [trace_matLogOneAdd (t • X) htX_lt1, inv_one_add_eq_neumann (t • X) htX_lt1,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hneum_summ : Summable (fun m : ℕ => (-(t • X)) ^ m) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          (summable_geometric_of_lt_one (cMatOpNorm_nonneg (t • X)) htX_lt1))
        by_cases hm : m = 0
        · subst hm; simp only [pow_zero]; exact cMatOpNorm_one_le
        · exact (cMatOpNorm_pow_le (-(t • X)) m (by omega)).trans (by rw [cMatOpNorm_neg])
      have hent_neum : ∀ i j : Fin k, (∑' m : ℕ, (-(t • X)) ^ m) i j =
          ∑' m : ℕ, ((-(t • X)) ^ m) i j := fun i j => by
        let evCLM : Matrix (Fin k) (Fin k) ℂ →L[ℂ] ℂ :=
          { toLinearMap := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            cont := (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ => by
              rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
              exact norm_entry_le_cMatOpNorm (M₁ - M₂) i j).continuous }
        exact evCLM.map_tsum hneum_summ
      have hquad_neum : ∑ i : Fin k, ∑ j : Fin k, b i * ((∑' m : ℕ, (-(t • X)) ^ m) i j) * b j =
          ∑' m : ℕ, ((-1 : ℂ) ^ m * t ^ m) * ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ m) i j) * b j := by
        have hsumm_ij : ∀ i j : Fin k, Summable (fun m : ℕ => b i * (((-(t • X)) ^ m) i j) * b j) := by
          intro i j
          refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
            ((summable_geometric_of_lt_one (cMatOpNorm_nonneg (t • X)) htX_lt1).mul_left (‖b i‖ * ‖b j‖)))
          rw [norm_mul, norm_mul]
          have h1 : ‖((-(t • X)) ^ m) i j‖ ≤ cMatOpNorm (t • X) ^ m := by
            refine (norm_entry_le_cMatOpNorm _ i j).trans ?_
            by_cases hm : m = 0
            · subst hm; simp only [pow_zero]; exact cMatOpNorm_one_le
            · exact (cMatOpNorm_pow_le (-(t • X)) m (by omega)).trans (by rw [cMatOpNorm_neg])
          calc
            ‖b i‖ * ‖((-(t • X)) ^ m) i j‖ * ‖b j‖
                ≤ ‖b i‖ * cMatOpNorm (t • X) ^ m * ‖b j‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (norm_nonneg _)
            _ = (‖b i‖ * ‖b j‖) * cMatOpNorm (t • X) ^ m := by ring
        have hrew1 : ∀ i j : Fin k, b i * ((∑' m : ℕ, (-(t • X)) ^ m) i j) * b j =
            ∑' m : ℕ, b i * (((-(t • X)) ^ m) i j) * b j := fun i j => by
          rw [hent_neum i j, ← tsum_mul_left, ← tsum_mul_right]
        simp_rw [hrew1]
        have hswap : ∀ i : Fin k, ∑ j : Fin k, ∑' m : ℕ, b i * (((-(t • X)) ^ m) i j) * b j =
            ∑' m : ℕ, ∑ j : Fin k, b i * (((-(t • X)) ^ m) i j) * b j := fun i =>
          (Summable.tsum_finsetSum fun j _ => hsumm_ij i j).symm
        simp_rw [hswap]
        rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsumm_ij i j]
        congr 1; funext m
        have hpow_neg : (-(t • X)) ^ m = ((-1 : ℂ) ^ m * t ^ m) • X ^ m := by
          rw [show -(t • X) = (-t) • X by rw [neg_smul], smul_pow, neg_eq_neg_one_mul, mul_pow]
        rw [hpow_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply]; ring
      rw [hquad_neum]
      have hsumm_q : Summable (fun m : ℕ =>
          ((-1 : ℂ) ^ m * t ^ m) * ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ m) i j) * b j) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((summable_geometric_of_lt_one (cMatOpNorm_nonneg (t • X)) htX_lt1).mul_left (cVecNormSq b)))
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          cMatOpNorm_smul, mul_pow]
        by_cases hm : m = 0
        · subst hm; simp only [pow_zero, one_mul, mul_one]
          have h1 : ∑ i : Fin k, ∑ j : Fin k, b i * ((1 : Matrix (Fin k) (Fin k) ℂ) i j) * b j =
              ∑ i : Fin k, b i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [sq]
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h1]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          unfold cVecNormSq; refine Finset.sum_congr rfl fun i _ => by rw [norm_pow]
        · have hvec : (∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ m) i j) * b j) =
              ∑ i : Fin k, b i * ((X ^ m).mulVec b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hvec]
          have hcs : ‖∑ i : Fin k, b i * ((X ^ m).mulVec b i)‖ ≤
              cVecNorm b * cVecNorm ((X ^ m).mulVec b) := by
            refine (norm_sum_le _ _).trans ?_
            have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(X ^ m).mulVec b i‖)
            simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
          have hq : ‖∑ i : Fin k, b i * ((X ^ m).mulVec b i)‖ ≤ cVecNormSq b * cMatOpNorm X ^ m := by
            calc
              _ ≤ cVecNorm b * (cMatOpNorm (X ^ m) * cVecNorm b) :=
                hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le (X ^ m) b) (cVecNorm_nonneg b))
              _ = cVecNormSq b * cMatOpNorm (X ^ m) := by rw [← cVecNorm_sq]; ring
              _ ≤ cVecNormSq b * cMatOpNorm X ^ m :=
                mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le X m (by omega)) (cVecNormSq_nonneg b)
          calc
            ‖t‖ ^ m * ‖∑ i, b i * (X ^ m).mulVec b i‖
                ≤ ‖t‖ ^ m * (cVecNormSq b * cMatOpNorm X ^ m) := mul_le_mul_of_nonneg_left hq (by positivity)
            _ = cVecNormSq b * (‖t‖ ^ m * cMatOpNorm X ^ m) := by ring
      rw [hsumm_q.tsum_eq_zero_add]
      have hm0 : ((-1 : ℂ) ^ 0 * t ^ 0) * ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ 0) i j) * b j =
          ∑ i : Fin k, b i ^ 2 := by
        simp only [pow_zero, one_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hm0, mul_add, ← tsum_mul_left, ← tsum_mul_left]
      have hsumm_tr : Summable (fun r : ℕ =>
          -(1 / 2 : ℂ) * ((((-1 : ℂ) ^ r) / ((r + 1 : ℕ) : ℂ)) * Matrix.trace ((t • X) ^ (r + 1)))) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
          ((summable_geometric_of_lt_one (cMatOpNorm_nonneg (t • X)) htX_lt1).mul_left
            ((k : ℝ) * cMatOpNorm (t • X))))
        rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_mul, norm_div,
          norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
        have htr_le : ‖Matrix.trace ((t • X) ^ (r + 1))‖ ≤ (k : ℝ) * cMatOpNorm (t • X) ^ (r + 1) := by
          unfold Matrix.trace Matrix.diag
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ i : Fin k, ‖((t • X) ^ (r + 1)) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm ((t • X) ^ (r + 1)) :=
              Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm _ i i
            _ = (k : ℝ) * cMatOpNorm ((t • X) ^ (r + 1)) := by simp
            _ ≤ (k : ℝ) * cMatOpNorm (t • X) ^ (r + 1) :=
                mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le _ _ (Nat.succ_pos r)) (by positivity)
        have h1 : (1 / 2 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) ≤ 1 := by
          have : 1 / ((r + 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos r)
          linarith
        calc
          (1 / 2 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) * ‖Matrix.trace ((t • X) ^ (r + 1))‖)
              = ((1 / 2 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ))) * ‖Matrix.trace ((t • X) ^ (r + 1))‖ := by ring
          _ ≤ 1 * ((k : ℝ) * cMatOpNorm (t • X) ^ (r + 1)) := mul_le_mul h1 htr_le (norm_nonneg _) zero_le_one
          _ = (k : ℝ) * cMatOpNorm (t • X) * cMatOpNorm (t • X) ^ r := by rw [one_mul, pow_succ']; ring
      have hsumm_q_shift : Summable (fun r : ℕ =>
          (1 / 2 : ℂ) * (((-1 : ℂ) ^ (r + 1) * t ^ (r + 1)) *
            ∑ i : Fin k, ∑ j : Fin k, b i * ((X ^ (r + 1)) i j) * b j)) :=
        (hsumm_q.comp_injective (add_left_injective 1)).mul_left _
      rw [add_left_comm, ← hsumm_tr.tsum_add hsumm_q_shift]
      congr 1; congr 1; funext r
      dsimp [e_term]
      simp only [smul_pow, Matrix.trace_smul]
      ring
    rwa [← hrhs_eq]
  -- Step 4: Both L_coeff m and R_coeff m are evaluations of MvPolynomials in the matrix entries!
  have hL_poly : ∀ m : ℕ, ∃ P : MvPolynomial (Fin k × Fin k) ℂ,
      ∀ X : Matrix (Fin k) (Fin k) ℂ,
        MvPolynomial.eval (fun p : Fin k × Fin k => X p.1 p.2) P = L_coeff m X := by
    intro m
    let coeff_φ : (Fin m → Fin k × Fin k) → ℂ := fun φ =>
      gaussExp k (fun z =>
        ((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
        (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
        Complex.exp (∑ i : Fin k, b i * (z i : ℂ)))
    refine ⟨∑ φ : Fin m → Fin k × Fin k,
        MvPolynomial.C (coeff_φ φ) * ∏ r : Fin m, MvPolynomial.X (φ r), fun X => ?_⟩
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have hQm : ∀ z : Fin k → ℝ,
        ((m.factorial : ℂ)⁻¹) * (Q X z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ)) =
        ∑ φ : Fin m → Fin k × Fin k, (∏ r : Fin m, X (φ r).1 (φ r).2) *
          (((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
            (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) := by
      intro z
      dsimp [Q]
      rw [mul_pow, ← Fintype.sum_prod_type' (fun i j => (z i : ℂ) * X i j * (z j : ℂ))]
      have hpow_sum : (∑ p : Fin k × Fin k, (z p.1 : ℂ) * X p.1 p.2 * (z p.2 : ℂ)) ^ m =
          ∑ φ : Fin m → Fin k × Fin k, ∏ r : Fin m, ((z (φ r).1 : ℂ) * X (φ r).1 (φ r).2 * (z (φ r).2 : ℂ)) := by
        calc (∑ p : Fin k × Fin k, (z p.1 : ℂ) * X p.1 p.2 * (z p.2 : ℂ)) ^ m
            = ∏ _r : Fin m, ∑ p : Fin k × Fin k, (z p.1 : ℂ) * X p.1 p.2 * (z p.2 : ℂ) := by simp
          _ = _ := Fintype.prod_sum (fun (_ : Fin m) (p : Fin k × Fin k) => (z p.1 : ℂ) * X p.1 p.2 * (z p.2 : ℂ))
      rw [hpow_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ _ => ?_
      have hprod_split : (∏ r : Fin m, ((z (φ r).1 : ℂ) * X (φ r).1 (φ r).2 * (z (φ r).2 : ℂ))) =
          (∏ r : Fin m, X (φ r).1 (φ r).2) * (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => by ring
      rw [hprod_split]; ring
    have hmon_int : ∀ φ : Fin m → Fin k × Fin k, Integrable (fun z : Fin k → ℝ =>
        (((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
          (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
        (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) volume := by
      intro φ
      have hcont : Continuous (fun z : Fin k → ℝ =>
          (((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
            (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by fun_prop
      have hbz_le : ∀ z : Fin k → ℝ, ‖∑ i : Fin k, b i * (z i : ℂ)‖ ≤
          cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2) := by
        intro z; refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(z i : ℂ)‖)
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, cVecNorm, cVecNormSq] using h1
      let C_m : ℝ := 4 ^ m * (m.factorial : ℝ)
      have hdom : ∀ z : Fin k → ℝ,
          ‖(((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
            (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤
          C_m * Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (z i) ^ 2) +
            cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
        intro z
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
          norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_prod,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hS_nn : 0 ≤ ∑ i : Fin k, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hprod_le : ∏ r : Fin m, ‖(z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)‖ ≤ (∑ i : Fin k, (z i) ^ 2) ^ m := by
          calc
            ∏ r : Fin m, ‖(z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)‖
                ≤ ∏ _r : Fin m, (∑ i : Fin k, (z i) ^ 2) := by
                  gcongr with r _
                  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                  have h1 : |z (φ r).1| ^ 2 ≤ ∑ i : Fin k, (z i) ^ 2 := by
                    rw [sq_abs]; exact Finset.single_le_sum (f := fun i => (z i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
                  have h2 : |z (φ r).2| ^ 2 ≤ ∑ i : Fin k, (z i) ^ 2 := by
                    rw [sq_abs]; exact Finset.single_le_sum (f := fun i => (z i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
                  nlinarith [sq_nonneg (|z (φ r).1| - |z (φ r).2|)]
            _ = (∑ i : Fin k, (z i) ^ 2) ^ m := by simp
        have hS_exp : (∑ i : Fin k, (z i) ^ 2) ^ m ≤ C_m * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) := by
          have hexp := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) (by positivity) m
          have h1 : ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ m ≤
              Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) * (m.factorial : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp
          rw [mul_comm (Real.exp _) (m.factorial : ℝ), mul_pow] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 ^ m by positivity)
          have h4 : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          dsimp [C_m]
          linarith [show (4 : ℝ) ^ m * ((1 / 4 : ℝ) ^ m * (∑ i : Fin k, (z i) ^ 2) ^ m) =
              (∑ i : Fin k, (z i) ^ 2) ^ m by rw [← mul_assoc, h4, one_mul],
            show (4 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)) =
              4 ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) by ring]
        have hcoef : ((m.factorial : ℝ)⁻¹) * (1 / 2 : ℝ) ^ m ≤ 1 := by
          have h1 : ((m.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos m)
          have h2 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (m.factorial)), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
        have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
            Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
        calc
          _ ≤ 1 * (C_m * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)) *
              Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) *
              Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) := by
            have ha := mul_le_mul hcoef (hprod_le.trans hS_exp) (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
            have hb := mul_le_mul ha hexp_b (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
          _ = C_m * Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (z i) ^ 2) +
                cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
            rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      exact Integrable.mono' ((integrable_exp_neg_quad_add_lin (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C_m)
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
    dsimp [L_coeff, coeff_φ, gaussExp]
    simp_rw [hQm, Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun φ _ => by
      have h1 : (fun z : Fin k → ℝ => (∏ r : Fin m, X (φ r).1 (φ r).2) *
          (((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
            (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) =
        fun z => (∏ r : Fin m, X (φ r).1 (φ r).2) *
          ((((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
            (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
            Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := funext fun z => by ring
      rw [h1]; exact (hmon_int φ).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have h1 : (fun z : Fin k → ℝ => (∏ r : Fin m, X (φ r).1 (φ r).2) *
        (((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
          (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
        (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) =
      fun z => (∏ r : Fin m, X (φ r).1 (φ r).2) *
        ((((m.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ m *
          (∏ r : Fin m, (z (φ r).1 : ℂ) * (z (φ r).2 : ℂ)) *
          Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
        (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := funext fun z => by ring
    rw [h1, MeasureTheory.integral_const_mul]; ring
  have hR_poly : ∀ m : ℕ, ∃ P : MvPolynomial (Fin k × Fin k) ℂ,
      ∀ X : Matrix (Fin k) (Fin k) ℂ,
        MvPolynomial.eval (fun p : Fin k × Fin k => X p.1 p.2) P = R_coeff m X := by
    have he_poly : ∀ r : ℕ, ∃ P : MvPolynomial (Fin k × Fin k) ℂ,
        ∀ X : Matrix (Fin k) (Fin k) ℂ,
          MvPolynomial.eval (fun p : Fin k × Fin k => X p.1 p.2) P = e_term X r := by
      intro r
      by_cases hr : r = 0
      · subst hr; exact ⟨0, fun X => by simp [e_term]⟩
      · choose Ppow hPpow using fun i j => exists_mvPoly_matrix_pow_entry (k := k) r i j
        refine ⟨MvPolynomial.C (-(1 / 2 : ℂ) * (((-1 : ℂ) ^ (r - 1)) / (r : ℂ))) * (∑ i : Fin k, Ppow i i) +
            MvPolynomial.C ((1 / 2 : ℂ) * ((-1 : ℂ) ^ r)) *
              (∑ i : Fin k, ∑ j : Fin k, MvPolynomial.C (b i) * Ppow i j * MvPolynomial.C (b j)),
            fun X => ?_⟩
        dsimp [e_term]; simp only [hr, ↓reduceIte]
        simp [map_add, map_mul, map_sum, hPpow, Matrix.trace, Matrix.diag]
    have hcoeff_poly : ∀ m : ℕ, ∃ P : MvPolynomial (Fin k × Fin k) ℂ,
        ∀ X : Matrix (Fin k) (Fin k) ℂ,
          MvPolynomial.eval (fun p : Fin k × Fin k => X p.1 p.2) P = expSeriesCoeff (e_term X) m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero => exact ⟨1, fun X => by simp [expSeriesCoeff]⟩
        | succ m =>
          choose Pe hPe using he_poly
          choose Pc hPc using fun j (hj : j < m + 1) => ih (m - j) (by omega)
          refine ⟨MvPolynomial.C (((m + 1 : ℕ) : ℂ)⁻¹) *
              ∑ j ∈ Finset.range (m + 1),
                if hj : j < m + 1 then (MvPolynomial.C ((j + 1 : ℕ) : ℂ) * Pe (j + 1)) * Pc j hj else 0,
              fun X => ?_⟩
          rw [expSeriesCoeff]
          simp only [map_mul, MvPolynomial.eval_C, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          simp [hjm, hPe, hPc]
    intro m
    obtain ⟨Pc, hPc⟩ := hcoeff_poly m
    exact ⟨MvPolynomial.C (Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2)) * Pc,
      fun X => by simp [R_coeff, hPc]⟩
  -- Step 5: L_coeff m M = R_coeff m M for every real symmetric M with matOpNorm M < 1/4!
  have hLR_real : ∀ (m : ℕ) (M : Matrix (Fin k) (Fin k) ℝ),
      M.IsHermitian → matOpNorm M < 1 / 4 →
      L_coeff m (M.map Complex.ofReal) = R_coeff m (M.map Complex.ofReal) := by
    intro m M hMsym hM
    let X : Matrix (Fin k) (Fin k) ℂ := M.map Complex.ofReal
    have hX : cMatOpNorm X < 1 / 4 := by rwa [cMatOpNorm_ofReal]
    let R_bd : ℝ := 2 * (1 + B_const) * (cMatOpNorm X + 1) + 1
    have hR_bd_pos : 0 < R_bd := by dsimp [R_bd]; nlinarith [cMatOpNorm_nonneg X, hB_pos]
    let δ : ℝ := min 1 (R_bd⁻¹ / 2)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_R : δ < R_bd⁻¹ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by positivity))
    have hδR_lt : δ * R_bd < 1 := by
      have h1 : δ ≤ R_bd⁻¹ / 2 := min_le_right _ _
      calc
        δ * R_bd ≤ (R_bd⁻¹ / 2) * R_bd := mul_le_mul_of_nonneg_right h1 hR_bd_pos.le
        _ = 1 / 2 := by field_simp [hR_bd_pos.ne']
        _ < 1 := by norm_num
    let g_L : (Fin k → ℝ) → ℝ := fun z =>
      Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (z i) ^ 2) +
        cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2))
    have hgL_int : Integrable g_L volume := integrable_exp_neg_quad_add_lin (by norm_num)
    let C_bd : ℝ := max (‖Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2)‖)
      (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ z : Fin k → ℝ, g_L z) + 1
    have hC_bd_nn : 0 ≤ C_bd := by
      dsimp [C_bd]
      have : 0 ≤ max (‖Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2)‖)
          (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ z : Fin k → ℝ, g_L z) :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      linarith
    have hR_norm : ∀ j : ℕ, ‖R_coeff j X‖ ≤ C_bd * R_bd ^ j := by
      intro j
      dsimp [R_coeff]
      rw [norm_mul]
      have h1 := (hasSum_expSeriesCoeff (e := e_term X) hB_pos.le (ρ := cMatOpNorm X + 1)
        (by linarith [cMatOpNorm_nonneg X])
        (fun r hr => (he_bound X r hr).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (cMatOpNorm_nonneg X) (by linarith) r) hB_pos.le))).1 j
      have h2 : ((1 + B_const) * (cMatOpNorm X + 1)) ^ j ≤ R_bd ^ j :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith [cMatOpNorm_nonneg X]))
          (by dsimp [R_bd]; nlinarith [cMatOpNorm_nonneg X]) j
      have h3 : ‖Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, b i ^ 2)‖ ≤ C_bd :=
        le_trans (le_max_left _ _) (by dsimp [C_bd]; linarith)
      exact mul_le_mul h3 (h1.trans h2) (norm_nonneg _) hC_bd_nn
    have hL_norm : ∀ j : ℕ, ‖L_coeff j X‖ ≤ C_bd * R_bd ^ j := by
      intro j
      dsimp [L_coeff, gaussExp]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hbz_le : ∀ z : Fin k → ℝ, ‖∑ i : Fin k, b i * (z i : ℂ)‖ ≤
          cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2) := by
        intro z; refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(z i : ℂ)‖)
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, cVecNorm, cVecNormSq] using h1
      have hQ_le : ∀ z : Fin k → ℝ, ‖Q X z‖ ≤ R_bd * ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) := by
        intro z
        have h1 : (1 / 2 : ℝ) * cMatOpNorm X ≤ R_bd * (1 / 4 : ℝ) := by
          dsimp [R_bd]; nlinarith [cMatOpNorm_nonneg X]
        exact (hQ_bound X z).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hint_le : ‖∫ z : Fin k → ℝ,
          (((j.factorial : ℂ)⁻¹) * (Q X z) ^ j * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
          (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤
          (∫ z : Fin k → ℝ, g_L z) * R_bd ^ j := by
        have hpt : ∀ z : Fin k → ℝ,
            ‖(((j.factorial : ℂ)⁻¹) * (Q X z) ^ j * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
              (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤ R_bd ^ j * g_L z := by
          intro z
          rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hpow : ((j.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ j ≤
              R_bd ^ j * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) := by
            have h1 : ‖Q X z‖ ^ j ≤ R_bd ^ j * ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ j := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hQ_le z) j
            have h2 := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) j
            calc
              ((j.factorial : ℝ)⁻¹) * ‖Q X z‖ ^ j
                  ≤ ((j.factorial : ℝ)⁻¹) * (R_bd ^ j * ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ j) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = R_bd ^ j * (((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) ^ j / (j.factorial : ℝ)) := by
                    rw [div_eq_mul_inv]; ring
              _ ≤ R_bd ^ j * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
          have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
              Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
          calc
            _ ≤ (R_bd ^ j * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpow hexp_b (norm_nonneg _) (by positivity))
                (Real.exp_pos _).le
            _ = R_bd ^ j * g_L z := by
                dsimp [g_L]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        have hcont : Continuous (fun z : Fin k → ℝ =>
            (((j.factorial : ℂ)⁻¹) * (Q X z) ^ j * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by dsimp [Q]; fun_prop
        have hint_j : Integrable (fun z : Fin k → ℝ =>
            ‖(((j.factorial : ℂ)⁻¹) * (Q X z) ^ j * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖) volume :=
          (Integrable.mono' (hgL_int.const_mul (R_bd ^ j)) hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall hpt)).norm
        calc
          ‖∫ z, _‖ ≤ ∫ z, ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ z, R_bd ^ j * g_L z := MeasureTheory.integral_mono hint_j (hgL_int.const_mul _) hpt
          _ = (∫ z, g_L z) * R_bd ^ j := by rw [MeasureTheory.integral_const_mul, mul_comm]
      have hpi_le : ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (∫ z, g_L z) ≤ C_bd :=
        le_trans (le_max_right _ _) (by dsimp [C_bd]; linarith)
      calc
        ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ‖∫ z, _‖
            ≤ ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ((∫ z, g_L z) * R_bd ^ j) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (∫ z, g_L z)) * R_bd ^ j := by ring
        _ ≤ C_bd * R_bd ^ j := mul_le_mul_of_nonneg_right hpi_le (by positivity)
    refine power_series_coeff_eq hδ_pos hC_bd_nn hR_bd_pos.le hδR_lt hL_norm hR_norm (fun t ht0 htδ => ?_) m
    have ht1 : t < 1 := lt_of_lt_of_le htδ hδ_le1
    have htM_sym : (t • M).IsHermitian := by
      rw [Matrix.IsHermitian]; change (t • M)ᵀ = t • M
      rw [Matrix.transpose_smul, show Mᵀ = M from by simpa [Matrix.IsHermitian] using hMsym]
    have htM_norm : matOpNorm (t • M) < 1 / 4 := by
      rw [matOpNorm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith [matOpNorm_nonneg M]
    have htX_eq : (t : ℂ) • X = (t • M).map Complex.ofReal := by
      ext i j; simp [X]
    have htX_norm : ‖(t : ℂ)‖ * cMatOpNorm X < 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith [cMatOpNorm_nonneg X]
    have hL := (hLHS_hasSum X (t : ℂ) htX_norm).tsum_eq
    have hR := (hRHS_hasSum X (t : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact lt_trans htδ hδ_R)).tsum_eq
    rw [hL, hR, htX_eq]
    simpa [Matrix.map_apply] using gaussExp_quad_real (t • M) htM_sym htM_norm b
  -- Step 6: Deduce L_coeff m S = R_coeff m S for ALL complex symmetric S via mvPoly_eq_zero_of_real_ball!
  have hLR_symm : ∀ (m : ℕ) (X : Matrix (Fin k) (Fin k) ℂ), Xᵀ = X → L_coeff m X = R_coeff m X := by
    intro m X hXsym
    obtain ⟨PL, hPL⟩ := hL_poly m
    obtain ⟨PR, hPR⟩ := hR_poly m
    let eqv : Fin k × Fin k ≃ Fin (k * k) := finProdFinEquiv
    let symHom : MvPolynomial (Fin k × Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin (k * k)) ℂ :=
      MvPolynomial.aeval (fun p : Fin k × Fin k =>
        MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (eqv p) + MvPolynomial.X (eqv (p.2, p.1))))
    let Pdiff : MvPolynomial (Fin (k * k)) ℂ := symHom (PL - PR)
    have hPdiff_eval : ∀ v : Fin (k * k) → ℂ,
        let Mv : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
          (1 / 2 : ℂ) * (v (eqv (i, j)) + v (eqv (j, i)))
        MvPolynomial.eval v Pdiff = L_coeff m Mv - R_coeff m Mv := by
      intro v Mv
      dsimp [Pdiff, symHom]
      have hcomp : ∀ Q : MvPolynomial (Fin k × Fin k) ℂ,
          MvPolynomial.eval v (MvPolynomial.aeval (fun p : Fin k × Fin k =>
            MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (eqv p) + MvPolynomial.X (eqv (p.2, p.1)))) Q) =
          MvPolynomial.eval (fun p : Fin k × Fin k => Mv p.1 p.2) Q := fun Q => by
        have hhom : (MvPolynomial.aeval v).comp
            (MvPolynomial.aeval (fun p : Fin k × Fin k =>
              MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (eqv p) + MvPolynomial.X (eqv (p.2, p.1))))) =
            MvPolynomial.aeval (fun p : Fin k × Fin k => Mv p.1 p.2) := by
          refine MvPolynomial.algHom_ext fun p => ?_
          simp [Mv]
        exact congrArg (fun g => g Q) hhom
      rw [hcomp (PL - PR), map_sub, hPL, hPR]
    let r_box : ℝ := (8 * ((k + 1 : ℕ) : ℝ))⁻¹
    have hr_box_pos : 0 < r_box := by dsimp [r_box]; positivity
    have hPdiff0 : Pdiff = 0 := by
      refine mvPoly_eq_zero_of_real_ball (k * k) Pdiff hr_box_pos fun x hx => ?_
      let Mx : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
        (1 / 2 : ℝ) * (x (eqv (i, j)) + x (eqv (j, i)))
      have hMx_sym : Mx.IsHermitian := by
        rw [Matrix.IsHermitian]; ext i j; simp [Mx]; ring
      have hMx_norm : matOpNorm Mx < 1 / 4 := by
        have hschur : matOpNorm Mx ≤ ((k : ℝ) * r_box) := by
          refine schur_test_symm_matOpNorm Mx hMx_sym (by positivity) fun i => ?_
          calc
            ∑ j : Fin k, |Mx i j| ≤ ∑ _j : Fin k, r_box := by
              refine Finset.sum_le_sum fun j _ => ?_
              dsimp [Mx]
              have h1 : |x (eqv (i, j))| < r_box := hx _
              have h2 : |x (eqv (j, i))| < r_box := hx _
              have h3 : |(1 / 2 : ℝ) * (x (eqv (i, j)) + x (eqv (j, i)))| ≤
                  (1 / 2 : ℝ) * (|x (eqv (i, j))| + |x (eqv (j, i))|) := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
              linarith
            _ = (k : ℝ) * r_box := by simp
        have hlt : (k : ℝ) * r_box < 1 / 4 := by
          dsimp [r_box]
          rw [mul_inv_lt_iff₀ (by positivity)]
          have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
          linarith
        exact lt_of_le_of_lt hschur hlt
      have hev := hPdiff_eval (fun a => (x a : ℂ))
      have hmap_eq : Matrix.of (fun i j => (1 / 2 : ℂ) * ((x (eqv (i, j)) : ℂ) + (x (eqv (j, i)) : ℂ))) =
          Mx.map Complex.ofReal := by
        ext i j; simp [Mx]
      rw [hev, hmap_eq, hLR_real m Mx hMx_sym hMx_norm, sub_self]
    let vX : Fin (k * k) → ℂ := fun a => X (eqv.symm a).1 (eqv.symm a).2
    have hMvX : Matrix.of (fun i j => (1 / 2 : ℂ) * (vX (eqv (i, j)) + vX (eqv (j, i)))) = X := by
      ext i j
      simp only [Matrix.of_apply, vX, Equiv.symm_apply_apply]
      have hsym : X j i = X i j := by
        have := congr_fun (congr_fun hXsym i) j
        simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    have hev := hPdiff_eval vX
    rw [hPdiff0, map_zero, hMvX] at hev
    exact sub_eq_zero.mp hev.symm
  -- Step 7: Analytic continuation in t on ball 0 (3/2) gives F_L(1) = F_R(1)!
  let F_L : ℂ → ℂ := fun t => gaussExp k (fun z =>
    Complex.exp ((∑ i : Fin k, b i * (z i : ℂ)) -
      (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (z i : ℂ) * ((t • S) i j) * (z j : ℂ)))
  let F_R : ℂ → ℂ := fun t =>
    detInvSqrtOneAdd (t • S) *
    Complex.exp ((1 / 2 : ℂ) *
      ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + t • S)⁻¹ i j) * b j)
  have hFL_series : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2 : ℝ),
      HasSum (fun m : ℕ => t ^ m * L_coeff m S) (F_L t) := by
    intro t ht
    have ht' : ‖t‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    exact hLHS_hasSum S t (by nlinarith [cMatOpNorm_nonneg S])
  have hFL_anal : AnalyticOnNhd ℂ F_L (Metric.ball 0 (3 / 2 : ℝ)) := by
    have hdiff_L : DifferentiableOn ℂ F_L (Metric.ball 0 (3 / 2 : ℝ)) := by
      intro t ht
      have ht' : ‖t‖ < (3 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using ht
      let r₁ := (‖t‖ + (3 / 2 : ℝ)) / 2
      have htr₁ : ‖t‖ < r₁ := by dsimp [r₁]; linarith
      have hr₁_lt : r₁ < (3 / 2 : ℝ) := by dsimp [r₁]; linarith
      have hr₁_nn : 0 ≤ r₁ := le_trans (norm_nonneg t) htr₁.le
      -- Geometric bound on L_coeff m S at radius r₁!
      let α : ℝ := r₁ * cMatOpNorm S
      let β : ℝ := (1 / 2 + α) / 2
      have hα_nn : 0 ≤ α := mul_nonneg hr₁_nn (cMatOpNorm_nonneg S)
      have hα_lt : α < 1 / 2 := by dsimp [α]; nlinarith [cMatOpNorm_nonneg S]
      have hβ_pos : 0 < β := by dsimp [β]; linarith
      have hα_lt_β : α < β := by dsimp [β]; linarith
      have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith
      let g_β : (Fin k → ℝ) → ℝ := fun z =>
        Real.exp (-((1 / 2 - β / 2)) * (∑ i : Fin k, (z i) ^ 2) +
          cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2))
      have hgβ_int : Integrable g_β volume := integrable_exp_neg_quad_add_lin (by linarith)
      let C_β : ℝ := ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ z : Fin k → ℝ, g_β z
      have hCβ_nn : 0 ≤ C_β := mul_nonneg (by positivity)
        (MeasureTheory.integral_nonneg fun z => (Real.exp_pos _).le)
      have hL_bd_r1 : ∀ m : ℕ, r₁ ^ m * ‖L_coeff m S‖ ≤ C_β * (α / β) ^ m := by
        intro m
        have hbz_le : ∀ z : Fin k → ℝ, ‖∑ i : Fin k, b i * (z i : ℂ)‖ ≤
            cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2) := by
          intro z; refine (norm_sum_le _ _).trans ?_
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i : Fin k => ‖b i‖) (fun i : Fin k => ‖(z i : ℂ)‖)
          simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, cVecNorm, cVecNormSq] using h1
        have hpt : ∀ z : Fin k → ℝ,
            r₁ ^ m * ‖(((m.factorial : ℂ)⁻¹) * (Q S z) ^ m *
              Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
              (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤ (α / β) ^ m * g_β z := by
          intro z
          rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hQ1 : r₁ * ‖Q S z‖ ≤ (α / β) * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left (hQ_bound S z) hr₁_nn
            have h2 : r₁ * ((1 / 2 : ℝ) * cMatOpNorm S * ∑ i : Fin k, (z i) ^ 2) =
                (α / β) * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
              dsimp [α]; field_simp [hβ_pos.ne']
            linarith
          have hpow : (r₁ * ‖Q S z‖) ^ m / (m.factorial : ℝ) ≤
              (α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2) := by
            have h1 : (r₁ * ‖Q S z‖) ^ m ≤ (α / β) ^ m * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hQ1 m
            have h2 := Real.pow_div_factorial_le_exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) m
            calc
              (r₁ * ‖Q S z‖) ^ m / (m.factorial : ℝ)
                  ≤ ((α / β) ^ m * ((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m) / (m.factorial : ℝ) :=
                    div_le_div_of_nonneg_right h1 (by positivity)
              _ = (α / β) ^ m * (((β / 2) * ∑ i : Fin k, (z i) ^ 2) ^ m / (m.factorial : ℝ)) := by ring
              _ ≤ (α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
          have hexp_b : ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ ≤
              Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hbz_le z))
          have hlhs : r₁ ^ m * (((m.factorial : ℝ)⁻¹) * ‖Q S z‖ ^ m *
              ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ * Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2)) =
              ((r₁ * ‖Q S z‖) ^ m / (m.factorial : ℝ)) *
              ‖Complex.exp (∑ i : Fin k, b i * (z i : ℂ))‖ * Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) := by
            rw [mul_pow, div_eq_mul_inv]; ring
          rw [hlhs]
          calc
            _ ≤ ((α / β) ^ m * Real.exp ((β / 2) * ∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (cVecNorm b * Real.sqrt (∑ i : Fin k, (z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpow hexp_b (norm_nonneg _) (by positivity))
                (Real.exp_pos _).le
            _ = (α / β) ^ m * g_β z := by
                dsimp [g_β]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        have hcont : Continuous (fun z : Fin k → ℝ =>
            (((m.factorial : ℂ)⁻¹) * (Q S z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)) := by dsimp [Q]; fun_prop
        have hint_m : Integrable (fun z : Fin k → ℝ =>
            r₁ ^ m * ‖(((m.factorial : ℂ)⁻¹) * (Q S z) ^ m *
              Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
              (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖) volume := by
          refine Integrable.mono' (hgβ_int.const_mul ((α / β) ^ m))
            (continuous_const.mul hcont.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact hpt z
        dsimp [L_coeff, gaussExp, C_β]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        have hint_le : r₁ ^ m * ‖∫ z : Fin k → ℝ,
            (((m.factorial : ℂ)⁻¹) * (Q S z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
            (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ ≤ (∫ z, g_β z) * (α / β) ^ m := by
          calc
            r₁ ^ m * ‖∫ z : Fin k → ℝ,
                (((m.factorial : ℂ)⁻¹) * (Q S z) ^ m * Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
                (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖
                ≤ r₁ ^ m * ∫ z : Fin k → ℝ, ‖(((m.factorial : ℂ)⁻¹) * (Q S z) ^ m *
                    Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
                    (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ :=
              mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
            _ = ∫ z : Fin k → ℝ, r₁ ^ m * ‖(((m.factorial : ℂ)⁻¹) * (Q S z) ^ m *
                    Complex.exp (∑ i : Fin k, b i * (z i : ℂ))) *
                    (Real.exp (-(∑ i : Fin k, (z i) ^ 2) / 2) : ℂ)‖ := (MeasureTheory.integral_const_mul _ _).symm
            _ ≤ ∫ z, (α / β) ^ m * g_β z := MeasureTheory.integral_mono hint_m (hgβ_int.const_mul _) hpt
            _ = (∫ z, g_β z) * (α / β) ^ m := by rw [MeasureTheory.integral_const_mul, mul_comm]
        calc
          r₁ ^ m * (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ‖∫ z, _‖)
              = ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (r₁ ^ m * ‖∫ z, _‖) := by ring
          _ ≤ ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ((∫ z, g_β z) * (α / β) ^ m) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * (∫ z, g_β z) * (α / β) ^ m := by ring
      -- Pick r₂ = (‖t‖ + r₁) / 2 < r₁ so we have a uniform summable bound on ball 0 r₂!
      let r₂ := (‖t‖ + r₁) / 2
      have htr₂ : ‖t‖ < r₂ := by dsimp [r₂]; linarith
      have hr₂_lt : r₂ < r₁ := by dsimp [r₂]; linarith
      have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg t) htr₁
      have hr₂_nn : 0 ≤ r₂ := le_trans (norm_nonneg t) htr₂.le
      let q : ℝ := r₂ / r₁
      have hq_nn : 0 ≤ q := div_nonneg hr₂_nn hr₁_pos.le
      have hq_lt : q < 1 := (div_lt_one hr₁_pos).mpr hr₂_lt
      let u : ℕ → ℝ := fun m => (m : ℝ) * (C_β / r₁) * q ^ (m - 1)
      have hu_summ : Summable u := by
        -- Use (q + 1)/2 < 1 to absorb the linear factor m!
        let q' := (q + 1) / 2
        have hq'_lt : q' < 1 := by dsimp [q']; linarith
        have hq_lt_q' : q < q' := by dsimp [q']; linarith
        have hq'_pos : 0 < q' := by dsimp [q']; linarith
        -- Elementary: for all m, m * q^{m-1} ≤ (1 / (q' - q)) * q'^m!
        have hlin_q : ∀ m : ℕ, (m : ℝ) * q ^ (m - 1) ≤ (1 / (q' - q)) * q' ^ m := by
          intro m
          cases m with
          | zero => simp; linarith [hq_lt_q']
          | succ m =>
            simp only [Nat.add_sub_cancel]
            -- q'^{m+1} - q^{m+1} = (q' - q) * ∑_{j=0}^m q'^j q^{m-j} ≥ (q' - q) * (m + 1) * q^m!
            have hdiff : ((m + 1 : ℕ) : ℝ) * (q' - q) * q ^ m ≤ q' ^ (m + 1) - q ^ (m + 1) := by
              have htel : q' ^ (m + 1) - q ^ (m + 1) =
                  (q' - q) * ∑ j ∈ Finset.range (m + 1), q' ^ j * q ^ (m - j) := by
                have hgen : ∀ N : ℕ, q' ^ N - q ^ N =
                    (q' - q) * ∑ j ∈ Finset.range N, q' ^ j * q ^ (N - 1 - j) := by
                  intro N; induction N with
                  | zero => simp
                  | succ N ihN =>
                    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
                    have hshift : ∑ j ∈ Finset.range N, q' ^ j * q ^ (N - j) =
                        q * ∑ j ∈ Finset.range N, q' ^ j * q ^ (N - 1 - j) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j hj => ?_
                      have hjN : j < N := Finset.mem_range.mp hj
                      rw [show N - j = (N - 1 - j) + 1 by omega, pow_succ]; ring
                    rw [hshift, mul_add, ← mul_assoc, mul_comm (q' - q) q, mul_assoc, ← ihN,
                      pow_succ, pow_succ]; ring
                exact hgen (m + 1)
              rw [htel]
              have hsum_ge : ((m + 1 : ℕ) : ℝ) * q ^ m ≤ ∑ j ∈ Finset.range (m + 1), q' ^ j * q ^ (m - j) := by
                have h1 : ((m + 1 : ℕ) : ℝ) * q ^ m = ∑ _j ∈ Finset.range (m + 1), q ^ m := by simp
                rw [h1]
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hqpow : q ^ m = q ^ j * q ^ (m - j) := by rw [← pow_add, add_tsub_cancel_of_le hjm]
                rw [hqpow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_nn hq_lt_q'.le j) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ q' - q by linarith)
              linarith
            have hqpos : 0 < q' - q := by linarith
            have h1 : ((m + 1 : ℕ) : ℝ) * (q' - q) * q ^ m ≤ q' ^ (m + 1) := by
              linarith [pow_nonneg hq_nn (m + 1)]
            rw [one_div, mul_comm (q' - q)⁻¹, ← div_eq_mul_inv, le_div_iff₀ hqpos]
            linarith
        refine Summable.of_nonneg_of_le (fun m => by dsimp [u]; positivity) (fun m => ?_)
          ((summable_geometric_of_lt_one hq'_pos.le hq'_lt).mul_left ((C_β / r₁) * (1 / (q' - q))))
        dsimp [u]
        have := mul_le_mul_of_nonneg_left (hlin_q m) (show 0 ≤ C_β / r₁ by positivity)
        linarith
      have hd_tsum : HasDerivAt (fun w : ℂ => ∑' m : ℕ, w ^ m * L_coeff m S)
          (∑' m : ℕ, (m : ℂ) * t ^ (m - 1) * L_coeff m S) t := by
        refine hasDerivAt_tsum_of_isPreconnected (g := fun m w => w ^ m * L_coeff m S)
          (g' := fun m w => (m : ℂ) * w ^ (m - 1) * L_coeff m S)
          hu_summ Metric.isOpen_ball
          (convex_ball (0 : ℂ) r₂).isPreconnected (fun m w _ => ?_) (fun m w hw => ?_)
          (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) htr₂))
          (summable_of_ne_finset_zero (s := {0}) fun m hm => by
            have hm0 : m ≠ 0 := by simpa using hm
            rw [zero_pow hm0, zero_mul])
          (by simpa [Metric.mem_ball, dist_zero_right] using htr₂)
        · exact (hasDerivAt_pow m w).mul_const (L_coeff m S)
        · have hw' : ‖w‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          cases m with
          | zero => simp [u]
          | succ m =>
            simp only [Nat.add_sub_cancel, norm_mul, Complex.norm_natCast, norm_pow]
            dsimp [u]
            have h1 : r₁ ^ (m + 1) * ‖L_coeff (m + 1) S‖ ≤ C_β :=
              (hL_bd_r1 (m + 1)).trans (by
                have : (α / β) ^ (m + 1) ≤ 1 := pow_le_one₀ (div_nonneg hα_nn hβ_pos.le) ((div_le_one hβ_pos).mpr hα_lt_β.le)
                nlinarith)
            have h2 : ‖L_coeff (m + 1) S‖ ≤ C_β / r₁ ^ (m + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
            calc
              ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖L_coeff (m + 1) S‖
                  ≤ ((m + 1 : ℕ) : ℝ) * r₂ ^ m * (C_β / r₁ ^ (m + 1)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le m) (Nat.cast_nonneg _))
                      h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₂_nn m))
              _ = ((m + 1 : ℕ) : ℝ) * (C_β / r₁) * q ^ m := by
                    have halg : ∀ (a b c d : ℝ), a * b ^ m * (c / d ^ (m + 1)) = a * (c / d) * (b / d) ^ m := by
                      intro a b c d
                      rw [div_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
                    exact halg _ _ _ _
      have hd_eq : HasDerivAt F_L (∑' m : ℕ, (m : ℂ) * t ^ (m - 1) * L_coeff m S) t :=
        hd_tsum.congr_of_eventuallyEq (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using htr₂))
          fun w hw => ((hFL_series w (Metric.ball_subset_ball (by linarith) hw)).tsum_eq).symm)
      exact hd_eq.differentiableAt.differentiableWithinAt
    exact hdiff_L.analyticOnNhd Metric.isOpen_ball
  have hFR_anal : AnalyticOnNhd ℂ F_R (Metric.ball 0 (3 / 2 : ℝ)) := by
    have hdiff_R : DifferentiableOn ℂ F_R (Metric.ball 0 (3 / 2 : ℝ)) := by
      have hlog_diff : DifferentiableOn ℂ (fun t : ℂ => Matrix.trace (matLogOneAdd (t • S)))
          (Metric.ball 0 (3 / 2 : ℝ)) := by
        intro t ht
        have ht' : ‖t‖ < (3 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using ht
        let r₁ := (‖t‖ + (3 / 2 : ℝ)) / 2
        have htr₁ : ‖t‖ < r₁ := by dsimp [r₁]; linarith
        have hr₁_lt : r₁ < (3 / 2 : ℝ) := by dsimp [r₁]; linarith
        have hr₁S : r₁ * cMatOpNorm S < 1 / 2 := by nlinarith [cMatOpNorm_nonneg S]
        have hr₁_nn : 0 ≤ r₁ := le_trans (norm_nonneg t) htr₁.le
        have heq_on : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
            Matrix.trace (matLogOneAdd (w • S)) =
            ∑' m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * w ^ (m + 1) * Matrix.trace (S ^ (m + 1)) := by
          intro w hw
          have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hwS : cMatOpNorm (w • S) < 1 := by rw [cMatOpNorm_smul]; nlinarith [cMatOpNorm_nonneg S]
          rw [trace_matLogOneAdd (w • S) hwS]
          congr 1; funext m; rw [smul_pow, Matrix.trace_smul, smul_eq_mul]; ring
        let u : ℕ → ℝ := fun m => ((k : ℝ) * cMatOpNorm S) * (r₁ * cMatOpNorm S) ^ m
        have hu_summ : Summable u :=
          (summable_geometric_of_lt_one (mul_nonneg hr₁_nn (cMatOpNorm_nonneg S)) (by linarith)).mul_left _
        have hd_tsum : HasDerivAt
            (fun w : ℂ => ∑' m : ℕ, (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * w ^ (m + 1) * Matrix.trace (S ^ (m + 1)))
            (∑' m : ℕ, ((-1 : ℂ) ^ m) * t ^ m * Matrix.trace (S ^ (m + 1))) t := by
          refine hasDerivAt_tsum_of_isPreconnected
            (g := fun m w => (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * w ^ (m + 1) * Matrix.trace (S ^ (m + 1)))
            (g' := fun m w => ((-1 : ℂ) ^ m) * w ^ m * Matrix.trace (S ^ (m + 1)))
            hu_summ Metric.isOpen_ball
            (convex_ball (0 : ℂ) r₁).isPreconnected (fun m w _ => ?_) (fun m w hw => ?_)
            (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) htr₁))
            (by simp [zero_pow (Nat.succ_ne_zero _), summable_zero])
            (by simpa [Metric.mem_ball, dist_zero_right] using htr₁)
          · have h1 := ((hasDerivAt_pow (m + 1) w).const_mul (((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ))).mul_const
              (Matrix.trace (S ^ (m + 1)))
            convert h1 using 1
            have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            rw [Nat.add_sub_cancel]
            field_simp [hm_ne]
          · have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
            have htr : ‖Matrix.trace (S ^ (m + 1))‖ ≤ (k : ℝ) * cMatOpNorm S ^ (m + 1) := by
              unfold Matrix.trace Matrix.diag
              refine (norm_sum_le _ _).trans ?_
              calc
                ∑ i : Fin k, ‖(S ^ (m + 1)) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm (S ^ (m + 1)) :=
                  Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm _ i i
                _ = (k : ℝ) * cMatOpNorm (S ^ (m + 1)) := by simp
                _ ≤ (k : ℝ) * cMatOpNorm S ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le S _ (Nat.succ_pos m)) (by positivity)
            dsimp [u]
            calc
              ‖w‖ ^ m * ‖Matrix.trace (S ^ (m + 1))‖
                  ≤ r₁ ^ m * ((k : ℝ) * cMatOpNorm S ^ (m + 1)) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw'.le m) htr (norm_nonneg _) (by positivity)
              _ = (k : ℝ) * cMatOpNorm S * (r₁ * cMatOpNorm S) ^ m := by rw [pow_succ', mul_pow]; ring
        have hd_eq : HasDerivAt (fun w : ℂ => Matrix.trace (matLogOneAdd (w • S)))
            (∑' m : ℕ, ((-1 : ℂ) ^ m) * t ^ m * Matrix.trace (S ^ (m + 1))) t :=
          hd_tsum.congr_of_eventuallyEq (Filter.eventually_of_mem
            (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using htr₁)) heq_on)
        exact hd_eq.differentiableAt.differentiableWithinAt
      have hinv_diff : ∀ i j : Fin k, DifferentiableOn ℂ (fun t : ℂ => (1 + t • S)⁻¹ i j)
          (Metric.ball 0 (3 / 2 : ℝ)) := by
        intro i j t ht
        have ht' : ‖t‖ < (3 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using ht
        let r₁ := (‖t‖ + (3 / 2 : ℝ)) / 2
        have htr₁ : ‖t‖ < r₁ := by dsimp [r₁]; linarith
        have hr₁_lt : r₁ < (3 / 2 : ℝ) := by dsimp [r₁]; linarith
        have hr₁S : r₁ * cMatOpNorm S < 1 / 2 := by nlinarith [cMatOpNorm_nonneg S]
        have hr₁_nn : 0 ≤ r₁ := le_trans (norm_nonneg t) htr₁.le
        have heq_on : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
            (1 + w • S)⁻¹ i j = ∑' m : ℕ, ((-1 : ℂ) ^ m * w ^ m) * ((S ^ m) i j) := by
          intro w hw
          have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hwS : cMatOpNorm (w • S) < 1 := by rw [cMatOpNorm_smul]; nlinarith [cMatOpNorm_nonneg S]
          rw [inv_one_add_eq_neumann (w • S) hwS]
          have hneum_summ : Summable (fun m : ℕ => (-(w • S)) ^ m) := by
            refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
              (summable_geometric_of_lt_one (cMatOpNorm_nonneg (w • S)) hwS))
            by_cases hm : m = 0
            · subst hm; simp only [pow_zero]; exact cMatOpNorm_one_le
            · exact (cMatOpNorm_pow_le (-(w • S)) m (by omega)).trans (by rw [cMatOpNorm_neg])
          let evCLM : Matrix (Fin k) (Fin k) ℂ →L[ℂ] ℂ :=
            { toLinearMap := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              cont := (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ => by
                rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
                exact norm_entry_le_cMatOpNorm (M₁ - M₂) i j).continuous }
          have hmap := evCLM.map_tsum hneum_summ
          change (∑' m : ℕ, (-(w • S)) ^ m) i j = _
          rw [show (∑' m : ℕ, (-(w • S)) ^ m) i j = evCLM (∑' m : ℕ, (-(w • S)) ^ m) from rfl, hmap]
          congr 1; funext m
          change ((-(w • S)) ^ m) i j = _
          rw [show -(w • S) = (-w) • S by rw [neg_smul], smul_pow, neg_eq_neg_one_mul, mul_pow,
            Matrix.smul_apply, smul_eq_mul]
        let u : ℕ → ℝ := fun m => (m : ℝ) * cMatOpNorm S * (r₁ * cMatOpNorm S) ^ (m - 1)
        have hu_summ : Summable u := by
          have hgeom : Summable (fun m : ℕ => cMatOpNorm S * (2 * (r₁ * cMatOpNorm S)) ^ (m - 1)) := by
            have h1 : Summable (fun j : ℕ => cMatOpNorm S * (2 * (r₁ * cMatOpNorm S)) ^ j) :=
              (summable_geometric_of_lt_one (mul_nonneg (by norm_num) (mul_nonneg hr₁_nn (cMatOpNorm_nonneg S))) (by linarith)).mul_left _
            rw [← summable_nat_add_iff 1]; simpa using h1
          refine Summable.of_nonneg_of_le (fun m => by
            dsimp [u]
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cMatOpNorm_nonneg S))
              (pow_nonneg (mul_nonneg hr₁_nn (cMatOpNorm_nonneg S)) _)) (fun m => ?_) hgeom
          dsimp [u]
          cases m with
          | zero => simp; exact cMatOpNorm_nonneg S
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
              have hnat : m + 1 ≤ 2 ^ m := by
                induction m with
                | zero => norm_num
                | succ m ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
              exact_mod_cast hnat
            have hmul_eq : ((m + 1 : ℕ) : ℝ) * cMatOpNorm S * (r₁ * cMatOpNorm S) ^ m =
                cMatOpNorm S * (((m + 1 : ℕ) : ℝ) * (r₁ * cMatOpNorm S) ^ m) := by ring
            rw [hmul_eq, mul_pow (2 : ℝ) (r₁ * cMatOpNorm S) m]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm2 (pow_nonneg (mul_nonneg hr₁_nn (cMatOpNorm_nonneg S)) m))
              (cMatOpNorm_nonneg S)
        have hd_tsum : HasDerivAt
            (fun w : ℂ => ∑' m : ℕ, ((-1 : ℂ) ^ m * w ^ m) * ((S ^ m) i j))
            (∑' m : ℕ, ((-1 : ℂ) ^ m * ((m : ℂ) * t ^ (m - 1))) * ((S ^ m) i j)) t := by
          refine hasDerivAt_tsum_of_isPreconnected
            (g := fun (m : ℕ) (w : ℂ) => ((-1 : ℂ) ^ m * w ^ m) * ((S ^ m) i j))
            (g' := fun (m : ℕ) (w : ℂ) => ((-1 : ℂ) ^ m * ((m : ℂ) * w ^ (m - 1))) * ((S ^ m) i j))
            hu_summ Metric.isOpen_ball
            (convex_ball (0 : ℂ) r₁).isPreconnected (fun m w _ => ?_) (fun m w hw => ?_)
            (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) htr₁))
            (summable_of_ne_finset_zero (s := {0}) fun m hm => by
              have hm0 : m ≠ 0 := by simpa using hm
              rw [zero_pow hm0, mul_zero, zero_mul])
            (by simpa [Metric.mem_ball, dist_zero_right] using htr₁)
          · exact ((hasDerivAt_pow m w).const_mul ((-1 : ℂ) ^ m)).mul_const _
          · have hw' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            cases m with
            | zero => simp [u]
            | succ m =>
              simp only [Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                one_mul, Complex.norm_natCast]
              dsimp [u]
              have hent := (norm_entry_le_cMatOpNorm (S ^ (m + 1)) i j).trans
                (cMatOpNorm_pow_le S (m + 1) (Nat.succ_pos m))
              calc
                ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖(S ^ (m + 1)) i j‖
                    ≤ ((m + 1 : ℕ) : ℝ) * r₁ ^ m * cMatOpNorm S ^ (m + 1) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le m) (Nat.cast_nonneg _))
                        hent (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₁_nn m))
                _ = ((m + 1 : ℕ) : ℝ) * cMatOpNorm S * (r₁ * cMatOpNorm S) ^ m := by rw [pow_succ', mul_pow]; ring
        have hd_eq : HasDerivAt (fun w : ℂ => (1 + w • S)⁻¹ i j)
            (∑' m : ℕ, ((-1 : ℂ) ^ m * ((m : ℂ) * t ^ (m - 1))) * ((S ^ m) i j)) t :=
          hd_tsum.congr_of_eventuallyEq (Filter.eventually_of_mem
            (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using htr₁)) heq_on)
        exact hd_eq.differentiableAt.differentiableWithinAt
      have hdet_diff : DifferentiableOn ℂ (fun t : ℂ => detInvSqrtOneAdd (t • S)) (Metric.ball 0 (3 / 2 : ℝ)) :=
        (hlog_diff.const_mul (-(1 / 2 : ℂ))).cexp
      have hquad_diff : DifferentiableOn ℂ (fun t : ℂ =>
          Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, b i * ((1 + t • S)⁻¹ i j) * b j))
          (Metric.ball 0 (3 / 2 : ℝ)) := by
        refine (DifferentiableOn.const_mul ?_ (1 / 2 : ℂ)).cexp
        refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
        exact ((hinv_diff i j).const_mul (b i)).mul_const (b j)
      exact hdet_diff.mul hquad_diff
    exact hdiff_R.analyticOnNhd Metric.isOpen_ball
  have hev_eq : F_L =ᶠ[nhds 0] F_R := by
    let δ₀ : ℝ := min (1 / 2) ((2 * (1 + B_const) * (cMatOpNorm S + 1) + 1)⁻¹)
    have hδ₀_pos : 0 < δ₀ := by
      dsimp [δ₀]
      exact lt_min (by norm_num) (inv_pos.mpr (by nlinarith [cMatOpNorm_nonneg S, hB_pos]))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ₀_pos) fun t ht => ?_
    have ht' : ‖t‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have ht_r0 : t ∈ Metric.ball (0 : ℂ) (3 / 2 : ℝ) := by
      simp only [Metric.mem_ball, dist_zero_right]
      exact lt_trans ht' (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hL := (hFL_series t ht_r0).tsum_eq
    have hR := (hRHS_hasSum S t (lt_of_lt_of_le ht' (min_le_right _ _))).tsum_eq
    calc F_L t = ∑' m : ℕ, t ^ m * L_coeff m S := hL.symm
      _ = ∑' m : ℕ, t ^ m * R_coeff m S := by congr 1; funext m; rw [hLR_symm m S hS]
      _ = F_R t := hR
  have heq_on : Set.EqOn F_L F_R (Metric.ball 0 (3 / 2 : ℝ)) :=
    hFL_anal.eqOn_of_preconnected_of_eventuallyEq hFR_anal (convex_ball 0 (3 / 2 : ℝ)).isPreconnected
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 3 / 2)) hev_eq
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 2 : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have h1 := heq_on h1mem
  simpa [F_L, F_R, one_smul] using h1

set_option maxHeartbeats 800000 in
/-- **Monomial Gaussian Completion Identity**:
    for every tuple of coordinate indices `φ : Fin m → Fin k`,
    `E[(∏ r, (C Z)_{φ r}) exp(wᵀ C Z - ½ (C Z)ᵀ P (C Z))] = det(I + Ω P)^{-1/2} exp(½ wᵀ Γ w) E[∏ r, (μ + A_T Z)_{φ r}]`. -/
lemma gaussExp_monomial_completion {k : ℕ} (Ω C_fac A_T : Matrix (Fin k) (Fin k) ℂ)
    (hΩsym : Ωᵀ = Ω) (hC_fac : C_fac * C_facᵀ = Ω)
    {δ_cut : ℝ} (hδ_nn : 0 ≤ δ_cut) (hδ_lt : δ_cut < 1 / 16)
    (hΩ_op : cMatOpNorm Ω ≤ δ_cut) (hC_op : cMatOpNorm C_fac ^ 2 = cMatOpNorm Ω)
    (w : Fin k → ℂ) (hw : ∀ i, ‖w i‖ ≤ 2)
    (hA_fac : A_T * A_Tᵀ = (1 + Ω * Matrix.diagonal (fun i => w i ^ 2))⁻¹ * Ω) :
    let P_diag : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => w i ^ 2)
    let Γ : Matrix (Fin k) (Fin k) ℂ := (1 + Ω * P_diag)⁻¹ * Ω
    let μ : Fin k → ℂ := Γ.mulVec w
    ∀ (m : ℕ) (φ : Fin m → Fin k),
      gaussExp k (fun Z =>
        (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (φ r))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
      detInvSqrtOneAdd (Ω * P_diag) *
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z =>
        ∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))) := by
  intro P_diag Γ μ
  let S : Matrix (Fin k) (Fin k) ℂ := C_facᵀ * P_diag * C_fac
  have hP_tr : P_diagᵀ = P_diag := Matrix.diagonal_transpose _
  have hS_sym : Sᵀ = S := by
    dsimp [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP_tr, Matrix.mul_assoc]
  have hP_op : cMatOpNorm P_diag ≤ 4 :=
    cMatOpNorm_diagonal_le _ (by norm_num) fun i => by
      rw [norm_pow]; nlinarith [hw i, norm_nonneg (w i)]
  have hS_norm : cMatOpNorm S < 1 / 4 := by
    dsimp [S]
    calc
      cMatOpNorm (C_facᵀ * P_diag * C_fac)
          ≤ cMatOpNorm C_facᵀ * cMatOpNorm P_diag * cMatOpNorm C_fac :=
            (cMatOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (cMatOpNorm_mul_le _ _) (cMatOpNorm_nonneg _))
      _ = cMatOpNorm C_fac ^ 2 * cMatOpNorm P_diag := by rw [cMatOpNorm_transpose]; ring
      _ = cMatOpNorm Ω * cMatOpNorm P_diag := by rw [hC_op]
      _ ≤ δ_cut * 4 := mul_le_mul hΩ_op hP_op (cMatOpNorm_nonneg _) hδ_nn
      _ < 1 / 4 := by linarith
  have hΩP_norm : cMatOpNorm (Ω * P_diag) < 1 := by
    have h1 := (cMatOpNorm_mul_le Ω P_diag).trans (mul_le_mul hΩ_op hP_op (cMatOpNorm_nonneg _) hδ_nn)
    linarith
  have hdet_eq : detInvSqrtOneAdd S = detInvSqrtOneAdd (Ω * P_diag) := by
    have h1 : S = C_facᵀ * (P_diag * C_fac) := Matrix.mul_assoc _ _ _
    have h2 : (P_diag * C_fac) * C_facᵀ = P_diag * Ω := by rw [Matrix.mul_assoc, hC_fac]
    have hPΩ_norm : cMatOpNorm (P_diag * Ω) < 1 := by
      have := (cMatOpNorm_mul_le P_diag Ω).trans (mul_le_mul hP_op hΩ_op (cMatOpNorm_nonneg _) (by norm_num))
      linarith
    calc
      detInvSqrtOneAdd S = detInvSqrtOneAdd (C_facᵀ * (P_diag * C_fac)) := by rw [h1]
      _ = detInvSqrtOneAdd ((P_diag * C_fac) * C_facᵀ) :=
          detInvSqrtOneAdd_mul_comm C_facᵀ (P_diag * C_fac) (by rw [← h1]; linarith) (by rwa [h2])
      _ = detInvSqrtOneAdd (P_diag * Ω) := by rw [h2]
      _ = detInvSqrtOneAdd (Ω * P_diag) := detInvSqrtOneAdd_mul_comm P_diag Ω hPΩ_norm hΩP_norm
  have hCDCt : C_fac * (1 + S)⁻¹ * C_facᵀ = Γ := by
    have hdetS : IsUnit (1 + S).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_cMatOpNorm_lt_one S (by linarith))
    have hdetΩP : IsUnit (1 + Ω * P_diag).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_cMatOpNorm_lt_one _ hΩP_norm)
    have hleft : (1 + Ω * P_diag) * (C_fac * (1 + S)⁻¹ * C_facᵀ) = Ω := by
      have hcomm : (1 + Ω * P_diag) * C_fac = C_fac * (1 + S) := by
        dsimp [S]
        rw [add_mul, Matrix.one_mul, mul_add, Matrix.mul_one, ← hC_fac]
        simp only [Matrix.mul_assoc]
      calc
        (1 + Ω * P_diag) * (C_fac * (1 + S)⁻¹ * C_facᵀ)
            = ((1 + Ω * P_diag) * C_fac) * (1 + S)⁻¹ * C_facᵀ := by simp only [Matrix.mul_assoc]
        _ = (C_fac * (1 + S)) * (1 + S)⁻¹ * C_facᵀ := by rw [hcomm]
        _ = C_fac * ((1 + S) * (1 + S)⁻¹) * C_facᵀ := by simp only [Matrix.mul_assoc]
        _ = C_fac * C_facᵀ := by rw [Matrix.mul_nonsing_inv _ hdetS, Matrix.mul_one]
        _ = Ω := hC_fac
    calc
      C_fac * (1 + S)⁻¹ * C_facᵀ
          = ((1 + Ω * P_diag)⁻¹ * (1 + Ω * P_diag)) * (C_fac * (1 + S)⁻¹ * C_facᵀ) := by
            rw [Matrix.nonsing_inv_mul _ hdetΩP, Matrix.one_mul]
      _ = (1 + Ω * P_diag)⁻¹ * ((1 + Ω * P_diag) * (C_fac * (1 + S)⁻¹ * C_facᵀ)) :=
            Matrix.mul_assoc _ _ _
      _ = Γ := by rw [hleft]
  let L_w : ℝ := cVecNorm w * cMatOpNorm C_fac + 1
  have hL_w_pos : 0 < L_w := by dsimp [L_w]; nlinarith [cVecNorm_nonneg w, cMatOpNorm_nonneg C_fac]
  have hexp_wP_bound : ∀ Z : Fin k → ℝ,
      ‖Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
          (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))‖ ≤
      Real.exp ((1 / 8 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
    intro Z
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h1 : ‖∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ≤
        L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2) := by
      have hcs : ‖∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ≤
          cVecNorm w * cVecNorm (C_fac.mulVec (fun j => (Z j : ℂ))) := by
        refine (norm_sum_le _ _).trans ?_
        have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => ‖w i‖) (fun i => ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖)
        simpa only [norm_mul, cVecNorm, cVecNormSq] using h2
      have hzn : cVecNorm (fun l : Fin k => (Z l : ℂ)) = Real.sqrt (∑ l : Fin k, (Z l) ^ 2) := by
        unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun l _ => by simp
      have h2 := hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le C_fac _) (cVecNorm_nonneg w))
      rw [hzn] at h2
      dsimp [L_w]; nlinarith [Real.sqrt_nonneg (∑ l : Fin k, (Z l) ^ 2)]
    have h2 : ‖(1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
          (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)‖ ≤
        (1 / 8 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have h3 : ‖∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)‖ ≤
          4 * (cMatOpNorm Ω * ∑ i : Fin k, (Z i) ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ i : Fin k, ‖C_fac.mulVec (fun j => (Z j : ℂ)) i *
              P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i‖
              ≤ ∑ i : Fin k, 4 * ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                simp only [P_diag, Matrix.mulVec_diagonal, norm_mul, norm_pow]
                have hwi : ‖w i‖ ^ 2 ≤ 4 := by nlinarith [hw i, norm_nonneg (w i)]
                nlinarith [sq_nonneg ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖]
          _ = 4 * cVecNorm (C_fac.mulVec (fun j => (Z j : ℂ))) ^ 2 := by
                rw [← Finset.mul_sum, cVecNorm_sq]; rfl
          _ ≤ 4 * (cMatOpNorm C_fac * cVecNorm (fun j => (Z j : ℂ))) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (cVecNorm_nonneg _) (cVecNorm_mulVec_le C_fac _) 2) (by norm_num)
          _ = 4 * (cMatOpNorm Ω * ∑ i : Fin k, (Z i) ^ 2) := by
                rw [mul_pow, hC_op, cVecNorm_sq]; unfold cVecNormSq
                congr 2; refine Finset.sum_congr rfl fun i _ => by simp
      have h4 : 4 * (cMatOpNorm Ω * ∑ i : Fin k, (Z i) ^ 2) ≤ (1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 := by
        have : 4 * cMatOpNorm Ω ≤ 1 / 4 := by linarith
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i)]
      linarith
    linarith
  -- Step 1: Linear-power completion identity for all m and all a : Fin k → ℂ!
  have hpow_linear : ∀ (m : ℕ) (a : Fin k → ℂ),
      gaussExp k (fun Z =>
        (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ m *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
      detInvSqrtOneAdd (Ω * P_diag) *
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z =>
        (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) ^ m) := by
    intro m a
    have hmgf_eq : ∀ t : ℝ,
        gaussExp k (fun Z =>
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i))) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
        detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z =>
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))) := by
      intro t
      let b1 : Fin k → ℂ := C_facᵀ.mulVec (fun i => w i + (t : ℂ) * a i)
      have h1 := gaussExp_quad_complex S hS_sym hS_norm b1
      have hlhs1 : ∀ Z : Fin k → ℝ,
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i))) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) =
          Complex.exp ((∑ i : Fin k, b1 i * (Z i : ℂ)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * S i j * (Z j : ℂ)) := by
        intro Z
        rw [← Complex.exp_add]; congr 1
        have hlin : (t : ℂ) * (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) +
            (∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) =
            ∑ i : Fin k, b1 i * (Z i : ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          simp only [b1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hqd : (∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) =
            ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * S i j * (Z j : ℂ) := by
          have hdot1 : dotProduct (fun i => (Z i : ℂ)) (S.mulVec (fun j => (Z j : ℂ))) =
              dotProduct (C_fac.mulVec (fun j => (Z j : ℂ))) (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ)))) := by
            dsimp [S]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
          have hdot2 : dotProduct (fun i => (Z i : ℂ)) (S.mulVec (fun j => (Z j : ℂ))) =
              ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * S i j * (Z j : ℂ) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [← hdot2, hdot1]; rfl
        rw [hqd]; linear_combination hlin
      simp_rw [hlhs1]
      rw [h1, hdet_eq]
      let b2 : Fin k → ℂ := A_Tᵀ.mulVec (fun i => (t : ℂ) * a i)
      have h0 : (0 : Matrix (Fin k) (Fin k) ℂ)ᵀ = 0 := Matrix.transpose_zero
      have h0n : cMatOpNorm (0 : Matrix (Fin k) (Fin k) ℂ) < 1 / 4 := by rw [cMatOpNorm_zero]; norm_num
      have h2 := gaussExp_quad_complex (0 : Matrix (Fin k) (Fin k) ℂ) h0 h0n b2
      have hdet0 : detInvSqrtOneAdd (0 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
        unfold detInvSqrtOneAdd
        rw [trace_matLogOneAdd 0 (by rw [cMatOpNorm_zero]; norm_num)]
        simp [zero_pow (Nat.succ_ne_zero _)]
      have hinv0 : (1 + (0 : Matrix (Fin k) (Fin k) ℂ))⁻¹ = 1 := by simp
      rw [hdet0, one_mul, hinv0] at h2
      have hrhs_gauss : gaussExp k (fun Z =>
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))) =
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * μ i) +
            (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ∑ i : Fin k, a i * (Γ.mulVec a i)) := by
        have hsplit : ∀ Z : Fin k → ℝ,
            Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i))) =
            Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * μ i)) *
            Complex.exp ((∑ i : Fin k, b2 i * (Z i : ℂ)) -
              (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * ((0 : Matrix (Fin k) (Fin k) ℂ) i j) * (Z j : ℂ)) := by
          intro Z
          rw [← Complex.exp_add]; congr 1
          simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
          have hlin2 : (t : ℂ) * (∑ i : Fin k, a i * (A_T.mulVec (fun j => (Z j : ℂ)) i)) =
              ∑ i : Fin k, b2 i * (Z i : ℂ) := by
            simp only [b2, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [← hlin2, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hsplit]
        have hpull : gaussExp k (fun Z => Complex.exp ((t : ℂ) * ∑ i : Fin k, a i * μ i) *
            Complex.exp ((∑ i : Fin k, b2 i * (Z i : ℂ)) -
              (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * ((0 : Matrix (Fin k) (Fin k) ℂ) i j) * (Z j : ℂ))) =
            Complex.exp ((t : ℂ) * ∑ i : Fin k, a i * μ i) *
            gaussExp k (fun Z => Complex.exp ((∑ i : Fin k, b2 i * (Z i : ℂ)) -
              (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, (Z i : ℂ) * ((0 : Matrix (Fin k) (Fin k) ℂ) i j) * (Z j : ℂ))) := by
          unfold gaussExp; simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul]; ring
        rw [hpull, h2, ← Complex.exp_add]; congr 1; congr 1
        have hq2 : (∑ i : Fin k, ∑ j : Fin k, b2 i * ((1 : Matrix (Fin k) (Fin k) ℂ) i j) * b2 j) =
            (t : ℂ) ^ 2 * ∑ i : Fin k, a i * (Γ.mulVec a i) := by
          have h1 : (∑ i : Fin k, ∑ j : Fin k, b2 i * ((1 : Matrix (Fin k) (Fin k) ℂ) i j) * b2 j) =
              dotProduct b2 b2 := by
            unfold dotProduct
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h1]
          have h2' : dotProduct b2 b2 =
              dotProduct (fun i => (t : ℂ) * a i) ((A_T * A_Tᵀ).mulVec (fun i => (t : ℂ) * a i)) := by
            dsimp [b2]
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
          rw [h2', hA_fac]
          change dotProduct (fun i => (t : ℂ) * a i) (Γ.mulVec (fun i => (t : ℂ) * a i)) = _
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hq2]; ring
      rw [hrhs_gauss, mul_assoc, ← Complex.exp_add]
      congr 1; congr 1
      have hΓ_sym : Γᵀ = Γ := (lemma_3_1_part_i Ω hΩsym hδ_nn hδ_lt hΩ_op w hw).2.1
      have hq1 : (∑ i : Fin k, ∑ j : Fin k, b1 i * ((1 + S)⁻¹ i j) * b1 j) =
          dotProduct (fun i => w i + (t : ℂ) * a i) (Γ.mulVec (fun i => w i + (t : ℂ) * a i)) := by
        have h1 : (∑ i : Fin k, ∑ j : Fin k, b1 i * ((1 + S)⁻¹ i j) * b1 j) =
            dotProduct b1 ((1 + S)⁻¹.mulVec b1) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; dsimp [b1]
        have hstep1 : dotProduct (C_facᵀ.mulVec (fun i => w i + (t : ℂ) * a i))
            ((1 + S)⁻¹.mulVec (C_facᵀ.mulVec (fun i => w i + (t : ℂ) * a i))) =
            dotProduct (fun i => w i + (t : ℂ) * a i)
              ((C_fac * (1 + S)⁻¹ * C_facᵀ).mulVec (fun i => w i + (t : ℂ) * a i)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            dotProduct_comm]
        rw [hstep1, hCDCt]
      rw [hq1]
      have hΓ_expand : dotProduct (fun i => w i + (t : ℂ) * a i) (Γ.mulVec (fun i => w i + (t : ℂ) * a i)) =
          (∑ i : Fin k, w i * (Γ.mulVec w i)) +
          2 * (t : ℂ) * (∑ i : Fin k, a i * μ i) +
          (t : ℂ) ^ 2 * (∑ i : Fin k, a i * (Γ.mulVec a i)) := by
        have hsym_dot : dotProduct w (Γ.mulVec a) = dotProduct a (Γ.mulVec w) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΓ_sym, dotProduct_comm]
        have hlin : Γ.mulVec (fun i => w i + (t : ℂ) * a i) = Γ.mulVec w + (t : ℂ) • Γ.mulVec a := by
          have : (fun i => w i + (t : ℂ) * a i) = w + (t : ℂ) • a := funext fun _ => rfl
          rw [this, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [hlin]
        have : (fun i => w i + (t : ℂ) * a i) = w + (t : ℂ) • a := funext fun _ => rfl
        rw [this, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hsym_dot]
        change (∑ i, w i * Γ.mulVec w i) + (t : ℂ) * (∑ i, a i * μ i) +
          ((t : ℂ) * (∑ i, a i * μ i) + (t : ℂ) * ((t : ℂ) * (∑ i, a i * Γ.mulVec a i))) = _
        ring
      rw [hΓ_expand]; ring
    let aL : ℕ → ℂ := fun j => ((j.factorial : ℂ)⁻¹) * gaussExp k (fun Z =>
      (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
      Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
          (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)))
    let aR : ℕ → ℂ := fun j => ((j.factorial : ℂ)⁻¹) *
      (detInvSqrtOneAdd (Ω * P_diag) * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z => (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j))
    let L_a : ℝ := cVecNorm a * (cMatOpNorm C_fac + cMatOpNorm A_T) + cVecNorm a * cVecNorm μ + 1
    have hL_a_pos : 0 < L_a := by
      dsimp [L_a]
      nlinarith [cVecNorm_nonneg a, cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ]
    have hdom_CZ : ∀ Z : Fin k → ℝ,
        ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1) := by
      intro Z
      have hcs : ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          cVecNorm a * cVecNorm (C_fac.mulVec (fun l => (Z l : ℂ))) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i : Fin k => ‖a i‖) (fun i : Fin k => ‖C_fac.mulVec (fun l => (Z l : ℂ)) i‖)
        simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
      have hzn : cVecNorm (fun l : Fin k => (Z l : ℂ)) = Real.sqrt (∑ l : Fin k, (Z l) ^ 2) := by
        unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun l _ => by simp
      have h1 := hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le C_fac _) (cVecNorm_nonneg a))
      rw [hzn] at h1
      dsimp [L_a]
      have hnonneg1 : 0 ≤ cVecNorm a * cMatOpNorm C_fac := mul_nonneg (cVecNorm_nonneg a) (cMatOpNorm_nonneg C_fac)
      have hnonneg2 : 0 ≤ cVecNorm a * cMatOpNorm A_T := mul_nonneg (cVecNorm_nonneg a) (cMatOpNorm_nonneg A_T)
      have hnonneg3 : 0 ≤ cVecNorm a * cVecNorm μ := mul_nonneg (cVecNorm_nonneg a) (cVecNorm_nonneg μ)
      nlinarith [Real.sqrt_nonneg (∑ l : Fin k, (Z l) ^ 2)]
    have hdom_AZ : ∀ Z : Fin k → ℝ,
        ‖∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1) := by
      intro Z
      have hsplit : (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) =
          (∑ i : Fin k, a i * μ i) + (∑ i : Fin k, a i * (A_T.mulVec (fun l => (Z l : ℂ)) i)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      have hcs1 : ‖∑ i : Fin k, a i * μ i‖ ≤ cVecNorm a * cVecNorm μ := by
        refine (norm_sum_le _ _).trans ?_
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖μ i‖)
        simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
      have hcs2 : ‖∑ i : Fin k, a i * (A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          cVecNorm a * (cMatOpNorm A_T * Real.sqrt (∑ l : Fin k, (Z l) ^ 2)) := by
        have h1 : ‖∑ i : Fin k, a i * (A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
            cVecNorm a * cVecNorm (A_T.mulVec (fun l => (Z l : ℂ))) := by
          refine (norm_sum_le _ _).trans ?_
          have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i => ‖a i‖) (fun i => ‖A_T.mulVec (fun l => (Z l : ℂ)) i‖)
          simpa only [norm_mul, cVecNorm, cVecNormSq] using h2
        have hzn : cVecNorm (fun l : Fin k => (Z l : ℂ)) = Real.sqrt (∑ l : Fin k, (Z l) ^ 2) := by
          unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun l _ => by simp
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le A_T _) (cVecNorm_nonneg a))
        rwa [hzn] at h2
      have hadd := (norm_add_le _ _).trans (add_le_add hcs1 hcs2)
      dsimp [L_a]
      have hnonneg1 : 0 ≤ cVecNorm a * cMatOpNorm C_fac := mul_nonneg (cVecNorm_nonneg a) (cMatOpNorm_nonneg C_fac)
      have hnonneg2 : 0 ≤ cVecNorm a * cMatOpNorm A_T := mul_nonneg (cVecNorm_nonneg a) (cMatOpNorm_nonneg A_T)
      have hnonneg3 : 0 ≤ cVecNorm a * cVecNorm μ := mul_nonneg (cVecNorm_nonneg a) (cVecNorm_nonneg μ)
      nlinarith [Real.sqrt_nonneg (∑ l : Fin k, (Z l) ^ 2)]
    let g_all : (Fin k → ℝ) → ℝ := fun Z =>
      Real.exp L_a * Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) +
        (L_w + L_a) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2))
    have hg_all_int : Integrable g_all volume :=
      (integrable_exp_neg_quad_add_lin (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    let C_ser : ℝ := (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_all Z) *
      (1 + ‖detInvSqrtOneAdd (Ω * P_diag) * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i))‖)
    have hC_ser_nn : 0 ≤ C_ser := by
      dsimp [C_ser]
      exact mul_nonneg (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun Z => by dsimp [g_all]; positivity))
        (by positivity)
    have haL_bd : ∀ j : ℕ, ‖aL j‖ ≤ C_ser * (1 : ℝ) ^ j := by
      intro j; rw [one_pow, mul_one]
      dsimp [aL, gaussExp]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hpt : ∀ Z : Fin k → ℝ,
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
              (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_all Z := by
        intro Z
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : ((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
            Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
          have ha1 := Real.pow_div_factorial_le_exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))
            (mul_nonneg hL_a_pos.le (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) j
          have ha2 : ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
              (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j :=
            pow_le_pow_left₀ (norm_nonneg _) (hdom_CZ Z) j
          calc
            ((j.factorial : ℝ)⁻¹) * ‖_‖ ^ j
                ≤ ((j.factorial : ℝ)⁻¹) * (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j :=
                  mul_le_mul_of_nonneg_left ha2 (by positivity)
            _ = (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j / (j.factorial : ℝ) := by
                  rw [div_eq_mul_inv]; ring
            _ ≤ _ := ha1
        calc
          _ = (((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j) *
              ‖Complex.exp _‖ * Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by ring
          _ ≤ Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) *
              Real.exp ((1 / 8 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 (hexp_wP_bound Z) (norm_nonneg _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
          _ ≤ g_all Z := by
            dsimp [g_all]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i)]
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hint_j : Integrable (fun Z : Fin k → ℝ =>
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖) volume :=
        Integrable.mono' hg_all_int (continuous_const.mul hcont.norm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact hpt Z)
      have hint_le : ((j.factorial : ℝ)⁻¹) * ‖∫ Z : Fin k → ℝ,
          (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ ∫ Z, g_all Z := by
        calc
          ((j.factorial : ℝ)⁻¹) * ‖∫ Z : Fin k → ℝ,
              (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖
              ≤ ((j.factorial : ℝ)⁻¹) * ∫ Z : Fin k → ℝ, ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
                  Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                    (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                      (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
                  (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
          _ = ∫ Z : Fin k → ℝ, ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
                  Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                    (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                      (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
                  (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ := (MeasureTheory.integral_const_mul _ _).symm
          _ ≤ ∫ Z, g_all Z := MeasureTheory.integral_mono hint_j hg_all_int hpt
      have hstep := mul_le_mul_of_nonneg_left hint_le (show (0 : ℝ) ≤ (2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) by positivity)
      rw [← mul_assoc, mul_comm ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2)), mul_assoc] at hstep
      refine hstep.trans ?_
      dsimp [C_ser]
      have hnn : 0 ≤ ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_all Z :=
        mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun Z => by dsimp [g_all]; positivity)
      nlinarith [norm_nonneg (detInvSqrtOneAdd (Ω * P_diag) * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)))]
    have haR_bd : ∀ j : ℕ, ‖aR j‖ ≤ C_ser * (1 : ℝ) ^ j := by
      intro j; rw [one_pow, mul_one]
      dsimp [aR, gaussExp]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hpt : ∀ Z : Fin k → ℝ,
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_all Z := by
        intro Z
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : ((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
            Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
          have ha1 := Real.pow_div_factorial_le_exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))
            (mul_nonneg hL_a_pos.le (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) j
          have ha2 : ‖∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
              (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j :=
            pow_le_pow_left₀ (norm_nonneg _) (hdom_AZ Z) j
          calc
            ((j.factorial : ℝ)⁻¹) * ‖_‖ ^ j
                ≤ ((j.factorial : ℝ)⁻¹) * (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j :=
                  mul_le_mul_of_nonneg_left ha2 (by positivity)
            _ = (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j / (j.factorial : ℝ) := by
                  rw [div_eq_mul_inv]; ring
            _ ≤ _ := ha1
        calc
          _ = (((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by ring
          _ ≤ Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ g_all Z := by
            dsimp [g_all]
            rw [← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i),
              Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hint_j : Integrable (fun Z : Fin k → ℝ =>
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖) volume :=
        Integrable.mono' hg_all_int (continuous_const.mul hcont.norm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact hpt Z)
      have hint_le : ((j.factorial : ℝ)⁻¹) * ‖∫ Z : Fin k → ℝ,
          (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ ∫ Z, g_all Z := by
        calc
          ((j.factorial : ℝ)⁻¹) * ‖∫ Z : Fin k → ℝ,
              (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖
              ≤ ((j.factorial : ℝ)⁻¹) * ∫ Z : Fin k → ℝ, ‖(∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
                  (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
          _ = ∫ Z : Fin k → ℝ, ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
                  (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ := (MeasureTheory.integral_const_mul _ _).symm
          _ ≤ ∫ Z, g_all Z := MeasureTheory.integral_mono hint_j hg_all_int hpt
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_le (show (0 : ℝ) ≤ (2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) by positivity))
        (norm_nonneg (detInvSqrtOneAdd (Ω * P_diag) * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i))))
      have hstep' : ((j.factorial : ℝ)⁻¹) * (‖detInvSqrtOneAdd (Ω * P_diag) *
            Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i))‖ *
            (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ‖∫ Z : Fin k → ℝ,
              (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖)) ≤
          ‖detInvSqrtOneAdd (Ω * P_diag) *
            Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i))‖ *
            (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_all Z) := by
        linarith
      rw [norm_mul] at hstep'
      refine hstep'.trans ?_
      dsimp [C_ser]
      rw [norm_mul]
      have hnn : 0 ≤ ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_all Z :=
        mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun Z => by dsimp [g_all]; positivity)
      nlinarith [norm_nonneg (detInvSqrtOneAdd (Ω * P_diag)), norm_nonneg (Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)))]
    have hcoeff_eq : aL m = aR m := by
      refine power_series_coeff_eq (δ := 1 / 2) (R := 1) (by norm_num) hC_ser_nn zero_le_one (by norm_num)
        haL_bd haR_bd (fun t ht0 ht1 => ?_) m
      have hL_sum : ∑' j : ℕ, (t : ℂ) ^ j * aL j = gaussExp k (fun Z =>
          Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i))) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) := by
        have hsumm_L : Summable (fun j : ℕ => ‖(t : ℂ) ^ j * aL j‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
            ((summable_geometric_of_lt_one ht0.le (by linarith)).mul_left C_ser)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          calc t ^ j * ‖aL j‖ ≤ t ^ j * (C_ser * 1 ^ j) := mul_le_mul_of_nonneg_left (haL_bd j) (by positivity)
            _ = C_ser * t ^ j := by rw [one_pow, mul_one, mul_comm]
        apply HasSum.tsum_eq
        rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_L]
        have hdom_N : ∀ (N : ℕ) (Z : Fin k → ℝ),
            ‖(∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
              (j.factorial : ℂ)) *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_all Z := by
          intro N Z
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have h1 : ‖∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
              (j.factorial : ℂ)‖ ≤ Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
            refine (norm_sum_le _ _).trans ?_
            have h2 : ∑ j ∈ Finset.range N,
                ‖((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)‖ =
                ∑ j ∈ Finset.range N, ‖(t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j /
                  (j.factorial : ℝ) := Finset.sum_congr rfl fun j _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
            rw [h2]
            refine (Real.sum_le_exp_of_nonneg (norm_nonneg _) N).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            have hle := hdom_CZ Z
            nlinarith [norm_nonneg (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i))]
          calc
            _ ≤ Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) *
                Real.exp ((1 / 8 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 (hexp_wP_bound Z) (norm_nonneg _) (Real.exp_pos _).le)
                (Real.exp_pos _).le
            _ ≤ g_all Z := by
              dsimp [g_all]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i)]
        have htend := MeasureTheory.tendsto_integral_of_dominated_convergence g_all
          (fun N => (by simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous _).aestronglyMeasurable)
          hg_all_int (fun N => Filter.Eventually.of_forall (hdom_N N)) (Filter.Eventually.of_forall fun Z => by
            have hser : Filter.Tendsto (fun N : ℕ =>
                ∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                  (j.factorial : ℂ)) Filter.atTop
                (nhds (Complex.exp ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)))) := by
              rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
              exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _).of_norm.hasSum.tendsto_sum_nat
            exact (hser.mul_const _).mul_const _)
        have hterm_int : ∀ j : ℕ, Integrable (fun Z : Fin k → ℝ =>
            (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
              (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
          intro j
          have hcont : Continuous (fun Z : Fin k → ℝ =>
              (∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
            simp only [Matrix.mulVec, dotProduct]; fun_prop
          refine Integrable.mono' (hg_all_int.const_mul (j.factorial : ℝ)) hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun Z => ?_)
          have h1 := (Real.pow_div_factorial_le_exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))
            (mul_nonneg hL_a_pos.le (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) j)
          have h2 : ‖∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
              (j.factorial : ℝ) * Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
            have h1' : (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j ≤
                Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) * (j.factorial : ℝ) :=
              (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp h1
            rw [mul_comm (Real.exp _)] at h1'
            exact (pow_le_pow_left₀ (norm_nonneg _) (hdom_CZ Z) j).trans h1'
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          calc
            _ ≤ ((j.factorial : ℝ) * Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))) *
                Real.exp ((1 / 8 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
                Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h2 (hexp_wP_bound Z) (norm_nonneg _) (by positivity))
                (Real.exp_pos _).le
            _ ≤ (j.factorial : ℝ) * g_all Z := by
              dsimp [g_all]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i)]
        have hrew : ∀ N : ℕ, ∑ j ∈ Finset.range N, (t : ℂ) ^ j * aL j =
            (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            ∫ Z : Fin k → ℝ,
              (∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                (j.factorial : ℂ)) *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ) := by
          intro N
          have hdist : (fun Z : Fin k → ℝ =>
              (∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                (j.factorial : ℂ)) *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
            fun Z => ∑ j ∈ Finset.range N, ((t : ℂ) ^ j * ((j.factorial : ℂ)⁻¹)) *
              ((∑ i : Fin k, a i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun l => (Z l : ℂ)) i)) -
                (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun l => (Z l : ℂ)) i) *
                  (P_diag.mulVec (C_fac.mulVec (fun l => (Z l : ℂ))) i)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
            funext Z; rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, div_eq_mul_inv]; ring
          rw [hdist, MeasureTheory.integral_finsetSum _ fun j _ => (hterm_int j).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MeasureTheory.integral_const_mul]; dsimp [aL, gaussExp]; ring
        simp_rw [hrew]
        exact htend.const_mul _
      have hR_sum : ∑' j : ℕ, (t : ℂ) ^ j * aR j =
          detInvSqrtOneAdd (Ω * P_diag) *
          Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
          gaussExp k (fun Z =>
            Complex.exp ((t : ℂ) * (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))) := by
        have hsumm_R : Summable (fun j : ℕ => ‖(t : ℂ) ^ j * aR j‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
            ((summable_geometric_of_lt_one ht0.le (by linarith)).mul_left C_ser)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          calc t ^ j * ‖aR j‖ ≤ t ^ j * (C_ser * 1 ^ j) := mul_le_mul_of_nonneg_left (haR_bd j) (by positivity)
            _ = C_ser * t ^ j := by rw [one_pow, mul_one, mul_comm]
        apply HasSum.tsum_eq
        rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_R]
        have hdom_N : ∀ (N : ℕ) (Z : Fin k → ℝ),
            ‖(∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
              (j.factorial : ℂ)) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_all Z := by
          intro N Z
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have h1 : ‖∑ j ∈ Finset.range N,
              ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)‖ ≤
              Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
            refine (norm_sum_le _ _).trans ?_
            have h2 : ∑ j ∈ Finset.range N,
                ‖((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)‖ =
                ∑ j ∈ Finset.range N, ‖(t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j /
                  (j.factorial : ℝ) := Finset.sum_congr rfl fun j _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
            rw [h2]
            refine (Real.sum_le_exp_of_nonneg (norm_nonneg _) N).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            have hle := hdom_AZ Z
            nlinarith [norm_nonneg (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i))]
          calc
            _ ≤ Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) *
                Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ ≤ g_all Z := by
              dsimp [g_all]; rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i),
                Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
        have htend := MeasureTheory.tendsto_integral_of_dominated_convergence g_all
          (fun N => (by simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous _).aestronglyMeasurable)
          hg_all_int (fun N => Filter.Eventually.of_forall (hdom_N N)) (Filter.Eventually.of_forall fun Z => by
            have hser : Filter.Tendsto (fun N : ℕ =>
                ∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                  (j.factorial : ℂ)) Filter.atTop
                (nhds (Complex.exp ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)))) := by
              rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
              exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _).of_norm.hasSum.tendsto_sum_nat
            exact hser.mul_const _)
        have hterm_int : ∀ j : ℕ, Integrable (fun Z : Fin k → ℝ =>
            (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
          intro j
          have hcont : Continuous (fun Z : Fin k → ℝ =>
              (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
            simp only [Matrix.mulVec, dotProduct]; fun_prop
          refine Integrable.mono' (hg_all_int.const_mul (j.factorial : ℝ)) hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun Z => ?_)
          have h1 := Real.pow_div_factorial_le_exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))
            (mul_nonneg hL_a_pos.le (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) j
          have h2 : ‖∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
              (j.factorial : ℝ) * Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
            have h1' : (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ j ≤
                Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) * (j.factorial : ℝ) :=
              (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp h1
            rw [mul_comm (Real.exp _)] at h1'
            exact (pow_le_pow_left₀ (norm_nonneg _) (hdom_AZ Z) j).trans h1'
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          calc
            _ ≤ ((j.factorial : ℝ) * Real.exp (L_a * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))) *
                Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ ≤ (j.factorial : ℝ) * g_all Z := by
              dsimp [g_all]; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i),
                Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
        have hrew : ∀ N : ℕ, ∑ j ∈ Finset.range N, (t : ℂ) ^ j * aR j =
            (detInvSqrtOneAdd (Ω * P_diag) *
              Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
              (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
            ∫ Z : Fin k → ℝ,
              (∑ j ∈ Finset.range N,
                ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ) := by
          intro N
          have hdist : (fun Z : Fin k → ℝ =>
              (∑ j ∈ Finset.range N,
                ((t : ℂ) * ∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)) *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
            fun Z => ∑ j ∈ Finset.range N, ((t : ℂ) ^ j * ((j.factorial : ℂ)⁻¹)) *
              ((∑ i : Fin k, a i * (μ i + A_T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
            funext Z; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, div_eq_mul_inv]; ring
          rw [hdist, MeasureTheory.integral_finsetSum _ fun j _ => (hterm_int j).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MeasureTheory.integral_const_mul]; dsimp [aR, gaussExp]; ring
        simp_rw [hrew]
        have htend' := htend.const_mul (detInvSqrtOneAdd (Ω * P_diag) *
          Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
          (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ))
        simpa [gaussExp, mul_assoc] using htend'
      rw [hL_sum, hR_sum, hmgf_eq t]
    have hfac_ne : ((m.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    dsimp [aL, aR] at hcoeff_eq
    exact mul_left_cancel₀ hfac_ne hcoeff_eq
  -- Step 2: Extract EVERY monomial φ : Fin m → Fin k from hpow_linear via mvPoly_eq_zero_of_real_ball!
  intro m φ
  let E_L : (Fin m → Fin k) → ℂ := fun ψ =>
    gaussExp k (fun Z =>
      (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
      Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
          (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)))
  let E_R : (Fin m → Fin k) → ℂ := fun ψ =>
    detInvSqrtOneAdd (Ω * P_diag) *
    Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
    gaussExp k (fun Z =>
      ∏ r : Fin m, (μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r)))
  let P_diff : MvPolynomial (Fin k) ℂ :=
    ∑ ψ : Fin m → Fin k, MvPolynomial.C (E_L ψ - E_R ψ) * ∏ r : Fin m, MvPolynomial.X (ψ r)
  have hP_eval : ∀ a : Fin k → ℂ, MvPolynomial.eval a P_diff = 0 := by
    intro a
    have hexp_pow : ∀ x : Fin k → ℂ, (∑ i : Fin k, a i * x i) ^ m =
        ∑ ψ : Fin m → Fin k, (∏ r : Fin m, a (ψ r)) * (∏ r : Fin m, x (ψ r)) := fun x => by
      calc (∑ i : Fin k, a i * x i) ^ m
          = ∏ _r : Fin m, ∑ i : Fin k, a i * x i := by simp
        _ = ∑ ψ : Fin m → Fin k, ∏ r : Fin m, (a (ψ r) * x (ψ r)) := Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun ψ _ => Finset.prod_mul_distrib
    let M_mon : ℝ := cMatOpNorm C_fac + cMatOpNorm A_T + cVecNorm μ + 1
    have hM_mon_pos : 0 < M_mon := by
      dsimp [M_mon]; linarith [cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ]
    have hmon_L_int : ∀ ψ : Fin m → Fin k, Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
      intro ψ
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 4) (L := L_w + M_mon)
          (by norm_num)).const_mul ((m.factorial : ℝ) * Real.exp M_mon))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
      rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hcoord : ∀ r : Fin m, ‖C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤
          M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1) := by
        intro r
        have h1 : ‖C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤ cVecNorm (C_fac.mulVec (fun i => (Z i : ℂ))) := by
          unfold cVecNorm cVecNormSq
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have hzn : cVecNorm (fun i : Fin k => (Z i : ℂ)) = Real.sqrt (∑ i : Fin k, (Z i) ^ 2) := by
          unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun i _ => by simp
        have h2 := h1.trans (cVecNorm_mulVec_le C_fac _)
        rw [hzn] at h2
        dsimp [M_mon]
        nlinarith [cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ,
          Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
      have hprod_le : ∏ r : Fin m, ‖C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤
          (m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
        have h1' : (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ m ≤
            Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) * (m.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
            (Real.pow_div_factorial_le_exp _ (mul_nonneg hM_mon_pos.le
              (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) m)
        rw [mul_comm (Real.exp _)] at h1'
        calc
          ∏ r : Fin m, ‖C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)‖
              ≤ ∏ _r : Fin m, (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
                gcongr with r _; exact hcoord r
          _ = (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ m := by simp
          _ ≤ (m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := h1'
      calc
        _ ≤ ((m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))) *
            Real.exp ((1 / 8 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_w * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hprod_le (hexp_wP_bound Z) (norm_nonneg _) (by positivity))
            (Real.exp_pos _).le
        _ ≤ (m.factorial : ℝ) * Real.exp M_mon *
            Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) +
              (L_w + M_mon) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i)]
    have hmon_R_int : ∀ ψ : Fin m → Fin k, Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin m, (μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
      intro ψ
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin m, (μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 4) (L := L_w + M_mon)
          (by norm_num)).const_mul ((m.factorial : ℝ) * Real.exp M_mon))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hcoord : ∀ r : Fin m, ‖μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤
          M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1) := by
        intro r
        have h1 : ‖μ (ψ r)‖ ≤ cVecNorm μ := by
          unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖μ i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have h2 : ‖A_T.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤ cVecNorm (A_T.mulVec (fun i => (Z i : ℂ))) := by
          unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖A_T.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have hzn : cVecNorm (fun i : Fin k => (Z i : ℂ)) = Real.sqrt (∑ i : Fin k, (Z i) ^ 2) := by
          unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun i _ => by simp
        have h3 := h2.trans (cVecNorm_mulVec_le A_T _)
        rw [hzn] at h3
        have hadd := (norm_add_le _ _).trans (add_le_add h1 h3)
        dsimp [M_mon]
        nlinarith [cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ,
          Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
      have hprod_le : ∏ r : Fin m, ‖μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r)‖ ≤
          (m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
        have h1' : (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ m ≤
            Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) * (m.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
            (Real.pow_div_factorial_le_exp _ (mul_nonneg hM_mon_pos.le
              (by linarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)])) m)
        rw [mul_comm (Real.exp _)] at h1'
        calc
          ∏ r : Fin m, ‖μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r)‖
              ≤ ∏ _r : Fin m, (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := by
                gcongr with r _; exact hcoord r
          _ = (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) ^ m := by simp
          _ ≤ (m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1)) := h1'
      calc
        _ ≤ ((m.factorial : ℝ) * Real.exp (M_mon * (Real.sqrt (∑ i : Fin k, (Z i) ^ 2) + 1))) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ ≤ (m.factorial : ℝ) * Real.exp M_mon *
            Real.exp (-(1 / 4 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) +
              (L_w + M_mon) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (Z i),
            Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
    have hL_sum : gaussExp k (fun Z =>
        (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ m *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
        ∑ ψ : Fin m → Fin k, E_L ψ * ∏ r : Fin m, a (ψ r) := by
      dsimp [E_L, gaussExp]
      simp_rw [hexp_pow, Finset.sum_mul]
      have hdist : (fun Z : Fin k → ℝ => ∑ ψ : Fin m → Fin k,
          (∏ r : Fin m, a (ψ r)) * (∏ r : Fin m, C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
        fun Z => ∑ ψ : Fin m → Fin k, (∏ r : Fin m, a (ψ r)) *
          ((∏ r : Fin m, C_fac.mulVec (fun i => (Z i : ℂ)) (ψ r)) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        funext Z; refine Finset.sum_congr rfl fun ψ _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun ψ _ => (hmon_L_int ψ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by rw [MeasureTheory.integral_const_mul]; ring
    have hR_sum : detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z => (∑ i : Fin k, a i * (μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) ^ m) =
        ∑ ψ : Fin m → Fin k, E_R ψ * ∏ r : Fin m, a (ψ r) := by
      dsimp [E_R, gaussExp]
      simp_rw [hexp_pow, Finset.sum_mul]
      have hdist : (fun Z : Fin k → ℝ => ∑ ψ : Fin m → Fin k,
          (∏ r : Fin m, a (ψ r)) * (∏ r : Fin m, (μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
        fun Z => ∑ ψ : Fin m → Fin k, (∏ r : Fin m, a (ψ r)) *
          ((∏ r : Fin m, (μ (ψ r) + A_T.mulVec (fun i => (Z i : ℂ)) (ψ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        funext Z; refine Finset.sum_congr rfl fun ψ _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun ψ _ => (hmon_R_int ψ).const_mul _,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by rw [MeasureTheory.integral_const_mul]; ring
    simp only [P_diff, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
      sub_mul, Finset.sum_sub_distrib, ← hL_sum, ← hR_sum, hpow_linear m a, sub_self]
  have hP0 : P_diff = 0 :=
    mvPoly_eq_zero_of_real_ball k P_diff zero_lt_one fun x _ => hP_eval (fun i => (x i : ℂ))
  -- Extract coefficient of α := ∑ r : Fin m, Finsupp.single (φ r) 1!
  let cnt : (Fin m → Fin k) → (Fin k →₀ ℕ) := fun ψ => ∑ r : Fin m, Finsupp.single (ψ r) 1
  have hX_prod : ∀ ψ : Fin m → Fin k,
      (∏ r : Fin m, (MvPolynomial.X (ψ r) : MvPolynomial (Fin k) ℂ)) =
      MvPolynomial.monomial (cnt ψ) 1 := by
    intro ψ
    have h1 : ∀ s : Finset (Fin m),
        (∏ r ∈ s, (MvPolynomial.X (ψ r) : MvPolynomial (Fin k) ℂ)) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (ψ r) 1) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact h1 Finset.univ
  have hE_eq_of_cnt : ∀ ψ : Fin m → Fin k, cnt ψ = cnt φ →
      E_L ψ = E_L φ ∧ E_R ψ = E_R φ := by
    intro ψ hcnt
    have hprod_eq : ∀ x : Fin k → ℂ, (∏ r : Fin m, x (ψ r)) = ∏ r : Fin m, x (φ r) := fun x => by
      have hval : ∀ τ : Fin m → Fin k, (∏ r : Fin m, x (τ r)) =
          MvPolynomial.eval x (MvPolynomial.monomial (cnt τ) (1 : ℂ)) := fun τ => by
        rw [← hX_prod τ]; simp
      rw [hval ψ, hval φ, hcnt]
    exact ⟨by dsimp [E_L]; congr 1; funext Z; rw [hprod_eq],
           by dsimp [E_R]; congr 1; congr 1; funext Z
              exact hprod_eq (fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)⟩
  have hcoeff0 := congrArg (MvPolynomial.coeffAddMonoidHom (cnt φ)) hP0
  simp only [P_diff, map_zero, map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul] at hcoeff0
  simp_rw [hX_prod, MvPolynomial.coeff_monomial] at hcoeff0
  have hsum_cnt' : (∑ ψ : Fin m → Fin k, (E_L ψ - E_R ψ) * (if cnt φ = cnt ψ then (1 : ℂ) else 0)) =
      (((Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ)).card : ℕ) : ℂ) *
        (E_L φ - E_R φ) := by
    have h1 : (∑ ψ : Fin m → Fin k, (E_L ψ - E_R ψ) * (if cnt φ = cnt ψ then (1 : ℂ) else 0)) =
        ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ), (E_L ψ - E_R ψ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      by_cases h : cnt ψ = cnt φ
      · rw [show (if cnt φ = cnt ψ then (1 : ℂ) else 0) = 1 from by rw [h]; simp,
            show (if cnt ψ = cnt φ then E_L ψ - E_R ψ else 0) = E_L ψ - E_R ψ from by rw [h]; simp,
            mul_one]
      · have h' : cnt φ ≠ cnt ψ := Ne.symm h
        rw [show (if cnt φ = cnt ψ then (1 : ℂ) else 0) = 0 from by simp [h'],
            show (if cnt ψ = cnt φ then E_L ψ - E_R ψ else 0) = 0 from by simp [h],
            mul_zero]
    rw [h1]
    have h2 : ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ), (E_L ψ - E_R ψ) =
        ∑ _ψ ∈ Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ), (E_L φ - E_R φ) :=
      Finset.sum_congr rfl fun ψ hψ => by
        obtain ⟨ha, hb⟩ := hE_eq_of_cnt ψ (Finset.mem_filter.mp hψ).2
        rw [ha, hb]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_cnt'] at hcoeff0
  have hcard_pos : 0 < (Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ)).card :=
    Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_ne : (((Finset.univ.filter (fun ψ : Fin m → Fin k => cnt ψ = cnt φ)).card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hcard_ne)

/-- **Lemma 3.1 Part (ii) (`lem:gaussian-completion`, `eq:gaussian-completion`):**
    For any complex symmetric `Ω` with `cMatOpNorm Ω ≤ δ_cut < 1/16`, Takagi factor `C_fac` of `Ω`
    (`C_fac C_facᵀ = Ω`, `‖C_fac‖² = ‖Ω‖`), `w : Fin k → ℂ` with `‖w i‖ ≤ 2`,
    `P_diag = diag(w_i^2)`, `Γ = (I + Ω P_diag)⁻¹ Ω`, `μ = Γ w`, Takagi factor `A_T` of `Γ`
    (`A_T A_Tᵀ = Γ`, `‖A_T‖² = ‖Γ‖`), and ANY entire function `f : (Fin k → ℂ) → ℂ`
    (`AnalyticOnNhd ℂ f Set.univ`) with sub-Gaussian growth `‖f x‖ ≤ C_f exp(c_f ‖x‖²)`
    (`0 ≤ C_f`, `0 ≤ c_f`, `c_f * δ_cut < 1/32`),
    the exact complex Gaussian completion identity holds:
    `E[f(C_fac Z)] = det(I + Ω P_diag)^{-1/2} exp(½ wᵀ Γ w) * E[f(μ + A_T Z) exp(-wᵀ(μ + A_T Z) + ½ (μ + A_T Z)ᵀ P_diag (μ + A_T Z))]`. -/
theorem lemma_3_1_gaussian_completion {k : ℕ} (Ω C_fac A_T : Matrix (Fin k) (Fin k) ℂ)
    (hΩsym : Ωᵀ = Ω) (hC_fac : C_fac * C_facᵀ = Ω)
    {δ_cut : ℝ} (hδ_nn : 0 ≤ δ_cut) (hδ_lt : δ_cut < 1 / 16)
    (hΩ_op : cMatOpNorm Ω ≤ δ_cut) (hC_op : cMatOpNorm C_fac ^ 2 = cMatOpNorm Ω)
    (w : Fin k → ℂ) (hw : ∀ i, ‖w i‖ ≤ 2)
    (hA_fac : A_T * A_Tᵀ = (1 + Ω * Matrix.diagonal (fun i => w i ^ 2))⁻¹ * Ω)
    (hA_op : cMatOpNorm A_T ^ 2 = cMatOpNorm ((1 + Ω * Matrix.diagonal (fun i => w i ^ 2))⁻¹ * Ω))
    (f : (Fin k → ℂ) → ℂ) (hf_anal : AnalyticOnNhd ℂ f Set.univ)
    {C_f c_f : ℝ} (hCf : 0 ≤ C_f) (hcf : 0 ≤ c_f) (hcfδ : c_f * δ_cut < 1 / 32)
    (hf_bd : ∀ x : Fin k → ℂ, ‖f x‖ ≤ C_f * Real.exp (c_f * cVecNormSq x)) :
    let P_diag : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => w i ^ 2)
    let Γ : Matrix (Fin k) (Fin k) ℂ := (1 + Ω * P_diag)⁻¹ * Ω
    let μ : Fin k → ℂ := Γ.mulVec w
    gaussExp k (fun Z => f (C_fac.mulVec (fun i => (Z i : ℂ)))) =
      detInvSqrtOneAdd (Ω * P_diag) *
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z =>
        let x := fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i
        f x * Complex.exp (-(∑ i : Fin k, w i * x i) +
          (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))) := by
  intro P_diag Γ μ
  have hpart1 := lemma_3_1_part_i Ω hΩsym hδ_nn hδ_lt hΩ_op w hw
  have hΓ_op : cMatOpNorm Γ ≤ 2 * δ_cut := hpart1.2.2.1
  -- Define R(x) = f(x) * exp(-wᵀ x + ½ xᵀ P_diag x), which is entire on Fin k → ℂ!
  let R : (Fin k → ℂ) → ℂ := fun x =>
    f x * Complex.exp (-(∑ i : Fin k, w i * x i) +
      (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))
  have hR_anal : AnalyticOnNhd ℂ R Set.univ := by
    refine hf_anal.mul (AnalyticOnNhd.cexp ?_)
    have hcoord : ∀ i : Fin k, AnalyticOnNhd ℂ (fun x : Fin k → ℂ => x i) Set.univ := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticOnNhd Set.univ
    have hlin : AnalyticOnNhd ℂ (fun x : Fin k → ℂ => ∑ i : Fin k, w i * x i) Set.univ :=
      Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (analyticOnNhd_const).mul (hcoord i)
    have hquad : AnalyticOnNhd ℂ (fun x : Fin k → ℂ =>
        (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)) Set.univ := by
      refine (analyticOnNhd_const).mul (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => ?_)
      have hPi : (fun x : Fin k → ℂ => x i * (P_diag.mulVec x i)) = fun x => x i * (w i ^ 2 * x i) := by
        funext x; simp [P_diag, Matrix.mulVec_diagonal]
      rw [hPi]
      exact (hcoord i).mul ((analyticOnNhd_const).mul (hcoord i))
    exact hlin.neg.add hquad
  -- Extract the formal power series p of R at 0!
  obtain ⟨p, r_p, hp⟩ := hR_anal 0 (Set.mem_univ _)
  -- Step 1: Bound R(z • x) on |z| = 11/10 for every x : Fin k → ℂ!
  have hR_bd : ∀ x : Fin k → ℂ,
      ‖R x‖ ≤ C_f * Real.exp ((c_f + 2) * cVecNormSq x + cVecNorm w * cVecNorm x) := by
    intro x
    dsimp [R]
    rw [norm_mul, Complex.norm_exp]
    have hlin_bd : ‖∑ i : Fin k, w i * x i‖ ≤ cVecNorm w * cVecNorm x := by
      refine (norm_sum_le _ _).trans ?_
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖w i‖) (fun i => ‖x i‖)
      simpa only [norm_mul, cVecNorm, cVecNormSq] using h1
    have hquad_bd : ‖(1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 2 * cVecNormSq x := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have h1 : ‖∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 4 * cVecNormSq x := by
        refine (norm_sum_le _ _).trans ?_
        unfold cVecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [P_diag, Matrix.mulVec_diagonal, norm_mul, norm_pow]
        have hwi : ‖w i‖ ^ 2 ≤ 4 := by nlinarith [hw i, norm_nonneg (w i)]
        nlinarith [sq_nonneg ‖x i‖]
      linarith
    have hre : (-(∑ i : Fin k, w i * x i) + (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)).re ≤
        2 * cVecNormSq x + cVecNorm w * cVecNorm x := by
      refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_neg]; linarith
    calc
      ‖f x‖ * Real.exp (-(∑ i : Fin k, w i * x i) + (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)).re
          ≤ (C_f * Real.exp (c_f * cVecNormSq x)) * Real.exp (2 * cVecNormSq x + cVecNorm w * cVecNorm x) :=
            mul_le_mul (hf_bd x) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
      _ = C_f * Real.exp ((c_f + 2) * cVecNormSq x + cVecNorm w * cVecNorm x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Step 2: For every x : Fin k → ℂ, the slice z ↦ R(z • x) is entire, with Taylor coefficients p m (fun _ => x)
  -- obeying the Cauchy bound ‖p m (fun _ => x)‖ ≤ (10/11)^m * M_x and ∑' m, p m (fun _ => x) = R x!
  let M_x : (Fin k → ℂ) → ℝ := fun x =>
    C_f * Real.exp (1.21 * (c_f + 2) * cVecNormSq x + 1.1 * cVecNorm w * cVecNorm x)
  have hM_x_nn : ∀ x, 0 ≤ M_x x := fun x => mul_nonneg hCf (Real.exp_pos _).le
  have hR_slice_sphere : ∀ (x : Fin k → ℂ) (z : ℂ), ‖z‖ = (11 / 10 : ℝ) → ‖R (z • x)‖ ≤ M_x x := by
    intro x z hz
    have hsq : cVecNormSq (z • x) = (11 / 10 : ℝ) ^ 2 * cVecNormSq x := by
      unfold cVecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [mul_pow, hz]
    have hnm : cVecNorm (z • x) = (11 / 10 : ℝ) * cVecNorm x := by
      unfold cVecNorm; rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    refine (hR_bd (z • x)).trans (le_of_eq ?_)
    rw [hsq, hnm]; dsimp [M_x]; congr 2; ring
  have hp_eval_sum : ∀ x : Fin k → ℂ,
      (∀ m : ℕ, ‖p m (fun _ => x)‖ ≤ (10 / 11 : ℝ) ^ m * M_x x) ∧
      Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, p m (fun _ => x)) Filter.atTop (nhds (R x)) := by
    intro x
    let h_x : ℂ → ℂ := fun z => R (z • x)
    have hh_diff : Differentiable ℂ h_x := fun z =>
      ((hR_anal (z • x) (Set.mem_univ _)).differentiableAt).comp z ((differentiableAt_id).smul_const x)
    -- Cauchy power series of h_x at 0 on closedBall 0 (11/10)!
    let rad : NNReal := ⟨11 / 10, by norm_num⟩
    have hrad_pos : (0 : NNReal) < rad := by change (0 : ℝ) < 11 / 10; norm_num
    have hfps := hh_diff.differentiableOn.hasFPowerSeriesOnBall (c := 0) (R := rad) hrad_pos
    -- Show (cauchyPowerSeries h_x 0 rad) m (fun _ => 1) = p m (fun _ => x) for all m!
    let Lx : ℂ →L[ℂ] (Fin k → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x
    have hLx_apply : ∀ z : ℂ, Lx z = z • x := fun z => by simp [Lx]
    have hh_eq : h_x = R ∘ Lx := funext fun z => by simp [h_x, hLx_apply]
    have hp_comp_ball : HasFPowerSeriesOnBall h_x (p.compContinuousLinearMap Lx) 0 (r_p / ‖Lx‖ₑ) := by
      have hp0 : HasFPowerSeriesOnBall R p (Lx 0) r_p := by rwa [map_zero]
      have h1 := hp0.compContinuousLinearMap
      simpa [hh_eq] using h1
    have hp_comp : HasFPowerSeriesAt h_x (p.compContinuousLinearMap Lx) 0 :=
      hp_comp_ball.hasFPowerSeriesAt
    have hseries_eq : cauchyPowerSeries h_x 0 rad = p.compContinuousLinearMap Lx :=
      hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_comp
    have hcoeff_match : ∀ m : ℕ, (cauchyPowerSeries h_x 0 rad) m (fun _ => 1) = p m (fun _ => x) := by
      intro m
      rw [hseries_eq]
      simp [FormalMultilinearSeries.compContinuousLinearMap, Lx]
    -- Convergence of partial sums at z = 1 (since 1 ∈ emetric.ball 0 rad):
    have htend : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, p m (fun _ => x)) Filter.atTop (nhds (R x)) := by
      have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (rad : ENNReal) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_one]
        exact ENNReal.coe_lt_coe.mpr (by change (1 : ℝ) < 11 / 10; norm_num)
      have hhas := hfps.hasSum hmem
      simp only [zero_add, h_x, one_smul] at hhas
      have hhas' := hhas.congr_fun fun m => (hcoeff_match m).symm
      exact hhas'.tendsto_sum_nat
    -- Cauchy coefficient bound via norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le!
    have hbd : ∀ m : ℕ, ‖p m (fun _ => x)‖ ≤ (10 / 11 : ℝ) ^ m * M_x x := by
      intro m
      have hderiv_bd : ‖iteratedDeriv m h_x 0‖ ≤ (m.factorial : ℝ) * M_x x / ((11 / 10 : ℝ) ^ m) := by
        have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
          (n := m) (c := (0 : ℂ)) (R := (11 / 10 : ℝ)) (C := M_x x) (by norm_num)
          (hh_diff.diffContOnCl) (fun z hz => by
            rw [Metric.mem_sphere, dist_zero_right] at hz
            exact hR_slice_sphere x z hz)
        simpa using h1
      have hiter_eq : iteratedDeriv m h_x 0 = (m.factorial : ℂ) * p m (fun _ => x) := by
        have h1 := hp_comp_ball.factorial_smul (y := (1 : ℂ)) m
        rw [iteratedDeriv_eq_iteratedFDeriv, ← h1]
        simp [FormalMultilinearSeries.compContinuousLinearMap, Lx, nsmul_eq_mul]
      rw [hiter_eq, norm_mul, Complex.norm_natCast] at hderiv_bd
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hpow_pos : (0 : ℝ) < (11 / 10 : ℝ) ^ m := by positivity
      have h1 : ‖p m (fun _ => x)‖ ≤ M_x x / ((11 / 10 : ℝ) ^ m) := by
        rw [le_div_iff₀ hpow_pos]
        rw [le_div_iff₀ hpow_pos] at hderiv_bd
        nlinarith
      refine h1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num
      ring
    exact ⟨hbd, htend⟩
  -- Step 3: Expand p m (fun _ => x) into monomials and apply gaussExp_monomial_completion!
  have hpoly_expand : ∀ (m : ℕ) (x : Fin k → ℂ),
      p m (fun _ => x) = ∑ φ : Fin m → Fin k,
        p m (fun r => Pi.single (φ r) 1) * ∏ r : Fin m, x (φ r) := by
    intro m x
    have hx_sum : (fun _ : Fin m => x) = fun _ : Fin m => ∑ j ∈ (Finset.univ : Finset (Fin k)),
        x j • Pi.single j (1 : ℂ) := by
      funext _ l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    change (p m).toMultilinearMap (fun _ : Fin m => ∑ j ∈ (Finset.univ : Finset (Fin k)),
        x j • Pi.single j (1 : ℂ)) = _
    rw [MultilinearMap.map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin k))) = Finset.univ := by
      ext φ; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun φ _ => ?_
    change (p m) (fun r => x (φ r) • Pi.single (φ r) (1 : ℂ)) = _
    rw [(p m).map_smul_univ, smul_eq_mul, mul_comm]
  -- Helper integrability for each monomial term:
  have hpoly_step : ∀ N : ℕ,
      gaussExp k (fun Z =>
        (∑ m ∈ Finset.range N, p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
      detInvSqrtOneAdd (Ω * P_diag) *
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z =>
        ∑ m ∈ Finset.range N, p m (fun _ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) := by
    intro N
    -- Integrability of every monomial term on LHS and RHS:
    let M_mon : ℝ := cMatOpNorm C_fac + cMatOpNorm A_T + cVecNorm μ + 1
    have hM_mon_pos : 0 < M_mon := by
      dsimp [M_mon]; linarith [cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ]
    have hmon_L_int : ∀ (m : ℕ) (φ : Fin m → Fin k), Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (φ r))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
      intro m φ
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin m, (C_fac.mulVec (fun i => (Z i : ℂ)) (φ r))) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [P_diag, Matrix.mulVec, dotProduct]; fun_prop
      have hdom : Integrable (fun Z : Fin k → ℝ =>
          ((m.factorial : ℝ) * M_mon ^ m) *
          Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + (cVecNorm w * cMatOpNorm C_fac + 1) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
          Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)) volume := by
        have h1 := integrable_exp_neg_quad_add_lin (k := k) (c := (1 / 4 : ℝ)) (L := cVecNorm w * cMatOpNorm C_fac + 1)
          (by norm_num)
        have h2 := h1.const_mul ((m.factorial : ℝ) * M_mon ^ m)
        refine h2.congr (Filter.Eventually.of_forall fun Z => ?_)
        dsimp only; rw [mul_assoc ((m.factorial : ℝ) * M_mon ^ m), ← Real.exp_add]; congr 2; ring
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
      set x := C_fac.mulVec (fun i => (Z i : ℂ))
      set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
      have hrZ_sq : rZ ^ 2 = ∑ i : Fin k, (Z i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hx_norm : cVecNorm x ≤ cMatOpNorm C_fac * rZ := by
        have h1 := cVecNorm_mulVec_le C_fac (fun i => (Z i : ℂ))
        have h2 : cVecNorm (fun i : Fin k => (Z i : ℂ)) = rZ := by
          unfold cVecNorm cVecNormSq; simp [Complex.norm_real, sq_abs, rZ]
        rwa [h2] at h1
      have hx_sq : cVecNormSq x ≤ δ_cut * (∑ i : Fin k, (Z i) ^ 2) := by
        have h1 : cVecNormSq x = (cVecNorm x) ^ 2 := (Real.sq_sqrt (cVecNormSq_nonneg x)).symm
        rw [h1]
        calc (cVecNorm x) ^ 2 ≤ (cMatOpNorm C_fac * rZ) ^ 2 :=
              pow_le_pow_left₀ (cVecNorm_nonneg x) hx_norm 2
          _ = cMatOpNorm C_fac ^ 2 * rZ ^ 2 := mul_pow _ _ _
          _ = cMatOpNorm Ω * (∑ i : Fin k, (Z i) ^ 2) := by rw [hC_op, hrZ_sq]
          _ ≤ δ_cut * (∑ i : Fin k, (Z i) ^ 2) :=
              mul_le_mul_of_nonneg_right hΩ_op (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hprod_bd : ‖∏ r : Fin m, x (φ r)‖ ≤ (m.factorial : ℝ) * M_mon ^ m * Real.exp rZ := by
        have h1' : ‖∏ r : Fin m, x (φ r)‖ ≤ (M_mon * rZ) ^ m := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖x (φ r)‖ ≤ ∏ _r : Fin m, (M_mon * rZ) := by
                gcongr with r _
                have hxi : ‖x (φ r)‖ ≤ cVecNorm x := by
                  unfold cVecNorm cVecNormSq
                  rw [← Real.sqrt_sq (norm_nonneg (x (φ r)))]
                  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ (φ r)))
                have hMC : cMatOpNorm C_fac ≤ M_mon := by
                  dsimp [M_mon]; linarith [cMatOpNorm_nonneg A_T, cVecNorm_nonneg μ]
                exact (hxi.trans hx_norm).trans (mul_le_mul_of_nonneg_right hMC (Real.sqrt_nonneg _))
            _ = (M_mon * rZ) ^ m := by simp
        have hpow_exp' : rZ ^ m ≤ (m.factorial : ℝ) * Real.exp rZ := by
          have h := Real.pow_div_factorial_le_exp rZ (Real.sqrt_nonneg _) m
          have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have h' := (div_le_iff₀ hfac).mp h
          rwa [mul_comm] at h'
        calc ‖∏ r : Fin m, x (φ r)‖ ≤ M_mon ^ m * rZ ^ m := by rw [← mul_pow]; exact h1'
          _ ≤ M_mon ^ m * ((m.factorial : ℝ) * Real.exp rZ) := mul_le_mul_of_nonneg_left hpow_exp' (by positivity)
          _ = (m.factorial : ℝ) * M_mon ^ m * Real.exp rZ := by ring
      have hexp_bd : ‖Complex.exp ((∑ i : Fin k, w i * x i) -
          (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))‖ ≤
          Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + (cVecNorm w * cMatOpNorm C_fac) * rZ) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hlin : ‖∑ i : Fin k, w i * x i‖ ≤ cVecNorm w * cMatOpNorm C_fac * rZ := by
          have h1 : ‖∑ i : Fin k, w i * x i‖ ≤ cVecNorm w * cVecNorm x := by
            refine (norm_sum_le _ _).trans ?_
            simpa only [norm_mul, cVecNorm, cVecNormSq] using
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖w i‖) (fun i => ‖x i‖)
          rw [mul_assoc]
          exact h1.trans (mul_le_mul_of_nonneg_left hx_norm (cVecNorm_nonneg w))
        have hquad : ‖(1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 2 * cVecNormSq x := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          have h1 : ‖∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 4 * cVecNormSq x := by
            refine (norm_sum_le _ _).trans ?_
            unfold cVecNormSq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [P_diag, Matrix.mulVec_diagonal, norm_mul, norm_pow]
            have hwi : ‖w i‖ ^ 2 ≤ 4 := by nlinarith [hw i, norm_nonneg (w i)]
            nlinarith [sq_nonneg ‖x i‖]
          linarith
        have hre : ((∑ i : Fin k, w i * x i) - (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)).re ≤
            2 * cVecNormSq x + cVecNorm w * cMatOpNorm C_fac * rZ := by
          refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_); linarith
        have hq2 : 2 * cVecNormSq x ≤ (1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 := by
          have hsum_nn : 0 ≤ ∑ i : Fin k, (Z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (Z i)
          nlinarith [hx_sq]
        linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖∏ r : Fin m, x (φ r)‖ *
            ‖Complex.exp ((∑ i : Fin k, w i * x i) - (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))‖ *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
          ≤ ((m.factorial : ℝ) * M_mon ^ m * Real.exp rZ) *
            Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + (cVecNorm w * cMatOpNorm C_fac) * rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            gcongr
        _ = ((m.factorial : ℝ) * M_mon ^ m) *
            Real.exp ((1 / 4 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + (cVecNorm w * cMatOpNorm C_fac + 1) * rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            rw [mul_assoc ((m.factorial : ℝ) * M_mon ^ m), ← Real.exp_add]; congr 3; ring
    have hmon_R_int : ∀ (m : ℕ) (φ : Fin m → Fin k), Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
      intro m φ
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hdom : Integrable (fun Z : Fin k → ℝ =>
          ((m.factorial : ℝ) * M_mon ^ m * Real.exp 1) *
          Real.exp ((0 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + 1 * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
          Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)) volume := by
        have h1 := integrable_exp_neg_quad_add_lin (k := k) (c := (1 / 2 : ℝ)) (L := 1) (by norm_num)
        have h2 := h1.const_mul ((m.factorial : ℝ) * M_mon ^ m * Real.exp 1)
        refine h2.congr (Filter.Eventually.of_forall fun Z => ?_)
        dsimp only; rw [mul_assoc ((m.factorial : ℝ) * M_mon ^ m * Real.exp 1), ← Real.exp_add]; congr 2; ring
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
      set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
      have hprod_bd : ‖∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))‖ ≤
          (m.factorial : ℝ) * M_mon ^ m * Real.exp 1 * Real.exp rZ := by
        have h1 : ‖∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))‖ ≤ (M_mon * (rZ + 1)) ^ m := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r)‖
              ≤ ∏ _r : Fin m, (M_mon * (rZ + 1)) := by
                gcongr with r _
                have hμi : ‖μ (φ r)‖ ≤ cVecNorm μ := by
                  unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg (μ (φ r)))]
                  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖μ i‖ ^ 2) (fun i _ => sq_nonneg ‖μ i‖) (Finset.mem_univ (φ r)))
                have hAi : ‖A_T.mulVec (fun i => (Z i : ℂ)) (φ r)‖ ≤ cMatOpNorm A_T * rZ := by
                  have hle : ‖A_T.mulVec (fun i => (Z i : ℂ)) (φ r)‖ ≤ cVecNorm (A_T.mulVec (fun i => (Z i : ℂ))) := by
                    unfold cVecNorm cVecNormSq
                    rw [← Real.sqrt_sq (norm_nonneg _)]
                    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖A_T.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (φ r)))
                  have h2 := cVecNorm_mulVec_le A_T (fun i => (Z i : ℂ))
                  have h3 : cVecNorm (fun i : Fin k => (Z i : ℂ)) = rZ := by
                    unfold cVecNorm cVecNormSq; simp [Complex.norm_real, sq_abs, rZ]
                  rw [h3] at h2
                  exact hle.trans h2
                have hμM : cVecNorm μ ≤ M_mon := by
                  dsimp [M_mon]; linarith [cMatOpNorm_nonneg C_fac, cMatOpNorm_nonneg A_T]
                have hAM : cMatOpNorm A_T ≤ M_mon := by
                  dsimp [M_mon]; linarith [cMatOpNorm_nonneg C_fac, cVecNorm_nonneg μ]
                calc ‖μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r)‖
                    ≤ ‖μ (φ r)‖ + ‖A_T.mulVec (fun i => (Z i : ℂ)) (φ r)‖ := norm_add_le _ _
                  _ ≤ M_mon + M_mon * rZ := by nlinarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
                  _ = M_mon * (rZ + 1) := by ring
            _ = (M_mon * (rZ + 1)) ^ m := by simp
        have hpow_exp : (rZ + 1) ^ m ≤ (m.factorial : ℝ) * Real.exp (rZ + 1) := by
          have h := Real.pow_div_factorial_le_exp (rZ + 1) (by positivity) m
          have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have h' := (div_le_iff₀ hfac).mp h
          rwa [mul_comm] at h'
        calc ‖∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))‖
            ≤ M_mon ^ m * (rZ + 1) ^ m := by rw [← mul_pow]; exact h1
          _ ≤ M_mon ^ m * ((m.factorial : ℝ) * Real.exp (rZ + 1)) :=
              mul_le_mul_of_nonneg_left hpow_exp (by positivity)
          _ = (m.factorial : ℝ) * M_mon ^ m * Real.exp 1 * Real.exp rZ := by
              rw [Real.exp_add]; ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun i => (Z i : ℂ)) (φ r))‖ *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
          ≤ ((m.factorial : ℝ) * M_mon ^ m * Real.exp 1 * Real.exp rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hprod_bd (Real.exp_pos _).le
        _ = ((m.factorial : ℝ) * M_mon ^ m * Real.exp 1) *
            Real.exp ((0 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 + 1 * rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            simp only [zero_mul, zero_add, one_mul]
    -- Linearity of integral over m ∈ range N and φ : Fin m → Fin k!
    have hL_eq : gaussExp k (fun Z =>
        (∑ m ∈ Finset.range N, p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) =
      ∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k, p m (fun r => Pi.single (φ r) 1) *
        gaussExp k (fun Z =>
          (∏ r : Fin m, C_fac.mulVec (fun i => (Z i : ℂ)) (φ r)) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))) := by
      dsimp [gaussExp]
      simp_rw [hpoly_expand]
      have hdist : (fun Z : Fin k → ℝ =>
          (∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k,
            p m (fun r => Pi.single (φ r) 1) * ∏ r : Fin m, C_fac.mulVec (fun i => (Z i : ℂ)) (φ r)) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
        fun Z => ∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k, p m (fun r => Pi.single (φ r) 1) *
          ((∏ r : Fin m, C_fac.mulVec (fun i => (Z i : ℂ)) (φ r)) *
          Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
              (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        funext Z
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun φ _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun m _ =>
        MeasureTheory.integrable_finsetSum _ fun φ _ => (hmon_L_int m φ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun φ _ => (hmon_L_int m φ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [MeasureTheory.integral_const_mul]; ring
    have hR_eq : detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z =>
          ∑ m ∈ Finset.range N, p m (fun _ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) =
      ∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k, p m (fun r => Pi.single (φ r) 1) *
        (detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z =>
          ∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun j => (Z j : ℂ)) (φ r)))) := by
      dsimp [gaussExp]
      simp_rw [hpoly_expand]
      have hdist : (fun Z : Fin k → ℝ =>
          (∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k,
            p m (fun r => Pi.single (φ r) 1) * ∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun j => (Z j : ℂ)) (φ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
        fun Z => ∑ m ∈ Finset.range N, ∑ φ : Fin m → Fin k, p m (fun r => Pi.single (φ r) 1) *
          ((∏ r : Fin m, (μ (φ r) + A_T.mulVec (fun j => (Z j : ℂ)) (φ r))) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        funext Z
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun φ _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun m _ =>
        MeasureTheory.integrable_finsetSum _ fun φ _ => (hmon_R_int m φ).const_mul _,
        Finset.mul_sum (s := Finset.range N), Finset.mul_sum (s := Finset.range N)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun φ _ => (hmon_R_int m φ).const_mul _,
        Finset.mul_sum (s := (Finset.univ : Finset (Fin m → Fin k))),
        Finset.mul_sum (s := (Finset.univ : Finset (Fin m → Fin k)))]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [MeasureTheory.integral_const_mul]; ring
    rw [hL_eq, hR_eq]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun φ _ => ?_
    rw [gaussExp_monomial_completion Ω C_fac A_T hΩsym hC_fac hδ_nn hδ_lt hΩ_op hC_op w hw hA_fac m φ]
  -- Step 4: Take N → ∞ on both sides via Dominated Convergence!
  have hgeom_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((10 / 11 : ℝ) ^ m) ≤ 11 := by
    intro N
    have h1 := geom_sum_eq (x := (10 / 11 : ℝ)) (by norm_num) N
    rw [h1]
    have hden : (10 / 11 : ℝ) - 1 = -(1 / 11 : ℝ) := by norm_num
    rw [hden]
    have hpow_nn : (0 : ℝ) ≤ (10 / 11 : ℝ) ^ N := by positivity
    linarith
  -- LHS limit:
  have hL_tend : Filter.Tendsto (fun N : ℕ =>
      gaussExp k (fun Z =>
        (∑ m ∈ Finset.range N, p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))))
      Filter.atTop
      (nhds (gaussExp k (fun Z => f (C_fac.mulVec (fun i => (Z i : ℂ)))))) := by
    let F_L : ℕ → (Fin k → ℝ) → ℂ := fun N Z =>
      (∑ m ∈ Finset.range N, p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) *
      Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
        (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
          (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i)) *
      (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
    let f_L : (Fin k → ℝ) → ℂ := fun Z =>
      f (C_fac.mulVec (fun i => (Z i : ℂ))) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
    let bound_L : (Fin k → ℝ) → ℝ := fun Z =>
      (11 * C_f) * Real.exp ((0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 +
        (2.1 * cVecNorm w * cMatOpNorm C_fac) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
      Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
    have hbound_L_int : Integrable bound_L volume := by
      have h1 := integrable_exp_neg_quad_add_lin (k := k) (c := (0.05 : ℝ)) (L := 2.1 * cVecNorm w * cMatOpNorm C_fac)
        (by norm_num)
      have h2 := h1.const_mul (11 * C_f)
      refine h2.congr (Filter.Eventually.of_forall fun Z => ?_)
      dsimp [bound_L]; rw [mul_assoc (11 * C_f), ← Real.exp_add]; congr 2; ring
    have hFL_meas : ∀ N, AEStronglyMeasurable (F_L N) volume := by
      intro N
      have hC_cont : Continuous (fun Z : Fin k → ℝ => C_fac.mulVec (fun j => (Z j : ℂ))) := by
        refine continuous_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hcont : Continuous (F_L N) := by
        have hp_cont : ∀ m : ℕ, Continuous (fun Z : Fin k → ℝ => p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) :=
          fun m => (p m).coe_continuous.comp (continuous_pi fun _ => hC_cont)
        dsimp [F_L]
        simp only [P_diag, Matrix.mulVec, dotProduct]
        have hp_cont' : ∀ m : ℕ, Continuous (fun Z : Fin k → ℝ =>
            p m (fun _ => fun i => ∑ j : Fin k, C_fac i j * (Z j : ℂ))) := hp_cont
        fun_prop
      exact hcont.aestronglyMeasurable
    have hFL_bd : ∀ N, ∀ᵐ Z ∂volume, ‖F_L N Z‖ ≤ bound_L Z := fun N => Filter.Eventually.of_forall fun Z => by
      dsimp [F_L, bound_L]
      set x := C_fac.mulVec (fun i => (Z i : ℂ))
      set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
      have hrZ_sq : rZ ^ 2 = ∑ i : Fin k, (Z i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hx_norm : cVecNorm x ≤ cMatOpNorm C_fac * rZ := by
        have h1 := cVecNorm_mulVec_le C_fac (fun i => (Z i : ℂ))
        have h2 : cVecNorm (fun i : Fin k => (Z i : ℂ)) = rZ := by
          unfold cVecNorm cVecNormSq; simp [Complex.norm_real, sq_abs, rZ]
        rwa [h2] at h1
      have hx_sq : cVecNormSq x ≤ δ_cut * (∑ i : Fin k, (Z i) ^ 2) := by
        have h1 : cVecNormSq x = (cVecNorm x) ^ 2 := (Real.sq_sqrt (cVecNormSq_nonneg x)).symm
        rw [h1]
        calc (cVecNorm x) ^ 2 ≤ (cMatOpNorm C_fac * rZ) ^ 2 :=
              pow_le_pow_left₀ (cVecNorm_nonneg x) hx_norm 2
          _ = cMatOpNorm C_fac ^ 2 * rZ ^ 2 := mul_pow _ _ _
          _ = cMatOpNorm Ω * (∑ i : Fin k, (Z i) ^ 2) := by rw [hC_op, hrZ_sq]
          _ ≤ δ_cut * (∑ i : Fin k, (Z i) ^ 2) :=
              mul_le_mul_of_nonneg_right hΩ_op (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hsum_bd : ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖ ≤ 11 * M_x x := by
        calc ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖
            ≤ ∑ m ∈ Finset.range N, ‖p m (fun _ => x)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range N, (10 / 11 : ℝ) ^ m * M_x x :=
              Finset.sum_le_sum fun m _ => (hp_eval_sum x).1 m
          _ = (∑ m ∈ Finset.range N, (10 / 11 : ℝ) ^ m) * M_x x := (Finset.sum_mul _ _ _).symm
          _ ≤ 11 * M_x x := mul_le_mul_of_nonneg_right (hgeom_sum N) (hM_x_nn x)
      have hexp_bd : ‖Complex.exp ((∑ i : Fin k, w i * x i) -
          (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))‖ ≤
          Real.exp (2 * cVecNormSq x + cVecNorm w * cVecNorm x) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hlin : ‖∑ i : Fin k, w i * x i‖ ≤ cVecNorm w * cVecNorm x := by
          refine (norm_sum_le _ _).trans ?_
          simpa only [norm_mul, cVecNorm, cVecNormSq] using
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖w i‖) (fun i => ‖x i‖)
        have hquad : ‖(1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 2 * cVecNormSq x := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          have h1 : ‖∑ i : Fin k, x i * (P_diag.mulVec x i)‖ ≤ 4 * cVecNormSq x := by
            refine (norm_sum_le _ _).trans ?_
            unfold cVecNormSq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [P_diag, Matrix.mulVec_diagonal, norm_mul, norm_pow]
            have hwi : ‖w i‖ ^ 2 ≤ 4 := by nlinarith [hw i, norm_nonneg (w i)]
            nlinarith [sq_nonneg ‖x i‖]
          linarith
        refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_); linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hquad_coeff : (1.21 * (c_f + 2) + 2) * cVecNormSq x ≤ (0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ i : Fin k, (Z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (Z i)
        have hc : (1.21 * (c_f + 2) + 2) * δ_cut ≤ 0.45 := by nlinarith
        calc (1.21 * (c_f + 2) + 2) * cVecNormSq x
            ≤ (1.21 * (c_f + 2) + 2) * (δ_cut * ∑ i : Fin k, (Z i) ^ 2) :=
              mul_le_mul_of_nonneg_left hx_sq (by linarith)
          _ = ((1.21 * (c_f + 2) + 2) * δ_cut) * ∑ i : Fin k, (Z i) ^ 2 := by ring
          _ ≤ 0.45 * ∑ i : Fin k, (Z i) ^ 2 := mul_le_mul_of_nonneg_right hc hsum_nn
      have hlin_coeff : 2.1 * cVecNorm w * cVecNorm x ≤ (2.1 * cVecNorm w * cMatOpNorm C_fac) * rZ := by
        nlinarith [cVecNorm_nonneg w]
      calc ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖ *
            ‖Complex.exp ((∑ i : Fin k, w i * x i) - (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i))‖ *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
          ≤ (11 * M_x x) * Real.exp (2 * cVecNormSq x + cVecNorm w * cVecNorm x) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by gcongr
        _ = (11 * C_f) * Real.exp ((1.21 * (c_f + 2) + 2) * cVecNormSq x + 2.1 * cVecNorm w * cVecNorm x) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            dsimp [M_x]
            rw [← mul_assoc (11 : ℝ) C_f, mul_assoc (11 * C_f), ← Real.exp_add]
            congr 3; ring
        _ ≤ (11 * C_f) * Real.exp ((0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 +
              (2.1 * cVecNorm w * cMatOpNorm C_fac) * rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            gcongr
    have hFL_lim : ∀ᵐ Z ∂volume, Filter.Tendsto (fun N => F_L N Z) Filter.atTop (nhds (f_L Z)) :=
      Filter.Eventually.of_forall fun Z => by
        dsimp [F_L, f_L]
        set x := C_fac.mulVec (fun i => (Z i : ℂ))
        have h1 := ((hp_eval_sum x).2.mul_const (Complex.exp ((∑ i : Fin k, w i * x i) -
            (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)))).mul_const
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
        have hcancel : R x * Complex.exp ((∑ i : Fin k, w i * x i) -
            (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)) = f x := by
          dsimp [R]; rw [mul_assoc, ← Complex.exp_add]
          have hz : (-(∑ i : Fin k, w i * x i) + (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)) +
              ((∑ i : Fin k, w i * x i) - (1 / 2 : ℂ) * ∑ i : Fin k, x i * (P_diag.mulVec x i)) = 0 := by ring
          rw [hz, Complex.exp_zero, mul_one]
        rwa [hcancel] at h1
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence bound_L hFL_meas hbound_L_int hFL_bd hFL_lim
    simpa [gaussExp, F_L, f_L] using htend.const_mul (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)
  -- RHS limit:
  have hR_tend : Filter.Tendsto (fun N : ℕ =>
      detInvSqrtOneAdd (Ω * P_diag) *
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
      gaussExp k (fun Z =>
        ∑ m ∈ Finset.range N, p m (fun _ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))
      Filter.atTop
      (nhds (detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z => R (fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))) := by
    let F_R : ℕ → (Fin k → ℝ) → ℂ := fun N Z =>
      (∑ m ∈ Finset.range N, p m (fun _ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) *
      (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
    let f_R : (Fin k → ℝ) → ℂ := fun Z =>
      R (fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
    let C_μ : ℝ := 11 * C_f * Real.exp (1.21 * (c_f + 2) * (11 * cVecNormSq μ) + 1.1 * cVecNorm w * cVecNorm μ)
    let bound_R : (Fin k → ℝ) → ℝ := fun Z =>
      C_μ * Real.exp ((0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 +
        (1.1 * cVecNorm w * cMatOpNorm A_T) * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
      Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
    have hbound_R_int : Integrable bound_R volume := by
      have h1 := integrable_exp_neg_quad_add_lin (k := k) (c := (0.05 : ℝ)) (L := 1.1 * cVecNorm w * cMatOpNorm A_T)
        (by norm_num)
      have h2 := h1.const_mul C_μ
      refine h2.congr (Filter.Eventually.of_forall fun Z => ?_)
      dsimp [bound_R]; rw [mul_assoc C_μ, ← Real.exp_add]; congr 2; ring
    have hFR_meas : ∀ N, AEStronglyMeasurable (F_R N) volume := by
      intro N
      have hA_cont : Continuous (fun Z : Fin k → ℝ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i) := by
        refine continuous_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hcont : Continuous (F_R N) := by
        have hp_cont : ∀ m : ℕ, Continuous (fun Z : Fin k → ℝ =>
            p m (fun _ => fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)) :=
          fun m => (p m).coe_continuous.comp (continuous_pi fun _ => hA_cont)
        dsimp [F_R]
        fun_prop
      exact hcont.aestronglyMeasurable
    have hFR_bd : ∀ N, ∀ᵐ Z ∂volume, ‖F_R N Z‖ ≤ bound_R Z := fun N => Filter.Eventually.of_forall fun Z => by
      dsimp [F_R, bound_R]
      set y := A_T.mulVec (fun j => (Z j : ℂ))
      set x : Fin k → ℂ := fun i => μ i + y i
      set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
      have hrZ_sq : rZ ^ 2 = ∑ i : Fin k, (Z i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hy_norm : cVecNorm y ≤ cMatOpNorm A_T * rZ := by
        have h1 := cVecNorm_mulVec_le A_T (fun i => (Z i : ℂ))
        have h2 : cVecNorm (fun i : Fin k => (Z i : ℂ)) = rZ := by
          unfold cVecNorm cVecNormSq; simp [Complex.norm_real, sq_abs, rZ]
        rwa [h2] at h1
      have hy_sq : cVecNormSq y ≤ (2 * δ_cut) * (∑ i : Fin k, (Z i) ^ 2) := by
        have h1 : cVecNormSq y = (cVecNorm y) ^ 2 := (Real.sq_sqrt (cVecNormSq_nonneg y)).symm
        rw [h1]
        calc (cVecNorm y) ^ 2 ≤ (cMatOpNorm A_T * rZ) ^ 2 :=
              pow_le_pow_left₀ (cVecNorm_nonneg y) hy_norm 2
          _ = cMatOpNorm A_T ^ 2 * rZ ^ 2 := mul_pow _ _ _
          _ = cMatOpNorm Γ * (∑ i : Fin k, (Z i) ^ 2) := by rw [hA_op, hrZ_sq]
          _ ≤ (2 * δ_cut) * (∑ i : Fin k, (Z i) ^ 2) :=
              mul_le_mul_of_nonneg_right hΓ_op (Finset.sum_nonneg fun i _ => sq_nonneg (Z i))
      have hx_norm : cVecNorm x ≤ cVecNorm μ + cVecNorm y := by
        -- Triangle inequality for cVecNormSq via Cauchy-Schwarz!
        have hsq : cVecNormSq x ≤ (cVecNorm μ + cVecNorm y) ^ 2 := by
          have h1 : cVecNormSq x ≤ cVecNormSq μ + 2 * (∑ i : Fin k, ‖μ i‖ * ‖y i‖) + cVecNormSq y := by
            unfold cVecNormSq
            have h2 : ∑ i : Fin k, ‖x i‖ ^ 2 ≤ ∑ i : Fin k, (‖μ i‖ ^ 2 + 2 * (‖μ i‖ * ‖y i‖) + ‖y i‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have htr : ‖μ i + y i‖ ≤ ‖μ i‖ + ‖y i‖ := norm_add_le _ _
              have hsq' : ‖μ i + y i‖ ^ 2 ≤ (‖μ i‖ + ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
              linarith
            simpa only [Finset.sum_add_distrib, Finset.mul_sum] using h2
          have hcs : ∑ i : Fin k, ‖μ i‖ * ‖y i‖ ≤ cVecNorm μ * cVecNorm y := by
            simpa only [cVecNorm, cVecNormSq] using
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖μ i‖) (fun i => ‖y i‖)
          have hμsq : cVecNormSq μ = (cVecNorm μ) ^ 2 := (Real.sq_sqrt (cVecNormSq_nonneg μ)).symm
          have hysq : cVecNormSq y = (cVecNorm y) ^ 2 := (Real.sq_sqrt (cVecNormSq_nonneg y)).symm
          nlinarith
        change Real.sqrt (cVecNormSq x) ≤ cVecNorm μ + cVecNorm y
        rw [← Real.sqrt_sq (add_nonneg (cVecNorm_nonneg μ) (cVecNorm_nonneg y))]
        exact Real.sqrt_le_sqrt hsq
      have hx_sq : cVecNormSq x ≤ 11 * cVecNormSq μ + 1.1 * cVecNormSq y := by
        unfold cVecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have htr : ‖μ i + y i‖ ≤ ‖μ i‖ + ‖y i‖ := norm_add_le _ _
        have hsq' : ‖μ i + y i‖ ^ 2 ≤ (‖μ i‖ + ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
        have ham : 0 ≤ (10 * ‖μ i‖ - ‖y i‖) ^ 2 := sq_nonneg _
        nlinarith
      have hsum_bd : ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖ ≤ 11 * M_x x := by
        calc ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖
            ≤ ∑ m ∈ Finset.range N, ‖p m (fun _ => x)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range N, (10 / 11 : ℝ) ^ m * M_x x :=
              Finset.sum_le_sum fun m _ => (hp_eval_sum x).1 m
          _ = (∑ m ∈ Finset.range N, (10 / 11 : ℝ) ^ m) * M_x x := (Finset.sum_mul _ _ _).symm
          _ ≤ 11 * M_x x := mul_le_mul_of_nonneg_right (hgeom_sum N) (hM_x_nn x)
      have hquad_coeff : 1.21 * (c_f + 2) * (1.1 * cVecNormSq y) ≤ (0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ i : Fin k, (Z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (Z i)
        have hc : 1.21 * (c_f + 2) * 1.1 * (2 * δ_cut) ≤ 0.45 := by nlinarith
        calc 1.21 * (c_f + 2) * (1.1 * cVecNormSq y)
            ≤ 1.21 * (c_f + 2) * (1.1 * ((2 * δ_cut) * ∑ i : Fin k, (Z i) ^ 2)) := by
              have h1 : 0 ≤ 1.21 * (c_f + 2) * 1.1 := by linarith
              nlinarith [hy_sq]
          _ = (1.21 * (c_f + 2) * 1.1 * (2 * δ_cut)) * ∑ i : Fin k, (Z i) ^ 2 := by ring
          _ ≤ 0.45 * ∑ i : Fin k, (Z i) ^ 2 := mul_le_mul_of_nonneg_right hc hsum_nn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖∑ m ∈ Finset.range N, p m (fun _ => x)‖ * Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2)
          ≤ (11 * M_x x) * Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hsum_bd (Real.exp_pos _).le
        _ ≤ C_μ * Real.exp ((0.45 : ℝ) * ∑ i : Fin k, (Z i) ^ 2 +
              (1.1 * cVecNorm w * cMatOpNorm A_T) * rZ) *
            Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp [M_x, C_μ]
            rw [← mul_assoc, mul_assoc (11 * C_f), ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have h1 : 1.21 * (c_f + 2) * cVecNormSq x ≤
                1.21 * (c_f + 2) * (11 * cVecNormSq μ) + 1.21 * (c_f + 2) * (1.1 * cVecNormSq y) := by
              nlinarith
            have h2 : 1.1 * cVecNorm w * cVecNorm x ≤
                1.1 * cVecNorm w * cVecNorm μ + (1.1 * cVecNorm w * cMatOpNorm A_T) * rZ := by
              have h3 : cVecNorm x ≤ cVecNorm μ + cMatOpNorm A_T * rZ := by linarith [hx_norm, hy_norm]
              nlinarith [cVecNorm_nonneg w]
            linarith
    have hFR_lim : ∀ᵐ Z ∂volume, Filter.Tendsto (fun N => F_R N Z) Filter.atTop (nhds (f_R Z)) :=
      Filter.Eventually.of_forall fun Z =>
        ((hp_eval_sum (fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)).2).mul_const
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence bound_R hFR_meas hbound_R_int hFR_bd hFR_lim
    have htend' := (htend.const_mul (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)).const_mul
      (detInvSqrtOneAdd (Ω * P_diag) * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)))
    simpa [gaussExp, F_R, f_R] using htend'
  -- Equality of limits!
  have hR_tend' : Filter.Tendsto (fun N : ℕ =>
      gaussExp k (fun Z =>
        (∑ m ∈ Finset.range N, p m (fun _ => C_fac.mulVec (fun i => (Z i : ℂ)))) *
        Complex.exp ((∑ i : Fin k, w i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) -
          (1 / 2 : ℂ) * ∑ i : Fin k, (C_fac.mulVec (fun j => (Z j : ℂ)) i) *
            (P_diag.mulVec (C_fac.mulVec (fun j => (Z j : ℂ))) i))))
      Filter.atTop
      (nhds (detInvSqrtOneAdd (Ω * P_diag) *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, w i * (Γ.mulVec w i)) *
        gaussExp k (fun Z => R (fun i => μ i + A_T.mulVec (fun j => (Z j : ℂ)) i)))) := by
    simpa only [hpoly_step] using hR_tend
  exact tendsto_nhds_unique hL_tend hR_tend'

end StsE2E


