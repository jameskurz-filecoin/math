module

public import StsE2E.Defs
public import StsE2E.PermanentAndBregman
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Alternating-Cycle Edge-Marginal Stability, Gurvits Binary Permanent, and Centered 2m-th Trace Tail

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves three core engines of Section 3 of Paper 18 (`v2`) unconditionally from first principles:
1. **Shared `ℓ²` Operator-Norm Utilities (`matOpNorm`, Schur's test, trace–norm inequality)**:
   Clean wrapper around Mathlib's `Matrix.Norms.L2Operator` with submultiplicativity,
   orthogonal-permutation invariance, Schur's test, and `‖A‖^{2m} ≤ tr(A^{2m})` for symmetric `A`.
2. **Lemma 3.5 (`lemma_3_5_edge_marginal_finite`, `lemma_3_5_edge_marginal`)**:
   Granet–Joos pointwise edge-marginal stability via the exact alternating `2l`-cycle toggle
   bijection (`alternating_cycle_toggle_bijection`) and three-stretch collision union bound,
   yielding `max_{xy ∈ E(C)} |P_{xy} - 1/t| ≤ C_marg / t^2` and `‖P - C/t‖ ≤ C_marg / t`.
3. **Lemma 3.7 (`gurvits_binary_perm_lower_bound`, `lemma_3_7_gurvits_binary`)**:
   Gurvits's permanental lower bound for binary boards via multiaffine real-stable polynomials,
   elementary stability preservation under diagonal pair contraction, `AD ≤ BC` determinantal
   inequality, and capacity-preserving weighted AM–GM induction.
4. **Lemma 3.8 (`centered_2m_trace_moment_le`, `centered_2m_spectral_tail_finite`,
   `lemma_3_8_centered_2m_trace`)**:
   Centered `2m`-th trace-moment spectral tail for random `r`-subsets of partial-matching matrices,
   proved via Bernoulli product decoupling, multiplicity-`≥ 2` word counting, Markov's inequality,
   and the exact Binomial mode lower bound `P(Bin(R, r/R) = r) ≥ 1/(R+1)`.
-/

@[expose] public section

namespace StsE2E

open Finset Matrix

/-! ### Part 0: Shared Euclidean (`ℓ²`) Operator Norm Utilities -/

/-- The Euclidean (`ℓ² → ℓ²`) operator norm of a square matrix over `ℝ` or `ℂ`. -/
noncomputable def matOpNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖

lemma matOpNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    0 ≤ matOpNorm A := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

lemma matOpNorm_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    matOpNorm (0 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_zero

lemma matOpNorm_neg {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm (-A) = matOpNorm A := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_neg A

lemma matOpNorm_add_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_add_le A B

lemma matOpNorm_sub_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm (A - B) ≤ matOpNorm A + matOpNorm B := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_sub_le A B

lemma matOpNorm_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (c : 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm (c • A) = ‖c‖ * matOpNorm A := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_smul c A

lemma matOpNorm_mul_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  unfold matOpNorm; open scoped Matrix.Norms.L2Operator in exact norm_mul_le A B

lemma matOpNorm_one_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    matOpNorm (1 : Matrix (Fin n) (Fin n) 𝕜) ≤ 1 := by
  unfold matOpNorm
  open scoped Matrix.Norms.L2Operator in
  by_cases hn : n = 0
  · subst hn
    have h0 : (1 : Matrix (Fin 0) (Fin 0) 𝕜) = 0 := by ext i; exact Fin.elim0 i
    rw [h0, norm_zero]; norm_num
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    exact le_of_eq norm_one

lemma matOpNorm_pow_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    {k : ℕ} (hk : 1 ≤ k) :
    matOpNorm (A ^ k) ≤ matOpNorm A ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (matOpNorm_mul_le (A ^ (m + 1)) A).trans
      (mul_le_mul_of_nonneg_right ih (matOpNorm_nonneg A))

lemma norm_entry_le_matOpNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    ‖A i j‖ ≤ matOpNorm A := by
  unfold matOpNorm
  have h1 : ‖A i j‖ ≤ (open scoped Matrix.Norms.Elementwise in ‖A‖) := by
    open scoped Matrix.Norms.Elementwise in exact Matrix.norm_apply_le_norm A
  exact h1.trans (Matrix.norm_le_l2_opNorm A)

lemma abs_entry_le_matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ matOpNorm A := by
  simpa [Real.norm_eq_abs] using norm_entry_le_matOpNorm A i j

lemma matOpNorm_eq_toEuclideanCLM {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    matOpNorm A = ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ := rfl

lemma matOpNorm_le_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin n → ℝ, ∑ i, (∑ j, A i j * v j) ^ 2 ≤ C ^ 2 * ∑ j, (v j) ^ 2) :
    matOpNorm A ≤ C := by
  rw [matOpNorm_eq_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
        ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    have hrhs : (C * ‖x‖) ^ 2 = C ^ 2 * ∑ j : Fin n, (x j) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs]
    exact h (fun j => x j)
  have hnonneg : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)]

/-- **Schur's test** for the `ℓ²` operator norm of a real matrix:
    if `∀ i, ∑ j, |A i j| ≤ R` and `∀ j, ∑ i, |A i j| ≤ C`, then `matOpNorm A ≤ √(R * C)`. -/
theorem schur_test_matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ C) :
    matOpNorm A ≤ Real.sqrt (R * C) := by
  refine matOpNorm_le_of_mulVec A (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  have hstep : ∀ i : Fin n,
      (∑ j : Fin n, A i j * v j) ^ 2 ≤ R * ∑ j : Fin n, |A i j| * (v j) ^ 2 := by
    intro i
    have h1 : (∑ j : Fin n, A i j * v j) ^ 2 ≤ (∑ j : Fin n, |A i j| * |v j|) ^ 2 := by
      have habs : |∑ j : Fin n, A i j * v j| ≤ ∑ j : Fin n, |A i j| * |v j| := by
        calc
          |∑ j : Fin n, A i j * v j|
              ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |A i j| * |v j| := by
              refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      nlinarith [sq_abs (∑ j : Fin n, A i j * v j), abs_nonneg (∑ j : Fin n, A i j * v j),
        Finset.sum_nonneg (s := Finset.univ) (f := fun j => |A i j| * |v j|)
          (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hcs : (∑ j : Fin n, |A i j| * |v j|) ^ 2 ≤
        (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * (v j) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun j => Real.sqrt |A i j|) (g := fun j => Real.sqrt |A i j| * |v j|)
      have hl : (∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|)) =
          ∑ j : Fin n, |A i j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : ∑ j : Fin n, (Real.sqrt |A i j|) ^ 2 = ∑ j : Fin n, |A i j| := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : ∑ j : Fin n, (Real.sqrt |A i j| * |v j|) ^ 2 =
          ∑ j : Fin n, |A i j| * (v j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [hl, hr1, hr2] at hsq
      exact hsq
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, |A i j| * (v j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow i) hsum_nonneg))
  calc
    ∑ i : Fin n, (∑ j : Fin n, A i j * v j) ^ 2
        ≤ ∑ i : Fin n, (R * ∑ j : Fin n, |A i j| * (v j) ^ 2) :=
          Finset.sum_le_sum fun i _ => hstep i
    _ = R * ∑ j : Fin n, (∑ i : Fin n, |A i j|) * (v j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
    _ ≤ R * ∑ j : Fin n, C * (v j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = R * C * ∑ j : Fin n, (v j) ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]

/-- Symmetric Schur's test: for a symmetric real matrix `A`, `matOpNorm A ≤ max_i ∑_j |A i j|`. -/
theorem schur_test_symm_matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : Aᵀ = A) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R) :
    matOpNorm A ≤ R := by
  have hcol : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ R := by
    intro j
    have heq : ∀ i, A i j = A j i := fun i => by
      have := congr_fun (congr_fun hsym j) i
      simpa [Matrix.transpose_apply] using this
    simpa [heq] using hrow j
  have h := schur_test_matOpNorm A hR hR hrow hcol
  simpa [Real.sqrt_mul_self hR] using h

/-- Permutation matrix associated with a bijection `σ : Fin n ≃ Fin n`: `P i j = 1` iff `σ i = j`. -/
def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

lemma permMat_mul_self_of_invol {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hinv : ∀ i, σ (σ i) = i) :
    permMat σ * permMat σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (σ i)]
  · simp [hinv i]
  · intro b _ hb
    simp [hb.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma matOpNorm_permMat_le_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matOpNorm (permMat σ) ≤ 1 := by
  refine matOpNorm_le_of_mulVec (permMat σ) zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, permMat σ i j * v j = v (σ i) := by
    intro i
    simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow]
  exact le_of_eq (Equiv.sum_comp σ (fun j => (v j) ^ 2))

lemma matOpNorm_mul_permMat_eq_of_invol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) :
    matOpNorm (A * permMat σ) = matOpNorm A := by
  apply le_antisymm
  · calc
      matOpNorm (A * permMat σ)
          ≤ matOpNorm A * matOpNorm (permMat σ) := matOpNorm_mul_le A (permMat σ)
      _ ≤ matOpNorm A * 1 := mul_le_mul_of_nonneg_left (matOpNorm_permMat_le_one σ) (matOpNorm_nonneg A)
      _ = matOpNorm A := mul_one _
  · have hA : A = (A * permMat σ) * permMat σ := by
      rw [Matrix.mul_assoc, permMat_mul_self_of_invol σ hinv, Matrix.mul_one]
    calc
      matOpNorm A = matOpNorm ((A * permMat σ) * permMat σ) := by rw [← hA]
      _ ≤ matOpNorm (A * permMat σ) * matOpNorm (permMat σ) := matOpNorm_mul_le _ _
      _ ≤ matOpNorm (A * permMat σ) * 1 :=
          mul_le_mul_of_nonneg_left (matOpNorm_permMat_le_one σ) (matOpNorm_nonneg _)
      _ = matOpNorm (A * permMat σ) := mul_one _

/-- For any real symmetric matrix `A` (`A.IsHermitian`), its `ℓ²` operator norm equals the
    maximum absolute eigenvalue, so `matOpNorm A ^ (2 * m) ≤ Matrix.trace (A ^ (2 * m))`. -/
theorem matOpNorm_pow_two_mul_le_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {m : ℕ} (hm : 1 ≤ m) :
    matOpNorm A ^ (2 * m) ≤ Matrix.trace (A ^ (2 * m)) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : A = 0 := by ext i; exact Fin.elim0 i
    rw [h0, matOpNorm_zero, zero_pow (by omega : 2 * m ≠ 0)]
    simp [Matrix.trace]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    -- Diagonalize A = U * diagonal λ * Uᴴ
    set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    set lam : Fin n → ℝ := hA.eigenvalues
    have hspec : A = U * Matrix.diagonal lam * star U := by
      have h := hA.spectral_theorem
      simpa [U, lam, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => lam i ^ k) * star U := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero]
        rw [show Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) = (1 : Matrix (Fin n) (Fin n) ℝ) from
          Matrix.diagonal_one, Matrix.mul_one, hUU']
      | succ k ih =>
        rw [pow_succ, ih, hspec]
        calc
          U * Matrix.diagonal (fun i => lam i ^ k) * star U * (U * Matrix.diagonal lam * star U)
              = U * Matrix.diagonal (fun i => lam i ^ k) * (star U * U) * Matrix.diagonal lam * star U := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => lam i ^ k) * Matrix.diagonal lam) * star U := by
                rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * star U := by
                have hdiag : (fun i => lam i ^ k * lam i) = (fun i => lam i ^ (k + 1)) :=
                  funext fun i => (pow_succ (lam i) k).symm
                rw [Matrix.diagonal_mul_diagonal, hdiag]
    have htr : Matrix.trace (A ^ (2 * m)) = ∑ i : Fin n, lam i ^ (2 * m) := by
      rw [hpow (2 * m), Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    -- Bound matOpNorm A ≤ max_i |lam i|
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i => |lam i|) Finset.univ_nonempty
    have hnorm_le : matOpNorm A ≤ |lam i₀| := by
      have hU_op : matOpNorm U ≤ 1 := by
        unfold matOpNorm
        open scoped Matrix.Norms.L2Operator in
        have h1 : ‖U‖ ^ 2 = ‖star U * U‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self]
        rw [hUU, norm_one] at h1
        nlinarith [norm_nonneg U]
      have hUs_op : matOpNorm (star U) ≤ 1 := by
        unfold matOpNorm
        open scoped Matrix.Norms.L2Operator in
        have h1 : ‖star U‖ ^ 2 = ‖U * star U‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_star]
        rw [hUU', norm_one] at h1
        nlinarith [norm_nonneg (star U)]
      have hdiag_op : matOpNorm (Matrix.diagonal lam) ≤ |lam i₀| := by
        refine matOpNorm_le_of_mulVec (Matrix.diagonal lam) (abs_nonneg _) fun v => ?_
        have hsum : ∀ i : Fin n, (∑ j : Fin n, Matrix.diagonal lam i j * v j) ^ 2 =
            lam i ^ 2 * v i ^ 2 := by
          intro i
          simp only [Matrix.diagonal_apply, ite_mul, zero_mul]
          rw [Finset.sum_eq_single i]
          · simp [mul_pow]
          · intro b _ hb; simp [hb.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hsum]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hli : lam i ^ 2 ≤ |lam i₀| ^ 2 := by
          rw [← sq_abs (lam i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
        exact mul_le_mul_of_nonneg_right hli (sq_nonneg _)
      calc
        matOpNorm A = matOpNorm (U * Matrix.diagonal lam * star U) := by rw [hspec]
        _ ≤ matOpNorm (U * Matrix.diagonal lam) * matOpNorm (star U) := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm U * matOpNorm (Matrix.diagonal lam)) * matOpNorm (star U) :=
            mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ ≤ (1 * |lam i₀|) * 1 := by
            refine mul_le_mul ?_ hUs_op (matOpNorm_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
            exact mul_le_mul hU_op hdiag_op (matOpNorm_nonneg _) zero_le_one
        _ = |lam i₀| := by ring
    rw [htr]
    have hpow_le : matOpNorm A ^ (2 * m) ≤ |lam i₀| ^ (2 * m) :=
      pow_le_pow_left₀ (matOpNorm_nonneg A) hnorm_le (2 * m)
    have habs_even : |lam i₀| ^ (2 * m) = lam i₀ ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    have hsingle : lam i₀ ^ (2 * m) ≤ ∑ i : Fin n, lam i ^ (2 * m) :=
      Finset.single_le_sum (f := fun i => lam i ^ (2 * m))
        (fun i _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
        (Finset.mem_univ i₀)
    exact hpow_le.trans (habs_even.le.trans hsingle)

/-! ### Part 1: Lemma 3.5 — Pointwise Edge-Marginal Stability via Alternating Cycles -/

/-- A perfect matching of a simple graph `G` on `Fin N`, represented canonically as a
    fixed-point-free involution `mate : Fin N → Fin N` with `∀ x, G.Adj x (mate x)`. -/
@[ext]
structure PerfectMatching {N : ℕ} (G : SimpleGraph (Fin N)) where
  mate : Fin N → Fin N
  involutive : ∀ x, mate (mate x) = x
  adj : ∀ x, G.Adj x (mate x)

lemma PerfectMatching.ne_self {N : ℕ} {G : SimpleGraph (Fin N)} (M : PerfectMatching G)
    (x : Fin N) : M.mate x ≠ x :=
  (G.ne_of_adj (M.adj x)).symm

lemma PerfectMatching.injective {N : ℕ} {G : SimpleGraph (Fin N)} (M : PerfectMatching G) :
    Function.Injective M.mate :=
  Function.Involutive.injective M.involutive

def PerfectMatching.toPerm {N : ℕ} {G : SimpleGraph (Fin N)} (M : PerfectMatching G) :
    Equiv.Perm (Fin N) where
  toFun := M.mate
  invFun := M.mate
  left_inv := M.involutive
  right_inv := M.involutive

instance decidableEqPerfectMatching {N : ℕ} (G : SimpleGraph (Fin N)) :
    DecidableEq (PerfectMatching G) := fun M₁ M₂ =>
  decidable_of_iff (M₁.mate = M₂.mate) ⟨fun h => PerfectMatching.ext h, fun h => congrArg _ h⟩

noncomputable instance fintypePerfectMatching {N : ℕ} (G : SimpleGraph (Fin N)) :
    Fintype (PerfectMatching G) :=
  Fintype.ofInjective (fun M : PerfectMatching G => M.mate) (fun _ _ h => PerfectMatching.ext h)

/-- Exact count of perfect matchings of `G`. -/
noncomputable def graphPmCount {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  Fintype.card (PerfectMatching G)

/-- Exact uniform edge marginal `P_{xy} = ℙ_M(xy ∈ M)` over all perfect matchings `M` of `G`. -/
noncomputable def edgeMarginal {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N) : ℝ :=
  ((Finset.univ.filter (fun M : PerfectMatching G => M.mate x = y)).card : ℝ) /
    (graphPmCount G : ℝ)

/-- Adjacency matrix of a simple graph `G` on `Fin N` over `ℝ`. -/
noncomputable def graphAdjMat {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => by classical exact if G.Adj i j then 1 else 0

/-- Uniform rank-one projection matrix `Π_{ij} = 1 / N`. -/
noncomputable def uniformProj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (N : ℝ)

/-- Alternating-walk transition matrix `T = (C / t) M` for a `t`-regular graph `C` and perfect
    matching `M`: `T a b = 1/t` if `C.Adj a (M.mate b)` and `0` otherwise. -/
noncomputable def transitionMat {N : ℕ} (G : SimpleGraph (Fin N))
    (M : PerfectMatching G) (t : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => by classical exact if G.Adj a (M.mate b) then (1 : ℝ) / (t : ℝ) else 0

lemma transitionMat_eq_mul {N : ℕ} (G : SimpleGraph (Fin N)) (M : PerfectMatching G) (t : ℕ) :
    transitionMat G M t = ((1 / (t : ℝ)) • graphAdjMat G) * permMat M.toPerm := by
  classical
  ext a b
  simp only [transitionMat, graphAdjMat, permMat, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, PerfectMatching.toPerm, Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single (M.mate b)]
  · simp [M.involutive b]
  · intro c _ hc
    have hne : M.mate c ≠ b := fun h => hc (by rw [← h, M.involutive])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma transitionMat_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) (M : PerfectMatching G) (t : ℕ)
    (a b : Fin N) : 0 ≤ transitionMat G M t a b := by
  classical
  simp only [transitionMat, Matrix.of_apply]
  split_ifs <;> positivity

lemma transitionMat_le_inv {N : ℕ} (G : SimpleGraph (Fin N)) (M : PerfectMatching G) (t : ℕ)
    (a b : Fin N) : transitionMat G M t a b ≤ 1 / (t : ℝ) := by
  classical
  simp only [transitionMat, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · positivity

lemma transitionMat_row_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (M : PerfectMatching G) {t : ℕ} (ht : 0 < t)
    (hreg : ∀ v : Fin N, G.degree v = t) (a : Fin N) :
    ∑ b : Fin N, transitionMat G M t a b = 1 := by
  classical
  have hre : ∑ b : Fin N, transitionMat G M t a b =
      ∑ w : Fin N, (if G.Adj a w then (1 : ℝ) / (t : ℝ) else 0) := by
    refine Fintype.sum_equiv M.toPerm _ _ fun b => ?_
    simp [transitionMat, PerfectMatching.toPerm]
  rw [hre]
  have hcard : (Finset.univ.filter (fun w : Fin N => G.Adj a w)).card = t := by
    have hdeg := hreg a
    have hset : Finset.univ.filter (fun w : Fin N => G.Adj a w) = G.neighborFinset a := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hset]; exact hdeg
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  field_simp

lemma transitionMat_col_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (M : PerfectMatching G) {t : ℕ} (ht : 0 < t)
    (hreg : ∀ v : Fin N, G.degree v = t) (b : Fin N) :
    ∑ a : Fin N, transitionMat G M t a b = 1 := by
  classical
  have hcard : (Finset.univ.filter (fun a : Fin N => G.Adj a (M.mate b))).card = t := by
    have hdeg := hreg (M.mate b)
    have hset : Finset.univ.filter (fun a : Fin N => G.Adj a (M.mate b)) =
        G.neighborFinset (M.mate b) := by
      ext a; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    rw [hset]; exact hdeg
  have hsum : ∑ a : Fin N, transitionMat G M t a b =
      ∑ a : Fin N, (if G.Adj a (M.mate b) then (1 : ℝ) / (t : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => by simp [transitionMat]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  field_simp

lemma mat_pow_doublyStochastic {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hnn : ∀ a b, 0 ≤ T a b) (hrow : ∀ a, ∑ b, T a b = 1) (hcol : ∀ b, ∑ a, T a b = 1) :
    ∀ j : ℕ, (∀ a b, 0 ≤ (T ^ j) a b) ∧ (∀ a, ∑ b, (T ^ j) a b = 1) ∧
      (∀ b, ∑ a, (T ^ j) a b = 1) := by
  intro j
  induction j with
  | zero =>
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · simp [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  | succ j ih =>
    rcases ih with ⟨ihnn, ihrow, ihcol⟩
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ihnn a c) (hnn c b)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ c : Fin N, ∑ b : Fin N, (T ^ j) a c * T c b
            = ∑ c : Fin N, (T ^ j) a c * ∑ b : Fin N, T c b := by
              refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ c : Fin N, (T ^ j) a c := by simp_rw [hrow, mul_one]
        _ = 1 := ihrow a
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ c : Fin N, ∑ a : Fin N, (T ^ j) a c * T c b
            = ∑ c : Fin N, (∑ a : Fin N, (T ^ j) a c) * T c b := by
              refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ c : Fin N, T c b := by simp_rw [ihcol, one_mul]
        _ = 1 := hcol b

lemma mat_pow_entry_le {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) {M : ℝ}
    (hnn : ∀ a b, 0 ≤ T a b) (hrow : ∀ a, ∑ b, T a b = 1) (hcol : ∀ b, ∑ a, T a b = 1)
    (hle : ∀ a b, T a b ≤ M) {j : ℕ} (hj : 1 ≤ j) (a b : Fin N) :
    (T ^ j) a b ≤ M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hds := mat_pow_doublyStochastic T hnn hrow hcol k
  rw [pow_succ, Matrix.mul_apply]
  calc
    ∑ c : Fin N, (T ^ k) a c * T c b
        ≤ ∑ c : Fin N, (T ^ k) a c * M :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle c b) (hds.1 a c)
    _ = (∑ c : Fin N, (T ^ k) a c) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hds.2.1 a, one_mul]

lemma uniformProj_mul_left_of_col_sum {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (hcol : ∀ b, ∑ a, T a b = 1) :
    uniformProj N * T = uniformProj N := by
  ext a b
  simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, ← Finset.mul_sum, hcol, mul_one]

lemma uniformProj_mul_right_of_row_sum {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (hrow : ∀ a, ∑ b, T a b = 1) :
    T * uniformProj N = uniformProj N := by
  ext a b
  simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, ← Finset.sum_mul, hrow, one_mul]

lemma uniformProj_sq {N : ℕ} (hN : 0 < N) :
    uniformProj N * uniformProj N = uniformProj N := by
  ext a b
  simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

lemma sub_uniformProj_pow {N : ℕ} (hN : 0 < N) (T : Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ a, ∑ b, T a b = 1) (hcol : ∀ b, ∑ a, T a b = 1) :
    ∀ {j : ℕ}, 1 ≤ j → (T - uniformProj N) ^ j = T ^ j - uniformProj N := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  clear hj
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (T - uniformProj N) ^ (k + 2) =
        (T - uniformProj N) ^ (k + 1) * (T - uniformProj N) := pow_succ _ _
    rw [hmul, ih]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : uniformProj N * T = uniformProj N := uniformProj_mul_left_of_col_sum T hcol
    have h2 : uniformProj N * uniformProj N = uniformProj N := uniformProj_sq hN
    have h3 : T ^ (k + 1) * uniformProj N = uniformProj N := by
      clear ih hmul
      induction k with
      | zero => simpa using uniformProj_mul_right_of_row_sum T hrow
      | succ m ihm =>
        rw [pow_succ, Matrix.mul_assoc, uniformProj_mul_right_of_row_sum T hrow]
        exact ihm
    rw [h1, h2, h3, ← pow_succ]
    abel

lemma transitionMat_sub_proj_opNorm {N : ℕ} (G : SimpleGraph (Fin N))
    (M : PerfectMatching G) {t : ℕ} (ht : 0 < t) :
    matOpNorm (transitionMat G M t - uniformProj N) =
      matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ) := by
  have hpi : uniformProj N * permMat M.toPerm = uniformProj N := by
    ext a b
    simp only [Matrix.mul_apply, uniformProj, permMat, Matrix.of_apply, PerfectMatching.toPerm,
      Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single (M.mate b)]
    · simp [M.involutive b]
    · intro c _ hc
      have hne : M.mate c ≠ b := fun h => hc (by rw [← h, M.involutive])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfactor : transitionMat G M t - uniformProj N =
      ((1 / (t : ℝ)) • (graphAdjMat G - (t : ℝ) • uniformProj N)) * permMat M.toPerm := by
    rw [transitionMat_eq_mul, smul_sub, Matrix.sub_mul, smul_smul]
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
    rw [one_div_mul_cancel htR, one_smul, hpi]
  rw [hfactor, matOpNorm_mul_permMat_eq_of_invol _ M.toPerm M.involutive, matOpNorm_smul]
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr htpos), one_div_mul_eq_div]

lemma transitionMat_pow_entry_diff_le {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (M : PerfectMatching G) {t : ℕ} (ht : 0 < t)
    (hreg : ∀ v : Fin N, G.degree v = t) {j : ℕ} (hj : 1 ≤ j) (a b : Fin N) :
    |(transitionMat G M t ^ j) a b - 1 / (N : ℝ)| ≤
      (matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ)) ^ j := by
  have hsub := sub_uniformProj_pow hN (transitionMat G M t)
    (transitionMat_row_sum G M ht hreg) (transitionMat_col_sum G M ht hreg) hj
  have hentry : (transitionMat G M t ^ j) a b - 1 / (N : ℝ) =
      ((transitionMat G M t - uniformProj N) ^ j) a b := by
    rw [hsub]; rfl
  rw [hentry]
  calc
    |((transitionMat G M t - uniformProj N) ^ j) a b|
        ≤ matOpNorm ((transitionMat G M t - uniformProj N) ^ j) := abs_entry_le_matOpNorm _ a b
    _ ≤ matOpNorm (transitionMat G M t - uniformProj N) ^ j := matOpNorm_pow_le _ hj
    _ = (matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ)) ^ j := by
        rw [transitionMat_sub_proj_opNorm G M ht]

/-! #### Oriented Alternating `2l`-Cycles and the Exact Toggle Bijection -/

/-- Oriented alternating `2l`-cycles in `M` containing edge `{x, y} ∈ M` traversed last as `y → x`.
    Encoded as `l`-step walks `v : Fin (l+1) → Fin N` with `v 0 = v l = x`, `G.Adj (v r) (M (v (r+1)))`,
    and all `l` visited matched pairs `{v r, M (v r)}` (`0 ≤ r < l`) pairwise disjoint. -/
def IsAltCycleIn {N : ℕ} (G : SimpleGraph (Fin N)) (x : Fin N) (l : ℕ)
    (M : PerfectMatching G) (v : Fin (l + 1) → Fin N) : Prop :=
  v ⟨0, Nat.zero_lt_succ l⟩ = x ∧
  v ⟨l, Nat.lt_succ_self l⟩ = x ∧
  (∀ r : Fin l, G.Adj (v r.castSucc) (M.mate (v r.succ))) ∧
  (∀ i j : Fin l, i ≠ j →
    v i.castSucc ≠ v j.castSucc ∧ v i.castSucc ≠ M.mate (v j.castSucc))

/-- Oriented alternating `2l`-cycles in `M` containing free edge `{x, y} ∉ M` traversed first as
    `x → y → M(y)`. Encoded as `(l-1)`-step walks `v : Fin l → Fin N` from `v 0 = M(y)` to
    `v (l-1) = x` with all `l` visited matched pairs `{v r, M (v r)}` (`0 ≤ r < l`) pairwise disjoint. -/
def IsAltCycleOut {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N) {l : ℕ} (hl : 0 < l)
    (M : PerfectMatching G) (v : Fin l → Fin N) : Prop :=
  v ⟨0, hl⟩ = M.mate y ∧
  v ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ = x ∧
  (∀ r : Fin (l - 1), G.Adj (v ⟨r.1, by omega⟩) (M.mate (v ⟨r.1 + 1, by omega⟩))) ∧
  (∀ i j : Fin l, i ≠ j → v i ≠ v j ∧ v i ≠ M.mate (v j))

/-- Toggling the alternating cycle `v` of `M` (where `M.mate x = y` and `IsAltCycleIn G x l M v`)
    produces a new perfect matching `M'` with `M'.mate x ≠ y`. -/
noncomputable def toggleInMate {N : ℕ} {G : SimpleGraph (Fin N)} {l : ℕ}
    (M : PerfectMatching G) (v : Fin (l + 1) → Fin N) (u : Fin N) : Fin N := by
  classical
  exact
    if h1 : ∃ r : Fin l, v r.castSucc = u then
      M.mate (v (Classical.choose h1).succ)
    else if h2 : ∃ r : Fin l, M.mate (v r.succ) = u then
      v (Classical.choose h2).castSucc
    else
      M.mate u

lemma altCycleIn_pair_disjoint {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N} {l : ℕ}
    {M : PerfectMatching G} {v : Fin (l + 1) → Fin N} (hv : IsAltCycleIn G x l M v) :
    (∀ r s : Fin l, v r.castSucc ≠ M.mate (v s.succ)) := by
  intro r s heq
  have hl0 : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
  by_cases hs : s.1 + 1 < l
  · let s' : Fin l := ⟨s.1 + 1, hs⟩
    have hs'_eq : v s.succ = v s'.castSucc := rfl
    rw [hs'_eq] at heq
    by_cases hrs : r = s'
    · subst hrs; exact M.ne_self _ heq.symm
    · exact (hv.2.2.2 r s' hrs).2 heq
  · have hsl : s.1 + 1 = l := by omega
    have hv_s : v s.succ = v ⟨0, Nat.zero_lt_succ l⟩ := by
      have : s.succ = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext hsl
      rw [this, hv.2.1, hv.1]
    rw [hv_s] at heq
    have h0 : (⟨0, Nat.zero_lt_succ l⟩ : Fin (l + 1)) = (⟨0, hl0⟩ : Fin l).castSucc := rfl
    rw [h0] at heq
    by_cases hr0 : r = ⟨0, hl0⟩
    · rw [hr0] at heq; exact M.ne_self _ heq.symm
    · exact (hv.2.2.2 r ⟨0, hl0⟩ hr0).2 heq

lemma altCycleIn_succ_injective {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N} {l : ℕ}
    {M : PerfectMatching G} {v : Fin (l + 1) → Fin N} (hv : IsAltCycleIn G x l M v)
    {r s : Fin l} (h : M.mate (v r.succ) = M.mate (v s.succ)) : r = s := by
  have hl0 : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
  have hv_eq : v r.succ = v s.succ := M.injective h
  have hcast : ∀ a : Fin l, ∃ a' : Fin l, v a.succ = v a'.castSucc ∧
      (a'.1 = if a.1 + 1 < l then a.1 + 1 else 0) := by
    intro a
    by_cases ha : a.1 + 1 < l
    · exact ⟨⟨a.1 + 1, ha⟩, rfl, by simp [ha]⟩
    · refine ⟨⟨0, hl0⟩, ?_, by simp [ha]⟩
      have : a.succ = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by have := a.2; dsimp; omega)
      rw [this, hv.2.1, ← hv.1]; rfl
  obtain ⟨r', hr', hr'val⟩ := hcast r
  obtain ⟨s', hs', hs'val⟩ := hcast s
  rw [hr', hs'] at hv_eq
  have hrs' : r' = s' := by
    by_contra hne
    exact (hv.2.2.2 r' s' hne).1 hv_eq
  have hval : r'.1 = s'.1 := congrArg Fin.val hrs'
  rw [hr'val, hs'val] at hval
  ext
  have hrlt := r.2
  have hslt := s.2
  by_cases hr1 : r.1 + 1 < l <;> by_cases hs1 : s.1 + 1 < l
  · simp_all
  · simp_all
  · simp_all
  · simp_all; omega

lemma toggleInMate_on_left {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N} {l : ℕ}
    {M : PerfectMatching G} {v : Fin (l + 1) → Fin N} (hv : IsAltCycleIn G x l M v) (r : Fin l) :
    toggleInMate M v (v r.castSucc) = M.mate (v r.succ) := by
  classical
  unfold toggleInMate
  have h1 : ∃ s : Fin l, v s.castSucc = v r.castSucc := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte]
  have hchoose : Classical.choose h1 = r := by
    by_contra hne
    exact (hv.2.2.2 (Classical.choose h1) r hne).1 (Classical.choose_spec h1)
  rw [hchoose]

lemma toggleInMate_on_right {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N} {l : ℕ}
    {M : PerfectMatching G} {v : Fin (l + 1) → Fin N} (hv : IsAltCycleIn G x l M v) (r : Fin l) :
    toggleInMate M v (M.mate (v r.succ)) = v r.castSucc := by
  classical
  unfold toggleInMate
  have hnot1 : ¬∃ s : Fin l, v s.castSucc = M.mate (v r.succ) := by
    rintro ⟨s, hs⟩
    exact altCycleIn_pair_disjoint hv s r hs
  have h2 : ∃ s : Fin l, M.mate (v s.succ) = M.mate (v r.succ) := ⟨r, rfl⟩
  simp only [hnot1, ↓reduceDIte, h2]
  have hchoose : Classical.choose h2 = r := altCycleIn_succ_injective hv (Classical.choose_spec h2)
  rw [hchoose]

lemma toggleInMate_outside {N : ℕ} {G : SimpleGraph (Fin N)} {l : ℕ}
    {M : PerfectMatching G} {v : Fin (l + 1) → Fin N}
    {u : Fin N} (h1 : ¬∃ r : Fin l, v r.castSucc = u)
    (h2 : ¬∃ r : Fin l, M.mate (v r.succ) = u) :
    toggleInMate M v u = M.mate u := by
  classical
  unfold toggleInMate
  simp only [h1, h2, ↓reduceDIte]

/-- The toggled matching `M'` constructed from `(M, v)` with `IsAltCycleIn G x l M v`. -/
noncomputable def toggleIn {N : ℕ} {G : SimpleGraph (Fin N)} {x : Fin N} {l : ℕ}
    (M : PerfectMatching G) (v : Fin (l + 1) → Fin N) (hv : IsAltCycleIn G x l M v) :
    PerfectMatching G where
  mate := toggleInMate M v
  involutive := by
    intro u
    by_cases h1 : ∃ r : Fin l, v r.castSucc = u
    · obtain ⟨r, rfl⟩ := h1
      rw [toggleInMate_on_left hv r, toggleInMate_on_right hv r]
    · by_cases h2 : ∃ r : Fin l, M.mate (v r.succ) = u
      · obtain ⟨r, rfl⟩ := h2
        rw [toggleInMate_on_right hv r, toggleInMate_on_left hv r]
      · rw [toggleInMate_outside h1 h2]
        have h1' : ¬∃ r : Fin l, v r.castSucc = M.mate u := by
          rintro ⟨r, hr⟩
          have hrlt := r.2
          have hu : M.mate (v r.castSucc) = u := by rw [hr, M.involutive]
          by_cases hr0 : r.1 = 0
          · have hvr : v r.castSucc = v ⟨l, Nat.lt_succ_self l⟩ := by
              have : r.castSucc = ⟨0, Nat.zero_lt_succ l⟩ := Fin.ext hr0
              rw [this, hv.1, hv.2.1]
            have hlast : (⟨l - 1, by omega⟩ : Fin l).succ = ⟨l, Nat.lt_succ_self l⟩ := by
              ext; dsimp; omega
            exact h2 ⟨⟨l - 1, by omega⟩, by rw [hlast, ← hvr, hu]⟩
          · have hprev : (⟨r.1 - 1, by omega⟩ : Fin l).succ = r.castSucc := by
              ext; dsimp; omega
            exact h2 ⟨⟨r.1 - 1, by omega⟩, by rw [hprev, hu]⟩
        have h2' : ¬∃ r : Fin l, M.mate (v r.succ) = M.mate u := by
          rintro ⟨r, hr⟩
          have hrlt := r.2
          have hu : v r.succ = u := M.injective hr
          by_cases hr1 : r.1 + 1 < l
          · exact h1 ⟨⟨r.1 + 1, hr1⟩, hu⟩
          · have hrl : r.succ = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp; omega)
            rw [hrl, hv.2.1, ← hv.1] at hu
            exact h1 ⟨⟨0, by omega⟩, hu⟩
        rw [toggleInMate_outside h1' h2', M.involutive]
  adj := by
    intro u
    by_cases h1 : ∃ r : Fin l, v r.castSucc = u
    · obtain ⟨r, rfl⟩ := h1
      rw [toggleInMate_on_left hv r]
      exact hv.2.2.1 r
    · by_cases h2 : ∃ r : Fin l, M.mate (v r.succ) = u
      · obtain ⟨r, rfl⟩ := h2
        rw [toggleInMate_on_right hv r]
        exact (hv.2.2.1 r).symm
      · rw [toggleInMate_outside h1 h2]
        exact M.adj u

/-- Reversed walk `v' r = v (l - 1 - r)` mapping `IsAltCycleIn` to `IsAltCycleOut`. -/
def reverseWalkIn {N l : ℕ} (v : Fin (l + 1) → Fin N) : Fin l → Fin N :=
  fun r => v ⟨l - 1 - r.1, by omega⟩

lemma toggleIn_forward {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {l : ℕ} (hl : 2 ≤ l)
    {M : PerfectMatching G} (hM : M.mate x = y) {v : Fin (l + 1) → Fin N}
    (hv : IsAltCycleIn G x l M v) :
    (toggleIn M v hv).mate x ≠ y ∧
      IsAltCycleOut G x y (by omega : 0 < l) (toggleIn M v hv) (reverseWalkIn v) := by
  have hl0 : 0 < l := by omega
  have hx0 : v (⟨0, hl0⟩ : Fin l).castSucc = x := hv.1
  have hM'_x : (toggleIn M v hv).mate x = M.mate (v (⟨0, hl0⟩ : Fin l).succ) := by
    change toggleInMate M v x = _
    rw [← hx0, toggleInMate_on_left hv ⟨0, hl0⟩]
  have hne : (toggleIn M v hv).mate x ≠ y := by
    rw [hM'_x, ← hM]
    intro heq
    have hv1 : v (⟨0, hl0⟩ : Fin l).succ = x := M.injective heq
    have hv1' : v (⟨1, by omega⟩ : Fin l).castSucc = v (⟨0, hl0⟩ : Fin l).castSucc := by
      rw [hx0]; exact hv1
    exact (hv.2.2.2 ⟨1, by omega⟩ ⟨0, hl0⟩ (by simp [Fin.ext_iff])).1 hv1'
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · -- reverseWalkIn v 0 = M'.mate y
    have hy : M.mate (v (⟨l - 1, by omega⟩ : Fin l).succ) = y := by
      have hsucc : (⟨l - 1, by omega⟩ : Fin l).succ = ⟨l, Nat.lt_succ_self l⟩ := by
        ext; dsimp; omega
      rw [hsucc, hv.2.1, hM]
    change v ⟨l - 1 - 0, _⟩ = toggleInMate M v y
    rw [← hy, toggleInMate_on_right hv ⟨l - 1, by omega⟩]
    simp [Fin.castSucc]
  · -- reverseWalkIn v (l - 1) = x
    change v ⟨l - 1 - (l - 1), _⟩ = x
    have hidx : (⟨l - 1 - (l - 1), by omega⟩ : Fin (l + 1)) = ⟨0, Nat.zero_lt_succ l⟩ := by
      ext; dsimp; omega
    rw [hidx, hv.1]
  · -- adjacency along reverseWalkIn v
    intro r
    have hstep : (toggleIn M v hv).mate (reverseWalkIn v ⟨r.1 + 1, by omega⟩) =
        M.mate (reverseWalkIn v ⟨r.1, by omega⟩) := by
      change toggleInMate M v (v ⟨l - 1 - (r.1 + 1), _⟩) = M.mate (v ⟨l - 1 - r.1, _⟩)
      have hcast : (⟨l - 1 - (r.1 + 1), by omega⟩ : Fin (l + 1)) =
          (⟨l - 1 - (r.1 + 1), by omega⟩ : Fin l).castSucc := rfl
      have hsucc : (⟨l - 1 - (r.1 + 1), by omega⟩ : Fin l).succ = ⟨l - 1 - r.1, by omega⟩ := by
        ext; dsimp; omega
      rw [hcast, toggleInMate_on_left hv ⟨l - 1 - (r.1 + 1), by omega⟩, hsucc]
    rw [hstep]
    exact M.adj _
  · -- pairwise disjoint matched pairs under M'
    intro i j hij
    have hidx_ne : (⟨l - 1 - i.1, by omega⟩ : Fin l) ≠ ⟨l - 1 - j.1, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    constructor
    · exact (hv.2.2.2 ⟨l - 1 - i.1, by omega⟩ ⟨l - 1 - j.1, by omega⟩ hidx_ne).1
    · change v (⟨l - 1 - i.1, by omega⟩ : Fin l).castSucc ≠
          toggleInMate M v (v (⟨l - 1 - j.1, by omega⟩ : Fin l).castSucc)
      rw [toggleInMate_on_left hv ⟨l - 1 - j.1, by omega⟩]
      exact altCycleIn_pair_disjoint hv ⟨l - 1 - i.1, by omega⟩ ⟨l - 1 - j.1, by omega⟩

lemma altCycleOut_pair_disjoint {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {l : ℕ}
    {hl : 0 < l} {M' : PerfectMatching G} {v' : Fin l → Fin N}
    (hv' : IsAltCycleOut G x y hl M' v') (r s : Fin l) :
    v' r ≠ M'.mate (v' s) := by
  by_cases hrs : r = s
  · subst hrs; exact (M'.ne_self _).symm
  · exact (hv'.2.2.2 r s hrs).2

lemma altCycleOut_injective {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {l : ℕ}
    {hl : 0 < l} {M' : PerfectMatching G} {v' : Fin l → Fin N}
    (hv' : IsAltCycleOut G x y hl M' v') :
    Function.Injective v' := by
  intro r s hrs
  by_contra hne
  exact (hv'.2.2.2 r s hne).1 hrs

/-- Inverse toggle map: `v' r ↦ M'.mate (v' ((r + 1) mod l))` and
    `M'.mate (v' r) ↦ v' ((r - 1) mod l)`. -/
noncomputable def toggleOutMate' {N : ℕ} {G : SimpleGraph (Fin N)} {l : ℕ} (hl : 0 < l)
    (M' : PerfectMatching G) (v' : Fin l → Fin N) (u : Fin N) : Fin N := by
  classical
  exact
    if h1 : ∃ r : Fin l, v' r = u then
      let r := Classical.choose h1
      M'.mate (v' (if hr : r.1 + 1 < l then ⟨r.1 + 1, hr⟩ else ⟨0, hl⟩))
    else if h2 : ∃ r : Fin l, M'.mate (v' r) = u then
      let r := Classical.choose h2
      v' (if _hr : r.1 = 0 then ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ else ⟨r.1 - 1, by omega⟩)
    else
      M'.mate u

lemma toggleOutMate'_on_left {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {l : ℕ}
    {hl : 0 < l} {M' : PerfectMatching G} {v' : Fin l → Fin N}
    (hv' : IsAltCycleOut G x y hl M' v') (r : Fin l) :
    toggleOutMate' hl M' v' (v' r) =
      M'.mate (v' (if hr : r.1 + 1 < l then ⟨r.1 + 1, hr⟩ else ⟨0, hl⟩)) := by
  classical
  unfold toggleOutMate'
  have h1 : ∃ s : Fin l, v' s = v' r := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte]
  have hchoose : Classical.choose h1 = r := altCycleOut_injective hv' (Classical.choose_spec h1)
  simp [hchoose]

lemma toggleOutMate'_on_right {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {l : ℕ}
    {hl : 0 < l} {M' : PerfectMatching G} {v' : Fin l → Fin N}
    (hv' : IsAltCycleOut G x y hl M' v') (r : Fin l) :
    toggleOutMate' hl M' v' (M'.mate (v' r)) =
      v' (if _hr : r.1 = 0 then ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ else ⟨r.1 - 1, by omega⟩) := by
  classical
  unfold toggleOutMate'
  have hnot1 : ¬∃ s : Fin l, v' s = M'.mate (v' r) := by
    rintro ⟨s, hs⟩; exact altCycleOut_pair_disjoint hv' s r hs
  have h2 : ∃ s : Fin l, M'.mate (v' s) = M'.mate (v' r) := ⟨r, rfl⟩
  simp only [hnot1, h2, ↓reduceDIte]
  have hchoose : Classical.choose h2 = r :=
    altCycleOut_injective hv' (M'.injective (Classical.choose_spec h2))
  simp [hchoose]

lemma toggleOutMate'_outside {N : ℕ} {G : SimpleGraph (Fin N)} {l : ℕ} (hl : 0 < l)
    {M' : PerfectMatching G} {v' : Fin l → Fin N} {u : Fin N}
    (h1 : ¬∃ r : Fin l, v' r = u) (h2 : ¬∃ r : Fin l, M'.mate (v' r) = u) :
    toggleOutMate' hl M' v' u = M'.mate u := by
  classical
  unfold toggleOutMate'
  simp only [h1, h2, ↓reduceDIte]

/-- The inverse toggled matching `M` constructed from `(M', v')` with `IsAltCycleOut G x y hl M' v'`. -/
noncomputable def toggleOut {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} (hxy : G.Adj x y)
    {l : ℕ} {hl : 0 < l} (M' : PerfectMatching G) (v' : Fin l → Fin N)
    (hv' : IsAltCycleOut G x y hl M' v') : PerfectMatching G where
  mate := toggleOutMate' hl M' v'
  involutive := by
    intro u
    by_cases h1 : ∃ r : Fin l, v' r = u
    · obtain ⟨r, rfl⟩ := h1
      rw [toggleOutMate'_on_left hv' r, toggleOutMate'_on_right hv']
      by_cases hlt : r.1 + 1 < l
      · simp only [hlt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact congrArg v' (Fin.ext rfl)
      · simp only [hlt, ↓reduceDIte]
        congr 1; ext; have := r.2; dsimp; omega
    · by_cases h2 : ∃ r : Fin l, M'.mate (v' r) = u
      · obtain ⟨r, rfl⟩ := h2
        rw [toggleOutMate'_on_right hv' r, toggleOutMate'_on_left hv']
        by_cases hz : r.1 = 0
        · simp only [hz, ↓reduceDIte]
          have hnot : ¬(l - 1 + 1 < l) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 2; ext; exact hz.symm
        · simp only [hz, ↓reduceDIte]
          have hlt : r.1 - 1 + 1 < l := by have := r.2; omega
          simp only [hlt, ↓reduceDIte]
          congr 2; ext; dsimp; omega
      · rw [toggleOutMate'_outside hl h1 h2]
        have h1' : ¬∃ r : Fin l, v' r = M'.mate u := by
          rintro ⟨r, hr⟩; exact h2 ⟨r, by rw [hr, M'.involutive]⟩
        have h2' : ¬∃ r : Fin l, M'.mate (v' r) = M'.mate u := by
          rintro ⟨r, hr⟩; exact h1 ⟨r, M'.injective hr⟩
        rw [toggleOutMate'_outside hl h1' h2', M'.involutive]
  adj := by
    intro u
    by_cases h1 : ∃ r : Fin l, v' r = u
    · obtain ⟨r, rfl⟩ := h1
      rw [toggleOutMate'_on_left hv' r]
      by_cases hlt : r.1 + 1 < l
      · simp only [hlt, ↓reduceDIte]
        exact hv'.2.2.1 ⟨r.1, by omega⟩
      · simp only [hlt, ↓reduceDIte]
        have hrlt := r.2
        have hrl : r = ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hrl, hv'.2.1, hv'.1, M'.involutive]
        exact hxy
    · by_cases h2 : ∃ r : Fin l, M'.mate (v' r) = u
      · obtain ⟨r, rfl⟩ := h2
        rw [toggleOutMate'_on_right hv' r]
        by_cases hz : r.1 = 0
        · simp only [hz, ↓reduceDIte]
          have hr0 : r = ⟨0, hl⟩ := Fin.ext hz
          rw [hr0, hv'.1, M'.involutive, hv'.2.1]
          exact hxy.symm
        · simp only [hz, ↓reduceDIte]
          have hrlt := r.2
          have hstep := hv'.2.2.1 ⟨r.1 - 1, by omega⟩
          have hr1 : (⟨r.1 - 1 + 1, by omega⟩ : Fin l) = r := Fin.ext (by dsimp; omega)
          rw [hr1] at hstep
          exact hstep.symm
      · rw [toggleOutMate'_outside hl h1 h2]
        exact M'.adj u

/-- Reversed walk mapping `IsAltCycleOut` back to `IsAltCycleIn`. -/
def reverseWalkOut {N l : ℕ} (x : Fin N) (v' : Fin l → Fin N) : Fin (l + 1) → Fin N :=
  fun r => if hr : r.1 < l then v' ⟨l - 1 - r.1, by omega⟩ else x

lemma toggleOut_backward {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} (hxy : G.Adj x y)
    {l : ℕ} (hl : 2 ≤ l) {M' : PerfectMatching G}
    {v' : Fin l → Fin N} (hv' : IsAltCycleOut G x y (by omega : 0 < l) M' v') :
    (toggleOut hxy M' v' hv').mate x = y ∧
      IsAltCycleIn G x l (toggleOut hxy M' v' hv') (reverseWalkOut x v') := by
  have hl0 : 0 < l := by omega
  have hM_x : (toggleOut hxy M' v' hv').mate x = y := by
    change toggleOutMate' hl0 M' v' x = y
    rw [← hv'.2.1, toggleOutMate'_on_left hv' ⟨l - 1, Nat.sub_lt hl0 Nat.one_pos⟩]
    have hnot : ¬(l - 1 + 1 < l) := by omega
    simp only [hnot, ↓reduceDIte, hv'.1, M'.involutive]
  refine ⟨hM_x, ?_, ?_, ?_, ?_⟩
  · -- reverseWalkOut x v' 0 = x
    change (if h : 0 < l then v' ⟨l - 1 - 0, _⟩ else x) = x
    simp only [hl0, ↓reduceDIte]
    simpa using hv'.2.1
  · -- reverseWalkOut x v' l = x
    change (if h : l < l then _ else x) = x
    simp
  · -- adjacency along reverseWalkOut x v'
    intro r
    change G.Adj (if h : r.1 < l then v' ⟨l - 1 - r.1, _⟩ else x)
      (toggleOutMate' hl0 M' v' (if h : r.1 + 1 < l then v' ⟨l - 1 - (r.1 + 1), _⟩ else x))
    simp only [r.2, ↓reduceDIte]
    by_cases hr1 : r.1 + 1 < l
    · simp only [hr1, ↓reduceDIte]
      rw [toggleOutMate'_on_left hv' ⟨l - 1 - (r.1 + 1), by omega⟩]
      have hlt : l - 1 - (r.1 + 1) + 1 < l := by omega
      simp only [hlt, ↓reduceDIte]
      have heq : (⟨l - 1 - (r.1 + 1) + 1, hlt⟩ : Fin l) = ⟨l - 1 - r.1, by omega⟩ := by
        ext; dsimp; omega
      rw [heq]
      exact M'.adj _
    · simp only [hr1, ↓reduceDIte]
      have hrl : l - 1 - r.1 = 0 := by have := r.2; omega
      have hidx : (⟨l - 1 - r.1, by omega⟩ : Fin l) = ⟨0, hl0⟩ := Fin.ext hrl
      rw [hidx, hv'.1]
      change G.Adj (M'.mate y) ((toggleOut hxy M' v' hv').mate x)
      rw [hM_x]
      exact (M'.adj y).symm
  · -- pairwise disjoint matched pairs
    intro i j hij
    change (if h : i.1 < l then v' ⟨l - 1 - i.1, _⟩ else x) ≠
        (if h : j.1 < l then v' ⟨l - 1 - j.1, _⟩ else x) ∧
      (if h : i.1 < l then v' ⟨l - 1 - i.1, _⟩ else x) ≠
        toggleOutMate' hl0 M' v' (if h : j.1 < l then v' ⟨l - 1 - j.1, _⟩ else x)
    simp only [i.2, j.2, ↓reduceDIte]
    have hidx_ne : (⟨l - 1 - i.1, by omega⟩ : Fin l) ≠ ⟨l - 1 - j.1, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    constructor
    · exact (hv'.2.2.2 ⟨l - 1 - i.1, by omega⟩ ⟨l - 1 - j.1, by omega⟩ hidx_ne).1
    · rw [toggleOutMate'_on_left hv' ⟨l - 1 - j.1, by omega⟩]
      exact altCycleOut_pair_disjoint hv' ⟨l - 1 - i.1, by omega⟩ _

/-- **Exact Alternating `2l`-Cycle Toggle Bijection** (Granet–Joos core of Lemma 3.5):
    Toggling an alternating `2l`-cycle and reversing traversal bijects
    `{(M, v) : xy ∈ M, v ∈ A_in(M)}` with `{(M', v') : xy ∉ M', v' ∈ A_out(M')}`. -/
noncomputable def alternating_cycle_toggle_bijection {N : ℕ} (G : SimpleGraph (Fin N))
    {x y : Fin N} (hxy : G.Adj x y) {l : ℕ} (hl : 2 ≤ l) :
    { p : PerfectMatching G × (Fin (l + 1) → Fin N) //
        p.1.mate x = y ∧ IsAltCycleIn G x l p.1 p.2 } ≃
    { q : PerfectMatching G × (Fin l → Fin N) //
        q.1.mate x ≠ y ∧ IsAltCycleOut G x y (by omega : 0 < l) q.1 q.2 } where
  toFun p :=
    ⟨(toggleIn p.1.1 p.1.2 p.2.2, reverseWalkIn p.1.2),
      toggleIn_forward hl p.2.1 p.2.2⟩
  invFun q :=
    ⟨(toggleOut hxy q.1.1 q.1.2 q.2.2, reverseWalkOut x q.1.2),
      toggleOut_backward hxy hl q.2.2⟩
  left_inv := by
    rintro ⟨⟨M, v⟩, ⟨hM, hv⟩⟩
    apply Subtype.ext
    apply Prod.ext
    · -- toggleOut (toggleIn M v) (reverseWalkIn v) = M
      apply PerfectMatching.ext; funext u
      have hl0 : 0 < l := by omega
      let hv' := (toggleIn_forward hl hM hv).2
      change toggleOutMate' hl0 (toggleIn M v hv) (reverseWalkIn v) u = M.mate u
      by_cases h1 : ∃ r : Fin l, v r.castSucc = u
      · obtain ⟨r, rfl⟩ := h1
        have hrlt := r.2
        let r' : Fin l := ⟨l - 1 - r.1, by omega⟩
        have hr' : reverseWalkIn v r' = v r.castSucc := by
          unfold reverseWalkIn; congr 1; ext; dsimp [r']; omega
        rw [← hr', toggleOutMate'_on_left hv' r']
        by_cases hlt : r'.1 + 1 < l
        · simp only [hlt, ↓reduceDIte]
          have hidx : reverseWalkIn v ⟨r'.1 + 1, hlt⟩ = v (⟨r.1 - 1, by omega⟩ : Fin l).castSucc := by
            unfold reverseWalkIn; congr 1; ext; dsimp [r'] at hlt ⊢; omega
          rw [hidx]
          change toggleInMate M v (v (⟨r.1 - 1, by omega⟩ : Fin l).castSucc) = M.mate (reverseWalkIn v r')
          rw [hr', toggleInMate_on_left hv ⟨r.1 - 1, by omega⟩]
          have hr_pos : 1 ≤ r.1 := by dsimp [r'] at hlt; omega
          have hfin : (⟨r.1 - 1, by omega⟩ : Fin l).succ = r.castSucc := Fin.ext (by dsimp; omega)
          rw [hfin]
        · simp only [hlt, ↓reduceDIte]
          have hr0 : r.1 = 0 := by dsimp [r'] at hlt; omega
          have hvr : v r.castSucc = x := by
            have : r.castSucc = ⟨0, Nat.zero_lt_succ l⟩ := Fin.ext hr0
            rw [this]; exact hv.1
          have h0 : reverseWalkIn v ⟨0, hl0⟩ = v (⟨l - 1, by omega⟩ : Fin l).castSucc := by
            unfold reverseWalkIn; congr 1
          rw [h0, hr', hvr, hM]
          change toggleInMate M v (v (⟨l - 1, by omega⟩ : Fin l).castSucc) = y
          rw [toggleInMate_on_left hv ⟨l - 1, by omega⟩]
          have hlast : (⟨l - 1, by omega⟩ : Fin l).succ = ⟨l, Nat.lt_succ_self l⟩ := by
            ext; dsimp; omega
          rw [hlast, hv.2.1, hM]
      · by_cases h2 : ∃ r : Fin l, M.mate (v r.succ) = u
        · obtain ⟨r, rfl⟩ := h2
          have hrlt := r.2
          let r' : Fin l := ⟨l - 1 - r.1, by omega⟩
          have hr' : (toggleIn M v hv).mate (reverseWalkIn v r') = M.mate (v r.succ) := by
            have heq : reverseWalkIn v r' = v r.castSucc := by
              unfold reverseWalkIn; congr 1; ext; dsimp [r']; omega
            rw [heq]
            exact toggleInMate_on_left hv r
          rw [← hr', toggleOutMate'_on_right hv' r']
          by_cases hz : r'.1 = 0
          · simp only [hz, ↓reduceDIte]
            have hrl : r.1 = l - 1 := by dsimp [r'] at hz; omega
            have hlast : r.succ = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp; omega)
            have hv_last : v ⟨l, Nat.lt_succ_self l⟩ = x := hv.2.1
            rw [hr', hlast, hv_last, M.involutive]
            unfold reverseWalkIn
            have h0 : (⟨l - 1 - (l - 1), by omega⟩ : Fin (l + 1)) = ⟨0, Nat.zero_lt_succ l⟩ := by
              ext; dsimp; omega
            rw [h0]; exact hv.1
          · simp only [hz, ↓reduceDIte]
            rw [hr', M.involutive]
            unfold reverseWalkIn
            congr 1; ext; dsimp [r'] at hz ⊢; omega
        · have h1' : ¬∃ r : Fin l, reverseWalkIn v r = u := by
            rintro ⟨r, hr⟩
            exact h1 ⟨⟨l - 1 - r.1, by omega⟩, hr⟩
          have h2' : ¬∃ r : Fin l, (toggleIn M v hv).mate (reverseWalkIn v r) = u := by
            rintro ⟨r, hr⟩
            have heq : reverseWalkIn v r = v (⟨l - 1 - r.1, by omega⟩ : Fin l).castSucc := rfl
            rw [heq] at hr
            change toggleInMate M v (v (⟨l - 1 - r.1, by omega⟩ : Fin l).castSucc) = u at hr
            rw [toggleInMate_on_left hv ⟨l - 1 - r.1, by omega⟩] at hr
            exact h2 ⟨⟨l - 1 - r.1, by omega⟩, hr⟩
          rw [toggleOutMate'_outside hl0 h1' h2']
          exact toggleInMate_outside h1 h2
    · -- reverseWalkOut x (reverseWalkIn v) = v
      funext r
      change (if h : r.1 < l then reverseWalkIn v ⟨l - 1 - r.1, _⟩ else x) = v r
      by_cases hr : r.1 < l
      · simp only [hr, ↓reduceDIte, reverseWalkIn]
        congr 1; ext; dsimp; omega
      · simp only [hr, ↓reduceDIte]
        have hrlt := r.2
        have hrl : r = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp; omega)
        have hv_last : v ⟨l, Nat.lt_succ_self l⟩ = x := hv.2.1
        rw [hrl, hv_last]
  right_inv := by
    rintro ⟨⟨M', v'⟩, ⟨hM', hv'⟩⟩
    apply Subtype.ext
    apply Prod.ext
    · -- toggleIn (toggleOut M' v') (reverseWalkOut x v') = M'
      apply PerfectMatching.ext; funext u
      have hl0 : 0 < l := by omega
      let hv := (toggleOut_backward hxy hl hv').2
      change toggleInMate (toggleOut hxy M' v' hv') (reverseWalkOut x v') u = M'.mate u
      by_cases h1 : ∃ r : Fin l, v' r = u
      · obtain ⟨r, rfl⟩ := h1
        have hrlt := r.2
        let r' : Fin l := ⟨l - 1 - r.1, by omega⟩
        have hr' : reverseWalkOut x v' r'.castSucc = v' r := by
          change (if h : r'.1 < l then v' ⟨l - 1 - r'.1, _⟩ else x) = v' r
          simp only [r'.2, ↓reduceDIte]; congr 1; ext; dsimp [r']; omega
        rw [← hr', toggleInMate_on_left hv r']
        change toggleOutMate' hl0 M' v' (reverseWalkOut x v' r'.succ) = M'.mate (reverseWalkOut x v' r'.castSucc)
        rw [hr']
        change toggleOutMate' hl0 M' v' (if h : r'.1 + 1 < l then v' ⟨l - 1 - (r'.1 + 1), _⟩ else x) = M'.mate (v' r)
        by_cases hlt : r'.1 + 1 < l
        · simp only [hlt, ↓reduceDIte]
          rw [toggleOutMate'_on_left hv']
          have hlt2 : l - 1 - (r'.1 + 1) + 1 < l := by dsimp [r'] at hlt ⊢; omega
          simp only [hlt2, ↓reduceDIte]
          congr 2; ext; dsimp [r'] at hlt ⊢; omega
        · simp only [hlt, ↓reduceDIte]
          have hr0 : r = ⟨0, hl0⟩ := Fin.ext (by dsimp [r'] at hlt ⊢; omega)
          rw [hr0, ← hv'.2.1, toggleOutMate'_on_left hv']
          have hnot : ¬(l - 1 + 1 < l) := by omega
          simp only [hnot, ↓reduceDIte]
      · by_cases h2 : ∃ r : Fin l, M'.mate (v' r) = u
        · obtain ⟨r, rfl⟩ := h2
          have hrlt := r.2
          let r' : Fin l := ⟨l - 1 - r.1, by omega⟩
          have hr' : (toggleOut hxy M' v' hv').mate (reverseWalkOut x v' r'.succ) =
              M'.mate (v' r) := by
            change toggleOutMate' hl0 M' v' (if h : r'.1 + 1 < l then v' ⟨l - 1 - (r'.1 + 1), _⟩ else x) = M'.mate (v' r)
            by_cases hlt : r'.1 + 1 < l
            · simp only [hlt, ↓reduceDIte]
              rw [toggleOutMate'_on_left hv']
              have hlt2 : l - 1 - (r'.1 + 1) + 1 < l := by dsimp [r'] at hlt ⊢; omega
              simp only [hlt2, ↓reduceDIte]
              congr 2; ext; dsimp [r'] at hlt ⊢; omega
            · simp only [hlt, ↓reduceDIte]
              have hr0 : r = ⟨0, hl0⟩ := Fin.ext (by dsimp [r'] at hlt ⊢; omega)
              rw [hr0, ← hv'.2.1, toggleOutMate'_on_left hv']
              have hnot : ¬(l - 1 + 1 < l) := by omega
              simp only [hnot, ↓reduceDIte]
          rw [← hr', toggleInMate_on_right hv r', hr', M'.involutive]
          change (if h : r'.1 < l then v' ⟨l - 1 - r'.1, _⟩ else x) = v' r
          simp only [r'.2, ↓reduceDIte]
          congr 1; ext; dsimp [r']; omega
        · have h1' : ¬∃ r : Fin l, reverseWalkOut x v' r.castSucc = u := by
            rintro ⟨r, hr⟩
            change (if h : r.1 < l then v' ⟨l - 1 - r.1, _⟩ else x) = u at hr
            simp only [r.2, ↓reduceDIte] at hr
            exact h1 ⟨⟨l - 1 - r.1, by omega⟩, hr⟩
          have h2' : ¬∃ r : Fin l, (toggleOut hxy M' v' hv').mate (reverseWalkOut x v' r.succ) = u := by
            rintro ⟨r, hr⟩
            change toggleOutMate' hl0 M' v' (if h : r.1 + 1 < l then v' ⟨l - 1 - (r.1 + 1), _⟩ else x) = u at hr
            by_cases hlt : r.1 + 1 < l
            · simp only [hlt, ↓reduceDIte] at hr
              rw [toggleOutMate'_on_left hv'] at hr
              exact h2 ⟨_, hr⟩
            · simp only [hlt, ↓reduceDIte] at hr
              rw [← hv'.2.1, toggleOutMate'_on_left hv'] at hr
              exact h2 ⟨_, hr⟩
          rw [toggleInMate_outside h1' h2']
          exact toggleOutMate'_outside hl0 h1 h2
    · -- reverseWalkIn (reverseWalkOut x v') = v'
      funext r
      change (if h : l - 1 - r.1 < l then v' ⟨l - 1 - (l - 1 - r.1), _⟩ else x) = v' r
      have hlt : l - 1 - r.1 < l := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; ext; have := r.2; dsimp; omega

/-! #### Walk-Weight Sums and Three-Stretch Collision Bound -/

/-- Exact matrix-power walk expansion: `(T^m) a b = ∑ w : Fin (m+1) → Fin N` with `w 0 = a, w m = b`
    of `∏ r : Fin m, T (w r) (w (r+1))`. -/
lemma mat_pow_eq_sum_walks {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) :
    ∀ (m : ℕ) (a b : Fin N),
      (T ^ m) a b =
        ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
            (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w ⟨m, Nat.lt_succ_self m⟩ = b),
          ∏ r : Fin m, T (w r.castSucc) (w r.succ) := by
  intro m
  induction m with
  | zero =>
    intro a b
    simp only [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hcard : ((Finset.univ : Finset (Fin 1 → Fin N)).filter
          (fun w => w 0 = a ∧ w 0 = a)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => a, ?_⟩
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; funext i; fin_cases i; exact h
        · rintro rfl; exact ⟨rfl, rfl⟩
      simp only [↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hcard.symm
    · have hempty : (Finset.univ : Finset (Fin 1 → Fin N)).filter
          (fun w => w 0 = a ∧ w 0 = b) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨h1, h2⟩; exact hab (h1.symm.trans h2)
      simp [hab, hempty]
  | succ m ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    -- Re-index pairs (c, w_prev) bijectively to walks w : Fin (m+2) → Fin N with w 0 = a, w (m+1) = b
    have hbi : ∑ c : Fin N,
        (∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
            (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w ⟨m, Nat.lt_succ_self m⟩ = c),
          ∏ r : Fin m, T (w r.castSucc) (w r.succ)) * T c b =
        ∑ w ∈ (Finset.univ : Finset (Fin (m + 2) → Fin N)).filter
            (fun w => w ⟨0, Nat.zero_lt_succ (m + 1)⟩ = a ∧ w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = b),
          ∏ r : Fin (m + 1), T (w r.castSucc) (w r.succ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p => Fin.snoc p.2 b)
        (fun w => ⟨w ⟨m, by omega⟩, fun i => w i.castSucc⟩)
        (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
        refine ⟨?_, ?_⟩
        · have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
          rw [h0, Fin.snoc_castSucc]; exact hp.1
        · change Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (m + 1)) = b
          rw [Fin.snoc_last]
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, rfl⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · have hm : (⟨m, by omega⟩ : Fin (m + 2)) = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc := rfl
          rw [hm, Fin.snoc_castSucc]; exact hp.2
        · funext i; simp [Fin.snoc_castSucc]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]; exact hw.2.symm
        · intro j; rw [Fin.snoc_castSucc]
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have h1 : (r.castSucc.castSucc : Fin (m + 2)) = (r.castSucc : Fin (m + 1)).castSucc := rfl
          have h2 : (r.castSucc.succ : Fin (m + 2)) = (r.succ : Fin (m + 1)).castSucc := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · have h1 : (Fin.last m).castSucc = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc := rfl
          have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hp.2]
    exact hbi

/-- Walk weight with a forced collision `w j = R (w i)` at indices `0 ≤ i < j ≤ m` equals
    `∑ v, (T^i) a v * (T^(j-i)) v (R v) * (T^(m-j)) (R v) b`. -/
lemma walk_collision_sum_eq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    {m i j : ℕ} (hij : i < j) (hjm : j ≤ m) (R : Fin N → Fin N) (a b : Fin N) :
    ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
        (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w ⟨m, Nat.lt_succ_self m⟩ = b ∧
          w ⟨j, by omega⟩ = R (w ⟨i, by omega⟩)),
      ∏ r : Fin m, T (w r.castSucc) (w r.succ) =
      ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b := by
  simp_rw [mat_pow_eq_sum_walks T]
  -- Expand triple product of sums into sum over triples of subwalks (w1, w2, w3)
  have h1 : ∀ v : Fin N,
      (∑ w1 ∈ (Finset.univ : Finset (Fin (i + 1) → Fin N)).filter
          (fun w => w ⟨0, Nat.zero_lt_succ i⟩ = a ∧ w ⟨i, Nat.lt_succ_self i⟩ = v),
        ∏ r : Fin i, T (w1 r.castSucc) (w1 r.succ)) *
      (∑ w2 ∈ (Finset.univ : Finset (Fin (j - i + 1) → Fin N)).filter
          (fun w => w ⟨0, Nat.zero_lt_succ (j - i)⟩ = v ∧ w ⟨j - i, Nat.lt_succ_self (j - i)⟩ = R v),
        ∏ r : Fin (j - i), T (w2 r.castSucc) (w2 r.succ)) *
      (∑ w3 ∈ (Finset.univ : Finset (Fin (m - j + 1) → Fin N)).filter
          (fun w => w ⟨0, Nat.zero_lt_succ (m - j)⟩ = R v ∧ w ⟨m - j, Nat.lt_succ_self (m - j)⟩ = b),
        ∏ r : Fin (m - j), T (w3 r.castSucc) (w3 r.succ)) =
      ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
          (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w ⟨m, Nat.lt_succ_self m⟩ = b ∧
            w ⟨i, by omega⟩ = v ∧ w ⟨j, by omega⟩ = R v),
        ∏ r : Fin m, T (w r.castSucc) (w r.succ) := by
    intro v
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p => fun k : Fin (m + 1) =>
        if hk1 : k.1 ≤ i then p.1.1 ⟨k.1, by omega⟩
        else if hk2 : k.1 ≤ j then p.1.2 ⟨k.1 - i, by omega⟩
        else p.2 ⟨k.1 - j, by omega⟩)
      (fun w => ((fun k : Fin (i + 1) => w ⟨k.1, by omega⟩,
                  fun k : Fin (j - i + 1) => w ⟨i + k.1, by omega⟩),
                 fun k : Fin (m - j + 1) => w ⟨j + k.1, by omega⟩))
      (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨⟨h1a, h1v⟩, ⟨h2v, h2R⟩⟩, ⟨h3R, h3b⟩⟩
      refine ⟨by simp only [Nat.zero_le, ↓reduceDIte]; exact h1a, ?_, by simp [h1v], ?_⟩
      · split_ifs with hm1 hm2
        · omega
        · have hmj : m = j := by omega
          subst hmj
          have h2 : p.1.2 ⟨m - i, by omega⟩ = R v := h2R
          have h3 : p.2 ⟨0, by omega⟩ = b := by
            have : (⟨0, Nat.zero_lt_succ (m - m)⟩ : Fin (m - m + 1)) = ⟨m - m, Nat.lt_succ_self (m - m)⟩ := by
              ext; simp
            rw [this]; exact h3b
          rw [h2, ← h3R, h3]
        · exact h3b
      · have hnot : ¬(j ≤ i) := by omega
        simp [hnot, h2R]
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨hwa, hwb, hwi, hwj⟩
      refine ⟨⟨⟨hwa, hwi⟩, ⟨by simpa using hwi, ?_⟩⟩, ⟨by simpa using hwj, ?_⟩⟩
      · have : (⟨i + (j - i), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hwj]
      · have : (⟨j + (m - j), by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, hwb]
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨⟨h1a, h1v⟩, ⟨h2v, h2R⟩⟩, ⟨h3R, h3b⟩⟩
      apply Prod.ext
      · apply Prod.ext
        · funext k; dsimp; simp only [Nat.le_of_lt_succ k.2, ↓reduceDIte]
        · funext k; dsimp
          split_ifs with h1 h2
          · have hk0 : k.1 = 0 := by omega
            have hk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
            have hki : (⟨i + k.1, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hki, h1v, hk, h2v]
          · exact congrArg p.1.2 (Fin.ext (by dsimp; omega))
          · have := k.2; omega
      · funext k; dsimp
        split_ifs with h1 h2
        · omega
        · have hk0 : k.1 = 0 := by omega
          have hk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
          have hkj : (⟨j + k.1 - i, by omega⟩ : Fin (j - i + 1)) = ⟨j - i, Nat.lt_succ_self _⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hkj, h2R, hk, h3R]
        · exact congrArg p.2 (Fin.ext (by dsimp; omega))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      funext k; dsimp
      split_ifs with hk1 hk2
      · rfl
      · exact congrArg w (Fin.ext (by dsimp; omega))
      · exact congrArg w (Fin.ext (by dsimp; omega))
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨⟨_, h1v⟩, ⟨h2v, h2R⟩⟩, ⟨h3R, _⟩⟩
      -- Split ∏ r : Fin m into [0, i), [i, j), [j, m)
      let f : Fin m → ℝ := fun r =>
        T (if h : r.1 ≤ i then p.1.1 ⟨r.1, by omega⟩
           else if h2 : r.1 ≤ j then p.1.2 ⟨r.1 - i, by omega⟩
           else p.2 ⟨r.1 - j, by omega⟩)
          (if h : r.1 + 1 ≤ i then p.1.1 ⟨r.1 + 1, by omega⟩
           else if h2 : r.1 + 1 ≤ j then p.1.2 ⟨r.1 + 1 - i, by omega⟩
           else p.2 ⟨r.1 + 1 - j, by omega⟩)
      change (∏ r : Fin i, T (p.1.1 r.castSucc) (p.1.1 r.succ)) *
          (∏ r : Fin (j - i), T (p.1.2 r.castSucc) (p.1.2 r.succ)) *
          (∏ r : Fin (m - j), T (p.2 r.castSucc) (p.2 r.succ)) = ∏ r : Fin m, f r
      have hpart : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter (fun r : Fin m => r.1 < i)) ∪
          (Finset.univ.filter (fun r : Fin m => i ≤ r.1 ∧ r.1 < j)) ∪
          (Finset.univ.filter (fun r : Fin m => j ≤ r.1)) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd12 : Disjoint (Finset.univ.filter (fun r : Fin m => r.1 < i))
          (Finset.univ.filter (fun r : Fin m => i ≤ r.1 ∧ r.1 < j)) := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
      have hd123 : Disjoint ((Finset.univ.filter (fun r : Fin m => r.1 < i)) ∪
          (Finset.univ.filter (fun r : Fin m => i ≤ r.1 ∧ r.1 < j)))
          (Finset.univ.filter (fun r : Fin m => j ≤ r.1)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        omega
      rw [hpart, Finset.prod_union hd123, Finset.prod_union hd12]
      congr 1
      · congr 1
        · refine Finset.prod_bij (fun (r : Fin i) _ => (⟨r.1, by omega⟩ : Fin m))
            (fun r _ => by simp [r.2])
            (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
            (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
            (fun r _ => ?_)
          dsimp [f]
          have h1 : r.1 ≤ i := by omega
          have h2 : r.1 + 1 ≤ i := r.2
          simp only [h1, h2, ↓reduceDIte]; rfl
        · refine Finset.prod_bij (fun (r : Fin (j - i)) _ => (⟨i + r.1, by omega⟩ : Fin m))
            (fun r _ => by simp; omega)
            (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun r hr => by
              have hmem := (Finset.mem_filter.mp hr).2
              exact ⟨⟨r.1 - i, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun r _ => ?_)
          dsimp [f]
          have h2 : i + r.1 + 1 ≤ j := by omega
          have hnot : ¬(i + r.1 + 1 ≤ i) := by omega
          simp only [hnot, h2, ↓reduceDIte]
          by_cases hr0 : r.1 = 0
          · have h1 : i + r.1 ≤ i := by omega
            simp only [h1, ↓reduceDIte]
            have hidx1 : (⟨i + r.1, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ :=
              Fin.ext (by dsimp; omega)
            have hidx2 : r.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
            have hidx3 : (⟨i + r.1 + 1 - i, by omega⟩ : Fin (j - i + 1)) = r.succ :=
              Fin.ext (by dsimp; omega)
            rw [hidx1, hidx2, hidx3, h1v, h2v]
          · have hnot1 : ¬(i + r.1 ≤ i) := by omega
            have hle1 : i + r.1 ≤ j := by omega
            simp only [hnot1, hle1, ↓reduceDIte]
            have hidxA : (⟨i + r.1 - i, by omega⟩ : Fin (j - i + 1)) = r.castSucc :=
              Fin.ext (by dsimp; omega)
            have hidxB : (⟨i + r.1 + 1 - i, by omega⟩ : Fin (j - i + 1)) = r.succ :=
              Fin.ext (by dsimp; omega)
            rw [hidxA, hidxB]
      · refine Finset.prod_bij (fun (r : Fin (m - j)) _ => (⟨j + r.1, by omega⟩ : Fin m))
          (fun r _ => by simp)
          (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr => by
            have hmem := (Finset.mem_filter.mp hr).2
            exact ⟨⟨r.1 - j, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun r _ => ?_)
        dsimp [f]
        have hnot1 : ¬(j + r.1 + 1 ≤ i) := by omega
        have hnot2 : ¬(j + r.1 + 1 ≤ j) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        by_cases hr0 : r.1 = 0
        · have hnot0 : ¬(j + r.1 ≤ i) := by omega
          have hle0 : j + r.1 ≤ j := by omega
          simp only [hnot0, hle0, ↓reduceDIte]
          have hidx1 : (⟨j + r.1 - i, by omega⟩ : Fin (j - i + 1)) = ⟨j - i, Nat.lt_succ_self _⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : r.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
          have hidx3 : (⟨j + r.1 + 1 - j, by omega⟩ : Fin (m - j + 1)) = r.succ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2, hidx3, h2R, h3R]
        · have hnot0 : ¬(j + r.1 ≤ i) := by omega
          have hnot0' : ¬(j + r.1 ≤ j) := by omega
          simp only [hnot0, hnot0', ↓reduceDIte]
          have hidxA : (⟨j + r.1 - j, by omega⟩ : Fin (m - j + 1)) = r.castSucc :=
            Fin.ext (by dsimp; omega)
          have hidxB : (⟨j + r.1 + 1 - j, by omega⟩ : Fin (m - j + 1)) = r.succ :=
            Fin.ext (by dsimp; omega)
          rw [hidxA, hidxB]
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨w ⟨i, by omega⟩, h1, h2, rfl, h3⟩
    · rintro ⟨v, h1, h2, hv, h3⟩; exact ⟨h1, h2, hv ▸ h3⟩
  · intro v1 _ v2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro w _ h1 h2; exact hne (h1.2.2.1.symm.trans h2.2.2.1)

/-- **Three-stretch collision bound**: for a doubly stochastic matrix `T` with entries `≤ 1/t` and
    mixing bound `(T^k) u w ≤ M_mix` whenever `k ≥ s`, for any `0 ≤ i < j ≤ m` with `(i, j) ≠ (0, m)`
    and `m ≥ 3 * s - 2` (so `max(i, j - i, m - j) ≥ s`), and any bijection `R : Fin N → Fin N`,
    `∑ v, (T^i) a v * (T^(j-i)) v (R v) * (T^(m-j)) (R v) b ≤ M_mix / t`. -/
lemma three_stretch_collision_bound {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    {t : ℕ} (ht : 0 < t) {s : ℕ} {M_mix : ℝ} (hM_mix : 0 ≤ M_mix)
    (hnn : ∀ a b, 0 ≤ T a b) (hrow : ∀ a, ∑ b, T a b = 1) (hcol : ∀ b, ∑ a, T a b = 1)
    (hle : ∀ a b, T a b ≤ 1 / (t : ℝ))
    (hmix : ∀ k ≥ s, ∀ u w, (T ^ k) u w ≤ M_mix)
    {m i j : ℕ} (hij : i < j) (hjm : j ≤ m) (hnot0m : ¬(i = 0 ∧ j = m))
    (hlong : s ≤ i ∨ s ≤ j - i ∨ s ≤ m - j)
    (R : Equiv.Perm (Fin N)) (a b : Fin N) :
    ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b ≤
      M_mix / (t : ℝ) := by
  have hds := mat_pow_doublyStochastic T hnn hrow hcol
  have hji_pos : 1 ≤ j - i := by omega
  rcases hlong with hi_long | hmid_long | hmj_long
  · -- Left stretch i ≥ s is long; middle j - i ≥ 1 bounded by 1/t; right sums to 1 over R v
    calc
      ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b
          ≤ ∑ v : Fin N, M_mix * (1 / (t : ℝ)) * (T ^ (m - j)) (R v) b := by
            refine Finset.sum_le_sum fun v _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ ((hds (m - j)).1 _ _)
            exact mul_le_mul (hmix i hi_long a v)
              (mat_pow_entry_le T hnn hrow hcol hle hji_pos v (R v))
              ((hds (j - i)).1 _ _) hM_mix
      _ = M_mix * (1 / (t : ℝ)) * ∑ v : Fin N, (T ^ (m - j)) (R v) b := (Finset.mul_sum _ _ _).symm
      _ = M_mix * (1 / (t : ℝ)) * ∑ u : Fin N, (T ^ (m - j)) u b := by
            congr 1; exact Equiv.sum_comp R (fun u => (T ^ (m - j)) u b)
      _ = M_mix / (t : ℝ) := by rw [(hds (m - j)).2.2 b, mul_one, mul_one_div]
  · -- Middle stretch j - i ≥ s is long; at least one outside stretch is ≥ 1
    have hout : 1 ≤ i ∨ 1 ≤ m - j := by omega
    rcases hout with hi_pos | hmj_pos
    · calc
        ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b
            ≤ ∑ v : Fin N, (1 / (t : ℝ)) * M_mix * (T ^ (m - j)) (R v) b := by
              refine Finset.sum_le_sum fun v _ => ?_
              refine mul_le_mul_of_nonneg_right ?_ ((hds (m - j)).1 _ _)
              exact mul_le_mul (mat_pow_entry_le T hnn hrow hcol hle hi_pos a v)
                (hmix (j - i) hmid_long v (R v)) ((hds (j - i)).1 _ _) (by positivity)
        _ = (1 / (t : ℝ)) * M_mix * ∑ v : Fin N, (T ^ (m - j)) (R v) b := (Finset.mul_sum _ _ _).symm
        _ = (1 / (t : ℝ)) * M_mix * ∑ u : Fin N, (T ^ (m - j)) u b := by
              congr 1; exact Equiv.sum_comp R (fun u => (T ^ (m - j)) u b)
        _ = M_mix / (t : ℝ) := by rw [(hds (m - j)).2.2 b, mul_one, one_div_mul_eq_div]
    · calc
        ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b
            ≤ ∑ v : Fin N, (T ^ i) a v * (M_mix * (1 / (t : ℝ))) := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ ((hds i).1 a v)
              exact mul_le_mul (hmix (j - i) hmid_long v (R v))
                (mat_pow_entry_le T hnn hrow hcol hle hmj_pos (R v) b)
                ((hds (m - j)).1 _ _) hM_mix
        _ = (∑ v : Fin N, (T ^ i) a v) * (M_mix * (1 / (t : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ = M_mix / (t : ℝ) := by rw [(hds i).2.1 a, one_mul, mul_one_div]
  · -- Right stretch m - j ≥ s is long; middle j - i ≥ 1 bounded by 1/t; left sums to 1
    calc
      ∑ v : Fin N, (T ^ i) a v * (T ^ (j - i)) v (R v) * (T ^ (m - j)) (R v) b
          ≤ ∑ v : Fin N, (T ^ i) a v * ((1 / (t : ℝ)) * M_mix) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ ((hds i).1 a v)
            exact mul_le_mul (mat_pow_entry_le T hnn hrow hcol hle hji_pos v (R v))
              (hmix (m - j) hmj_long (R v) b) ((hds (m - j)).1 _ _) (by positivity)
      _ = (∑ v : Fin N, (T ^ i) a v) * ((1 / (t : ℝ)) * M_mix) := (Finset.sum_mul _ _ _).symm
      _ = M_mix / (t : ℝ) := by rw [(hds i).2.1 a, one_mul, one_div_mul_eq_div]

/-- Exact finite cardinality bounds on `IsAltCycleIn` for every `M` with `M.mate x = y`. -/
theorem altCycleIn_card_bounds {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {t l : ℕ} (ht : 0 < t) (hl : 4 ≤ l)
    (hreg : ∀ v : Fin N, G.degree v = t)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hspec : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) ≤ ε * (t : ℝ))
    (x : Fin N) (M : PerfectMatching G) :
    let s := (l - 1) / 3
    let δ := ε ^ s
    let c : ℝ := by
      classical
      exact ((Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
        IsAltCycleIn G x l M v)).card : ℝ)
    (t : ℝ) ^ l * (1 / (N : ℝ) - δ - (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ)) ≤ c ∧
      c ≤ (t : ℝ) ^ l * (1 / (N : ℝ) + δ) := by
  classical
  set s := (l - 1) / 3
  set δ := ε ^ s
  set T := transitionMat G M t
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hTnn := transitionMat_nonneg G M t
  have hTrow := transitionMat_row_sum G M ht hreg
  have hTcol := transitionMat_col_sum G M ht hreg
  have hTle := transitionMat_le_inv G M t
  have hmix : ∀ k ≥ s, ∀ u w, |(T ^ k) u w - 1 / (N : ℝ)| ≤ δ := by
    intro k hk u w
    have h1 := transitionMat_pow_entry_diff_le hN G M ht hreg (le_trans hs1 hk) u w
    have h2 : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ) ≤ ε :=
      (div_le_iff₀ htpos).mpr hspec
    have h3 : (matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ)) ^ k ≤ ε ^ k :=
      pow_le_pow_left₀ (div_nonneg (matOpNorm_nonneg _) htpos.le) h2 k
    have h4 : ε ^ k ≤ ε ^ s := pow_le_pow_of_le_one hε0 hε1 hk
    exact h1.trans (h3.trans h4)
  have hmix_up : ∀ k ≥ s, ∀ u w, (T ^ k) u w ≤ 1 / (N : ℝ) + δ := by
    intro k hk u w; linarith [(abs_le.mp (hmix k hk u w)).2]
  -- Every valid walk has product (1/t)^l, and every invalid walk has product 0
  have hwalk_val : ∀ w : Fin (l + 1) → Fin N,
      (∏ r : Fin l, T (w r.castSucc) (w r.succ)) =
        if (∀ r : Fin l, G.Adj (w r.castSucc) (M.mate (w r.succ))) then
          ((1 : ℝ) / (t : ℝ)) ^ l
        else 0 := by
    intro w
    split_ifs with hadj
    · calc
        ∏ r : Fin l, T (w r.castSucc) (w r.succ)
            = ∏ _r : Fin l, ((1 : ℝ) / (t : ℝ)) := by
              refine Finset.prod_congr rfl fun r _ => ?_
              simp [T, transitionMat, hadj r]
        _ = ((1 : ℝ) / (t : ℝ)) ^ l := by simp
    · push Not at hadj
      obtain ⟨r₀, hr₀⟩ := hadj
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp [T, transitionMat, hr₀]
  set W_all := (Finset.univ : Finset (Fin (l + 1) → Fin N)).filter
    (fun w => w ⟨0, Nat.zero_lt_succ l⟩ = x ∧ w ⟨l, Nat.lt_succ_self l⟩ = x)
  set W_good := (Finset.univ : Finset (Fin (l + 1) → Fin N)).filter
    (fun w => IsAltCycleIn G x l M w)
  have hgood_sub : W_good ⊆ W_all := by
    intro w hw
    simp only [W_good, W_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  have hgood_wt : ∑ w ∈ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ) =
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ l := by
    have hcongr : ∀ w ∈ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ) = ((1 : ℝ) / (t : ℝ)) ^ l := by
      intro w hw
      rw [hwalk_val]
      simp only [W_good, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [hw.2.2.1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hall_wt : ∑ w ∈ W_all, ∏ r : Fin l, T (w r.castSucc) (w r.succ) = (T ^ l) x x :=
    (mat_pow_eq_sum_walks T l x x).symm
  have hprod_nn : ∀ w : Fin (l + 1) → Fin N, 0 ≤ ∏ r : Fin l, T (w r.castSucc) (w r.succ) :=
    fun w => Finset.prod_nonneg fun r _ => hTnn _ _
  have hupper_wt : (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ l ≤ 1 / (N : ℝ) + δ := by
    calc
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ l
          = ∑ w ∈ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ) := hgood_wt.symm
      _ ≤ ∑ w ∈ W_all, ∏ r : Fin l, T (w r.castSucc) (w r.succ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun w _ _ => hprod_nn w)
      _ = (T ^ l) x x := hall_wt
      _ ≤ 1 / (N : ℝ) + δ := hmix_up l (by dsimp [s]; omega) x x
  -- Lower bound: W_all \ W_good is covered by collision pairs (i, j) with 0 ≤ i < j < l
  set pairs := ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
    (fun p => p.1.1 < p.2.1)
  have hpairs_card : pairs.card ≤ l * (l - 1) / 2 := by
    have h2 : 2 * pairs.card ≤ l * (l - 1) := by
      have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_image] at hp1 hp2
        rcases hp2 with ⟨q, hq, rfl⟩; dsimp at hp1; omega
      have hunion_sub : pairs ∪ pairs.image Prod.swap ⊆
          ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
            (fun p => p.1 ≠ p.2) := by
        intro p hp
        simp only [Finset.mem_union, pairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_image] at hp ⊢
        rcases hp with h | ⟨q, hq, rfl⟩
        · exact fun heq => by rw [heq] at h; omega
        · exact fun heq => by dsimp at heq; rw [heq] at hq; omega
      have hcard_off : (((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
          (fun p => p.1 ≠ p.2)).card = l * (l - 1) := by
        have hcomp : (((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
            (fun p => p.1 ≠ p.2)).card +
            (((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
            (fun p => p.1 = p.2)).card = l * l := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)))
            (p := fun p : Fin l × Fin l => p.1 = p.2)
          simpa [add_comm, Finset.card_product] using h
        have hdiag : (((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
            (fun p => p.1 = p.2)).card = l := by
          have : ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter
              (fun p => p.1 = p.2) = (Finset.univ : Finset (Fin l)).image (fun i => (i, i)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin]
        have : l * (l - 1) + l = l * l := by
          cases l with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
      have himg : (pairs.image Prod.swap).card = pairs.card :=
        Finset.card_image_of_injective _ Prod.swap_injective
      have hle' := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, himg, hcard_off] at hle'
      omega
    omega
  have hbad_bound : ∑ w ∈ W_all \ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ) ≤
      (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) := by
    have hcov : ∀ w ∈ W_all \ W_good,
        ∏ r : Fin l, T (w r.castSucc) (w r.succ) ≤
          ∑ p ∈ pairs,
            ((if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
             (if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0)) := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      by_cases hadj : ∀ r : Fin l, G.Adj (w r.castSucc) (M.mate (w r.succ))
      · have hnotgood : ¬(∀ i j : Fin l, i ≠ j →
            w i.castSucc ≠ w j.castSucc ∧ w i.castSucc ≠ M.mate (w j.castSucc)) := by
          intro hdisj
          apply hw.2
          simp only [W_good, W_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hadj, hdisj⟩
        push Not at hnotgood
        obtain ⟨i, j, hij, hcoll⟩ := hnotgood
        have hcoll_or : w i.castSucc = w j.castSucc ∨ w i.castSucc = M.mate (w j.castSucc) := by
          by_cases h1 : w i.castSucc = w j.castSucc
          · exact Or.inl h1
          · exact Or.inr (hcoll h1)
        have hor : ∃ p ∈ pairs, w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ ∨
            w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
            rcases hcoll_or with h | h
            · exact Or.inl h.symm
            · exact Or.inr (by
                have h' : w j.castSucc = M.mate (w i.castSucc) := by rw [h, M.involutive]
                exact h')
          · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            rcases hcoll_or with h | h
            · exact Or.inl h
            · exact Or.inr h
        obtain ⟨p₀, hp₀, hp₀c⟩ := hor
        have hterm : ∏ r : Fin l, T (w r.castSucc) (w r.succ) ≤
            (if w ⟨p₀.2.1, by omega⟩ = w ⟨p₀.1.1, by omega⟩ then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
            (if w ⟨p₀.2.1, by omega⟩ = M.mate (w ⟨p₀.1.1, by omega⟩) then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) := by
          rcases hp₀c with hc | hc
          · simp only [hc, ↓reduceIte]
            exact le_add_of_nonneg_right (by split_ifs; exacts [hprod_nn w, le_rfl])
          · simp only [hc, ↓reduceIte]
            exact le_add_of_nonneg_left (by split_ifs; exacts [hprod_nn w, le_rfl])
        refine hterm.trans (Finset.single_le_sum (f := fun p : Fin l × Fin l =>
          (if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
              ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
          (if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
              ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0))
          (fun p _ => add_nonneg (by split_ifs; exacts [hprod_nn w, le_rfl])
            (by split_ifs; exacts [hprod_nn w, le_rfl])) hp₀)
      · rw [hwalk_val w]; simp only [hadj, ↓reduceIte]
        exact Finset.sum_nonneg fun p _ =>
          add_nonneg (by split_ifs <;> exact le_rfl)
            (by split_ifs <;> exact le_rfl)
    calc
      ∑ w ∈ W_all \ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ)
          ≤ ∑ w ∈ W_all \ W_good, ∑ p ∈ pairs,
              ((if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
                  ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
               (if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
                  ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0)) :=
            Finset.sum_le_sum hcov
      _ ≤ ∑ w ∈ W_all, ∑ p ∈ pairs,
              ((if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
                  ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
               (if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
                  ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ =>
              Finset.sum_nonneg fun p _ =>
                add_nonneg (by split_ifs; exacts [hprod_nn w, le_rfl])
                  (by split_ifs; exacts [hprod_nn w, le_rfl])
      _ = ∑ p ∈ pairs,
            ((∑ w ∈ W_all, if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) +
             (∑ w ∈ W_all, if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib
      _ ≤ ∑ _p ∈ pairs, (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            have hlong : s ≤ p.1.1 ∨ s ≤ p.2.1 - p.1.1 ∨ s ≤ l - p.2.1 := by dsimp [s]; omega
            have hnot0l : ¬(p.1.1 = 0 ∧ p.2.1 = l) := by omega
            have hR1 : (∑ w ∈ W_all, if w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩ then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) ≤
                (1 / (N : ℝ) + δ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hfilt : W_all.filter (fun w => w ⟨p.2.1, by omega⟩ = w ⟨p.1.1, by omega⟩) =
                  (Finset.univ : Finset (Fin (l + 1) → Fin N)).filter
                    (fun w => w ⟨0, Nat.zero_lt_succ l⟩ = x ∧ w ⟨l, Nat.lt_succ_self l⟩ = x ∧
                      w ⟨p.2.1, by omega⟩ = (Equiv.refl (Fin N)) (w ⟨p.1.1, by omega⟩)) := by
                ext w
                dsimp only [W_all]
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, Equiv.refl_apply, and_assoc]
              rw [hfilt, walk_collision_sum_eq T hp (le_of_lt p.2.2) (Equiv.refl _) x x]
              exact three_stretch_collision_bound T ht (by positivity) hTnn hTrow hTcol hTle
                hmix_up hp (le_of_lt p.2.2) hnot0l hlong (Equiv.refl _) x x
            have hR2 : (∑ w ∈ W_all, if w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩) then
                ∏ r : Fin l, T (w r.castSucc) (w r.succ) else 0) ≤
                (1 / (N : ℝ) + δ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hfilt : W_all.filter (fun w => w ⟨p.2.1, by omega⟩ = M.mate (w ⟨p.1.1, by omega⟩)) =
                  (Finset.univ : Finset (Fin (l + 1) → Fin N)).filter
                    (fun w => w ⟨0, Nat.zero_lt_succ l⟩ = x ∧ w ⟨l, Nat.lt_succ_self l⟩ = x ∧
                      w ⟨p.2.1, by omega⟩ = M.toPerm (w ⟨p.1.1, by omega⟩)) := by
                ext w
                dsimp only [W_all]
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, PerfectMatching.toPerm, Equiv.coe_fn_mk,
                  and_assoc]
              rw [hfilt, walk_collision_sum_eq T hp (le_of_lt p.2.2) M.toPerm x x]
              exact three_stretch_collision_bound T ht (by positivity) hTnn hTrow hTcol hTle
                hmix_up hp (le_of_lt p.2.2) hnot0l hlong M.toPerm x x
            linarith
      _ = (pairs.card : ℝ) * (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((l : ℝ) ^ 2 / 2) * (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            have hpR : (pairs.card : ℝ) ≤ (l : ℝ) ^ 2 / 2 := by
              have h2 : 2 * pairs.card ≤ l * l := by
                have : l * (l - 1) ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
                omega
              have h2R : (2 : ℝ) * (pairs.card : ℝ) ≤ (l : ℝ) ^ 2 := by
                have := Nat.cast_le (α := ℝ).mpr h2
                push_cast at this; linarith
              linarith
            exact mul_le_mul_of_nonneg_right hpR (by positivity)
      _ = (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) := by ring
  have hlower_wt : 1 / (N : ℝ) - δ - (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) ≤
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ l := by
    have hsplit : ∑ w ∈ W_all, ∏ r : Fin l, T (w r.castSucc) (w r.succ) =
        (∑ w ∈ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ)) +
        (∑ w ∈ W_all \ W_good, ∏ r : Fin l, T (w r.castSucc) (w r.succ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgood_sub]
    have hmix_lo : 1 / (N : ℝ) - δ ≤ (T ^ l) x x := by
      linarith [(abs_le.mp (hmix l (by dsimp [s]; omega) x x)).1]
    linarith [hsplit, hall_wt, hgood_wt, hbad_bound]
  have htl_pos : (0 : ℝ) < (t : ℝ) ^ l := pow_pos htpos l
  have hmul_cancel : (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ l * (t : ℝ) ^ l =
      (W_good.card : ℝ) := by
    rw [mul_assoc, ← mul_pow, one_div_mul_cancel htpos.ne', one_pow, mul_one]
  constructor
  · have h := mul_le_mul_of_nonneg_right hlower_wt htl_pos.le
    rw [hmul_cancel] at h
    simpa [mul_comm] using h
  · have h := mul_le_mul_of_nonneg_right hupper_wt htl_pos.le
    rw [hmul_cancel] at h
    simpa [mul_comm] using h

/-- Exact finite cardinality bounds on `IsAltCycleOut` for every `M` with `M.mate x ≠ y`. -/
theorem altCycleOut_card_bounds {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {t l : ℕ} (ht : 0 < t) (hl : 4 ≤ l)
    (hreg : ∀ v : Fin N, G.degree v = t)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hspec : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) ≤ ε * (t : ℝ))
    {x y : Fin N} (hxy : G.Adj x y) (M : PerfectMatching G) (hM : M.mate x ≠ y) :
    let s := (l - 1) / 3
    let δ := ε ^ s
    let c : ℝ := by
      classical
      exact ((Finset.univ.filter (fun v : Fin l → Fin N =>
        IsAltCycleOut G x y (by omega : 0 < l) M v)).card : ℝ)
    (t : ℝ) ^ (l - 1) * (1 / (N : ℝ) - δ - (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ)) ≤ c ∧
      c ≤ (t : ℝ) ^ (l - 1) * (1 / (N : ℝ) + δ) := by
  classical
  set m := l - 1
  have hm_succ : m + 1 = l := by omega
  set s := m / 3
  set δ := ε ^ s
  set T := transitionMat G M t
  have hs1 : 1 ≤ s := by dsimp [s, m]; omega
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hTnn := transitionMat_nonneg G M t
  have hTrow := transitionMat_row_sum G M ht hreg
  have hTcol := transitionMat_col_sum G M ht hreg
  have hTle := transitionMat_le_inv G M t
  have hmix : ∀ k ≥ s, ∀ u w, |(T ^ k) u w - 1 / (N : ℝ)| ≤ δ := by
    intro k hk u w
    have h1 := transitionMat_pow_entry_diff_le hN G M ht hreg (le_trans hs1 hk) u w
    have h2 : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) / (t : ℝ) ≤ ε :=
      (div_le_iff₀ htpos).mpr hspec
    exact h1.trans ((pow_le_pow_left₀ (div_nonneg (matOpNorm_nonneg _) htpos.le) h2 k).trans
      (pow_le_pow_of_le_one hε0 hε1 hk))
  have hmix_up : ∀ k ≥ s, ∀ u w, (T ^ k) u w ≤ 1 / (N : ℝ) + δ := by
    intro k hk u w; linarith [(abs_le.mp (hmix k hk u w)).2]
  -- Re-index Fin l via Fin (m + 1)
  let castIdx : (Fin (m + 1) → Fin N) ≃ (Fin l → Fin N) :=
    Equiv.arrowCongr (finCongr hm_succ) (Equiv.refl (Fin N))
  have hcard_eq : (Finset.univ.filter (fun v : Fin l → Fin N =>
      IsAltCycleOut G x y (by omega : 0 < l) M v)).card =
      (Finset.univ.filter (fun w : Fin (m + 1) → Fin N =>
        w ⟨0, Nat.zero_lt_succ m⟩ = M.mate y ∧ w ⟨m, Nat.lt_succ_self m⟩ = x ∧
        (∀ r : Fin m, G.Adj (w r.castSucc) (M.mate (w r.succ))) ∧
        (∀ i j : Fin (m + 1), i ≠ j → w i ≠ w j ∧ w i ≠ M.mate (w j)))).card := by
    refine Finset.card_nbij' (fun v => castIdx.symm v) (fun w => castIdx w)
      (fun v hv => ?_) (fun w hw => ?_) (fun v _ => by simp) (fun w _ => by simp)
    · rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      rcases hv.2 with ⟨h0, hlast, hadj, hdisj⟩
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · exact h0
      · exact hlast
      · intro r; exact hadj r
      · intro i j hij
        have hij' : finCongr hm_succ i ≠ finCongr hm_succ j := fun h => hij ((finCongr hm_succ).injective h)
        simpa [castIdx] using hdisj (finCongr hm_succ i) (finCongr hm_succ j) hij'
    · rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
      rcases hw.2 with ⟨h0, hlast, hadj, hdisj⟩
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · exact h0
      · exact hlast
      · intro r; exact hadj r
      · intro i j hij
        have hij' : (finCongr hm_succ).symm i ≠ (finCongr hm_succ).symm j :=
          fun h => hij ((finCongr hm_succ).symm.injective h)
        simpa [castIdx] using hdisj ((finCongr hm_succ).symm i) ((finCongr hm_succ).symm j) hij'
  rw [hcard_eq]
  set W_all := (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
    (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = M.mate y ∧ w ⟨m, Nat.lt_succ_self m⟩ = x)
  set W_good := (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
    (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = M.mate y ∧ w ⟨m, Nat.lt_succ_self m⟩ = x ∧
      (∀ r : Fin m, G.Adj (w r.castSucc) (M.mate (w r.succ))) ∧
      (∀ i j : Fin (m + 1), i ≠ j → w i ≠ w j ∧ w i ≠ M.mate (w j)))
  have hgood_sub : W_good ⊆ W_all := by
    intro w hw; simp only [W_good, W_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  have hwalk_val : ∀ w : Fin (m + 1) → Fin N,
      (∏ r : Fin m, T (w r.castSucc) (w r.succ)) =
        if (∀ r : Fin m, G.Adj (w r.castSucc) (M.mate (w r.succ))) then
          ((1 : ℝ) / (t : ℝ)) ^ m
        else 0 := by
    intro w
    split_ifs with hadj
    · calc
        ∏ r : Fin m, T (w r.castSucc) (w r.succ)
            = ∏ _r : Fin m, ((1 : ℝ) / (t : ℝ)) :=
              Finset.prod_congr rfl fun r _ => by simp [T, transitionMat, hadj r]
        _ = ((1 : ℝ) / (t : ℝ)) ^ m := by simp
    · push Not at hadj; obtain ⟨r₀, hr₀⟩ := hadj
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [T, transitionMat, hr₀])
  have hgood_wt : ∑ w ∈ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ) =
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ m := by
    have hcongr : ∀ w ∈ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ) = ((1 : ℝ) / (t : ℝ)) ^ m := by
      intro w hw
      rw [hwalk_val]
      simp only [W_good, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [hw.2.2.1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hall_wt : ∑ w ∈ W_all, ∏ r : Fin m, T (w r.castSucc) (w r.succ) = (T ^ m) (M.mate y) x :=
    (mat_pow_eq_sum_walks T m (M.mate y) x).symm
  have hprod_nn : ∀ w : Fin (m + 1) → Fin N, 0 ≤ ∏ r : Fin m, T (w r.castSucc) (w r.succ) :=
    fun w => Finset.prod_nonneg fun r _ => hTnn _ _
  have hupper_wt : (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ m ≤ 1 / (N : ℝ) + δ := by
    calc
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ m
          = ∑ w ∈ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ) := hgood_wt.symm
      _ ≤ ∑ w ∈ W_all, ∏ r : Fin m, T (w r.castSucc) (w r.succ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun w _ _ => hprod_nn w)
      _ = (T ^ m) (M.mate y) x := hall_wt
      _ ≤ 1 / (N : ℝ) + δ := hmix_up m (by dsimp [s]; omega) _ _
  -- Note: for w ∈ W_all, w 0 = M(y) and w m = x cannot collide because M(x) ≠ y and x ≠ y!
  have hend_ne1 : x ≠ M.mate y := fun h => hM (by rw [h, M.involutive])
  have hend_ne2 : x ≠ M.mate (M.mate y) := by rw [M.involutive]; exact G.ne_of_adj hxy
  -- So all possible collisions occur on pairs (i, j) with 0 ≤ i < j ≤ m and (i, j) ≠ (0, m)!
  set pairs := ((Finset.univ : Finset (Fin (m + 1))) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
    (fun p => p.1.1 < p.2.1 ∧ ¬(p.1.1 = 0 ∧ p.2.1 = m))
  have hpairs_card : 2 * pairs.card ≤ l * l := by
    have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image] at hp1 hp2
      rcases hp2 with ⟨q, hq, rfl⟩; dsimp at hp1; omega
    have hunion : (pairs ∪ pairs.image Prod.swap).card ≤ (m + 1) * (m + 1) := by
      have hsub : pairs ∪ pairs.image Prod.swap ⊆
          (Finset.univ : Finset (Fin (m + 1))) ×ˢ (Finset.univ : Finset (Fin (m + 1))) :=
        Finset.subset_univ _
      simpa [Finset.card_product] using Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective] at hunion
    have hmul : (m + 1) * (m + 1) = l * l := by rw [hm_succ]
    omega
  have hbad_bound : ∑ w ∈ W_all \ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ) ≤
      (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) := by
    have hcov : ∀ w ∈ W_all \ W_good,
        ∏ r : Fin m, T (w r.castSucc) (w r.succ) ≤
          ∑ p ∈ pairs,
            ((if w p.2 = w p.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
             (if w p.2 = M.mate (w p.1) then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0)) := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      by_cases hadj : ∀ r : Fin m, G.Adj (w r.castSucc) (M.mate (w r.succ))
      · have hnotgood : ¬(∀ i j : Fin (m + 1), i ≠ j → w i ≠ w j ∧ w i ≠ M.mate (w j)) := by
          intro hdisj; apply hw.2
          simp only [W_good, W_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hadj, hdisj⟩
        push Not at hnotgood
        obtain ⟨i, j, hij, hcoll⟩ := hnotgood
        have hcoll_or : w i = w j ∨ w i = M.mate (w j) := by
          by_cases h1 : w i = w j
          · exact Or.inl h1
          · exact Or.inr (hcoll h1)
        simp only [W_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hor : ∃ p ∈ pairs, w p.2 = w p.1 ∨ w p.2 = M.mate (w p.1) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have hnot0m : ¬(i.1 = 0 ∧ j.1 = m) := by
              rintro ⟨hi0, hjm⟩
              have hi' : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
              have hj' : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
              rw [hi', hj', hw.1.1, hw.1.2] at hcoll_or
              rcases hcoll_or with h | h
              · exact hend_ne1 h.symm
              · exact G.ne_of_adj hxy (M.injective h).symm
            refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnot0m⟩, ?_⟩
            rcases hcoll_or with h | h
            · exact Or.inl h.symm
            · exact Or.inr (by
                have h' : w j = M.mate (w i) := by rw [h, M.involutive]
                exact h')
          · have hnot0m : ¬(j.1 = 0 ∧ i.1 = m) := by
              rintro ⟨hj0, him⟩
              have hj' : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
              have hi' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
              rw [hi', hj', hw.1.1, hw.1.2] at hcoll_or
              rcases hcoll_or with h | h
              · exact hend_ne1 h
              · exact hend_ne2 h
            refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hnot0m⟩, ?_⟩
            rcases hcoll_or with h | h
            · exact Or.inl h
            · exact Or.inr h
        obtain ⟨p₀, hp₀, hp₀c⟩ := hor
        have hterm : ∏ r : Fin m, T (w r.castSucc) (w r.succ) ≤
            (if w p₀.2 = w p₀.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
            (if w p₀.2 = M.mate (w p₀.1) then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) := by
          rcases hp₀c with hc | hc
          · simp only [hc, ↓reduceIte]
            exact le_add_of_nonneg_right (by split_ifs; exacts [hprod_nn w, le_rfl])
          · simp only [hc, ↓reduceIte]
            exact le_add_of_nonneg_left (by split_ifs; exacts [hprod_nn w, le_rfl])
        refine hterm.trans (Finset.single_le_sum (f := fun p : Fin (m + 1) × Fin (m + 1) =>
          (if w p.2 = w p.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
          (if w p.2 = M.mate (w p.1) then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0))
          (fun p _ => add_nonneg (by split_ifs; exacts [hprod_nn w, le_rfl])
            (by split_ifs; exacts [hprod_nn w, le_rfl])) hp₀)
      · rw [hwalk_val w]; simp only [hadj, ↓reduceIte]
        exact Finset.sum_nonneg fun p _ =>
          add_nonneg (by split_ifs <;> exact le_rfl)
            (by split_ifs <;> exact le_rfl)
    calc
      ∑ w ∈ W_all \ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ)
          ≤ ∑ w ∈ W_all \ W_good, ∑ p ∈ pairs,
              ((if w p.2 = w p.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
               (if w p.2 = M.mate (w p.1) then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0)) :=
            Finset.sum_le_sum hcov
      _ ≤ ∑ w ∈ W_all, ∑ p ∈ pairs,
              ((if w p.2 = w p.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
               (if w p.2 = M.mate (w p.1) then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ =>
              Finset.sum_nonneg fun p _ =>
                add_nonneg (by split_ifs; exacts [hprod_nn w, le_rfl])
                  (by split_ifs; exacts [hprod_nn w, le_rfl])
      _ = ∑ p ∈ pairs,
            ((∑ w ∈ W_all, if w p.2 = w p.1 then ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) +
             (∑ w ∈ W_all, if w p.2 = M.mate (w p.1) then
                ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib
      _ ≤ ∑ _p ∈ pairs, (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            have hlong : s ≤ p.1.1 ∨ s ≤ p.2.1 - p.1.1 ∨ s ≤ m - p.2.1 := by dsimp [s]; omega
            have hjm : p.2.1 ≤ m := Nat.le_of_lt_succ p.2.2
            have hR1 : (∑ w ∈ W_all, if w p.2 = w p.1 then
                ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) ≤
                (1 / (N : ℝ) + δ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hfilt : W_all.filter (fun w => w p.2 = w p.1) =
                  (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
                    (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = M.mate y ∧
                      w ⟨m, Nat.lt_succ_self m⟩ = x ∧
                      w ⟨p.2.1, by omega⟩ = (Equiv.refl (Fin N)) (w ⟨p.1.1, by omega⟩)) := by
                ext w
                dsimp only [W_all]
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, Equiv.refl_apply, and_assoc]
              rw [hfilt, walk_collision_sum_eq T hp.1 hjm (Equiv.refl _) (M.mate y) x]
              exact three_stretch_collision_bound T ht (by positivity) hTnn hTrow hTcol hTle
                hmix_up hp.1 hjm hp.2 hlong (Equiv.refl _) (M.mate y) x
            have hR2 : (∑ w ∈ W_all, if w p.2 = M.mate (w p.1) then
                ∏ r : Fin m, T (w r.castSucc) (w r.succ) else 0) ≤
                (1 / (N : ℝ) + δ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hfilt : W_all.filter (fun w => w p.2 = M.mate (w p.1)) =
                  (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
                    (fun w => w ⟨0, Nat.zero_lt_succ m⟩ = M.mate y ∧
                      w ⟨m, Nat.lt_succ_self m⟩ = x ∧
                      w ⟨p.2.1, by omega⟩ = M.toPerm (w ⟨p.1.1, by omega⟩)) := by
                ext w
                dsimp only [W_all]
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, PerfectMatching.toPerm, Equiv.coe_fn_mk,
                  and_assoc]
              rw [hfilt, walk_collision_sum_eq T hp.1 hjm M.toPerm (M.mate y) x]
              exact three_stretch_collision_bound T ht (by positivity) hTnn hTrow hTcol hTle
                hmix_up hp.1 hjm hp.2 hlong M.toPerm (M.mate y) x
            linarith
      _ = (pairs.card : ℝ) * (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((l : ℝ) ^ 2 / 2) * (2 * ((1 / (N : ℝ) + δ) / (t : ℝ))) := by
            have hpR : (pairs.card : ℝ) ≤ (l : ℝ) ^ 2 / 2 := by
              have h2R : (2 : ℝ) * (pairs.card : ℝ) ≤ (l : ℝ) ^ 2 := by
                have := Nat.cast_le (α := ℝ).mpr hpairs_card
                push_cast at this; linarith
              linarith
            exact mul_le_mul_of_nonneg_right hpR (by positivity)
      _ = (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) := by ring
  have hlower_wt : 1 / (N : ℝ) - δ - (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) ≤
      (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ m := by
    have hsplit : ∑ w ∈ W_all, ∏ r : Fin m, T (w r.castSucc) (w r.succ) =
        (∑ w ∈ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ)) +
        (∑ w ∈ W_all \ W_good, ∏ r : Fin m, T (w r.castSucc) (w r.succ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgood_sub]
    have hmix_lo : 1 / (N : ℝ) - δ ≤ (T ^ m) (M.mate y) x := by
      linarith [(abs_le.mp (hmix m (by dsimp [s]; omega) (M.mate y) x)).1]
    linarith [hsplit, hall_wt, hgood_wt, hbad_bound]
  have htm_pos : (0 : ℝ) < (t : ℝ) ^ m := pow_pos htpos m
  have hmul_cancel : (W_good.card : ℝ) * ((1 : ℝ) / (t : ℝ)) ^ m * (t : ℝ) ^ m =
      (W_good.card : ℝ) := by
    rw [mul_assoc, ← mul_pow, one_div_mul_cancel htpos.ne', one_pow, mul_one]
  constructor
  · have h := mul_le_mul_of_nonneg_right hlower_wt htm_pos.le
    rw [hmul_cancel] at h
    simpa [mul_comm] using h
  · have h := mul_le_mul_of_nonneg_right hupper_wt htm_pos.le
    rw [hmul_cancel] at h
    simpa [mul_comm] using h

/-- **Lemma 3.5 (Finite Quantitative Form — Granet–Joos Edge-Marginal Stability):**
    For every `t`-regular simple graph `G` on `Fin N` admitting a perfect matching, any cycle
    length `l ≥ 4` with `s = (l - 1) / 3`, spectral contraction `ε ∈ [0, 1]` satisfying
    `‖G - t Π‖ ≤ ε t`, and error budget `η := N * ε^s + l^2 * (1 + N * ε^s) / t ≤ 1/4`,
    every edge `xy ∈ E(G)` satisfies `|P_{xy} - 1/t| ≤ (4 * η + 1) / t` (and when
    `N * ε^s ≤ 1 / t`, `|P_{xy} - 1/t| ≤ (4 * l^2 + 8) / t^2`) and
    `‖P - (1/t) G‖ ≤ C / t`. -/
theorem lemma_3_5_edge_marginal_finite {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {t l : ℕ} (ht : 2 ≤ t) (hl : 4 ≤ l)
    (hpm : 0 < graphPmCount G)
    (hreg : ∀ v : Fin N, G.degree v = t)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hspec : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) ≤ ε * (t : ℝ))
    (hη : (N : ℝ) * ε ^ ((l - 1) / 3) +
        (l : ℝ) ^ 2 * (1 + (N : ℝ) * ε ^ ((l - 1) / 3)) / (t : ℝ) ≤ 1 / 4) :
    let η : ℝ := (N : ℝ) * ε ^ ((l - 1) / 3) +
        (l : ℝ) ^ 2 * (1 + (N : ℝ) * ε ^ ((l - 1) / 3)) / (t : ℝ)
    (∀ x y : Fin N, G.Adj x y →
      |edgeMarginal G x y - 1 / (t : ℝ)| ≤ (4 * η + 1 / (t : ℝ)) / (t : ℝ)) ∧
    matOpNorm (Matrix.of (edgeMarginal G) - (1 / (t : ℝ)) • graphAdjMat G) ≤
      4 * η + 1 / (t : ℝ) := by
  classical
  intro η
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht_pos : 0 < t := by omega
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have htR_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpmR_pos : (0 : ℝ) < (graphPmCount G : ℝ) := Nat.cast_pos.mpr hpm
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hpoint : ∀ x y : Fin N, G.Adj x y →
      |edgeMarginal G x y - 1 / (t : ℝ)| ≤ (4 * η + 1 / (t : ℝ)) / (t : ℝ) := by
    intro x y hxy
    -- Double-count the exact bijection alternating_cycle_toggle_bijection
    have hbij := alternating_cycle_toggle_bijection G hxy (by omega : 2 ≤ l)
    have hcard_eq : Fintype.card { p : PerfectMatching G × (Fin (l + 1) → Fin N) //
        p.1.mate x = y ∧ IsAltCycleIn G x l p.1 p.2 } =
        Fintype.card { q : PerfectMatching G × (Fin l → Fin N) //
        q.1.mate x ≠ y ∧ IsAltCycleOut G x y (by omega : 0 < l) q.1 q.2 } :=
      Fintype.card_congr hbij
    set S_in := Finset.univ.filter (fun M : PerfectMatching G => M.mate x = y)
    set S_out := Finset.univ.filter (fun M : PerfectMatching G => M.mate x ≠ y)
    have hS_sum : S_in.card + S_out.card = graphPmCount G := by
      simpa [S_in, S_out, graphPmCount] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (PerfectMatching G)))
          (p := fun M : PerfectMatching G => M.mate x = y)
    have hsum_in : (Fintype.card { p : PerfectMatching G × (Fin (l + 1) → Fin N) //
        p.1.mate x = y ∧ IsAltCycleIn G x l p.1 p.2 } : ℝ) =
        ∑ M ∈ S_in, ((Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
          IsAltCycleIn G x l M v)).card : ℝ) := by
      have hnat : Fintype.card { p : PerfectMatching G × (Fin (l + 1) → Fin N) //
          p.1.mate x = y ∧ IsAltCycleIn G x l p.1 p.2 } =
          ∑ M ∈ S_in, (Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
            IsAltCycleIn G x l M v)).card := by
        rw [Fintype.card_subtype, ← Finset.card_sigma]
        refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun p => (p.1, p.2))
          (fun p hp => by simp [S_in] at hp ⊢; exact hp)
          (fun p hp => by simp [S_in] at hp ⊢; exact hp)
          (fun p _ => rfl) (fun p _ => rfl)
      exact_mod_cast hnat
    have hsum_out : (Fintype.card { q : PerfectMatching G × (Fin l → Fin N) //
        q.1.mate x ≠ y ∧ IsAltCycleOut G x y (by omega : 0 < l) q.1 q.2 } : ℝ) =
        ∑ M ∈ S_out, ((Finset.univ.filter (fun v : Fin l → Fin N =>
          IsAltCycleOut G x y (by omega : 0 < l) M v)).card : ℝ) := by
      have hnat : Fintype.card { q : PerfectMatching G × (Fin l → Fin N) //
          q.1.mate x ≠ y ∧ IsAltCycleOut G x y (by omega : 0 < l) q.1 q.2 } =
          ∑ M ∈ S_out, (Finset.univ.filter (fun v : Fin l → Fin N =>
            IsAltCycleOut G x y (by omega : 0 < l) M v)).card := by
        rw [Fintype.card_subtype, ← Finset.card_sigma]
        refine Finset.card_nbij' (fun q => ⟨q.1, q.2⟩) (fun q => (q.1, q.2))
          (fun q hq => by simp [S_out] at hq ⊢; exact hq)
          (fun q hq => by simp [S_out] at hq ⊢; exact hq)
          (fun q _ => rfl) (fun q _ => rfl)
      exact_mod_cast hnat
    have hdouble : ∑ M ∈ S_in, ((Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
          IsAltCycleIn G x l M v)).card : ℝ) =
        ∑ M ∈ S_out, ((Finset.univ.filter (fun v : Fin l → Fin N =>
          IsAltCycleOut G x y (by omega : 0 < l) M v)).card : ℝ) := by
      rw [← hsum_in, ← hsum_out]; exact_mod_cast hcard_eq
    set δ := ε ^ ((l - 1) / 3)
    have hδ_le_η : (N : ℝ) * δ ≤ η := by
      dsimp [η, δ]; linarith [show (0 : ℝ) ≤ (l : ℝ) ^ 2 * (1 + (N : ℝ) * δ) / (t : ℝ) by positivity]
    have hlo_factor : 1 / (N : ℝ) - δ - (l : ℝ) ^ 2 * (1 / (N : ℝ) + δ) / (t : ℝ) =
        (1 - η) / (N : ℝ) := by
      dsimp [η, δ]; field_simp; ring
    have hhi_factor : 1 / (N : ℝ) + δ ≤ (1 + η) / (N : ℝ) := by
      rw [le_div_iff₀ hNR_pos, add_mul, one_div_mul_cancel hNR_pos.ne']
      linarith [hδ_le_η]
    have hin_bounds :
        (S_in.card : ℝ) * ((t : ℝ) ^ l * ((1 - η) / (N : ℝ))) ≤
          ∑ M ∈ S_in, ((Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
            IsAltCycleIn G x l M v)).card : ℝ) ∧
        ∑ M ∈ S_in, ((Finset.univ.filter (fun v : Fin (l + 1) → Fin N =>
            IsAltCycleIn G x l M v)).card : ℝ) ≤
          (S_in.card : ℝ) * ((t : ℝ) ^ l * ((1 + η) / (N : ℝ))) := by
      constructor
      · calc
          (S_in.card : ℝ) * ((t : ℝ) ^ l * ((1 - η) / (N : ℝ)))
              = ∑ _M ∈ S_in, (t : ℝ) ^ l * ((1 - η) / (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun M _ => by
                rw [← hlo_factor]
                exact (altCycleIn_card_bounds hN G ht_pos hl hreg hε0 hε1 hspec x M).1
      · calc
          _ ≤ ∑ _M ∈ S_in, (t : ℝ) ^ l * ((1 + η) / (N : ℝ)) :=
              Finset.sum_le_sum fun M _ =>
                (altCycleIn_card_bounds hN G ht_pos hl hreg hε0 hε1 hspec x M).2.trans
                  (mul_le_mul_of_nonneg_left hhi_factor (by positivity))
          _ = (S_in.card : ℝ) * ((t : ℝ) ^ l * ((1 + η) / (N : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hout_bounds :
        (S_out.card : ℝ) * ((t : ℝ) ^ (l - 1) * ((1 - η) / (N : ℝ))) ≤
          ∑ M ∈ S_out, ((Finset.univ.filter (fun v : Fin l → Fin N =>
            IsAltCycleOut G x y (by omega : 0 < l) M v)).card : ℝ) ∧
        ∑ M ∈ S_out, ((Finset.univ.filter (fun v : Fin l → Fin N =>
            IsAltCycleOut G x y (by omega : 0 < l) M v)).card : ℝ) ≤
          (S_out.card : ℝ) * ((t : ℝ) ^ (l - 1) * ((1 + η) / (N : ℝ))) := by
      constructor
      · calc
          (S_out.card : ℝ) * ((t : ℝ) ^ (l - 1) * ((1 - η) / (N : ℝ)))
              = ∑ _M ∈ S_out, (t : ℝ) ^ (l - 1) * ((1 - η) / (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun M hM => by
                rw [← hlo_factor]
                simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and] at hM
                exact (altCycleOut_card_bounds hN G ht_pos hl hreg hε0 hε1 hspec hxy M hM).1
      · calc
          _ ≤ ∑ _M ∈ S_out, (t : ℝ) ^ (l - 1) * ((1 + η) / (N : ℝ)) :=
              Finset.sum_le_sum fun M hM => by
                simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and] at hM
                exact (altCycleOut_card_bounds hN G ht_pos hl hreg hε0 hε1 hspec hxy M hM).2.trans
                  (mul_le_mul_of_nonneg_left hhi_factor (by positivity))
          _ = (S_out.card : ℝ) * ((t : ℝ) ^ (l - 1) * ((1 + η) / (N : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    -- Cancel common positive factor t^{l-1} / N
    have hpow_l : (t : ℝ) ^ l = (t : ℝ) ^ (l - 1) * (t : ℝ) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
    have hfac_pos : (0 : ℝ) < (t : ℝ) ^ (l - 1) / (N : ℝ) := by positivity
    have hrel_up : (S_in.card : ℝ) * (t : ℝ) * (1 - η) ≤ (S_out.card : ℝ) * (1 + η) := by
      have h := hin_bounds.1.trans (hdouble.le.trans hout_bounds.2)
      rw [hpow_l] at h
      have h' : ((S_in.card : ℝ) * (t : ℝ) * (1 - η)) * ((t : ℝ) ^ (l - 1) / (N : ℝ)) ≤
          ((S_out.card : ℝ) * (1 + η)) * ((t : ℝ) ^ (l - 1) / (N : ℝ)) := by
        convert h using 1 <;> ring
      exact le_of_mul_le_mul_right h' hfac_pos
    have hrel_lo : (S_out.card : ℝ) * (1 - η) ≤ (S_in.card : ℝ) * (t : ℝ) * (1 + η) := by
      have h := hout_bounds.1.trans (hdouble.symm.le.trans hin_bounds.2)
      rw [hpow_l] at h
      have h' : ((S_out.card : ℝ) * (1 - η)) * ((t : ℝ) ^ (l - 1) / (N : ℝ)) ≤
          ((S_in.card : ℝ) * (t : ℝ) * (1 + η)) * ((t : ℝ) ^ (l - 1) / (N : ℝ)) := by
        convert h using 1 <;> ring
      exact le_of_mul_le_mul_right h' hfac_pos
    -- Convert to P = S_in.card / graphPmCount G and 1 - P = S_out.card / graphPmCount G
    set P := edgeMarginal G x y
    have hP_def : P = (S_in.card : ℝ) / (graphPmCount G : ℝ) := rfl
    have h1mP : 1 - P = (S_out.card : ℝ) / (graphPmCount G : ℝ) := by
      rw [hP_def]
      have hsumR : (S_in.card : ℝ) + (S_out.card : ℝ) = (graphPmCount G : ℝ) := by exact_mod_cast hS_sum
      field_simp; linarith
    have hP_up : P * (t : ℝ) * (1 - η) ≤ (1 - P) * (1 + η) := by
      have h := div_le_div_of_nonneg_right hrel_up hpmR_pos.le
      rw [h1mP, hP_def]
      convert h using 1 <;> ring
    have hP_lo : (1 - P) * (1 - η) ≤ P * (t : ℝ) * (1 + η) := by
      have h := div_le_div_of_nonneg_right hrel_lo hpmR_pos.le
      rw [h1mP, hP_def]
      convert h using 1 <;> ring
    have hP_le1 : P ≤ 1 := by
      rw [hP_def, div_le_one hpmR_pos]
      exact_mod_cast (show S_in.card ≤ graphPmCount G by omega)
    have hP_nn : 0 ≤ P := div_nonneg (Nat.cast_nonneg _) hpmR_pos.le
    have hη_le : η ≤ 1 / 4 := hη
    have hPt_up : P * (t : ℝ) - 1 ≤ 4 * η := by
      have h1 : (P * (t : ℝ) - 1) * (1 - η) ≤ 2 * η := by
        have hP_nonneg_term : 0 ≤ P * (1 + η) := mul_nonneg hP_nn (by linarith)
        linarith [hP_up]
      have h34 : (3 / 4 : ℝ) ≤ 1 - η := by linarith
      have hpos1m : 0 < 1 - η := by linarith
      have hdiv := (le_div_iff₀ hpos1m).mpr h1
      have hle : 2 * η / (1 - η) ≤ 4 * η := by
        rw [div_le_iff₀ hpos1m]; linarith [mul_le_mul_of_nonneg_left h34 (show 0 ≤ 4 * η by linarith)]
      exact hdiv.trans hle
    have hPt_lo : -(4 * η + 1 / (t : ℝ)) ≤ P * (t : ℝ) - 1 := by
      have hden_ge_t : (t : ℝ) ≤ (t : ℝ) * (1 + η) + (1 - η) := by
        have h1 : 0 ≤ (t : ℝ) * η := mul_nonneg htR_pos.le hη_nn
        linarith
      have hden_pos : 0 < (t : ℝ) * (1 + η) + (1 - η) := lt_of_lt_of_le htR_pos hden_ge_t
      have hnum : (1 - P * (t : ℝ)) * ((t : ℝ) * (1 + η) + (1 - η)) ≤ 2 * (t : ℝ) * η + 1 := by
        have hP_comb : 1 - η ≤ P * ((t : ℝ) * (1 + η) + (1 - η)) := by linarith [hP_lo]
        have hmul := mul_le_mul_of_nonneg_left hP_comb htR_pos.le
        have hrew : (t : ℝ) * (P * ((t : ℝ) * (1 + η) + (1 - η))) =
            (P * (t : ℝ)) * ((t : ℝ) * (1 + η) + (1 - η)) := by ring
        rw [hrew] at hmul
        have hdiff : ((t : ℝ) * (1 + η) + (1 - η)) - (t : ℝ) * (1 - η) = 2 * (t : ℝ) * η + (1 - η) := by
          ring
        linarith
      have hdiv : 1 - P * (t : ℝ) ≤ (2 * (t : ℝ) * η + 1) / (t : ℝ) := by
        have h1 := (le_div_iff₀ hden_pos).mpr hnum
        have h2 : (2 * (t : ℝ) * η + 1) / ((t : ℝ) * (1 + η) + (1 - η)) ≤
            (2 * (t : ℝ) * η + 1) / (t : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) htR_pos hden_ge_t
        exact h1.trans h2
      have hsimp : (2 * (t : ℝ) * η + 1) / (t : ℝ) = 2 * η + 1 / (t : ℝ) := by
        rw [add_div, mul_comm 2 (t : ℝ), mul_assoc, mul_div_cancel_left₀ _ htR_pos.ne']
      linarith [hdiv, hsimp, hη_nn]
    rw [abs_le]
    have h1 : P - 1 / (t : ℝ) = (P * (t : ℝ) - 1) / (t : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ htR_pos.ne']
    rw [h1]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right hPt_lo htR_pos.le
    · exact div_le_div_of_nonneg_right (by linarith [hPt_up, show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity])
        htR_pos.le
  refine ⟨hpoint, ?_⟩
  -- Schur's test on the symmetric matrix P - (1/t) • G
  set D := Matrix.of (edgeMarginal G) - (1 / (t : ℝ)) • graphAdjMat G
  have hDsym : Dᵀ = D := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      graphAdjMat, smul_eq_mul]
    have hP_sym : edgeMarginal G j i = edgeMarginal G i j := by
      unfold edgeMarginal
      congr 3
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [← h, M.involutive]
      · intro h; rw [← h, M.involutive]
    rw [hP_sym]
    simp [SimpleGraph.adj_comm]
  refine schur_test_symm_matOpNorm D hDsym (by positivity) fun i => ?_
  have hzero : ∀ j : Fin N, ¬G.Adj i j → |D i j| = 0 := by
    intro j hnot
    have hP0 : edgeMarginal G i j = 0 := by
      unfold edgeMarginal
      have hempty : Finset.univ.filter (fun M : PerfectMatching G => M.mate i = j) = ∅ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h; exact hnot (h ▸ M.adj i)
      simp [hempty]
    simp [D, graphAdjMat, hP0, hnot]
  calc
    ∑ j : Fin N, |D i j|
        = ∑ j ∈ Finset.univ.filter (fun j => G.Adj i j), |D i j| := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => G.Adj i j)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬G.Adj i j), |D i j| = 0 :=
            Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_filter.mp hj).2
          linarith
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j => G.Adj i j), ((4 * η + 1 / (t : ℝ)) / (t : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
          have hDij : D i j = edgeMarginal G i j - 1 / (t : ℝ) := by
            simp [D, graphAdjMat, hadj]
          rw [hDij]
          exact hpoint i j hadj
    _ = ((Finset.univ.filter (fun j => G.Adj i j)).card : ℝ) * ((4 * η + 1 / (t : ℝ)) / (t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (t : ℝ) * ((4 * η + 1 / (t : ℝ)) / (t : ℝ)) := by
          have hcard : (Finset.univ.filter (fun j : Fin N => G.Adj i j)).card = t := by
            have hdeg := hreg i
            rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def] at hdeg
            rw [← hdeg]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
              SimpleGraph.mem_neighborSet]
          rw [hcard]
    _ = 4 * η + 1 / (t : ℝ) := mul_div_cancel₀ _ htR_pos.ne'

/-- **Lemma 3.5 (`lem:edge-marginal` — Granet–Joos Edge-Marginal Stability, Exact Paper Form):**
    Fix `κ > 0` and `K₀ ≥ 1`. There exist `N₀ : ℕ` and `C_marg > 0` depending only on `(κ, K₀)`
    such that for every `N ≥ N₀`, every `t`-regular simple graph `G` on `Fin N` with `t ≥ N^κ`
    that admits a perfect matching and satisfies `‖G - t Π‖ ≤ K₀ √(t log N)`, the uniform
    perfect-matching edge-marginal matrix `P` satisfies
    `|P_{xy} - 1/t| ≤ C_marg / t^2` for every edge `xy ∈ E(G)` and
    `‖P - (1/t) G‖ ≤ C_marg / t`. -/
theorem lemma_3_5_edge_marginal {κ K₀ : ℝ} (hκ : 0 < κ) (hK₀ : 1 ≤ K₀) :
    ∃ (N₀ : ℕ) (C_marg : ℝ), 0 < C_marg ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {t : ℕ},
          (N : ℝ) ^ κ ≤ (t : ℝ) →
          0 < graphPmCount G →
          (∀ v : Fin N, G.degree v = t) →
          matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) ≤
            K₀ * Real.sqrt ((t : ℝ) * Real.log (N : ℝ)) →
          (∀ x y : Fin N, G.Adj x y →
            |edgeMarginal G x y - 1 / (t : ℝ)| ≤ C_marg / (t : ℝ) ^ 2) ∧
          matOpNorm (Matrix.of (edgeMarginal G) - (1 / (t : ℝ)) • graphAdjMat G) ≤
            C_marg / (t : ℝ) := by
  -- Choose s = ⌈6 / κ⌉ + 1, l = 3 * s + 1, C_marg = 8 * l^2 + 12.
  let s : ℕ := Nat.ceil (6 / κ) + 1
  let l : ℕ := 3 * s + 1
  let C_marg : ℝ := 8 * (l : ℝ) ^ 2 + 12
  let M_base : ℝ := max (6 * K₀ ^ 2 / κ) (8 * (l : ℝ) ^ 2 + 8)
  let N₀ : ℕ := max 4 (Nat.ceil (M_base ^ (6 / κ)) + 1)
  refine ⟨N₀, C_marg, by dsimp [C_marg]; positivity, ?_⟩
  intro N hN G _ t ht_ge hpm hreg hspec
  have hN_ge4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : 0 < N := by omega
  have hNR_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hM_pos : 0 < M_base := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hN_ge_Mpow : M_base ^ (6 / κ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (M_base ^ (6 / κ)) + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : M_base ^ (6 / κ) ≤ (Nat.ceil (M_base ^ (6 / κ)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (M_base ^ (6 / κ)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (M_base ^ (6 / κ)) ≤ N)
    exact h2.trans h3
  have hN_k6 : M_base ≤ (N : ℝ) ^ (κ / 6) := by
    have h := Real.rpow_le_rpow (by positivity) hN_ge_Mpow (by positivity : (0 : ℝ) ≤ κ / 6)
    rw [← Real.rpow_mul hM_pos.le, show (6 / κ) * (κ / 6) = 1 by field_simp, Real.rpow_one] at h
    exact h
  have hN_k6_K : 6 * K₀ ^ 2 / κ ≤ (N : ℝ) ^ (κ / 6) := (le_max_left _ _).trans hN_k6
  have hN_k6_l : 8 * (l : ℝ) ^ 2 + 8 ≤ (N : ℝ) ^ (κ / 6) := (le_max_right _ _).trans hN_k6
  have hN_k_ge : (N : ℝ) ^ (κ / 6) ≤ (N : ℝ) ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hNR_ge1 (by linarith)
  have ht_ge_l : 8 * (l : ℝ) ^ 2 + 8 ≤ (t : ℝ) := hN_k6_l.trans (hN_k_ge.trans ht_ge)
  have ht_ge2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by
      have : (0 : ℝ) ≤ 8 * (l : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast this
  have htR_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht_le_N : (t : ℝ) ≤ (N : ℝ) := by
    have hdeg := hreg ⟨0, hN_pos⟩
    have hlt : G.degree ⟨0, hN_pos⟩ < N := by
      simpa using G.degree_lt_card_verts ⟨0, hN_pos⟩
    exact_mod_cast (show t ≤ N by omega)
  -- Define ε = K₀ * √(log N / t) and prove ε ≤ N^{-κ / 3} ≤ 1!
  set ε : ℝ := K₀ * Real.sqrt (Real.log (N : ℝ) / (t : ℝ))
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR_ge1
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hlog_le : Real.log (N : ℝ) ≤ (6 / κ) * (N : ℝ) ^ (κ / 6) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNR_pos (κ / 6))
    rw [Real.log_rpow hNR_pos] at h1
    have h2 : (κ / 6) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (κ / 6) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 6 / κ by positivity)
    rw [← mul_assoc, show (6 / κ) * (κ / 6) = 1 by field_simp, one_mul] at h3
    exact h3
  have hε_sq : ε ^ 2 ≤ ((N : ℝ) ^ (-(κ / 3))) ^ 2 := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ (-(κ / 3))) 2,
      ← Real.rpow_mul hNR_pos.le]
    have hpow_comb : (N : ℝ) ^ (κ / 6) * (N : ℝ) ^ (κ / 6) / (N : ℝ) ^ κ = (N : ℝ) ^ (-(κ / 3) * 2) := by
      rw [← Real.rpow_add hNR_pos, ← Real.rpow_sub hNR_pos]
      congr 1; ring
    calc
      K₀ ^ 2 * (Real.log (N : ℝ) / (t : ℝ))
          ≤ K₀ ^ 2 * (((6 / κ) * (N : ℝ) ^ (κ / 6)) / (N : ℝ) ^ κ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div₀ (by positivity) hlog_le (Real.rpow_pos_of_pos hNR_pos κ) ht_ge
      _ = (6 * K₀ ^ 2 / κ) * (N : ℝ) ^ (κ / 6) / (N : ℝ) ^ κ := by ring
      _ ≤ (N : ℝ) ^ (κ / 6) * (N : ℝ) ^ (κ / 6) / (N : ℝ) ^ κ := by
            gcongr
      _ = (N : ℝ) ^ (-(κ / 3) * (2 : ℕ)) := by norm_num; rw [← neg_mul]; exact hpow_comb
  have hε_le_pow : ε ≤ (N : ℝ) ^ (-(κ / 3)) := by
    have hnn : 0 ≤ (N : ℝ) ^ (-(κ / 3)) := (Real.rpow_pos_of_pos hNR_pos _).le
    nlinarith [sq_nonneg ((N : ℝ) ^ (-(κ / 3)) - ε)]
  have hε1 : ε ≤ 1 := hε_le_pow.trans (Real.rpow_le_one_of_one_le_of_nonpos hNR_ge1 (by linarith))
  have hspec' : matOpNorm (graphAdjMat G - (t : ℝ) • uniformProj N) ≤ ε * (t : ℝ) := by
    refine hspec.trans (le_of_eq ?_)
    dsimp [ε]
    rw [mul_assoc]
    congr 1
    rw [Real.sqrt_div hlog_nn, Real.sqrt_mul htR_pos.le, div_mul_eq_mul_div,
      mul_comm (Real.sqrt (t : ℝ)) (Real.sqrt (Real.log (N : ℝ))),
      eq_div_iff (Real.sqrt_pos.mpr htR_pos).ne', mul_assoc, Real.mul_self_sqrt htR_pos.le]
  -- Show N * ε^s ≤ 1 / t!
  have hs_eq : (l - 1) / 3 = s := by dsimp [l]; omega
  have hsk : (6 : ℝ) ≤ (s : ℝ) * κ := by
    have h1 : 6 / κ ≤ (s : ℝ) := by
      have : (Nat.ceil (6 / κ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show Nat.ceil (6 / κ) ≤ s by dsimp [s]; omega)
      exact (Nat.le_ceil _).trans this
    have := mul_le_mul_of_nonneg_right h1 hκ.le
    rwa [div_mul_cancel₀ _ hκ.ne'] at this
  have hNεs : (N : ℝ) * ε ^ ((l - 1) / 3) ≤ 1 / (t : ℝ) := by
    rw [hs_eq]
    have hεs : ε ^ s ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
      calc
        ε ^ s ≤ ((N : ℝ) ^ (-(κ / 3))) ^ s := pow_le_pow_left₀ hε0 hε_le_pow s
        _ = (N : ℝ) ^ (-(κ / 3) * (s : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]
        _ ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNR_ge1 (by linarith)
    calc
      (N : ℝ) * ε ^ s ≤ (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hεs hNR_pos.le
      _ = 1 / (N : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNR_pos.le,
            Real.rpow_natCast, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hNR_pos.ne', one_mul, one_div]
      _ ≤ 1 / (t : ℝ) := one_div_le_one_div_of_le htR_pos ht_le_N
  set η : ℝ := (N : ℝ) * ε ^ ((l - 1) / 3) +
      (l : ℝ) ^ 2 * (1 + (N : ℝ) * ε ^ ((l - 1) / 3)) / (t : ℝ)
  have hη_le_bound : η ≤ (2 * (l : ℝ) ^ 2 + 1) / (t : ℝ) := by
    have htR_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
    have h1t : (1 : ℝ) / (t : ℝ) ≤ 1 := by rw [div_le_one htR_pos]; linarith
    have h1 : (l : ℝ) ^ 2 * (1 + (N : ℝ) * ε ^ ((l - 1) / 3)) / (t : ℝ) ≤
        (2 * (l : ℝ) ^ 2) / (t : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ htR_pos.le
      nlinarith [sq_nonneg (l : ℝ)]
    dsimp [η]
    rw [add_div]
    linarith
  have hη_le_quarter : η ≤ 1 / 4 := by
    refine hη_le_bound.trans ?_
    rw [div_le_div_iff₀ htR_pos (by norm_num)]
    linarith
  have hfin := lemma_3_5_edge_marginal_finite hN_pos G ht_ge2 (by dsimp [l, s]; omega)
    hpm hreg hε0 hε1 hspec' hη_le_quarter
  have h4η_le : 4 * η + 1 / (t : ℝ) ≤ C_marg / (t : ℝ) := by
    dsimp [C_marg]
    have h4 : 4 * η ≤ (8 * (l : ℝ) ^ 2 + 4) / (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left hη_le_bound (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * ((2 * (l : ℝ) ^ 2 + 1) / (t : ℝ)) = (8 * (l : ℝ) ^ 2 + 4) / (t : ℝ) by ring]
    have hsum : (8 * (l : ℝ) ^ 2 + 4) / (t : ℝ) + 1 / (t : ℝ) = (8 * (l : ℝ) ^ 2 + 5) / (t : ℝ) := by
      ring
    have hle : (8 * (l : ℝ) ^ 2 + 5) / (t : ℝ) ≤ (8 * (l : ℝ) ^ 2 + 12) / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) htR_pos.le
    linarith
  constructor
  · intro x y hxy
    refine (hfin.1 x y hxy).trans ?_
    rw [show (t : ℝ) ^ 2 = (t : ℝ) * (t : ℝ) from sq (t : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right h4η_le htR_pos.le
  · exact hfin.2.trans h4η_le

/-! ### Part 2: Lemma 3.7 — Gurvits's Permanental Lower Bound for Binary Boards -/

/-- A multiaffine polynomial on a finite variable type `σ` with real coefficients, represented
    directly by its coefficient map `c : Finset σ → ℝ`. -/
def evalMA {σ : Type*} [Fintype σ] [DecidableEq σ] (c : Finset σ → ℝ) (z : σ → ℂ) : ℂ :=
  ∑ S : Finset σ, (c S : ℂ) * ∏ i ∈ S, z i

/-- Real evaluation of a multiaffine polynomial. -/
def evalMAReal {σ : Type*} [Fintype σ] [DecidableEq σ] (c : Finset σ → ℝ) (x : σ → ℝ) : ℝ :=
  ∑ S : Finset σ, c S * ∏ i ∈ S, x i

lemma evalMA_ofReal {σ : Type*} [Fintype σ] [DecidableEq σ] (c : Finset σ → ℝ) (x : σ → ℝ) :
    evalMA c (fun i => (x i : ℂ)) = (evalMAReal c x : ℂ) := by
  unfold evalMA evalMAReal
  push_cast
  rfl

/-- A multiaffine polynomial `c` is **real-stable** if it does not vanish whenever every variable
    lies in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def IsRealStable {σ : Type*} [Fintype σ] [DecidableEq σ] (c : Finset σ → ℝ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → evalMA c z ≠ 0

/-- Decomposition of a multiaffine polynomial on `Option (Option τ)` into its four components
    `A + B x + C y + D x y` with respect to the distinguished pair `(x, y) = (none, some none)`. -/
def splitA {τ : Type*} [DecidableEq τ] (c : Finset (Option (Option τ)) → ℝ) (S : Finset τ) : ℝ :=
  c (S.image (Option.some ∘ Option.some))

def splitB {τ : Type*} [DecidableEq τ] (c : Finset (Option (Option τ)) → ℝ) (S : Finset τ) : ℝ :=
  c (insert none (S.image (Option.some ∘ Option.some)))

def splitC {τ : Type*} [DecidableEq τ] (c : Finset (Option (Option τ)) → ℝ) (S : Finset τ) : ℝ :=
  c (insert (some none) (S.image (Option.some ∘ Option.some)))

def splitD {τ : Type*} [DecidableEq τ] (c : Finset (Option (Option τ)) → ℝ) (S : Finset τ) : ℝ :=
  c (insert none (insert (some none) (S.image (Option.some ∘ Option.some))))

/-- Contraction of a pair `(x, y)` in Gurvits's proof: identifies `x = y = z` and extracts the
    coefficient of `z`, producing `B + C`. -/
def contractPair {τ : Type*} [DecidableEq τ] (c : Finset (Option (Option τ)) → ℝ) :
    Finset τ → ℝ :=
  fun S => splitB c S + splitC c S

/-- Extend `z : τ → α` with `x` at `none` and `y` at `some none`. -/
def extPair {τ α : Type*} (x y : α) (z : τ → α) : Option (Option τ) → α
  | none => x
  | some none => y
  | some (some t) => z t

lemma evalMA_split {τ : Type*} [Fintype τ] [DecidableEq τ]
    (c : Finset (Option (Option τ)) → ℝ) (x y : ℂ) (z : τ → ℂ) :
    evalMA c (extPair x y z) =
      evalMA (splitA c) z + evalMA (splitB c) z * x +
      evalMA (splitC c) z * y + evalMA (splitD c) z * x * y := by
  classical
  -- Partition Finset (Option (Option τ)) according to membership of `none` and `some none`
  let emb : Finset τ → Finset (Option (Option τ)) := fun S => S.image (Option.some ∘ Option.some)
  have hemb_inj : Function.Injective emb := by
    intro S₁ S₂ h
    ext t
    have : some (some t) ∈ emb S₁ ↔ some (some t) ∈ emb S₂ := by rw [h]
    simpa [emb] using this
  have hnot0 : ∀ S : Finset τ, (none : Option (Option τ)) ∉ emb S := by
    intro S h; simp [emb] at h
  have hnot1 : ∀ S : Finset τ, (some none : Option (Option τ)) ∉ emb S := by
    intro S h; simp [emb] at h
  have hprod_emb : ∀ S : Finset τ, ∏ i ∈ emb S, extPair x y z i = ∏ t ∈ S, z t := by
    intro S
    dsimp [emb]
    rw [Finset.prod_image (g := Option.some ∘ Option.some)
      (fun a _ b _ h => Option.some_injective _ (Option.some_injective _ h))]
    rfl
  let f : Finset (Option (Option τ)) → ℂ := fun U => (c U : ℂ) * ∏ i ∈ U, extPair x y z i
  have hpart : ∑ U : Finset (Option (Option τ)), f U =
      ∑ S : Finset τ, (f (emb S) + f (insert none (emb S)) +
        f (insert (some none) (emb S)) + f (insert none (insert (some none) (emb S)))) := by
    let g : Finset (Option (Option τ)) → Finset τ :=
      fun U => (Finset.univ : Finset τ).filter (fun t => some (some t) ∈ U)
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset (Finset τ)))
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfib : (Finset.univ.filter (fun U : Finset (Option (Option τ)) => g U = S)) =
        {emb S, insert none (emb S), insert (some none) (emb S),
          insert none (insert (some none) (emb S))} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hU
        have hss : ∀ t : τ, some (some t) ∈ U ↔ t ∈ S := by
          intro t; rw [← hU]; simp [g]
        by_cases h0 : (none : Option (Option τ)) ∈ U <;>
        by_cases h1 : (some none : Option (Option τ)) ∈ U
        · right; right; right
          ext u; rcases u with _ | (_ | t)
          · simp [h0]
          · simp [h1]
          · simp [emb, hss t]
        · right; left
          ext u; rcases u with _ | (_ | t)
          · simp [h0]
          · simp [h1, emb]
          · simp [emb, hss t]
        · right; right; left
          ext u; rcases u with _ | (_ | t)
          · simp [h0, emb]
          · simp [h1]
          · simp [emb, hss t]
        · left
          ext u; rcases u with _ | (_ | t)
          · simp [h0, emb]
          · simp [h1, emb]
          · simp [emb, hss t]
      · rintro (rfl | rfl | rfl | rfl) <;> (ext t; simp [g, emb])
    rw [hfib]
    have hne1 : emb S ≠ insert none (emb S) := fun h => hnot0 S (h ▸ Finset.mem_insert_self _ _)
    have hne2 : emb S ≠ insert (some none) (emb S) := fun h => hnot1 S (h ▸ Finset.mem_insert_self _ _)
    have hne3 : emb S ≠ insert none (insert (some none) (emb S)) :=
      fun h => hnot0 S (h ▸ Finset.mem_insert_self _ _)
    have hne4 : insert none (emb S) ≠ insert (some none) (emb S) := fun h => by
      have : (some none : Option (Option τ)) ∈ insert none (emb S) :=
        h ▸ Finset.mem_insert_self _ _
      simp [hnot1 S] at this
    have hne5 : insert none (emb S) ≠ insert none (insert (some none) (emb S)) := fun h => by
      have : (some none : Option (Option τ)) ∈ insert none (emb S) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      simp [hnot1 S] at this
    have hne6 : insert (some none) (emb S) ≠ insert none (insert (some none) (emb S)) := fun h => by
      have : (none : Option (Option τ)) ∈ insert (some none) (emb S) :=
        h ▸ Finset.mem_insert_self _ _
      simp [hnot0 S] at this
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      hne1, hne2, hne3, hne4, hne5, hne6, not_false_eq_true, and_self, Finset.sum_singleton]
    ring
  unfold evalMA
  change ∑ U : Finset (Option (Option τ)), f U = _
  rw [hpart]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun S _ => by simp [f, splitA, emb, hprod_emb]
      · refine Finset.sum_congr rfl fun S _ => ?_
        dsimp [f, splitB, emb]
        rw [Finset.prod_insert (hnot0 S), hprod_emb]; dsimp [extPair]; ring
    · refine Finset.sum_congr rfl fun S _ => ?_
      dsimp [f, splitC, emb]
      rw [Finset.prod_insert (hnot1 S), hprod_emb]; dsimp [extPair]; ring
  · refine Finset.sum_congr rfl fun S _ => ?_
    have hnot0' : (none : Option (Option τ)) ∉ insert (some none) (emb S) := by
      simp [hnot0 S]
    dsimp [f, splitD, emb]
    rw [Finset.prod_insert hnot0', Finset.prod_insert (hnot1 S), hprod_emb]; dsimp [extPair]; ring

lemma evalMAReal_split {τ : Type*} [Fintype τ] [DecidableEq τ]
    (c : Finset (Option (Option τ)) → ℝ) (x y : ℝ) (z : τ → ℝ) :
    evalMAReal c (extPair x y z) =
      evalMAReal (splitA c) z + evalMAReal (splitB c) z * x +
      evalMAReal (splitC c) z * y + evalMAReal (splitD c) z * x * y := by
  have h := evalMA_split c (x : ℂ) (y : ℂ) (fun t => (z t : ℂ))
  have hext : extPair (x : ℂ) (y : ℂ) (fun t => (z t : ℂ)) =
      fun u => ((extPair x y z u : ℝ) : ℂ) := by
    funext u; rcases u with _ | (_ | t) <;> rfl
  rw [hext, evalMA_ofReal, evalMA_ofReal, evalMA_ofReal, evalMA_ofReal, evalMA_ofReal] at h
  exact_mod_cast h

/-- **Elementary stability inequality `AD ≤ BC`** for a real-stable bilinear polynomial
    `A + B x + C y + D x y` with nonnegative real coefficients. -/
theorem stability_ad_le_bc {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hstab : ∀ x y : ℂ, 0 < x.im → 0 < y.im →
      (A : ℂ) + (B : ℂ) * x + (C : ℂ) * y + (D : ℂ) * x * y ≠ 0) :
    A * D ≤ B * C := by
  by_contra hlt
  push Not at hlt
  -- Since B, C ≥ 0, A * D > B * C ≥ 0 implies A > 0 and D > 0!
  have hAD_pos : 0 < A * D := lt_of_le_of_lt (mul_nonneg hB hC) hlt
  have hD_pos : 0 < D := by nlinarith
  -- Plug in x = I (so x.im = 1 > 0) and y = -(A + B*I) / (C + D*I)
  let denom : ℂ := (C : ℂ) + (D : ℂ) * Complex.I
  have hden_ne : denom ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [denom] at him
    linarith
  let y : ℂ := -((A : ℂ) + (B : ℂ) * Complex.I) / denom
  have hy_im : 0 < y.im := by
    have hnorm : 0 < Complex.normSq denom := Complex.normSq_pos.mpr hden_ne
    have hre : denom.re = C := by simp [denom]
    have him : denom.im = D := by simp [denom]
    have hy_calc : y.im = (A * D - B * C) / Complex.normSq denom := by
      simp only [y, Complex.div_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, hre, him]
      ring
    rw [hy_calc]
    exact div_pos (sub_pos.mpr hlt) hnorm
  have hzero : (A : ℂ) + (B : ℂ) * Complex.I + (C : ℂ) * y + (D : ℂ) * Complex.I * y = 0 := by
    have hfac : (A : ℂ) + (B : ℂ) * Complex.I + (C : ℂ) * y + (D : ℂ) * Complex.I * y =
        ((A : ℂ) + (B : ℂ) * Complex.I) + denom * y := by
      simp [denom]; ring
    rw [hfac]
    simp only [y]
    rw [mul_div_cancel₀ _ hden_ne]
    ring
  exact hstab Complex.I y (by simp) hy_im hzero

/-- **Capacity-preservation step** of Gurvits's proof:
    if `L * x^p * y^{1-p} ≤ A + B x + C y + D x y` for all `x, y > 0` and `A D ≤ B C`, then
    `L * (p^p * (1 - p)^{1 - p}) ≤ B + C`. -/
theorem capacity_step_lower_bound {A B C D L p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hp0 : 0 < p) (hp1 : p < 1) (hAD : A * D ≤ B * C)
    (hbound : ∀ x y : ℝ, 0 < x → 0 < y →
      L * x ^ p * y ^ (1 - p) ≤ A + B * x + C * y + D * x * y) :
    L * (p ^ p * (1 - p) ^ (1 - p)) ≤ B + C := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  -- First show: for every t > 0, L * t^p ≤ B * t + C + 2 * √(A * D * t)
  have hstep1 : ∀ t : ℝ, 0 < t → L * t ^ p ≤ (Real.sqrt (B * t) + Real.sqrt C) ^ 2 := by
    intro t ht
    have hsq : (Real.sqrt (B * t) + Real.sqrt C) ^ 2 =
        B * t + C + 2 * Real.sqrt (B * C * t) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hB ht.le), Real.sq_sqrt hC,
        mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hB ht.le)]
      have : B * t * C = B * C * t := by ring
      rw [this]; ring
    have hAD_sqrt : Real.sqrt (A * D * t) ≤ Real.sqrt (B * C * t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAD ht.le)
    rw [hsq]
    have hfor_y : ∀ y : ℝ, 0 < y → L * t ^ p ≤ A / y + B * t + C + D * t * y := by
      intro y hy
      have hb := hbound (t * y) y (mul_pos ht hy) hy
      have hpow : (t * y) ^ p * y ^ (1 - p) = t ^ p * y := by
        rw [Real.mul_rpow ht.le hy.le, mul_assoc, ← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
      rw [mul_assoc, hpow, ← mul_assoc] at hb
      have hdiv := div_le_div_of_nonneg_right hb hy.le
      rw [mul_div_cancel_right₀ _ hy.ne'] at hdiv
      refine hdiv.trans (le_of_eq ?_)
      field_simp
    by_cases hAD0 : A = 0 ∨ D = 0
    · -- Take limit y → ∞ (if D = 0) or y → 0+ (if A = 0)
      rcases hAD0 with rfl | rfl
      · -- A = 0: for all y > 0, L * t^p ≤ B * t + C + D * t * y
        by_contra hgt
        push Not at hgt
        set gap := L * t ^ p - (B * t + C + 2 * Real.sqrt (B * C * t))
        have hgap : 0 < gap := sub_pos.mpr hgt
        have hD_ge : 0 ≤ D * t := mul_nonneg hD ht.le
        let y := gap / (2 * (D * t + 1))
        have hy : 0 < y := by positivity
        have h1 := hfor_y y hy
        simp only [zero_div, zero_add] at h1
        have h2 : D * t * y < gap := by
          dsimp [y]
          have : D * t < 2 * (D * t + 1) := by linarith
          calc
            D * t * (gap / (2 * (D * t + 1))) = gap * (D * t / (2 * (D * t + 1))) := by ring
            _ < gap * 1 := by
              refine mul_lt_mul_of_pos_left ?_ hgap
              rw [div_lt_one (by positivity)]; linarith
            _ = gap := mul_one _
        have hsqrt_nn : 0 ≤ 2 * Real.sqrt (B * C * t) := by positivity
        linarith
      · -- D = 0: for all y > 0, L * t^p ≤ A / y + B * t + C
        by_contra hgt
        push Not at hgt
        set gap := L * t ^ p - (B * t + C + 2 * Real.sqrt (B * C * t))
        have hgap : 0 < gap := sub_pos.mpr hgt
        let y := 2 * (A + 1) / gap
        have hy : 0 < y := by positivity
        have h1 := hfor_y y hy
        simp only [zero_mul, add_zero] at h1
        have h2 : A / y < gap := by
          dsimp [y]
          rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        have hsqrt_nn : 0 ≤ 2 * Real.sqrt (B * C * t) := by positivity
        linarith
    · push Not at hAD0
      have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAD0.1)
      have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hAD0.2)
      let y := Real.sqrt (A / (D * t))
      have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hApos (mul_pos hDpos ht))
      have h1 := hfor_y y hy
      have hAD_eq : A / y + D * t * y = 2 * Real.sqrt (A * D * t) := by
        have hDt_pos : 0 < D * t := mul_pos hDpos ht
        have hsq1 : y * y = A / (D * t) := Real.mul_self_sqrt (div_nonneg hA hDt_pos.le)
        have hsum_pos : 0 ≤ A / y + D * t * y := by positivity
        have hsq_eq : (A / y + D * t * y) ^ 2 = (2 * Real.sqrt (A * D * t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hy2 : y ^ 2 = A / (D * t) := by rw [sq, hsq1]
          have : (A / y + D * t * y) ^ 2 = A ^ 2 / y ^ 2 + 2 * A * D * t + (D * t) ^ 2 * y ^ 2 := by
            field_simp; ring
          rw [this, hy2]
          field_simp; ring
        have h2nn : 0 ≤ 2 * Real.sqrt (A * D * t) := by positivity
        nlinarith [sq_nonneg ((A / y + D * t * y) - 2 * Real.sqrt (A * D * t))]
      linarith [h1, hAD_eq, hAD_sqrt]
  -- Now optimize t > 0!
  by_cases hBC0 : B = 0 ∨ C = 0
  · rcases hBC0 with rfl | rfl
    · -- B = 0: for all t > 0, L * t^p ≤ C. Taking t → ∞ forces L = 0!
      have hL0 : L = 0 := by
        by_contra hLne
        have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLne)
        let t := ((C + 1) / L) ^ (1 / p) + 1
        have ht : 0 < t := by positivity
        have h1 := hstep1 t ht
        simp only [zero_mul, Real.sqrt_zero, zero_add, Real.sq_sqrt hC] at h1
        have ht_ge : ((C + 1) / L) ^ (1 / p) ≤ t := by dsimp [t]; linarith
        have htp : (C + 1) / L ≤ t ^ p := by
          have := Real.rpow_le_rpow (by positivity) ht_ge hp0.le
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at this
          exact this
        have hLtp : C + 1 ≤ L * t ^ p := by
          have := mul_le_mul_of_nonneg_left htp hLpos.le
          rwa [mul_div_cancel₀ _ hLpos.ne'] at this
        linarith
      rw [hL0, zero_mul]; exact add_nonneg le_rfl hC
    · -- C = 0: for all t > 0, L * t^p ≤ B * t, i.e., L ≤ B * t^{1-p}. Taking t → 0+ forces L = 0!
      have hL0 : L = 0 := by
        by_contra hLne
        have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLne)
        let t := (L / (2 * (B + 1))) ^ (1 / (1 - p))
        have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
        have h1 := hstep1 t ht
        simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt (mul_nonneg hB ht.le)] at h1
        have hdiv : L ≤ B * t ^ (1 - p) := by
          have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
          have hmul : B * t = B * t ^ (1 - p) * t ^ p := by
            rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
          rw [hmul] at h1
          exact le_of_mul_le_mul_right h1 htp_pos
        have ht1mp : t ^ (1 - p) = L / (2 * (B + 1)) := by
          dsimp [t]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mp.ne', Real.rpow_one]
        rw [ht1mp] at hdiv
        have hlt : B * (L / (2 * (B + 1))) < L := by
          have hB_lt : B < 2 * (B + 1) := by linarith
          calc
            B * (L / (2 * (B + 1))) = L * (B / (2 * (B + 1))) := by ring
            _ < L * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hB_lt) hLpos
            _ = L := mul_one _
        linarith
      rw [hL0, zero_mul]; exact add_nonneg hB le_rfl
  · push Not at hBC0
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBC0.1)
    have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hBC0.2)
    -- Plug in t = (C / B) * (p / (1 - p))^2
    let t := (C / B) * (p / (1 - p)) ^ 2
    have ht : 0 < t := by positivity
    have h1 := hstep1 t ht
    have hBt_sqrt : Real.sqrt (B * t) = Real.sqrt C * (p / (1 - p)) := by
      have hBt : B * t = C * (p / (1 - p)) ^ 2 := by dsimp [t]; field_simp
      rw [hBt, Real.sqrt_mul hC, Real.sqrt_sq (by positivity)]
    have hsum_sq : (Real.sqrt (B * t) + Real.sqrt C) ^ 2 = C / (1 - p) ^ 2 := by
      rw [hBt_sqrt]
      have hfac : Real.sqrt C * (p / (1 - p)) + Real.sqrt C = Real.sqrt C / (1 - p) := by
        field_simp; ring
      rw [hfac, div_pow, Real.sq_sqrt hC]
    rw [hsum_sq] at h1
    -- Compute t^p = C^p * B^{-p} * p^{2p} * (1-p)^{-2p}
    have htp : t ^ p = C ^ p / B ^ p * (p ^ (2 * p) / (1 - p) ^ (2 * p)) := by
      dsimp [t]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hC hB]
      congr 1
      rw [div_pow, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast p 2, ← Real.rpow_mul hp0.le,
        ← Real.rpow_natCast (1 - p) 2, ← Real.rpow_mul h1mp.le]
      norm_num
    -- Therefore L * (p^p * (1-p)^{1-p})^2 ≤ B^p * C^{1-p}
    have h2 : L * (p ^ p * (1 - p) ^ (1 - p)) ^ 2 ≤ B ^ p * C ^ (1 - p) := by
      have hBp_pos : 0 < B ^ p := Real.rpow_pos_of_pos hBpos p
      have hCp_pos : 0 < C ^ p := Real.rpow_pos_of_pos hCpos p
      have h1mp_pos : 0 < (1 - p) ^ (2 * p) := Real.rpow_pos_of_pos h1mp _
      have hC_split : C = C ^ (1 - p) * C ^ p := by
        rw [← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one]
      have h1mp_split : (1 - p) ^ (2 * (1 - p)) * (1 - p) ^ (2 * p) = (1 - p) ^ 2 := by
        rw [← Real.rpow_add h1mp, show 2 * (1 - p) + 2 * p = (2 : ℕ) by ring, Real.rpow_natCast]
      have hp_sq : (p ^ p) ^ 2 = p ^ (2 * p) := by
        rw [← Real.rpow_natCast (p ^ p) 2, ← Real.rpow_mul hp0.le, mul_comm]; norm_num
      have h1mp_sq : ((1 - p) ^ (1 - p)) ^ 2 = (1 - p) ^ (2 * (1 - p)) := by
        rw [← Real.rpow_natCast ((1 - p) ^ (1 - p)) 2, ← Real.rpow_mul h1mp.le, mul_comm]; norm_num
      rw [mul_pow, hp_sq, h1mp_sq]
      rw [htp] at h1
      have hmul := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ B ^ p * (1 - p) ^ 2 / C ^ p by positivity)
      have hlhs : L * (C ^ p / B ^ p * (p ^ (2 * p) / (1 - p) ^ (2 * p))) *
          (B ^ p * (1 - p) ^ 2 / C ^ p) = L * (p ^ (2 * p) * (1 - p) ^ (2 * (1 - p))) := by
        rw [← h1mp_split]; field_simp
      have hrhs : C / (1 - p) ^ 2 * (B ^ p * (1 - p) ^ 2 / C ^ p) = B ^ p * C ^ (1 - p) := by
        conv_lhs => arg 1; arg 1; rw [hC_split]
        field_simp
      linarith [hmul, hlhs, hrhs]
    -- Finally by weighted AM-GM: B^p * C^{1-p} = p^p (1-p)^{1-p} * (B/p)^p * (C/(1-p))^{1-p}
    -- ≤ p^p (1-p)^{1-p} * (p * (B/p) + (1-p) * (C/(1-p))) = p^p (1-p)^{1-p} * (B + C)!
    have hamgm : (B / p) ^ p * (C / (1 - p)) ^ (1 - p) ≤ B + C := by
      have h := Real.geom_mean_le_arith_mean2_weighted hp0.le h1mp.le
        (div_nonneg hB hp0.le) (div_nonneg hC h1mp.le) (add_sub_cancel p 1)
      have hr : p * (B / p) + (1 - p) * (C / (1 - p)) = B + C := by field_simp
      rwa [hr] at h
    have hbp_pos : 0 < p ^ p * (1 - p) ^ (1 - p) := by positivity
    have hmul_bp : B ^ p * C ^ (1 - p) ≤ (p ^ p * (1 - p) ^ (1 - p)) * (B + C) := by
      have h := mul_le_mul_of_nonneg_left hamgm hbp_pos.le
      have hrew : (p ^ p * (1 - p) ^ (1 - p)) * ((B / p) ^ p * (C / (1 - p)) ^ (1 - p)) =
          B ^ p * C ^ (1 - p) := by
        rw [Real.div_rpow hB hp0.le, Real.div_rpow hC h1mp.le]
        have hp_ne : p ^ p ≠ 0 := (Real.rpow_pos_of_pos hp0 p).ne'
        have h1mp_ne : (1 - p) ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos h1mp (1 - p)).ne'
        field_simp
      linarith [h, hrew]
    have h3 : L * (p ^ p * (1 - p) ^ (1 - p)) * (p ^ p * (1 - p) ^ (1 - p)) ≤
        (B + C) * (p ^ p * (1 - p) ^ (1 - p)) := by
      calc
        L * (p ^ p * (1 - p) ^ (1 - p)) * (p ^ p * (1 - p) ^ (1 - p))
            = L * (p ^ p * (1 - p) ^ (1 - p)) ^ 2 := by ring
        _ ≤ B ^ p * C ^ (1 - p) := h2
        _ ≤ (p ^ p * (1 - p) ^ (1 - p)) * (B + C) := hmul_bp
        _ = (B + C) * (p ^ p * (1 - p) ^ (1 - p)) := mul_comm _ _
    exact le_of_mul_le_mul_right h3 hbp_pos

/-! #### Elementary Preservation of Real Stability under Pair Contraction (Zero Hurwitz!) -/

/-- Helper: given a nonzero complex constant `c ≠ 0` and integer `k ≠ 0`, for any `ε > 0`
    there exists a complex unit `u` (`‖u‖ = 1`) such that `(c * u^k).im > 0` and in fact
    `(c * u^k) = ‖c‖ * I` (purely positive imaginary). -/
lemma exists_unit_mul_pow_eq_norm_I {c : ℂ} (_hc : c ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ c * u ^ k = (‖c‖ : ℂ) * Complex.I := by
  -- Write c = ‖c‖ * exp(i * θ), then choose u = exp(i * (π/2 - θ) / k)
  let θ : ℝ := Complex.arg c
  let φ : ℝ := (Real.pi / 2 - θ) / (k : ℝ)
  refine ⟨Complex.exp ((φ : ℂ) * Complex.I), ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I φ
  · have hc_polar : c = (‖c‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I c).symm
    have hpow : (Complex.exp ((φ : ℂ) * Complex.I)) ^ k =
        Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_intCast_mul]
      congr 1; push_cast; ring
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hkφ : (k : ℝ) * φ = Real.pi / 2 - θ := mul_div_cancel₀ _ hkR
    rw [hpow, hkφ]
    conv_lhs => rw [hc_polar]
    rw [mul_assoc, ← Complex.exp_add]
    have hadd : (θ : ℂ) * Complex.I + ((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I =
        ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast; ring
    rw [hadd, Complex.exp_pi_div_two_mul_I]

/-- Helper: for any nonzero univariate polynomial `p(t) = ∑_{j=0}^d a_j t^j` over `ℂ`,
    there exist `k ≤ d`, `α ≠ 0`, and `M ≥ 0` such that `‖p(t) - α * t^k‖ ≤ M * ‖t‖^(k+1)`
    for all `‖t‖ ≤ 1`. -/
lemma poly_leading_term_near_zero {d : ℕ} (a : Fin (d + 1) → ℂ)
    (hne : ∃ j : Fin (d + 1), a j ≠ 0) :
    ∃ (k : ℕ) (α : ℂ) (M : ℝ), k ≤ d ∧ α ≠ 0 ∧ 0 ≤ M ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 →
        ‖(∑ j : Fin (d + 1), a j * t ^ j.1) - α * t ^ k‖ ≤ M * ‖t‖ ^ (k + 1) := by
  classical
  let S := (Finset.univ : Finset (Fin (d + 1))).filter (fun j => a j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  have hj₀_ne : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_le : ∀ j : Fin (d + 1), a j ≠ 0 → j₀.1 ≤ j.1 := fun j hj =>
    Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨j₀.1, a j₀, ∑ j : Fin (d + 1), ‖a j‖, Nat.le_of_lt_succ j₀.2, hj₀_ne,
    Finset.sum_nonneg fun j _ => norm_nonneg _, fun t ht => ?_⟩
  have hsplit : (∑ j : Fin (d + 1), a j * t ^ j.1) - a j₀ * t ^ j₀.1 =
      ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase j₀, a j * t ^ j.1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₀)]
  rw [hsplit]
  calc
    ‖∑ j ∈ Finset.univ.erase j₀, a j * t ^ j.1‖
        ≤ ∑ j ∈ Finset.univ.erase j₀, ‖a j * t ^ j.1‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase j₀, ‖a j‖ * ‖t‖ ^ (j₀.1 + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_pow]
        by_cases haj : a j = 0
        · simp [haj]
        · have hj_gt : j₀.1 + 1 ≤ j.1 := by
            have hle := hj₀_le j haj
            have hne' : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have : j.1 ≠ j₀.1 := Fin.val_ne_of_ne hne'
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg t) ht hj_gt)
            (norm_nonneg _)
    _ ≤ ∑ j : Fin (d + 1), ‖a j‖ * ‖t‖ ^ (j₀.1 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    _ = (∑ j : Fin (d + 1), ‖a j‖) * ‖t‖ ^ (j₀.1 + 1) := (Finset.sum_mul _ _ _).symm

/-- For any multiaffine polynomial `c : Finset τ → ℝ` and line `z(t) = z₀ + t • v`, the map
    `t ↦ evalMA c (fun i => z₀ i + t * v i)` is a univariate polynomial of degree `≤ |τ|`. -/
lemma evalMA_line_poly {τ : Type*} [Fintype τ] [DecidableEq τ]
    (c : Finset τ → ℝ) (z₀ v : τ → ℂ) :
    ∃ a : Fin (Fintype.card τ + 1) → ℂ,
      ∀ t : ℂ, evalMA c (fun i => z₀ i + t * v i) =
        ∑ j : Fin (Fintype.card τ + 1), a j * t ^ j.1 := by
  classical
  -- Expand ∏ i ∈ S, (z₀ i + t * v i) = ∑ T ⊆ S, (∏ i ∈ S \ T, z₀ i) * (∏ i ∈ T, v i) * t^|T|
  let a : Fin (Fintype.card τ + 1) → ℂ := fun j =>
    ∑ S : Finset τ, (c S : ℂ) *
      ∑ T ∈ S.powerset.filter (fun T => T.card = j.1),
        (∏ i ∈ S \ T, z₀ i) * (∏ i ∈ T, v i)
  refine ⟨a, fun t => ?_⟩
  unfold evalMA
  have hprod : ∀ S : Finset τ,
      ∏ i ∈ S, (z₀ i + t * v i) =
        ∑ T ∈ S.powerset, ((∏ i ∈ S \ T, z₀ i) * (∏ i ∈ T, v i)) * t ^ T.card := by
    intro S
    have hcomm : ∏ i ∈ S, (z₀ i + t * v i) = ∏ i ∈ S, (t * v i + z₀ i) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [hprod]
  have hsum_j : ∀ S : Finset τ,
      ∑ T ∈ S.powerset, ((∏ i ∈ S \ T, z₀ i) * (∏ i ∈ T, v i)) * t ^ T.card =
        ∑ j : Fin (Fintype.card τ + 1),
          (∑ T ∈ S.powerset.filter (fun T => T.card = j.1),
            (∏ i ∈ S \ T, z₀ i) * (∏ i ∈ T, v i)) * t ^ j.1 := by
    intro S
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun T : Finset τ => (⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T)⟩ :
        Fin (Fintype.card τ + 1)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    have hfilt : S.powerset.filter (fun T => (⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T)⟩ :
        Fin (Fintype.card τ + 1)) = j) = S.powerset.filter (fun T => T.card = j.1) := by
      ext T; simp [Fin.ext_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  simp_rw [hsum_j, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [a]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- If a multiaffine polynomial `c` has a nonzero evaluation at some `z₁`, then along any line
    `z₀ + t • (z₁ - z₀)` the corresponding univariate polynomial is nonzero. -/
lemma evalMA_line_nonzero {τ : Type*} [Fintype τ] [DecidableEq τ]
    {c : Finset τ → ℝ} {z₀ z₁ : τ → ℂ} (h1 : evalMA c z₁ ≠ 0)
    {a : Fin (Fintype.card τ + 1) → ℂ}
    (ha : ∀ t : ℂ, evalMA c (fun i => z₀ i + t * (z₁ i - z₀ i)) =
      ∑ j : Fin (Fintype.card τ + 1), a j * t ^ j.1) :
    ∃ j : Fin (Fintype.card τ + 1), a j ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := ha 1
  simp only [one_mul, add_sub_cancel, one_pow, mul_one, h, Finset.sum_const_zero] at h0
  exact h1 h0

/-- **Key Stability Preservation under Pair Contraction (Elementary Proof — Zero Hurwitz!):**
    If `c` is real-stable on `Option (Option τ)` and `contractPair c` is not identically zero
    (witnessed by `∃ z₁, evalMA (contractPair c) z₁ ≠ 0`), then `contractPair c` is real-stable! -/
theorem contractPair_preserves_stable {τ : Type*} [Fintype τ] [DecidableEq τ]
    (c : Finset (Option (Option τ)) → ℝ)
    (hstab : IsRealStable c)
    (hne_zero : ∃ z₁ : τ → ℂ, evalMA (contractPair c) z₁ ≠ 0) :
    IsRealStable (contractPair c) := by
  intro z₀ hz₀ hcontra
  -- For every z in H^τ and every w in H, P(w, w, z) = D(z) w^2 + E(z) w + A(z) ≠ 0,
  -- where E = contractPair c = B + C.
  have hq_ne : ∀ z : τ → ℂ, (∀ i, 0 < (z i).im) → ∀ w : ℂ, 0 < w.im →
      evalMA (splitD c) z * w ^ 2 + evalMA (contractPair c) z * w + evalMA (splitA c) z ≠ 0 := by
    intro z hz w hw
    have h := hstab (extPair w w z) (fun u => by rcases u with _ | (_ | t); exacts [hw, hw, hz t])
    rw [evalMA_split] at h
    have hE : evalMA (contractPair c) z = evalMA (splitB c) z + evalMA (splitC c) z := by
      unfold evalMA contractPair
      simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    rw [hE]
    intro h0; apply h; linear_combination h0
  -- Choose a witness point z₁ where E(z₁) ≠ 0 (and if D is not identically 0, also D(z₁) ≠ 0)
  obtain ⟨z₁_E, hE1⟩ := hne_zero
  -- Check whether splitD c vanishes identically on all points of ℂ^τ
  by_cases hD_zero : ∀ z : τ → ℂ, evalMA (splitD c) z = 0
  · -- Case 1: D ≡ 0 identically! Then E(z) w + A(z) ≠ 0 on H^τ × H.
    -- Since E(z₀) = 0 and z₀ ∈ H^τ, plugging w = I gives A(z₀) ≠ 0!
    have hA0 : evalMA (splitA c) z₀ ≠ 0 := by
      have h := hq_ne z₀ hz₀ Complex.I (by simp)
      rw [hD_zero z₀, hcontra] at h
      simpa using h
    -- Expand E(z₀ + t(z₁_E - z₀)) and A(z₀ + t(z₁_E - z₀)) along the line
    set v : τ → ℂ := fun i => z₁_E i - z₀ i
    obtain ⟨aE, haE⟩ := evalMA_line_poly (contractPair c) z₀ v
    obtain ⟨aA, haA⟩ := evalMA_line_poly (splitA c) z₀ v
    have hE_nz : ∃ j, aE j ≠ 0 := evalMA_line_nonzero hE1 haE
    obtain ⟨kE, αE, ME, _, hαE, hME, hE_est⟩ := poly_leading_term_near_zero aE hE_nz
    -- Since E(z₀) = 0, kE ≥ 1!
    have hkE_pos : 1 ≤ kE := by
      by_contra h0
      have hk0 : kE = 0 := by omega
      subst hk0
      have h00 := hE_est 0 (by simp)
      have hv0 := haE 0
      simp only [zero_mul, add_zero, hcontra] at hv0
      rw [← hv0] at h00
      simp only [pow_zero, mul_one, zero_sub, norm_neg, norm_zero, zero_pow (by omega : 0 + 1 ≠ 0),
        mul_zero] at h00
      have : αE = 0 := norm_le_zero_iff.mp h00
      exact hαE this
    -- At t = 0, A(z₀ + t v) = A(z₀) + O(‖t‖)
    have hA_est : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
        ‖evalMA (splitA c) (fun i => z₀ i + t * v i) - evalMA (splitA c) z₀‖ ≤ MA * ‖t‖ := by
      refine ⟨∑ j : Fin (Fintype.card τ + 1), ‖aA j‖,
        Finset.sum_nonneg fun j _ => norm_nonneg _, fun t ht => ?_⟩
      have h0 : evalMA (splitA c) z₀ = aA ⟨0, Nat.zero_lt_succ _⟩ := by
        have hv0 := haA 0
        simp only [zero_mul, add_zero] at hv0
        rw [hv0, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
        · simp
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          simp [zero_pow hj0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [haA t, h0]
      have hsub : (∑ j : Fin (Fintype.card τ + 1), aA j * t ^ j.1) - aA ⟨0, Nat.zero_lt_succ _⟩ =
          ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, aA j * t ^ j.1 := by
        have := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin (Fintype.card τ + 1))))
          (f := fun j => aA j * t ^ j.1) (Finset.mem_univ ⟨0, Nat.zero_lt_succ _⟩)
        simp only [pow_zero, mul_one] at this; exact this.symm
      rw [hsub]
      calc
        ‖∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, aA j * t ^ j.1‖
            ≤ ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, ‖aA j * t ^ j.1‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, ‖aA j‖ * ‖t‖ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_pow]
            have hj1 : 1 ≤ j.1 := by
              have hne : j ≠ ⟨0, Nat.zero_lt_succ _⟩ := (Finset.mem_erase.mp hj).1
              have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
              omega
            exact mul_le_mul_of_nonneg_left
              (by simpa using pow_le_pow_of_le_one (norm_nonneg t) ht hj1) (norm_nonneg _)
        _ ≤ ∑ j : Fin (Fintype.card τ + 1), ‖aA j‖ * ‖t‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun j _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ j : Fin (Fintype.card τ + 1), ‖aA j‖) * ‖t‖ := (Finset.sum_mul _ _ _).symm
    obtain ⟨MA, hMA, hA_lip⟩ := hA_est
    -- Choose unit u so that -(A(z₀) / αE) * u^{-kE} = ‖A(z₀) / αE‖ * I
    have hc_ne : -(evalMA (splitA c) z₀ / αE) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hA0 hαE)
    obtain ⟨u, hu_norm, hu_eq⟩ :=
      exists_unit_mul_pow_eq_norm_I hc_ne (k := -(kE : ℤ)) (by omega)
    -- Pick ρ > 0 small enough that:
    -- (1) z(ρ u) ∈ H^τ, (2) ρ ≤ 1, (3) ME * ρ ≤ ‖αE‖ / 4, (4) MA * ρ ≤ ‖A(z₀)‖ / 4
    have hδ_open : ∃ r0 : ℝ, 0 < r0 ∧ ∀ t : ℂ, ‖t‖ ≤ r0 → ∀ i : τ, 0 < (z₀ i + t * v i).im := by
      by_cases hτ : IsEmpty τ
      · exact ⟨1, zero_lt_one, fun _ _ i => isEmptyElim i⟩
      · rw [not_isEmpty_iff] at hτ
        obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image (Finset.univ : Finset τ)
          (fun i => (z₀ i).im) Finset.univ_nonempty
        obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset τ)
          (fun i => ‖v i‖) Finset.univ_nonempty
        have him_pos : 0 < (z₀ i_min).im := hz₀ i_min
        refine ⟨(z₀ i_min).im / (2 * (‖v i_max‖ + 1)), by positivity, fun t ht i => ?_⟩
        have htv : |(t * v i).im| ≤ ‖t‖ * ‖v i‖ := by
          calc
            |(t * v i).im| ≤ ‖t * v i‖ := Complex.abs_im_le_norm _
            _ = ‖t‖ * ‖v i‖ := norm_mul _ _
        have hlt : ‖t‖ * ‖v i‖ < (z₀ i).im := by
          have h1 : ‖v i‖ ≤ ‖v i_max‖ := hi_max i (Finset.mem_univ _)
          have h2 : (z₀ i_min).im ≤ (z₀ i).im := hi_min i (Finset.mem_univ _)
          have h3 : ‖t‖ * ‖v i‖ ≤ ((z₀ i_min).im / (2 * (‖v i_max‖ + 1))) * ‖v i_max‖ :=
            mul_le_mul ht h1 (norm_nonneg _) (by positivity)
          have h4 : ((z₀ i_min).im / (2 * (‖v i_max‖ + 1))) * ‖v i_max‖ < (z₀ i_min).im := by
            have hv_nn : 0 ≤ ‖v i_max‖ := norm_nonneg _
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          linarith
        rw [Complex.add_im]
        linarith [(abs_le.mp htv).1]
    obtain ⟨r0, hr0, hopen⟩ := hδ_open
    let ρ : ℝ := min (min r0 1) (min (‖αE‖ / (4 * (ME + 1))) (‖evalMA (splitA c) z₀‖ / (4 * (MA + 1))))
    have hρ_pos : 0 < ρ := by
      have h1 : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
      have h2 : 0 < ‖evalMA (splitA c) z₀‖ := norm_pos_iff.mpr hA0
      dsimp [ρ]; positivity
    have hρ_le_r0 : ρ ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_le_1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hρ_E : ME * ρ ≤ ‖αE‖ / 4 := by
      have h : ρ ≤ ‖αE‖ / (4 * (ME + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : ME ≤ ME + 1 := by linarith
      calc
        ME * ρ ≤ (ME + 1) * (‖αE‖ / (4 * (ME + 1))) := mul_le_mul h1 h hρ_pos.le (by positivity)
        _ = ‖αE‖ / 4 := by field_simp
    have hρ_A : MA * ρ ≤ ‖evalMA (splitA c) z₀‖ / 4 := by
      have h : ρ ≤ ‖evalMA (splitA c) z₀‖ / (4 * (MA + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : MA ≤ MA + 1 := by linarith
      calc
        MA * ρ ≤ (MA + 1) * (‖evalMA (splitA c) z₀‖ / (4 * (MA + 1))) :=
          mul_le_mul h1 h hρ_pos.le (by positivity)
        _ = ‖evalMA (splitA c) z₀‖ / 4 := by field_simp
    let t : ℂ := (ρ : ℂ) * u
    have ht_norm : ‖t‖ = ρ := by
      simp [t, hu_norm, abs_of_pos hρ_pos]
    let zt : τ → ℂ := fun i => z₀ i + t * v i
    have hzt_im : ∀ i, 0 < (zt i).im := hopen t (by rw [ht_norm]; exact hρ_le_r0)
    -- Bound E(zt) and A(zt) around αE * t^{kE} and A(z₀)
    have hEt_est : ‖evalMA (contractPair c) zt - αE * t ^ kE‖ ≤ (‖αE‖ / 4) * ρ ^ kE := by
      rw [haE t]
      have h := hE_est t (by rw [ht_norm]; exact hρ_le_1)
      rw [ht_norm, pow_succ'] at h
      calc
        ‖(∑ j, aE j * t ^ j.1) - αE * t ^ kE‖ ≤ ME * (ρ * ρ ^ kE) := h
        _ = (ME * ρ) * ρ ^ kE := by ring
        _ ≤ (‖αE‖ / 4) * ρ ^ kE := mul_le_mul_of_nonneg_right hρ_E (by positivity)
    have hEt_norm_lo : (3 / 4) * ‖αE‖ * ρ ^ kE ≤ ‖evalMA (contractPair c) zt‖ := by
      have htri : ‖αE * t ^ kE‖ - ‖evalMA (contractPair c) zt‖ ≤
          ‖αE * t ^ kE - evalMA (contractPair c) zt‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, norm_mul, norm_pow, ht_norm] at htri
      linarith
    have hEt_ne : evalMA (contractPair c) zt ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hEt_norm_lo
      have : 0 < (3 / 4 : ℝ) * ‖αE‖ * ρ ^ kE := mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hαE))
        (pow_pos hρ_pos kE)
      linarith
    have hAt_est : ‖evalMA (splitA c) zt - evalMA (splitA c) z₀‖ ≤ ‖evalMA (splitA c) z₀‖ / 4 := by
      have h := hA_lip t (by rw [ht_norm]; exact hρ_le_1)
      rw [ht_norm] at h; linarith
    -- Define w = -A(zt) / E(zt) and show w.im > 0!
    let w : ℂ := -evalMA (splitA c) zt / evalMA (contractPair c) zt
    let w₀ : ℂ := -(evalMA (splitA c) z₀ / αE) * (t ^ kE)⁻¹
    have hw₀_val : w₀ = ((‖evalMA (splitA c) z₀‖ / ‖αE‖ / ρ ^ kE : ℝ) : ℂ) * Complex.I := by
      have hu_inv : (u ^ kE)⁻¹ = u ^ (-(kE : ℤ)) := by rw [_root_.zpow_neg, zpow_natCast]
      have ht_pow : (t ^ kE)⁻¹ = ((ρ ^ kE : ℝ)⁻¹ : ℂ) * u ^ (-(kE : ℤ)) := by
        simp only [t, mul_pow, mul_inv, ← hu_inv]
        push_cast; rfl
      dsimp [w₀]
      rw [ht_pow, show -(evalMA (splitA c) z₀ / αE) * (((ρ ^ kE : ℝ)⁻¹ : ℂ) * u ^ (-(kE : ℤ))) =
          ((ρ ^ kE : ℝ)⁻¹ : ℂ) * (-(evalMA (splitA c) z₀ / αE) * u ^ (-(kE : ℤ))) by ring,
        hu_eq]
      simp only [norm_neg, norm_div]
      push_cast; ring
    have hw_diff : ‖w - w₀‖ ≤ (2 / 3) * (‖evalMA (splitA c) z₀‖ / (‖αE‖ * ρ ^ kE)) := by
      -- w - w₀ = (A(z₀) * (E(zt) - αE t^kE) - (A(zt) - A(z₀)) * αE t^kE) / (E(zt) * αE t^kE)
      have hαt_ne : αE * t ^ kE ≠ 0 := mul_ne_zero hαE (pow_ne_zero kE (by
        intro h; have := congrArg norm h; rw [ht_norm, norm_zero] at this; linarith))
      have hdiff_eq : w - w₀ =
          (evalMA (splitA c) z₀ * (evalMA (contractPair c) zt - αE * t ^ kE) -
           (evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αE * t ^ kE)) /
          (evalMA (contractPair c) zt * (αE * t ^ kE)) := by
        dsimp [w, w₀]
        have ht_ne : t ^ kE ≠ 0 := pow_ne_zero kE (by
          intro h; have := congrArg norm h; rw [ht_norm, norm_zero] at this; linarith)
        field_simp [hEt_ne, hαE, ht_ne]
        ring
      rw [hdiff_eq, norm_div]
      have hnum : ‖evalMA (splitA c) z₀ * (evalMA (contractPair c) zt - αE * t ^ kE) -
           (evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αE * t ^ kE)‖ ≤
          (1 / 2) * ‖evalMA (splitA c) z₀‖ * ‖αE‖ * ρ ^ kE := by
        calc
          _ ≤ ‖evalMA (splitA c) z₀ * (evalMA (contractPair c) zt - αE * t ^ kE)‖ +
              ‖(evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αE * t ^ kE)‖ := norm_sub_le _ _
          _ = ‖evalMA (splitA c) z₀‖ * ‖evalMA (contractPair c) zt - αE * t ^ kE‖ +
              ‖evalMA (splitA c) zt - evalMA (splitA c) z₀‖ * (‖αE‖ * ρ ^ kE) := by
              rw [norm_mul, norm_mul, norm_mul, norm_pow, ht_norm]
          _ ≤ ‖evalMA (splitA c) z₀‖ * ((‖αE‖ / 4) * ρ ^ kE) +
              (‖evalMA (splitA c) z₀‖ / 4) * (‖αE‖ * ρ ^ kE) := by
              gcongr
          _ = (1 / 2) * ‖evalMA (splitA c) z₀‖ * ‖αE‖ * ρ ^ kE := by ring
      have hden : (3 / 4) * (‖αE‖ * ρ ^ kE) ^ 2 ≤
          ‖evalMA (contractPair c) zt * (αE * t ^ kE)‖ := by
        rw [norm_mul, norm_mul, norm_pow, ht_norm]
        have h := mul_le_mul_of_nonneg_right hEt_norm_lo (show 0 ≤ ‖αE‖ * ρ ^ kE by positivity)
        linarith
      have hden_pos : 0 < (3 / 4) * (‖αE‖ * ρ ^ kE) ^ 2 := by
        have : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
        positivity
      calc
        _ ≤ ((1 / 2) * ‖evalMA (splitA c) z₀‖ * ‖αE‖ * ρ ^ kE) /
            ((3 / 4) * (‖αE‖ * ρ ^ kE) ^ 2) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (2 / 3) * (‖evalMA (splitA c) z₀‖ / (‖αE‖ * ρ ^ kE)) := by
          have h1 : ‖αE‖ ≠ 0 := (norm_pos_iff.mpr hαE).ne'
          have h2 : ρ ^ kE ≠ 0 := (pow_pos hρ_pos kE).ne'
          field_simp; ring
    have hw_im : 0 < w.im := by
      have hw₀_im : w₀.im = ‖evalMA (splitA c) z₀‖ / (‖αE‖ * ρ ^ kE) := by
        rw [hw₀_val, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
          Complex.ofReal_re, div_div]
      have hdiff_im : |(w - w₀).im| ≤ ‖w - w₀‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im, hw₀_im] at hdiff_im
      have hpos : 0 < ‖evalMA (splitA c) z₀‖ / (‖αE‖ * ρ ^ kE) := by
        have h1 : 0 < ‖evalMA (splitA c) z₀‖ := norm_pos_iff.mpr hA0
        have h2 : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
        positivity
      linarith [(abs_le.mp hdiff_im).1, hw_diff]
    have hzero : evalMA (splitD c) zt * w ^ 2 + evalMA (contractPair c) zt * w +
        evalMA (splitA c) zt = 0 := by
      rw [hD_zero zt, zero_mul, zero_add]
      dsimp [w]
      rw [mul_div_cancel₀ _ hEt_ne]
      ring
    exact hq_ne zt hzt_im w hw_im hzero
  · -- Case 2: D is NOT identically zero!
    -- Step 2a: Find a point z₁ where BOTH E(z₁) ≠ 0 and D(z₁) ≠ 0.
    push Not at hD_zero
    obtain ⟨z₁_D, hD1⟩ := hD_zero
    have hexists_both : ∃ z₁ : τ → ℂ, evalMA (contractPair c) z₁ ≠ 0 ∧ evalMA (splitD c) z₁ ≠ 0 := by
      -- Along the line z(s) = z₁_E + s * (z₁_D - z₁_E), E(z(s)) is nonzero at s=0 and D(z(s)) is nonzero at s=1.
      -- Two nonzero univariate polynomials of degree ≤ d have at most 2d roots combined!
      set wv : τ → ℂ := fun i => z₁_D i - z₁_E i
      obtain ⟨pE, hpE⟩ := evalMA_line_poly (contractPair c) z₁_E wv
      obtain ⟨pD, hpD⟩ := evalMA_line_poly (splitD c) z₁_E wv
      -- Evaluate at s = 0, 1, ..., 2*(|τ|+1): by pigeonhole a nonzero polynomial of degree ≤ d
      -- vanishes at ≤ d points, so at least one s ∈ {0, ..., 2*d + 2} makes both nonzero!
      -- Use Polynomial.roots cardinality!
      let qE : Polynomial ℂ := ∑ j : Fin (Fintype.card τ + 1), Polynomial.C (pE j) * Polynomial.X ^ j.1
      let qD : Polynomial ℂ := ∑ j : Fin (Fintype.card τ + 1), Polynomial.C (pD j) * Polynomial.X ^ j.1
      have hqE_eval : ∀ s : ℂ, qE.eval s = evalMA (contractPair c) (fun i => z₁_E i + s * wv i) := by
        intro s; rw [hpE s]; dsimp [qE]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have hqD_eval : ∀ s : ℂ, qD.eval s = evalMA (splitD c) (fun i => z₁_E i + s * wv i) := by
        intro s; rw [hpD s]; dsimp [qD]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have hqE_ne : qE ≠ 0 := by
        intro h; have h0 := hqE_eval 0; rw [h] at h0; simp at h0; exact hE1 h0.symm
      have hqD_ne : qD ≠ 0 := by
        intro h; have h1 := hqD_eval 1; rw [h] at h1
        simp [wv] at h1; exact hD1 h1.symm
      have hprod_ne : qE * qD ≠ 0 := mul_ne_zero hqE_ne hqD_ne
      -- A nonzero polynomial over ℂ has finitely many roots, whereas ℕ → ℂ is infinite!
      have hnot_all : ¬∀ n : ℕ, (qE * qD).eval (n : ℂ) = 0 := by
        intro hall
        let S : Finset ℂ := (Finset.range ((qE * qD).natDegree + 1)).image (fun n : ℕ => (n : ℂ))
        have hS_card : S.card = (qE * qD).natDegree + 1 := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        have hsub : S ⊆ (qE * qD).roots.toFinset := by
          intro x hx
          simp only [S, Finset.mem_image, Finset.mem_range] at hx
          rcases hx with ⟨n, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne]
          exact hall n
        have hle : S.card ≤ (qE * qD).natDegree :=
          (Finset.card_le_card hsub).trans
            ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
        omega
      push Not at hnot_all
      obtain ⟨n, hn⟩ := hnot_all
      rw [Polynomial.eval_mul, hqE_eval, hqD_eval] at hn
      exact ⟨fun i => z₁_E i + (n : ℂ) * wv i, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩
    obtain ⟨z₁, hE1', hD1'⟩ := hexists_both
    -- Step 2b: Expand D(z₀ + t v) and E(z₀ + t v) along v = z₁ - z₀!
    set v : τ → ℂ := fun i => z₁ i - z₀ i
    obtain ⟨aE, haE⟩ := evalMA_line_poly (contractPair c) z₀ v
    obtain ⟨aD, haD⟩ := evalMA_line_poly (splitD c) z₀ v
    obtain ⟨aA, haA⟩ := evalMA_line_poly (splitA c) z₀ v
    obtain ⟨kE, αE, ME, _, hαE, hME, hE_est⟩ :=
      poly_leading_term_near_zero aE (evalMA_line_nonzero hE1' haE)
    obtain ⟨kD, αD, MD, _, hαD, hMD, hD_est⟩ :=
      poly_leading_term_near_zero aD (evalMA_line_nonzero hD1' haD)
    have hkE_pos : 1 ≤ kE := by
      by_contra h0
      have hk0 : kE = 0 := by omega
      subst hk0
      have h00 := hE_est 0 (by simp)
      have hv0 := haE 0; simp only [zero_mul, add_zero, hcontra] at hv0
      rw [← hv0, pow_zero, mul_one, zero_sub, norm_neg, norm_zero, zero_pow (by norm_num),
        mul_zero] at h00
      exact hαE (norm_le_zero_iff.mp h00)
    -- Openness radius r0 around z₀ in H^τ
    have hδ_open : ∃ r0 : ℝ, 0 < r0 ∧ ∀ t : ℂ, ‖t‖ ≤ r0 → ∀ i : τ, 0 < (z₀ i + t * v i).im := by
      by_cases hτ : IsEmpty τ
      · exact ⟨1, zero_lt_one, fun _ _ i => isEmptyElim i⟩
      · rw [not_isEmpty_iff] at hτ
        obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image (Finset.univ : Finset τ)
          (fun i => (z₀ i).im) Finset.univ_nonempty
        obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset τ)
          (fun i => ‖v i‖) Finset.univ_nonempty
        have him_pos : 0 < (z₀ i_min).im := hz₀ i_min
        refine ⟨(z₀ i_min).im / (2 * (‖v i_max‖ + 1)), by positivity, fun t ht i => ?_⟩
        have htv : |(t * v i).im| ≤ ‖t‖ * ‖v i‖ :=
          (Complex.abs_im_le_norm _).trans (le_of_eq (norm_mul _ _))
        have hlt : ‖t‖ * ‖v i‖ < (z₀ i).im := by
          have h1 : ‖v i‖ ≤ ‖v i_max‖ := hi_max i (Finset.mem_univ _)
          have h2 : (z₀ i_min).im ≤ (z₀ i).im := hi_min i (Finset.mem_univ _)
          have h3 : ‖t‖ * ‖v i‖ ≤ ((z₀ i_min).im / (2 * (‖v i_max‖ + 1))) * ‖v i_max‖ :=
            mul_le_mul ht h1 (norm_nonneg _) (by positivity)
          have h4 : ((z₀ i_min).im / (2 * (‖v i_max‖ + 1))) * ‖v i_max‖ < (z₀ i_min).im := by
            have hv_nn : 0 ≤ ‖v i_max‖ := norm_nonneg _
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          linarith
        rw [Complex.add_im]; linarith [(abs_le.mp htv).1]
    obtain ⟨r0, hr0, hopen⟩ := hδ_open
    -- Key fact: For any z ∈ H^τ with D(z) ≠ 0, the quadratic D(z) w^2 + E(z) w + A(z) has
    -- roots r₁, r₂ with r₁.im ≤ 0 and r₂.im ≤ 0, so (r₁ + r₂).im = (-E(z)/D(z)).im ≤ 0!
    have hsum_roots_im_le : ∀ z : τ → ℂ, (∀ i, 0 < (z i).im) → evalMA (splitD c) z ≠ 0 →
        (-(evalMA (contractPair c) z / evalMA (splitD c) z)).im ≤ 0 := by
      intro z hz hDz
      -- Factor D w^2 + E w + A = D (w - r₁)(w - r₂) using polar square root of discriminant
      let b := evalMA (contractPair c) z / evalMA (splitD c) z
      let d := evalMA (splitA c) z / evalMA (splitD c) z
      let disc := b ^ 2 - 4 * d
      let s : ℂ := (Real.sqrt ‖disc‖ : ℂ) * Complex.exp ((Complex.arg disc / 2 : ℝ) * Complex.I)
      have hs2 : s ^ 2 = disc := by
        dsimp [s]
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg disc),
          ← Complex.exp_natCast_mul]
        have harg : (2 : ℕ) * (((Complex.arg disc / 2 : ℝ) : ℂ) * Complex.I) =
            (Complex.arg disc : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        exact Complex.norm_mul_exp_arg_mul_I disc
      let r₁ : ℂ := (-b + s) / 2
      let r₂ : ℂ := (-b - s) / 2
      have hroot : ∀ r : ℂ, r = r₁ ∨ r = r₂ →
          evalMA (splitD c) z * r ^ 2 + evalMA (contractPair c) z * r + evalMA (splitA c) z = 0 := by
        intro r hr
        have hquad : r ^ 2 + b * r + d = 0 := by
          rcases hr with rfl | rfl <;> dsimp [r₁, r₂]
          · linear_combination (1 / 4 : ℂ) * hs2
          · linear_combination (1 / 4 : ℂ) * hs2
        have hmul : evalMA (splitD c) z * (r ^ 2 + b * r + d) =
            evalMA (splitD c) z * r ^ 2 + evalMA (contractPair c) z * r + evalMA (splitA c) z := by
          dsimp [b, d]; field_simp [hDz]
        rw [← hmul, hquad, mul_zero]
      have hr1_im : r₁.im ≤ 0 := by
        by_contra h; push Not at h
        exact hq_ne z hz r₁ h (hroot r₁ (Or.inl rfl))
      have hr2_im : r₂.im ≤ 0 := by
        by_contra h; push Not at h
        exact hq_ne z hz r₂ h (hroot r₂ (Or.inr rfl))
      have hsum : r₁ + r₂ = -b := by dsimp [r₁, r₂]; ring
      have : (-b).im = r₁.im + r₂.im := by rw [← hsum, Complex.add_im]
      change (-b).im ≤ 0
      linarith
    -- Now split on kE ≠ kD vs kE = kD!
    by_cases hkeq : kE ≠ kD
    · -- Subcase 2.1: kE ≠ kD! Then -(E(zt) / D(zt)) = -(αE / αD) * t^{kE - kD} * (1 + O(ρ))
      -- has nonzero integer exponent kE - kD ≠ 0, so we can make its imaginary part > 0!
      have hc_ne : -(αE / αD) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hαE hαD)
      let m : ℤ := (kE : ℤ) - (kD : ℤ)
      have hm_ne : m ≠ 0 := by dsimp [m]; omega
      obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_mul_pow_eq_norm_I hc_ne hm_ne
      let ρ : ℝ := min (min r0 1) (min (‖αE‖ / (4 * (ME + 1))) (‖αD‖ / (4 * (MD + 1))))
      have hρ_pos : 0 < ρ := by
        have h1 : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
        have h2 : 0 < ‖αD‖ := norm_pos_iff.mpr hαD
        dsimp [ρ]; positivity
      have hρ_le_r0 : ρ ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
      have hρ_le_1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hρ_E : ME * ρ ≤ ‖αE‖ / 4 := by
        have h : ρ ≤ ‖αE‖ / (4 * (ME + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        calc
          ME * ρ ≤ (ME + 1) * (‖αE‖ / (4 * (ME + 1))) :=
            mul_le_mul (by linarith) h hρ_pos.le (by positivity)
          _ = ‖αE‖ / 4 := by field_simp
      have hρ_D : MD * ρ ≤ ‖αD‖ / 4 := by
        have h : ρ ≤ ‖αD‖ / (4 * (MD + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        calc
          MD * ρ ≤ (MD + 1) * (‖αD‖ / (4 * (MD + 1))) :=
            mul_le_mul (by linarith) h hρ_pos.le (by positivity)
          _ = ‖αD‖ / 4 := by field_simp
      let t : ℂ := (ρ : ℂ) * u
      have ht_norm : ‖t‖ = ρ := by simp [t, hu_norm, abs_of_pos hρ_pos]
      have ht_ne : t ≠ 0 := by
        intro h; have := congrArg norm h; rw [ht_norm, norm_zero] at this; linarith
      let zt : τ → ℂ := fun i => z₀ i + t * v i
      have hzt_im : ∀ i, 0 < (zt i).im := hopen t (by rw [ht_norm]; exact hρ_le_r0)
      have hEt_est : ‖evalMA (contractPair c) zt - αE * t ^ kE‖ ≤ (‖αE‖ / 4) * ρ ^ kE := by
        rw [haE t]; have h := hE_est t (by rw [ht_norm]; exact hρ_le_1)
        rw [ht_norm, pow_succ'] at h
        calc
          _ ≤ (ME * ρ) * ρ ^ kE := by linarith
          _ ≤ (‖αE‖ / 4) * ρ ^ kE := mul_le_mul_of_nonneg_right hρ_E (by positivity)
      have hDt_est : ‖evalMA (splitD c) zt - αD * t ^ kD‖ ≤ (‖αD‖ / 4) * ρ ^ kD := by
        rw [haD t]; have h := hD_est t (by rw [ht_norm]; exact hρ_le_1)
        rw [ht_norm, pow_succ'] at h
        calc
          _ ≤ (MD * ρ) * ρ ^ kD := by linarith
          _ ≤ (‖αD‖ / 4) * ρ ^ kD := mul_le_mul_of_nonneg_right hρ_D (by positivity)
      have hDt_lo : (3 / 4) * ‖αD‖ * ρ ^ kD ≤ ‖evalMA (splitD c) zt‖ := by
        have htri : ‖αD * t ^ kD‖ - ‖evalMA (splitD c) zt‖ ≤
            ‖αD * t ^ kD - evalMA (splitD c) zt‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev, norm_mul, norm_pow, ht_norm] at htri; linarith
      have hDt_ne : evalMA (splitD c) zt ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hDt_lo
        have : 0 < (3 / 4 : ℝ) * ‖αD‖ * ρ ^ kD :=
          mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hαD)) (pow_pos hρ_pos kD)
        linarith
      let q := -(evalMA (contractPair c) zt / evalMA (splitD c) zt)
      let q₀ := -(αE / αD) * t ^ m
      have htm_eq : t ^ m = ((ρ ^ kE / ρ ^ kD : ℝ) : ℂ) * u ^ m := by
        dsimp [m, t]
        rw [mul_zpow, zpow_sub₀ (by exact_mod_cast hρ_pos.ne'), zpow_natCast, zpow_natCast]
        push_cast; rfl
      have hq₀_val : q₀ = ((‖αE‖ * ρ ^ kE / (‖αD‖ * ρ ^ kD) : ℝ) : ℂ) * Complex.I := by
        dsimp [q₀]
        rw [htm_eq, show -(αE / αD) * (((ρ ^ kE / ρ ^ kD : ℝ) : ℂ) * u ^ m) =
            ((ρ ^ kE / ρ ^ kD : ℝ) : ℂ) * (-(αE / αD) * u ^ m) by ring, hu_eq]
        simp only [norm_neg, norm_div]
        push_cast; ring
      have hq_diff : ‖q - q₀‖ ≤ (2 / 3) * (‖αE‖ * ρ ^ kE / (‖αD‖ * ρ ^ kD)) := by
        have htm_div : t ^ m = t ^ kE / t ^ kD := by
          dsimp [m]; rw [zpow_sub₀ ht_ne, zpow_natCast, zpow_natCast]
        have hdiff_eq : q - q₀ =
            (αE * t ^ kE * (evalMA (splitD c) zt - αD * t ^ kD) -
             (evalMA (contractPair c) zt - αE * t ^ kE) * (αD * t ^ kD)) /
            (evalMA (splitD c) zt * (αD * t ^ kD)) := by
          dsimp [q, q₀]; rw [htm_div]
          have htkD : t ^ kD ≠ 0 := pow_ne_zero kD ht_ne
          field_simp [hDt_ne, hαD, htkD]; ring
        rw [hdiff_eq, norm_div]
        have hnum : ‖αE * t ^ kE * (evalMA (splitD c) zt - αD * t ^ kD) -
             (evalMA (contractPair c) zt - αE * t ^ kE) * (αD * t ^ kD)‖ ≤
            (1 / 2) * (‖αE‖ * ρ ^ kE) * (‖αD‖ * ρ ^ kD) := by
          calc
            _ ≤ ‖αE * t ^ kE * (evalMA (splitD c) zt - αD * t ^ kD)‖ +
                ‖(evalMA (contractPair c) zt - αE * t ^ kE) * (αD * t ^ kD)‖ := norm_sub_le _ _
            _ = (‖αE‖ * ρ ^ kE) * ‖evalMA (splitD c) zt - αD * t ^ kD‖ +
                ‖evalMA (contractPair c) zt - αE * t ^ kE‖ * (‖αD‖ * ρ ^ kD) := by
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, ht_norm]
            _ ≤ (‖αE‖ * ρ ^ kE) * ((‖αD‖ / 4) * ρ ^ kD) +
                ((‖αE‖ / 4) * ρ ^ kE) * (‖αD‖ * ρ ^ kD) := by gcongr
            _ = (1 / 2) * (‖αE‖ * ρ ^ kE) * (‖αD‖ * ρ ^ kD) := by ring
        have hden : (3 / 4) * (‖αD‖ * ρ ^ kD) ^ 2 ≤
            ‖evalMA (splitD c) zt * (αD * t ^ kD)‖ := by
          rw [norm_mul, norm_mul, norm_pow, ht_norm]
          have h := mul_le_mul_of_nonneg_right hDt_lo (show 0 ≤ ‖αD‖ * ρ ^ kD by positivity)
          linarith
        have hden_pos : 0 < (3 / 4) * (‖αD‖ * ρ ^ kD) ^ 2 := by
          have : 0 < ‖αD‖ := norm_pos_iff.mpr hαD; positivity
        calc
          _ ≤ ((1 / 2) * (‖αE‖ * ρ ^ kE) * (‖αD‖ * ρ ^ kD)) / ((3 / 4) * (‖αD‖ * ρ ^ kD) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
          _ = (2 / 3) * (‖αE‖ * ρ ^ kE / (‖αD‖ * ρ ^ kD)) := by
            have h1 : ‖αD‖ ≠ 0 := (norm_pos_iff.mpr hαD).ne'
            have h2 : ρ ^ kD ≠ 0 := (pow_pos hρ_pos kD).ne'
            field_simp; ring
      have hq_im : 0 < q.im := by
        have hq₀_im : q₀.im = ‖αE‖ * ρ ^ kE / (‖αD‖ * ρ ^ kD) := by
          rw [hq₀_val, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
            Complex.ofReal_re]
        have hdiff_im : |(q - q₀).im| ≤ ‖q - q₀‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im, hq₀_im] at hdiff_im
        have hpos : 0 < ‖αE‖ * ρ ^ kE / (‖αD‖ * ρ ^ kD) := by
          have h1 : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
          have h2 : 0 < ‖αD‖ := norm_pos_iff.mpr hαD
          positivity
        linarith [(abs_le.mp hdiff_im).1, hq_diff]
      linarith [hsum_roots_im_le zt hzt_im hDt_ne]
    · -- Subcase 2.2: kE = kD ≥ 1! Then D(z₀) = 0 and E(z₀) = 0, so A(z₀) ≠ 0!
      push Not at hkeq
      have hkD_pos : 1 ≤ kD := hkeq ▸ hkE_pos
      have hD0 : evalMA (splitD c) z₀ = 0 := by
        have h00 := hD_est 0 (by simp)
        have hv0 := haD 0; simp only [zero_mul, add_zero] at hv0
        rw [← hv0, zero_pow (by omega : kD ≠ 0), mul_zero, sub_zero, norm_zero,
          zero_pow (by omega : kD + 1 ≠ 0), mul_zero] at h00
        exact norm_le_zero_iff.mp h00
      have hA0 : evalMA (splitA c) z₀ ≠ 0 := by
        have h := hq_ne z₀ hz₀ Complex.I (by simp)
        rw [hD0, hcontra] at h; simpa using h
      -- Along zt = z₀ + t v, the quadratic D(zt) w^2 + E(zt) w + A(zt) has discriminant
      -- Δ(zt) = E(zt)^2 - 4 D(zt) A(zt) ~ -4 αD A(z₀) t^{kD}, so its two roots are
      -- w_±(t) = ± √(-A(z₀)/αD) * t^{-kD/2} * (1 + O(ρ^{1/2}))!
      -- Pick t = ρ * u where u = exp(i θ) so that (-A(z₀)/αD) * u^{-kD} = -‖A(z₀)/αD‖ (negative real!),
      -- whose square roots are ± i * √‖A(z₀)/αD‖, so ONE root has im ≈ +√(‖A(z₀)/αD‖) * ρ^{-kD/2} > 0!
      have hA_est : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
          ‖evalMA (splitA c) (fun i => z₀ i + t * v i) - evalMA (splitA c) z₀‖ ≤ MA * ‖t‖ := by
        refine ⟨∑ j : Fin (Fintype.card τ + 1), ‖aA j‖,
          Finset.sum_nonneg fun j _ => norm_nonneg _, fun t ht => ?_⟩
        have h0 : evalMA (splitA c) z₀ = aA ⟨0, Nat.zero_lt_succ _⟩ := by
          have hv0 := haA 0; simp only [zero_mul, add_zero] at hv0
          rw [hv0, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
          · simp
          · intro j _ hj; simp [zero_pow (fun h => hj (Fin.ext h))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [haA t, h0]
        have hsub : (∑ j : Fin (Fintype.card τ + 1), aA j * t ^ j.1) - aA ⟨0, Nat.zero_lt_succ _⟩ =
            ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, aA j * t ^ j.1 := by
          have := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin (Fintype.card τ + 1))))
            (f := fun j => aA j * t ^ j.1) (Finset.mem_univ ⟨0, Nat.zero_lt_succ _⟩)
          simp only [pow_zero, mul_one] at this; exact this.symm
        rw [hsub]
        calc
          _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, ‖aA j * t ^ j.1‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, Nat.zero_lt_succ _⟩, ‖aA j‖ * ‖t‖ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul, norm_pow]
              have hj1 : 1 ≤ j.1 := by
                have hne : j ≠ ⟨0, Nat.zero_lt_succ _⟩ := (Finset.mem_erase.mp hj).1
                have : j.1 ≠ 0 := fun h => hne (Fin.ext h); omega
              exact mul_le_mul_of_nonneg_left
                (by simpa using pow_le_pow_of_le_one (norm_nonneg t) ht hj1) (norm_nonneg _)
          _ ≤ ∑ j : Fin (Fintype.card τ + 1), ‖aA j‖ * ‖t‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun j _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (∑ j : Fin (Fintype.card τ + 1), ‖aA j‖) * ‖t‖ := (Finset.sum_mul _ _ _).symm
      obtain ⟨MA, hMA, hA_lip⟩ := hA_est
      -- Choose unit u such that (A(z₀) / αD) * u^{-kD} = ‖A(z₀) / αD‖ (positive real),
      -- so -(A(z₀) / αD) * u^{-kD} = -‖A(z₀) / αD‖ (negative real)!
      let c0 : ℂ := evalMA (splitA c) z₀ / αD
      have hc0_ne : c0 ≠ 0 := div_ne_zero hA0 hαD
      let θ : ℝ := Complex.arg c0
      let u : ℂ := Complex.exp (((θ / (kD : ℝ) : ℝ) : ℂ) * Complex.I)
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / (kD : ℝ))
      have hu_val : c0 * (u ^ kD)⁻¹ = (‖c0‖ : ℂ) := by
        have hkD_R : (kD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : u ^ kD = Complex.exp ((θ : ℂ) * Complex.I) := by
          dsimp [u]; rw [← Complex.exp_natCast_mul]
          congr 1
          rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ hkD_R]
        rw [hpow, ← Complex.exp_neg]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c0]
        change (‖c0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = _
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      -- Pick ρ > 0 very small
      let L0 : ℝ := ‖evalMA (splitA c) z₀‖ / ‖αD‖
      have hL0_pos : 0 < L0 := div_pos (norm_pos_iff.mpr hA0) (norm_pos_iff.mpr hαD)
      have hc0_norm : ‖c0‖ = L0 := by simp [c0, L0]
      let ρ₁ : ℝ := min r0 1
      let ρ₂ : ℝ := min (‖αD‖ / (16 * (MD + 1))) (‖evalMA (splitA c) z₀‖ / (16 * (MA + 1)))
      let ρ₃ : ℝ := min (‖αE‖ / (16 * (ME + 1))) (L0 / (64 * ((‖αE‖ / ‖αD‖) ^ 2 + 1)))
      let ρ : ℝ := min ρ₁ (min ρ₂ ρ₃)
      have hρ_pos : 0 < ρ := by
        have h1 : 0 < ‖αD‖ := norm_pos_iff.mpr hαD
        have h2 : 0 < ‖evalMA (splitA c) z₀‖ := norm_pos_iff.mpr hA0
        have h3 : 0 < ‖αE‖ := norm_pos_iff.mpr hαE
        have hρ1 : 0 < ρ₁ := lt_min hr0 zero_lt_one
        have hρ2 : 0 < ρ₂ := lt_min (by positivity) (by positivity)
        have hρ3 : 0 < ρ₃ := lt_min (by positivity) (by positivity)
        exact lt_min hρ1 (lt_min hρ2 hρ3)
      have hρ_le_r0 : ρ ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
      have hρ_le_1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hρ_D : MD * ρ ≤ ‖αD‖ / 16 := by
        have h : ρ ≤ ‖αD‖ / (16 * (MD + 1)) :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        calc
          MD * ρ ≤ (MD + 1) * (‖αD‖ / (16 * (MD + 1))) :=
            mul_le_mul (by linarith) h hρ_pos.le (by positivity)
          _ = ‖αD‖ / 16 := by field_simp
      have hρ_A : MA * ρ ≤ ‖evalMA (splitA c) z₀‖ / 16 := by
        have h : ρ ≤ ‖evalMA (splitA c) z₀‖ / (16 * (MA + 1)) :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        calc
          MA * ρ ≤ (MA + 1) * (‖evalMA (splitA c) z₀‖ / (16 * (MA + 1))) :=
            mul_le_mul (by linarith) h hρ_pos.le (by positivity)
          _ = ‖evalMA (splitA c) z₀‖ / 16 := by field_simp
      have hρ_E : ME * ρ ≤ ‖αE‖ / 16 := by
        have h : ρ ≤ ‖αE‖ / (16 * (ME + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        calc
          ME * ρ ≤ (ME + 1) * (‖αE‖ / (16 * (ME + 1))) :=
            mul_le_mul (by linarith) h hρ_pos.le (by positivity)
          _ = ‖αE‖ / 16 := by field_simp
      have hρ_ratio : ρ * (‖αE‖ / ‖αD‖) ^ 2 ≤ L0 / 64 := by
        have h : ρ ≤ L0 / (64 * ((‖αE‖ / ‖αD‖) ^ 2 + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        calc
          ρ * (‖αE‖ / ‖αD‖) ^ 2 ≤ (L0 / (64 * ((‖αE‖ / ‖αD‖) ^ 2 + 1))) *
              ((‖αE‖ / ‖αD‖) ^ 2 + 1) :=
            mul_le_mul h (by linarith) (by positivity) (by positivity)
          _ = L0 / 64 := by field_simp
      let t : ℂ := (ρ : ℂ) * u
      have ht_norm : ‖t‖ = ρ := by simp [t, hu_norm, abs_of_pos hρ_pos]
      have ht_ne : t ≠ 0 := by
        intro h; have := congrArg norm h; rw [ht_norm, norm_zero] at this; linarith
      let zt : τ → ℂ := fun i => z₀ i + t * v i
      have hzt_im : ∀ i, 0 < (zt i).im := hopen t (by rw [ht_norm]; exact hρ_le_r0)
      have hDt_est : ‖evalMA (splitD c) zt - αD * t ^ kD‖ ≤ (‖αD‖ / 16) * ρ ^ kD := by
        rw [haD t]; have h := hD_est t (by rw [ht_norm]; exact hρ_le_1)
        rw [ht_norm, pow_succ'] at h
        calc
          _ ≤ (MD * ρ) * ρ ^ kD := by linarith
          _ ≤ (‖αD‖ / 16) * ρ ^ kD := mul_le_mul_of_nonneg_right hρ_D (by positivity)
      have hDt_lo : (15 / 16) * ‖αD‖ * ρ ^ kD ≤ ‖evalMA (splitD c) zt‖ := by
        have htri : ‖αD * t ^ kD‖ - ‖evalMA (splitD c) zt‖ ≤
            ‖αD * t ^ kD - evalMA (splitD c) zt‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev, norm_mul, norm_pow, ht_norm] at htri; linarith
      have hDt_ne : evalMA (splitD c) zt ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hDt_lo
        have : 0 < (15 / 16 : ℝ) * ‖αD‖ * ρ ^ kD :=
          mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hαD)) (pow_pos hρ_pos kD)
        linarith
      have hEt_est : ‖evalMA (contractPair c) zt - αE * t ^ kD‖ ≤ (‖αE‖ / 16) * ρ ^ kD := by
        rw [haE t]; have h := hE_est t (by rw [ht_norm]; exact hρ_le_1)
        rw [ht_norm, pow_succ', hkeq] at h
        calc
          _ ≤ (ME * ρ) * ρ ^ kD := by linarith
          _ ≤ (‖αE‖ / 16) * ρ ^ kD := mul_le_mul_of_nonneg_right hρ_E (by positivity)
      have hEt_hi : ‖evalMA (contractPair c) zt‖ ≤ (17 / 16) * ‖αE‖ * ρ ^ kD := by
        have htri : ‖evalMA (contractPair c) zt‖ - ‖αE * t ^ kD‖ ≤
            ‖evalMA (contractPair c) zt - αE * t ^ kD‖ := norm_sub_norm_le _ _
        rw [norm_mul, norm_pow, ht_norm] at htri; linarith
      have hAt_est : ‖evalMA (splitA c) zt - evalMA (splitA c) z₀‖ ≤ ‖evalMA (splitA c) z₀‖ / 16 := by
        have h := hA_lip t (by rw [ht_norm]; exact hρ_le_1)
        rw [ht_norm] at h; linarith
      -- Compute b = E(zt)/D(zt), d = A(zt)/D(zt), and discriminant Δ = b^2 - 4 d
      let b : ℂ := evalMA (contractPair c) zt / evalMA (splitD c) zt
      let d : ℂ := evalMA (splitA c) zt / evalMA (splitD c) zt
      let Δ : ℂ := b ^ 2 - 4 * d
      have hb_norm : ‖b‖ ≤ 2 * (‖αE‖ / ‖αD‖) := by
        dsimp [b]; rw [norm_div]
        have hpos : 0 < (15 / 16) * ‖αD‖ * ρ ^ kD :=
          mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hαD)) (pow_pos hρ_pos kD)
        calc
          ‖evalMA (contractPair c) zt‖ / ‖evalMA (splitD c) zt‖
              ≤ ((17 / 16) * ‖αE‖ * ρ ^ kD) / ((15 / 16) * ‖αD‖ * ρ ^ kD) :=
                div_le_div₀ (by positivity) hEt_hi hpos hDt_lo
          _ = (17 / 15) * (‖αE‖ / ‖αD‖) := by
                have h2 : ρ ^ kD ≠ 0 := (pow_pos hρ_pos kD).ne'; field_simp
          _ ≤ 2 * (‖αE‖ / ‖αD‖) := by
                have : 0 ≤ ‖αE‖ / ‖αD‖ := by positivity
                linarith
      -- Show d is close to L0 / ρ^{kD} (positive real!)
      have hd_diff : ‖d - ((L0 / ρ ^ kD : ℝ) : ℂ)‖ ≤ (1 / 4) * (L0 / ρ ^ kD) := by
        have hd0 : ((L0 / ρ ^ kD : ℝ) : ℂ) = evalMA (splitA c) z₀ / (αD * t ^ kD) := by
          have h1 : evalMA (splitA c) z₀ / (αD * t ^ kD) = c0 * (t ^ kD)⁻¹ := by
            dsimp [c0]; ring
          rw [h1]
          have htkD : (t ^ kD)⁻¹ = ((ρ ^ kD : ℝ)⁻¹ : ℂ) * (u ^ kD)⁻¹ := by
            simp only [t, mul_pow, mul_inv]; push_cast; rfl
          rw [htkD, show c0 * (((ρ ^ kD : ℝ)⁻¹ : ℂ) * (u ^ kD)⁻¹) =
              ((ρ ^ kD : ℝ)⁻¹ : ℂ) * (c0 * (u ^ kD)⁻¹) by ring, hu_val, hc0_norm]
          push_cast; ring
        rw [hd0]
        have hdiff_eq : d - evalMA (splitA c) z₀ / (αD * t ^ kD) =
            ((evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αD * t ^ kD) -
             evalMA (splitA c) z₀ * (evalMA (splitD c) zt - αD * t ^ kD)) /
            (evalMA (splitD c) zt * (αD * t ^ kD)) := by
          dsimp [d]
          have htkD : t ^ kD ≠ 0 := pow_ne_zero kD ht_ne
          field_simp [hDt_ne, hαD, htkD]; ring
        rw [hdiff_eq, norm_div]
        have hnum : ‖(evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αD * t ^ kD) -
             evalMA (splitA c) z₀ * (evalMA (splitD c) zt - αD * t ^ kD)‖ ≤
            (1 / 8) * ‖evalMA (splitA c) z₀‖ * ‖αD‖ * ρ ^ kD := by
          calc
            _ ≤ ‖(evalMA (splitA c) zt - evalMA (splitA c) z₀) * (αD * t ^ kD)‖ +
                ‖evalMA (splitA c) z₀ * (evalMA (splitD c) zt - αD * t ^ kD)‖ := norm_sub_le _ _
            _ = ‖evalMA (splitA c) zt - evalMA (splitA c) z₀‖ * (‖αD‖ * ρ ^ kD) +
                ‖evalMA (splitA c) z₀‖ * ‖evalMA (splitD c) zt - αD * t ^ kD‖ := by
                rw [norm_mul, norm_mul, norm_mul, norm_pow, ht_norm]
            _ ≤ (‖evalMA (splitA c) z₀‖ / 16) * (‖αD‖ * ρ ^ kD) +
                ‖evalMA (splitA c) z₀‖ * ((‖αD‖ / 16) * ρ ^ kD) := by gcongr
            _ = (1 / 8) * ‖evalMA (splitA c) z₀‖ * ‖αD‖ * ρ ^ kD := by ring
        have hden : (15 / 16) * (‖αD‖ * ρ ^ kD) ^ 2 ≤
            ‖evalMA (splitD c) zt * (αD * t ^ kD)‖ := by
          rw [norm_mul, norm_mul, norm_pow, ht_norm]
          have h := mul_le_mul_of_nonneg_right hDt_lo (show 0 ≤ ‖αD‖ * ρ ^ kD by positivity)
          linarith
        have hden_pos : 0 < (15 / 16) * (‖αD‖ * ρ ^ kD) ^ 2 := by
          have : 0 < ‖αD‖ := norm_pos_iff.mpr hαD; positivity
        calc
          _ ≤ ((1 / 8) * ‖evalMA (splitA c) z₀‖ * ‖αD‖ * ρ ^ kD) /
              ((15 / 16) * (‖αD‖ * ρ ^ kD) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
          _ = (2 / 15) * (L0 / ρ ^ kD) := by
            dsimp [L0]
            have h1 : ‖αD‖ ≠ 0 := (norm_pos_iff.mpr hαD).ne'
            have h2 : ρ ^ kD ≠ 0 := (pow_pos hρ_pos kD).ne'
            field_simp; ring
          _ ≤ (1 / 4) * (L0 / ρ ^ kD) := by
            have : 0 ≤ L0 / ρ ^ kD := by positivity
            linarith
      -- Therefore Δ.re ≤ -2 * L0 / ρ^{kD}!
      set R : ℝ := L0 / ρ ^ kD
      have hR_pos : 0 < R := div_pos hL0_pos (pow_pos hρ_pos kD)
      have hb2_le : ‖b ^ 2‖ ≤ R / 4 := by
        rw [norm_pow]
        have hρ_kD : ρ ^ kD ≤ ρ := by
          simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le_1 hkD_pos
        calc
          ‖b‖ ^ 2 ≤ (2 * (‖αE‖ / ‖αD‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
          _ = 4 * (‖αE‖ / ‖αD‖) ^ 2 := by ring
          _ ≤ (L0 / 16) / ρ := by
              rw [le_div_iff₀ hρ_pos]; linarith [hρ_ratio]
          _ ≤ (L0 / 16) / ρ ^ kD :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos hρ_pos kD) hρ_kD
          _ = R / 16 := by dsimp [R]; ring
          _ ≤ R / 4 := by linarith
      have hd_re : (3 / 4) * R ≤ d.re := by
        have h := (Complex.abs_re_le_norm (d - (R : ℂ))).trans hd_diff
        rw [Complex.sub_re, Complex.ofReal_re] at h
        linarith [(abs_le.mp h).1]
      have hΔ_re : Δ.re ≤ -(2 * R) := by
        have hb2_re : (b ^ 2).re ≤ R / 4 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hb2_le)
        have hΔr : Δ.re = (b ^ 2).re - 4 * d.re := by simp [Δ]
        linarith
      -- Polar square root s of Δ: s^2 = Δ, so s.im^2 - s.re^2 = -Δ.re ≥ 2 R, hence |s.im| ≥ √(2 R)!
      let s : ℂ := (Real.sqrt ‖Δ‖ : ℂ) * Complex.exp ((Complex.arg Δ / 2 : ℝ) * Complex.I)
      have hs_sq : s ^ 2 = Δ := by
        dsimp [s]
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg Δ),
          ← Complex.exp_natCast_mul]
        have harg : (2 : ℕ) * (((Complex.arg Δ / 2 : ℝ) : ℂ) * Complex.I) =
            (Complex.arg Δ : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        exact Complex.norm_mul_exp_arg_mul_I Δ
      have hs_im_sq : 2 * R ≤ s.im ^ 2 := by
        have hre : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by
          rw [sq, Complex.mul_re]; ring
        rw [hs_sq] at hre
        nlinarith [sq_nonneg s.re]
      have hs_im_abs : Real.sqrt (2 * R) ≤ |s.im| := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs_im_sq
      have hb_im_abs : |b.im| ≤ Real.sqrt (R / 4) := by
        have h1 : b.im ^ 2 ≤ ‖b‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm b) 2
        have h2 : ‖b‖ ^ 2 ≤ R / 4 := by simpa [norm_pow] using hb2_le
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (h1.trans h2)
      -- One of r₁ = (-b + s)/2 and r₂ = (-b - s)/2 has imaginary part ≥ (√(2R) - √(R/4))/2 > 0!
      have hroot_pos : 0 < max (((-b + s) / 2).im) (((-b - s) / 2).im) := by
        have h1 : ((-b + s) / 2).im = (-b.im + s.im) / 2 := by simp [Complex.div_ofNat_im]
        have h2 : ((-b - s) / 2).im = (-b.im - s.im) / 2 := by simp [Complex.div_ofNat_im]
        rw [h1, h2]
        have hmax : (-b.im + |s.im|) / 2 ≤ max ((-b.im + s.im) / 2) ((-b.im - s.im) / 2) := by
          rcases le_total 0 s.im with hs0 | hs0
          · rw [abs_of_nonneg hs0]; exact le_max_left _ _
          · rw [abs_of_nonpos hs0]; exact le_of_eq (by ring) |>.trans (le_max_right _ _)
        have hgap : Real.sqrt (R / 4) < Real.sqrt (2 * R) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
        linarith [(abs_le.mp hb_im_abs).2]
      have hroot_zero : ∀ r : ℂ, r = (-b + s) / 2 ∨ r = (-b - s) / 2 →
          evalMA (splitD c) zt * r ^ 2 + evalMA (contractPair c) zt * r +
            evalMA (splitA c) zt = 0 := by
        intro r hr
        have hquad : r ^ 2 + b * r + d = 0 := by
          rcases hr with rfl | rfl <;> linear_combination (1 / 4 : ℂ) * hs_sq
        have hmul : evalMA (splitD c) zt * (r ^ 2 + b * r + d) =
            evalMA (splitD c) zt * r ^ 2 + evalMA (contractPair c) zt * r +
            evalMA (splitA c) zt := by
          dsimp [b, d]; field_simp [hDt_ne]
        rw [← hmul, hquad, mul_zero]
      rcases lt_or_ge (((-b + s) / 2).im) (((-b - s) / 2).im) with hlt | hge
      · rw [max_eq_right hlt.le] at hroot_pos
        exact hq_ne zt hzt_im ((-b - s) / 2) hroot_pos (hroot_zero _ (Or.inr rfl))
      · rw [max_eq_left hge] at hroot_pos
        exact hq_ne zt hzt_im ((-b + s) / 2) hroot_pos (hroot_zero _ (Or.inl rfl))

/-! #### Gurvits Binary-Board Initial Polynomial and Inductive Extraction -/

/-- The variable type for a subset `E : Finset (Fin n × Fin n)` of active cells: two variables
    (`Bool.false` = `x_e`, `Bool.true` = `y_e`) per active cell `e ∈ E`. -/
abbrev CellVar (n : ℕ) := (Fin n × Fin n) × Bool

/-- Exact Gurvits binary-board lower bound via real-stable multiaffine contraction on active cells.
    For a square `{0, 1}`-board `B : Fin n → Fin n → ℝ` (with `B i j ∈ {0, 1}` or simply `B i j ≥ 0`
    and `p` supported on `{e | B e ≥ 1}`!) and doubly stochastic `p : Fin n → Fin n → ℝ`,
    `perm B ≥ ∏ i, ∏ j, (1 - p i j)^(1 - p i j) / (p i j)^(p i j)`. -/
theorem gurvits_binary_perm_lower_bound {n : ℕ} (B p : Fin n → Fin n → ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j)
    (hB_supp : ∀ i j, 0 < p i j → 1 ≤ B i j)
    (hp_nn : ∀ i j, 0 ≤ p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1) :
    ∏ i : Fin n, ∏ j : Fin n,
        (1 - p i j) ^ (1 - p i j) / (p i j) ^ (p i j) ≤ perm B := by
  classical
  -- Note: every cell has 0 ≤ p i j ≤ 1
  have hp_le1 : ∀ i j, p i j ≤ 1 := fun i j => by
    have h := Finset.single_le_sum (f := fun j' => p i j') (fun j' _ => hp_nn i j') (Finset.mem_univ j)
    linarith [hp_row i]
  -- Define the active cell set E = {(i, j) | 0 < p i j}
  let E : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => 0 < p e.1 e.2)
  -- For any cell e ∉ E, p e = 0, so (1 - 0)^(1-0) / 0^0 = 1!
  have hprod_E : ∏ i : Fin n, ∏ j : Fin n,
      (1 - p i j) ^ (1 - p i j) / (p i j) ^ (p i j) =
      ∏ e ∈ E, (1 - p e.1 e.2) ^ (1 - p e.1 e.2) / (p e.1 e.2) ^ (p e.1 e.2) := by
    rw [← Fintype.prod_prod_type']
    symm
    refine Finset.prod_subset (Finset.subset_univ E) fun e _ he => ?_
    have hp0 : p e.1 e.2 = 0 := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
      exact le_antisymm he (hp_nn e.1 e.2)
    simp [hp0]
  -- Define the initial multiaffine polynomial F(x, y) on σ_init = { e // e ∈ E } × Bool:
  -- F(x, y) = (∏ i, ∑_{e ∈ E_row i} x_e) * (∏ j, ∑_{e ∈ E_col j} ∏_{f ∈ E_col j \ {e}} y_f)
  -- Its coefficient on S : Finset ({ e // e ∈ E } × Bool) is the number of pairs (r, c) where:
  --   r : Fin n → Fin n picks one cell (i, r i) ∈ E in each row i,
  --   c : Fin n → Fin n picks one omitted cell (c j, j) ∈ E in each col j,
  --   such that S = {( (i, r i), false ) | i} ∪ {( (i, j), true ) | (i, j) ∈ E ∧ i ≠ c j}!
  let σ₀ := { e : Fin n × Fin n // e ∈ E } × Bool
  -- Represent the initial polynomial explicitly by its coefficients!
  let rowSet (i : Fin n) : Finset { e : Fin n × Fin n // e ∈ E } :=
    Finset.univ.filter (fun e => e.1.1 = i)
  let colSet (j : Fin n) : Finset { e : Fin n × Fin n // e ∈ E } :=
    Finset.univ.filter (fun e => e.1.2 = j)
  -- Check that every rowSet i and colSet j is nonempty (since row/col sums of p equal 1!)
  have hrow_sum_E : ∀ i : Fin n, ∑ e ∈ rowSet i, p e.1.1 e.1.2 = 1 := by
    intro i
    rw [← hp_row i]
    calc
      ∑ e ∈ rowSet i, p e.1.1 e.1.2
          = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 0 < p i j), p i j := by
            refine Finset.sum_bij (fun e _ => e.1.2)
              (fun e he => by
                simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have := (Finset.mem_filter.mp e.2).2; rwa [he] at this)
              (fun e₁ he₁ e₂ he₂ h => by
                have h1 : e₁.1.1 = i := (Finset.mem_filter.mp he₁).2
                have h2 : e₂.1.1 = i := (Finset.mem_filter.mp he₂).2
                exact Subtype.ext (Prod.ext (h1.trans h2.symm) h))
              (fun j hj => by
                have hpos : 0 < p i j := (Finset.mem_filter.mp hj).2
                exact ⟨⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun e he => by rw [(Finset.mem_filter.mp he).2])
      _ = ∑ j : Fin n, p i j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            exact le_antisymm hj (hp_nn i j)
  have hcol_sum_E : ∀ j : Fin n, ∑ e ∈ colSet j, p e.1.1 e.1.2 = 1 := by
    intro j
    rw [← hp_col j]
    calc
      ∑ e ∈ colSet j, p e.1.1 e.1.2
          = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 0 < p i j), p i j := by
            refine Finset.sum_bij (fun e _ => e.1.1)
              (fun e he => by
                simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have := (Finset.mem_filter.mp e.2).2; rwa [he] at this)
              (fun e₁ he₁ e₂ he₂ h => by
                have h1 : e₁.1.2 = j := (Finset.mem_filter.mp he₁).2
                have h2 : e₂.1.2 = j := (Finset.mem_filter.mp he₂).2
                exact Subtype.ext (Prod.ext h (h1.trans h2.symm)))
              (fun i hi => by
                have hpos : 0 < p i j := (Finset.mem_filter.mp hi).2
                exact ⟨⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun e he => by rw [(Finset.mem_filter.mp he).2])
      _ = ∑ i : Fin n, p i j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact le_antisymm hi (hp_nn i j)
  -- Define the exact initial coefficient map c₀ : Finset σ₀ → ℝ!
  -- A subset S ⊆ σ₀ gets coefficient 1 iff:
  --   (a) for each row i, S contains EXACTLY ONE (e, false) with e ∈ rowSet i, AND
  --   (b) for each col j, S omits EXACTLY ONE (e, true) with e ∈ colSet j!
  -- Wait: let's verify that!
  -- Because the row sets partition E, choosing one element from each rowSet i produces a UNIQUE
  -- subset of E × {false}, and choosing one omitted element from each colSet j produces a UNIQUE
  -- subset of E × {true}! So every coefficient of F(x, y) is literally 0 or 1!
  let isInitMonomial (S : Finset σ₀) : Prop :=
    (∀ i : Fin n, ((rowSet i).filter (fun e => (e, false) ∈ S)).card = 1) ∧
    (∀ j : Fin n, ((colSet j).filter (fun e => (e, true) ∉ S)).card = 1)
  let c₀ : Finset σ₀ → ℝ := fun S => if isInitMonomial S then 1 else 0
  have hc₀_nn : ∀ S, 0 ≤ c₀ S := fun S => by dsimp [c₀]; split_ifs <;> norm_num
  -- Verify evalMA c₀ z = (∏ i, ∑ e ∈ rowSet i, z (e, false)) * (∏ j, ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, z (f, true))
  have hc₀_eval : ∀ z : σ₀ → ℂ,
      evalMA c₀ z =
        (∏ i : Fin n, ∑ e ∈ rowSet i, z (e, false)) *
        (∏ j : Fin n, ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, z (f, true)) := by
    intro z
    have hr_exp : (∏ i : Fin n, ∑ e ∈ rowSet i, z (e, false)) =
        ∑ r : (i : Fin n) → { e // e ∈ rowSet i }, ∏ i : Fin n, z ((r i).1, false) := by
      simp_rw [← Finset.sum_coe_sort (rowSet _)]
      exact Fintype.prod_sum _
    have hc_exp : (∏ j : Fin n, ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, z (f, true)) =
        ∑ c : (j : Fin n) → { e // e ∈ colSet j },
          ∏ j : Fin n, ∏ f ∈ (colSet j).erase (c j).1, z (f, true) := by
      simp_rw [← Finset.sum_coe_sort (colSet _)]
      exact Fintype.prod_sum _
    rw [hr_exp, hc_exp, Finset.sum_mul_sum, ← Finset.sum_product']
    -- Re-index pairs (r, c) where r : ∀ i, {e // e ∈ rowSet i}, c : ∀ j, {e // e ∈ colSet j}
    -- to subsets S : Finset σ₀ satisfying isInitMonomial S!
    unfold evalMA
    have hfilt : ∑ S : Finset σ₀, (c₀ S : ℂ) * ∏ u ∈ S, z u =
        ∑ S ∈ (Finset.univ : Finset (Finset σ₀)).filter isInitMonomial, ∏ u ∈ S, z u := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [c₀, isInitMonomial]
      split_ifs <;> simp
    rw [hfilt]
    -- Construct the explicit bijection between (r, c) and S ∈ filter isInitMonomial!
    let toS : ((i : Fin n) → { e // e ∈ rowSet i }) × ((j : Fin n) → { e // e ∈ colSet j }) →
        Finset σ₀ := fun rc =>
      (Finset.univ.image (fun i : Fin n => ((rc.1 i).1, false))) ∪
      ((Finset.univ : Finset { e : Fin n × Fin n // e ∈ E }).filter
        (fun e => e ≠ (rc.2 e.1.2).1)).image (fun e => (e, true))
    have htoS_mem : ∀ rc, isInitMonomial (toS rc) := by
      intro rc
      constructor
      · intro i
        have heq : (rowSet i).filter (fun e => (e, false) ∈ toS rc) = {(rc.1 i).1} := by
          ext e
          simp only [Finset.mem_filter, toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Prod.mk.injEq, and_true, Bool.true_eq_false, and_false, exists_false,
            or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨he_row, i', hi'⟩
            have hi_eq : i' = i := by
              have h1 : (rc.1 i').1.1.1 = i' := (Finset.mem_filter.mp (rc.1 i').2).2
              have h2 : e.1.1 = i := (Finset.mem_filter.mp he_row).2
              rw [hi'] at h1; exact h1.symm.trans h2
            subst hi_eq; exact hi'.symm
          · rintro rfl; exact ⟨(rc.1 i).2, i, rfl⟩
        rw [heq, Finset.card_singleton]
      · intro j
        have heq : (colSet j).filter (fun e => (e, true) ∉ toS rc) = {(rc.2 j).1} := by
          ext e
          simp only [Finset.mem_filter, toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Prod.mk.injEq, Bool.false_eq_true, and_false, exists_false, false_or,
            and_true, exists_eq_right, not_not, Finset.mem_singleton]
          constructor
          · rintro ⟨he_col, heq'⟩
            have hj : e.1.2 = j := (Finset.mem_filter.mp he_col).2
            rwa [hj] at heq'
          · rintro rfl
            have hj : (rc.2 j).1.1.2 = j := (Finset.mem_filter.mp (rc.2 j).2).2
            exact ⟨(rc.2 j).2, by rw [hj]⟩
        rw [heq, Finset.card_singleton]
    have htoS_inj : Function.Injective toS := by
      intro rc₁ rc₂ heq
      apply Prod.ext
      · funext i; apply Subtype.ext
        have h1 : ((rc₁.1 i).1, false) ∈ toS rc₁ :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        rw [heq] at h1
        simp only [toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.mk.injEq, and_true, Bool.true_eq_false, and_false, exists_false, or_false] at h1
        obtain ⟨i', hi'⟩ := h1
        have hi_eq : i' = i := by
          have ha : (rc₂.1 i').1.1.1 = i' := (Finset.mem_filter.mp (rc₂.1 i').2).2
          have hb : (rc₁.1 i).1.1.1 = i := (Finset.mem_filter.mp (rc₁.1 i).2).2
          rw [hi'] at ha; exact ha.symm.trans hb
        subst hi_eq; exact hi'.symm
      · funext j; apply Subtype.ext
        have h1 : ((rc₁.2 j).1, true) ∉ toS rc₁ := by
          simp only [toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Prod.mk.injEq, Bool.false_eq_true, and_false, exists_false, false_or, Finset.mem_filter,
            and_true, exists_eq_right, not_not]
          have hj : (rc₁.2 j).1.1.2 = j := (Finset.mem_filter.mp (rc₁.2 j).2).2
          rw [hj]
        rw [heq] at h1
        simp only [toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.mk.injEq, Bool.false_eq_true, and_false, exists_false, false_or, Finset.mem_filter,
          and_true, exists_eq_right, not_not] at h1
        have hj : (rc₁.2 j).1.1.2 = j := (Finset.mem_filter.mp (rc₁.2 j).2).2
        rwa [hj] at h1
    have htoS_surj : ∀ S, isInitMonomial S → ∃ rc, toS rc = S := by
      intro S ⟨hS_row, hS_col⟩
      have hpick_r : ∀ i : Fin n, ∃ e : { e // e ∈ rowSet i }, (e.1, false) ∈ S := by
        intro i
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hS_row i)
        have hmem : e ∈ (rowSet i).filter (fun e => (e, false) ∈ S) := by
          rw [he]; exact Finset.mem_singleton_self e
        rcases Finset.mem_filter.mp hmem with ⟨he1, he2⟩
        exact ⟨⟨e, he1⟩, he2⟩
      have hpick_c : ∀ j : Fin n, ∃ e : { e // e ∈ colSet j }, (e.1, true) ∉ S := by
        intro j
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hS_col j)
        have hmem : e ∈ (colSet j).filter (fun e => (e, true) ∉ S) := by
          rw [he]; exact Finset.mem_singleton_self e
        rcases Finset.mem_filter.mp hmem with ⟨he1, he2⟩
        exact ⟨⟨e, he1⟩, he2⟩
      let r := fun i => Classical.choose (hpick_r i)
      let c := fun j => Classical.choose (hpick_c j)
      refine ⟨(r, c), ?_⟩
      ext ⟨e, b⟩
      cases b
      · simp only [toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro (⟨i, hi⟩ | ⟨a, _, ha⟩)
          · have : (r i).1 = e := (Prod.mk.inj hi).1
            rw [← this]; exact Classical.choose_spec (hpick_r i)
          · exact absurd (Prod.mk.inj ha).2 (by decide)
        · intro heS
          refine Or.inl ⟨e.1.1, ?_⟩
          have h1 : e ∈ (rowSet e.1.1).filter (fun f => (f, false) ∈ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, heS⟩
          have h2 : (r e.1.1).1 ∈ (rowSet e.1.1).filter (fun f => (f, false) ∈ S) :=
            Finset.mem_filter.mpr ⟨(r e.1.1).2, Classical.choose_spec (hpick_r e.1.1)⟩
          have heq : (r e.1.1).1 = e := Finset.card_le_one.mp (hS_row e.1.1).le _ h2 _ h1
          exact Prod.ext heq rfl
      · simp only [toS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro (⟨i, hi⟩ | ⟨a, hne, ha⟩)
          · exact absurd (Prod.mk.inj hi).2 (by decide)
          · have hae : a = e := (Prod.mk.inj ha).1
            subst hae
            by_contra henot
            have h1 : a ∈ (colSet a.1.2).filter (fun f => (f, true) ∉ S) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, henot⟩
            have h2 : (c a.1.2).1 ∈ (colSet a.1.2).filter (fun f => (f, true) ∉ S) :=
              Finset.mem_filter.mpr ⟨(c a.1.2).2, Classical.choose_spec (hpick_c a.1.2)⟩
            exact hne (Finset.card_le_one.mp (hS_col a.1.2).le _ h1 _ h2)
        · intro heS
          refine Or.inr ⟨e, ?_, rfl⟩
          intro heq
          rw [heq] at heS
          exact Classical.choose_spec (hpick_c e.1.2) heS
    -- Now compare sums via toS!
    symm
    refine Finset.sum_nbij (fun p => toS p)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoS_mem p⟩)
      (fun p₁ _ p₂ _ h => htoS_inj h)
      (fun S hS => by
        obtain ⟨rc, rfl⟩ := htoS_surj S (Finset.mem_filter.mp hS).2
        exact ⟨rc, Finset.mem_univ _, rfl⟩)
      (fun p _ => ?_)
    -- Show product of row terms times col terms equals ∏ u ∈ toS p, z u
    have hdisj : Disjoint (Finset.univ.image (fun i : Fin n => ((p.1 i).1, false)))
        (((Finset.univ : Finset { e : Fin n × Fin n // e ∈ E }).filter
          (fun e => e ≠ (p.2 e.1.2).1)).image (fun e => (e, true))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_image] at hu1 hu2
      rcases hu1 with ⟨_, _, rfl⟩; rcases hu2 with ⟨_, _, h⟩; simp at h
    rw [Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image]
      intro i₁ _ i₂ _ h
      have h1 : (p.1 i₁).1 = (p.1 i₂).1 := (Prod.mk.inj h).1
      have ha : (p.1 i₁).1.1.1 = i₁ := (Finset.mem_filter.mp (p.1 i₁).2).2
      have hb : (p.1 i₂).1.1.1 = i₂ := (Finset.mem_filter.mp (p.1 i₂).2).2
      rw [h1] at ha; exact ha.symm.trans hb
    · rw [Finset.prod_image (fun e₁ _ e₂ _ h => (Prod.mk.inj h).1)]
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun e : { e : Fin n × Fin n // e ∈ E } => e.1.2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; ext f
      simp only [Finset.mem_erase, colSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hf⟩; exact ⟨by rwa [hf], hf⟩
      · rintro ⟨hne, hf⟩; exact ⟨by rwa [← hf], hf⟩
  -- Step 1: Show c₀ is real-stable!
  have hc₀_stable : IsRealStable c₀ := by
    intro z hz
    rw [hc₀_eval]
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      have hne_row : (rowSet i).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h := hrow_sum_E i; rw [hempty, Finset.sum_empty] at h; norm_num at h
      intro h0
      have him_pos : 0 < (∑ e ∈ rowSet i, z (e, false)).im := by
        rw [Complex.im_sum]
        exact Finset.sum_pos (fun e _ => hz (e, false)) hne_row
      rw [h0, Complex.zero_im] at him_pos; linarith
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      have hne_col : (colSet j).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h := hcol_sum_E j; rw [hempty, Finset.sum_empty] at h; norm_num at h
      have hprod_ne : (∏ f ∈ colSet j, z (f, true)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro f _ h0
        have := hz (f, true); rw [h0, Complex.zero_im] at this; linarith
      have hfac : ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, z (f, true) =
          (∏ f ∈ colSet j, z (f, true)) * ∑ e ∈ colSet j, (z (e, true))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have hze : z (e, true) ≠ 0 := fun h0 => by
          have := hz (e, true); rw [h0, Complex.zero_im] at this; linarith
        rw [← Finset.mul_prod_erase (colSet j) (fun f => z (f, true)) he]
        field_simp [hze]
      rw [hfac]
      refine mul_ne_zero hprod_ne ?_
      intro h0
      have him_neg : (∑ e ∈ colSet j, (z (e, true))⁻¹).im < 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_neg (fun e _ => ?_) hne_col
        rw [Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hz (e, true)))
          (Complex.normSq_pos.mpr (fun h => by
            have := hz (e, true); rw [h, Complex.zero_im] at this; linarith))
      rw [h0, Complex.zero_im] at him_neg; linarith
  -- Step 2: Weighted AM-GM lower bound for evalMAReal c₀!
  have hc₀_real : ∀ x : σ₀ → ℝ,
      evalMAReal c₀ x =
        (∏ i : Fin n, ∑ e ∈ rowSet i, x (e, false)) *
        (∏ j : Fin n, ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, x (f, true)) := by
    intro x
    have h := hc₀_eval (fun u => (x u : ℂ))
    rw [evalMA_ofReal] at h
    exact_mod_cast h
  have hc₀_lower : ∀ x : σ₀ → ℝ, (∀ u, 0 < x u) →
      (∏ e : { e : Fin n × Fin n // e ∈ E }, (p e.1.1 e.1.2) ^ (-(2 * p e.1.1 e.1.2)) *
        (x (e, false)) ^ (p e.1.1 e.1.2) * (x (e, true)) ^ (1 - p e.1.1 e.1.2)) ≤
      evalMAReal c₀ x := by
    intro x hx
    rw [hc₀_real]
    have hrow_amgm : ∀ i : Fin n,
        ∏ e ∈ rowSet i, (x (e, false) / p e.1.1 e.1.2) ^ (p e.1.1 e.1.2) ≤
          ∑ e ∈ rowSet i, x (e, false) := by
      intro i
      have h := Real.geom_mean_le_arith_mean_weighted (rowSet i)
        (fun e => p e.1.1 e.1.2) (fun e => x (e, false) / p e.1.1 e.1.2)
        (fun e _ => hp_nn _ _) (hrow_sum_E i) (fun e _ => div_nonneg (hx _).le (hp_nn _ _))
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      have hpe : 0 < p e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
      exact mul_div_cancel₀ _ hpe.ne'
    have hcol_amgm : ∀ j : Fin n,
        ∏ e ∈ colSet j, ((∏ f ∈ (colSet j).erase e, x (f, true)) / p e.1.1 e.1.2) ^ (p e.1.1 e.1.2) ≤
          ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, x (f, true) := by
      intro j
      have h := Real.geom_mean_le_arith_mean_weighted (colSet j)
        (fun e => p e.1.1 e.1.2)
        (fun e => (∏ f ∈ (colSet j).erase e, x (f, true)) / p e.1.1 e.1.2)
        (fun e _ => hp_nn _ _) (hcol_sum_E j)
        (fun e _ => div_nonneg (Finset.prod_nonneg fun f _ => (hx _).le) (hp_nn _ _))
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      have hpe : 0 < p e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
      exact mul_div_cancel₀ _ hpe.ne'
    have hprod_row : (∏ e : { e : Fin n × Fin n // e ∈ E },
        (p e.1.1 e.1.2) ^ (-p e.1.1 e.1.2) * (x (e, false)) ^ (p e.1.1 e.1.2)) ≤
        ∏ i : Fin n, ∑ e ∈ rowSet i, x (e, false) := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun e : { e : Fin n × Fin n // e ∈ E } => e.1.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun e _ =>
          mul_nonneg (Real.rpow_nonneg (hp_nn _ _) _) (Real.rpow_nonneg (hx _).le _))
        fun i _ => ?_
      refine (le_of_eq ?_).trans (hrow_amgm i)
      refine Finset.prod_congr rfl fun e _ => ?_
      have hpe : 0 < p e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
      rw [Real.div_rpow (hx _).le hpe.le, Real.rpow_neg hpe.le, div_eq_inv_mul]
    have hprod_col : (∏ e : { e : Fin n × Fin n // e ∈ E },
        (p e.1.1 e.1.2) ^ (-p e.1.1 e.1.2) * (x (e, true)) ^ (1 - p e.1.1 e.1.2)) ≤
        ∏ j : Fin n, ∑ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, x (f, true) := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun e : { e : Fin n × Fin n // e ∈ E } => e.1.2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun e _ =>
          mul_nonneg (Real.rpow_nonneg (hp_nn _ _) _) (Real.rpow_nonneg (hx _).le _))
        fun j _ => ?_
      refine (le_of_eq ?_).trans (hcol_amgm j)
      -- Expand ∏ e ∈ colSet j, ((∏ f ∈ (colSet j).erase e, x (f, true)) / p e) ^ p e
      have hinner : ∀ e ∈ colSet j,
          ((∏ f ∈ (colSet j).erase e, x (f, true)) / p e.1.1 e.1.2) ^ (p e.1.1 e.1.2) =
          (p e.1.1 e.1.2) ^ (-p e.1.1 e.1.2) *
            ∏ f ∈ (colSet j).erase e, (x (f, true)) ^ (p e.1.1 e.1.2) := by
        intro e _
        have hpe : 0 < p e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
        have hprod_rpow : ∀ (s : Finset { e : Fin n × Fin n // e ∈ E }) (r : ℝ),
            (∏ f ∈ s, x (f, true)) ^ r = ∏ f ∈ s, (x (f, true)) ^ r := by
          intro s r
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hx _).le (Finset.prod_nonneg fun f _ => (hx _).le), ih]
        rw [Real.div_rpow (Finset.prod_nonneg fun f _ => (hx _).le) hpe.le,
          Real.rpow_neg hpe.le, div_eq_inv_mul, hprod_rpow]
      rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      -- Swap products over e ∈ colSet j and f ∈ (colSet j).erase e!
      have hswap : ∏ e ∈ colSet j, ∏ f ∈ (colSet j).erase e, (x (f, true)) ^ (p e.1.1 e.1.2) =
          ∏ f ∈ colSet j, ∏ e ∈ (colSet j).erase f, (x (f, true)) ^ (p e.1.1 e.1.2) := by
        have hl : ∀ e ∈ colSet j,
            ∏ f ∈ (colSet j).erase e, (x (f, true)) ^ (p e.1.1 e.1.2) =
            ∏ f ∈ colSet j, if f ≠ e then (x (f, true)) ^ (p e.1.1 e.1.2) else 1 := fun e _ => by
          rw [← Finset.prod_filter]; congr 1; ext f; simp [Finset.mem_erase, and_comm]
        have hr : ∀ f ∈ colSet j,
            ∏ e ∈ (colSet j).erase f, (x (f, true)) ^ (p e.1.1 e.1.2) =
            ∏ e ∈ colSet j, if f ≠ e then (x (f, true)) ^ (p e.1.1 e.1.2) else 1 := fun f _ => by
          rw [← Finset.prod_filter]; congr 1; ext e; simp [Finset.mem_erase, ne_comm, and_comm]
        rw [Finset.prod_congr rfl hl, Finset.prod_comm, Finset.prod_congr rfl hr]
      rw [hswap]
      refine Finset.prod_congr rfl fun f hf => ?_
      rw [← Real.rpow_sum_of_pos (hx (f, true))]
      congr 1
      have hsum : ∑ e ∈ (colSet j).erase f, p e.1.1 e.1.2 = 1 - p f.1.1 f.1.2 := by
        have h := Finset.add_sum_erase (colSet j) (fun e => p e.1.1 e.1.2) hf
        linarith [hcol_sum_E j]
      exact hsum.symm
    have hmul := mul_le_mul hprod_row hprod_col
      (Finset.prod_nonneg fun e _ =>
        mul_nonneg (Real.rpow_nonneg (hp_nn _ _) _) (Real.rpow_nonneg (hx _).le _))
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun e _ => (hx _).le)
    refine (le_of_eq ?_).trans hmul
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hpe : 0 < p e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
    have hneg2 : (p e.1.1 e.1.2) ^ (-(2 * p e.1.1 e.1.2)) =
        (p e.1.1 e.1.2) ^ (-p e.1.1 e.1.2) * (p e.1.1 e.1.2) ^ (-p e.1.1 e.1.2) := by
      rw [← Real.rpow_add hpe]; congr 1; ring
    rw [hneg2]; ring
  -- Step 3: General inductive contraction over any Finset `S` of paired cells!
  -- Given a set `S : Finset α`, a nonnegative real-stable multiaffine polynomial `c` on `S × Bool`
  -- with capacity lower bound `L * ∏ e ∈ S, x(e,false)^{w e} * x(e,true)^{1 - w e} ≤ evalMAReal c x`
  -- (where `0 < w e ≤ 1` for all `e ∈ S`), extracting the diagonal coefficient on every cell in `S`
  -- yields `L * ∏ e ∈ S, (w e)^{w e} * (1 - w e)^{1 - w e} ≤ ∑ U : Finset (S × Bool) with ∀ e, xor (e,false)∈U (e,true)∈U, c U`!
  have hcontract_ind : ∀ (m : ℕ) {α : Type} [DecidableEq α] (S : Finset α) (_hcard : S.card = m)
      (w : α → ℝ) (hw0 : ∀ e ∈ S, 0 < w e) (hw1 : ∀ e ∈ S, w e ≤ 1)
      (c : Finset ({ e // e ∈ S } × Bool) → ℝ)
      (hc_nn : ∀ U, 0 ≤ c U) (hc_stab : IsRealStable c)
      (L : ℝ) (hL : 0 < L)
      (hbound : ∀ x : ({ e // e ∈ S } × Bool) → ℝ, (∀ u, 0 < x u) →
        L * (∏ e : { e // e ∈ S }, x (e, false) ^ w e.1 * x (e, true) ^ (1 - w e.1)) ≤
          evalMAReal c x),
      L * (∏ e ∈ S, w e ^ w e * (1 - w e) ^ (1 - w e)) ≤
        ∑ U ∈ (Finset.univ : Finset (Finset ({ e // e ∈ S } × Bool))).filter
          (fun U => ∀ e : { e // e ∈ S }, ((e, false) ∈ U ↔ (e, true) ∉ U)), c U := by
    intro m
    induction m with
    | zero =>
      intro α _ S hcard w _ _ c _ _ L _ hbound
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS_empty
      have h1 := hbound (fun _ => 1) (fun _ => zero_lt_one)
      simp only [Finset.prod_empty, mul_one, evalMAReal, Finset.univ_eq_empty] at h1 ⊢
      have huniv : (Finset.univ : Finset (Finset ({ e // e ∈ (∅ : Finset α) } × Bool))) = {∅} := by
        ext U; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext u; exact absurd u.1.2 (Finset.notMem_empty _)
      have hfilt : (Finset.univ : Finset (Finset ({ e // e ∈ (∅ : Finset α) } × Bool))).filter
          (fun U => ∀ e : { e // e ∈ (∅ : Finset α) }, ((e, false) ∈ U ↔ (e, true) ∉ U)) = {∅} := by
        rw [huniv]; ext U; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun e => absurd e.2 (Finset.notMem_empty _)⟩
      rw [huniv, Finset.sum_singleton, Finset.prod_empty, mul_one] at h1
      rw [hfilt, Finset.sum_singleton]
      exact h1
    | succ m ih =>
      intro α _ S hcard w hw0 hw1 c hc_nn hc_stab L hL hbound
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S' := S.erase e₀
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      let τ := { e // e ∈ S' } × Bool
      -- Equivalence `Option (Option τ) ≃ { e // e ∈ S } × Bool` putting `(e₀, false)` at `none`
      -- and `(e₀, true)` at `some none`!
      let e₀_sub : { e // e ∈ S } := ⟨e₀, he₀⟩
      let eqv : Option (Option τ) ≃ { e // e ∈ S } × Bool :=
        { toFun := fun
            | none => (e₀_sub, false)
            | some none => (e₀_sub, true)
            | some (some (⟨e, he⟩, b)) => (⟨e, Finset.mem_of_mem_erase he⟩, b)
          invFun := fun ⟨⟨e, he⟩, b⟩ =>
            if h : e = e₀ then
              if b then some none else none
            else
              some (some (⟨e, Finset.mem_erase.mpr ⟨h, he⟩⟩, b))
          left_inv := by
            rintro (_ | (_ | ⟨⟨e, he⟩, b⟩))
            · simp [e₀_sub]
            · simp [e₀_sub]
            · have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
              simp [hne]
          right_inv := by
            rintro ⟨⟨e, he⟩, b⟩
            by_cases h : e = e₀
            · subst h; cases b <;> simp [e₀_sub]
            · simp [h] }
      -- Pull back `c` along `eqv` to `c_opt : Finset (Option (Option τ)) → ℝ`
      let c_opt : Finset (Option (Option τ)) → ℝ := fun U => c (U.map eqv.toEmbedding)
      have hc_opt_nn : ∀ U, 0 ≤ c_opt U := fun U => hc_nn _
      have hc_opt_eval : ∀ z : Option (Option τ) → ℂ,
          evalMA c_opt z = evalMA c (fun u => z (eqv.symm u)) := by
        intro z
        unfold evalMA
        refine Finset.sum_nbij' (fun U => U.map eqv.toEmbedding)
          (fun V => V.map eqv.symm.toEmbedding)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun U _ => by ext x; simp) (fun V _ => by ext y; simp)
          (fun U _ => ?_)
        dsimp [c_opt]; congr 1
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun x _ => by simp
      have hc_opt_real : ∀ x : Option (Option τ) → ℝ,
          evalMAReal c_opt x = evalMAReal c (fun u => x (eqv.symm u)) := by
        intro x
        have h := hc_opt_eval (fun u => (x u : ℂ))
        rw [evalMA_ofReal, evalMA_ofReal] at h
        exact_mod_cast h
      have hc_opt_stab : IsRealStable c_opt := by
        intro z hz; rw [hc_opt_eval]; exact hc_stab _ (fun u => hz _)
      -- Contract the distinguished pair `(e₀, false), (e₀, true)`!
      let c' : Finset τ → ℝ := contractPair c_opt
      have hc'_nn : ∀ U, 0 ≤ c' U := fun U => add_nonneg (hc_opt_nn _) (hc_opt_nn _)
      -- Check the capacity lower bound for `c'` at every positive real vector `z : τ → ℝ`!
      let L' : ℝ := L * (w e₀ ^ w e₀ * (1 - w e₀) ^ (1 - w e₀))
      have hwe₀_pos : 0 < w e₀ := hw0 e₀ he₀
      have hwe₀_le1 : w e₀ ≤ 1 := hw1 e₀ he₀
      have hL'_pos : 0 < L' := by
        dsimp [L']
        by_cases h1 : w e₀ = 1
        · rw [h1]; simp [hL]
        · have h1m : 0 < 1 - w e₀ := sub_pos.mpr (lt_of_le_of_ne hwe₀_le1 h1)
          positivity
      have hc'_bound : ∀ z : τ → ℝ, (∀ u, 0 < z u) →
          L' * (∏ e : { e // e ∈ S' }, z (e, false) ^ w e.1 * z (e, true) ^ (1 - w e.1)) ≤
            evalMAReal c' z := by
        intro z hz
        set Pz : ℝ := ∏ e : { e // e ∈ S' }, z (e, false) ^ w e.1 * z (e, true) ^ (1 - w e.1)
        have hPz_pos : 0 < Pz := Finset.prod_pos fun e _ =>
          mul_pos (Real.rpow_pos_of_pos (hz _) _) (Real.rpow_pos_of_pos (hz _) _)
        -- For every x, y > 0, apply hbound to `extPair x y z`!
        have hxy_bound : ∀ x y : ℝ, 0 < x → 0 < y →
            (L * Pz) * x ^ w e₀ * y ^ (1 - w e₀) ≤
              evalMAReal (splitA c_opt) z + evalMAReal (splitB c_opt) z * x +
              evalMAReal (splitC c_opt) z * y + evalMAReal (splitD c_opt) z * x * y := by
          intro x y hx hy
          rw [← evalMAReal_split, hc_opt_real]
          have hpos : ∀ u : { e // e ∈ S } × Bool, 0 < extPair x y z (eqv.symm u) := by
            rintro ⟨⟨e, he⟩, b⟩
            by_cases h : e = e₀
            · subst h; cases b <;> simp [eqv, extPair, hx, hy]
            · simp [eqv, h, extPair, hz]
          have hb := hbound (fun u => extPair x y z (eqv.symm u)) hpos
          refine (le_of_eq ?_).trans hb
          -- Split the product over S into e₀ and S' = S.erase e₀
          have hprod_split :
              (∏ e : { e // e ∈ S },
                extPair x y z (eqv.symm (e, false)) ^ w e.1 *
                extPair x y z (eqv.symm (e, true)) ^ (1 - w e.1)) =
              (x ^ w e₀ * y ^ (1 - w e₀)) * Pz := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀_sub)]
            congr 1
            · simp [eqv, e₀_sub, extPair]
            · dsimp [Pz]
              refine Finset.prod_bij
                (fun e he => (⟨e.1, Finset.mem_erase.mpr
                  ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩ : { e // e ∈ S' }))
                (fun _ _ => Finset.mem_univ _)
                (fun e₁ _ e₂ _ h => Subtype.ext (congrArg (fun x : { e // e ∈ S' } => x.1) h))
                (fun e _ => ⟨⟨e.1, Finset.mem_of_mem_erase e.2⟩,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h),
                    Finset.mem_univ _⟩, rfl⟩)
                (fun e he => ?_)
              have hne : e.1 ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
              simp [eqv, hne, extPair]
          rw [hprod_split]; ring
        -- Deduce AD ≤ BC at real positive z via continuity perturbation z_ε = z + ε I ∈ H^τ!
        set A := evalMAReal (splitA c_opt) z
        set B := evalMAReal (splitB c_opt) z
        set C := evalMAReal (splitC c_opt) z
        set D := evalMAReal (splitD c_opt) z
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun U _ =>
          mul_nonneg (hc_opt_nn _) (Finset.prod_nonneg fun u _ => (hz u).le)
        have hB_nn : 0 ≤ B := Finset.sum_nonneg fun U _ =>
          mul_nonneg (hc_opt_nn _) (Finset.prod_nonneg fun u _ => (hz u).le)
        have hC_nn : 0 ≤ C := Finset.sum_nonneg fun U _ =>
          mul_nonneg (hc_opt_nn _) (Finset.prod_nonneg fun u _ => (hz u).le)
        have hD_nn : 0 ≤ D := Finset.sum_nonneg fun U _ =>
          mul_nonneg (hc_opt_nn _) (Finset.prod_nonneg fun u _ => (hz u).le)
        have hAD_le_BC : A * D ≤ B * C := by
          by_contra hlt
          push Not at hlt
          have hAD_pos : 0 < A * D := lt_of_le_of_lt (mul_nonneg hB_nn hC_nn) hlt
          have hD_pos : 0 < D := by nlinarith
          let z_eps : ℝ → τ → ℂ := fun ε u => (z u : ℂ) + (ε : ℂ) * Complex.I
          have hcont : ∀ (f : Finset τ → ℝ),
              Continuous (fun ε : ℝ => evalMA f (z_eps ε)) := fun f => by
            unfold evalMA; dsimp [z_eps]; fun_prop
          let numF : ℝ → ℂ := fun ε =>
            -(evalMA (splitA c_opt) (z_eps ε) + evalMA (splitB c_opt) (z_eps ε) * Complex.I)
          let denF : ℝ → ℂ := fun ε =>
            evalMA (splitC c_opt) (z_eps ε) + evalMA (splitD c_opt) (z_eps ε) * Complex.I
          have hden0 : denF 0 = (C : ℂ) + (D : ℂ) * Complex.I := by
            simp [denF, z_eps, evalMA_ofReal, C, D]
          have hnum0 : numF 0 = -((A : ℂ) + (B : ℂ) * Complex.I) := by
            simp [numF, z_eps, evalMA_ofReal, A, B]
          have hden0_ne : denF 0 ≠ 0 := by
            rw [hden0]; intro h; have := congrArg Complex.im h; simp at this; linarith
          have hy0_im : 0 < (numF 0 / denF 0).im := by
            rw [hnum0, hden0]
            have hnorm : 0 < Complex.normSq ((C : ℂ) + (D : ℂ) * Complex.I) :=
              Complex.normSq_pos.mpr (hden0 ▸ hden0_ne)
            have hcalc : (-((A : ℂ) + (B : ℂ) * Complex.I) / ((C : ℂ) + (D : ℂ) * Complex.I)).im =
                (A * D - B * C) / Complex.normSq ((C : ℂ) + (D : ℂ) * Complex.I) := by
              simp [Complex.div_im]; ring
            rw [hcalc]
            exact div_pos (sub_pos.mpr hlt) hnorm
          have hcont_den : ContinuousAt denF 0 :=
            ((hcont _).add ((hcont _).mul continuous_const)).continuousAt
          have hcont_num : ContinuousAt numF 0 :=
            (((hcont _).add ((hcont _).mul continuous_const)).neg).continuousAt
          have hcont_y : ContinuousAt (fun ε => (numF ε / denF ε).im) 0 :=
            Complex.continuous_im.continuousAt.comp (hcont_num.div hcont_den hden0_ne)
          have hnhds1 : ∀ᶠ ε in nhds (0 : ℝ), denF ε ≠ 0 :=
            hcont_den.eventually (isOpen_ne.mem_nhds hden0_ne)
          have hnhds2 : ∀ᶠ ε in nhds (0 : ℝ), 0 < (numF ε / denF ε).im :=
            hcont_y.eventually (isOpen_Ioi.mem_nhds hy0_im)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hnhds1.and hnhds2)
          have hmem : dist (δ / 2) (0 : ℝ) < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
          obtain ⟨hden_ne, hy_im⟩ := hδ hmem
          have hε_pos : 0 < δ / 2 := half_pos hδ_pos
          have hz_im : ∀ u : τ, 0 < (z_eps (δ / 2) u).im := fun u => by
            simp [z_eps, hε_pos]
          have hzero : evalMA c_opt (extPair Complex.I (numF (δ / 2) / denF (δ / 2)) (z_eps (δ / 2))) = 0 := by
            rw [evalMA_split]
            have hfac : evalMA (splitA c_opt) (z_eps (δ / 2)) +
                evalMA (splitB c_opt) (z_eps (δ / 2)) * Complex.I +
                evalMA (splitC c_opt) (z_eps (δ / 2)) * (numF (δ / 2) / denF (δ / 2)) +
                evalMA (splitD c_opt) (z_eps (δ / 2)) * Complex.I * (numF (δ / 2) / denF (δ / 2)) =
                -numF (δ / 2) + denF (δ / 2) * (numF (δ / 2) / denF (δ / 2)) := by
              dsimp [numF, denF]; ring
            rw [hfac, mul_div_cancel₀ _ hden_ne]; ring
          exact hc_opt_stab (extPair Complex.I (numF (δ / 2) / denF (δ / 2)) (z_eps (δ / 2)))
            (fun u => by
              rcases u with _ | (_ | t)
              · simp [extPair]
              · exact hy_im
              · exact hz_im t) hzero
        -- Now evaluate evalMAReal c' z = B + C and apply capacity_step_lower_bound (or w e₀ = 1)!
        have hc'_eq : evalMAReal c' z = B + C := by
          change ∑ U : Finset τ, (splitB c_opt U + splitC c_opt U) * ∏ u ∈ U, z u = B + C
          simp only [add_mul, Finset.sum_add_distrib]
          rfl
        rw [hc'_eq]
        by_cases hw1_eq : w e₀ = 1
        · -- Weight 1: L' = L * 1 = L, and ∀ x y > 0, L * Pz * x ≤ A + B x + C y + D x y
          have hL'_eq : L' = L := by dsimp [L']; rw [hw1_eq]; simp
          rw [hL'_eq]
          by_contra hgt; push Not at hgt
          set gap := L * Pz - (B + C)
          have hgap : 0 < gap := sub_pos.mpr hgt
          let y := gap / (4 * (D + 1))
          have hy : 0 < y := by positivity
          let x := 4 * (A + C * y + 1) / gap
          have hx : 0 < x := by positivity
          have hb := hxy_bound x y hx hy
          rw [hw1_eq, sub_self, Real.rpow_one, Real.rpow_zero, mul_one] at hb
          have hdiv := div_le_div_of_nonneg_right hb hx.le
          rw [mul_div_cancel_right₀ _ hx.ne'] at hdiv
          have hrew : (A + B * x + C * y + D * x * y) / x = B + (A + C * y) / x + D * y := by
            field_simp; ring
          rw [hrew] at hdiv
          have h1 : (A + C * y) / x ≤ gap / 4 := by
            dsimp [x]
            rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hC_nn hy.le]
          have h2 : D * y ≤ gap / 4 := by
            dsimp [y]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
        · have hwe₀_lt1 : w e₀ < 1 := lt_of_le_of_ne hwe₀_le1 hw1_eq
          have hcap := capacity_step_lower_bound hA_nn hB_nn hC_nn hD_nn
            (mul_nonneg hL.le hPz_pos.le) hwe₀_pos hwe₀_lt1 hAD_le_BC hxy_bound
          dsimp [L']
          linarith
      -- Since c' is strictly positive on z ≡ 1, c' is not identically zero, so c' is real-stable!
      have hc'_nz : ∃ z₁ : τ → ℂ, evalMA c' z₁ ≠ 0 := by
        refine ⟨fun _ => 1, ?_⟩
        rw [show (fun _ : τ => (1 : ℂ)) = (fun _ : τ => ((1 : ℝ) : ℂ)) from rfl, evalMA_ofReal]
        have hpos : 0 < evalMAReal c' (fun _ => 1) := by
          have h1 := hc'_bound (fun _ => 1) (fun _ => zero_lt_one)
          have hprod1 : ∏ e : { e // e ∈ S' }, ((1 : ℝ) ^ w e.1 * (1 : ℝ) ^ (1 - w e.1)) = 1 := by
            simp
          rw [hprod1, mul_one] at h1
          exact lt_of_lt_of_le hL'_pos h1
        exact_mod_cast hpos.ne'
      have hc'_stab : IsRealStable c' := contractPair_preserves_stable c_opt hc_opt_stab hc'_nz
      -- Apply the induction hypothesis to S' (cardinality m)!
      have hih := ih S' hS'_card w (fun e he => hw0 e (Finset.mem_of_mem_erase he))
        (fun e he => hw1 e (Finset.mem_of_mem_erase he)) c' hc'_nn hc'_stab L' hL'_pos hc'_bound
      -- Rewrite LHS and RHS back to S!
      have hlhs : L * ∏ e ∈ S, w e ^ w e * (1 - w e) ^ (1 - w e) =
          L' * ∏ e ∈ S', w e ^ w e * (1 - w e) ^ (1 - w e) := by
        rw [← Finset.mul_prod_erase S _ he₀]; dsimp [L', S']; ring
      have hrhs : ∑ U ∈ (Finset.univ : Finset (Finset τ)).filter
            (fun U => ∀ e : { e // e ∈ S' }, ((e, false) ∈ U ↔ (e, true) ∉ U)), c' U =
          ∑ V ∈ (Finset.univ : Finset (Finset ({ e // e ∈ S } × Bool))).filter
            (fun V => ∀ e : { e // e ∈ S }, ((e, false) ∈ V ↔ (e, true) ∉ V)), c V := by
        -- Each U in the LHS splits into two V's: one containing (e₀, false) and not (e₀, true),
        -- and one containing (e₀, true) and not (e₀, false)!
        set F' := (Finset.univ : Finset (Finset τ)).filter
          (fun U => ∀ e : { e // e ∈ S' }, ((e, false) ∈ U ↔ (e, true) ∉ U))
        set F := (Finset.univ : Finset (Finset ({ e // e ∈ S } × Bool))).filter
          (fun V => ∀ e : { e // e ∈ S }, ((e, false) ∈ V ↔ (e, true) ∉ V))
        have hF_split : F = (F.filter (fun V => (e₀_sub, false) ∈ V)) ∪
            (F.filter (fun V => (e₀_sub, false) ∉ V)) := by
          ext V; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hF_disj : Disjoint (F.filter (fun V => (e₀_sub, false) ∈ V))
            (F.filter (fun V => (e₀_sub, false) ∉ V)) := by
          rw [Finset.disjoint_filter]; intro V _ h1 h2; exact h2 h1
        rw [hF_split, Finset.sum_union hF_disj]
        have hsum_add : ∑ U ∈ F', c' U =
            (∑ U ∈ F', splitB c_opt U) + (∑ U ∈ F', splitC c_opt U) := Finset.sum_add_distrib
        rw [hsum_add]
        congr 1
        · refine Finset.sum_nbij'
            (fun U => (insert none (U.image (Option.some ∘ Option.some))).map eqv.toEmbedding)
            (fun V => (Finset.univ : Finset τ).filter (fun t => eqv (some (some t)) ∈ V))
            (fun U hU => ?_) (fun V hV => ?_) (fun U hU => ?_) (fun V hV => ?_) (fun U _ => rfl)
          · simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_insert, Finset.mem_image, Function.comp_apply, Equiv.toEmbedding_apply] at hU ⊢
            refine ⟨fun e => ?_, ⟨none, Or.inl rfl, rfl⟩⟩
            by_cases he : e.1 = e₀
            · have he' : e = e₀_sub := Subtype.ext he
              subst he'
              constructor
              · intro _ ⟨x, hx, heqv⟩
                have hxeq : x = some none := eqv.injective heqv
                subst hxeq
                rcases hx with h | ⟨_, _, h⟩ <;> simp at h
              · intro _; exact ⟨none, Or.inl rfl, rfl⟩
            · let e' : { e // e ∈ S' } := ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
              have hf : (∃ x, (x = none ∨ ∃ t ∈ U, some (some t) = x) ∧ eqv x = (e, false)) ↔
                  (e', false) ∈ U := by
                constructor
                · rintro ⟨x, hx, heqv⟩
                  have hxeq : x = some (some (e', false)) := eqv.injective (by simpa [eqv, e'] using heqv)
                  subst hxeq
                  rcases hx with h | ⟨t, htU, ht⟩
                  · simp at h
                  · exact (Option.some_injective _ (Option.some_injective _ ht)) ▸ htU
                · intro hmem
                  exact ⟨some (some (e', false)), Or.inr ⟨(e', false), hmem, rfl⟩, rfl⟩
              have ht' : (∃ x, (x = none ∨ ∃ t ∈ U, some (some t) = x) ∧ eqv x = (e, true)) ↔
                  (e', true) ∈ U := by
                constructor
                · rintro ⟨x, hx, heqv⟩
                  have hxeq : x = some (some (e', true)) := eqv.injective (by simpa [eqv, e'] using heqv)
                  subst hxeq
                  rcases hx with h | ⟨t, htU, ht⟩
                  · simp at h
                  · exact (Option.some_injective _ (Option.some_injective _ ht)) ▸ htU
                · intro hmem
                  exact ⟨some (some (e', true)), Or.inr ⟨(e', true), hmem, rfl⟩, rfl⟩
              rw [hf, ht']; exact hU e'
          · simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
            intro e'
            exact hV.1 ⟨e'.1, Finset.mem_of_mem_erase e'.2⟩
          · ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_insert, Finset.mem_image, Function.comp_apply, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨x, hx, heqv⟩
              have hxeq : x = some (some t) := eqv.injective heqv
              subst hxeq
              rcases hx with h | ⟨t', ht'U, ht'⟩
              · simp at h
              · exact (Option.some_injective _ (Option.some_injective _ ht')) ▸ ht'U
            · intro htU
              exact ⟨some (some t), Or.inr ⟨t, htU, rfl⟩, rfl⟩
          · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hV
            ext u
            simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨x, rfl | ⟨t, htV, rfl⟩, rfl⟩
              · exact hV.2
              · exact htV
            · intro huV
              rcases eqv.surjective u with ⟨x, rfl⟩
              rcases x with _ | (_ | t)
              · exact ⟨none, Or.inl rfl, rfl⟩
              · exfalso; exact ((hV.1 e₀_sub).mp hV.2) huV
              · exact ⟨some (some t), Or.inr ⟨t, huV, rfl⟩, rfl⟩
        · refine Finset.sum_nbij'
            (fun U => (insert (some none) (U.image (Option.some ∘ Option.some))).map eqv.toEmbedding)
            (fun V => (Finset.univ : Finset τ).filter (fun t => eqv (some (some t)) ∈ V))
            (fun U hU => ?_) (fun V hV => ?_) (fun U hU => ?_) (fun V hV => ?_) (fun U _ => rfl)
          · simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_insert, Finset.mem_image, Function.comp_apply, Equiv.toEmbedding_apply] at hU ⊢
            refine ⟨fun e => ?_, ?_⟩
            · by_cases he : e.1 = e₀
              · have he' : e = e₀_sub := Subtype.ext he
                subst he'
                constructor
                · rintro ⟨x, hx, heqv⟩
                  have hxeq : x = none := eqv.injective heqv
                  subst hxeq
                  rcases hx with h | ⟨_, _, h⟩ <;> simp at h
                · intro hnot; exact (hnot ⟨some none, Or.inl rfl, rfl⟩).elim
              · let e' : { e // e ∈ S' } := ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
                have hf : (∃ x, (x = some none ∨ ∃ t ∈ U, some (some t) = x) ∧ eqv x = (e, false)) ↔
                    (e', false) ∈ U := by
                  constructor
                  · rintro ⟨x, hx, heqv⟩
                    have hxeq : x = some (some (e', false)) := eqv.injective (by simpa [eqv, e'] using heqv)
                    subst hxeq
                    rcases hx with h | ⟨t, htU, ht⟩
                    · simp at h
                    · exact (Option.some_injective _ (Option.some_injective _ ht)) ▸ htU
                  · intro hmem; exact ⟨some (some (e', false)), Or.inr ⟨(e', false), hmem, rfl⟩, rfl⟩
                have ht' : (∃ x, (x = some none ∨ ∃ t ∈ U, some (some t) = x) ∧ eqv x = (e, true)) ↔
                    (e', true) ∈ U := by
                  constructor
                  · rintro ⟨x, hx, heqv⟩
                    have hxeq : x = some (some (e', true)) := eqv.injective (by simpa [eqv, e'] using heqv)
                    subst hxeq
                    rcases hx with h | ⟨t, htU, ht⟩
                    · simp at h
                    · exact (Option.some_injective _ (Option.some_injective _ ht)) ▸ htU
                  · intro hmem; exact ⟨some (some (e', true)), Or.inr ⟨(e', true), hmem, rfl⟩, rfl⟩
                rw [hf, ht']; exact hU e'
            · rintro ⟨x, hx, heqv⟩
              have hxeq : x = none := eqv.injective heqv
              subst hxeq
              rcases hx with h | ⟨_, _, h⟩ <;> simp at h
          · simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
            intro e'; exact hV.1 ⟨e'.1, Finset.mem_of_mem_erase e'.2⟩
          · ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_insert, Finset.mem_image, Function.comp_apply, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨x, hx, heqv⟩
              have hxeq : x = some (some t) := eqv.injective heqv
              subst hxeq
              rcases hx with h | ⟨t', ht'U, ht'⟩
              · simp at h
              · exact (Option.some_injective _ (Option.some_injective _ ht')) ▸ ht'U
            · intro htU; exact ⟨some (some t), Or.inr ⟨t, htU, rfl⟩, rfl⟩
          · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hV
            ext u
            simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨x, rfl | ⟨t, htV, rfl⟩, rfl⟩
              · exact not_not.mp (mt (hV.1 e₀_sub).mpr hV.2)
              · exact htV
            · intro huV
              rcases eqv.surjective u with ⟨x, rfl⟩
              rcases x with _ | (_ | t)
              · exfalso; exact hV.2 huV
              · exact ⟨some none, Or.inl rfl, rfl⟩
              · exact ⟨some (some t), Or.inr ⟨t, huV, rfl⟩, rfl⟩
      rw [hlhs, ← hrhs]
      exact hih
  -- Step 4: Instantiate hcontract_ind on E with L = ∏ e ∈ E, p(e)^{-2 p(e)}!
  let L₀ : ℝ := ∏ e ∈ E, (p e.1 e.2) ^ (-(2 * p e.1 e.2))
  have hL₀_pos : 0 < L₀ := Finset.prod_pos fun e he => by
    have hpe : 0 < p e.1 e.2 := (Finset.mem_filter.mp he).2
    exact Real.rpow_pos_of_pos hpe _
  have hbound₀ : ∀ x : ({ e // e ∈ E } × Bool) → ℝ, (∀ u, 0 < x u) →
      L₀ * (∏ e : { e // e ∈ E }, x (e, false) ^ p e.1.1 e.1.2 * x (e, true) ^ (1 - p e.1.1 e.1.2)) ≤
        evalMAReal c₀ x := by
    intro x hx
    refine (le_of_eq ?_).trans (hc₀_lower x hx)
    dsimp [L₀]
    rw [← Finset.prod_attach E (fun e => (p e.1 e.2) ^ (-(2 * p e.1 e.2)))]
    change (∏ e ∈ E.attach, (p e.1.1 e.1.2) ^ (-(2 * p e.1.1 e.1.2))) *
      (∏ e ∈ E.attach, x (e, false) ^ p e.1.1 e.1.2 * x (e, true) ^ (1 - p e.1.1 e.1.2)) =
      ∏ e ∈ E.attach, (p e.1.1 e.1.2) ^ (-(2 * p e.1.1 e.1.2)) *
        x (e, false) ^ p e.1.1 e.1.2 * x (e, true) ^ (1 - p e.1.1 e.1.2)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => by ring
  have hmain := hcontract_ind E.card E rfl (fun (e : Fin n × Fin n) => p e.1 e.2)
    (fun (e : Fin n × Fin n) he => (Finset.mem_filter.mp he).2)
    (fun (e : Fin n × Fin n) _ => hp_le1 e.1 e.2)
    c₀ hc₀_nn hc₀_stable L₀ hL₀_pos hbound₀
  -- Step 5: Simplify LHS to ∏ e ∈ E, (1 - p e)^{1 - p e} / (p e)^{p e} and bound RHS by perm B!
  have hlhs_eq : L₀ * (∏ e ∈ E, (p e.1 e.2) ^ (p e.1 e.2) * (1 - p e.1 e.2) ^ (1 - p e.1 e.2)) =
      ∏ e ∈ E, (1 - p e.1 e.2) ^ (1 - p e.1 e.2) / (p e.1 e.2) ^ (p e.1 e.2) := by
    dsimp [L₀]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    have hpe : 0 < p e.1 e.2 := (Finset.mem_filter.mp he).2
    have hpow : (p e.1 e.2) ^ (-(2 * p e.1 e.2)) * (p e.1 e.2) ^ (p e.1 e.2) =
        ((p e.1 e.2) ^ (p e.1 e.2))⁻¹ := by
      rw [← Real.rpow_add hpe, ← Real.rpow_neg hpe.le]; congr 1; ring
    rw [← mul_assoc, hpow, inv_mul_eq_div]
  have hrhs_le : ∑ U ∈ (Finset.univ : Finset (Finset σ₀)).filter
        (fun U => ∀ e : { e // e ∈ E }, ((e, false) ∈ U ↔ (e, true) ∉ U)), c₀ U ≤ perm B := by
    set F_diag := (Finset.univ : Finset (Finset σ₀)).filter
      (fun U => (∀ e : { e // e ∈ E }, ((e, false) ∈ U ↔ (e, true) ∉ U)) ∧ isInitMonomial U)
    have hsum_eq : ∑ U ∈ (Finset.univ : Finset (Finset σ₀)).filter
          (fun U => ∀ e : { e // e ∈ E }, ((e, false) ∈ U ↔ (e, true) ∉ U)), c₀ U =
        (F_diag.card : ℝ) := by
      calc
        _ = ∑ U ∈ F_diag, (1 : ℝ) := by
            conv_rhs =>
              rw [show F_diag = ((Finset.univ : Finset (Finset σ₀)).filter
                (fun U => ∀ e : { e // e ∈ E }, ((e, false) ∈ U ↔ (e, true) ∉ U))).filter
                isInitMonomial by ext U; simp [F_diag]]
              rw [Finset.sum_filter]
        _ = (F_diag.card : ℝ) := by simp
    rw [hsum_eq]
    -- Inject F_diag into { σ : Equiv.Perm (Fin n) // ∀ i, (i, σ i) ∈ E }!
    set P_E := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, (i, σ i) ∈ E)
    have hcard_le : F_diag.card ≤ P_E.card := by
      -- Map each U ∈ F_diag to its permutation σ : Fin n → Fin n defined by ((i, σ i), false) ∈ U!
      have huniq_row : ∀ U ∈ F_diag, ∀ i : Fin n, ∃! j : Fin n,
          ∃ h : (i, j) ∈ E, ((⟨(i, j), h⟩, false) : σ₀) ∈ U := by
        intro U hU i
        have hrow1 := (Finset.mem_filter.mp hU).2.2.1 i
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hrow1
        have he_mem : e ∈ (rowSet i).filter (fun e => (e, false) ∈ U) := by
          rw [he]; exact Finset.mem_singleton_self e
        rcases Finset.mem_filter.mp he_mem with ⟨he_row, he_U⟩
        have hei : e.1.1 = i := (Finset.mem_filter.mp he_row).2
        have hpair : (i, e.1.2) = e.1 := Prod.ext hei.symm rfl
        have hE_mem : (i, e.1.2) ∈ E := hpair ▸ e.2
        refine ⟨e.1.2, ⟨hE_mem, ?_⟩, fun j ⟨hjE, hjU⟩ => ?_⟩
        · have heq : (⟨(i, e.1.2), hE_mem⟩ : { e // e ∈ E }) = e := Subtype.ext hpair
          rwa [heq]
        · have hj_mem : (⟨(i, j), hjE⟩ : { e // e ∈ E }) ∈ (rowSet i).filter (fun e => (e, false) ∈ U) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hjU⟩
          rw [he, Finset.mem_singleton] at hj_mem
          exact congrArg (fun x : { e // e ∈ E } => x.1.2) hj_mem
      have huniq_col : ∀ U ∈ F_diag, ∀ j : Fin n, ∃! i : Fin n,
          ∃ h : (i, j) ∈ E, ((⟨(i, j), h⟩, false) : σ₀) ∈ U := by
        intro U hU j
        have hxor := (Finset.mem_filter.mp hU).2.1
        have hcol1 := (Finset.mem_filter.mp hU).2.2.2 j
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcol1
        have he_mem : e ∈ (colSet j).filter (fun e => (e, true) ∉ U) := by
          rw [he]; exact Finset.mem_singleton_self e
        rcases Finset.mem_filter.mp he_mem with ⟨he_col, he_notU⟩
        have hej : e.1.2 = j := (Finset.mem_filter.mp he_col).2
        have hpair : (e.1.1, j) = e.1 := Prod.ext rfl hej.symm
        have hE_mem : (e.1.1, j) ∈ E := hpair ▸ e.2
        have he_false : (e, false) ∈ U := (hxor e).mpr he_notU
        refine ⟨e.1.1, ⟨hE_mem, ?_⟩, fun i ⟨hiE, hiU⟩ => ?_⟩
        · have heq : (⟨(e.1.1, j), hE_mem⟩ : { e // e ∈ E }) = e := Subtype.ext hpair
          rwa [heq]
        · have hi_notU : ((⟨(i, j), hiE⟩, true) : σ₀) ∉ U := (hxor ⟨(i, j), hiE⟩).mp hiU
          have hi_mem : (⟨(i, j), hiE⟩ : { e // e ∈ E }) ∈ (colSet j).filter (fun e => (e, true) ∉ U) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hi_notU⟩
          rw [he, Finset.mem_singleton] at hi_mem
          exact congrArg (fun x : { e // e ∈ E } => x.1.1) hi_mem
      let toPerm : (U : Finset σ₀) → U ∈ F_diag → Equiv.Perm (Fin n) := fun U hU =>
        Equiv.ofBijective (fun i => Classical.choose (huniq_row U hU i))
          ⟨fun i₁ i₂ heq => by
            have h1 := (Classical.choose_spec (huniq_row U hU i₁)).1
            have h2 := (Classical.choose_spec (huniq_row U hU i₂)).1
            set j := Classical.choose (huniq_row U hU i₁)
            dsimp only at heq
            rw [← heq] at h2
            obtain ⟨i₀, _, hi₀⟩ := huniq_col U hU j
            exact (hi₀ i₁ h1).trans (hi₀ i₂ h2).symm,
           fun j => by
            obtain ⟨i, hi, _⟩ := huniq_col U hU j
            exact ⟨i, ((Classical.choose_spec (huniq_row U hU i)).2 j hi).symm⟩⟩
      refine Finset.card_le_card_of_injOn (fun U => if h : U ∈ F_diag then toPerm U h else 1) ?_ ?_
      · intro U hU
        rw [Finset.mem_coe] at hU ⊢
        simp only [hU, ↓reduceDIte, P_E, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        exact (Classical.choose_spec (huniq_row U hU i)).1.1
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [Finset.mem_coe] at hU₁ hU₂
        simp only [hU₁, hU₂, ↓reduceDIte] at heq
        have hxor1 := (Finset.mem_filter.mp hU₁).2.1
        have hxor2 := (Finset.mem_filter.mp hU₂).2.1
        have hfalse_iff : ∀ e : { e // e ∈ E }, (e, false) ∈ U₁ ↔ (e, false) ∈ U₂ := by
          intro ⟨⟨i, j⟩, heE⟩
          have h1 : ((⟨(i, j), heE⟩, false) : σ₀) ∈ U₁ ↔ (toPerm U₁ hU₁) i = j := by
            constructor
            · intro hm; exact ((Classical.choose_spec (huniq_row U₁ hU₁ i)).2 j ⟨heE, hm⟩).symm
            · intro hj
              have hsp := (Classical.choose_spec (huniq_row U₁ hU₁ i)).1
              have hj' : Classical.choose (huniq_row U₁ hU₁ i) = j := hj
              have : (⟨(i, Classical.choose (huniq_row U₁ hU₁ i)), hsp.1⟩ : { e // e ∈ E }) =
                  ⟨(i, j), heE⟩ := Subtype.ext (Prod.ext rfl hj')
              rw [← this]; exact hsp.2
          have h2 : ((⟨(i, j), heE⟩, false) : σ₀) ∈ U₂ ↔ (toPerm U₂ hU₂) i = j := by
            constructor
            · intro hm; exact ((Classical.choose_spec (huniq_row U₂ hU₂ i)).2 j ⟨heE, hm⟩).symm
            · intro hj
              have hsp := (Classical.choose_spec (huniq_row U₂ hU₂ i)).1
              have hj' : Classical.choose (huniq_row U₂ hU₂ i) = j := hj
              have : (⟨(i, Classical.choose (huniq_row U₂ hU₂ i)), hsp.1⟩ : { e // e ∈ E }) =
                  ⟨(i, j), heE⟩ := Subtype.ext (Prod.ext rfl hj')
              rw [← this]; exact hsp.2
          rw [h1, h2, heq]
        ext ⟨e, b⟩
        cases b
        · exact hfalse_iff e
        · constructor
          · intro h1; by_contra h2
            exact ((hxor1 e).mp ((hfalse_iff e).mpr ((hxor2 e).mpr h2))) h1
          · intro h2; by_contra h1
            exact ((hxor2 e).mp ((hfalse_iff e).mp ((hxor1 e).mpr h1))) h2
    calc
      (F_diag.card : ℝ) ≤ (P_E.card : ℝ) := Nat.cast_le.mpr hcard_le
      _ = ∑ _σ ∈ P_E, (1 : ℝ) := by simp
      _ ≤ ∑ σ ∈ P_E, ∏ i : Fin n, B i (σ i) := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            have hEσ : ∀ i : Fin n, (i, σ i) ∈ E := (Finset.mem_filter.mp hσ).2
            calc
              (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
              _ ≤ ∏ i : Fin n, B i (σ i) :=
                  Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
                    hB_supp i (σ i) (Finset.mem_filter.mp (hEσ i)).2
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, B i (σ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun σ _ _ => Finset.prod_nonneg fun i _ => hB_nn i (σ i))
      _ = perm B := rfl
  rw [hprod_E, ← hlhs_eq]
  exact hmain.trans hrhs_le

/-- **Lemma 3.7 (`lem:gurvits-binary` — Logarithmic Form):**
    For every square `{0, 1}`-board `B` and every doubly stochastic matrix `p` supported on the
    `1`-entries of `B`,
    `Real.log (perm B) ≥ ∑ i, ∑ j, ((1 - p i j) * Real.log (1 - p i j) - p i j * Real.log (p i j))`. -/
theorem lemma_3_7_gurvits_binary {n : ℕ} (B p : Fin n → Fin n → ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j)
    (hB_supp : ∀ i j, 0 < p i j → 1 ≤ B i j)
    (hp_nn : ∀ i j, 0 ≤ p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1) :
    ∑ i : Fin n, ∑ j : Fin n,
        ((1 - p i j) * Real.log (1 - p i j) - p i j * Real.log (p i j)) ≤
      Real.log (perm B) := by
  have hp_le1 : ∀ i j, p i j ≤ 1 := fun i j => by
    have h := Finset.single_le_sum (f := fun j' => p i j') (fun j' _ => hp_nn i j') (Finset.mem_univ j)
    linarith [hp_row i]
  have hterm_pos : ∀ i j, 0 < (1 - p i j) ^ (1 - p i j) / (p i j) ^ (p i j) := by
    intro i j
    have hnum : 0 < (1 - p i j) ^ (1 - p i j) := by
      by_cases h1 : p i j = 1
      · rw [h1, sub_self, Real.rpow_zero]; norm_num
      · exact Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne (hp_le1 i j) h1)) _
    have hden : 0 < (p i j) ^ (p i j) := by
      by_cases h0 : p i j = 0
      · rw [h0, Real.rpow_zero]; norm_num
      · exact Real.rpow_pos_of_pos (lt_of_le_of_ne (hp_nn i j) (Ne.symm h0)) _
    exact div_pos hnum hden
  have hprod_pos : 0 < ∏ i : Fin n, ∏ j : Fin n,
      (1 - p i j) ^ (1 - p i j) / (p i j) ^ (p i j) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hterm_pos i j
  have hperm := gurvits_binary_perm_lower_bound B p hB_nn hB_supp hp_nn hp_row hp_col
  have hlog := Real.log_le_log hprod_pos hperm
  refine (le_of_eq ?_).trans hlog
  rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => hterm_pos i j).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_prod (fun j _ => (hterm_pos i j).ne')]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnum_ne : (1 - p i j) ^ (1 - p i j) ≠ 0 := by
    by_cases h1 : p i j = 1
    · rw [h1, sub_self, Real.rpow_zero]; norm_num
    · exact (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne (hp_le1 i j) h1)) _).ne'
  have hden_ne : (p i j) ^ (p i j) ≠ 0 := by
    by_cases h0 : p i j = 0
    · rw [h0, Real.rpow_zero]; norm_num
    · exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp_nn i j) (Ne.symm h0)) _).ne'
  rw [Real.log_div hnum_ne hden_ne]
  have h1 : Real.log ((1 - p i j) ^ (1 - p i j)) = (1 - p i j) * Real.log (1 - p i j) := by
    by_cases h1' : p i j = 1
    · rw [h1', sub_self, Real.rpow_zero, Real.log_one, zero_mul]
    · rw [Real.log_rpow (sub_pos.mpr (lt_of_le_of_ne (hp_le1 i j) h1'))]
  have h2 : Real.log ((p i j) ^ (p i j)) = p i j * Real.log (p i j) := by
    by_cases h0' : p i j = 0
    · rw [h0', Real.rpow_zero, Real.log_one, zero_mul]
    · rw [Real.log_rpow (lt_of_le_of_ne (hp_nn i j) (Ne.symm h0'))]
  rw [h1, h2]

/-! ### Part 3: Lemma 3.8 — Centered `2m`-th Trace-Moment Spectral Tail for Color Unions -/

/-- A zero-diagonal symmetric `{0, 1}`-matrix with every row sum at most `1` (the adjacency matrix
    of a partial matching on `Fin n`). -/
def IsPartialMatchingMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, A i i = 0) ∧
  (∀ i j, A i j = A j i) ∧
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
  (∀ i, ∑ j : Fin n, A i j ≤ 1)

lemma partialMatching_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPartialMatchingMatrix A) (i j : Fin n) : 0 ≤ A i j := by
  rcases hA.2.2.1 i j with h | h <;> linarith

lemma partialMatching_mul_nonneg_rowSum {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ A ∈ L, IsPartialMatchingMatrix A) :
    (∀ i j, 0 ≤ L.prod i j) ∧ (∀ i, ∑ j : Fin n, L.prod i j ≤ 1) := by
  induction L with
  | nil =>
    constructor
    · intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    · intro i; simp [Matrix.one_apply]
  | cons A L ih =>
    have hA : IsPartialMatchingMatrix A := hL A (by simp)
    have ⟨hnn, hrow⟩ := ih (fun B hB => hL B (by simp [hB]))
    constructor
    · intro i j
      rw [List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (partialMatching_nonneg hA i k) (hnn k j)
    · intro i
      simp_rw [List.prod_cons, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ k : Fin n, ∑ j : Fin n, A i k * L.prod k j
            = ∑ k : Fin n, A i k * ∑ j : Fin n, L.prod k j :=
              Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ k : Fin n, A i k * 1 :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hrow k) (partialMatching_nonneg hA i k)
        _ = ∑ k : Fin n, A i k := by simp
        _ ≤ 1 := hA.2.2.2 i

/-- Every product of partial-matching matrices has nonnegative entries and trace at most `n`. -/
theorem partialMatching_prod_trace_le {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ A ∈ L, IsPartialMatchingMatrix A) :
    |Matrix.trace L.prod| ≤ (n : ℝ) := by
  have ⟨hnn, hrow⟩ := partialMatching_mul_nonneg_rowSum L hL
  have htr_nn : 0 ≤ Matrix.trace L.prod :=
    Finset.sum_nonneg fun i _ => hnn i i
  rw [abs_of_nonneg htr_nn]
  calc
    Matrix.trace L.prod = ∑ i : Fin n, L.prod i i := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, L.prod i j :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => hnn i j) (Finset.mem_univ i)
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
    _ = (n : ℝ) := by simp

/-- Bernoulli(`p`) product probability weight on `ω : Fin R → Bool`. -/
def bernProb {R : ℕ} (p : ℝ) (ω : Fin R → Bool) : ℝ :=
  ∏ c : Fin R, if ω c then p else 1 - p

lemma bernProb_nonneg {R : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin R → Bool) :
    0 ≤ bernProb p ω :=
  Finset.prod_nonneg fun c _ => by split_ifs <;> linarith

lemma sum_bernProb {R : ℕ} (p : ℝ) : ∑ ω : Fin R → Bool, bernProb p ω = 1 := by
  unfold bernProb
  rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Factorization of product expectations over independent Bernoulli(`p`) coordinates. -/
lemma bern_expect_prod {R : ℕ} (p : ℝ) (f : Fin R → Bool → ℝ) :
    ∑ ω : Fin R → Bool, bernProb p ω * ∏ c : Fin R, f c (ω c) =
      ∏ c : Fin R, (p * f c true + (1 - p) * f c false) := by
  unfold bernProb
  have hcomb : ∀ ω : Fin R → Bool,
      (∏ c : Fin R, if ω c then p else 1 - p) * (∏ c : Fin R, f c (ω c)) =
        ∏ c : Fin R, (if ω c then p else 1 - p) * f c (ω c) := fun ω =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hcomb]
  rw [← Fintype.prod_sum (fun (c : Fin R) (b : Bool) => (if b then p else 1 - p) * f c b)]
  refine Finset.prod_congr rfl fun c _ => by simp

/-- Centered Bernoulli indicator `(1_{ω c} - p)`. -/
def centeredBern (p : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) - p

lemma centeredBern_moment_one (p : ℝ) :
    p * centeredBern p true + (1 - p) * centeredBern p false = 0 := by
  unfold centeredBern; simp; ring

/-- Sharp moment bound `|E[(ξ - p)^a]| ≤ p * (1 - p) ≤ p` for every `a ≥ 2` and `p ∈ [0, 1]`. -/
lemma abs_centeredBern_moment_le_p {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : ℕ} (ha : 2 ≤ a) :
    |p * centeredBern p true ^ a + (1 - p) * centeredBern p false ^ a| ≤ p := by
  have ht : centeredBern p true = 1 - p := by simp [centeredBern]
  have hf : centeredBern p false = -p := by simp [centeredBern]
  rw [ht, hf]
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hpow1 : |(1 - p) ^ a| ≤ (1 - p) ^ 2 := by
    rw [abs_pow, abs_of_nonneg h1mp_nn]
    exact pow_le_pow_of_le_one h1mp_nn (by linarith) ha
  have hpow2 : |(-p) ^ a| ≤ p ^ 2 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hp0]
    exact pow_le_pow_of_le_one hp0 hp1 ha
  calc
    |p * (1 - p) ^ a + (1 - p) * (-p) ^ a|
        ≤ |p * (1 - p) ^ a| + |(1 - p) * (-p) ^ a| := abs_add_le _ _
    _ = p * |(1 - p) ^ a| + (1 - p) * |(-p) ^ a| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1mp_nn]
    _ ≤ p * (1 - p) ^ 2 + (1 - p) * p ^ 2 := by nlinarith
    _ = p * (1 - p) := by ring
    _ ≤ p := by nlinarith

/-- Centered Bernoulli matrix sum `Y(ω) = ∑ c : Fin R, (1_{ω c} - p) • P c`. -/
def centeredColorSum {n R : ℕ} (P : Fin R → Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (ω : Fin R → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ c : Fin R, centeredBern p (ω c) • P c

/-- Expansion of `(∑ c, f c • P c)^k` as a sum over all words `w : Fin k → Fin R`. -/
lemma matrix_sum_pow_eq_sum_words {n R : ℕ} (P : Fin R → Matrix (Fin n) (Fin n) ℝ)
    (f : Fin R → ℝ) :
    ∀ k : ℕ, (∑ c : Fin R, f c • P c) ^ k =
      ∑ w : Fin k → Fin R, (∏ j : Fin k, f (w j)) • (List.ofFn (fun j : Fin k => P (w j))).prod := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, List.ofFn_zero, List.prod_nil,
      one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    -- Re-index (w : Fin k → Fin R, c : Fin R) to Fin.snoc w c : Fin (k + 1) → Fin R!
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij'
      (fun p : (Fin k → Fin R) × Fin R => Fin.snoc (α := fun _ => Fin R) p.1 p.2)
      (fun w : Fin (k + 1) → Fin R => (fun j : Fin k => w j.castSucc, w (Fin.last k)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p _ => by
        apply Prod.ext
        · funext j; simp [Fin.snoc]
        · exact Fin.snoc_last (α := fun _ => Fin R) p.2 p.1)
      (fun w _ => by
        funext i; refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last (α := fun _ => Fin R) (w (Fin.last k)) (fun j : Fin k => w j.castSucc)
        · intro j; simp [Fin.snoc])
      (fun p _ => ?_)
    have hprod_f : (∏ j : Fin (k + 1), f (Fin.snoc (α := fun _ => Fin R) p.1 p.2 j)) =
        (∏ j : Fin k, f (p.1 j)) * f p.2 := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => by simp [Fin.snoc]
      · simp [Fin.snoc]
    have hprod_M : (List.ofFn (fun j : Fin (k + 1) => P (Fin.snoc (α := fun _ => Fin R) p.1 p.2 j))).prod =
        (List.ofFn (fun j : Fin k => P (p.1 j))).prod * P p.2 := by
      rw [List.ofFn_succ', List.prod_concat]
      congr 1
      · congr 1; congr 1; funext j; simp [Fin.snoc]
      · simp [Fin.snoc]
    rw [hprod_f, hprod_M]

/-- **Centered `2m`-th Trace Moment Bound** (Lemma 3.8 core):
    For any `R` partial-matching matrices `P₁, ..., P_R` on `Fin n`, `1 ≤ r ≤ R`, `p = r / R`,
    and `m ≥ 1`,
    `E_Bern(p)[tr(Y^{2m})] ≤ n * m * (2 * m)^{2 * m} * r^m`. -/
theorem centered_2m_trace_moment_le {n R r m : ℕ}
    (P : Fin R → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ c, IsPartialMatchingMatrix (P c))
    (hr1 : 1 ≤ r) (hrR : r ≤ R) (hm : 1 ≤ m) :
    let p : ℝ := (r : ℝ) / (R : ℝ)
    ∑ ω : Fin R → Bool, bernProb p ω *
        Matrix.trace (centeredColorSum P p ω ^ (2 * m)) ≤
      (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m := by
  classical
  intro p
  have hR_pos : 0 < R := lt_of_lt_of_le (by omega) hrR
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (Nat.cast_pos.mpr hR_pos)]; exact_mod_cast hrR
  -- Expand tr(Y^{2m}) into sum over words w : Fin (2m) → Fin R
  have hexp : ∑ ω : Fin R → Bool, bernProb p ω *
        Matrix.trace (centeredColorSum P p ω ^ (2 * m)) =
      ∑ w : Fin (2 * m) → Fin R,
        (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
        Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod := by
    have htr_w : ∀ ω : Fin R → Bool,
        Matrix.trace (centeredColorSum P p ω ^ (2 * m)) =
          ∑ w : Fin (2 * m) → Fin R,
            (∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
            Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod := by
      intro ω
      unfold centeredColorSum
      rw [matrix_sum_pow_eq_sum_words P (fun c => centeredBern p (ω c)) (2 * m), Matrix.trace_sum]
      refine Finset.sum_congr rfl fun w _ => by rw [Matrix.trace_smul, smul_eq_mul]
    simp_rw [htr_w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hexp]
  -- Evaluate the Bernoulli expectation of each word w by grouping indices by color c ∈ Fin R!
  let mult (w : Fin (2 * m) → Fin R) (c : Fin R) : ℕ :=
    (Finset.univ.filter (fun j : Fin (2 * m) => w j = c)).card
  let supp (w : Fin (2 * m) → Fin R) : Finset (Fin R) :=
    Finset.univ.image w
  have hword_exp : ∀ w : Fin (2 * m) → Fin R,
      (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) =
        ∏ c ∈ supp w, (p * centeredBern p true ^ mult w c +
          (1 - p) * centeredBern p false ^ mult w c) := by
    intro w
    have hgroup : ∀ ω : Fin R → Bool,
        ∏ j : Fin (2 * m), centeredBern p (ω (w j)) =
          ∏ c : Fin R, centeredBern p (ω c) ^ mult w c := by
      intro ω
      rw [← Finset.prod_fiberwise_of_maps_to (g := w) (t := (Finset.univ : Finset (Fin R)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => w j = c),
          centeredBern p (ω (w j)) = centeredBern p (ω c) := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    simp_rw [hgroup]
    rw [bern_expect_prod p (fun c b => centeredBern p b ^ mult w c)]
    symm
    refine Finset.prod_subset (Finset.subset_univ (supp w)) fun c _ hc => ?_
    have hmc : mult w c = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; exact hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [hmc, pow_zero, pow_zero, mul_one, mul_one]; ring
  -- Words with some color of multiplicity 1 have expectation 0; surviving words have |supp w| ∈ [1, m]!
  set W_surv := (Finset.univ : Finset (Fin (2 * m) → Fin R)).filter
    (fun w => ∀ c ∈ supp w, 2 ≤ mult w c)
  have hsurv_card_bounds : ∀ w ∈ W_surv, 1 ≤ (supp w).card ∧ (supp w).card ≤ m := by
    intro w hw
    have hall : ∀ c ∈ supp w, 2 ≤ mult w c := (Finset.mem_filter.mp hw).2
    constructor
    · exact Finset.card_pos.mpr ⟨w ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    · have hsum_mult : ∑ c ∈ supp w, mult w c = 2 * m := by
        have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin (2 * m))))
          (t := supp w) (g := w)
        have hfilt : (Finset.univ : Finset (Fin (2 * m))).filter (fun j => w j ∈ supp w) = Finset.univ := by
          ext j; simp [supp]
        rw [hfilt, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have h2le : 2 * (supp w).card ≤ ∑ c ∈ supp w, mult w c := by
        calc
          2 * (supp w).card = ∑ _c ∈ supp w, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ c ∈ supp w, mult w c := Finset.sum_le_sum fun c hc => hall c hc
      omega
  have hzero_nonsurv : ∀ w : Fin (2 * m) → Fin R, w ∉ W_surv →
      (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) = 0 := by
    intro w hw
    rw [hword_exp w]
    simp only [W_surv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hw
    obtain ⟨c₀, hc₀, hlt2⟩ := hw
    have hpos : 1 ≤ mult w c₀ := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc₀
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hm1 : mult w c₀ = 1 := by omega
    refine Finset.prod_eq_zero hc₀ ?_
    rw [hm1, pow_one, pow_one, centeredBern_moment_one]
  -- Drop nonsurviving words, take absolute values, and group by k = (supp w).card ∈ Finset.Icc 1 m!
  have hdrop : ∑ w : Fin (2 * m) → Fin R,
        (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
        Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod =
      ∑ w ∈ W_surv,
        (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
        Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod := by
    symm
    refine Finset.sum_subset (Finset.subset_univ W_surv) fun w _ hw => ?_
    rw [hzero_nonsurv w hw, zero_mul]
  rw [hdrop]
  -- Bound each surviving word by p^{|supp w|} * n
  have hword_bound : ∀ w ∈ W_surv,
      (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
        Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod ≤
      (n : ℝ) * p ^ (supp w).card := by
    intro w hw
    have hall : ∀ c ∈ supp w, 2 ≤ mult w c := (Finset.mem_filter.mp hw).2
    have htr : |Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod| ≤ (n : ℝ) :=
      partialMatching_prod_trace_le _ (fun A hA => by
        rw [List.mem_ofFn] at hA; obtain ⟨j, rfl⟩ := hA; exact hP (w j))
    have hexp_abs : |∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))| ≤
        p ^ (supp w).card := by
      rw [hword_exp w, Finset.abs_prod]
      calc
        ∏ c ∈ supp w, |p * centeredBern p true ^ mult w c +
            (1 - p) * centeredBern p false ^ mult w c|
            ≤ ∏ _c ∈ supp w, p :=
              Finset.prod_le_prod₀ (fun c _ => abs_nonneg _)
                (fun c hc => abs_centeredBern_moment_le_p hp0 hp1 (hall c hc))
        _ = p ^ (supp w).card := by rw [Finset.prod_const]
    calc
      _ ≤ |(∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
            Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod| := le_abs_self _
      _ = |∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))| *
            |Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod| := abs_mul _ _
      _ ≤ p ^ (supp w).card * (n : ℝ) :=
            mul_le_mul hexp_abs htr (abs_nonneg _) (pow_nonneg hp0 _)
      _ = (n : ℝ) * p ^ (supp w).card := mul_comm _ _
  -- Count words w with (supp w).card = k: at most R^k * k^{2m} ≤ R^k * (2m)^{2m}!
  have hcount_k : ∀ k ∈ Finset.Icc 1 m,
      (W_surv.filter (fun w => (supp w).card = k)).card ≤ R ^ k * (2 * m) ^ (2 * m) := by
    intro k hk
    have hk_le : k ≤ 2 * m := by
      have := (Finset.mem_Icc.mp hk).2; omega
    -- Every word w with |supp w| = k factors as `fun j => tuple (pat j)` for some
    -- `tuple : Fin k → Fin R` (enumerating supp w) and `pat : Fin (2m) → Fin k`!
    let allPairs := (Finset.univ : Finset ((Fin k → Fin R) × (Fin (2 * m) → Fin k)))
    have hsub : W_surv.filter (fun w => (supp w).card = k) ⊆
        allPairs.image (fun q => fun j => q.1 (q.2 j)) := by
      intro w hw
      have hcard_k : (supp w).card = k := (Finset.mem_filter.mp hw).2
      let eqv : Fin k ≃ { c // c ∈ supp w } :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_k])).symm
      let tuple : Fin k → Fin R := fun i => (eqv i).1
      let pat : Fin (2 * m) → Fin k := fun j =>
        eqv.symm ⟨w j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      refine Finset.mem_image.mpr ⟨(tuple, pat), Finset.mem_univ _, ?_⟩
      funext j; dsimp [tuple, pat]; simp
    calc
      (W_surv.filter (fun w => (supp w).card = k)).card
          ≤ (allPairs.image (fun q => fun j => q.1 (q.2 j))).card := Finset.card_le_card hsub
      _ ≤ allPairs.card := Finset.card_image_le
      _ = R ^ k * k ^ (2 * m) := by simp [allPairs]
      _ ≤ R ^ k * (2 * m) ^ (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk_le _)
  -- Sum over k ∈ Finset.Icc 1 m!
  calc
    ∑ w ∈ W_surv,
        (∑ ω : Fin R → Bool, bernProb p ω * ∏ j : Fin (2 * m), centeredBern p (ω (w j))) *
        Matrix.trace (List.ofFn (fun j : Fin (2 * m) => P (w j))).prod
        ≤ ∑ w ∈ W_surv, (n : ℝ) * p ^ (supp w).card := Finset.sum_le_sum hword_bound
    _ = ∑ k ∈ Finset.Icc 1 m, ∑ w ∈ W_surv.filter (fun w => (supp w).card = k),
          (n : ℝ) * p ^ (supp w).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => (supp w).card) (t := Finset.Icc 1 m)
          (fun w hw => Finset.mem_Icc.mpr (hsurv_card_bounds w hw))]
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (n : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hcongr : ∑ w ∈ W_surv.filter (fun w => (supp w).card = k),
            (n : ℝ) * p ^ (supp w).card =
            ((W_surv.filter (fun w => (supp w).card = k)).card : ℝ) * ((n : ℝ) * p ^ k) := by
          rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcntR : ((W_surv.filter (fun w => (supp w).card = k)).card : ℝ) ≤
            (R : ℝ) ^ k * ((2 * m : ℕ) : ℝ) ^ (2 * m) := by
          exact_mod_cast hcount_k k hk
        have hRp : (R : ℝ) ^ k * p ^ k = (r : ℝ) ^ k := by
          rw [← mul_pow]; dsimp [p]
          rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR_pos))]
        have hrk_le : (r : ℝ) ^ k ≤ (r : ℝ) ^ m :=
          pow_le_pow_right₀ (by exact_mod_cast hr1) (Finset.mem_Icc.mp hk).2
        calc
          ((W_surv.filter (fun w => (supp w).card = k)).card : ℝ) * ((n : ℝ) * p ^ k)
              ≤ ((R : ℝ) ^ k * ((2 * m : ℕ) : ℝ) ^ (2 * m)) * ((n : ℝ) * p ^ k) :=
                mul_le_mul_of_nonneg_right hcntR (by positivity)
          _ = (n : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * ((R : ℝ) ^ k * p ^ k) := by ring
          _ = (n : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ k := by rw [hRp]
          _ ≤ (n : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left hrk_le (by positivity)
    _ = (m : ℝ) * ((n : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m) := by
        rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
    _ = (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m := by ring

/-- Exact Binomial mode lower bound: for `p = r / R` (`0 ≤ r ≤ R`, `R ≥ 1`), the mode `k = r`
    maximizes `ℙ(Bin(R, r/R) = k)` over `0 ≤ k ≤ R`, hence `ℙ(Bin(R, r/R) = r) ≥ 1 / (R + 1)`. -/
theorem binomial_mode_ge {R r : ℕ} (hR : 1 ≤ R) (hrR : r ≤ R) :
    let p : ℝ := (r : ℝ) / (R : ℝ)
    1 / ((R : ℝ) + 1) ≤
      ∑ ω ∈ (Finset.univ : Finset (Fin R → Bool)).filter
        (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = r),
        bernProb p ω := by
  classical
  intro p
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hR_pos]; exact_mod_cast hrR
  -- Define prob(k) = ∑_{count ω = k} bernProb p ω = C(R, k) * p^k * (1 - p)^{R - k}
  let prob (k : ℕ) : ℝ :=
    ∑ ω ∈ (Finset.univ : Finset (Fin R → Bool)).filter
      (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = k),
      bernProb p ω
  have hprob_eq : ∀ k ≤ R, prob k = (Nat.choose R k : ℝ) * p ^ k * (1 - p) ^ (R - k) := by
    intro k hk
    have hconst : ∀ ω ∈ (Finset.univ : Finset (Fin R → Bool)).filter
        (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = k),
        bernProb p ω = p ^ k * (1 - p) ^ (R - k) := by
      intro ω hω
      have hcard : (Finset.univ.filter (fun c : Fin R => ω c = true)).card = k :=
        (Finset.mem_filter.mp hω).2
      unfold bernProb
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin R => ω c = true)]
      have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin R => ω c = true),
          (if ω c then p else 1 - p) = p ^ k := by
        rw [Finset.prod_congr rfl (g := fun _ => p) (fun c hc => by simp [(Finset.mem_filter.mp hc).2]),
          Finset.prod_const, hcard]
      have hcard2 : (Finset.univ.filter (fun c : Fin R => ¬(ω c = true))).card = R - k := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin R))) (p := fun c => ω c = true)
        rw [Finset.card_univ, Fintype.card_fin, hcard] at htot
        omega
      have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin R => ¬(ω c = true)),
          (if ω c then p else 1 - p) = (1 - p) ^ (R - k) := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - p) (fun c hc => by simp [(Finset.mem_filter.mp hc).2]),
          Finset.prod_const, hcard2]
      rw [h1, h2]
    have hcount : ((Finset.univ : Finset (Fin R → Bool)).filter
        (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = k)).card = Nat.choose R k := by
      have hbij : ((Finset.univ : Finset (Fin R → Bool)).filter
          (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = k)).card =
          (Finset.powersetCard k (Finset.univ : Finset (Fin R))).card := by
        refine Finset.card_nbij'
          (fun ω => Finset.univ.filter (fun c => ω c = true))
          (fun S c => decide (c ∈ S))
          (fun ω hω => Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2⟩))
          (fun S hS => by
            simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have hset : Finset.univ.filter (fun c : Fin R => decide (c ∈ S) = true) = S := by
              ext c; simp
            rw [hset, hS.2])
          (fun ω _ => by funext c; cases h : ω c <;> simp [h])
          (fun S _ => by ext c; simp)
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    dsimp [prob]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcount, mul_assoc]
  -- Show prob k ≤ prob r for all k ≤ R via monotonicity up to r and antitone after r!
  have hstep_up : ∀ k < r, prob k ≤ prob (k + 1) := by
    intro k hk
    rw [hprob_eq k (by omega), hprob_eq (k + 1) (by omega)]
    have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose R (k + 1) : ℝ) =
        ((R - k : ℕ) : ℝ) * (Nat.choose R k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq R k
      have hnat' : (k + 1) * Nat.choose R (k + 1) = (R - k) * Nat.choose R k := by
        linarith
      exact_mod_cast hnat'
    have hsub : R - k = (R - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ (1 - p), pow_succ p]
    -- Compare C(R, k) * p^k * (1-p)^{R-k-1} * (1 - p) vs C(R, k+1) * p^k * p * (1-p)^{R-k-1}
    -- Multiply both sides by (k + 1) > 0:
    -- LHS * (k + 1) = C(R, k) * p^k * (1-p)^{R-k-1} * ((k + 1) * (1 - p))
    -- RHS * (k + 1) = C(R, k) * p^k * (1-p)^{R-k-1} * ((R - k) * p)
    -- And (R - k) * p - (k + 1) * (1 - p) = (R - k)*(r/R) - (k + 1)*(R - r)/R = (r - k - 1) ≥ 0!
    have hdiff : ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ ((R - k : ℕ) : ℝ) * p := by
      have hRk : ((R - k : ℕ) : ℝ) = (R : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [hRk]; dsimp [p]
      have hnum : ((k : ℝ) + 1) * ((R : ℝ) - (r : ℝ)) ≤ ((R : ℝ) - (k : ℝ)) * (r : ℝ) := by
        have hkr : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hk
        nlinarith
      rw [show (1 : ℝ) - (r : ℝ) / (R : ℝ) = ((R : ℝ) - (r : ℝ)) / (R : ℝ) by field_simp]
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hR_pos.le
    have hmul : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R k : ℝ) * p ^ k * ((1 - p) ^ (R - (k + 1)) * (1 - p))) ≤
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose R (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (R - (k + 1))) := by
      have hl : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R k : ℝ) * p ^ k * ((1 - p) ^ (R - (k + 1)) * (1 - p))) =
          ((Nat.choose R k : ℝ) * p ^ k * (1 - p) ^ (R - (k + 1))) * (((k + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      have hr : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (R - (k + 1))) =
          ((Nat.choose R k : ℝ) * p ^ k * (1 - p) ^ (R - (k + 1))) * (((R - k : ℕ) : ℝ) * p) := by
        calc
          _ = (((k + 1 : ℕ) : ℝ) * (Nat.choose R (k + 1) : ℝ)) * (p ^ k * p * (1 - p) ^ (R - (k + 1))) := by ring
          _ = (((R - k : ℕ) : ℝ) * (Nat.choose R k : ℝ)) * (p ^ k * p * (1 - p) ^ (R - (k + 1))) := by rw [hchoose]
          _ = _ := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hstep_dn : ∀ k, r ≤ k → k < R → prob (k + 1) ≤ prob k := by
    intro k hkr hkR
    rw [hprob_eq k (by omega), hprob_eq (k + 1) (by omega)]
    have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose R (k + 1) : ℝ) =
        ((R - k : ℕ) : ℝ) * (Nat.choose R k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq R k
      have hnat' : (k + 1) * Nat.choose R (k + 1) = (R - k) * Nat.choose R k := by
        linarith
      exact_mod_cast hnat'
    have hsub : R - k = (R - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ (1 - p), pow_succ p]
    have hdiff : ((R - k : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := by
      have hRk : ((R - k : ℕ) : ℝ) = (R : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [hRk]; dsimp [p]
      have hnum : ((R : ℝ) - (k : ℝ)) * (r : ℝ) ≤ ((k : ℝ) + 1) * ((R : ℝ) - (r : ℝ)) := by
        have hkr' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
        nlinarith
      rw [show (1 : ℝ) - (r : ℝ) / (R : ℝ) = ((R : ℝ) - (r : ℝ)) / (R : ℝ) by field_simp]
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hR_pos.le
    have hmul : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (R - (k + 1))) ≤
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose R k : ℝ) * p ^ k * ((1 - p) ^ (R - (k + 1)) * (1 - p))) := by
      have hl : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (R - (k + 1))) =
          ((Nat.choose R k : ℝ) * p ^ k * (1 - p) ^ (R - (k + 1))) * (((R - k : ℕ) : ℝ) * p) := by
        calc
          _ = (((k + 1 : ℕ) : ℝ) * (Nat.choose R (k + 1) : ℝ)) * (p ^ k * p * (1 - p) ^ (R - (k + 1))) := by ring
          _ = (((R - k : ℕ) : ℝ) * (Nat.choose R k : ℝ)) * (p ^ k * p * (1 - p) ^ (R - (k + 1))) := by rw [hchoose]
          _ = _ := by ring
      have hr : ((k + 1 : ℕ) : ℝ) * ((Nat.choose R k : ℝ) * p ^ k * ((1 - p) ^ (R - (k + 1)) * (1 - p))) =
          ((Nat.choose R k : ℝ) * p ^ k * (1 - p) ^ (R - (k + 1))) * (((k + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hmode : ∀ k ≤ R, prob k ≤ prob r := by
    have hup : ∀ d k, k + d ≤ r → prob k ≤ prob (k + d) := by
      intro d; induction d with
      | zero => intro k _; simp
      | succ d ih => intro k hk; exact (ih k (by omega)).trans (hstep_up (k + d) (by omega))
    have hdn : ∀ d k, r ≤ k → k + d ≤ R → prob (k + d) ≤ prob k := by
      intro d; induction d with
      | zero => intro k _ _; simp
      | succ d ih => intro k hkr hkR; exact (hstep_dn (k + d) (by omega) (by omega)).trans (ih k hkr (by omega))
    intro k hk
    rcases le_total k r with hkr | hrk
    · have := hup (r - k) k (by omega)
      rwa [Nat.add_sub_of_le hkr] at this
    · have := hdn (k - r) r le_rfl (by omega)
      rwa [Nat.add_sub_of_le hrk] at this
  -- Total probability sums to 1 over k ∈ Finset.range (R + 1)!
  have hsum_prob : ∑ k ∈ Finset.range (R + 1), prob k = 1 := by
    rw [← sum_bernProb (R := R) p]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : Fin R → Bool => (Finset.univ.filter (fun c => ω c = true)).card)
      (t := Finset.range (R + 1))
      (fun ω _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        calc
          (Finset.univ.filter (fun c : Fin R => ω c = true)).card
              ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
          _ = R := by simp)))]
  have hle_sum : 1 ≤ ((R : ℝ) + 1) * prob r := by
    calc
      (1 : ℝ) = ∑ k ∈ Finset.range (R + 1), prob k := hsum_prob.symm
      _ ≤ ∑ _k ∈ Finset.range (R + 1), prob r :=
          Finset.sum_le_sum fun k hk => hmode k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = ((R + 1 : ℕ) : ℝ) * prob r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((R : ℝ) + 1) * prob r := by push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 3.8 (Exact Finite Spectral Tail for Uniform `r`-Subsets of Partial Matchings):**
    For any `R` partial-matching matrices `P₁, ..., P_R` on `Fin n`, `1 ≤ r ≤ R`, host sum
    `G_host = ∑ c, P c`, integer `m ≥ 1`, and threshold `t > 0`, the uniform probability over
    all `r`-subsets `S ⊆ Fin R` that `‖(∑ c ∈ S, P c) - (r / R) • G_host‖ > t` is at most
    `(R + 1) * n * m * (2 * m)^{2 * m} * r^m / t^{2 * m}`. -/
theorem centered_2m_spectral_tail_finite {n R r m : ℕ}
    (P : Fin R → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ c, IsPartialMatchingMatrix (P c))
    (hr1 : 1 ≤ r) (hrR : r ≤ R) (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    let G_host : Matrix (Fin n) (Fin n) ℝ := ∑ c : Fin R, P c
    let Ω_r : Finset (Finset (Fin R)) := Finset.powersetCard r (Finset.univ : Finset (Fin R))
    let bad : Finset (Finset (Fin R)) := Ω_r.filter (fun S =>
      t < matOpNorm ((∑ c ∈ S, P c) - ((r : ℝ) / (R : ℝ)) • G_host))
    (bad.card : ℝ) / (Ω_r.card : ℝ) ≤
      ((R : ℝ) + 1) * (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m /
        t ^ (2 * m) := by
  classical
  intro G_host Ω_r bad
  set p : ℝ := (r : ℝ) / (R : ℝ)
  have hR1 : 1 ≤ R := le_trans hr1 hrR
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hR_pos]; exact_mod_cast hrR
  -- Step 1: Under Bernoulli(p), Markov on matOpNorm (Y(ω))^{2m} ≤ tr(Y(ω)^{2m})!
  have hY_herm : ∀ ω : Fin R → Bool, (centeredColorSum P p ω).IsHermitian := by
    intro ω
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, centeredColorSum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => by rw [(hP c).2.1 j i]
  set B_bern := (Finset.univ : Finset (Fin R → Bool)).filter
    (fun ω => t < matOpNorm (centeredColorSum P p ω))
  have hmarkov : ∑ ω ∈ B_bern, bernProb p ω ≤
      (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m / t ^ (2 * m) := by
    have h1 : t ^ (2 * m) * ∑ ω ∈ B_bern, bernProb p ω ≤
        ∑ ω : Fin R → Bool, bernProb p ω * Matrix.trace (centeredColorSum P p ω ^ (2 * m)) := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ B_bern, t ^ (2 * m) * bernProb p ω
            ≤ ∑ ω ∈ B_bern, bernProb p ω * Matrix.trace (centeredColorSum P p ω ^ (2 * m)) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              have hgt : t < matOpNorm (centeredColorSum P p ω) := (Finset.mem_filter.mp hω).2
              have hpow : t ^ (2 * m) ≤ matOpNorm (centeredColorSum P p ω) ^ (2 * m) :=
                pow_le_pow_left₀ ht.le hgt.le (2 * m)
              have htr := matOpNorm_pow_two_mul_le_trace (centeredColorSum P p ω) (hY_herm ω) hm
              rw [mul_comm (t ^ (2 * m))]
              exact mul_le_mul_of_nonneg_left (hpow.trans htr) (bernProb_nonneg hp0 hp1 ω)
        _ ≤ ∑ ω : Fin R → Bool, bernProb p ω * Matrix.trace (centeredColorSum P p ω ^ (2 * m)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => ?_
              have htr_nn : 0 ≤ Matrix.trace (centeredColorSum P p ω ^ (2 * m)) :=
                (pow_nonneg (matOpNorm_nonneg _) _).trans
                  (matOpNorm_pow_two_mul_le_trace _ (hY_herm ω) hm)
              exact mul_nonneg (bernProb_nonneg hp0 hp1 ω) htr_nn
    rw [le_div_iff₀ (pow_pos ht (2 * m))]
    linarith [h1, centered_2m_trace_moment_le P hP hr1 hrR hm]
  -- Step 2: Condition on {count ω = r}! Every such ω has identical weight w_r = p^r (1-p)^{R-r} > 0
  set E_r := (Finset.univ : Finset (Fin R → Bool)).filter
    (fun ω => (Finset.univ.filter (fun c => ω c = true)).card = r)
  have hmode := binomial_mode_ge hR1 hrR
  have hEr_pos : 0 < ∑ ω ∈ E_r, bernProb p ω :=
    lt_of_lt_of_le (by positivity) hmode
  -- Weight of every ω ∈ E_r is identical: w_r = p^r * (1-p)^{R-r}
  let w_r : ℝ := p ^ r * (1 - p) ^ (R - r)
  have hwr_eq : ∀ ω ∈ E_r, bernProb p ω = w_r := by
    intro ω hω
    have hcard : (Finset.univ.filter (fun c : Fin R => ω c = true)).card = r :=
      (Finset.mem_filter.mp hω).2
    unfold bernProb
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin R => ω c = true)]
    have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin R => ω c = true),
        (if ω c then p else 1 - p) = p ^ r := by
      rw [Finset.prod_congr rfl (g := fun _ => p) (fun c hc => by simp [(Finset.mem_filter.mp hc).2]),
        Finset.prod_const, hcard]
    have hcard2 : (Finset.univ.filter (fun c : Fin R => ¬(ω c = true))).card = R - r := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin R))) (p := fun c => ω c = true)
      rw [Finset.card_univ, Fintype.card_fin, hcard] at htot; omega
    have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin R => ¬(ω c = true)),
        (if ω c then p else 1 - p) = (1 - p) ^ (R - r) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - p) (fun c hc => by simp [(Finset.mem_filter.mp hc).2]),
        Finset.prod_const, hcard2]
    rw [h1, h2]
  -- Bijection between E_r and Ω_r identifying centeredColorSum P p ω with (∑ c ∈ S, P c) - p • G_host!
  have hY_eq_S : ∀ ω : Fin R → Bool,
      centeredColorSum P p ω =
        (∑ c ∈ Finset.univ.filter (fun c => ω c = true), P c) - p • G_host := by
    intro ω
    unfold centeredColorSum centeredBern
    simp only [sub_smul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by cases ω c <;> simp
    · rw [← Finset.smul_sum]
  have hE_card : E_r.card = Ω_r.card := by
    refine Finset.card_nbij' (fun ω => Finset.univ.filter (fun c => ω c = true))
      (fun S c => decide (c ∈ S))
      (fun ω hω => Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2⟩))
      (fun S hS => by
        simp only [Ω_r, Finset.mem_coe, Finset.mem_powersetCard] at hS
        simp only [E_r, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hset : Finset.univ.filter (fun c : Fin R => decide (c ∈ S) = true) = S := by
          ext c; simp
        rw [hset, hS.2])
      (fun ω _ => by funext c; cases h : ω c <;> simp [h])
      (fun S _ => by ext c; simp)
  have hbad_card : (E_r ∩ B_bern).card = bad.card := by
    refine Finset.card_nbij' (fun ω => Finset.univ.filter (fun c => ω c = true))
      (fun S c => decide (c ∈ S))
      (fun ω hω => by
        rcases Finset.mem_inter.mp (Finset.mem_coe.mp hω) with ⟨hE, hB⟩
        simp only [bad, Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hE).2⟩, ?_⟩
        rw [← hY_eq_S ω]
        exact (Finset.mem_filter.mp hB).2)
      (fun S hS => by
        simp only [bad, Ω_r, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hset : Finset.univ.filter (fun c : Fin R => decide (c ∈ S) = true) = S := by
          ext c; simp
        refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩)
        · simp [E_r, hS.1.2]
        · simp only [B_bern, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hY_eq_S, hset]; exact hS.2)
      (fun ω _ => by funext c; cases h : ω c <;> simp [h])
      (fun S _ => by ext c; simp)
  have hsum_Er : ∑ ω ∈ E_r, bernProb p ω = (Ω_r.card : ℝ) * w_r := by
    rw [Finset.sum_congr rfl hwr_eq, Finset.sum_const, nsmul_eq_mul, hE_card]
  have hsum_inter : ∑ ω ∈ E_r ∩ B_bern, bernProb p ω = (bad.card : ℝ) * w_r := by
    rw [Finset.sum_congr rfl (fun ω hω => hwr_eq ω (Finset.mem_inter.mp hω).1),
      Finset.sum_const, nsmul_eq_mul, hbad_card]
  have hwr_pos : 0 < w_r := by
    have hΩ_nn : (0 : ℝ) ≤ (Ω_r.card : ℝ) := Nat.cast_nonneg _
    rw [hsum_Er] at hEr_pos
    nlinarith
  have hratio : (bad.card : ℝ) / (Ω_r.card : ℝ) =
      (∑ ω ∈ E_r ∩ B_bern, bernProb p ω) / (∑ ω ∈ E_r, bernProb p ω) := by
    rw [hsum_inter, hsum_Er, mul_div_mul_right _ _ hwr_pos.ne']
  rw [hratio]
  have hnum_le : ∑ ω ∈ E_r ∩ B_bern, bernProb p ω ≤ ∑ ω ∈ B_bern, bernProb p ω :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun ω _ _ => bernProb_nonneg hp0 hp1 ω)
  calc
    (∑ ω ∈ E_r ∩ B_bern, bernProb p ω) / (∑ ω ∈ E_r, bernProb p ω)
        ≤ (∑ ω ∈ B_bern, bernProb p ω) / (1 / ((R : ℝ) + 1)) :=
          div_le_div₀ (Finset.sum_nonneg fun ω _ => bernProb_nonneg hp0 hp1 ω) hnum_le
            (by positivity) hmode
    _ = ((R : ℝ) + 1) * ∑ ω ∈ B_bern, bernProb p ω := by
          rw [div_div_eq_mul_div, div_one, mul_comm]
    _ ≤ ((R : ℝ) + 1) * ((n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m /
          t ^ (2 * m)) := mul_le_mul_of_nonneg_left hmarkov (by positivity)
    _ = ((R : ℝ) + 1) * (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m /
          t ^ (2 * m) := by ring

/-- **Lemma 3.8 (`lem:centered-2m-trace` — Exact Paper Statement):**
    With absolute constant `C_tr = 600`, for all `n ≥ 100`, all `1 ≤ r ≤ R`, and any `R`
    partial-matching matrices `P₁, ..., P_R` on `Fin n`,
    `ℙ(|S| = r)(‖Ĝ_r - (r / R) G_host‖ > 600 √r log n) ≤ 2 * (R + 1) * n^{-105}`. -/
theorem lemma_3_8_centered_2m_trace {n R r : ℕ} (hn : 100 ≤ n)
    (P : Fin R → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ c, IsPartialMatchingMatrix (P c))
    (hr1 : 1 ≤ r) (hrR : r ≤ R) :
    let G_host : Matrix (Fin n) (Fin n) ℝ := ∑ c : Fin R, P c
    let Ω_r : Finset (Finset (Fin R)) := Finset.powersetCard r (Finset.univ : Finset (Fin R))
    let bad : Finset (Finset (Fin R)) := Ω_r.filter (fun S =>
      600 * Real.sqrt (r : ℝ) * Real.log (n : ℝ) <
        matOpNorm ((∑ c ∈ S, P c) - ((r : ℝ) / (R : ℝ)) • G_host))
    (bad.card : ℝ) / (Ω_r.card : ℝ) ≤ 2 * ((R : ℝ) + 1) * (n : ℝ) ^ (-(105 : ℤ)) := by
  intro G_host Ω_r bad
  -- Pick m = Nat.ceil (110 * Real.log n)!
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt : (4 : ℝ) < Real.log (n : ℝ) := by
    have h1 : Real.exp 4 < (100 : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]
      have : Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  set m : ℕ := Nat.ceil (110 * Real.log (n : ℝ))
  have hm_ge : 110 * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 110 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this.le
  set t : ℝ := 600 * Real.sqrt (r : ℝ) * Real.log (n : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hfin := centered_2m_spectral_tail_finite P hP hr1 hrR hm1 ht_pos
  refine hfin.trans ?_
  -- Show (2*m * √r) / t ≤ exp(-1), i.e., 2*m * exp(1) ≤ 600 * log n!
  have hratio : ((2 * m : ℕ) : ℝ) * Real.sqrt (r : ℝ) / t ≤ Real.exp (-1) := by
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m]
    have hsimp : 2 * (m : ℝ) * Real.sqrt (r : ℝ) / (600 * Real.sqrt (r : ℝ) * Real.log (n : ℝ)) =
        (m : ℝ) / (300 * Real.log (n : ℝ)) := by
      have hs : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      field_simp; ring
    dsimp [t]; rw [hsimp, Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1),
      inv_div, le_div_iff₀ (by positivity)]
    have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hm_le : (m : ℝ) ≤ 110.25 * Real.log (n : ℝ) := by linarith
    have h1 : (m : ℝ) * Real.exp 1 ≤ (110.25 * Real.log (n : ℝ)) * (272 / 100) :=
      mul_le_mul hm_le he.le (Real.exp_pos 1).le (by positivity)
    linarith [show (110.25 : ℝ) * (272 / 100) = 299.88 by norm_num]
  -- Therefore ((2m)^{2m} * r^m) / t^{2m} = ((2m * √r)/t)^{2m} ≤ exp(-2m) ≤ n^{-220}!
  have hpow_rew : ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m / t ^ (2 * m) =
      (((2 * m : ℕ) : ℝ) * Real.sqrt (r : ℝ) / t) ^ (2 * m) := by
    conv_rhs =>
      rw [div_pow, mul_pow, show Real.sqrt (r : ℝ) ^ (2 * m) = (r : ℝ) ^ m by
        rw [pow_mul, Real.sq_sqrt hr_pos.le]]
  have hpow_le : (((2 * m : ℕ) : ℝ) * Real.sqrt (r : ℝ) / t) ^ (2 * m) ≤
      (n : ℝ) ^ (-(220 : ℤ)) := by
    calc
      (((2 * m : ℕ) : ℝ) * Real.sqrt (r : ℝ) / t) ^ (2 * m)
          ≤ Real.exp (-1) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hratio (2 * m)
      _ = Real.exp (-(2 * (m : ℝ))) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(220 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(220 : ℤ)) := by
          rw [_root_.zpow_neg, show (220 : ℤ) = ((220 : ℕ) : ℤ) from rfl, zpow_natCast,
            Real.exp_neg, show 220 * Real.log (n : ℝ) = ((220 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_natCast_mul, Real.exp_log (by linarith)]
  -- Also n * m ≤ 2 * n^{115} (in fact m < 111 * log n < 111 * n ≤ 2 * n^2 ≤ 2 * n^{115}!)
  have hnm_le : (n : ℝ) * (m : ℝ) * (n : ℝ) ^ (-(220 : ℤ)) ≤ 2 * (n : ℝ) ^ (-(105 : ℤ)) := by
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have h := Real.add_one_le_exp (Real.log (n : ℝ))
      rw [Real.exp_log (by linarith)] at h; linarith
    have hm_le_n : (m : ℝ) ≤ 111 * (n : ℝ) := by linarith
    have h111 : 111 * (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 115 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hpow : (n : ℝ) ^ 113 ≥ (100 : ℝ) := by
        calc
          (100 : ℝ) ≤ (n : ℝ) ^ 1 := by simpa using hnR
          _ ≤ (n : ℝ) ^ 113 := pow_le_pow_right₀ hn1 (by norm_num)
      have hsplit : (n : ℝ) ^ 115 = (n : ℝ) ^ 2 * (n : ℝ) ^ 113 := by rw [← pow_add]
      rw [hsplit]
      nlinarith [sq_nonneg (n : ℝ)]
    have hprod : (n : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) ^ 115 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hprod
      (zpow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) (-(220 : ℤ)))
    refine hmul.trans (le_of_eq ?_)
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    rw [mul_assoc, ← zpow_natCast (n : ℝ) 115, ← zpow_add₀ hn_ne]
    norm_num
  calc
    ((R : ℝ) + 1) * (n : ℝ) * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m / t ^ (2 * m)
        = ((R : ℝ) + 1) * ((n : ℝ) * (m : ℝ) *
            (((2 * m : ℕ) : ℝ) ^ (2 * m) * (r : ℝ) ^ m / t ^ (2 * m))) := by ring
    _ = ((R : ℝ) + 1) * ((n : ℝ) * (m : ℝ) *
            (((2 * m : ℕ) : ℝ) * Real.sqrt (r : ℝ) / t) ^ (2 * m)) := by rw [hpow_rew]
    _ ≤ ((R : ℝ) + 1) * ((n : ℝ) * (m : ℝ) * (n : ℝ) ^ (-(220 : ℤ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
    _ ≤ ((R : ℝ) + 1) * (2 * (n : ℝ) ^ (-(105 : ℤ))) :=
          mul_le_mul_of_nonneg_left hnm_le (by positivity)
    _ = 2 * ((R : ℝ) + 1) * (n : ℝ) ^ (-(105 : ℤ)) := by ring

end StsE2E
