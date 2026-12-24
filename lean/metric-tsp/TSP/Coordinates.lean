module
public import TSP.Parity
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
open Matrix
namespace TSP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem unitDirection {K : Matrix ι ι ℝ} (h : (1-K).det = 0) :
    ∃ q, q ⬝ᵥ q = (1:ℝ) ∧ K *ᵥ q = q := by
  obtain ⟨v,hv,hk⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at hk
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v,?_,by rw [mulVec_smul, ← hk]⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hp.le]

private theorem residual_psd {K : Matrix ι ι ℝ} (h : K.PosSemidef)
    {q : ι → ℝ} (hu : q ⬝ᵥ q = 1) (hq : K *ᵥ q = q) :
    (K - vecMulVec q q).PosSemidef := by
  let P := vecMulVec q q
  have he : Pᴴ = P := by simp [P]
  have hk : K * P = P := by unfold P; rw [mul_vecMulVec,hq]
  have hk' : P*K = P := by
    simpa only [conjTranspose_mul, h.1.eq, he] using congrArg conjTranspose hk
  have hp : P*P = P := by simp [P,vecMulVec_mul_vecMulVec,hu]
  have hh := h.mul_mul_conjTranspose_same (1-P)
  rw [conjTranspose_sub,conjTranspose_one,he,Matrix.sub_mul,one_mul,hk',Matrix.mul_sub,
    mul_one,Matrix.sub_mul,hk,hp,sub_self,sub_zero] at hh
  exact hh

/-- Householder reflection. The identity covers a zero star projection. -/
private theorem align (x : Three → ℝ) :
    ∃ U : Matrix Three Three ℝ, Uᴴ * U = 1 ∧ (U *ᵥ x) 1 = 0 ∧ (U *ᵥ x) 2 = 0 := by
  let y : Three → ℝ := ![Real.sqrt (x ⬝ᵥ x),0,0]
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := by
    rw [show y ⬝ᵥ y = Real.sqrt (x ⬝ᵥ x) ^ 2 by simp [dotProduct,y,Fin.sum_univ_succ,pow_two]]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  by_cases h : x = y
  · refine ⟨1,by simp,?_,?_⟩ <;> rw [one_mulVec,h] <;> rfl
  let w := x-y
  have hw : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr h)
  have hd : w ⬝ᵥ w = 2*(w ⬝ᵥ x) := by
    simp only [w, sub_dotProduct, dotProduct_sub,hy,dotProduct_comm x y]; ring
  let a := 2/(w ⬝ᵥ w)
  let P := vecMulVec w w
  have ha : a * (w ⬝ᵥ w) = 2 := div_mul_cancel₀ _ hw
  have he : (1 - a • P) *ᵥ x = y := by
    rw [sub_mulVec,one_mulVec,smul_mulVec]
    have hP : P *ᵥ x = (w ⬝ᵥ x) • w := by
      ext i; simp [P,vecMulVec_mulVec,mul_comm]
    rw [hP,smul_smul,show a*(w ⬝ᵥ x) = 1 by nlinarith [congrArg (a * ·) hd],one_smul]
    exact sub_sub_cancel _ _
  refine ⟨1 - a • P,?_,by rw [he]; rfl,by rw [he]; rfl⟩
  have hp : P * P = (w ⬝ᵥ w) • P := by unfold P; rw [vecMulVec_mul_vecMulVec,vecMulVec_smul]
  have hg : (a • P)*(a • P) = a • P + a • P := by
    rw [Matrix.smul_mul,Matrix.mul_smul,hp,smul_smul a (w ⬝ᵥ w),ha,two_smul,smul_add]
  have hs : (a • P)ᴴ = a • P := by simp [P]
  rw [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hg]
  abel

private def lift2 (U : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Three Three ℝ :=
  !![1,0,0; 0,U 0 0,U 0 1; 0,U 1 0,U 1 1]

private theorem axes {K : Matrix Three Three ℝ} (h : K.PosSemidef) (x : Three → ℝ) :
    ∃ U : Matrix Three Three ℝ, Uᴴ * U = 1 ∧ (U *ᵥ x) 1 = 0 ∧
      (U *ᵥ x) 2 = 0 ∧ (U*K*Uᴴ) 1 2 = 0 := by
  obtain ⟨V,hv,h1,h2⟩ := align x
  let M := V*K*Vᴴ
  let A := M.submatrix Fin.succ Fin.succ
  have hh : A.IsHermitian := ((h.mul_mul_conjTranspose_same V).submatrix Fin.succ).1
  let P : Matrix (Fin 2) (Fin 2) ℝ := hh.eigenvectorUnitary.val
  have hp : Pᴴ * P = 1 := hh.eigenvectorUnitary.prop.1
  have hp' : P * Pᴴ = 1 := hh.eigenvectorUnitary.prop.2
  have hd : (Pᴴ * A * P) 0 1 = 0 := by
    have he : A = P * diagonal hh.eigenvalues * Pᴴ := by
      change A = P * diagonal hh.eigenvalues * star P
      simpa [Unitary.conjStarAlgAut_apply,P] using hh.spectral_theorem
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,hp,one_mul, Matrix.mul_assoc,hp,mul_one]
    simp
  let W := lift2 Pᴴ
  have hw : Wᴴ*W = 1 := by
    have g (i j : Fin 2) := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℝ => H i j) hp'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W,lift2,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | simpa [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] using g 0 0
            | simpa [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] using g 0 1
            | simpa [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] using g 1 0
            | simpa [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] using g 1 1
  refine ⟨W*V, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, one_mul,hv]
  · rw [← mulVec_mulVec]
    simp [W,lift2,mulVec,dotProduct,Fin.sum_univ_succ] at h1 h2 ⊢
    simp [h1,h2]
  · rw [← mulVec_mulVec]
    simp [W,lift2,mulVec,dotProduct,Fin.sum_univ_succ] at h1 h2 ⊢
    simp [h1,h2]
  · rw [conjTranspose_mul,Matrix.mul_assoc W V,← Matrix.mul_assoc,Matrix.mul_assoc W]
    change (W*M*Wᴴ) 1 2 = 0
    simpa [W,lift2,Matrix.mul_apply,Fin.sum_univ_succ,A,vecMul,dotProduct] using hd



private theorem signed_conj (K U : Matrix ι ι ℝ) (hu : Uᴴ*U = 1) :
    (signed (U*K*Uᴴ)).det = (signed K).det := by
  have h : U * signed K * Uᴴ = signed (U*K*Uᴴ) := by
    rw [signed,signed,Matrix.mul_sub,mul_one,Matrix.sub_mul,
      (mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hu,Matrix.mul_smul,Matrix.smul_mul]
  rw [← h, det_mul_comm, ← Matrix.mul_assoc,hu,one_mul]

/-- The determinant estimate for a raw two-star kernel. No choice of coordinates,
rank-one decomposition or eigenvector is required from the caller. -/
theorem determinantBound {K : Matrix Six Six ℝ} {d : ℝ}
    (hp : K.PosSemidef) (hcut : (1-K).det = 0)
    (hl : (block K left).trace = 1-d) (hr : (block K right).trace = 1-d)
    (hd : 0 ≤ d) :
    (signed (block K left)).det + (signed (block K right)).det - (signed K).det ≤
      1/16 + 4*d := by
  obtain ⟨q,hq,hf⟩ := unitDirection hcut
  obtain ⟨U,hu,u₁,u₂,ua⟩ := axes (hp.submatrix left) (q ∘ left)
  obtain ⟨V,hv,v₁,v₂,va⟩ := axes (hp.submatrix right) (q ∘ right)
  let W := fromBlocks U 0 0 V
  have hw : Wᴴ * W = 1 := by
    simp only [W, fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
      hu,hv,zero_mul,mul_zero,add_zero,zero_add,fromBlocks_one]
  let M := W*K*Wᴴ
  let x := W *ᵥ q
  have hx : x ⬝ᵥ x = 1 := by
    have h : x ᵥ* W = q := by
      rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial]
      unfold x
      rw [mulVec_mulVec,hw,one_mulVec]
    change x ⬝ᵥ W *ᵥ q = 1
    rw [dotProduct_mulVec,h,hq]
  have hm : M *ᵥ x = x := by
    unfold M x
    rw [← mulVec_mulVec,mulVec_mulVec q Wᴴ,hw,one_mulVec,← mulVec_mulVec,hf]
  have hps : M.PosSemidef := hp.mul_mul_conjTranspose_same W
  have hb : block M left = U*block K left*Uᴴ ∧ block M right = V*block K right*Vᴴ := by
    unfold M W
    rw [← fromBlocks_toBlocks K]
    simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,zero_mul,
      mul_zero,add_zero,zero_add]
    exact ⟨rfl,rfl⟩
  have ha : ∀ i, i = left ∨ i = right → x (i 1) = 0 ∧ x (i 2) = 0 ∧
      M (i 1) (i 2) = 0 ∧ (block M i).trace = 1-d := by
    rintro i (rfl|rfl)
    · change _ ∧ _ ∧ block M left 1 2 = 0 ∧ _
      rw [hb.1,trace_mul_cycle,hu,one_mul,hl]
      simp only [x,W,fromBlocks_mulVec,zero_mulVec,add_zero]
      exact ⟨u₁,u₂,ua,trivial⟩
    · change _ ∧ _ ∧ block M right 1 2 = 0 ∧ _
      rw [hb.2,trace_mul_cycle,hv,one_mul,hr]
      simp only [x,W,fromBlocks_mulVec,zero_mulVec,zero_add]
      exact ⟨v₁,v₂,va,trivial⟩
  have hn : (M - vecMulVec x x) *ᵥ x = 0 := by
    rw [sub_mulVec,hm,vecMulVec_mulVec,hx]; simp
  let S : StarKernel d := ⟨M, M - vecMulVec x x,x,hps,residual_psd hps hx hm,
    (sub_add_cancel _ _).symm,hx,hn,ha⟩
  have h := S.bound hd
  change (signed (block M left)).det + (signed (block M right)).det - (signed M).det ≤ _ at h
  rwa [hb.1,hb.2,signed_conj _ U hu,signed_conj _ V hv,signed_conj K W hw] at h

/-- The original 8d formulation from Round 5, §5. -/
theorem determinantBound_audited {K : Matrix Six Six ℝ} {d : ℝ}
    (hp : K.PosSemidef) (hcut : (1-K).det = 0)
    (hl : (block K left).trace = 1-d) (hr : (block K right).trace = 1-d)
    (hd : 0 ≤ d) :
    (signed (block K left)).det + (signed (block K right)).det - (signed K).det ≤
      1/16 + 8*d := by
  linarith [determinantBound hp hcut hl hr hd]

end TSP
