module
public import TSP.Corner
public import TSP.Spectral

@[expose] public section
noncomputable section
namespace TSP
open Matrix
abbrev Three := Fin 3
abbrev Six := Three ⊕ Three
abbrev left : Three → Six := Sum.inl
abbrev right : Three → Six := Sum.inr
abbrev block (K : Matrix Six Six ℝ) (i : Three → Six) := K.submatrix i i

/-- In each star choose the first axis along q, then diagonalize the remaining
two-dimensional compression. All determinants and block traces are invariant. -/
structure StarKernel (d : ℝ) where
  K : Matrix Six Six ℝ
  R : Matrix Six Six ℝ
  q : Six → ℝ
  psd : K.PosSemidef
  residual : R.PosSemidef
  split : K = R + vecMulVec q q
  unit : q ⬝ᵥ q = 1
  null : R *ᵥ q = 0
  axes : ∀ i, i = left ∨ i = right →
    q (i 1) = 0 ∧ q (i 2) = 0 ∧ K (i 1) (i 2) = 0 ∧ (block K i).trace = 1-d

def minor (A : Matrix Three Three ℝ) :=
  max 0 ((1-2*A 1 1)*(1-2*A 2 2))

private lemma starBound {A : Matrix Three Three ℝ} {d : ℝ}
    (ha : A.PosSemidef) (hz : A 1 2 = 0) (ht : A.trace = 1-d) (hd : 0 ≤ d) :
    (signed A).det ≤ (1-2*A 0 0)*minor A ∧ minor A ≤ (A 0 0+d)^2 ∧ A 0 0+d ≤ 1 := by
  have h1 : 0 ≤ A 1 1 := ha.diag_nonneg
  have h2 : 0 ≤ A 2 2 := ha.diag_nonneg
  have hs := ht
  simp [trace, Fin.sum_univ_succ] at hs
  refine ⟨?_, ?_, by linarith⟩
  · by_cases h : 0 ≤ 1-2*A 1 1 ∧ 0 ≤ 1-2*A 2 2
    · have he (i j) : A j i = A i j := ha.1.apply i j
      rw [minor, max_eq_right (mul_nonneg h.1 h.2), det_fin_three]
      simp [signed, he 1 2, hz, he 0 1, he 0 2]
      nlinarith [mul_nonneg h.1 (sq_nonneg (A 0 2)), mul_nonneg h.2 (sq_nonneg (A 0 1))]
    · have h0 : 0 ≤ 1 - 2*A 0 0 := by
        push Not at h
        by_contra! hh
        linarith [h (by linarith)]
      refine le_trans ?_ (mul_nonneg h0 (le_max_left _ _))
      rcases signed_psd_or_nonpos ha (by linarith) with hp | hn
      · exact (h ⟨by simpa [signed] using hp.diag_nonneg (i := 1),
                    by simpa [signed] using hp.diag_nonneg (i := 2)⟩).elim
      · exact hn
  · unfold minor
    apply max_le (sq_nonneg _)
    rw [show A 0 0+d = 1-A 1 1-A 2 2 by linarith]
    nlinarith [sq_nonneg (A 1 1 - A 2 2)]

namespace StarKernel
variable {d : ℝ} (S : StarKernel d)

private theorem joint (hd : 0 ≤ d) :
    -(signed S.K).det ≤ minor (block S.K left) * minor (block S.K right) := by
  have ht : S.R.trace ≤ 1 := by
    have h : S.K.trace = (block S.K left).trace + (block S.K right).trace := by
      simp [trace, Fintype.sum_sum_type, left, right]
    rw [(S.axes left (.inl rfl)).2.2.2, (S.axes right (.inr rfl)).2.2.2, S.split,
      trace_add, trace_vecMulVec, S.unit] at h
    linarith
  have hdet : -(signed S.K).det = (signed S.R).det := by
    rw [S.split, reflect_det S.R S.q S.unit S.null, neg_neg]
  rw [hdet]
  rcases signed_psd_or_nonpos S.residual ht with hp | hn
  · have part (i : Three → Six) (hi : i = left ∨ i = right) :
        (∏ j, signed S.R (i j) (i j)) ≤ minor (block S.K i) := by
      obtain ⟨h1,h2,_,_⟩ := S.axes i hi
      have h0 : signed S.R (i 0) (i 0) ≤ 1 := by
        simp [signed]; exact S.residual.diag_nonneg
      rw [Fin.prod_univ_succ]
      apply le_trans (mul_le_of_le_one_left
        (Finset.prod_nonneg fun _ _ => hp.diag_nonneg) h0)
      apply le_max_of_le_right
      simp [Fin.prod_univ_succ, signed, S.split, vecMulVec, h1, h2]
    refine (hadamard hp).trans ?_
    rw [Fintype.prod_sum_type]
    exact mul_le_mul (part left (.inl rfl)) (part right (.inr rfl))
      (Finset.prod_nonneg fun _ _ => hp.diag_nonneg) (le_max_left _ _)
  · exact hn.trans (mul_nonneg (le_max_left _ _) (le_max_left _ _))

def phi (i : Three → Six) := (signed (block S.K i)).det
def phiBoth := (signed S.K).det

theorem bound (hd : 0 ≤ d) :
    S.phi left + S.phi right - S.phiBoth ≤ 1/16 + 4*d := by
  have hl := S.axes left (.inl rfl)
  have hr := S.axes right (.inr rfl)
  have hs : 1 ≤ block S.K left 0 0 + block S.K right 0 0 := by
    have h := S.unit
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ,
      ← show left = Sum.inl from rfl, ← show right = Sum.inr from rfl] at h
    have hq : S.q (left 0)*S.q (left 0) + S.q (right 0)*S.q (right 0) = 1 := by
      simpa [left, right, hl.1, hl.2.1, hr.1, hr.2.1] using h
    simp only [S.split, block, submatrix_apply, Matrix.add_apply, vecMulVec_apply]
    linarith [S.residual.diag_nonneg (i := left 0), S.residual.diag_nonneg (i := right 0)]
  have a := starBound (S.psd.submatrix left) hl.2.2.1 hl.2.2.2 hd
  have b := starBound (S.psd.submatrix right) hr.2.2.1 hr.2.2.2 hd
  have hc := bilinearBound hd hs (S.psd.submatrix left).diag_nonneg
    (S.psd.submatrix right).diag_nonneg a.2.2 b.2.2 (le_max_left _ _) a.2.1
    (le_max_left _ _) b.2.1
  unfold phi phiBoth
  linarith! only [hc, a.1, b.1, S.joint hd]

end StarKernel
end TSP
