module

public import StsE2E.SparseFluctuations
public import StsE2E.SparseLevelRatio

/-! # Appendix A.4. Signed root sum and centering at adjacent levels -/

@[expose] public section
namespace StsE2E
open Finset Real
noncomputable section

open scoped Classical in
theorem root_link_sum {N i : ℕ} (P : PackingLevel N i) (y z : Fin N) :
    ∑ x, linkMatEntry P x y z = 1 - (if z = y then 1 else 0) - leaveAdj P y z := by
  have hcyc (x : Fin N) : linkMatEntry P x y z = linkMatEntry P y z x := by
    have hset : ({x,y,z} : Finset (Fin N)) = {y,z,x} := by
      ext w; simp; tauto
    have hiff : (linkMatching N P.val x).Adj y z ↔ (linkMatching N P.val y).Adj z x := by
      simp only [linkMatching,hset]
      grind
    unfold linkMatEntry
    simp only [hiff]
  by_cases h : z = y
  · subst z
    simp [linkMatEntry,leaveAdj_diag]
  · simp_rw [hcyc]
    rw [linkMatEntry_row_sum P h, ite_eq_right h]
    unfold leaveAdj
    split <;> norm_num

theorem signed_link_identity {N i : ℕ} (P : PackingLevel N i) (d : Fin N → ℝ) :
    ∑ x, ∑ y, ∑ z, linkMatEntry P x y z * d y * d z =
      (∑ y, d y)^2 - ∑ y, d y ^ 2 - ∑ y, ∑ z, leaveAdj P y z * d y * d z := by
  classical
  rw [sum_comm, sq, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  have hd : d y ^ 2 = ∑ z, (if z = y then (1 : ℝ) else 0) * d y * d z := by
    simp [ite_mul,sq]
  rw [hd, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul, ← sum_mul, root_link_sum]
  ring

theorem leave_shift_sum {N i : ℕ} (P : PackingLevel N i) (h : ℝ) :
    ∑ y : Fin N, (((leaveGraph N P.val).degree y : ℝ) - h) =
      ((N * (N-1) - 6*i : ℕ) : ℝ) - N * h := by
  have hs := leaveGraph_sum_degrees P
  have h' : ∑ y, (leaveGraph N P.val).degree y = N * (N-1) - 6*i := by omega
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, h']

theorem adjacent_variance_shift {N i : ℕ} (P : PackingLevel N (i+1))
    (hn : 0 < N) (hi : 6 * (i+1) ≤ N * (N-1)) :
    let h := ((N * (N-1) - 6*i : ℕ) : ℝ) / N
    let d := fun y => ((leaveGraph N P.val).degree y : ℝ)
    (∑ y, (d y - h)^2) / N =
      (∑ y, (d y - (h - 6 / N))^2) / N + 36 / (N : ℝ)^2 := by
  intro h d
  have hn' : (0 : ℝ) < N := by positivity
  have hs : ∑ y, (d y - h) = -6 := by
    unfold d h
    rw [leave_shift_sum, mul_div_cancel₀ _ hn'.ne', Nat.cast_sub hi,
      Nat.cast_sub (show 6*i ≤ N * (N-1) by omega)]
    push_cast
    ring
  have he (y : Fin N) : (d y - (h - 6 / N))^2 =
      (d y - h)^2 + (12 / N) * (d y - h) + 36 / (N : ℝ)^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The source expectation in the refined triangle lemma. -/
theorem refined_triangle_of_coarse {N i : ℕ} (hn : 3 ≤ N)
    [Nonempty (PackingLevel N i)]
    (hp : 0 < packingDensity N i) {C : ℝ}
    (hcoarse : |levelRatio N i - 1| ≤ C / (((N : ℝ) - 1) * packingDensity N i)) :
    let L := (N : ℝ) - 1
    let p := packingDensity N i
    let h := L * p
    |unifExp (traceA3 (N := N) (i := i)) / (N * h) - (L - 1) * h^2 / L^2| ≤ C * p := by
  intro L p h
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 2 ≤ L := by unfold L; linarith
  have hl' : 0 < L - 1 := by linarith
  have hp' : 0 < p := hp
  have hh : 0 < h := mul_pos (by linarith) hp'
  have ha : (0 : ℝ) < packingCount N i := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ C := by
    simpa using (le_div_iff₀ hh).mp (le_trans (abs_nonneg _) hcoarse)
  have hid : unifExp (traceA3 (N := N) (i := i)) / (N * h) - (L - 1) * h^2 / L^2 =
      (levelRatio N i - 1) * ((L - 1) * p^2) := by
    unfold levelRatio
    rw [show ((i + 1 : ℕ) : ℝ) * packingCount N (i+1) =
        (packingCount N i : ℝ) * unifExp (traceA3 (N := N) (i := i)) / 6 from
          exact_level_double_counting N i]
    rw [show tripleScale N = N * L * (L - 1) / 6 by unfold tripleScale L; ring]
    change _ / ((N : ℝ) * (L * p)) - (L - 1) * (L * p)^2 / L^2 =
      (_ / ((packingCount N i : ℝ) * (N * L * (L - 1) / 6 * p^3)) - 1) * _
    field_simp
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < (L - 1) * p^2)]
  refine (mul_le_mul_of_nonneg_right hcoarse (by positivity : 0 ≤ (L - 1) * p^2)).trans ?_
  change C / (L * p) * _ ≤ _
  field_simp
  nlinarith
end
end StsE2E
