module
public import Vizing.SoloLocal

/-! At most two unit neighbors, or one double neighbor, can affect a rate. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℕ}
variable {i : V} {t a p c : V → ℝ}

lemma smUnitNeighbors (hw : IsTwoPacking G w)
    (unit : ∀ j ∈ (closedNbhd G i).erase i, w j ≤ 1)
    (t a p c : V → ℝ) :
    let r := fun j => smRate (w j) (t j) (a j) (c j)
    let o := fun j => smOffer (w j) (p j)
    let k := 2-(w i:ℝ)
    openRate G t i ≤ openRate G r i+0.2543*k ∧
    openRate G p i ≤ openRate G o i+0.2543*k ∧
    openRate G (fun j => smF (w j)) i = 0.03184*openRate G (fun j => (w j:ℝ)) i ∧
    openRate G (fun j => smG (w j)) i = 0.0504*openRate G (fun j => (w j:ℝ)) i ∧
    openRate G (fun j => (w j:ℝ)) i ≤ k := by
  intro r o k
  let N := (closedNbhd G i).erase i
  have bd : openRate G (fun j => (w j:ℝ)) i ≤ k := by
    have h := hw i
    rw [← sum_erase_add _ _ (self_mem_closedNbhd G i)] at h
    rify at h
    unfold openRate k
    linarith
  have tt : ∑ j ∈ N, t j ≤ ∑ j ∈ N, (r j+0.2543*(w j:ℝ)) := by
    apply sum_le_sum
    intro j hj
    have h := unit j hj
    unfold r
    interval_cases w j <;> simp [smRate]
    linarith [le_max_right (0:ℝ) (a j-0.2543)]
  have pp : ∑ j ∈ N, p j ≤ ∑ j ∈ N, (o j+0.2543*(w j:ℝ)) := by
    apply sum_le_sum
    intro j hj
    have h := unit j hj
    unfold o
    interval_cases w j <;> simp [smOffer]
    linarith [le_max_right (0:ℝ) (p j-0.2543)]
  rw [sum_add_distrib,← mul_sum] at tt pp
  refine ⟨tt.trans (by unfold openRate; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bd (by norm_num))),
    pp.trans (by unfold openRate; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bd (by norm_num))),?_,?_,bd⟩
  · unfold openRate
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have h := unit j hj
    rcases (show w j = 0 ∨ w j = 1 by omega) with e|e <;> norm_num [smF,e]
  · unfold openRate
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have h := unit j hj
    rcases (show w j = 0 ∨ w j = 1 by omega) with e|e <;> norm_num [smG,e]

lemma smDoubleNeighbor (hw : IsTwoPacking G w)
    {j : V} (hj : j ∈ (closedNbhd G i).erase i) (wj : w j = 2)
    (t a c : V → ℝ) :
    w i = 0 ∧ near G w i ≤ 1 ∧
    openRate G (fun u => smF (w u)) i = 0.0732 ∧
    openRate G (fun u => smG (w u)) i = 0.1463 ∧
    openRate G (fun u => smRate (w u) (t u) (a u) (c u)) i =
      openRate G t i - a j + 0.547*c j := by
  let N := (closedNbhd G i).erase i
  have h := hw i
  rw [← sum_erase_add _ _ (self_mem_closedNbhd G i),← sum_erase_add _ _ hj,wj] at h
  have zero (u) (hu : u ∈ N.erase j) : w u = 0 := by
    have z := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hu
    unfold N at z
    omega
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold near
    rw [← sum_erase_add _ _ hj,sum_eq_zero (fun u hu => by simp [flag,zero u hu])]
    simp [flag,wj]
  · unfold openRate
    rw [← sum_erase_add _ _ hj,sum_eq_zero (fun u hu => by simp [smF,zero u hu])]
    norm_num [wj,smF]
  · unfold openRate
    rw [← sum_erase_add _ _ hj,sum_eq_zero (fun u hu => by simp [smG,zero u hu])]
    norm_num [wj,smG]
  · have eq : ∑ u ∈ N.erase j, smRate (w u) (t u) (a u) (c u) = ∑ u ∈ N.erase j, t u :=
      sum_congr rfl fun u hu => by simp [smRate,zero u hu]
    unfold openRate
    rw [← sum_erase_add _ _ hj,← sum_erase_add _ t hj,eq,wj]
    norm_num [smRate]
    ring

lemma smLocalDouble {t s a A B M O v p : ℝ}
    (hp : 0 ≤ p) (ht : p ≤ t) (hu : t ≤ 1) (ha : 0 ≤ A)
    (lay : SoloLayer (t-2*p/3) (B/3)) (vn : 0 ≤ v) (vh : v ≤ 3.19635/3) (vt : v ≤ 7*t)
    (vp : v ≤ 7*(1.5*t-p)) (base : SoloLayer t M)
    (le : a ≤ 1) (nn : 0 ≤ s) (ab : a ≤ B)
    (boost : 1.5*(1-t+M) ≤ B-a+s) (eq : A = B-a+0.547*s) :
    SmLocal 0 t t t v A p O 0.0732 0.1463 0 0 := by
  have m := soloDouble t p A B hp ht hu ha lay v vn vh vt vp (by linarith) M base
    (by linarith) (by linarith)
  dsimp only at m
  simp only [SmLocal,Nat.cast_zero]
  linarith only [m]
end
end Vizing
