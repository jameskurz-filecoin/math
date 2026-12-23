module
public import Vizing.PriceChord

@[expose] public section
namespace Vizing
open Real
noncomputable section

def SoloLayer (a m : ℝ) : Prop :=
  1-a ≤ m ∧ 1.619-2*a ≤ m ∧ 2.238-3*a ≤ m ∧ 2.603-4*a ≤ m ∧
  2.87275-5*a ≤ m ∧ 3.0663-6*a ≤ m ∧ 3.19635-7*a ≤ m

lemma soloTangent {c z t : ℝ} (ht : t ≤ 1) (hz : z ≤ exp (-(0.441*c)))
    (h : 0 ≤ 3.19635-c-(t-c)*(1+0.441*(3.19635-c))) :
    (3.19635-c-(t-c)*(1+0.441*(3.19635-c)))*z ≤ (3.19635-t)*exp (-(0.441*t)) := by
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (-(0.441*t-0.441*c)))
    (exp_pos (-(0.441*c))).le
  rw [← exp_add,show -(0.441*t-0.441*c)+ -(0.441*c) = -(0.441*t) by ring] at m
  linarith only [mul_le_mul_of_nonneg_left hz h,
    mul_le_mul_of_nonneg_left m (show 0 ≤ 3.19635-t by linarith),
    mul_nonneg (sq_nonneg (t-c)) (exp_pos (-(0.441*c))).le]

lemma soloExtra (l u : ℝ) (hu : 0 ≤ u) (hl : 0 ≤ l) :
    exp (-(0.441*l)) ≤ exp (-(0.441*(l+u))) + 0.441*u := by
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (-(0.441*u)))
    (exp_pos (-(0.441*l))).le
  rw [← exp_add,show -(0.441*u)+ -(0.441*l) = -(0.441*(l+u)) by ring] at m
  linarith only [m,mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (by linarith : -(0.441*l) ≤ 0)) hu]
end
end Vizing
