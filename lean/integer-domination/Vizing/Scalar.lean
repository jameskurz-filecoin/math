module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! Exact exponential enclosures for the demand-four certificates. -/
@[expose] public section
noncomputable section
namespace Vizing
open Real
set_option maxHeartbeats 8000000

def base (_ : Bool) : ℕ := 333
def J (b : Bool) : ℝ := (base b : ℝ)/100
def fee2 (_ : Bool) : ℝ := 0.487
def fee (b : Bool) (w : ℕ) : ℝ := if w = 0 then 0 else if w = 1 then 0.087 else fee2 b
def price (b : Bool) (a : ℝ) := if a < 0.1585 then 7*a else J b/3
def q (x : ℝ) := exp (-0.42*x)

lemma ranges (b : Bool) : 3.33 ≤ J b ∧ J b ≤ 3.33 ∧ 0.487 ≤ fee2 b ∧ fee2 b ≤ 0.487 := by
  norm_num [J,base,fee2]

lemma qpos (x : ℝ) : 0 < q x := exp_pos _
lemma qmono {x y : ℝ} (h : x ≤ y) : q y ≤ q x :=
  exp_le_exp.mpr (by linarith)
lemma qle {x : ℝ} (h : 0 ≤ x) : q x ≤ 1 := by
  simpa [q] using qmono h

def Layer (_ : Bool) (a m : ℝ) : Prop :=
  0 ≤ m ∧ 1-a ≤ m ∧ 1.633-2*a ≤ m ∧ 2.266-3*a ≤ m ∧ 2.65-4*a ≤ m ∧ 3.33-7*a ≤ m

lemma powLow (x : ℝ) (h : 0 ≤ x/512 + 1) : (x/512+1)^512 ≤ exp x := by
  have e := pow_le_pow_left₀ h (add_one_le_exp _) 512
  rw [← exp_natCast_mul] at e
  convert e using 2
  norm_num
  ring

lemma expUp {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : 1 ≤ z * (x/512+1)^512) : exp (-x) ≤ z := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (powLow _ (by positivity)) hz)

lemma expChord {x l r u v y : ℝ} (hl : l ≤ x) (hr : x ≤ r) (hp : l < r)
    (hu : exp (-l) ≤ u) (hv : exp (-r) ≤ v) (hy : x ≤ y) :
    (r-l)*exp (-y) ≤ (r-x)*u + (x-l)*v := by
  have hd : 0 < r-l := by linarith
  have a : 0 ≤ (r-x)/(r-l) := div_nonneg (by linarith) hd.le
  have b : 0 ≤ (x-l)/(r-l) := div_nonneg (by linarith) hd.le
  have e : (r-x)/(r-l) + (x-l)/(r-l) = 1 := by field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (-l)) (Set.mem_univ (-r)) a b e
  simp only [smul_eq_mul] at h
  rw [show (r-x)/(r-l)*(-l)+(x-l)/(r-l)*(-r) = -x by field_simp; ring] at h
  have hh := (exp_le_exp.mpr (neg_le_neg hy)).trans
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left hu a) (mul_le_mul_of_nonneg_left hv b)))
  field_simp at hh
  linarith

lemma expTan {x r z : ℝ} (hr : 0 ≤ -r/512+1) (hz : z ≤ (-r/512+1)^512)
    (hx : 0 ≤ 1-(x-r)) : (1-(x-r))*z ≤ exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(x-r))) (exp_pos (-r)).le
  rw [← exp_add,show -(x-r)+ -r = -x by ring] at h
  linarith [mul_le_mul_of_nonneg_left (hz.trans (powLow _ hr)) hx]

lemma tanSmall {a r z : ℝ} (hr : 0 ≤ -0.42*r/512+1) (hz : z ≤ (-0.42*r/512+1)^512)
    (ha : a ≤ 1) (h : 0 ≤ 3.33-r-(a-r)*(1+0.42*(3.33-r))) :
    (3.33-r-(a-r)*(1+0.42*(3.33-r)))*z ≤ (3.33-a)*exp (-(0.42*a)) := by
  have h₁ := hz.trans (powLow _ hr)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp (-0.42*(a-r))) (exp_pos (-0.42*r)).le
  rw [← exp_add,show -0.42*(a-r)+ -0.42*r = -(0.42*a) by ring] at h₂
  nlinarith [mul_le_mul_of_nonneg_left h₁ h,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3.33-a by linarith),
    mul_nonneg (sq_nonneg (a-r)) (exp_pos (-0.42*r)).le]
end Vizing

namespace Vizing
def BandLayer (hi : ℕ) (a m : ℝ) : Prop :=
  0 ≤ m ∧ 1-a ≤ m ∧ 2-(hi:ℝ)/1000-2*a ≤ m ∧ 3-2*(hi:ℝ)/1000-3*a ≤ m ∧
  4-11*(hi:ℝ)/3000-4*a ≤ m ∧ 6-77*(hi:ℝ)/10000-6*a ≤ m

def OuterTest (lo hi : ℕ) (C b z l d p : ℝ) : Prop :=
  ∀ a m y : ℝ, 0 ≤ a → BandLayer hi a m → a + 3*m ≤ y → a + 4*m - d ≤ y →
    4*(lo:ℝ)/1000-d ≤ y →
    1-Real.exp (-(l*a)) + (if a < z then b*a else 0.5)*Real.exp (-(l*y)) + p*a ≤ C*a

def InnerTest (lo hi : ℕ) (C _b z l d p : ℝ) : Prop :=
  ∀ a m y : ℝ, z ≤ a → BandLayer hi a m → max 0 (a-d) + 4*m ≤ y →
    max 0 (a-d) ≤ y → 4*(lo:ℝ)/1000+max 0 (a-d)-a ≤ y →
    1.5-Real.exp (-(l*max 0 (a-d))) + 0.5*Real.exp (-(l*y)) + p*(max 0 (a-d)-y) ≤ C*a
end Vizing
