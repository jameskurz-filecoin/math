module
public import Vizing.TargetPlans
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exp enclosures for the normalized price certificates. -/
@[expose] public section
namespace Vizing
open Real
noncomputable section

lemma expUpper9 {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : 1 ≤ z * (1+a/256+(a/256)^2/2)^256) : exp (-a) ≤ z := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hz
  have x := pow_le_pow_left₀ (by positivity)
    (Real.quadratic_le_exp_of_nonneg (x := a/256) (by positivity)) 256
  rw [← exp_natCast_mul,show (↑(256:ℕ):ℝ)*(a/256) = a by norm_num; ring] at x
  exact x

lemma expSupport9 {r z : ℝ} (hr : r ≤ 1) (hz : 0 ≤ z)
    (h : z * 2.7182818286 ≤ (1+(1-r)/256+((1-r)/256)^2/2)^256)
    (x : ℝ) (hx : 0 ≤ 1-(x-r)) : (1-(x-r))*z ≤ exp (-x) := by
  have e : z ≤ exp (-r) := by
    apply le_of_mul_le_mul_right _ (exp_pos 1)
    rw [← exp_add,add_comm]
    have b : 0 ≤ (1-r)/256 := by linarith
    have u := pow_le_pow_left₀ (by positivity) (Real.quadratic_le_exp_of_nonneg b) 256
    rw [← exp_natCast_mul,show (↑(256:ℕ):ℝ)*((1-r)/256) = 1 + -r by norm_num; ring] at u
    exact (mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le hz).trans (h.trans u)
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-(x-r))) (exp_pos (-r)).le
  rw [← exp_add,show -(x-r)+ -r = -x by ring] at t
  linarith only [mul_le_mul_of_nonneg_left e hx,t]

/-- For group prices interpolate the composed function at the endpoints.
The map w ↦ (w-b)/(1-w) is increasing and convex for w < 1. -/
def extra9 (b w : ℝ) := (1-b)^10*((w-b)/(1-w))

lemma extraMono9 {b x y : ℝ} (hb : b < 1) (h : x ≤ y) (hy : y < 1) :
    extra9 b x ≤ extra9 b y := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (1-b)^10)
  rw [div_le_div_iff₀ (by linarith : 0 < 1-x) (by linarith : 0 < 1-y)]
  nlinarith

lemma extraChord9 {b x l r u v : ℝ} (hb : b < 1) (hl : l ≤ x) (hr : x ≤ r)
    (hp : l < r) (hu : exp (-l) ≤ u) (hv : exp (-r) ≤ v) (u1 : u < 1) (v1 : v < 1) :
    (r-l)*extra9 b (exp (-x)) ≤ (r-x)*extra9 b u + (x-l)*extra9 b v := by
  let a := (r-x)/(r-l)
  let c := (x-l)/(r-l)
  have hd : 0 < r-l := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hc : 0 ≤ c := div_nonneg (by linarith) hd.le
  have e : a+c=1 := by unfold a c; field_simp; ring
  have hx : exp (-x) ≤ a*u+c*v := by
    unfold a c
    have q := expChord hl hr hp hu hv le_rfl
    field_simp
    linarith
  have h1 : a*u+c*v < 1 := by
    nlinarith [mul_pos (by linarith : 0 < 1-u) (by linarith : 0 < 1-v),
      mul_nonneg ha (sub_nonneg.mpr u1.le),mul_nonneg hc (sub_nonneg.mpr v1.le),
      mul_pos (show 0 < a+c by linarith) (show 0 < min (1-u) (1-v) by simp [u1,v1]),
      mul_le_mul_of_nonneg_left (min_le_left (1-u) (1-v)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (1-u) (1-v)) hc]
  have avg : extra9 b (a*u+c*v) ≤ a*extra9 b u+c*extra9 b v := by
    unfold extra9
    rw [mul_left_comm a,mul_left_comm c,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_nonneg (mul_nonneg ha hc)
      (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg (u-v)))
    field_simp [sub_pos.mpr h1,sub_pos.mpr u1,sub_pos.mpr v1]
    have ec : c = 1-a := by linarith
    rw [ec] at h ⊢
    linarith only [h]
  have m := (extraMono9 hb hx h1).trans avg
  unfold a c at m
  field_simp at m
  linarith
end
end Vizing
