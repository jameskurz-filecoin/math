module
public import Mathlib.Tactic

public section
namespace TSP

private lemma axis (x : ℝ) (hx : 0 ≤ x) : (1 - 2*x)*x^2 ≤ 1/16 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*x + 1/3 by linarith) (sq_nonneg (x - 1/3))]

private lemma corner {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hs : 1 ≤ x+y) :
    (1-2*x)*x^2 + (1-2*y)*y^2 + x^2*y^2 ≤ 1/16 := by
  have h₁ : (1-2*x)*x^2 + (1-2*y)*y^2 ≤ -(x+y-1)*(x+y)^2/2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3*(x+y)-1 by linarith) (sq_nonneg (x-y))]
  have h₂ : x^2*y^2 ≤ (x+y)^4/16 := by
    nlinarith [mul_nonneg (sq_nonneg (x-y))
      (show 0 ≤ (x+y)^2 + 4*x*y by positivity)]
  have h₃ : ∀ z : ℝ, 1 ≤ z → z ≤ 2 → -(z-1)*z^2/2 + z^4/16 ≤ 1/16 := by
    intro z hz h
    have : 0 ≤ -z^3 + 7*z^2 - z - 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 2-z by linarith) (sq_nonneg z)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) this]
  linarith [h₃ (x+y) hs (by linarith)]

private lemma endpoints {u v a b c : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (h₀ : b ≤ c) (h₁ : a*v+b ≤ c) : a*u+b ≤ c := by
  rcases le_total a 0 with ha | ha
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha hu]
  · linarith [mul_le_mul_of_nonneg_left hv ha]

/-- Shift the *axes* by d instead of clipping both minors. This costs only 4d. -/
theorem bilinearBound {L l U V d : ℝ} (hd : 0 ≤ d) (hs : 1 ≤ L+l)
    (hL : 0 ≤ L) (hl : 0 ≤ l) (hL' : L+d ≤ 1) (hl' : l+d ≤ 1)
    (hu : 0 ≤ U) (hu' : U ≤ (L+d)^2) (hv : 0 ≤ V) (hv' : V ≤ (l+d)^2) :
    (1-2*L)*U + (1-2*l)*V + U*V ≤ 1/16 + 4*d := by
  set x := L+d
  set y := l+d
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have h : (1-2*x)*U + (1-2*y)*V + U*V ≤ 1/16 := by
    rw [show (1-2*x)*U + (1-2*y)*V + U*V = (1-2*x+V)*U + (1-2*y)*V by ring]
    apply endpoints hu hu'
    · nlinarith [endpoints (a := 1-2*y) (b := 0) hv hv' (by norm_num : (0:ℝ) ≤ 1/16)
        (by linarith [axis y hy])]
    · rw [show (1-2*x+V)*x^2 + (1-2*y)*V = (1-2*y+x^2)*V+(1-2*x)*x^2 by ring]
      apply endpoints hv hv' (axis x hx)
      linarith [corner hx hy hL' hl' (by linarith)]
  have hu1 : U ≤ 1 := by nlinarith
  have hv1 : V ≤ 1 := by nlinarith
  dsimp [x,y] at h
  nlinarith [mul_le_mul_of_nonneg_left hu1 hd, mul_le_mul_of_nonneg_left hv1 hd]

end TSP
