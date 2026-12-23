module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

/-! The scalar inequality for a sampled cover at slope three. -/
namespace Vizing.Round10
open Real Finset
set_option maxHeartbeats 2000000

private noncomputable def P (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24
private noncomputable def B (z : ℝ) := 157/50-1-(1-z)*(27/20)*(1-(27/20*z)/2+(27/20*z)^2/6)

private lemma upper (x : ℝ) (hx : 0 ≤ x) : P x ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold P
  linarith

private lemma lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  have h := (abs_le.mp (Real.exp_bound (x := -x) (by simpa [abs_of_nonneg hx] using hx') (by decide : 0 < 5))).1
  norm_num [sum_range_succ, Nat.factorial,abs_of_nonneg hx] at h
  linarith [show 0 ≤ x^4*(1-x) by exact mul_nonneg (pow_nonneg hx 4) (by linarith), pow_nonneg hx 4]

private lemma poly (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    3-7*z ≤ B z * (1-2*z) * P (27/20*(1-2*z)) := by
  rw [← sub_nonneg]
  unfold P B
  rcases le_total z (2/9) with h|h
  · have ha : 0 ≤ z - 0 := by linarith
    have hb : 0 ≤ 2/9 - z := by linarith
    apply le_of_le_of_eq (b :=
      (53280347123493/32768000000) * (z - 0)^0 * (2/9 - z)^8 +
      (10346845825019763/131072000000) * (z - 0)^1 * (2/9 - z)^7 +
      (451006159081436163/1310720000000) * (z - 0)^2 * (2/9 - z)^6 +
      (412818700966098327/655360000000) * (z - 0)^3 * (2/9 - z)^5 +
      (155628593249513967/262144000000) * (z - 0)^4 * (2/9 - z)^4 +
      (7702784239953177/26214400000) * (z - 0)^5 * (2/9 - z)^3 +
      (718226030983149/10485760000) * (z - 0)^6 * (2/9 - z)^2 +
      (5926677330249/1048576000) * (z - 0)^7 * (2/9 - z)^1 +
      (189582542253/419430400) * (z - 0)^8 * (2/9 - z)^0)
    · positivity
    · ring
  · have ha : 0 ≤ z - 2/9 := by linarith
    have hb : 0 ≤ 1/3 - z := by linarith
    apply le_of_le_of_eq (b :=
      (189582542253/1638400) * (z - 2/9)^0 * (1/3 - z)^8 +
      (5448275204931/8192000) * (z - 2/9)^1 * (1/3 - z)^7 +
      (667993807824759/163840000) * (z - 2/9)^2 * (1/3 - z)^6 +
      (14529387011770503/819200000) * (z - 2/9)^3 * (1/3 - z)^5 +
      (43492464166400487/1024000000) * (z - 2/9)^4 * (1/3 - z)^4 +
      (586821314053177101/10240000000) * (z - 2/9)^5 * (1/3 - z)^3 +
      (901324020555983187/20480000000) * (z - 2/9)^6 * (1/3 - z)^2 +
      (73910904773691807/4096000000) * (z - 2/9)^7 * (1/3 - z)^1 +
      (31505083224393033/10240000000) * (z - 2/9)^8 * (1/3 - z)^0)
    · positivity
    · ring

lemma local_price (z y d : ℝ) (hz : 0 ≤ z) (hy : z ≤ y) (hl : 1-2*z ≤ y)
    (hd : d = if z < 1/3 then z/(1-2*z) else 1) :
    1-(1-z)*exp (-(27/20*z)) + z*(3-d)*exp (-(27/20*y)) ≤ 157/50*z := by
  have he := Real.exp_le_exp.mpr (show -(27/20*y) ≤ -(27/20*z) by linarith)
  split_ifs at hd with h
  · have hp : 0 < 1-2*z := by linarith
    have pp := poly z hz h.le
    have bp : 0 ≤ B z := by
      have a : 0 < B z * (1-2*z) * P (27/20*(1-2*z)) := by linarith
      have p : 0 < P (27/20*(1-2*z)) := by unfold P; positivity
      exact (pos_of_mul_pos_left (pos_of_mul_pos_left a p.le) hp.le).le
    have e := (upper (27/20*(1-2*z)) (by positivity)).trans
      (Real.exp_le_exp.mpr (show 27/20*(1-2*z) ≤ 27/20*y by linarith))
    have major : (3-d)*exp (-(27/20*y)) ≤ B z := by
      rw [hd, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      rw [sub_le_comm, le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left e (mul_nonneg bp hp.le)]
    have base := lower (27/20*z) (by positivity) (by linarith)
    unfold B at major
    linarith only [mul_le_mul_of_nonneg_left major hz,
      mul_le_mul_of_nonneg_left base (show 0 ≤ 1-z by linarith)]
  · rw [hd]
    have hq : exp (-(27/20*z)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left he hz,
      mul_le_mul_of_nonneg_left hq (show 0 ≤ 3*z-1 by linarith)]
end Vizing.Round10
