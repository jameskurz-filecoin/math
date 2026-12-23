module
public import Vizing.SoloCover
public import Vizing.PriceSolo0
public import Vizing.PriceSolo1
public import Vizing.PriceSolo2
public import Vizing.PriceSolo3

/-! Restore the excess over support. Rates and profit offers for the two packed types. -/
@[expose] public section
namespace Vizing
open Real
noncomputable section
set_option maxHeartbeats 3000000

def smRate (w : ℕ) (t a c : ℝ) :=
  if w = 0 then t else if w = 1 then max 0 (a-0.2543)+(t-a) else 0.547*c+(t-a)
def smOffer (w : ℕ) (p : ℝ) :=
  if w = 0 then p else if w = 1 then max 0 (p-0.2543) else 0
def smF (w : ℕ) : ℝ := if w = 0 then 0 else if w = 1 then 0.03184 else 0.0732
def smG (w : ℕ) : ℝ := if w = 0 then 0 else if w = 1 then 0.0504 else 0.1463

variable {t p a c s A B O f g v : ℝ}

lemma smRaise {r l u : ℝ} (hr : 0 ≤ r) (_ha : 0 ≤ A) (hl : r ≤ l) (hu : 0 ≤ u) :
    3.19635-(3.19635-u)*exp (-(0.441*l))+3.19635/3*exp (-(0.441*(l+A))) ≤
    3.19635*(1-exp (-(0.441*r))+exp (-(0.441*(r+A)))/3+0.441*(l-r))+u := by
  have e := soloExtra r (l-r) (by linarith) hr
  rw [show r+(l-r)=l by ring] at e
  have q := exp_le_exp.mpr (by linarith : -(0.441*(l+A)) ≤ -(0.441*(r+A)))
  have b := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -(0.441*l) ≤ 0)) hu
  linarith only [e,q,b]

lemma smLocalOne (hs : 0 ≤ s) (hsa : s ≤ a) (hu : a ≤ 1) (ht : a ≤ t)
    (hp : p ≤ s+2*(t-a)) (ha : 0 ≤ A) (ho : 0 ≤ O)
    (lay : SoloLayer (a-2*s/3) (B/3)) (floorA : 0.152 ≤ a)
    (loss : B ≤ A+0.2543) (op : 9*(1-a) ≤ A+2*O+0.7629)
    (hf : f ≤ 0.03184) (hg : g ≤ 0.0504) :
    SmLocal 1 t (smRate 1 t a c) (t-a) (3.19635/3) A (smOffer 1 p) O f g (smF 1) (smG 1) := by
  let r := max 0 (a-0.2543)
  have m : 1-exp (-(0.441*r))+exp (-(0.441*(r+A)))/3+1/3+0.03184*r-
      0.03184*A-0.0504*O+0.0504*max 0 (s-0.2543) ≤ a := by
    unfold r
    rcases le_total a 0.2543 with lo|hi
    · rw [max_eq_left (by linarith : a-0.2543 ≤ 0),max_eq_left (by linarith : s-0.2543 ≤ 0)]
      simpa using soloOneA a s A B hs hsa hu ha lay floorA O ho loss op lo
    rw [max_eq_right (by linarith : 0 ≤ a-0.2543)]
    rcases le_total (s-0.2543) 0 with q|q
    · rw [max_eq_left q]
      simpa using soloOneB a s A B hs hsa hu ha lay floorA O ho loss op hi
    rw [max_eq_right q]
    exact soloOneC a s A B hs hsa hu ha lay floorA O ho loss op hi
  have rn : 0 ≤ r := le_max_left _ _
  have h := smRaise (l := r+(t-a)) rn ha (by linarith) (sub_nonneg.mpr ht)
  have pn : 0 ≤ max (0:ℝ) (p-0.2543) := le_max_left _ _
  have pl : max 0 (p-0.2543) ≤ max 0 (s-0.2543)+2*(t-a) :=
    max_le (by linarith [le_max_left (0:ℝ) (s-0.2543)]) (by linarith [le_max_right (0:ℝ) (s-0.2543)])
  simp only [SmLocal,smRate,smOffer,smF,smG,one_ne_zero,ite_false,ite_true,Nat.cast_one]
  unfold r at *
  linarith only [m,h,pl,ht,mul_le_mul_of_nonneg_right hf (add_nonneg rn (sub_nonneg.mpr ht)),
    mul_le_mul_of_nonneg_right hg pn]

lemma smLocalTwo (hs : 0 ≤ s) (hsc : s ≤ c) (hca : c ≤ a) (hc : c ≤ s+(t-a))
    (hu : a ≤ 1) (ht : a ≤ t) (ha : 0 ≤ A) (ho : 0 ≤ O)
    (lay : SoloLayer (a-2*s/3) (B/3)) (floorA : 0.152 ≤ a)
    (loss : B ≤ A) (op : 9*(1-a) ≤ A+2*O) :
    SmLocal 2 t (smRate 2 t a c) (t-a) (3.19635/3) A (smOffer 2 p) O 0 0 (smF 2) (smG 2) := by
  have m := soloTwo a s A B hs (hsc.trans hca) hu ha lay floorA O ho loss op
  have h := smRaise (r := 0.547*s) (l := 0.547*c+(t-a)) (by positivity) ha
    (by linarith) (sub_nonneg.mpr ht)
  dsimp only at m
  simp only [SmLocal,smRate,smOffer,smF,smG,OfNat.ofNat_ne_zero,ite_false,
    show (2:ℕ) ≠ 1 by decide,Nat.cast_ofNat]
  linarith only [m,h,hc,ht]

lemma smLocalZero (hp : 0 ≤ p) (ht : p ≤ t) (hu : t ≤ 1) (ha : 0 ≤ A)
    (lay : SoloLayer (t-2*p/3) (B/3)) (vn : 0 ≤ v) (vh : v ≤ 3.19635/3) (vt : v ≤ 7*t)
    (loss : B ≤ A+0.5086) (hf : f ≤ 0.06368) (hg : g ≤ 0.1008) :
    SmLocal 0 t t t v A p O f g 0 0 := by
  have m := soloPlain t p A B hp ht hu ha lay v vn vh vt loss
  dsimp only at m
  simp only [SmLocal,Nat.cast_zero]
  linarith only [m,mul_le_mul_of_nonneg_right hf (hp.trans ht),mul_le_mul_of_nonneg_right hg hp]

lemma smLocalOutside (hp : 0 ≤ p) (ht : p ≤ t) (hf : f ≤ 0.0732) (hg : g ≤ 0.1463) :
    SmLocal 0 t t t 0 A p O f g 0 0 := by
  have e := add_one_le_exp (-(0.441*t))
  have m := exp_le_one_iff.mpr (by linarith : -(0.441*t) ≤ 0)
  simp only [SmLocal,Nat.cast_zero]
  linarith only [hp,ht,e,mul_le_mul_of_nonneg_left m (hp.trans ht),
    mul_le_mul_of_nonneg_right hf (hp.trans ht),mul_le_mul_of_nonneg_right hg hp]
end
end Vizing
