module

public import Vizing.Rows
public import Vizing.Solooutside1
public import Vizing.Solooutside2
public import Vizing.Soloinside1
public import Vizing.Soloinside2

/-! Normalized row costs. Each packing vertex receives its fee times the residual
mass in its closed neighborhood. Two distinct packed neighbors cost less
than a single neighbor of weight two, compensating for the weaker exponent. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

def frac (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ) : ℝ := (m : ℝ) / gamma H

def heavy (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) :=
  univ.filter fun g => 0.1585 ≤ frac H (supp F g).card

def boost (i : ℕ) (a : ℝ) := if i = 1 then max 0 (a-0.45) else 0

def rate (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (w : V → ℕ) (g : V) :=
  frac H (rest F w g) + boost (w g) (frac H (supp F g).card)

lemma boost_nn (i : ℕ) (a : ℝ) : 0 ≤ boost i a := by
  unfold boost
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma reserve (b : Bool) (hw : IsTwoPacking G w) (g : V) :
    (∑ u ∈ closedNbhd G g, fee b (w u)) ≤ fee2 b ∧
    (near G w g = 2 → (∑ u ∈ closedNbhd G g, fee b (w u)) ≤ 0.174) := by
  have he (u : V) : fee b (w u) ≤ fee2 b / 2 * w u ∧
      fee b (w u) ≤ 0.4 * w u - 0.313 * flag w u := by
    have hu := hw.le_two u
    unfold fee flag
    cases b <;> interval_cases w u <;> norm_num [fee2]
  have ht : (∑ u ∈ closedNbhd G g, (w u : ℝ)) ≤ 2 := by exact_mod_cast hw g
  constructor
  · have hh := sum_le_sum (s := closedNbhd G g) (fun u _ => (he u).1)
    rw [← mul_sum] at hh
    nlinarith [(ranges b).2.2.1]
  intro h
  have hd : 2 ≤ ∑ u ∈ closedNbhd G g, (flag w u : ℝ) := by
    have he : 2 ≤ ∑ u ∈ closedNbhd G g, flag w u :=
      h.ge.trans (sum_le_sum_of_subset (erase_subset _ _))
    exact_mod_cast he
  have hh := sum_le_sum (s := closedNbhd G g) (fun u _ => (he u).2)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hh
  linarith

lemma extra (b : Bool) {a r c e : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hc : c ≤ fee2 b) (he : 0 ≤ e) :
    J b + (r-J b)*q (r+e) + c*(r+e) ≤ J b*(1-q a) + a*q a + c*a +
        J b*(r-a) + (J b*0.42+fee2 b)*e := by
  have hq : q a - q (r+e) ≤ 0.42*(r+e-a) := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.42*(r+e-a))) (qpos a).le
    unfold q at *
    rw [← Real.exp_add, show -0.42*(r+e-a)+-0.42*a = -0.42*(r+e) by ring] at hh
    have ht := mul_le_mul_of_nonneg_left (qle ha) (show 0 ≤ r+e-a by linarith)
    unfold q at ht
    linarith
  have h1 := mul_le_mul_of_nonneg_left (qmono (show a ≤ r+e by linarith)) ha
  have h2 := mul_le_mul_of_nonneg_left (qle (show 0 ≤ r+e by linarith)) (sub_nonneg.mpr har)
  have hj := ranges b
  have hl : 1 + c + 0.42*J b ≤ J b := by linarith [hj.1,hj.2.2.2]
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ J b by linarith [hj.1]),
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr har), mul_le_mul_of_nonneg_right hc he]

lemma localCost (b : Bool) {a r t y c m : ℝ} {i d : ℕ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hat : a ≤ t) (ht : t = r + if i = 0 then 0 else a)
    (hm : Layer b a m) (hi : i ≠ 0 → 0.1585 ≤ a) (hd : d+i ≤ 2)
    (hb : r+(4-(d : ℝ))*m ≤ y)
    (hb' : d+i = 2 → r+4*m-0.45*d ≤ y)
    (hc : c ≤ fee2 b) (hc' : d = 2 → c ≤ 0.174) :
    J b + (r-J b)*q (r+boost i a) + price b a*q y + J b/3*i +
      c*(r+boost i a) ≤ J b*t + fee b i*y := by
  have hm0 := hm.1
  by_cases h : i = 0
  · subst i
    simp only [ite_true,add_zero] at ht
    subst t
    have he := extra b ha hat hc (boost_nn 0 a)
    norm_num [fee,boost] at he ⊢
    by_cases hd2 : d = 2
    · subst d
      norm_num at hb
      have hh := outside2 b (y := y) ha hm (by linarith) (by norm_num at hb'; linarith)
      linarith [mul_le_mul_of_nonneg_right (hc' rfl) ha]
    have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have hh := outside1 b (y := y) ha hm (by nlinarith)
    unfold fee2 at hc
    linarith [mul_le_mul_of_nonneg_right hc ha]
  have he := extra b le_rfl hr hc (boost_nn i a)
  have ha' := hi h
  simp only [ite_eq_right h] at ht
  subst t
  rw [price, ite_eq_right (not_lt.mpr ha')]
  have q0 : q 0 = 1 := by simp [q]
  rw [q0] at he
  rcases (show i = 1 ∨ i = 2 by omega) with h'|h' <;> subst i <;>
    norm_num [boost,fee] at he ⊢
  · have hd1 : d ≤ 1 := by omega
    have hh := inside1 b (y := y) ha' hm (by interval_cases d <;> norm_num at hb <;> linarith)
      (by interval_cases d <;> norm_num at hb hb' <;> linarith)
    linarith
  · have : d = 0 := by omega
    subst d
    norm_num at hb
    have hh := inside2 b (y := y) ha' hm (by linarith)
    linarith

lemma layerReal {b : Bool} (hs : Small H b) (hn : 0 < gamma H) (C : Finset W) :
    Layer b (frac H C.card) (frac H (misses H C).card) := by
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2,h3,h4,h6⟩ := layer hs C
  cases b <;> norm_num [base,Layer,J,frac] at * <;>
    (split_ands <;> field_simp <;> rify at h1 h2 h3 h4 h6 <;>
      linarith [Nat.cast_nonneg (α := ℝ) (misses H C).card])

lemma rowCost {b : Bool} (hf : Good G H F) (hs : Small H b) (hn : 0 < gamma H)
    (hw : IsTwoPackingOn G (heavy H F) w) (g : V) :
    let r := rate H F w
    let y := ∑ u ∈ closedNbhd G g, r u
    J b + (frac H (rest F w g)-J b)*q (r g) +
      price b (frac H (supp F g).card)*q y + J b/3*w g +
      (∑ u ∈ closedNbhd G g, fee b (w u))*r g ≤
      J b*frac H (mass F g) + fee b (w g)*y := by
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  obtain ⟨hc,hc'⟩ := reserve b hw.1 g
  have hd := near_le hw.1 g
  have eq (u : V) : frac H (mass F u) = frac H (rest F w u) +
      if w u = 0 then 0 else frac H (supp F u).card := by
    have he := rest_eq F w u
    unfold frac
    split <;> rename_i hh <;> simp [hh] at he <;> rw [← he] <;> push_cast <;> ring
  apply localCost b (m := frac H (misses H (supp F g)).card) (d := near G w g)
  · unfold frac; positivity
  · unfold frac; positivity
  · unfold frac; gcongr; exact mass_ge F g
  · exact eq g
  · exact layerReal hs hn _
  · intro h
    exact (mem_filter.mp (show g ∈ heavy H F from Classical.byContradiction fun he => h (hw.2 g he))).2
  · exact hd
  · have e : ((↑(4-near G w g : ℕ) : ℝ) * (misses H (supp F g)).card) ≤
        ∑ u ∈ (closedNbhd G g).erase g, (rest F w u : ℝ) := by exact_mod_cast rem_total hf w g
    rw [Nat.cast_sub (by omega : near G w g ≤ 4)] at e
    rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
    refine add_le_add (le_add_of_nonneg_right (boost_nn _ _)) ?_
    refine le_trans ?_ (sum_le_sum (s := (closedNbhd G g).erase g)
      (fun u _ => show frac H (rest F w u) ≤ rate H F w u from le_add_of_nonneg_right (boost_nn _ _)))
    unfold frac
    rw [← sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by push_cast at e; exact e) hp.le
  · intro hd'
    let N := (closedNbhd G g).erase g
    have hh : ∑ u ∈ N, w u ≤ ∑ u ∈ N, flag w u := by
      have hu := hw.1 g
      rw [← sum_erase_add _ _ (self_mem_closedNbhd G g)] at hu
      unfold near at hd'
      unfold N
      omega
    have hunit (u : V) (hu : u ∈ N) : w u ≤ 1 := by
      have hsub := sum_le_sum (s := N.erase u)
        (fun v _ => show flag w v ≤ w v by unfold flag; split <;> omega)
      rw [← sum_erase_add _ _ hu, ← sum_erase_add (f := flag w) _ hu] at hh
      unfold flag at hh hsub
      split at hh <;> omega
    have hcost : ∑ u ∈ N, frac H (mass F u) ≤
        ∑ u ∈ N, (rate H F w u + 0.45*(flag w u : ℝ)) := by
      apply sum_le_sum
      intro u hu
      rw [eq u]
      unfold rate boost flag
      have := hunit u hu
      interval_cases w u <;> norm_num; linarith [le_max_right (0:ℝ) (frac H (supp F u).card-0.45)]
    rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at hcost
    have hfull : 4*(misses H (supp F g)).card ≤ ∑ u ∈ N, mass F u := by
      simpa [near,flag,rest,remF,mass,N] using rem_total hf (fun _ => 0) g
    have hreal : 4*frac H (misses H (supp F g)).card ≤ ∑ u ∈ N, frac H (mass F u) := by
      unfold frac
      rw [← sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfull) hp.le
    rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
    have hs0 : frac H (rest F w g) ≤ rate H F w g := le_add_of_nonneg_right (boost_nn _ _)
    unfold near
    unfold N at *
    linarith
  · exact hc
  · exact hc'
end
end Vizing
