module

public import Vizing.Round9Directed

@[expose] public section

namespace Vizing.VizingData
open Vizing.Round9
open Finset
set_option maxHeartbeats 1200000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (d : VizingData G H (3503/5000))

lemma params {j : ℕ} {J r : ℝ}
    (hj : j = 2 ∧ J = d.pt.A ∨ j = 3 ∧ J = d.pt.JU)
    (hr : 1 ≤ r) (hu : Point.slope j r ≤ 2*((j:ℝ)-1))
    (hb : 0 ≤ d.pt.side₀ j J r) :
    2 ≤ j ∧ 0 < J ∧ (∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) ∧ 0 ≤ d.pt.a j J r ∧ 0 ≤ d.pt.b' j J r := by
  have hJ : J ≤ j := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change 2 - d.y ≤ _
      norm_num; linarith [d.hy_pos]
    · change 3 - 2 * ((3503/5000 : ℝ) - d.x) / (1-d.x) ≤ _
      norm_num
      linarith [div_nonneg (show 0 ≤ 2*((3503/5000:ℝ)-d.x) by linarith [d.x_le_half])
        (show 0 ≤ 1-d.x by linarith [d.x_le_half])]
  have hb' : 0 ≤ d.pt.b' j J r := by
    unfold Point.b' Point.N
    unfold Point.side₀ at hb
    linarith
  have ha : 0 ≤ d.pt.a j J r := by
    have hy : d.pt.y ≤ 1/2 := d.y_le_half
    have hlow := mul_le_mul_of_nonneg_right hJ (sq_nonneg ((r-1)/((j:ℝ)-1)))
    unfold Point.a Point.price
    rcases hj with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num [Point.slope] at hu hlow ⊢
    · have hr2 : r ≤ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r),
        mul_nonneg (show 0 ≤ 2-r by linarith) (show 0 ≤ 3*r-2 by linarith)]
    · have hr3 : r ≤ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r),
        mul_nonneg (show 0 ≤ 3-r by linarith) (show 0 ≤ r by linarith)]
  refine ⟨by omega, ?_, ?_, ha, hb'⟩
  · rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change 0 < 2 - d.y
      linarith [d.y_le_half]
    · exact d.JU_pos9
  · intro C
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · push_cast
      exact admissible_A2 d.hn C
    · push_cast
      exact d.JU_adm9 C

lemma directed : d.pt.Directed := by
  refine ⟨d.x_le_half, d.row_first_sound9, d.row_cap_sound9, d.row_thin_sound9, d.shared, ?_, ?_, ?_⟩
  · intro u t hu hu' ht hh
    exact d.row_tang_sound9 hu hu' ht hh
  · intro j J r h hr hl hu hb
    obtain ⟨hj,hJ,hadm,_,hb'⟩ := d.params h hr hu hb
    exact d.row_swap_sound9 hj hJ hadm hr hl hu (sub_nonneg.mp hb) hb'
  · intro j J r t ρ h hr hl hu hb ht ht' hρ hρ' hc hc'
    obtain ⟨hj,hJ,hadm,ha,hb'⟩ := d.params h hr hu hb
    exact d.row_mix_sound9 hj hJ hadm hr hl hu (sub_nonneg.mp hb) ha hb' ht ht' hρ hρ' hc hc'

lemma nn : ∀ j, 0 ≤ d.pt.vec j := by
  intro j
  have h1 : 0 ≤ d.kVal - d.swap.reserve := by
    unfold reserve
    rw [d.swap_KVal]; linarith [d.swap.def_nn]
  have h2 : 0 ≤ d.KVal - d.reserve := by
    unfold reserve; linarith [d.def_nn]
  fin_cases j
  · exact d.vec_nonneg 0
  · exact h1
  · exact d.vec_nonneg 2
  · exact h2
  · exact d.vec_nonneg 4
  · exact d.vec_nonneg 5
  · exact d.vec_nonneg 6
  · exact d.vec_nonneg 7
  · exact d.vec_nonneg 8
  · exact d.vec_nonneg 9
  · exact d.vec_nonneg 10
  · exact d.swap.res_nn
  · exact d.res_nn
  · exact d.slack_nn
  · exact div_nonneg (Nat.cast_nonneg _) d.hmn_pos.le
  · exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) d.hmn_pos.le
  · exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) d.swap.hmn_pos.le
  · exact le_max_left _ _
  · exact zero_le_one

lemma facts (h : 0 ≤ d.pt.boundary) : d.pt.Facts := by
  refine ⟨d.directed, d.swap_pt ▸ d.swap.directed, ?_, ?_, h⟩
  · dsimp only [Point.edge,pt,Point.E₀,Point.C,Point.π,slack,Eval,pi]
    linarith [d.eH_nonneg]
  · dsimp only [Point.overlap,pt,core]
    linarith [le_max_right (0:ℝ)
      (d.vVal - d.y*d.zVal - d.reserve + d.VVal - d.x*d.ZVal - d.swap.reserve - d.Q0)]

end Vizing.VizingData
