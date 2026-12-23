module

public import Vizing.Admissible
public import Vizing.Round10Price

@[expose] public section

/-! Sampling with discounted residual witnesses. The finite averaging proof is
adapted from integer-domination-vizing/lean/Vizing/Rounding. -/
namespace Vizing.Round10
open Finset Real
set_option maxHeartbeats 1500000
section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Independent selection with omission probabilities exp(-l*r).
Costs can have either sign. -/
lemma average (l : ℝ) (hl : 0 ≤ l) (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (S : I → Finset V) (c : I → ℝ)
    (B : ℝ) (h : ∀ R : Finset V, B ≤ ∑ i, if Disjoint R (S i) then c i else 0) :
    B ≤ ∑ i, c i * exp (-l * ∑ v ∈ S i, r v) := by
  let f (s R : Finset V) (i : I) :=
    if Disjoint R (S i) then c i * exp (-l * ∑ v ∈ s ∩ S i, r v) else 0
  have step (s : Finset V) (R : Finset V) : B ≤ ∑ i, f s R i := by
    induction s using Finset.induction_on generalizing R with
    | empty => simpa [f] using h R
    | @insert v s hv ih =>
      let z := exp (-l*r v)
      have hz : 0 ≤ z := (exp_pos _).le
      have hz' : 0 ≤ 1-z := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [hr v]))
      calc
        B = z * B + (1-z) * B := by ring
        _ ≤ z * ∑ i, f s R i + (1-z) * ∑ i, f s (insert v R) i :=
          add_le_add (mul_le_mul_of_nonneg_left (ih R) hz)
            (mul_le_mul_of_nonneg_left (ih _) hz')
        _ = _ := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hi : v ∈ S i
          · have hi' : v ∉ s ∩ S i := by simp [hv]
            simp only [f, disjoint_insert_left, hi, not_true_eq_false, false_and, ite_false,
              insert_inter_of_mem hi, sum_insert hi', mul_add, exp_add, z]
            split <;> ring
          · simp only [f, disjoint_insert_left, hi, not_false_eq_true, true_and,
              insert_inter_of_notMem hi]
            ring
  simpa [f] using step univ ∅
end

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma block {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (g : V) :
    (univ \ closedNbhdSet H (layerG D g)).card + (layerG D g).card ≤
      (sliceG D (closedNbhd G g)).card := by
  let C := layerG D g
  let U := Finset.univ \ closedNbhdSet H C
  let openSlice := D.filter (fun p => p.1 ∈ closedNbhd G g ∧ p.1 ≠ g)
  have hU_le : U.card ≤ openSlice.card := by
    have hsub : U ⊆ openSlice.image Prod.snd := by
      intro h hh
      have hnot : h ∉ closedNbhdSet H C := (Finset.mem_sdiff.mp hh).2
      rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · have hne : g' ≠ g := by
          intro hge
          subst hge
          apply hnot
          exact mem_closedNbhdSet.mpr ⟨h, Finset.mem_image.mpr ⟨(g', h),
            Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, self_mem_closedNbhd H h⟩
        exact Finset.mem_image.mpr ⟨(g', h), Finset.mem_filter.mpr ⟨hmem, hg', hne⟩, rfl⟩
      · exfalso
        apply hnot
        exact mem_closedNbhdSet.mpr ⟨h', Finset.mem_image.mpr ⟨(g, h'),
          Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, mem_closedNbhd_comm.mp hh'⟩
    calc U.card ≤ (openSlice.image Prod.snd).card := Finset.card_le_card hsub
      _ ≤ openSlice.card := Finset.card_image_le
  -- The open slice + layer = closedNbhd slice.
  have hsplit : openSlice.card + (layerG D g).card = (sliceG D (closedNbhd G g)).card := by
    rw [card_layerG]
    have hdisj : Disjoint openSlice (sliceG D {g}) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [openSlice, sliceG, Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
      exact hp1.2.2 hp2.2
    have hunion : openSlice ∪ sliceG D {g} = sliceG D (closedNbhd G g) := by
      ext p
      simp only [openSlice, sliceG, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, hp1⟩)
        · exact ⟨h1, h2⟩
        · rw [hp1]; exact ⟨h1, self_mem_closedNbhd G g⟩
      · rintro ⟨h1, h2⟩
        by_cases heq : p.1 = g
        · exact Or.inr ⟨h1, heq⟩
        · exact Or.inl ⟨h1, h2, heq⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact (Nat.add_le_add_right hU_le _).trans hsplit.le

/-- An admissible intercept of slope three gives a bound with denominator 3.14. -/
theorem sampled {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hn : 0 < gamma H) (J : ℝ) (hj : 0 < J)
    (adm : ∀ C : Finset W, J * gamma H - 3 * C.card ≤
      ((univ \ closedNbhdSet H C).card : ℝ)) :
    J * gamma H * gamma G ≤ 157/50 * (D.card : ℝ) := by
  let n : ℝ := gamma H
  let r := J*n
  let a (g : V) : ℝ := (layerG D g).card
  let z (g : V) := a g / r
  let d (g : V) := eta J 3 (a g / n)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hr : 0 < r := mul_pos hj hn'
  have ha (g : V) : 0 ≤ a g := Nat.cast_nonneg _
  have hz (g : V) : 0 ≤ z g := div_nonneg (ha g) hr.le
  have total : ∑ g, a g = (D.card : ℝ) := by
    unfold a
    rw [← Nat.cast_sum, sum_card_layerG]
    simp [sliceG]
  have localBound (g : V) :
      r + (a g-r)*exp (-(27/20*z g)) +
        a g*(3-d g)*exp (-(27/20*(∑ i ∈ closedNbhd G g, z i))) ≤ 157/50*a g := by
    have scale (i : V) : r*z i = a i := mul_div_cancel₀ _ hr.ne'
    have yn : r*(∑ i ∈ closedNbhd G g, z i) = (sliceG D (closedNbhd G g)).card := by
      rw [mul_sum]; simp_rw [scale]
      unfold a
      rw [← Nat.cast_sum, sum_card_layerG]
    have yb : 1-2*z g ≤ ∑ i ∈ closedNbhd G g, z i := by
      apply le_of_mul_le_mul_left _ hr
      have w := block hD g
      rify at w
      have w' := adm (layerG D g)
      change r - 3 * a g ≤ _ at w'
      change _ + a g ≤ _ at w
      linarith [scale g]
    have de : d g = if z g < 1/3 then z g/(1-2*z g) else 1 := by
      unfold d eta z r
      norm_num
      have iff : a g / n < J / 3 ↔ a g / (J*n) < 1/3 := by field_simp
      simp only [iff]
      split
      · rename_i h
        field_simp at h
        have b : 0 < J*n - 2*a g := by linarith [ha g]
        have b1 : 0 < J-2*(a g/n) := by field_simp; linarith
        have b2 : 0 < 1-2*(a g/(J*n)) := by field_simp; linarith
        apply (div_eq_div_iff b1.ne' b2.ne').mpr
        field_simp
      · rfl
    have q := local_price _ _ _ (hz g)
      (single_le_sum (f := z) (fun i _ => hz i) (self_mem_closedNbhd G g)) yb de
    have v := mul_le_mul_of_nonneg_left q hr.le
    linear_combination v - (exp (-(27/20*z g)) +
      (3-d g)*exp (-(27/20*(∑ i ∈ closedNbhd G g, z i))) - 157/50) * scale g
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun i => a i-r) (fun i => a i*(3-d i))
  have det (R : Finset V) : r*gamma G - Fintype.card V*r ≤
      ∑ i, if Disjoint R (S i) then c i else 0 := by
    let U := univ \ closedNbhdSet G R
    have eq (g : V) : Disjoint R (closedNbhd G g) ↔ g ∈ U := by
      simp [U,disjoint_left,mem_closedNbhdSet,mem_closedNbhd_comm (u := g)]
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right,eq]
    rw [← sum_filter, ← sum_filter, show univ.filter (· ∉ R) = Rᶜ by ext; simp,
      show univ.filter (· ∈ U) = U by ext; simp, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have p := general_potential_ineq hD hn R 3 (by decide) J hj (by simpa using adm)
    dsimp only at p
    rw [card_filter_mem_eq_sum_layerG,card_filter_mem_eq_sum_layerG] at p
    push_cast at p
    have disc (g : V) : a g*(3-d g) = 3*a g - n*phi J 3 (a g/n) := by
      unfold d phi
      field_simp
    simp_rw [disc]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    have e1 : ∑ i ∈ Rᶜ, a i = D.card - ∑ i ∈ R, a i := by
      linarith [sum_add_sum_compl R a]
    have e2 : ∑ i ∈ U, a i = D.card - ∑ i ∈ closedNbhdSet G R, a i := by
      change ∑ i ∈ (closedNbhdSet G R)ᶜ, a i = _
      linarith [sum_add_sum_compl (closedNbhdSet G R) a]
    have sz : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    unfold r n a U at *
    linarith only [e1,e2,p,congrArg (fun x : ℝ => x * (J*(gamma H:ℝ))) sz]
  have av := average (27/20) (by norm_num) z hz S c _ det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have lh := sum_le_sum (s := univ) (fun g _ => localBound g)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,total] at lh
  change r*gamma G ≤ _
  linarith only [lh,av]
end Vizing.Round10

namespace Vizing
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Capacity two on a single factor suffices. The statement also covers empty factors. -/
theorem vizing_sampled (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    150 * gamma G * gamma H ≤ 157 * gamma (boxProd G H) + 50 * gamma G * rho2 H := by
  classical
  by_cases hn : gamma H = 0
  · simp [hn]
  replace hn := Nat.pos_of_ne_zero hn
  have pn : 0 < (gamma H : ℝ) := Nat.cast_pos.mpr hn
  let J := 3 - (rho2 H : ℝ) / gamma H
  have eq : J * gamma H = 3 * gamma H - (rho2 H : ℝ) := by
    unfold J
    rw [sub_mul, div_mul_cancel₀ _ pn.ne']
  have bound : J * gamma H * gamma G ≤ 157/50 * (gamma (boxProd G H) : ℝ) := by
    by_cases h : 0 < J
    · obtain ⟨D, hd, he⟩ := exists_min_cover (boxProd G H) Finset.univ
      have a := Round10.sampled (G := G) (H := H) hd hn J h (admissible_J2 hn)
      rw [he] at a
      exact a
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) pn.le)
      (Nat.cast_nonneg _)).trans (by positivity)
  rw [eq] at bound
  have h : 150 * (gamma G : ℝ) * gamma H ≤
      157 * (gamma (boxProd G H) : ℝ) + 50 * (gamma G : ℝ) * rho2 H := by linarith
  exact_mod_cast h

theorem vizing_three_quarters (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : 200 * rho2 H ≤ 129 * gamma H) :
    3 * gamma G * gamma H ≤ 4 * gamma (boxProd G H) := by
  linarith [vizing_sampled G H, Nat.mul_le_mul_left (gamma G) h]
end Vizing
