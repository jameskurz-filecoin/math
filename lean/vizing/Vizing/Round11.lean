module

public import Vizing.Round10
public import Vizing.MathlibBridge

@[expose] public section

/-! A slope-four partial cover certificate for ordinary domination. -/
namespace Vizing.Round11
open Real Finset
set_option maxHeartbeats 1800000

private noncomputable def P (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24
private noncomputable def Q (x : ℝ) := 1-x+x^2/2-x^3/6

private lemma upper (x : ℝ) (hx : 0 ≤ x) : P x ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold P
  linarith

private lemma lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Q x ≤ exp (-x) := by
  have h := (abs_le.mp (Real.exp_bound (x := -x) (by simpa [abs_of_nonneg hx] using hx') (by decide : 0 < 5))).1
  norm_num [sum_range_succ, Nat.factorial,abs_of_nonneg hx] at h
  unfold Q
  linarith [show 0 ≤ x^4*(1-x) by exact mul_nonneg (pow_nonneg hx 4) (by linarith), pow_nonneg hx 4]

private lemma poly (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let u := 4-3*t
    let p := P (8/3*(1-t))
    4*u*p*(1-t) ≤ ((4-t)*u*p-t*(4*u-t))*Q (2/3*t) := by
  dsimp only
  have hp : 0 ≤ 1-t := by linarith
  rw [← sub_nonneg]
  apply le_of_le_of_eq (b := t*(1-t)*(
    476/729*(1-t)^7 + 125092/2187*t*(1-t)^6 + 3548356/19683*t^2*(1-t)^5 +
    4591588/19683*t^3*(1-t)^4 + 338972/2187*t^4*(1-t)^3 +
    116780/2187*t^5*(1-t)^2 + 1868/243*t^6*(1-t) + 4/81*t^7))
  · positivity
  · unfold P Q
    ring

lemma price (t y d : ℝ) (ht : 0 ≤ t) (hy : t ≤ y) (hl : 4-3*t ≤ y)
    (hd : d = if t < 1 then t/(4-3*t) else 1) :
    4+(t-4)*exp (-(2/3*t))+t*(4-d)*exp (-(2/3*y)) ≤ 4*t := by
  have he := Real.exp_le_exp.mpr (show -(2/3*y) ≤ -(2/3*t) by linarith)
  split_ifs at hd with h
  · let u := 4-3*t
    let p := P (8/3*(1-t))
    let e := exp (-(2/3*t))
    have hu : 1 ≤ u := by unfold u; linarith
    have hp : 1 ≤ p := by
      have a : 0 ≤ 8/3*(1-t) := by linarith
      unfold p P
      linarith [sq_nonneg (8/3*(1-t)),pow_nonneg a 3,pow_nonneg a 4]
    have he' : p*exp (-(2/3*y)) ≤ e := by
      calc
        _ ≤ exp (8/3*(1-t))*exp (-(2/3*y)) :=
          mul_le_mul_of_nonneg_right (upper _ (by linarith)) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hud : u*d = t := by rw [hd]; exact mul_div_cancel₀ _ (show u ≠ 0 by linarith)
    have hs : 0 ≤ t*(4*u-t) := mul_nonneg ht (by linarith)
    have hk : 0 ≤ (4-t)*u*p-t*(4*u-t) := by
      have : u ≤ u*p := le_mul_of_one_le_right (by linarith) hp
      nlinarith [show 0 ≤ (1-t)*(4-t) by exact mul_nonneg (by linarith) (by linarith),
        show 0 ≤ (1-t)^2 by positivity, show u = 4-3*t from rfl,
        mul_nonneg (show 0 ≤ 4-t by linarith) (sub_nonneg.mpr this)]
    have hb : 4*u*p*(1-t) ≤ ((4-t)*u*p-t*(4*u-t))*e :=
      (poly t ht h.le).trans (mul_le_mul_of_nonneg_left (lower _ (by linarith) (by linarith)) hk)
    apply le_of_mul_le_mul_left _ (show 0 < u*p by nlinarith)
    change u*p*(4+(t-4)*e+_ ) ≤ _
    linear_combination hb + t*(4*u-t)*he' - p*t*exp (-(2/3*y))*hud
  · rw [hd]
    have hq : exp (-(2/3*t)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (sub_nonneg.mpr hq)]

-- The layer count and averaging pattern follow Vizing.Round10.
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

theorem sampled {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hn : 0 < gamma H) (J : ℝ) (hj : 0 < J)
    (adm : ∀ C : Finset W, J * gamma H - 4 * C.card ≤
      ((univ \ closedNbhdSet H C).card : ℝ)) :
    J * gamma H * gamma G ≤ 4 * (D.card : ℝ) := by
  let n : ℝ := gamma H
  let r := J*n/4
  let a (g : V) : ℝ := (layerG D g).card
  let z (g : V) := a g / r
  let d (g : V) := eta J 4 (a g / n)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hr : 0 < r := by unfold r; positivity
  have ha (g : V) : 0 ≤ a g := Nat.cast_nonneg _
  have hz (g : V) : 0 ≤ z g := div_nonneg (ha g) hr.le
  have total : ∑ g, a g = (D.card : ℝ) := by
    unfold a
    rw [← Nat.cast_sum, sum_card_layerG]
    simp [sliceG]
  have localBound (g : V) :
      4*r + (a g-4*r)*exp (-(2/3*z g)) +
        a g*(4-d g)*exp (-(2/3*(∑ i ∈ closedNbhd G g, z i))) ≤ 4*a g := by
    have scale (i : V) : r*z i = a i := mul_div_cancel₀ _ hr.ne'
    have yn : r*(∑ i ∈ closedNbhd G g, z i) = (sliceG D (closedNbhd G g)).card := by
      rw [mul_sum]; simp_rw [scale]
      unfold a
      rw [← Nat.cast_sum, sum_card_layerG]
    have yb : 4-3*z g ≤ ∑ i ∈ closedNbhd G g, z i := by
      apply le_of_mul_le_mul_left _ hr
      have w := block hD g
      rify at w
      have w' := adm (layerG D g)
      change J*n - 4 * a g ≤ _ at w'
      have er : 4*r = J*n := by unfold r; ring
      change _ + a g ≤ _ at w
      linarith [scale g]
    have de : d g = if z g < 1 then z g/(4-3*z g) else 1 := by
      unfold d eta z r
      norm_num
      have iff : a g / n < J / 4 ↔ a g / (J*n/4) < 1 := by field_simp
      simp only [iff]
      split
      · rename_i h
        field_simp at h
        have b1 : 0 < J-3*(a g/n) := by field_simp; linarith [ha g]
        have b2 : 0 < 4-3*(a g/(J*n/4)) := by field_simp; linarith [ha g]
        apply (div_eq_div_iff b1.ne' b2.ne').mpr
        field_simp
      · rfl
    have q := price _ _ _ (hz g)
      (single_le_sum (f := z) (fun i _ => hz i) (self_mem_closedNbhd G g)) yb de
    have v := mul_le_mul_of_nonneg_left q hr.le
    linear_combination v - (exp (-(2/3*z g)) +
      (4-d g)*exp (-(2/3*(∑ i ∈ closedNbhd G g, z i))) - 4) * scale g
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun i => a i-4*r) (fun i => a i*(4-d i))
  have det (R : Finset V) : 4*r*gamma G - Fintype.card V*(4*r) ≤
      ∑ i, if Disjoint R (S i) then c i else 0 := by
    let U := univ \ closedNbhdSet G R
    have eq (g : V) : Disjoint R (closedNbhd G g) ↔ g ∈ U := by
      simp [U,disjoint_left,mem_closedNbhdSet,mem_closedNbhd_comm (u := g)]
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right,eq]
    rw [← sum_filter, ← sum_filter, show univ.filter (· ∉ R) = Rᶜ by ext; simp,
      show univ.filter (· ∈ U) = U by ext; simp, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have p := general_potential_ineq hD hn R 4 (by decide) J hj (by simpa using adm)
    dsimp only at p
    rw [card_filter_mem_eq_sum_layerG,card_filter_mem_eq_sum_layerG] at p
    push_cast at p
    have disc (g : V) : a g*(4-d g) = 4*a g - n*phi J 4 (a g/n) := by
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
  have av := Round10.average (2/3) (by norm_num) z hz S c _ det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have lh := sum_le_sum (s := univ) (fun g _ => localBound g)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,total] at lh
  have er : 4*r = J*gamma H := by unfold r n; ring
  linarith only [lh,av,congrArg (fun x : ℝ => x * gamma G) er]

/-- Charge four per center and one per remaining target. -/
def FourBound (H : SimpleGraph W) [DecidableRel H.Adj] (b : ℕ) : Prop :=
  ∀ C : Finset W, b ≤ 4*C.card + (univ \ closedNbhdSet H C).card

theorem placement {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {b : ℕ} (h : FourBound H b) :
    gamma G * b ≤ 4 * D.card := by
  by_cases hb : b = 0
  · simp [hb]
  have hn : 0 < gamma H := by
    obtain ⟨C,hC,he⟩ := exists_min_cover H univ
    have h0 : univ \ closedNbhdSet H C = ∅ := sdiff_eq_empty_iff_subset.mpr hC
    have := h C
    rw [h0,card_empty] at this
    unfold gamma
    omega
  have hn' : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  let J := (b:ℝ)/gamma H
  have hj : 0 < J := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)) hn'
  have e : J*gamma H = b := div_mul_cancel₀ _ hn'.ne'
  have a := sampled hD hn J hj (fun C => by
    rw [e,sub_le_iff_le_add,add_comm]
    exact_mod_cast h C)
  rw [e,mul_comm (b:ℝ)] at a
  exact_mod_cast a

end Vizing.Round11

namespace Vizing
open Round11
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem vizing_four_bound (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    {b : ℕ} (h : FourBound H b) :
    gamma G * b ≤ 4 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) Finset.univ
  exact (placement hd h).trans (by rw [he]; exact le_rfl)

theorem vizing_four_exact (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (h : FourBound G (4*gamma G) ∨ FourBound H (4*gamma H)) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) Finset.univ
  change gamma G * gamma H ≤ gammaSet (boxProd G H) Finset.univ
  rw [← he]
  rcases h with h|h
  · have hs := placement (isDomSet_swap hd) h
    have hc : (D.image Prod.swap).card ≤ D.card := Finset.card_image_le
    linarith
  · linarith [placement hd h]
end Vizing

#print axioms Vizing.vizing_four_bound
#print axioms Vizing.vizing_four_exact

-- Capacity scaling and peeling adapted from integer-domination-vizing/Vizing/Rows.
namespace Vizing.Round11
open Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def Cap (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) :=
  ∀ v, ∑ u ∈ closedNbhd G v, w u ≤ 60

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :=
  ∀ w, Cap G w → 1000 * ∑ v, w v ≤ 60 * r * gamma G

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) :=
  ∀ v, (closedNbhd G v ∩ U).card ≤ i

lemma sparse_bound {r i : ℕ} (h : Bound G r) {U : Finset V}
    (hu : Sparse G U i) (c : ℕ) (hc : c*i = 60) :
    1000 * (c * U.card) ≤ 60 * r * gamma G := by
  let w := fun v => if v ∈ U then c else 0
  have hw : Cap G w := by
    intro v
    unfold w
    rw [← sum_filter, show (closedNbhd G v).filter (fun u => u ∈ U) = closedNbhd G v ∩ U by ext; simp, sum_const, smul_eq_mul, mul_comm]
    exact (Nat.mul_le_mul_left c (hu v)).trans hc.le
  simpa [w, ← sum_filter, mul_comm c] using h w hw

lemma bound_two {r : ℕ} (h : Bound G r) : 1000*rho2 G ≤ 2*r*gamma G := by
  have hn : { k : ℕ | ∃ w : V → ℕ, IsTwoPackingOn G univ w ∧ ∑ u ∈ univ, w u = k }.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
  obtain ⟨w,hw,he⟩ := Nat.sSup_mem hn (rho2Set_bddAbove G univ)
  have hc : Cap G (fun v => 30*w v) := by
    intro v
    rw [← mul_sum]
    have := hw.1 v
    omega
  have hh := h _ hc
  rw [← mul_sum, he] at hh
  change 1000 * (30 * rho2 G) ≤ 60 * r * gamma G at hh
  linarith

lemma peel (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (U : Finset V) :
    ∃ T, T ⊆ U ∧ Sparse G T i ∧ (i+1)*gammaSet G U + T.card ≤ U.card + (i+1)*gammaSet G T := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : Sparse G U i
    · exact ⟨U,Subset.rfl,hu,by omega⟩
    unfold Sparse at hu
    push Not at hu
    obtain ⟨v,hv⟩ := hu
    let A := closedNbhd G v ∩ U
    have hsub : A ⊆ U := inter_subset_right
    have he := card_sdiff_add_card_eq_card hsub
    change i < A.card at hv
    obtain ⟨T,ts,ht,hh⟩ := ih (U \ A) (ssubset_iff_of_subset (sdiff_subset (t := A)) |>.mpr
      (by obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
          exact ⟨u,hsub hu,fun h => (mem_sdiff.mp h).2 hu⟩))
    obtain ⟨S,hs,es⟩ := exists_min_cover G (U \ A)
    have hcov : Covers G (insert v S) U := by
      intro u hu
      by_cases ha : u ∈ A
      · exact mem_closedNbhdSet.mpr ⟨v,mem_insert_self _ _,(mem_inter.mp ha).1⟩
      obtain ⟨x,hx,he⟩ := mem_closedNbhdSet.mp (hs (mem_sdiff.mpr ⟨hu,ha⟩))
      exact mem_closedNbhdSet.mpr ⟨x,mem_insert_of_mem hx,he⟩
    have hl := (gammaSet_le_card hcov).trans (card_insert_le _ _)
    rw [es] at hl
    exact ⟨T,ts.trans sdiff_subset,ht,by nlinarith [Nat.mul_le_mul_left (i+1) hl]⟩

lemma from_cap {r : ℕ} (h : Bound G r) (C : Finset V) :
    12000*gamma G ≤ 3000*(4*C.card + (univ \ closedNbhdSet G C).card) + 11*r*gamma G := by
  let U := univ \ closedNbhdSet G C
  obtain ⟨D,_,hd,he⟩ := peel G 3 U
  obtain ⟨S,hs,es⟩ := exists_min_cover G U
  have h1 := gamma_le_card_add_cover C S hs
  have h2 : 3000*gammaSet G D ≤ 1000*D.card + 2*r*gamma G := by
    linarith! [three_mul_gammaSet_le G D, rho2Set_mono G (subset_univ D), bound_two h]
  change 12000*gamma G ≤ 3000*(4*C.card + U.card) + 11*r*gamma G
  linarith [sparse_bound h hd 20 rfl]

end Vizing.Round11

namespace Vizing
open Finset Round11
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma cap_step {r : ℕ} {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {L : SimpleGraph A} {K : SimpleGraph B} [DecidableRel L.Adj] [DecidableRel K.Adj]
      {F : Finset (A × B)} (hf : IsDomSet (boxProd L K) F) (hk : Bound K r) :
      (12000-11*r)*gamma L*gamma K ≤ 12000*F.card := by
    obtain ⟨C,_,minC⟩ := (univ : Finset (Finset B)).exists_min_image
      (fun S => 4*S.card + (univ \ closedNbhdSet K S).card) univ_nonempty
    have hb : FourBound K (4*C.card + (univ \ closedNbhdSet K C).card) :=
      fun S => minC S (mem_univ _)
    have he := from_cap hk C
    have hle : (12000-11*r)*gamma K ≤ 3000*(4*C.card + (univ \ closedNbhdSet K C).card) := by
      rw [Nat.sub_mul]
      omega
    linarith [Nat.mul_le_mul_left (gamma L) hle, placement hf hb]

/-- One capacity-60 upper bound, in thousandths. -/
theorem vizing_cap60 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    {r : ℕ} (h : Bound G r ∨ Bound H r) :
    (12000-11*r)*gamma G*gamma H ≤ 12000*gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) Finset.univ
  change (12000-11*r)*gamma G*gamma H ≤ 12000*gammaSet (boxProd G H) univ
  change IsDomSet (boxProd G H) D at hd
  rw [← he]
  rcases h with h|h
  · have a := cap_step (isDomSet_swap hd) h
    change (12000-11*r)*gamma G*gamma H ≤ 12000*D.card
    have hc : (D.image Prod.swap).card ≤ D.card := Finset.card_image_le
    linarith
  · exact cap_step hd h

end Vizing
#print axioms Vizing.vizing_cap60
