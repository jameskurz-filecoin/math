module
public import Vizing.TwoSmall
public import Vizing.TwoReceivePrice
public import Vizing.PackedLayer

/-! Demand two with one small capacity-60 packing ratio. -/

@[expose] public section

namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 8000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

namespace ReceiveTwo
open LowTwo

/-- Long peeling estimates. The last line also prices the light swap. -/
lemma deep16 (h : Bound H 200) (C : Finset W) :
    854 * gamma H ≤ 1600 * C.card + 100 * (misses H C).card := by
  obtain ⟨U15,_,h15,e15⟩ := peel H 15 (misses H C)
  obtain ⟨U12,_,h12,e12⟩ := peel H 12 U15
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 U12
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h15 4 rfl,
    sparse_bound h h12 5 rfl,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

lemma deep31 (h : Bound H 200) (C : Finset W) :
    1185 * gamma H ≤ 3100 * C.card + 100 * (misses H C).card := by
  obtain ⟨U30,_,h30,e30⟩ := peel H 30 (misses H C)
  obtain ⟨U20,_,h20,e20⟩ := peel H 20 U30
  obtain ⟨U15,_,h15,e15⟩ := peel H 15 U20
  obtain ⟨U12,_,h12,e12⟩ := peel H 12 U15
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 U12
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h30 2 rfl,
    sparse_bound h h20 3 rfl,
    sparse_bound h h15 4 rfl,
    sparse_bound h h12 5 rfl,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

lemma deep11 (h : Bound H 200) (C : Finset W) :
    671 * gamma H ≤ 1100 * C.card + 100 * (misses H C).card := by
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 (misses H C)
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

def bigRows (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) :=
  univ.filter fun g => 0.36 ≤ frac H (supp F g).card

/-- Charge each leftover singleton to a maximum-weight packing.
Each peeled pair already pays full price from its two row charges. -/
lemma weightedPacking (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (a : V → ℝ) :
    ∃ P ⊆ Z, Sparse G P 1 ∧ ∀ D ⊆ Z, 11.85*(gammaSet G D:ℝ) ≤
      (∑ i ∈ D, unitPay (a i)) + ∑ i ∈ P, fee (a i) := by
  classical
  let A := Z.powerset.filter (fun T => Sparse G T 1)
  obtain ⟨P,hP,opt⟩ := A.exists_max_image (fun T => ∑ i ∈ T, fee (a i))
    (show A.Nonempty from ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩)
  refine ⟨P,mem_powerset.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2,?_⟩
  intro D s
  obtain ⟨T,sub,t,hp⟩ := peel G 1 D
  have ho := opt T (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans s),t⟩)
  have ht := gammaSet_le_card (covers_self G T)
  have h : (∑ _i ∈ D \ T, (5.925:ℝ)) ≤ ∑ i ∈ D \ T, unitPay (a i) := by
    apply sum_le_sum
    intro i _
    unfold unitPay
    split_ifs <;> norm_num
  have he := card_sdiff_add_card_eq_card sub
  have hf : (∑ i ∈ T, fee (a i)) = T.card * (11.85:ℝ) - ∑ i ∈ T, unitPay (a i) := by
    simp [fee,sum_sub_distrib]
  rw [sum_const,nsmul_eq_mul] at h
  rw [hf] at ho
  rw [← sum_sdiff sub]
  rify at he hp ht
  linarith

variable {P : Finset V}

/-- Correct heavy misses in pairs and use residual witnesses for light misses. -/
lemma master (hf : Star G H 2 F) (hs : Bound H 200) (hn : 0 < gamma H)
    (hw : One G w) (opt : ∀ D ⊆ bigRows H F, 11.85*(gammaSet G D:ℝ) ≤
      (∑ i ∈ D, unitPay (frac H (supp F i).card)) + ∑ i ∈ P, fee (frac H (supp F i).card))
    (R : Finset V) :
    11.85*(gamma G : ℝ) ≤ 11.85*R.card + (∑ i ∈ P, fee (frac H (supp F i).card)) +
    (∑ u ∈ Rᶜ, frac H (rest F w u)) +
    ∑ g, if Disjoint R (closedNbhd G g) then pay (frac H (supp F g).card) else 0 := by
  let a := fun g => frac H (supp F g).card
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < 0.36
  let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ 0.36 ≤ a g
  have hm : gamma G ≤ R.card + gammaSet G D + gammaSet G X := by
    obtain ⟨T,hT,ht⟩ := exists_min_cover G D
    obtain ⟨L,hL,hl⟩ := exists_min_cover G X
    have hc : IsDomSet G (R ∪ T ∪ L) := by
      intro g hg
      by_cases hr : Disjoint R (closedNbhd G g)
      · by_cases hx : a g < 0.36
        · obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hL (mem_filter.mpr ⟨hg,hr,hx⟩))
          exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,he⟩
        obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hT (mem_filter.mpr ⟨hg,hr,le_of_not_gt hx⟩))
        exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_right _ hv),he⟩
      obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hr
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_left _ hv),mem_closedNbhd_comm.mp he⟩
    rw [← ht, ← hl]
    exact (gammaSet_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hd := opt D (fun g hg => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.2⟩)
  have hx := LowTwo.swapCost hf hw (deep31 hs) R X (fun _ h => (mem_filter.mp h).2.1)
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have hxr : 11.85*(gammaSet G X:ℝ) ≤ 31*(∑ g ∈ X, a g) + ∑ u ∈ Rᶜ, frac H (rest F w u) := by
    unfold a frac
    rw [← sum_div, ← sum_div]
    field_simp
    rify at hx
    linarith
  have he : (∑ g, if Disjoint R (closedNbhd G g) then pay (a g) else 0) =
      31*(∑ g ∈ X, a g) + ∑ i ∈ D, unitPay (a i) := by
    rw [mul_sum]
    unfold X D
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold pay
    by_cases hr : Disjoint R (closedNbhd G g) <;> by_cases hl : a g < 0.36 <;>
      simp [hr,hl,le_of_not_gt,not_le.mpr]
  rw [he]
  rify at hm
  unfold a at *
  linarith

/-- Normalized miss estimates, including the slope used for light rows. -/
lemma bounds (hs : Bound H 200) (hn : 0 < gamma H) (C : Finset W) :
    Lines (frac H C.card) (frac H (misses H C).card) := by
  have hp : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have h := atBand hs hn C
  unfold BandLayer at h
  push_cast at h
  have ha := deep11 hs C
  have hb := deep16 hs C
  have hc := deep31 hs C
  rify at ha hb hc
  unfold Lines
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩ <;>
    unfold frac <;> field_simp <;> linarith

/-- Choose a largest packing in the occupied positions, including doubles. -/
lemma bestExists (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) :
    ∃ T ⊆ C, Sparse H T 1 ∧ ∀ Z ⊆ C, Sparse H Z 1 → Z.card ≤ T.card := by
  classical
  let A := C.powerset.filter (fun T => Sparse H T 1)
  obtain ⟨T,ht,opt⟩ := A.exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩
  exact ⟨T,mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,
    fun Z hz sp => opt Z (mem_filter.mpr ⟨mem_powerset.mpr hz,sp⟩)⟩

def best (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) :=
  (bestExists H C).choose

def credit (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (w : V → ℕ) (i : V) :=
  if w i = 0 then 0 else (best H (supp F i)).card

def speed (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (w : V → ℕ) (i : V) :=
  frac H (rest F w i) + 0.375 * frac H (credit H F w i)

/-- Each label in the packing of misses contributes eleven eighths even
when the first unit in a packed neighbor has been deleted. -/
lemma receive (hf : Star G H 2 F) (hw : One G w) (g : V)
    (T : Finset W) (sub : T ⊆ misses H (supp F g)) (sp : Sparse H T 1) :
    8*(misses H (supp F g)).card + 3*T.card ≤
      ∑ i ∈ (closedNbhd G g).erase g, (8*rest F w i + 3*credit H F w i) := by
  let N := (closedNbhd G g).erase g
  let M := misses H (supp F g)
  let b := fun (i : V) (h : W) => if w i = 0 then 0 else
    if h ∈ T ∩ supp F i then 1 else 0
  have bc (i : V) : (∑ h, b i h) ≤ credit H F w i := by
    by_cases hi : w i = 0
    · simp [b,credit,hi]
    have hs : Sparse H (T ∩ supp F i) 1 :=
      fun v => (card_le_card (inter_subset_inter Subset.rfl inter_subset_left)).trans (sp v)
    simp only [b,credit,ite_eq_right hi,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]
    exact
      (bestExists H (supp F i)).choose_spec.2.2 _ inter_subset_right hs
  have point (h : W) (hm : h ∈ M) :
      8 + (if h ∈ T then 3 else 0) ≤ ∑ i ∈ N, (8*remF F w i h + 3*b i h) := by
    have low : 2 ≤ ∑ i ∈ N, F (i,h) := hf.miss hm
    have high : (∑ i ∈ N, flag w i) ≤ 1 := (Nat.le_add_right _ _).trans (nearOne hw g)
    by_cases ht : h ∈ T
    · have hh : 8*(∑ i ∈ N, F (i,h)) ≤
          (∑ i ∈ N, (8*remF F w i h + 3*b i h)) + 5*(∑ i ∈ N, flag w i) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_le_sum
        intro i _
        simp only [remF,b,flag,mem_inter,ht,true_and,supp,mem_filter,mem_univ]
        split_ifs <;> omega
      rw [ite_eq_left ht]
      omega
    have hh := LowTwo.rem_miss hf w g hm
    have := nearOne hw g
    rw [ite_eq_right ht,sum_add_distrib,← mul_sum]
    unfold N
    omega
  calc
    _ = ∑ h ∈ M, (8 + (if h ∈ T then 3 else 0)) := by
      rw [sum_add_distrib,← sum_filter,show M.filter (· ∈ T) = T from by
        ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun h => sub h]
      simp [M,mul_comm]
    _ ≤ ∑ h ∈ M, ∑ i ∈ N, (8*remF F w i h + 3*b i h) := sum_le_sum fun h hh => point h hh
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      apply le_trans (sum_le_sum_of_subset (subset_univ M))
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (bc i)) _

lemma localBound (hf : Star G H 2 F) (hs : Bound H 200) (hn : 0 < gamma H)
    (hw : One G w) (hb : ∀ i, w i ≠ 0 → i ∈ bigRows H F) (g : V) :
    let r := speed H F w
    let y := ∑ u ∈ closedNbhd G g, r u
    11.85*(1-exp (-(0.914*r g))) + frac H (rest F w g) * exp (-(0.914*r g)) +
      pay (frac H (supp F g).card)*exp (-(0.914*y)) + fee (frac H (supp F g).card)*w g ≤
      11.85*frac H (mass F g) := by
  let N := (closedNbhd G g).erase g
  let r := speed H F w
  let y := ∑ u ∈ closedNbhd G g, r u
  let a := frac H (supp F g).card
  let d := frac H (rest F w g)
  let m := frac H (misses H (supp F g)).card
  let p := frac H (credit H F w g)
  have hp : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have hm : Lines a m := bounds hs hn _
  have hr : 0 ≤ d := by unfold d frac; positivity
  have pn : 0 ≤ p := by unfold p frac; positivity
  have eq := rest_eq F w g
  have yr : y = d + 0.375*p + ∑ i ∈ N, r i :=
    (add_sum_erase _ _ (self_mem_closedNbhd G g)).symm
  have hy : d + 0.375*p ≤ y := by
    rw [yr]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => by unfold r speed frac; positivity)
  dsimp only
  by_cases h : w g = 0
  · rw [ite_eq_left h,add_zero] at eq
    have ar : a ≤ d := by unfold a d frac; rw [eq]; gcongr; exact mass_ge F g
    have ha : 0 ≤ a := by unfold a frac; positivity
    obtain ⟨T,sub,sp,pe⟩ := peel H 1 (misses H (supp F g))
    have ex := extend H (supp F g)
    have self := gammaSet_le_card (covers_self H T)
    have recp := receive hf hw g T sub sp
    have aux : 8*m + 3*frac H T.card ≤ 8*(∑ i ∈ N, r i) := by
      unfold r speed m frac
      rw [sum_add_distrib,← mul_sum,← sum_div,← sum_div]
      rw [sum_add_distrib,← mul_sum,← mul_sum] at recp
      unfold N
      rify at recp
      field_simp
      linarith
    have ht : 2 ≤ 2*a+m+frac H T.card := by
      unfold a m frac
      rify at pe ex self
      field_simp
      linarith
    have := Nat.cast_nonneg (α := ℝ) T.card
    have nt : 0 ≤ frac H T.card := by unfold frac; positivity
    have e : frac H (mass F g) = d := by unfold d; rw [eq]
    have rd : speed H F w g = d := by simp [speed,credit,h,d,frac]
    have hh := outside ha ar hm (show d+m ≤ y by linarith)
      (by linarith) (by linarith)
    rw [rd,e,h,Nat.cast_zero,mul_zero,add_zero]
    exact hh
  have wh : w g = 1 := by have := nearOne hw g; omega
  have he : 0.36 ≤ a := (mem_filter.mp (hb g h)).2
  rw [ite_eq_right h] at eq
  let T := best H (supp F g)
  have sub : T ⊆ supp F g := (bestExists H (supp F g)).choose_spec.1
  have sp : Sparse H T 1 := (bestExists H (supp F g)).choose_spec.2.1
  have pc : credit H F w g = T.card := ite_eq_right h
  have ph : p ≤ 0.2 := by
    have b := sparse_bound hs sp 60 rfl
    unfold p frac
    rw [pc]
    field_simp
    rify at b
    linarith
  let v := fun j => if j ∈ T then 1 else 0
  have hv : One H v := by
    intro i
    unfold v
    rw [← sum_filter,show (closedNbhd H i).filter (· ∈ T) = closedNbhd H i ∩ T by ext; simp]
    simpa using sp i
  let C := trimmedCols F v g
  have cs : C ⊆ supp F g := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hj).2⟩
  have cd : C.card + T.card ≤ mass F g := by
    unfold C trimmedCols mass
    rw [card_filter,show T.card = ∑ j, if j ∈ T then 1 else 0 by simp,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ T
    · have pos := (mem_filter.mp (sub hj)).2
      simp [flag,v,hj]
      split <;> omega
    simp [flag,v,hj]
    split <;> omega
  let b := frac H C.card
  let l := frac H (misses H C).card
  have bl : Lines b l := bounds hs hn C
  have ba : b ≤ a := by unfold b a frac; gcongr
  have bd : b+p ≤ a+d := by
    unfold b p a d frac
    rw [pc]; field_simp
    rify at eq cd
    linarith
  have bo : m+l ≤ ∑ i ∈ N, r i := by
    have low := trimCount (s := 1) hf hv g
    rw [one_mul] at low
    have low' : m+l ≤ ∑ i ∈ N, frac H (mass F i) := by
      unfold m l frac
      rw [← sum_div,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast low) hp.le
    apply low'.trans
    apply sum_le_sum
    intro i hi
    have ez : w i = 0 := by
      have := nearOne hw g
      have hu : flag w i ≤ near G w g := single_le_sum (fun _ _ => Nat.zero_le _) hi
      unfold flag at hu
      split at hu <;> omega
    have et := rest_eq F w i
    rw [ite_eq_left ez,add_zero] at et
    simp [r,speed,credit,ez,et,frac]
  have hit : Lines a ((y-1.375*p)/2) := by
    unfold Lines at hm bl ⊢
    split_ands <;> linarith
  have hi := inside he pn ph (show 0.375*p ≤ y by linarith) hit
  have e : frac H (mass F g) = d + a := by
    unfold d a frac
    rw [← eq,Nat.cast_add,add_div]
  have rd : speed H F w g = d+0.375*p := rfl
  have om := add_one_le_exp (-(0.914*(d+0.375*p)))
  have wh' := mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (show -(0.914*(d+0.375*p)) ≤ 0 by linarith)) hr
  rw [rd,e,wh,Nat.cast_one]
  change 11.85*(1-exp (-(0.914*(d+0.375*p)))) + d * exp (-(0.914*(d+0.375*p))) +
    pay a * exp (-(0.914*y)) + fee a * 1 ≤ _
  linarith

lemma oriented (hf : Star G H 2 F) (hs : Bound H 200) (hn : 0 < gamma H) :
    gamma G * gamma H ≤ ∑ x, F x := by
  obtain ⟨P,sub,sp,opt⟩ := weightedPacking G (bigRows H F) (fun i => frac H (supp F i).card)
  let w := fun i => if i ∈ P then 1 else 0
  have hw : One G w := by
    intro i
    unfold w
    rw [← sum_filter, show (closedNbhd G i).filter (· ∈ P) = closedNbhd G i ∩ P by ext; simp]
    simpa using sp i
  have hb : ∀ i, w i ≠ 0 → i ∈ bigRows H F := by
    intro i hi
    exact sub (by by_contra no; simp [w,no] at hi)
  let r := speed H F w
  let d := fun u => frac H (rest F w u)
  let p := fun u => pay (frac H (supp F u).card)
  let S : V ⊕ V → Finset V := Sum.elim (fun g => {g}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun g => d g - 11.85) p
  let B := 11.85*(gamma G:ℝ) - (∑ i ∈ P, fee (frac H (supp F i).card)) - 11.85*Fintype.card V
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    rw [← sum_filter,show univ.filter (fun g => g ∉ R) = Rᶜ by ext; simp,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hR : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    unfold B p d
    have hh := master hf hs hn hw opt R
    linarith!
  have av := average 0.914 (by norm_num) r (fun v => by unfold r speed frac; positivity) S c B det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have hsum := sum_le_sum (s := univ) fun g _ => localBound hf hs hn hw hb g
  have ew : (∑ g, fee (frac H (supp F g).card)*(w g:ℝ)) =
      ∑ i ∈ P, fee (frac H (supp F i).card) := by simp [w]
  have hh : (gamma G : ℝ) ≤ ∑ g, frac H (mass F g) := by
    unfold B p at av
    unfold r d at av
    simp only [sub_mul,sum_sub_distrib,← mul_sum] at av
    simp only [sum_add_distrib,ew] at hsum
    simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at hsum
    linarith
  unfold frac mass at hh
  rw [← sum_div, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < gamma H)] at hh
  rw [Fintype.sum_prod_type]
  exact_mod_cast hh

end ReceiveTwo

theorem two_of_bound200 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hh : Bound H 200) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
  rw [← eq]
  by_cases hn : gamma H = 0
  · simp [hn]
  exact ReceiveTwo.oriented (toStar G H hf) hh (Nat.pos_of_ne_zero hn)

/-- The low packing hypothesis can be on either factor. -/
theorem two_of_either_bound200 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : Bound G 200 ∨ Bound H 200) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  rcases h with hg | hh
  · obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
    by_cases hn : gamma G = 0
    · simp [hn]
    have bound := ReceiveTwo.oriented (toStar G H hf).flip hg (Nat.pos_of_ne_zero hn)
    rwa [totalFlip,eq,mul_comm] at bound
  exact two_of_bound200 G H hh

end
end Vizing
