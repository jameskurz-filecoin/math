module
public import Vizing.TwoReceive
public import Vizing.TwoCovers

/-! Unconditional demand two by selecting a packing and sampling its complement. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ}

namespace UniversalTwo

def charge (t : ℝ) := if 3*t ≤ 1 then 2*t else max 0 (1-t)

lemma localPrice {t y : ℝ} (ht : 0 ≤ t) (hy : t ≤ y) (hm : 2-3*t ≤ y) :
    1 + (t-1)*exp (-0.45*t) + charge t*exp (-0.45*y) ≤ 2.56*t := by
  have u : exp (-(0.45:ℝ)) ≤ 0.638 := by apply expUp <;> norm_num
  have l := expTan (x := 0.45*t) (r := 0.15) (z := 0.8606)
    (by norm_num) (by norm_num)
  unfold charge
  split
  · next h =>
    have v : exp (-(0.9:ℝ)) ≤ 0.407 := by apply expUp <;> norm_num
    have e := expChord (x := 0.45*(2-3*t)) (y := 0.45*y)
      (by linarith) (by linarith) (by norm_num) u v (by linarith)
    rw [neg_mul,neg_mul]
    have b := mul_le_mul_of_nonneg_left e ht
    by_cases ha : t ≤ 0.28
    · have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-(0.45*t)))
        (show 0 ≤ 1-t by linarith)
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ha)]
    have a := mul_le_mul_of_nonneg_left (l (by linarith)) (show 0 ≤ 1-t by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) (show 0 ≤ 1-3*t by linarith)]
  · next h =>
    rw [neg_mul,neg_mul]
    by_cases ha : 1 ≤ t
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr
        (show -(0.45*t) ≤ 0 by linarith)) (sub_nonneg.mpr ha)]
    rw [max_eq_right (by linarith)]
    by_cases hb : 1 ≤ 2.56*t
    · nlinarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (show -(0.45*y) ≤ -(0.45*t) by linarith)) (show 0 ≤ 1-t by linarith)]
    have v : exp (-(0.36:ℝ)) ≤ 0.699 := by apply expUp <;> norm_num
    have e := expChord (x := 0.45*(2-3*t)) (y := 0.45*y)
      (by linarith) (by linarith) (by norm_num) v u (by linarith)
    have d := l (by linarith)
    have aux : 0.2226-1.31*(t-1/3) ≤ exp (-(0.45*t)) - exp (-(0.45*y)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left aux (show 0 ≤ 1-t by linarith),
      sq_nonneg (t-1/3)]

lemma pairFloor {Q : Finset W}
    (opt : ∀ D ⊆ (univ : Finset W), 2*gammaSet H D ≤ D.card + Q.card)
    (C : Finset W) :
    2*gamma H - Q.card ≤ 2*C.card + (misses H C).card := by
  have := opt _ (subset_univ (misses H C))
  have := extend H C
  omega

lemma packingSum {P : Finset V} (sp : Sparse G P 1) (t : V → ℝ)
    (U : Finset V) :
    (∑ i ∈ P, ∑ j ∈ closedNbhd G i ∩ U, t j) =
      ∑ j ∈ closedNbhdSet G P ∩ U, t j := by
  have dis : (P : Set V).PairwiseDisjoint (fun i => closedNbhd G i ∩ U) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro k ki kj
    have sub : ({i,j} : Finset V) ⊆ closedNbhd G k ∩ P := by
      exact insert_subset (mem_inter.mpr ⟨mem_closedNbhd_comm.mp (mem_inter.mp ki).1,hi⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_closedNbhd_comm.mp (mem_inter.mp kj).1,hj⟩))
    have := (card_le_card sub).trans (sp k)
    simp [ne] at this
  rw [← sum_biUnion dis]
  congr 1
  ext j
  simp only [mem_biUnion,mem_inter,mem_closedNbhdSet]
  grind

lemma packLe {P : Finset V} (sp : Sparse G P 1) : P.card ≤ gamma G := by
  obtain ⟨T,hT,e⟩ := exists_min_cover G univ
  have h : P ⊆ T.biUnion (fun v => closedNbhd G v ∩ P) := by
    intro i hi
    obtain ⟨v,hv,h⟩ := mem_closedNbhdSet.mp (hT (mem_univ i))
    exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨h,hi⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (s := T) fun v _ => sp v).trans (by simp [e,gamma])

/-- Price of any fixed set of row centers. -/
lemma fixed (hf : Star G H 2 F) {J : ℕ} (hj : 0 < J)
    (floor : ∀ C : Finset W, J ≤ 2*C.card + (misses H C).card)
    (R : Finset V) (X : Finset V) (hx : ∀ g ∈ X, Disjoint R (closedNbhd G g)) :
    (gammaSet G X:ℝ) ≤ (∑ i ∈ Rᶜ, (mass F i:ℝ)/J) + ∑ i ∈ X, 2*((mass F i:ℝ)/J) := by
  have h : J * gammaSet G X ≤ 2 * (∑ g ∈ X, (supp F g).card) + ∑ u ∈ Rᶜ, mass F u := by
    obtain ⟨T,hT,hcard⟩ := exists_min_cover G X
    have assign : ∀ g, ∃ i, g ∈ X → i ∈ T ∧ g ∈ closedNbhd G i := by
      intro g
      by_cases hg : g ∈ X
      · obtain ⟨i,hi,he⟩ := mem_closedNbhdSet.mp (hT hg)
        exact ⟨i, fun _ => ⟨hi,he⟩⟩
      exact ⟨g,fun h => (hg h).elim⟩
    choose f hf' using assign
    let A (g : V) := if g ∈ T then g else f g
    have hA : ∀ g ∈ X, A g ∈ T ∧ g ∈ closedNbhd G (A g) := by
      intro g hg
      unfold A
      split
      · exact ⟨by assumption,self_mem_closedNbhd G g⟩
      exact hf' g hg
    let C (i : V) := (X.filter fun g => A g = i).biUnion (supp F)
    let U (i : V) := misses H (C i)
    have sumC : ∑ i ∈ T, (C i).card ≤ ∑ g ∈ X, (supp F g).card := by
      apply le_trans _ (sum_fiberwise_of_maps_to (g := A) (t := T)
        (fun g hg => (hA g hg).1) (fun g => (supp F g).card)).le
      exact sum_le_sum fun i _ => card_biUnion_le
    have col (h : W) : (T.filter fun i => h ∈ U i).card ≤ ∑ u ∈ Rᶜ, F (u,h) := by
      let B := T.filter fun i => h ∈ U i
      let L := (Rᶜ).filter fun u => 0 < F (u,h)
      have cov : Covers G ((T \ B) ∪ L) X := by
        intro g hg
        obtain ⟨hi,he⟩ := hA g hg
        by_cases hb : A g ∈ B
        · have hm : h ∈ misses H (supp F g) := by
            apply mem_sdiff.mpr
            refine ⟨mem_univ _,fun hh => (mem_sdiff.mp (mem_filter.mp hb).2).2 ?_⟩
            obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp hh
            exact mem_closedNbhdSet.mpr ⟨v,mem_biUnion.mpr
              ⟨g,mem_filter.mpr ⟨hg,rfl⟩,hv⟩,hv'⟩
          have hp := hf.miss hm
          have hex : ∃ u ∈ (closedNbhd G g).erase g, 0 < F (u,h) := by
            by_contra! hz
            rw [sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hz u hu))] at hp
            omega
          obtain ⟨u,hu,hpos⟩ := hex
          have hn' := (mem_erase.mp hu).2
          exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _
            (mem_filter.mpr ⟨mem_compl.mpr (fun hr => disjoint_left.mp (hx g hg) hr hn'),hpos⟩),
            mem_closedNbhd_comm.mp hn'⟩
        exact mem_closedNbhdSet.mpr ⟨A g,mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩),he⟩
      have hb : B ⊆ T := filter_subset _ _
      have he := (gammaSet_le_card cov).trans (card_union_le _ _)
      have he' := card_sdiff_add_card_eq_card hb
      have hl : L.card ≤ ∑ u ∈ Rᶜ, F (u,h) := by
        unfold L
        rw [card_filter]
        exact sum_le_sum fun u _ => by split <;> omega
      change B.card ≤ _
      omega
    have sumU : ∑ i ∈ T, (U i).card ≤ ∑ u ∈ Rᶜ, mass F u := by
      calc
        _ = ∑ h, (T.filter fun i => h ∈ U i).card := by
          simp only [card_filter]
          rw [sum_comm]
          simp
        _ ≤ ∑ h, ∑ u ∈ Rᶜ, F (u,h) := sum_le_sum fun h _ => col h
        _ = _ := sum_comm
    have hsum := sum_le_sum (s := T) (fun i _ => floor (C i))
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
    rw [← hcard, mul_comm]
    exact hsum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sumC) sumU)
  have le := sum_le_sum (s := X) fun i _ => mass_ge F i
  have jp : 0 < (J:ℝ) := by exact_mod_cast hj
  rw [← mul_sum,← sum_div,← sum_div]
  field_simp
  rify at h le
  linarith

variable {P : Finset V}

def sampleCost (P : Finset V) (t : V → ℝ) (i : V) := if i ∈ P then 0 else t i - 1
def extra (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (t : V → ℝ) (i : V) :=
  if i ∈ closedNbhdSet G P then 0 else charge (t i)

lemma trial (hf : Star G H 2 F) {J : ℕ} (hj : 0 < J)
    (floor : ∀ C : Finset W, J ≤ 2*C.card + (misses H C).card)
    (P S : Finset V) (t : V → ℝ) (et : ∀ i, t i = (mass F i:ℝ)/J) :
    (gamma G:ℝ) ≤ ∑ i, (1 + (if i ∉ S then sampleCost P t i else 0) +
      if Disjoint S (closedNbhd G i) then extra G P t i else 0) := by
  let D := univ.filter fun i => Disjoint (P ∪ S) (closedNbhd G i) ∧ 1 < 3*t i
  let R := P ∪ S ∪ D
  let X := misses G R
  have hx (i) (hi : i ∈ X) : Disjoint R (closedNbhd G i) :=
    disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hi).2
      (mem_closedNbhdSet.mpr ⟨j,hj,mem_closedNbhd_comm.mp hj'⟩)
  have res := residual R X (G := G) (by
    intro i hi
    by_contra no
    exact mem_compl.mp hi (mem_sdiff.mpr ⟨mem_univ _,no⟩))
  have a := fixed hf hj floor R X hx
  simp_rw [← et] at a
  have he : (R.card:ℝ) = ∑ i, if i ∈ R then (1:ℝ) else 0 := by simp
  rify at res
  rw [he] at res
  apply le_trans (res.trans (add_le_add le_rfl a))
  rw [show Rᶜ = univ.filter (fun i => i ∉ R) by ext; simp, sum_filter,
    show X = univ.filter (fun i => i ∈ X) by simp, sum_filter, ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have tp : 0 ≤ t i := by rw [et]; positivity
  have ch : 0 ≤ charge (t i) := by unfold charge; split; positivity; exact le_max_left _ _
  have d : i ∈ D ↔ Disjoint (P ∪ S) (closedNbhd G i) ∧ 1 < 3*t i := by simp [D]
  have u : i ∈ closedNbhdSet G P ↔ ¬ Disjoint P (closedNbhd G i) := by
    simp only [mem_closedNbhdSet,not_disjoint_iff,mem_closedNbhd_comm (G := G) (v := i)]
  have x : i ∈ X ↔ Disjoint R (closedNbhd G i) := by
    refine ⟨hx _ ,fun hd => mem_sdiff.mpr ⟨mem_univ _,fun hh => ?_⟩⟩
    obtain ⟨v,hv,e⟩ := mem_closedNbhdSet.mp hh
    exact disjoint_left.mp hd hv (mem_closedNbhd_comm.mp e)
  have no (U : Finset V) (h : i ∈ U) : ¬ Disjoint U (closedNbhd G i) :=
    not_disjoint_iff.mpr ⟨i,h,self_mem_closedNbhd G i⟩
  unfold sampleCost extra
  by_cases hr : i ∈ R
  · rw [ite_eq_left hr,ite_eq_right (not_not.mpr hr),ite_eq_right (mt x.mp (no _ hr))]
    by_cases hp : i ∈ P
    · simp only [ite_eq_left hp,ite_self]; split_ifs <;> linarith
    by_cases hs : i ∈ S
    · simp [hs,no _ hs]
    have hd : i ∈ D := (mem_union.mp hr).resolve_left (by simp [hp,hs])
    obtain ⟨hd',big⟩ := d.mp hd
    rw [disjoint_union_left] at hd'
    simp [hs,hp,hd'.2,u,hd'.1,charge,not_le.mpr big]
    linarith [le_max_right 0 (1-t i)]
  have hps : i ∉ P ∧ i ∉ S ∧ i ∉ D := by simpa [R,not_or,and_assoc] using hr
  rw [ite_eq_right hr,ite_eq_left hr,ite_eq_left hps.2.1,ite_eq_right hps.1]
  by_cases hi : i ∈ X
  · have hd := hx i hi
    unfold R at hd
    rw [disjoint_union_left] at hd
    have small : 3*t i ≤ 1 := le_of_not_gt fun h => hps.2.2 (d.mpr ⟨hd.1,h⟩)
    rw [disjoint_union_left] at hd
    simp [hi,u,hd.1.1,hd.1.2,charge,small]
  rw [ite_eq_right hi]
  split_ifs <;> linarith

lemma oriented (hf : Star G H 2 F) (hm : 0 < gamma G) (hn : 0 < gamma H)
    {Q : Finset W} (sp : Sparse G P 1) (sq : Sparse H Q 1)
    (opt : ∀ D ⊆ (univ : Finset W), 2*gammaSet H D ≤ D.card + Q.card)
    (ord : Q.card * gamma G ≤ P.card * gamma H) :
    289 * gamma G * gamma H ≤ 384 * ∑ x, F x := by
  let J := 2*gamma H - Q.card
  have ql := packLe sq
  have pl := packLe sp
  have eJ : J + Q.card = 2*gamma H := by unfold J; omega
  have hj : 0 < J := by omega
  have jp : (0:ℝ) < J := by exact_mod_cast hj
  let t (i : V) := (mass F i:ℝ)/J
  let y (i : V) := ∑ j ∈ closedNbhd G i, t j
  let cost (i : V) := 1 + sampleCost P t i * exp (-0.45*t i) +
      extra G P t i * exp (-0.45*y i)
  let B := closedNbhdSet G P
  have tp (i : V) : 0 ≤ t i := by unfold t; positivity
  have av : (gamma G:ℝ) ≤ ∑ i, cost i := by
    let sets : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
    let c : V ⊕ V → ℝ := Sum.elim (sampleCost P t) (extra G P t)
    have det (S : Finset V) : (gamma G:ℝ) - Fintype.card V ≤
        ∑ i, if Disjoint S (sets i) then c i else 0 := by
      have hh := trial hf hj (pairFloor opt) P S t (fun i => rfl)
      rw [Fintype.sum_sum_type]
      simp only [sets,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at hh
      rw [sub_le_iff_le_add,add_comm]; rw [add_assoc] at hh; exact hh
    have hh := average 0.45 (by norm_num) t tp sets c _ det
    rw [Fintype.sum_sum_type] at hh
    simp only [sets,c,Sum.elim_inl,Sum.elim_inr,sum_singleton] at hh
    simp only [cost,y,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one]
    linarith
  have openCost (i : V) : 2*frac H (misses H (supp F i)).card * gamma H ≤
      (y i-t i)*J := by
    have he : 2*(misses H (supp F i)).card ≤ ∑ j ∈ (closedNbhd G i).erase i, mass F j := by
      calc
        _ = ∑ _j ∈ misses H (supp F i), 2 := by simp [mul_comm]
        _ ≤ ∑ h ∈ misses H (supp F i), ∑ j ∈ (closedNbhd G i).erase i, F (j,h) :=
          sum_le_sum fun _ h => hf.miss h
        _ ≤ _ := by
          rw [sum_comm]
          exact sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
    unfold y
    rw [← sum_erase_add _ _ (self_mem_closedNbhd G i),add_sub_cancel_right]
    unfold t frac
    rw [← sum_div]
    have hp : (0:ℝ) < gamma H := by exact_mod_cast hn
    field_simp
    exact_mod_cast he
  have arms (i : V) : t i ≤ y i ∧ 2-3*t i ≤ y i ∧
      2*(gamma H:ℝ) ≤ (t i+y i)*J := by
    have mo := mass_ge F i
    have ex := extend H (supp F i)
    have se := gammaSet_le_card (covers_self H (misses H (supp F i)))
    have fl : J ≤ 2*(supp F i).card + (misses H (supp F i)).card := pairFloor opt _
    have op := openCost i
    have hp : (0:ℝ) < gamma H := by exact_mod_cast hn
    unfold frac at op
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne'] at op
    have et : t i * J = mass F i := div_mul_cancel₀ _ jp.ne'
    rify at mo ex se fl
    refine ⟨single_le_sum (s := closedNbhd G i) (fun j _ => tp j) (self_mem_closedNbhd G i), ?_, ?_⟩
    · apply le_of_mul_le_mul_right _ jp
      linarith
    linarith
  have loc (i : V) : cost i + (if i ∈ P then 1.45*t i - 1 else 0) +
      (if i ∈ B then 1.11*t i else 0) ≤ 2.56*t i := by
    unfold cost sampleCost extra
    by_cases hi : i ∈ P
    · have hb : i ∈ B := subset_closedNbhdSet G P hi
      rw [ite_eq_left hi,ite_eq_left hb,ite_eq_left hi,ite_eq_left hb]
      linarith
    rw [ite_eq_right hi,ite_eq_right hi]
    by_cases hb : i ∈ B
    · rw [ite_eq_left hb,ite_eq_left hb]
      have a := add_one_le_exp (-0.45*t i)
      have b := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr
        (show -0.45*t i ≤ 0 by linarith [tp i])) (tp i)
      linarith
    rw [ite_eq_right hb,ite_eq_right hb,add_zero,add_zero]
    exact localPrice (tp i) (arms i).1 (arms i).2.1
  have blk (i : V) : (2.56*(gamma H:ℝ)-0.34*Q.card) ≤
      (1.45*t i + 1.11*y i)*J := by
    have a := mul_le_mul_of_nonneg_right (arms i).2.1 jp.le
    have b := (arms i).2.2
    have c : (J:ℝ) + Q.card = 2*gamma H := by exact_mod_cast eJ
    linarith
  have ps : ∑ i ∈ P, y i = ∑ j ∈ B, t j := by
    simpa [y,B] using packingSum sp t univ
  have ls := sum_le_sum (s := univ) (fun i _ => loc i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,
    filter_mem_eq_inter,univ_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,← mul_sum,← mul_sum,← mul_sum,← ps] at ls
  have bs := sum_le_sum (s := P) fun i _ => blk i
  rw [sum_const,nsmul_eq_mul,← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at bs
  have total : (∑ i, t i) * J = ∑ x, (F x:ℝ) := by
    unfold t mass
    rw [← sum_div,div_mul_cancel₀ _ jp.ne',Fintype.sum_prod_type]
    simp
  have ge : 2.56*(∑ x, (F x:ℝ)) ≥
      ((gamma G:ℝ)-P.card)*J + P.card*(2.56*(gamma H:ℝ)-0.34*Q.card) := by
    linarith only [mul_le_mul_of_nonneg_right ls jp.le,
      mul_le_mul_of_nonneg_right av jp.le,bs,total]
  have mp : (0:ℝ) < gamma G := by exact_mod_cast hm
  have np : (0:ℝ) < gamma H := by exact_mod_cast hn
  rify at pl ord eJ
  have endgame : 289 *(gamma G:ℝ)*gamma H ≤ 384*∑ x, (F x:ℝ) := by
    apply le_of_mul_le_mul_right _ mp
    have e := congrArg (fun x : ℝ => x*((gamma G:ℝ)-P.card)*gamma G) eJ
    linarith only [mul_le_mul_of_nonneg_right ge mp.le,e,
      mul_le_mul_of_nonneg_right ord (show 0 ≤ (gamma G:ℝ)-0.66*P.card by linarith),
      mul_nonneg (sq_nonneg ((gamma G:ℝ)-3*P.card)) np.le,
      mul_nonneg (sq_nonneg (gamma G:ℝ)) np.le]
  exact_mod_cast endgame

end UniversalTwo

theorem two_universal (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    289 * gamma G * gamma H ≤ 384 * gamma_k (G □ H) 2 := by
  obtain ⟨F,h,_,e⟩ := attain (G □ H) 2
  rw [← e]
  by_cases hm : gamma G = 0
  · simp [hm]
  by_cases hn : gamma H = 0
  · simp [hn]
  obtain ⟨P,_,sp,op⟩ := maxSparse G univ
  obtain ⟨Q,_,sq,oq⟩ := maxSparse H univ
  have hf := toStar G H h
  rcases le_total (Q.card*gamma G) (P.card*gamma H) with a|a
  · exact UniversalTwo.oriented hf (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) sp sq oq a
  have hh := UniversalTwo.oriented hf.flip (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) sq sp op a
  rwa [totalFlip,mul_right_comm] at hh

end
end Vizing
