module
public import Vizing.Residual
public import Vizing.Local
public import Vizing.Rounding

/-! A single orientation of the simultaneous cover. An ordinary packing
on the heavy rows pays for the uncovered heavy part. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {lo hi : ℕ} {C b z l d p : ℝ}

lemma atBand (h : Bound H hi) (hn : 0 < gamma H) (S : Finset W) :
    BandLayer hi (frac H S.card) (frac H (misses H S).card) := by
  have he := extend H S
  have h0 := gammaSet_le_card (covers_self H (misses H S))
  obtain ⟨T,_,ht,hp⟩ := peel H 1 (misses H S)
  have ht0 := gammaSet_le_card (covers_self H T)
  have hh := sparse_bound h ht 60 rfl
  obtain ⟨h3,h4,h6⟩ := higher h (misses H S)
  have pos : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  unfold BandLayer frac
  rify at he h0 ht0 hh hp h3 h4 h6
  split_ands <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (misses H S).card]

lemma maxSparse (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    ∃ P ⊆ Z, Sparse G P 1 ∧ ∀ D ⊆ Z, 2*gammaSet G D ≤ D.card + P.card := by
  classical
  let A := Z.powerset.filter (fun T => Sparse G T 1)
  have h : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩
  obtain ⟨P,hP,opt⟩ := A.exists_max_image Finset.card ⟨_,h⟩
  refine ⟨P,mem_powerset.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2,?_⟩
  intro D s
  obtain ⟨T,sub,t,hp⟩ := peel G 1 D
  -- The remainder in the peeling lemma must stay inside Z.
  have hz : T ⊆ Z := by
    exact sub |>.trans s
  have := opt T (mem_filter.mpr ⟨mem_powerset.mpr hz,t⟩)
  have := gammaSet_le_card (covers_self G T)
  omega

def mark (P : Finset V) (g : V) : ℝ := if g ∈ P then 1 else 0

def rateAt (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ)
    (d : ℝ) (P : Finset V) (g : V) :=
  frac H (mass F g) - if g ∈ P then min (frac H (supp F g).card) d else 0

omit [Fintype V] in
lemma rateBounds (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ)
    (_hd : 0 ≤ d) (P : Finset V) (g : V) :
    0 ≤ rateAt H F d P g ∧ frac H (mass F g) ≤ rateAt H F d P g + d*mark P g ∧
    frac H (rest F (fun u => if u ∈ P then 1 else 0) g) ≤ rateAt H F d P g := by
  have eq := rest_eq F (fun u => if u ∈ P then 1 else 0) g
  have ha : 0 ≤ frac H (rest F (fun u => if u ∈ P then 1 else 0) g) := by
    unfold frac; positivity
  unfold rateAt mark
  by_cases hg : g ∈ P
  · simp only [hg,ite_true,one_ne_zero,ite_false] at eq ⊢
    rw [← eq]
    simp only [frac,Nat.cast_add,add_div] at *
    constructor
    · linarith [min_le_left ((↑(supp F g).card:ℝ)/gamma H) d]
    constructor
    · linarith [min_le_right ((↑(supp F g).card:ℝ)/gamma H) d]
    linarith [min_le_left ((↑(supp F g).card:ℝ)/gamma H) d]
  simp only [hg,ite_false,ite_true,add_zero] at eq ⊢
  rw [← eq]; simpa using ha

lemma omission {x y : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) (h : x ≤ y) :
    exp (-(l*x)) - exp (-(l*y)) ≤ l*(y-x) := by
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-(l*(y-x)))) (exp_pos (-(l*x))).le
  rw [← exp_add,show -(l*(y-x))+ -(l*x) = -(l*y) by ring] at a
  have b := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl hx)))
    (mul_nonneg hl (sub_nonneg.mpr h))
  linarith

structure Plan (lo hi : ℕ) (C b z l d p : ℝ) : Prop where
  le : l+p ≤ C
  pos : 0 < C
  hL : 0 ≤ l
  hd : 0 ≤ d
  hp : 0 ≤ p
  outside : OuterTest lo hi C b z l d p
  inside : InnerTest lo hi C b z l d p

lemma stageRow (hf : Good G H F) (hn : 0 < gamma H) (lb : ¬ Bound H lo)
    (ub : Bound H hi) (plan : Plan lo hi C b z l d p)
    (P : Finset V) (sp : Sparse G P 1) (heavyP : ∀ i ∈ P, z ≤ frac H (supp F i).card)
    (g : V) :
    let a := frac H (supp F g).card
    let r := rateAt H F d P
    let y := ∑ u ∈ closedNbhd G g, r u
    1-exp (-(l*r g)) + (if a < z then b*a else 0.5)*exp (-(l*y)) + 0.5*mark P g +
      p*(∑ u ∈ closedNbhd G g, mark P u)*r g ≤
        C*frac H (mass F g) + p*mark P g*y := by
  let N := (closedNbhd G g).erase g
  let a := frac H (supp F g).card
  let m := frac H (misses H (supp F g)).card
  let t := frac H (mass F g)
  let r := rateAt H F d P
  let y := ∑ u ∈ closedNbhd G g, r u
  let w := fun u => if u ∈ P then 1 else 0
  have pos : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have layer := atBand ub hn (supp F g)
  have ha : 0 ≤ a := by unfold a frac; positivity
  have hat : a ≤ t := by unfold a t frac; gcongr; exact mass_ge F g
  have count : (∑ u ∈ closedNbhd G g, mark P u) ≤ 1 := by
    unfold mark
    rw [← sum_filter,show (closedNbhd G g).filter (· ∈ P) = closedNbhd G g ∩ P by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast sp g
  have ncount : (∑ u ∈ N, mark P u) + mark P g ≤ 1 := by
    unfold N
    rwa [sum_erase_add _ _ (self_mem_closedNbhd G g)]
  have loss : (∑ u ∈ N, frac H (mass F u)) ≤ (∑ u ∈ N, r u) + d*(∑ u ∈ N, mark P u) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun u _ => (rateBounds H F plan.hd P u).2.1
  have full : 4*m ≤ ∑ u ∈ N, frac H (mass F u) := by
    have h : 4*(misses H (supp F g)).card ≤ ∑ u ∈ N, mass F u := by
      simpa [near,flag,rest,remF,mass,N] using rem_total hf (fun _ => 0) g
    unfold m frac
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le
  have rect : 4*(lo:ℝ)/1000 ≤ t + ∑ u ∈ N, frac H (mass F u) := by
    unfold Bound at lb
    push Not at lb
    obtain ⟨v,hv,h⟩ := lb
    have e := projection hf hv g
    rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)] at e
    unfold t N frac
    rw [← sum_div]
    field_simp
    rify at h e
    linarith
  have total : y = r g + ∑ u ∈ N, r u := (add_sum_erase _ _ (self_mem_closedNbhd G g)).symm
  have out := mul_le_mul_of_nonneg_right count (mul_nonneg plan.hp (rateBounds H F plan.hd P g).1)
  change 1-exp (-(l*r g)) + (if a < z then b*a else 0.5)*exp (-(l*y)) + 0.5*mark P g +
      p*(∑ u ∈ closedNbhd G g, mark P u)*r g ≤ C*t + p*mark P g*y
  have slope := mul_le_mul_of_nonneg_right plan.le (sub_nonneg.mpr hat)
  change (∑ u ∈ closedNbhd G g, mark P u)*(p*r g) ≤ 1*(p*r g) at out
  by_cases i : g ∈ P
  · have mg : mark P g = 1 := by simp [mark,i]
    have ge : z ≤ a := heavyP _ i
    rw [mg,ite_eq_right (not_lt.mpr ge)]
    have rr : r g = t-a+max 0 (a-d) := by
      change t - (if g ∈ P then min a d else 0) = _
      rw [ite_eq_left i]
      rcases le_total a d with h|h
      · rw [min_eq_left h,max_eq_left (by linarith)]; ring
      · rw [min_eq_right h,max_eq_right (by linarith)]; ring
    have lm := mul_le_mul_of_nonneg_left (show (∑ u ∈ N, mark P u) ≤ 0 by linarith) plan.hd
    have h := plan.inside a m y ge layer (by linarith) (by linarith [layer.1]) (by linarith)
    linarith [congrArg (fun u => (l+p)*u) rr, omission plan.hL (le_max_left 0 (a-d)) (show max 0 (a-d) ≤ r g by linarith)]
  · have mg : mark P g = 0 := by simp [mark,i]
    rw [mg]
    have rr : r g = t := by simp [r,rateAt,t,i]
    have lm := mul_le_mul_of_nonneg_left (show (∑ u ∈ N, mark P u) ≤ 1 by linarith) plan.hd
    have few : near G w g ≤ 1 := by
      have eq : (∑ u ∈ N, mark P u) = (near G w g : ℝ) := by
        unfold near
        rw [Nat.cast_sum]
        apply sum_congr rfl
        intro u _
        by_cases hu : u ∈ P <;> simp [mark,flag,w,hu]
      rw [eq] at ncount
      exact_mod_cast (show (near G w g:ℝ) ≤ 1 by linarith)
    have open3 : 3*m ≤ ∑ u ∈ N, r u := by
      have h : 3*(misses H (supp F g)).card ≤ ∑ u ∈ N, rest F w u :=
        (Nat.mul_le_mul_right _ (show 3 ≤ 4-near G w g by omega)).trans (rem_total hf w g)
      apply le_trans _ (sum_le_sum (s := N) (fun u _ => (rateBounds H F plan.hd P u).2.2))
      unfold m frac
      rw [← sum_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le
    have h := plan.outside a m y ha layer (by linarith) (by linarith) (by linarith)
    linarith [congrArg (fun u => (l+p)*u) rr, omission plan.hL ha (show a ≤ r g by linarith)]

lemma buildStage (hf : Good G H F) (hn : 0 < gamma H)
    (ht : ∑ x, F x < gamma G * gamma H) (lb : ¬ Bound H lo) (ub : Bound H hi)
    (plan : Plan lo hi C b z l d p) : Stage G H F C b := by
  let a := fun g => frac H (supp F g).card
  let Z := univ.filter fun g => z ≤ a g
  obtain ⟨P,ps,sp,pmax⟩ := maxSparse G Z
  let r := rateAt H F d P
  let y := fun g => ∑ u ∈ closedNbhd G g, r u
  let v := fun g => if a g < z then b*a g else 0.5
  let S : V ⊕ V → Finset V := Sum.elim (fun g => {g}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun _ => -1) v
  let B := C*gamma G - 0.5*P.card - Fintype.card V
  have pos : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  by_contra no
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ z ≤ a g
    let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < z
    obtain ⟨T,t,e⟩ := exists_min_cover G D
    have cov : Covers G (R ∪ T) Xᶜ := by
      intro i hi
      by_cases h : Disjoint R (closedNbhd G i)
      · have ai : z ≤ a i := le_of_not_gt fun f => mem_compl.mp hi
          (mem_filter.mpr ⟨mem_univ _,h,f⟩)
        obtain ⟨u,hu,w⟩ := mem_closedNbhdSet.mp (t (mem_filter.mpr ⟨mem_univ _,h,ai⟩))
        exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,w⟩
      obtain ⟨u,hu,w⟩ := not_disjoint_iff.mp h
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ hu,mem_closedNbhd_comm.mp w⟩
    have lower : C*gamma G ≤ ((R ∪ T).card : ℝ) + b * ∑ i ∈ X, a i := by
      by_contra! bad
      apply no
      refine ⟨_,_,cov,?_⟩
      have eq : ∑ i ∈ X, a i = (weight F X : ℝ)/gamma H := by
        simp [weight,a,frac,← sum_div]
      rw [eq] at bad
      field_simp at bad
      linarith
    have pair := pmax D (fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩)
    rw [← e] at pair
    have bound := card_union_le R T
    have comp := card_compl_add_card R
    rify at pair bound comp
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    have hR : (∑ g, if g ∉ R then (-1:ℝ) else 0) = -((Rᶜ).card:ℝ) := by
      rw [← sum_filter, show univ.filter (fun g => g ∉ R) = Rᶜ by ext; simp]
      simp
    have he : (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) =
        b*(∑ g ∈ X, a g) + 0.5*D.card := by
      rw [mul_sum,mul_comm (0.5:ℝ),← nsmul_eq_mul,← sum_const]
      unfold X D
      rw [sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro g _
      unfold v
      by_cases h : Disjoint R (closedNbhd G g) <;> by_cases k : a g < z <;>
        simp [h,k,le_of_not_gt,not_le.mpr]
    rw [hR]
    change B ≤ -((Rᶜ).card:ℝ) + (∑ g, if Disjoint R (closedNbhd G g) then v g else 0)
    rw [he]
    unfold B
    linarith
  have av := average l plan.hL r (fun i => (rateBounds H F plan.hd P i).1) S c B det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have rows : ∑ g, (1-exp (-(l*r g)) + v g*exp (-(l*y g)) + 0.5*mark P g +
      p*(∑ u ∈ closedNbhd G g, mark P u)*r g) ≤
        ∑ g, (C*frac H (mass F g) + p*mark P g*y g) := by
    exact sum_le_sum fun g _ => stageRow hf hn lb ub plan P sp
      (fun i hi => (mem_filter.mp (ps hi)).2) g
  have cancel : ∑ g, p*(∑ u ∈ closedNbhd G g, mark P u)*r g =
      ∑ g, p*mark P g*y g := by
    simp only [y,sum_mul,mul_sum]
    exact transposeSum G (fun g u => p*mark P u*r g)
  have size : ∑ g, mark P g = (P.card : ℝ) := by
    simp [mark]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
      sum_const,nsmul_eq_mul,card_univ,← mul_sum,size,cancel,sum_add_distrib,
      ← mul_sum] at rows
  have lower : C*gamma G ≤ C * ∑ g, frac H (mass F g) := by
    unfold B at av
    unfold y at rows
    simp only [one_mul,sum_neg_distrib] at av
    linarith
  have h := le_of_mul_le_mul_left lower plan.pos
  unfold frac mass at h
  rw [← sum_div,le_div_iff₀ pos] at h
  rw [Fintype.sum_prod_type] at ht
  exact ht.not_ge (by exact_mod_cast h)

end
end Vizing
