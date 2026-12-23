module
public import Vizing.Grouped
public import Vizing.RectResidual

/-! From group prices to a partial cover of an arbitrary target set. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma sampleBlocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (c : V → ℝ) (P : Finset (Finset V)) (B : ℝ)
    (cost : (∑ v, (1-exp (-r v) + c v * exp (-(∑ j ∈ closedNbhd G v, r j)))) +
      (∑ D ∈ P, (1-∏ v ∈ D, (1-exp (-(∑ j ∈ closedNbhd G v, r j))))) < B) :
    ∃ R : Finset V, (R.card:ℝ) +
      (∑ v, if Disjoint R (closedNbhd G v) then c v else 0) +
      (∑ D ∈ P, if ∃ v ∈ D, Disjoint R (closedNbhd G v) then (1:ℝ) else 0) < B := by
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let f : V ⊕ V → ℝ := Sum.elim (fun _ => -1) c
  let e : V ↪ V ⊕ V := ⟨Sum.inr,Sum.inr_injective⟩
  let E : Finset V ↪ Finset (V ⊕ V) := ⟨fun D => D.map e,Finset.map_injective e⟩
  by_contra! no
  have det (R : Finset V) : B - Fintype.card V ≤
      (∑ i, if Disjoint R (S i) then f i else 0) +
      ∑ D ∈ P.map E, if ∃ i ∈ D, Disjoint R (S i) then (1:ℝ) else 0 := by
    rw [Fintype.sum_sum_type,sum_map]
    simp only [S,f,E,e,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,
      disjoint_singleton_right,mem_map,exists_exists_and_eq_and]
    rw [← sum_filter, show univ.filter (· ∉ R) = Rᶜ by ext; simp,sum_const,nsmul_eq_mul]
    have hcard : ((Rᶜ).card : ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    linarith! only [no R,hcard]
  have a := groupedAverage r hr S f univ (P.map E) _ det
  rw [Fintype.sum_sum_type,sum_map] at a
  simp only [S,f,E,e,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,prod_map,
    sum_singleton,neg_mul,one_mul,sum_neg_distrib] at a
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at cost
  linarith only [cost,a]

def CoversAtCost (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p : V → ℝ)
    (B : ℝ) := ∃ (A U : Finset V), U ⊆ X ∧ Covers G A (X \ U) ∧
      (A.card:ℝ) + ∑ i ∈ U, p i < B

/-- T pays individual corrections. Light targets use an arbitrary penalty
p, and each block in P pays only for one center. -/
theorem coverBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (X T L : Finset V)
    (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (p : V → ℝ) (P : Finset (Finset V)) (B : ℝ)
    (hl : L ⊆ X)
    (cover : ∀ i ∈ X, i ∈ L ∨ i ∈ T ∨ ∃ D ∈ P, i ∈ D)
    (center : ∀ D ∈ P, ∃ v, D ⊆ closedNbhd G v)
    (cost : (∑ v, (1-exp (-r v) + ((if v ∈ T then (1:ℝ) else 0) +
      (if v ∈ L then p v else 0)) * exp (-(∑ j ∈ closedNbhd G v, r j)))) +
      (∑ D ∈ P, (1-∏ v ∈ D, (1-exp (-(∑ j ∈ closedNbhd G v, r j))))) < B) :
    CoversAtCost G X p B := by
  classical
  let c := fun v => (if v ∈ T then (1:ℝ) else 0) + if v ∈ L then p v else 0
  obtain ⟨R,hR⟩ := sampleBlocks G r hr c P B cost
  let miss := fun v => Disjoint R (closedNbhd G v)
  let U := L.filter miss
  let K := T.filter miss
  let D := P.filter fun A => ∃ i ∈ A, miss i
  have ext : ∃ S : Finset V, S.card ≤ D.card ∧ ∀ A ∈ D, A ⊆ closedNbhdSet G S := by
    by_cases hv : Nonempty V
    · inhabit V
      have a : ∀ A, ∃ v, A ∈ D → A ⊆ closedNbhd G v := by
        intro A
        by_cases ha : A ∈ D
        · obtain ⟨v,hv⟩ := center A (mem_filter.mp ha).1
          exact ⟨v,fun _ => hv⟩
        exact ⟨default,fun h => (ha h).elim⟩
      choose f hf using a
      exact ⟨D.image f,card_image_le,fun A ha i hi => mem_closedNbhdSet.mpr
        ⟨f A,mem_image_of_mem f ha,hf A ha hi⟩⟩
    exact ⟨∅,Nat.zero_le _,fun _ _ i _ => (hv ⟨i⟩).elim⟩
  obtain ⟨S,hs,he⟩ := ext
  refine ⟨R ∪ K ∪ S,U,(filter_subset _ _).trans hl,?_,?_⟩
  · intro i hi
    obtain ⟨hx,hu⟩ := mem_sdiff.mp hi
    by_cases hm : miss i
    · rcases cover i hx with il|it|⟨A,ha,h⟩
      · exact (hu (mem_filter.mpr ⟨il,hm⟩)).elim
      · exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨it,hm⟩)),self_mem_closedNbhd G i⟩
      obtain ⟨v,hv,hiv⟩ := mem_closedNbhdSet.mp
        (he A (mem_filter.mpr ⟨ha,i,h,hm⟩) h)
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,hiv⟩
    obtain ⟨v,hv,hiv⟩ := not_disjoint_iff.mp hm
    exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_left _ hv),mem_closedNbhd_comm.mp hiv⟩
  · have a : (∑ v, if Disjoint R (closedNbhd G v) then c v else 0) =
        (K.card:ℝ) + ∑ i ∈ U, p i := by
      rw [← sum_filter]
      unfold c K U miss
      rw [sum_add_distrib,← sum_filter,← sum_filter,filter_filter,
        filter_filter,sum_const,nsmul_eq_mul,mul_one]
      simp only [show ∀ A : Finset V, univ.filter (fun a => Disjoint R (closedNbhd G a) ∧ a ∈ A) = A.filter (fun a => Disjoint R (closedNbhd G a)) by intro A; ext; simp [and_comm]]
    have b : (∑ A ∈ P, if ∃ i ∈ A, Disjoint R (closedNbhd G i) then (1:ℝ) else 0) = D.card := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [a,b] at hR
    have cn : ((R ∪ K ∪ S).card:ℝ) ≤ R.card + (K.card:ℝ) + D.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hs)
    linarith

def missedBy (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) :=
  exp (-(∑ j ∈ closedNbhd G i, r j))

/-- A partition of the heavy set into ordinary targets and expensive
ones. A choice of rates may depend on the sparse remainder of the latter. -/
theorem pricedCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (X L E : Finset V) (p budget : V → ℝ) {B : ℝ}
    (total : ∑ i, budget i < B)
    (light : L ⊆ X) (expensive : E ⊆ X \ L) {k : ℕ} (hk : 0 < k)
    (test : ∀ T ⊆ E, (∀ v, (T ∩ closedNbhd G v).card < k) →
      ∃ r : V → ℝ, (∀ i, 0 ≤ r i) ∧
        (∀ i, 1-exp (-r i) ≤ budget i) ∧
        (∀ i ∈ L, 1-exp (-r i)+p i*missedBy G r i ≤ budget i) ∧
        (∀ i ∈ (X \ L) \ E, 1-exp (-r i)+missedBy G r i ≤ budget i) ∧
        (∀ i ∈ T, 1-exp (-r i)+missedBy G r i ≤ budget i) ∧
        (∀ D ⊆ E, D.card = k → (∃ v, D ⊆ closedNbhd G v) → Disjoint D T →
          1-(∏ i ∈ D, (1-missedBy G r i)) ≤ ∑ i ∈ D, (budget i-(1-exp (-r i))))) :
    CoversAtCost G X p B := by
  obtain ⟨T,P,te,sp,groups,cv,sm⟩ := peelGroups G hk E
  obtain ⟨r,nn,sel,lo,base,tr,gr⟩ := test T te sp
  let U := (X \ L) \ E
  let a (i : V) := budget i-(1-exp (-r i))
  have an (i : V) : 0 ≤ a i := sub_nonneg.mpr (sel i)
  have dis (D) (hd : D ∈ P) : Disjoint D T := by
    apply disjoint_left.mpr
    intro i hi ht
    have he := (groups D hd).1 hi
    have q := sm (fun j => if i = j then 1 else 0)
    simp only [sum_ite_eq,he,ht,ite_true] at q
    have p1 : (1:ℝ) ≤ ∑ A ∈ P, if i ∈ A then (1:ℝ) else 0 := by
      apply le_trans _ (single_le_sum (f := fun A => if i ∈ A then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hd)
      simp [hi]
    linarith
  apply coverBlocks G X (U ∪ T) L r nn p P B light
  · intro i hi
    by_cases il : i ∈ L
    · exact Or.inl il
    right
    by_cases ie : i ∈ E
    · exact (cv i ie).imp_left (mem_union_right _)
    exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,il⟩,ie⟩))
  · exact fun D h => (groups D h).2.2
  have gp : (∑ D ∈ P, (1-∏ i ∈ D, (1-missedBy G r i))) ≤
      ∑ D ∈ P, ∑ i ∈ D, a i :=
    sum_le_sum fun D hd => gr D (groups D hd).1 (groups D hd).2.1 (groups D hd).2.2 (dis D hd)
  have cost : (∑ i, ((if i ∈ U ∪ T then (1:ℝ) else 0) +
      (if i ∈ L then p i else 0))*missedBy G r i) ≤
      (∑ i ∈ Eᶜ, a i) + ∑ i ∈ T, a i := by
    rw [← show univ.filter (· ∈ Eᶜ) = Eᶜ by ext; simp,
      ← show univ.filter (· ∈ T) = T by ext; simp, sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have nn' := an i
    by_cases it : i ∈ T
    · have ie := te it
      have il := (mem_sdiff.mp (expensive ie)).2
      simp [it,il,ie,a]
      linarith [tr i it]
    by_cases ie : i ∈ E
    · have il := (mem_sdiff.mp (expensive ie)).2
      simp [it,il,ie,U]
    by_cases il : i ∈ L
    · simp [it,il,ie,U,a]
      linarith [lo i il]
    by_cases iu : i ∈ U
    · simp [it,il,ie,iu,a]
      linarith [base i iu]
    simpa [it,il,ie,iu] using nn'
  have eq : (∑ i ∈ Eᶜ, a i) + (∑ i ∈ T, a i) + (∑ D ∈ P, ∑ i ∈ D, a i)
      = (∑ i, budget i) - ∑ i, (1-exp (-r i)) := by
    rw [add_assoc,← sm,add_comm,sum_add_sum_compl]
    exact sum_sub_distrib _ _
  rw [sum_add_distrib]
  unfold missedBy at gp cost
  linarith only [gp,cost,eq,total]

lemma CoversAtCost.full {A X : Finset V} {e j B : ℝ}
    (h : CoversAtCost G (X \ closedNbhdSet G A) (fun _ => 1) B)
    (he : B ≤ (1-e) * gammaSet G X + j*(X \ closedNbhdSet G A).card) :
    e * gammaSet G X ≤ A.card + j*(X \ closedNbhdSet G A).card := by
  obtain ⟨R,U,_,hr,hu⟩ := h
  have a := targetResidual R U hr
  have b := extendTargets G X A
  have c := gammaSet_le_card (covers_self G U)
  have hn : gammaSet G X ≤ A.card + (R.card + U.card) := by omega
  rify at hn
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  linarith

lemma CoversAtCost.stage {F : V × W → ℕ} {X : Finset V} {Y : Finset W} {b D : ℝ}
    (h : CoversAtCost G X (fun i => b * ((mass F i:ℝ)/gammaSet H Y)) (D * gammaSet G X))
    (hn : 0 < gammaSet H Y) (hb : 0 ≤ b) :
    TargetStage G H F X Y D b := by
  obtain ⟨A,U,hu,cv,bound⟩ := h
  refine ⟨A,U,hu,cv,?_⟩
  have pos : (0:ℝ) < gammaSet H Y := by exact_mod_cast hn
  have hs : weight F U ≤ ∑ i ∈ U, mass F i := sum_le_sum fun i _ => mass_ge F i
  rw [← mul_sum,← sum_div,← Nat.cast_sum] at bound
  have h1 := mul_lt_mul_of_pos_right bound pos
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ pos.ne'] at h1
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hb)) h1
end
end Vizing
