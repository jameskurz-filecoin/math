module

public import StsE2E.DegreeBalance
public import StsE2E.EntropyTwoEndAndTransfer
public import StsE2E.LinearAlgebraAndReserveBijection
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Section 8. Tails for reserve pairs in any point link -/

@[expose] public section
namespace StsE2E
open Finset Real
noncomputable section

def reserveLinkPairs {n : ℕ} (S : Finset (Finset (Fin n))) (v : Fin n) (R : Finset (Fin n)) :=
  (S.filter (fun B => v ∈ B)).filter (fun B => B.erase v ⊆ R)

def heavyLinkReserves {n : ℕ} (S : Finset (Finset (Fin n))) (v : Fin n) (H a : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard H).filter (fun R => a ≤ (reserveLinkPairs S v R).card)

theorem link_union_card {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsPartialSTS n S)
    (v : Fin n) {A : Finset (Finset (Fin n))} (ha : A ⊆ S.filter (fun B => v ∈ B)) :
    (A.biUnion (fun B => B.erase v)).card = 2 * A.card := by
  rw [card_biUnion]
  · have ht : ∀ B ∈ A, (B.erase v).card = 2 := by
      intro B hB
      obtain ⟨hm,hv⟩ := mem_filter.mp (ha hB)
      rw [card_erase_of_mem hv,hs.1 B hm]
    rw [sum_congr rfl ht,sum_const,smul_eq_mul,mul_comm]
  · intro B hB D hD hne
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hb,hv⟩ := mem_filter.mp (ha hB)
    obtain ⟨hd,hv'⟩ := mem_filter.mp (ha hD)
    obtain ⟨hwv,hwB⟩ := mem_erase.mp hw
    exact hne (isPartialSTS_unique_block hs hwv.symm hb hv hwB hd hv' (mem_erase.mp hw').2)

def heavyPairs {ι : Type*} {n : ℕ} (L : Finset ι) (e : ι → Finset (Fin n)) (H a : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard H).filter (fun R => a ≤ (L.filter (fun B => e B ⊆ R)).card)

theorem heavyPairs_card_le {ι : Type*} {n H a : ℕ} (L : Finset ι) (e : ι → Finset (Fin n))
    (hs : ∀ A ⊆ L, (A.biUnion e).card = 2*A.card) (ha : 2*a ≤ H) :
    (heavyPairs L e H a).card ≤ L.card.choose a * (n-2*a).choose (H-2*a) := by
  let T := L.powersetCard a
  let U := fun A : Finset ι => A.biUnion e
  let fib := fun A => ((univ : Finset (Fin n)).powersetCard H).filter (U A ⊆ ·)
  have hsub : heavyPairs L e H a ⊆ T.biUnion fib := by
    intro R hR
    obtain ⟨hr,hcount⟩ := mem_filter.mp hR
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq hcount
    refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨hA.trans (filter_subset _ _),hc⟩,
      mem_filter.mpr ⟨hr,?_⟩⟩
    intro w hw
    obtain ⟨B,hB,hw⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp (hA hB)).2 hw
  have hc (A) (hA : A ∈ T) : (fib A).card = (n-2*a).choose (H-2*a) := by
    obtain ⟨ha',hc⟩ := mem_powersetCard.mp hA
    have hu : (U A).card = 2*a := (hs A ha').trans (by rw [hc])
    unfold fib
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (hu.le.trans ha),
      card_univ,Fintype.card_fin,hu]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hc,sum_const,smul_eq_mul]
  unfold T
  rw [card_powersetCard]

theorem choose_fixed_subset {n H d : ℕ} (hh : H ≤ n) (hd : d ≤ H) :
    n^d * (n-d).choose (H-d) ≤ H^d * n.choose H := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hx : 0 < n-d := by omega
    have he : (n-d) * (n-(d+1)).choose (H-(d+1)) = (n-d).choose (H-d) * (H-d) := by
      have h := Nat.add_one_mul_choose_eq (n-(d+1)) (H-(d+1))
      rw [show n-(d+1)+1=n-d by omega,show H-(d+1)+1=H-d by omega] at h
      exact h
    have ht : n * (H-d) ≤ H * (n-d) := by
      rw [Nat.mul_sub,Nat.mul_sub]
      rw [mul_comm n H]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right d hh) _
    apply le_of_mul_le_mul_left _ hx
    calc
      _ = n^d * n * ((n-d) * (n-(d+1)).choose (H-(d+1))) := by ring
      _ = n * (H-d) * (n^d * (n-d).choose (H-d)) := by rw [he]; ring
      _ ≤ H * (n-d) * (H^d * n.choose H) := Nat.mul_le_mul ht (ih (by omega))
      _ = _ := by ring

theorem heavyPairs_scaled {ι : Type*} {n H a : ℕ} (L : Finset ι) (e : ι → Finset (Fin n))
    (hs : ∀ A ⊆ L, (A.biUnion e).card = 2*A.card) (hh : H ≤ n) :
    n^a * (heavyPairs L e H a).card ≤ (H^2)^a * n.choose H := by
  have hl : L.card ≤ n := by
    have hle := card_le_univ (L.biUnion e)
    rw [Fintype.card_fin,hs L (Subset.rfl)] at hle
    omega
  by_cases h : 2*a ≤ H
  · refine (Nat.mul_le_mul_left _ (heavyPairs_card_le L e hs h)).trans ?_
    have hc := (Nat.choose_le_pow _ a).trans (Nat.pow_le_pow_left hl a)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← mul_assoc,← pow_add,← two_mul,← pow_mul]
    exact choose_fixed_subset hh h
  · have hem : heavyPairs L e H a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro R hr
      obtain ⟨hr,hc⟩ := mem_filter.mp hr
      have hsub : ((L.filter fun B => e B ⊆ R).biUnion e) ⊆ R := by
        intro w hw
        obtain ⟨B,hB,hw'⟩ := mem_biUnion.mp hw
        exact (mem_filter.mp hB).2 hw'
      have ht := card_le_card hsub
      rw [hs _ (filter_subset _ _), (mem_powersetCard.mp hr).2] at ht
      omega
    simp [hem]

set_option exponentiation.threshold 2100 in
theorem heavyPairs_rare {ι : Type*} {n H : ℕ} (L : Finset ι) (e : ι → Finset (Fin n))
    (hs : ∀ A ⊆ L, (A.biUnion e).card = 2*A.card) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n^40 * (heavyPairs L e H 1000).card ≤ n.choose H := by
  have hpow : (H^2)^1000 ≤ n^960 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg H) hsize 2000
    rw [← rpow_mul_natCast (by positivity), show (12/25 : ℝ) * (2000 : ℕ) = (960 : ℕ) by norm_num,
      rpow_natCast] at h
    rw [← pow_mul,show (2:ℕ)*1000=2000 by decide]
    rw [← Nat.cast_pow,← Nat.cast_pow,Nat.cast_le] at h
    exact h
  apply le_of_mul_le_mul_left _ (show 0 < n^960 by positivity)
  rw [← mul_assoc,← pow_add]
  exact (heavyPairs_scaled L e hs hh).trans (Nat.mul_le_mul_right _ hpow)

/-- A simultaneous bound for the first deficit condition in Section 8.
It also holds for partial packings, with no averaging over the packing. -/
theorem reserve_link_exception_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsPartialSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n^39 * (univ.biUnion fun v : Fin n => heavyLinkReserves S v H 1000).card ≤ n.choose H := by
  have hsingle (v : Fin n) : n^40 * (heavyLinkReserves S v H 1000).card ≤ n.choose H :=
    heavyPairs_rare (S.filter fun B => v ∈ B) (fun B => B.erase v)
      (fun _ h => link_union_card hs v h) hn hh hsize
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,← pow_succ']
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  exact (sum_le_sum fun v _ => hsingle v).trans (by simp)

theorem exists_reserve_small_links {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsPartialSTS n S) (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    ∃ R : Finset (Fin n), R.card = H ∧ ∀ v, (reserveLinkPairs S v R).card < 1000 := by
  let bad := univ.biUnion fun v : Fin n => heavyLinkReserves S v H 1000
  have hc : n^39 * bad.card ≤ n.choose H := reserve_link_exception_count hs (by omega) hh hsize
  have hp : 1 < n^39 := one_lt_pow₀ (by omega) (by norm_num)
  have hlt : bad.card < ((univ : Finset (Fin n)).powersetCard H).card := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    by_contra! h
    have hb := (Nat.choose_pos hh).trans_le h
    exact (lt_of_lt_of_le (show bad.card < n^39 * bad.card from
      lt_mul_of_one_lt_left hb hp) hc).not_ge h
  obtain ⟨R,hr,hbad⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  refine ⟨R,(mem_powersetCard.mp hr).2,fun v => ?_⟩
  by_contra! h
  exact hbad (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hr,h⟩⟩)
def reserveMask {n : ℕ} (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (v c : Fin n) :=
  (univ \ R).filter (fun w =>
    (∃ x ∈ R, ({v,x,w} : Finset (Fin n)) ∈ S) ∧
    (∃ y ∈ R.erase c, ({c,y,w} : Finset (Fin n)) ∈ S))

def badMask {n : ℕ} (S : Finset (Finset (Fin n))) (H : ℕ) (v c : Fin n) :=
  ((univ : Finset (Fin n)).powersetCard H).filter fun R =>
    c ∈ R ∧ v ∉ R ∧ 3000 ≤ (reserveMask S R v c).card

def arcPair {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

theorem arc_union_card {n : ℕ} {E : Finset (Fin n × Fin n)} (he : IsVertexDisjoint E)
    (A : Finset (Fin n × Fin n)) (ha : A ⊆ E) :
    (A.biUnion arcPair).card = 2*A.card := by
  rw [card_biUnion]
  · have htwo : ∀ e ∈ A, (arcPair e).card = 2 := by
      intro e h
      simp [arcPair,he.1 e (ha h)]
    rw [sum_congr rfl htwo,sum_const,smul_eq_mul,mul_comm]
  · intro e h f h' hne
    apply disjoint_left.mpr
    intro w hw hw'
    apply he.2 e (ha h) f (ha h') hne
    simp only [arcPair,mem_insert,mem_singleton] at hw hw'
    unfold ArcsConflict
    grind

theorem link_arcs_partial_perm {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {v c : Fin n} (hvc : v ≠ c) :
    IsPartialPerm ((univ \ avoidedTriple S hs v c).image fun x =>
      (x, linkComposition S hs v c x)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (linkComposition_fixed_point_free hs hvc (mem_sdiff.mp hx).2).symm
  · intro e he f hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,rfl⟩ := mem_image.mp hf
    exact fun h => congrArg (fun z => (z,linkComposition S hs v c z)) h
  · intro e he f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    intro h
    have hxy : x = y := (linkComposition_bijective_on_avoiding hs hvc).2.1
      (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 h
    rw [hxy]

/-- Count unconditionally over the full reserve space. Every witness in the
smaller set R minus c is also a witness in R. No conditional distribution
or adjustment to the exponent is needed. -/
theorem badMask_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) (v c : Fin n) :
    n^40 * (badMask S H v c).card ≤ 3 * n.choose H := by
  by_cases hvc : v = c
  · subst v
    have h : badMask S H c c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro R hr
      exact (mem_filter.mp hr).2.2.1 (mem_filter.mp hr).2.1
    simp [h]
  let f := fun x => (x,linkComposition S hs v c x)
  let E := (univ \ avoidedTriple S hs v c).image f
  obtain ⟨χ,hχ⟩ := partial_perm_three_disjoint_split E (link_arcs_partial_perm hs hvc)
  let L := fun k => E.filter fun e => χ e = k
  let T := fun k => heavyPairs (L k) arcPair H 1000
  have hsub : badMask S H v c ⊆ univ.biUnion T := by
    intro R hR
    obtain ⟨hcard,hc,hv,hbig⟩ := mem_filter.mp hR
    obtain ⟨hinj,hmap⟩ := reserve_deficit_arc_injection hs R hc hv
    let A := fun k => (L k).filter (fun e => arcPair e ⊆ R)
    let g := fun w => f (linkMate S hs v w)
    have him : (reserveMask S R v c).image g ⊆ univ.biUnion A := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨ht,hx,hy⟩ := hmap w hw
      have hg : g w ∈ E := mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_univ _,ht⟩,rfl⟩
      refine mem_biUnion.mpr ⟨χ (g w),mem_univ _,mem_filter.mpr
        ⟨mem_filter.mpr ⟨hg,rfl⟩,?_⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|h
      · exact mem_of_mem_erase hx
      · rw [mem_singleton.mp h]; exact mem_of_mem_erase hy
    have hb := (card_le_card him).trans card_biUnion_le
    rw [card_image_of_injOn (show Set.InjOn g ↑(reserveMask S R v c) from hinj)] at hb
    obtain ⟨k,hk⟩ : ∃ k, 1000 ≤ (A k).card := by
      by_contra! h
      have hu : ∑ k, (A k).card ≤ ∑ _k : Fin 3, 999 :=
        sum_le_sum fun k _ => Nat.le_of_lt_succ (h k)
      norm_num at hu
      omega
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hcard,hk⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum fun k _ => heavyPairs_rare (L k) arcPair (arc_union_card (hχ k))
    hn hh hsize).trans (by simp)
def GoodReserve {n : ℕ} (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Prop :=
  (∀ v, (reserveLinkPairs S v R).card < 1000) ∧
  (∀ v ∉ R, ∀ c ∈ R, (reserveMask S R v c).card < 3000)

open scoped Classical in
theorem reserve_deficit_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n^38 * (((univ : Finset (Fin n)).powersetCard H).filter
      (fun R => ¬GoodReserve S R)).card ≤ 4 * n.choose H := by
  let A := univ.biUnion fun v : Fin n => heavyLinkReserves S v H 1000
  let B := univ.biUnion fun v : Fin n => univ.biUnion fun c : Fin n => badMask S H v c
  have ha : n^38 * A.card ≤ n.choose H := by
    refine le_trans ?_ (reserve_link_exception_count hs.1 hn hh hsize)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by norm_num))
  have hb : n^38 * B.card ≤ 3 * n.choose H := by
    have hx : B.card ≤ ∑ v, ∑ c, (badMask S H v c).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    rw [← mul_assoc,← pow_add]
    refine (Nat.mul_le_mul_left _ hx).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _v : Fin n, ∑ _c : Fin n, 3 * n.choose H := by
        refine sum_le_sum fun v _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun c _ => badMask_count hs hn hh hsize v c
      _ = _ := by simp; ring
  have he : (((univ : Finset (Fin n)).powersetCard H).filter
      (fun R => ¬GoodReserve S R)) ⊆ A ∪ B := by
    intro R hR
    obtain ⟨hr,h⟩ := mem_filter.mp hR
    unfold GoodReserve at h
    push Not at h
    by_cases h1 : ∀ v, (reserveLinkPairs S v R).card < 1000
    · obtain ⟨v,hv,c,hc,hbig⟩ := h h1
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr
        ⟨c,mem_univ _,mem_filter.mpr ⟨hr,hc,hv,hbig⟩⟩⟩)
    · push Not at h1
      obtain ⟨v,hv⟩ := h1
      exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hr,hv⟩⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card he).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add]
  omega

open scoped Classical in
theorem many_good_reserves {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n.choose H ≤ 2 * (((univ : Finset (Fin n)).powersetCard H).filter (GoodReserve S)).card := by
  have h := reserve_deficit_count hs (by omega) hh hsize
  have hp : 8 ≤ n^38 := (show 8 ≤ (2:ℕ)^38 by norm_num).trans (Nat.pow_le_pow_left hn _)
  have hb := (Nat.mul_le_mul_right _ hp).trans h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard H)
    (GoodReserve S)
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hc
  omega

open scoped Classical in
theorem exists_popular_reserve {n H : ℕ} (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    ∃ R : Finset (Fin n), R.card = H ∧
      stsCard n ≤ 2 * ((univ : Finset {S // IsSTS n S}).filter
        (fun S => GoodReserve S.val R)).card := by
  let Ω := {S // IsSTS n S}
  let T := (univ : Finset (Fin n)).powersetCard H
  have hT : T.card = n.choose H := by simp [T,card_powersetCard]
  have ht : T.Nonempty := card_pos.mp (by rw [hT]; exact Nat.choose_pos hh)
  let f := fun (S : Ω) R => if GoodReserve S.val R then (2 : ℕ) else 0
  have hsum : ∑ _R ∈ T, stsCard n ≤ ∑ R ∈ T, ∑ S : Ω, f S R := by
    rw [sum_const,smul_eq_mul,hT,sum_comm]
    have hcard : stsCard n = (univ : Finset Ω).card := card_univ.symm
    rw [hcard,mul_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun S _ => ?_
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact many_good_reserves S.property hn hh hsize
  by_contra! h
  apply hsum.not_gt
  refine sum_lt_sum_of_nonempty ht fun R hR => ?_
  unfold f
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact h R (mem_powersetCard.mp hR).2
def activeOrdinary {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    (R : Finset (Fin n)) (c : Fin n) :=
  (univ \ R) \ (R.erase c).image (linkMate S hs c)

def maskedNeighbours {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    (R C : Finset (Fin n)) (c v : Fin n) :=
  C.image (linkMate S hs v) ∩ activeOrdinary hs R c

theorem masked_degree_bounds {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hC : C ⊆ R) {c v : Fin n} (hv : v ∉ R) :
    (maskedNeighbours hs R C c v).card ≤ C.card ∧
    C.card - (maskedNeighbours hs R C c v).card ≤
      2 * (reserveLinkPairs S v R).card + (reserveMask S R v c).card := by
  let U := (reserveLinkPairs S v R).biUnion fun B => B.erase v
  let W := C.image (linkMate S hs v)
  have hu : U.card = 2 * (reserveLinkPairs S v R).card :=
    link_union_card hs.1 v (filter_subset _ _)
  have hw : W.card = C.card := card_image_of_injective _ (linkMate_bijective hs _).1
  have hsub : W \ activeOrdinary hs R c ⊆ U ∪ reserveMask S R v c := by
    intro w h
    obtain ⟨hW,hV⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hW
    have hx' := hC hx
    have hxv : x ≠ v := by intro h; subst x; contradiction
    have hb := (linkMate_spec hs hxv).2.2
    by_cases hR : linkMate S hs v x ∈ R
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨{v,x,linkMate S hs v x},mem_filter.mpr
        ⟨mem_filter.mpr ⟨hb,by simp⟩,?_⟩,mem_erase.mpr ⟨(linkMate_spec hs hxv).1,by simp⟩⟩
      intro y hy
      simp only [mem_erase,mem_insert,mem_singleton] at hy
      rcases hy with ⟨hne,rfl|rfl|rfl⟩
      · contradiction
      · exact hx'
      · exact hR
    · have ho : linkMate S hs v x ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _,hR⟩
      have him : linkMate S hs v x ∈ (R.erase c).image (linkMate S hs c) := by
        by_contra hnot
        exact hV (mem_sdiff.mpr ⟨ho,hnot⟩)
      obtain ⟨y,hy,heq⟩ := mem_image.mp him
      apply mem_union_right
      refine mem_filter.mpr ⟨ho,⟨x,hx',hb⟩,y,hy,?_⟩
      rw [← heq]
      exact (linkMate_spec hs (mem_erase.mp hy).1).2.2
  have hd := (card_le_card hsub).trans (card_union_le _ _)
  rw [hu] at hd
  have hsum := card_sdiff_add_card_inter W (activeOrdinary hs R c)
  change (W ∩ activeOrdinary hs R c).card ≤ C.card ∧
    C.card - (W ∩ activeOrdinary hs R c).card ≤ _
  omega

theorem masked_degree_deficit {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hg : GoodReserve S R) (hC : C ⊆ R) {c v : Fin n}
    (hc : c ∈ R) (hv : v ∈ activeOrdinary hs R c) :
    (maskedNeighbours hs R C c v).card ≤ C.card ∧
    C.card - (maskedNeighbours hs R C c v).card ≤ 5000 := by
  have hv' : v ∉ R := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
  obtain ⟨hl,hu⟩ := masked_degree_bounds hs hC (c := c) hv'
  have hp := hg.1 v
  have hq := hg.2 v hv' c hc
  exact ⟨hl,by omega⟩

theorem total_masked_deficit {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hC : C ⊆ R) {c : Fin n} (hc : c ∈ R) :
    ∑ v ∈ activeOrdinary hs R c, (C.card - (maskedNeighbours hs R C c v).card) ≤
      2 * C.card * (R.card - 1) := by
  let V := activeOrdinary hs R c
  let bad := fun v x => linkMate S hs v x ∉ V
  have hrow (v) : C.card - (maskedNeighbours hs R C c v).card =
      ∑ x ∈ C, if bad v x then 1 else 0 := by
    have him : (C.filter (fun x => linkMate S hs v x ∈ V)).image (linkMate S hs v) =
        maskedNeighbours hs R C c v := by
      ext w
      simp only [maskedNeighbours,mem_inter,mem_image,mem_filter]
      change _ ↔ _ ∧ w ∈ V
      constructor
      · rintro ⟨x,⟨hx,hm⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,hm⟩
      · rintro ⟨⟨x,hx,rfl⟩,hm⟩; exact ⟨x,⟨hx,hm⟩,rfl⟩
    rw [← him,card_image_of_injective _ (linkMate_bijective hs _).1,
      ← sum_filter,sum_const,smul_eq_mul,mul_one]
    unfold bad
    have h := card_filter_add_card_filter_not (s := C) (fun x => linkMate S hs v x ∈ V)
    omega
  have hcol (x) (hx : x ∈ C) : (∑ v ∈ V, if bad v x then 1 else 0) ≤ 2 * (R.card-1) := by
    let M := (R.erase c).image (linkMate S hs c)
    have hsub : (V.filter (fun v => bad v x)).image (linkMate S hs x) ⊆ R.erase x ∪ M := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      obtain ⟨hv,hb⟩ := mem_filter.mp hv
      have hv' : v ∉ R := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
      have hvx : v ≠ x := by intro e; subst v; exact hv' (hC hx)
      unfold bad at hb
      rw [linkMate_comm hs v x] at hb
      by_cases hr : linkMate S hs x v ∈ R
      · exact mem_union_left _ (mem_erase.mpr ⟨(linkMate_spec hs hvx).1,hr⟩)
      · apply mem_union_right
        by_contra hm
        exact hb (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hr⟩,hm⟩)
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    unfold M at hu
    rw [card_image_of_injective _ (linkMate_bijective hs _).1,card_erase_of_mem (hC hx),
      card_image_of_injective _ (linkMate_bijective hs _).1,card_erase_of_mem hc] at hu
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    omega
  simp_rw [hrow]
  rw [sum_comm]
  exact (sum_le_sum hcol).trans (by rw [sum_const,smul_eq_mul]; exact le_of_eq (by ring))
end
end StsE2E
