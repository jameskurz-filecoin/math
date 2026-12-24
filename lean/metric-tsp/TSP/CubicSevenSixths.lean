module
public import Mathlib.Algebra.BigOperators.ModEq
public import TSP.Interfaces
public import TSP.BergeFaces

@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {H : Graph V E}

structure Cubic (H : Graph V E) : Prop where
  three : ∀ v, (H.starAt v).card = 3
  conn : ∀ U, Proper U → 3 ≤ (H.cut U).card

/-- Cyclic connectivity in edge-count form. At least as many internal edges
as vertices on each nonempty shore ensures a cycle on each side. -/
def CyclicFive (H : Graph V E) := ∀ U, Proper U →
  U.card ≤ (H.inside U).card → Uᶜ.card ≤ (H.inside Uᶜ).card → 5 ≤ (H.cut U).card

/-- A perfect matching meeting each three-cut just once. -/
def Good (H : Graph V E) (M : Finset E) :=
  ∀ U, (H.cut U).card = 3 → (H.cut U ∩ M).card = 1

namespace Cubic
variable (C : H.Cubic)
include C

omit [DecidableEq E] in
theorem counts (U : Finset V) :
    U.card * 3 = 2*(H.inside U).card + (H.cut U).card := by
  have h := H.handshake U (fun _ => 1)
  simp [deg,C.three] at h
  exact_mod_cast h

omit [DecidableEq E] in
theorem feasible : H.MatchingFeasible (fun _ => 1/3) := by
  refine ⟨fun _ => by norm_num,fun v => by simp [deg,C.three],?_⟩
  intro U ho
  have he : U.Nonempty := card_pos.mp (by rw [Nat.odd_iff] at ho; omega)
  have hn : U ≠ univ := by
    intro h
    have hc : H.cut U = ∅ := by simp [cut,h]
    have := C.counts U
    rw [hc,card_empty] at this
    rw [Nat.odd_iff] at ho
    omega
  have h : 2*(H.inside U).card + 3 ≤ U.card * 3 := by
    have := C.counts U; have := C.conn U ⟨he,hn⟩; omega
  have hh : 2*((H.inside U).card : ℝ) + 3 ≤ (U.card : ℝ)*3 := by exact_mod_cast h
  simp; linarith

/-- Saturate all vertex degrees first, then every three-cut. -/
theorem matchingLaw (I : H.Edmonds) :
    ∃ p : Law {M // H.Good M}, ∀ e, p.avg (fun M => bit M.val e) = 1/3 := by
  obtain ⟨p,hd,hm⟩ := I _ C.feasible
  have perfect (M) (ha : M ∈ p.support) (hw : 0 < p.w M) (v : V) :
      H.deg (bit M) v = 1 := by
    apply p.tight (f := fun m => H.deg (bit m) v) (g := fun _ => 1)
      (fun m h _ => hd m h v) _ ha hw
    simp [deg,Law.sum,hm,C.three]
  have good (M) (ha : M ∈ p.support) (hw : 0 < p.w M) : H.Good M := by
    intro U hu
    have lower (N) (hn : N ∈ p.support) (hp : 0 < p.w N) :
        1 ≤ ∑ e ∈ H.cut U, bit N e := by
      have h := H.handshake U (bit N)
      simp only [perfect N hn hp,sum_const,nsmul_eq_mul,mul_one,sum_bit] at h
      norm_cast at h
      rw [sum_bit]
      have := C.counts U
      exact_mod_cast (show 1 ≤ (H.cut U ∩ N).card by omega)
    have eq : p.avg (fun _ => 1) = p.avg (fun N => ∑ e ∈ H.cut U, bit N e) := by
      simp [Law.sum,hm,hu]
    have ht := p.tight (f := fun _ => 1) lower eq ha hw
    rw [sum_bit] at ht
    exact_mod_cast ht.symm
  obtain ⟨q,hq⟩ := p.restrictTo H.Good good
  exact ⟨q,fun e => (hq (fun M => bit M e)).trans (hm e)⟩

theorem fourCut {M} (h : H.Good M) (U) (hu : Proper U) (hc : H.cut U ⊆ M) :
    4 ≤ (H.cut U).card := by
  have := C.conn U hu
  by_contra! hn
  have hh := h U (by omega)
  rw [inter_eq_left.mpr hc] at hh
  omega

theorem fiveCut (h5 : H.CyclicFive) {M} (h : H.Good M)
    (U) (hu : Proper U) (hc : H.cut U ⊆ M) : 5 ≤ (H.cut U).card := by
  have dense (S : Finset V) (hs : H.cut S ⊆ M) : S.card ≤ (H.inside S).card := by
    have d (v) : H.deg (bit M) v = 1 := by
      rw [deg,sum_bit,starAt,h _ (C.three v)]; norm_num
    have hx := H.handshake S (bit M)
    simp only [d,sum_bit,inter_eq_left.mpr hs,sum_const,nsmul_eq_mul,mul_one] at hx
    norm_cast at hx
    have := C.counts S
    omega
  exact h5 U hu (dense U hc) (dense _ (by rwa [cut_compl]))

omit C in
theorem deletionLaw (I : H.Cographic) (M : Finset E) (φ : ℝ)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 1)
    (bound : ∀ U, Proper U → H.cut U ⊆ M → 2 ≤ (1-φ)*(H.cut U).card) :
    ∃ p : Law {D // H.Removable M D}, ∀ e ∈ M, p.avg (fun D => bit D.val e) = φ := by
  apply I M φ h0 h1
  intro P hP part sides
  have h (S) (hs : S ∈ P) : Proper S := by
    refine ⟨(sides S hs).1,?_⟩
    intro he
    obtain ⟨T,ht,hts⟩ := exists_mem_ne (s := P) (a := S) (by omega)
    obtain ⟨v,hv⟩ := (sides T ht).1
    exact hts ((part v).unique ⟨ht,hv⟩ ⟨hs,by simp [he]⟩)
  refine le_trans ?_ (sum_le_sum (fun S hs => bound S (h S hs) (sides S hs).2))
  simp; linarith

/-- A line edge is labelled by its common vertex and the *omitted*
member of that vertex's star. -/
abbrev Corner (H : Graph V E) := (v : V) × {e // e ∈ H.starAt v}

theorem endpoints (l : Corner H) :
    ∃ x y, x ≠ y ∧ (H.starAt l.1).erase l.2.val = {x,y} :=
  card_eq_two.mp (by rw [card_erase_of_mem l.2.property,C.three])

def line (C : H.Cubic) : Graph E (Corner H) where
  a l := (C.endpoints l).choose
  b l := (C.endpoints l).choose_spec.choose
  loopless l := (C.endpoints l).choose_spec.choose_spec.1

theorem triple {M : Finset E} (hm : H.Good M) (v : V) :
    ∃ m u w, m ≠ u ∧ m ≠ w ∧ u ≠ w ∧ H.starAt v = {m,u,w} ∧
      m ∈ M ∧ u ∉ M ∧ w ∉ M := by
  obtain ⟨m,he⟩ := card_eq_one.mp (show (H.starAt v ∩ M).card = 1 from hm _ (C.three v))
  have hmem : m ∈ H.starAt v ∩ M := he.symm ▸ mem_singleton_self m
  obtain ⟨hs,hM⟩ := mem_inter.mp hmem
  obtain ⟨u,w,hn,huw⟩ := C.endpoints ⟨v,m,hs⟩
  change (H.starAt v).erase m = {u,w} at huw
  have h1 := mem_erase.mp (huw.symm ▸ mem_insert_self u {w} : u ∈ (H.starAt v).erase m)
  have h2 := mem_erase.mp (show w ∈ (H.starAt v).erase m by simp [huw])
  refine ⟨m,u,w,h1.1.symm,h2.1.symm,hn,by rw [← huw,insert_erase hs],hM,?_,?_⟩
  · exact fun h => h1.1 (mem_singleton.mp (he ▸ mem_inter.mpr ⟨h1.2,h⟩))
  · exact fun h => h2.1 (mem_singleton.mp (he ▸ mem_inter.mpr ⟨h2.2,h⟩))

def chosen (H : Graph V E) (coin : Bool) (m : E) := if coin then H.a m else H.b m

def flipped (H : Graph V E) (D : Finset E) (coin : Bool) (v : V) :=
  decide (∃ m ∈ D, chosen H coin m = v)

def keep (H : Graph V E) (M D : Finset E) (coin : Bool) (l : Corner H) : ℕ :=
  if decide (l.2.val ∈ M) = flipped H D coin l.1 then 1 else 0

omit C [Fintype V] in
theorem flipAt {M D : Finset E} (hm : H.Good M) (hd : D ⊆ M)
    (v : V) (hv : (H.starAt v).card = 3) (m : E) (hs : m ∈ H.starAt v) (hM : m ∈ M)
    (coin : Bool) :
    flipped H D coin v = decide (m ∈ D ∧ chosen H coin m = v) := by
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (H.starAt v ∩ M).card = 1 from hm _ hv)
  unfold flipped
  congr 1
  apply propext
  constructor
  · rintro ⟨e,he,hev⟩
    have he' : e ∈ H.starAt v := by
      rw [H.mem_star]; unfold chosen at hev; split at hev <;> tauto
    have eq : e = m := by
      have h1 := mem_inter.mpr ⟨he',hd he⟩
      have h2 := mem_inter.mpr ⟨hs,hM⟩
      rw [hz,mem_singleton] at h1 h2
      exact h1.trans h2.symm
    exact eq ▸ And.intro he hev
  exact fun h => ⟨m,h⟩

def crosses (S : Finset E) (x y : E) : ℕ := if x ∈ S ↔ y ∈ S then 0 else 1

def localCut (C : H.Cubic) (M D S : Finset E) (coin : Bool) (v : V) :=
  ∑ z : {e // e ∈ H.starAt v},
    crosses S (C.line.a ⟨v,z⟩) (C.line.b ⟨v,z⟩) * keep H M D coin ⟨v,z⟩

theorem cutSum (M D S : Finset E) (coin : Bool) :
    ∑ l ∈ C.line.cut S, keep H M D coin l = ∑ v, C.localCut M D S coin v := by
  unfold cut localCut
  rw [sum_filter, Fintype.sum_sigma]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro z _
  unfold crosses
  split_ifs <;> simp_all only [zero_mul,one_mul]

theorem crossEq (S : Finset E) (l : Corner H) (x y : E)
    (h : (H.starAt l.1).erase l.2.val = {x,y}) :
    crosses S (C.line.a l) (C.line.b l) = crosses S x y := by
  have he : ({C.line.a l,C.line.b l} : Finset E) = {x,y} :=
    (C.endpoints l).choose_spec.choose_spec.2.symm.trans h
  have ha : C.line.a l ∈ ({x,y} : Finset E) := by rw [← he]; simp
  have hb : C.line.b l ∈ ({x,y} : Finset E) := by rw [← he]; simp
  have := C.line.loopless l
  simp only [mem_insert,mem_singleton] at ha hb
  unfold crosses; split_ifs <;> grind

/-- Zero cut mass forces agreement on all active incidences. Modulo two,
the contribution is the number of selected nonmatching stubs. -/
theorem localRule {M : Finset E} (hm : H.Good M) (D S : Finset E) (coin : Bool) (v : V) :
    (C.localCut M D S coin v ≡
      ∑ e ∈ H.starAt v, (if e ∈ S ∧ e ∉ M then 1 else 0) [MOD 2]) ∧
    (C.localCut M D S coin v = 0 → ∃ b : Prop, ∀ e ∈ H.starAt v,
      (e ∉ M ∨ flipped H D coin v = false) → (e ∈ S ↔ b)) := by
  obtain ⟨m,u,w,h1,h2,h3,ht,hM,hu,hw⟩ := C.triple hm v
  let f := fun z : {e // e ∈ H.starAt v} =>
    crosses S (C.line.a ⟨v,z⟩) (C.line.b ⟨v,z⟩) * keep H M D coin ⟨v,z⟩
  let a : {e // e ∈ H.starAt v} := ⟨m,by simp [ht]⟩
  let b : {e // e ∈ H.starAt v} := ⟨u,by simp [ht]⟩
  let c : {e // e ∈ H.starAt v} := ⟨w,by simp [ht]⟩
  have hall : (univ : Finset {e // e ∈ H.starAt v}) = {a,b,c} := by
    ext z
    have hh := z.property
    simp only [ht] at hh
    simpa [a,b,c,Subtype.ext_iff] using hh
  have he : C.localCut M D S coin v = f a + (f b + f c) := by
    change ∑ z, f z = _
    rw [hall,sum_insert (by simp [a,b,c,Subtype.ext_iff,h1,h2]),
      sum_insert (by simp [b,c,Subtype.ext_iff,h3]),sum_singleton]
  have ha := C.crossEq S ⟨v,a⟩ u w (by ext; simp [a,ht]; grind)
  have hb := C.crossEq S ⟨v,b⟩ m w (by ext; simp [b,ht]; grind)
  have hc := C.crossEq S ⟨v,c⟩ m u (by ext; simp [c,ht]; grind)
  rw [he]
  dsimp only [f]
  rw [ha,hb,hc,ht]
  simp only [keep,a,b,c,hM,hu,hw,decide_true,decide_false]
  rw [sum_insert (by simp [h1,h2]),sum_insert (by simp [h3]),sum_singleton]
  simp [hu,hw,hM]
  constructor
  · unfold crosses Nat.ModEq
    cases flipped H D coin v <;> by_cases hm' : m ∈ S <;>
      by_cases hu' : u ∈ S <;> by_cases hw' : w ∈ S <;> simp [hm',hu',hw']
  · intro hz hmw hmu
    refine ⟨u ∈ S,?_⟩
    unfold crosses at hz hmw hmu
    cases hf : flipped H D coin v <;> grind

theorem tour {M D : Finset E} (hm : H.Good M) (hd : H.Removable M D) (coin : Bool) :
    C.line.Tour (keep H M D coin) := by
  classical
  intro S hs
  rw [C.cutSum]
  constructor
  · by_contra! hn
    have zero := (sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le
      (C.localCut M D S coin v))).mp (Nat.eq_zero_of_le_zero hn)
    choose mark hmark using fun v => (C.localRule hm D S coin v).2 (zero v (mem_univ v))
    have active (e v) (hv : e ∈ H.starAt v) (ha : e ∉ D ∨ chosen H coin e ≠ v) :
        e ∈ S ↔ mark v := by
      apply hmark v e hv
      by_cases h : e ∈ M
      · right
        rw [flipAt hm hd.1 v (C.three v) e hv h coin]
        simp; tauto
      exact .inl h
    have lifted (e : E) : ∃ v, e ∈ S ↔ mark v := by
      by_cases h : chosen H coin e = H.a e
      · exact ⟨H.b e,active e _ ((H.mem_star _ _).mpr (.inr rfl))
          (.inr (h ▸ H.loopless e : chosen H coin e ≠ H.b e))⟩
      exact ⟨H.a e,active e _ ((H.mem_star _ _).mpr (.inl rfl)) (.inr h)⟩
    let U := univ.filter mark
    have proper : Proper U := by
      obtain ⟨e,he⟩ := hs.1
      obtain ⟨v,hv⟩ := lifted e
      refine ⟨⟨v,mem_filter.mpr ⟨mem_univ _,hv.mp he⟩⟩,fun hu => hs.2 ?_⟩
      apply eq_univ_of_forall
      intro i
      obtain ⟨w,hw⟩ := lifted i
      exact hw.mpr (mem_filter.mp (show w ∈ U by rw [hu]; simp)).2
    obtain ⟨e,he,hen⟩ := hd.2 U proper
    have h1 := active e (H.a e) ((H.mem_star _ _).mpr (.inl rfl)) (.inl hen)
    have h2 := active e (H.b e) ((H.mem_star _ _).mpr (.inr rfl)) (.inl hen)
    exact (mem_filter.mp he).2 (by simpa [U] using h1.symm.trans h2)
  · let f := fun e => if e ∈ S ∧ e ∉ M then 1 else 0
    have h : ∑ v, ∑ e ∈ H.starAt v, f e = 2 * ∑ e, f e := by
      have hh := H.total_deg (fun e => (f e : ℝ))
      simp only [deg] at hh
      exact_mod_cast hh
    have hh := Nat.ModEq.sum (s := univ) fun v _ => (C.localRule hm D S coin v).1
    change _ ≡ ∑ v, ∑ e ∈ H.starAt v, f e [MOD 2] at hh
    rw [h] at hh
    rw [Nat.even_iff]
    unfold Nat.ModEq at hh; simpa using hh

/-- A single fair global orientation bit suffices. No independence between
the endpoint choices of distinct deleted edges is needed. -/
theorem pairSum {M D : Finset E} (hm : H.Good M) (hd : D ⊆ M)
    (l : Corner H) (m : E) (hs : m ∈ H.starAt l.1) (hM : m ∈ M) :
    (keep H M D true l : ℝ) + keep H M D false l =
      2*(1-bit M l.2.val) + (2*bit M l.2.val-1)*bit D m := by
  unfold keep
  rw [flipAt hm hd _ (C.three _) m hs hM true, flipAt hm hd _ (C.three _) m hs hM false]
  have hl := H.loopless m
  rcases (H.mem_star _ _).mp hs with h | h
  · have hn : H.b m ≠ l.1 := by grind
    by_cases hz : l.2.val ∈ M <;> by_cases he : m ∈ D <;> norm_num [bit,chosen,h,hn,hz,he]
  · have hn : H.a m ≠ l.1 := by grind
    by_cases hz : l.2.val ∈ M <;> by_cases he : m ∈ D <;> norm_num [bit,chosen,h,hn,hz,he]

theorem conditional {M : Finset E} (hm : H.Good M) (φ : ℝ)
    (q : Law {D // H.Removable M D}) (hq : ∀ e ∈ M, q.avg (fun D => bit D.val e) = φ)
    (l : Corner H) :
    q.avg (fun D => (keep H M D.val true l : ℝ) + keep H M D.val false l) =
      2-φ+(2*φ-2)*bit M l.2.val := by
  obtain ⟨m,u,w,_,_,_,ht,hM,_⟩ := C.triple hm l.1
  have hs : m ∈ H.starAt l.1 := by simp [ht]
  simp_rw [fun D : {D // H.Removable M D} => C.pairSum hm D.property.1 l m hs hM,
    Law.add,Law.mul,Law.const,hq m hM]
  ring

open TSP.Planar

theorem cpc (I : H.Edmonds) (K : H.Cographic) (φ : ℝ)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 1)
    (bound : ∀ M, H.Good M → ∀ U, Proper U → H.cut U ⊆ M → 2 ≤ (1-φ)*(H.cut U).card) :
    Nonempty (CPC C.line (1/3+φ/6)) := by
  obtain ⟨p,hp⟩ := C.matchingLaw I
  choose q hq using fun M : {M // H.Good M} =>
    deletionLaw K M.val φ h0 h1 (bound M.val M.property)
  refine ⟨⟨2,by decide,fun _ => (M : {M // H.Good M}) × {D // H.Removable M.val D},
    fun _ => p.joint q,fun i a => keep H a.1.val a.2.val (decide (i = 0)),
    fun _ a => C.tour a.1.property a.2.property _,?_,?_⟩⟩
  · intro _ _ _; unfold keep; split <;> decide
  intro l
  rw [Fin.sum_univ_two, ← Law.add,Law.joint_avg]
  change p.avg (fun M => (q M).avg (fun D =>
    (keep H M.val D.val true l : ℝ) + keep H M.val D.val false l)) ≤ _
  simp_rw [fun M => C.conditional M.property φ (q M) (hq M) l,
    Law.add,Law.const,Law.mul,hp]
  norm_num
  linarith

theorem cpcFiveTwelfths (I : H.Edmonds) (K : H.Cographic) :
    Nonempty (CPC C.line (5/12)) := by
  rw [show (5:ℝ)/12 = 1/3+(1/2)/6 by norm_num]
  apply C.cpc I K _ (by norm_num) (by norm_num)
  intro M hm U hu hc
  have h : (4:ℝ) ≤ (H.cut U).card := by exact_mod_cast C.fourCut hm U hu hc
  linarith

theorem cpcThirteenThirtieths (I : H.Edmonds) (K : H.Cographic) (h5 : H.CyclicFive) :
    Nonempty (CPC C.line (13/30)) := by
  rw [show (13:ℝ)/30 = 1/3+(3/5)/6 by norm_num]
  apply C.cpc I K _ (by norm_num) (by norm_num)
  intro M hm U hu hc
  have h : (5:ℝ) ≤ (H.cut U).card := by exact_mod_cast C.fiveCut h5 hm U hu hc
  linarith

theorem sevenSixths (I : H.Edmonds) (K : H.Cographic)
    (c : Corner H → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Corner H → ℕ, C.line.Tour J ∧ (∀ e, J e ≤ 1) ∧
      cost c (fun e => ↑(J e)) ≤ 7/6 * cost c half := by
  obtain ⟨p⟩ := C.cpcFiveTwelfths I K
  convert p.bound c hc using 1; norm_num

theorem seventeenFifteenths (I : H.Edmonds) (K : H.Cographic) (h5 : H.CyclicFive)
    (c : Corner H → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Corner H → ℕ, C.line.Tour J ∧ (∀ e, J e ≤ 1) ∧
      cost c (fun e => ↑(J e)) ≤ 17/15 * cost c half := by
  obtain ⟨p⟩ := C.cpcThirteenThirtieths I K h5
  convert p.bound c hc using 1; norm_num

end Cubic
end TSP.Graph
