module
public import TSP.Interfaces
public import TSP.Flip

@[expose] public section
noncomputable section
open Finset TSP.Planar
namespace TSP.Graph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The value away from an incidence is immaterial. Each fibre of the
two-colouring on a star is a pair, so the base is automatically quartic. -/
structure Split (G : Graph V E) where
  port : V → E → Bool
  two : ∀ v k, ((G.starAt v).filter fun e => port v e = k).card = 2

namespace Split
variable {G : Graph V E} (s : Split G)

def pair (v : V) (k : Bool) := (G.starAt v).filter fun e => s.port v e = k

def hat : Graph (V × Bool) (E ⊕ V) where
  a := Sum.elim (fun e => (G.a e,s.port (G.a e) e)) (fun v => (v,false))
  b := Sum.elim (fun e => (G.b e,s.port (G.b e) e)) (fun v => (v,true))
  loopless := by
    rintro (e|v)
    · exact fun h => G.loopless e (congrArg Prod.fst h)
    · simp

def liftE : E ↪ E ⊕ V := ⟨Sum.inl,Sum.inl_injective⟩

theorem star (v : V) (k : Bool) :
    s.hat.starAt (v,k) = insert (.inr v) ((s.pair v k).map liftE) := by
  ext x
  rw [mem_star]
  cases x with
  | inl e => simp [hat, pair, liftE, mem_star]; grind
  | inr u => cases k <;> simp [hat,liftE]

theorem cubic (x) : (s.hat.starAt x).card = 3 := by
  obtain ⟨v,k⟩ := x
  rw [star,card_insert_of_notMem (by simp [liftE]),card_map]
  exact congrArg Nat.succ (s.two v k)

private theorem constant {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    (h : ¬ Proper A) (a b : α) : a ∈ A ↔ b ∈ A := by
  by_cases he : A = univ
  · simp [he]
  exact iff_of_false (fun ha => h ⟨⟨_,ha⟩,he⟩) (fun hb => h ⟨⟨_,hb⟩,he⟩)

theorem bridgeless (hc : G.FourConnected) (X) (hx : Proper X) :
    2 ≤ (s.hat.cut X).card := by
  by_contra! hn
  have uniq := card_le_one.mp (show (s.hat.cut X).card ≤ 1 by omega)
  have spoke (v : V) :
      Sum.inr v ∈ s.hat.cut X ↔ ¬ ((v,false) ∈ X ↔ (v,true) ∈ X) := by
    rw [cut,mem_filter, and_iff_right (mem_univ _)]; rfl
  have orig (e : E) :
      Sum.inl e ∈ s.hat.cut X ↔ ¬ ((G.a e,s.port (G.a e) e) ∈ X ↔
        (G.b e,s.port (G.b e) e) ∈ X) := by rw [cut,mem_filter, and_iff_right (mem_univ _)]; rfl
  have flat (k : Bool) (a b : V) : (a,k) ∈ X ↔ (b,k) ∈ X := by
    let A := univ.filter fun v : V => (v,k) ∈ X
    suffices ¬ Proper A by simpa [A] using constant this a b
    intro hA
    have big := hc A hA
    by_cases h : ∃ v, Sum.inr v ∈ s.hat.cut X
    · obtain ⟨v,hv⟩ := h
      have sub : G.cut A ⊆ s.pair v (!k) := by
        intro e he
        have same := not_not.mp (mt (orig e).mpr
          (fun h => Sum.inl_ne_inr (uniq _ h _ hv)))
        have diff (u : V) (z : Bool) (hu : ¬ ((u,z) ∈ X ↔ (u,k) ∈ X)) :
            u = v ∧ z = !k := by
          have hu' : Sum.inr u ∈ s.hat.cut X := by
            rw [spoke]; cases k <;> cases z <;> tauto
          exact ⟨Sum.inr.inj (uniq _ hu' _ hv), by cases k <;> cases z <;> first | rfl | exact (hu Iff.rfl).elim⟩
        simp only [cut,A,mem_filter,mem_univ,true_and] at he
        simp only [pair, mem_filter, mem_star]
        by_cases ha : (G.a e,s.port (G.a e) e) ∈ X ↔ (G.a e,k) ∈ X
        · obtain ⟨h1,h2⟩ := diff (G.b e) (s.port (G.b e) e) (by tauto)
          exact ⟨Or.inr h1, h1 ▸ h2⟩
        obtain ⟨h1,h2⟩ := diff _ _ ha
        exact ⟨Or.inl h1,h1 ▸ h2⟩
      have hle := card_le_card sub
      rw [pair,s.two] at hle
      omega
    · push Not at h
      have same (v : V) (z : Bool) : (v,z) ∈ X ↔ (v,k) ∈ X := by
        have hv := not_not.mp (mt (spoke v).mpr (h v))
        cases k <;> cases z <;> tauto
      have sub : (G.cut A).map liftE ⊆ s.hat.cut X := by
        intro x hx'
        obtain ⟨e,he,rfl⟩ := mem_map.mp hx'
        rw [show liftE e = Sum.inl e from rfl,orig,same (G.a e),same (G.b e)]
        simpa [cut,A] using he
      have := card_le_card sub
      rw [card_map] at this
      omega
  obtain ⟨⟨v,k⟩,hv⟩ := hx.1
  have allV (u : V) : (u,false) ∈ X ↔ (u,true) ∈ X := by
    by_contra hn'
    have splitAll (w : V) : Sum.inr w ∈ s.hat.cut X := by
      rw [spoke,flat false w u,flat true w u]; exact hn'
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (s.pair u true).card by rw [pair,s.two]; decide)
    exact G.loopless e (Sum.inr.inj (uniq _ (splitAll (G.a e)) _ (splitAll (G.b e))))
  apply hx.2
  apply eq_univ_of_forall
  rintro ⟨w,z⟩
  rw [flat z w v]
  have := allV v
  cases z <;> cases k <;> tauto

/-- Only odd shores need three edges. Even two-cuts in the split graph
are harmless, so a three-edge-connectivity hypothesis would be too strong. -/
theorem feasible (hc : G.FourConnected) : s.hat.MatchingFeasible (fun _ => 1/3) := by
  refine ⟨fun _ => by norm_num,fun v => by simp [deg,s.cubic],?_⟩
  intro U ho
  have count : U.card * 3 = 2*(s.hat.inside U).card + (s.hat.cut U).card := by
    have h := s.hat.handshake U (fun _ => 1)
    simp [deg,s.cubic] at h
    exact_mod_cast h
  rw [Nat.odd_iff] at ho
  have hn : U ≠ univ := by
    intro he
    have hz : s.hat.cut U = ∅ := by simp [cut,he]
    rw [hz,card_empty] at count
    omega
  have := s.bridgeless hc U ⟨card_pos.mp (by omega),hn⟩
  have hh : 2*((s.hat.inside U).card : ℝ) + 3 ≤ (U.card : ℝ)*3 := by
    exact_mod_cast (show 2*(s.hat.inside U).card + 3 ≤ U.card*3 by omega)
  simp; linarith

def Perfect (M : Finset (E ⊕ V)) := ∀ x, (s.hat.starAt x ∩ M).card = 1

theorem matchingLaw (hc : G.FourConnected) (I : s.hat.Edmonds) :
    ∃ p : Law {M // s.Perfect M}, ∀ e, p.avg (fun M => bit M.val e) = 1/3 := by
  obtain ⟨p,hd,hm⟩ := I _ (s.feasible hc)
  have perfect (M) (ha : M ∈ p.support) (hw : 0 < p.w M) : s.Perfect M := by
    intro v
    have he : s.hat.deg (bit M) v = 1 := by
      apply p.tight (f := fun m => s.hat.deg (bit m) v) (g := fun _ => 1)
        (fun m h _ => hd m h v) _ ha hw
      simp [deg,Law.sum,hm,s.cubic]
    rw [deg,sum_bit] at he
    exact_mod_cast he
  obtain ⟨q,hq⟩ := p.restrictTo s.Perfect perfect
  exact ⟨q,fun e => (hq (fun M => bit M e)).trans (hm e)⟩

def removed (M : Finset (E ⊕ V)) : Finset E := univ.filter fun e => Sum.inl e ∈ M

omit [Fintype V] in
@[simp] theorem mem_removed (e : E) (M : Finset (E ⊕ V)) :
    e ∈ removed M ↔ Sum.inl e ∈ M := by simp [removed]

variable {s} {M : Finset (E ⊕ V)}

theorem pairCount (h : s.Perfect M) (v : V) (k : Bool) :
    (s.pair v k ∩ removed M).card + (if Sum.inr v ∈ M then 1 else 0) = 1 := by
  have hs := h (v,k)
  rw [s.star] at hs
  have eq : (s.pair v k).map liftE ∩ M = (s.pair v k ∩ removed M).map liftE := by
    ext x
    cases x <;> simp [liftE]
  by_cases hv : Sum.inr v ∈ M
  · rw [insert_inter_of_mem hv,card_insert_of_notMem (by simp [liftE]),eq,card_map] at hs
    simpa [hv] using hs
  rw [insert_inter_of_notMem hv,eq,card_map] at hs
  simpa [hv] using hs

omit [Fintype V] in
theorem partition (s : Split G) (v : V) (D : Finset E) :
    (G.starAt v ∩ D).card =
      (s.pair v false ∩ D).card + (s.pair v true ∩ D).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    cases he : s.port v e <;> simp [pair,he]
  · simp [disjoint_left,pair]; grind

theorem degrees (h : s.Perfect M) (v : V) :
    (G.starAt v ∩ removed M).card = if Sum.inr v ∈ M then 0 else 2 := by
  rw [s.partition]
  have h₀ := pairCount h v false
  have h₁ := pairCount h v true
  by_cases hv : Sum.inr v ∈ M <;> simp [hv] at h₀ h₁ ⊢ <;> grind

/-- Lemma S, including the probability of an intact star. -/
theorem lemmaS (s : Split G) (hc : G.FourConnected) (I : s.hat.Edmonds) :
    ∃ p : Law {M // s.Perfect M},
      (∀ e, p.avg (fun M => bit (removed M.val) e) = 1/3) ∧
      (∀ v, p.avg (fun M => if (G.starAt v ∩ removed M.val).card = 0 then 1 else 0) = 1/3) ∧
      ∀ M : {M // s.Perfect M}, ∀ v, Even (G.starAt v ∩ removed M.val).card := by
  obtain ⟨p,hp⟩ := s.matchingLaw hc I
  refine ⟨p,fun e => ?_,fun v => ?_,fun m v => ?_⟩
  · simpa [bit] using hp (.inl e)
  · simp_rw [fun m : {M // s.Perfect M} => degrees m.property v]
    convert hp (.inr v) using 2
    funext m
    unfold bit
    split_ifs <;> simp_all
  · rw [degrees m.property]; split <;> decide

def Transversal (s : Split G) (U : Finset V) :=
  ∀ v k, (s.pair v k ∩ G.cut U).card ≤ 1

def NoTransversal (s : Split G) := ∀ U, Proper U → ¬ s.Transversal U

def Avoids (s : Split G) (M : Finset (E ⊕ V)) :=
  ∀ U, Proper U → s.Transversal U → ¬ G.cut U ⊆ removed M

theorem transversal_of_subset (h : s.Perfect M) (U) (hu : G.cut U ⊆ removed M) :
    s.Transversal U := by
  intro v k
  apply (card_le_card (inter_subset_inter (Subset.refl (s.pair v k)) hu)).trans
  exact (Nat.le_add_right _ _).trans_eq (pairCount h v k)

def keep (M : Finset (E ⊕ V)) (e : E) : ℕ := if e ∈ removed M then 0 else 1

omit [Fintype V] in
theorem quartic (s : Split G) : G.Quartic := by
  intro v
  simpa [pair,s.two] using s.partition v univ

theorem tour (h : s.Perfect M) (ha : s.Avoids M) : G.Tour (keep M) := by
  intro U hu
  have hs : ¬ G.cut U ⊆ removed M :=
    fun sub => ha U hu (transversal_of_subset h U sub) sub
  obtain ⟨e,he,he'⟩ := not_subset.mp hs
  constructor
  · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,he,by simp [keep,he']⟩
  have starEven (v : V) : Even (G.starAt v ∩ (removed M)ᶜ).card := by
    have hh := card_inter_add_card_sdiff (G.starAt v) (removed M)
    rw [s.quartic v,degrees h] at hh
    rw [← sdiff_eq_inter_compl,Nat.even_iff]
    split at hh <;> omega
  have heven : Even (∑ v ∈ U, (G.starAt v ∩ (removed M)ᶜ).card) :=
    Finset.even_sum _ (fun v _ => starEven v)
  have hh := G.handshake U (bit (removed M)ᶜ)
  simp only [deg,sum_bit] at hh
  norm_cast at hh
  have hk : (∑ i ∈ G.cut U, keep M i) = (G.cut U ∩ (removed M)ᶜ).card := by
    rw [show G.cut U ∩ (removed M)ᶜ = (G.cut U).filter (fun i => i ∉ removed M) by
          ext; simp]
    simp [keep,card_filter]
  rw [hk,Nat.even_iff]
  rw [Nat.even_iff] at heven
  omega

def Conclusion (G : Graph V E) := Nonempty (CPC G (1/3)) ∧
  ∀ (c : E → ℝ), (∀ e, 0 ≤ c e) → ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
    cost c (fun e => ↑(H e)) ≤ 4/3 * cost c half

/-- T+ permits arbitrary spoke marginals. Only positive atoms must avoid cuts. -/
theorem theoremTPlus (s : Split G) (p : Law {M // s.Perfect M})
    (hm : ∀ e, 1/3 ≤ p.avg (fun M => bit (removed M.val) e))
    (ha : ∀ M ∈ p.support, 0 < p.w M → s.Avoids M.val) : Conclusion G := by
  obtain ⟨q,hq⟩ := p.restrictTo (fun M => s.Avoids M.val) ha
  have cpc : Nonempty (CPC G (1/3)) := by
    refine ⟨⟨1,by decide,fun _ => _,fun _ => q,fun _ m => keep m.val.val,
      fun _ m => tour m.val.property m.property,?_,?_⟩⟩
    · intro i m e; unfold keep; split <;> decide
    intro e
    have hk (m : Finset (E ⊕ V)) : (keep m e : ℝ) = 1 - bit (removed m) e := by
      unfold keep bit; split <;> norm_num
    simp only [Fin.sum_univ_one,hk,Law.sub,Law.const,Nat.cast_one,one_mul]
    rw [hq (fun M => bit (removed M.val) e)]
    exact sub_le_sub_left (hm e) _
  refine ⟨cpc,fun c hc => ?_⟩
  obtain ⟨q'⟩ := cpc
  convert q'.bound c hc using 1; norm_num

theorem theoremT (s : Split G) (hc : G.FourConnected) (I : s.hat.Edmonds)
    (ht : s.NoTransversal) : Conclusion G := by
  obtain ⟨p,hm,_⟩ := s.lemmaS hc I
  exact s.theoremTPlus p (fun e => (hm e).ge)
    (fun _ _ _ U hu h => (ht U hu h).elim)

/-- Two distinct labels in one port lead to a and b. The case a=b
encodes a digon without identifying its parallel labels. -/
def Turn (s : Split G) (a v b : V) := ∃ k e f, e ≠ f ∧
    e ∈ s.pair v k ∧ f ∈ s.pair v k ∧ e ∈ G.starAt a ∧ f ∈ G.starAt b ∧ a ≠ v ∧ b ≠ v

variable {a b c d : V} {U : Finset V}

omit [Fintype V] [DecidableEq E] in
private theorem crosses {e : E} (h : a ≠ b) (ha : e ∈ G.starAt a) (hb : e ∈ G.starAt b)
    (hn : ¬ (a ∈ U ↔ b ∈ U)) : e ∈ G.cut U := by
  rw [mem_star] at ha hb
  rw [cut,mem_filter,and_iff_right (mem_univ _)]
  grind

omit [Fintype V] in
theorem Turn.same (t : s.Turn a b c) (h : s.Transversal U)
    (he : a ∈ U ↔ c ∈ U) : a ∈ U ↔ b ∈ U := by
  obtain ⟨k,e,f,hef,hep,hfp,hea,hfc,hab,hcb⟩ := t
  by_contra hn
  exact hef (card_le_one.mp (h b k) e
    (mem_inter.mpr ⟨hep,crosses hab hea (mem_filter.mp hep).1 hn⟩) f
    (mem_inter.mpr ⟨hfp,crosses hcb hfc (mem_filter.mp hfp).1 (by tauto)⟩))

/-- Adjacencies on paired digons and triangles. Longer circuits are unrestricted. -/
def Short (s : Split G) (a b : V) := s.Turn a b a ∨
    ∃ c, s.Turn a b c ∧ s.Turn b c a ∧ s.Turn c a b

omit [Fintype V] in
theorem Short.same (t : s.Short a b) (h : s.Transversal U) : a ∈ U ↔ b ∈ U := by
  rcases t with t | ⟨c,t,u,w⟩
  · exact t.same h Iff.rfl
  have := t.same h
  have := w.same h
  have := u.same h
  tauto

/-- Equivalence closure, additionally merging a square whose opposite
vertices have already been identified. Rotate/reverse the square to add
either of the other two vertices. -/
inductive Closure (s : Split G) : V → V → Prop
  | short {a b : V} : s.Short a b → Closure s a b
  | refl (a : V) : Closure s a a
  | symm {a b : V} : Closure s a b → Closure s b a
  | trans {a b c : V} : Closure s a b → Closure s b c → Closure s a c
  | square {a b c d : V} : s.Turn a b c → s.Turn b c d → s.Turn c d a → s.Turn d a b →
      Closure s a c → Closure s a b

omit [Fintype V] in
theorem Closure.same (t : s.Closure a b) (h : s.Transversal U) : a ∈ U ↔ b ∈ U := by
  induction t with
  | short ht => exact ht.same h
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | square ht _ _ _ _ i => exact ht.same h i

theorem corollaryT2 (s : Split G) (hc : G.FourConnected) (I : s.hat.Edmonds)
    (connected : ∀ a b, s.Closure a b) : Conclusion G := by
  apply s.theoremT hc I
  intro U hu ht
  obtain ⟨v,hv⟩ := hu.1
  exact hu.2 (eq_univ_of_forall fun w => ((connected v w).same ht).mp hv)

theorem corollaryT1 (s : Split G) (hc : G.FourConnected) (I : s.hat.Edmonds)
    (connected : ∀ a b, Relation.EqvGen s.Short a b) : Conclusion G := by
  apply s.corollaryT2 hc I
  intro a b
  induction connected a b with
  | rel _ _ h => exact .short h
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm i
  | trans _ _ _ _ _ i j => exact .trans i j

end Split
end TSP.Graph
