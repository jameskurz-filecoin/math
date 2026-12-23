module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! The capacity-three transversal bound. U indexes the hyperedges, and
B v is the set of edge indices incident to vertex v. -/
namespace Vizing.Rung
open Finset
variable {E V : Type*} [DecidableEq E] (B : V → Finset E)

def Link (x y : E) := ∃ v, x ∈ B v ∧ y ∈ B v

inductive Paired : Finset E → Prop
  | nil : Paired ∅
  | add {M x y} : x ≠ y → x ∉ M → y ∉ M → Link B x y → Paired M →
      Paired (insert x (insert y M))

variable {B} {A D U : Finset E} {x y : E}

omit [DecidableEq E] in
lemma Link.flip (h : Link B x y) : Link B y x := by
  obtain ⟨v,hx,hy⟩ := h
  exact ⟨v,hy,hx⟩

lemma Paired.even (h : Paired B A) : Even A.card := by
  induction h with
  | nil => simp
  | @add M x y ne nx ny _ _ ih =>
    rw [card_insert_of_notMem (by simp [ne,nx]), card_insert_of_notMem ny]
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,by omega⟩

lemma Paired.join (h : Paired B A) (k : Paired B D) (hd : Disjoint A D) :
    Paired B (A ∪ D) := by
  induction h with
  | nil => simpa
  | @add M x y ne nx ny l _ ih =>
    simp only [disjoint_insert_left] at hd
    rw [insert_union, insert_union]
    exact .add ne (by simp [nx,hd.1]) (by simp [ny,hd.2.1]) l (ih hd.2.2)

lemma Paired.peel (h : Paired B A) (hx : x ∈ A) :
    ∃ y M, x ≠ y ∧ x ∉ M ∧ y ∉ M ∧ Link B x y ∧ Paired B M ∧
      A = insert x (insert y M) := by
  induction h with
  | nil => simp at hx
  | @add M a b ne na nb l m ih =>
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact ⟨b,M,ne,na,nb,l,m,rfl⟩
    · exact ⟨a,M,ne.symm,nb,na,l.flip,m,insert_comm ..⟩
    obtain ⟨y,N,xy,nx,ny,r,p,rfl⟩ := ih hx
    refine ⟨y,insert a (insert b N),xy,?_,?_,r,
      .add ne (by grind) (by grind) l p,?_⟩
    · grind
    · grind
    · ext; simp; tauto

def toggle (b : E) (M : Finset E) := if b ∈ M then M.erase b else insert b M

@[simp] lemma mem_toggle {b z : E} {M : Finset E} :
    z ∈ toggle b M ↔ (z = b ∧ b ∉ M) ∨ (z ≠ b ∧ z ∈ M) := by
  unfold toggle
  split <;> simp <;> grind

/-- Switch the alternating path starting at x, recording its other end. -/
lemma exchange {A D : Finset E} {x : E} (h : Paired B A) (k : Paired B D) (hx : x ∈ A) (dx : x ∉ D) :
    ∃ b, b ≠ x ∧ ((b ∈ A ∧ b ∉ D) ∨ (b ∉ A ∧ b ∈ D)) ∧
      Paired B (toggle b (A.erase x)) ∧ Paired B (insert x (toggle b D)) := by
  obtain ⟨y,M,ne,nx,ny,l,m,eq⟩ := h.peel hx
  by_cases dy : y ∈ D
  · have lt : D.card + M.card < A.card + D.card := by
      rw [eq,card_insert_of_notMem (by simp [ne,nx]), card_insert_of_notMem ny]
      omega
    obtain ⟨b,by',hb,p,q⟩ := exchange k m dy ny
    have bx : b ≠ x := by grind
    refine ⟨b,bx,by grind,?_,?_⟩
    · convert q using 1
      ext; simp [eq]; grind
    · have r := Paired.add ne (M := toggle b (D.erase y)) (by simp; grind)
        (by simp; grind) l p
      convert r using 1
      ext; simp; grind
  · refine ⟨y,ne.symm,by grind,?_,?_⟩
    · convert m using 1
      ext; simp [eq]; grind
    · simpa [toggle,dy] using Paired.add ne dx dy l k
termination_by A.card + D.card


variable (B U) in
def Best (M : Finset E) := Paired B M ∧ M ⊆ U ∧
    ∀ N ⊆ U, Paired B N → N.card ≤ M.card

lemma bestExists (B : V → Finset E) (U : Finset E) : ∃ M, Best B U M := by
  classical
  let L := U.powerset.filter (Paired B)
  have h : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .nil⟩
  obtain ⟨M,hM,opt⟩ := L.exists_max_image card ⟨_,h⟩
  exact ⟨M,(mem_filter.mp hM).2,mem_powerset.mp (mem_filter.mp hM).1,
    fun N s p => opt N (mem_filter.mpr ⟨mem_powerset.mpr s,p⟩)⟩

lemma Best.separate (h : Best B U A) (hx : x ∈ U) (nx : x ∉ A)
    (hy : y ∈ U) (ny : y ∉ A) (ne : x ≠ y) : ¬ Link B x y := by
  intro l
  have f := h.2.2 _ (insert_subset hx (insert_subset hy h.2.1)) (.add ne nx ny l h.1)
  rw [card_insert_of_notMem (by simp [ne,nx]),card_insert_of_notMem ny] at f
  omega

lemma Best.switch (h : Best B U A) (k : Best B U D) (hx : x ∈ A) (dx : x ∉ D) :
    ∃ b ∈ U, b ∉ A ∧ Best B U (insert b (A.erase x)) := by
  obtain ⟨b,ne,hb,p,q⟩ := exchange h.1 k.1 hx dx
  rcases hb with ⟨ba,bd⟩|⟨ba,bd⟩
  · rw [toggle,ite_eq_right bd] at q
    have f := k.2.2 _ (insert_subset (h.2.1 hx) (insert_subset (h.2.1 ba) k.2.1)) q
    rw [card_insert_of_notMem (by simp [ne.symm,dx]),card_insert_of_notMem bd] at f
    omega
  · rw [toggle,ite_eq_right (by simp [ba])] at p
    exact ⟨b,k.2.1 bd,ba,p,insert_subset (k.2.1 bd) ((erase_subset _ _).trans h.2.1),
      fun N s t => by
        rw [card_insert_of_notMem (by simp [ba]),card_erase_add_one hx]
        exact h.2.2 _ s t⟩

variable (B U) in
def Together (x y : E) := x ≠ y ∧ ∃ M, Best B U M ∧ x ∉ M ∧ y ∉ M

/-- Gallai's lemma in cut form. -/
lemma cut (free : ∀ z ∈ U, ∃ M, Best B U M ∧ z ∉ M)
    (hx : x ∈ U) (hy : y ∈ U) (t : Together B U x y) :
    ∃ S ⊆ U, S.Nonempty ∧ (U \ S).Nonempty ∧
      ∀ a ∈ S, ∀ b ∈ U \ S, ¬ Link B a b := by
  classical
  let S := U.filter (fun z => ¬ Together B U x z)
  refine ⟨S,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx, fun h => h.1 rfl⟩⟩,
    ⟨y,mem_sdiff.mpr ⟨hy,fun f => (mem_filter.mp f).2 t⟩⟩,?_⟩
  intro a ha b hb l
  obtain ⟨au,ta⟩ := mem_filter.mp ha
  obtain ⟨bu,bs⟩ := mem_sdiff.mp hb
  have ab : a ≠ b := by grind
  have tb : Together B U x b := by
    by_contra n
    exact bs (mem_filter.mpr ⟨bu,n⟩)
  obtain ⟨xb,M,m,nx,nb⟩ := tb
  have am : a ∈ M := by
    by_contra na
    exact m.separate au na bu nb ab l
  obtain ⟨N,n,an'⟩ := free a au
  obtain ⟨c,_,_,r⟩ := m.switch n am an'
  by_cases bc : b = c
  · exact ta ⟨by grind,_,r,by simp; grind,by simp; grind⟩
  · exact r.separate au (by simp; grind) bu (by simp [bc,nb]) ab l


variable (B U) in
def Hits (C : Finset V) := ∀ x ∈ U, ∃ v ∈ C, x ∈ B v

variable (B U) in
def Fits (w : E → ℕ) := ∀ v, ∑ x ∈ U ∩ B v, w x ≤ 3

variable (B U) in
def Good := ∃ (M : Finset E) (C : Finset V) (w : E → ℕ),
  Paired B M ∧ M ⊆ U ∧ Hits B U C ∧ Fits B U w ∧
  6 * U.card + 4 * C.card ≤ 5 * M.card + 4 * ∑ x ∈ U, w x

variable [DecidableEq V]

lemma Paired.cover (h : Paired B A) : ∃ C, Hits B A C ∧ 2*C.card ≤ A.card := by
  induction h with
  | nil => exact ⟨∅,by simp [Hits],by simp⟩
  | @add M x y ne nx ny l _ ih =>
    obtain ⟨v,hx,hy⟩ := l
    obtain ⟨C,c,hc⟩ := ih
    refine ⟨insert v C,?_,?_⟩
    · intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl|rfl|hz
      · exact ⟨v,mem_insert_self ..,hx⟩
      · exact ⟨v,mem_insert_self ..,hy⟩
      obtain ⟨u,hu,hz⟩ := c _ hz
      exact ⟨u,mem_insert_of_mem hu,hz⟩
    · rw [card_insert_of_notMem (show x ∉ insert y M by simp [ne,nx]),card_insert_of_notMem ny]
      have := card_insert_le v C
      omega

lemma extend {A : Finset E} {v : V} {C : Finset V} {w : E → ℕ}
    (hu : U ⊆ A ∪ B v) (s : A ⊆ U) (hc : Hits B A C) (hw : Fits B A w) :
    ∃ D f, Hits B U D ∧ Fits B U f ∧ D.card ≤ C.card+1 ∧
      ∑ x ∈ U, f x = ∑ x ∈ A, w x := by
  refine ⟨insert v C,fun x => if x ∈ A then w x else 0,?_,?_,card_insert_le ..,?_⟩
  · intro x hx
    rcases mem_union.mp (hu hx) with ha|hb
    · obtain ⟨u,uc,xu⟩ := hc x ha
      exact ⟨u,mem_insert_of_mem uc,xu⟩
    · exact ⟨v,mem_insert_self ..,hb⟩
  · intro u
    rw [← sum_filter,show (U ∩ B u).filter (· ∈ A) = A ∩ B u by ext; simp; grind]
    exact hw u
  · rw [← sum_filter,show U.filter (· ∈ A) = A by ext; simp; grind]

lemma combine (s : A ⊆ U) (sep : ∀ a ∈ A, ∀ b ∈ U \ A, ¬ Link B a b)
    (p : Good B A) (q : Good B (U \ A)) : Good B U := by
  obtain ⟨M,C,w,m,ms,c,f,h⟩ := p
  obtain ⟨N,D,z,n,ns,d,g,k⟩ := q
  have dis : Disjoint A (U \ A) := disjoint_sdiff_self_right
  have eq : A ∪ (U \ A) = U := union_sdiff_of_subset s
  have md := dis.mono ms ns
  refine ⟨M ∪ N,C ∪ D,fun i => if i ∈ A then w i else z i,m.join n md,
    (union_subset_union ms ns).trans eq.subset,?_,?_,?_⟩
  · intro i hi
    by_cases a : i ∈ A
    · obtain ⟨v,hv,t⟩ := c i a
      exact ⟨v,mem_union_left _ hv,t⟩
    · obtain ⟨v,hv,t⟩ := d i (mem_sdiff.mpr ⟨hi,a⟩)
      exact ⟨v,mem_union_right _ hv,t⟩
  · intro v
    by_cases meet : ∃ a ∈ A, a ∈ B v
    · obtain ⟨a,ha,hv⟩ := meet
      have sub : U ∩ B v ⊆ A := by
        intro b hb
        by_contra ba
        exact sep a ha b (mem_sdiff.mpr ⟨(mem_inter.mp hb).1,ba⟩) ⟨v,hv,(mem_inter.mp hb).2⟩
      rw [sum_congr rfl (fun i hi => ite_eq_left (sub hi) : ∀ i ∈ U ∩ B v,
          (if i ∈ A then w i else z i) = w i),
          show U ∩ B v = A ∩ B v by ext; grind]
      exact f v
    · rw [sum_congr rfl (fun i hi => ite_eq_right (by grind) :
          ∀ i ∈ U ∩ B v, (if i ∈ A then w i else z i) = z i),
          show U ∩ B v = (U \ A) ∩ B v by ext; grind]
      exact g v
  · rw [card_union_of_disjoint md,← eq,card_union_of_disjoint dis,sum_union dis]
    rw [sum_congr rfl (fun i hi => ite_eq_left hi :
          ∀ i ∈ A, (if i ∈ A then w i else z i) = w i),
        sum_congr rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2 :
          ∀ i ∈ U \ A, (if i ∈ A then w i else z i) = z i)]
    have := card_union_le C D
    change 6 * A.card + 4 * C.card ≤ 5 * M.card + 4 * A.sum w at h
    change 6 * (U \ A).card + 4 * D.card ≤ 5 * N.card + 4 * (U \ A).sum z at k
    omega


omit [DecidableEq V] in
lemma independent (s : A ⊆ U) (ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Link B x y) :
    ∃ w, Fits B U w ∧ (∑ x ∈ U, w x) = A.card * 3 := by
  refine ⟨fun x => if x ∈ A then 3 else 0,?_,?_⟩
  · intro v
    have l : ((U ∩ B v).filter (· ∈ A)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_filter,mem_inter] at hx hy
      exact by_contra fun n => ind x hx.2 y hy.2 n ⟨v,hx.1.2,hy.1.2⟩
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    omega
  · rw [← sum_filter,show U.filter (· ∈ A) = A by ext; simp; grind,sum_const,Nat.nsmul_eq_mul]

omit [DecidableEq V] in
lemma boost (deg : ∀ v, (U ∩ B v).card ≤ 3)
    (a : x ∈ U) (low : ∀ v, x ∈ B v → (U ∩ B v).card ≠ 3) :
    ∃ w, Fits B U w ∧ (∑ i ∈ U, w i) = U.card + 1 := by
  refine ⟨fun i => 1 + if i = x then 1 else 0,?_,?_⟩
  · intro v
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,sum_ite_eq']
    have := deg v
    split
    · rename_i h
      have := low v (mem_inter.mp h).2
      omega
    · omega
  · simp [sum_add_distrib,a]

lemma five (size : U.card = 5) (rich : ∀ x ∈ U, ∃ v, x ∈ B v ∧ (U ∩ B v).card = 3)
    (hard : ¬ ∃ C, Hits B U C ∧ C.card ≤ 2) :
    ∃ w, Fits B U w ∧ (∑ i ∈ U, w i) = 9 := by
  have comp (v : V) (h : (U ∩ B v).card = 3) :
      ∃ x y, x ≠ y ∧ U \ B v = {x,y} := by
    apply card_eq_two.mp
    have := card_sdiff_add_card_inter U (B v)
    omega
  have no (v : V) (x y : E) (e : U \ B v = {x,y}) : ¬ Link B x y := by
    rintro ⟨u,a,b⟩
    apply hard
    refine ⟨{v,u},?_,by have := card_insert_le v {u}; simp at this; omega⟩
    intro z hz
    by_cases f : z ∈ B v
    · exact ⟨v,by simp,f⟩
    have t : z ∈ ({x,y} : Finset E) := e ▸ mem_sdiff.mpr ⟨hz,f⟩
    exact ⟨u,by simp,by simp at t; grind⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨v,_,hv⟩ := rich i hi
  obtain ⟨x,y,xy,h⟩ := comp v hv
  have xu : x ∈ U := (mem_sdiff.mp (show x ∈ U \ B v by rw [h]; simp)).1
  have yu : y ∈ U := (mem_sdiff.mp (show y ∈ U \ B v by rw [h]; simp)).1
  have n := no v x y h
  obtain ⟨a,xa,ha⟩ := rich x xu
  have ya : y ∉ B a := fun y' => n ⟨a,xa,y'⟩
  obtain ⟨z,yz,eq⟩ : ∃ z, y ≠ z ∧ U \ B a = {y,z} := by
    obtain ⟨p,q,pq,hpq⟩ := comp a ha
    have : y = p ∨ y = q := by simpa [hpq] using (show y ∈ U \ B a from mem_sdiff.mpr ⟨yu,ya⟩)
    rcases this with rfl|rfl
    · exact ⟨q,pq,hpq⟩
    · exact ⟨p,pq.symm,hpq.trans (pair_comm ..)⟩
  have zf := mem_sdiff.mp (show z ∈ U \ B a by rw [eq]; simp)
  have zu := zf.1
  have xz : x ≠ z := by grind
  have j := no a y z eq
  obtain ⟨b,yb,hb⟩ := rich y yu
  have xb : x ∉ B b := fun x' => n ⟨b,x',yb⟩
  have zb : z ∉ B b := fun z' => j ⟨b,yb,z'⟩
  have eb : U \ B b = {x,z} := by
    obtain ⟨p,q,pq,hpq⟩ := comp b hb
    have xp : x = p ∨ x = q := by simpa [hpq] using (show x ∈ U \ B b from mem_sdiff.mpr ⟨xu,xb⟩)
    have zp : z = p ∨ z = q := by simpa [hpq] using (show z ∈ U \ B b from mem_sdiff.mpr ⟨zu,zb⟩)
    rw [hpq]; ext; simp; grind
  have l := no b x z eb
  have s : ({x,y,z} : Finset E) ⊆ U := by grind
  obtain ⟨w,f,o⟩ := independent (B := B) s (by
    intro p hp q hq ne link
    have := link.flip
    simp at hp hq
    grind)
  exact ⟨w,f,by simpa [xy,xz,yz] using o⟩


lemma smallDefect (valid : ∀ i ∈ U, ∃ v, i ∈ B v) (deg : ∀ v, (U ∩ B v).card ≤ 3)
    (m : Paired B A) (s : A ⊆ U) (few : U.card ≤ A.card + 1) : Good B U := by
  obtain ⟨C,c,h⟩ := m.cover
  have ones : Fits B U (fun _ => 1) := by simpa [Fits] using deg
  have lb := card_le_card s
  by_cases eq : U.card = A.card
  · have e := eq_of_subset_of_card_le s eq.le
    subst A
    exact ⟨U,C,fun _ => 1,m,Subset.rfl,c,ones,by simp; omega⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (U \ A).card = 1 by
    rw [card_sdiff_of_subset s]; omega)
  have xu := (mem_sdiff.mp (show x ∈ U \ A by simp [hx])).1
  obtain ⟨v,hv⟩ := valid x xu
  have cov : Hits B U (insert v C) := by
    intro i hi
    by_cases ia : i ∈ A
    · obtain ⟨u,hu,iu⟩ := c i ia
      exact ⟨u,mem_insert_of_mem hu,iu⟩
    have : i = x := by simpa [hx] using (show i ∈ U \ A from mem_sdiff.mpr ⟨hi,ia⟩)
    exact ⟨v,mem_insert_self ..,this ▸ hv⟩
  have bound := card_insert_le v C
  by_cases big : 7 ≤ U.card
  · exact ⟨A,insert v C,fun _ => 1,m,s,cov,ones,by simp; omega⟩
  obtain ⟨k,hk⟩ := m.even
  by_cases one : U.card = 1
  · obtain ⟨w,f,o⟩ := independent (B := B) (Subset.refl U) (by
      intro i a j b ne
      exact (ne (card_le_one.mp one.le i a j b)).elim)
    exact ⟨A,insert v C,w,m,s,cov,f,by omega⟩
  by_cases rich : ∀ i ∈ U, ∃ u, i ∈ B u ∧ (U ∩ B u).card = 3
  · by_cases three : U.card = 3
    · obtain ⟨u,_,r⟩ := rich x xu
      have sub := eq_of_subset_of_card_le (inter_subset_left (s₂ := B u) (s₁ := U))
        (by omega)
      refine ⟨A,{u},fun _ => 1,m,s,?_,ones,by simp; omega⟩
      intro i hi
      exact ⟨u,mem_singleton_self _,(mem_inter.mp (show i ∈ U ∩ B u by rw [sub]; exact hi)).2⟩
    by_cases cheap : ∃ D, Hits B U D ∧ D.card ≤ 2
    · obtain ⟨D,d,dd⟩ := cheap
      exact ⟨A,D,fun _ => 1,m,s,d,ones,by simp; omega⟩
    obtain ⟨w,f,o⟩ := five (by omega) rich cheap
    exact ⟨A,insert v C,w,m,s,cov,f,by omega⟩
  · push Not at rich
    obtain ⟨i,hi,r⟩ := rich
    obtain ⟨w,f,o⟩ := boost deg hi r
    exact ⟨A,insert v C,w,m,s,cov,f,by omega⟩


/-- The stronger pair-cover inequality for maximum degree at most three. -/
theorem lowDegree (valid : ∀ i ∈ U, ∃ v, i ∈ B v)
    (deg : ∀ v, (U ∩ B v).card ≤ 3) : Good B U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have recU (S : Finset E) (s : S ⊆ U) (lt : S.card < U.card) : Good B S :=
      ih S ⟨s,fun t => lt.not_ge (card_le_card t)⟩
        (fun i hi => valid i (s hi))
        (fun v => (card_le_card (inter_subset_inter_right s)).trans (deg v))
    obtain ⟨M,m⟩ := bestExists B U
    by_cases free : ∀ z ∈ U, ∃ N, Best B U N ∧ z ∉ N
    · by_cases few : U.card ≤ M.card + 1
      · exact smallDefect valid deg m.1 m.2.1 few
      have many : 1 < (U \ M).card := by
        rw [card_sdiff_of_subset m.2.1]; omega
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
      obtain ⟨xu,nx⟩ := mem_sdiff.mp hx
      obtain ⟨yu,ny⟩ := mem_sdiff.mp hy
      obtain ⟨S,s,p,q,sep⟩ := cut free xu yu ⟨ne,M,m,nx,ny⟩
      have a := card_pos.mpr p
      have b := card_pos.mpr q
      rw [card_sdiff_of_subset s] at b
      exact combine s sep (recU S s (by omega))
        (recU _ sdiff_subset (by rw [card_sdiff_of_subset s]; omega))
    · push Not at free
      obtain ⟨i,hi,essential⟩ := free
      obtain ⟨v,hv⟩ := valid i hi
      have size := card_erase_add_one hi
      obtain ⟨N,C,w,n,s,c,f,h⟩ := recU _ (erase_subset i U) (by omega)
      have ns := s.trans (erase_subset _ _)
      have le := m.2.2 N ns n
      have ne : N.card ≠ M.card := by
        intro e
        have k : Best B U N := ⟨n,ns,fun T t p => e.symm ▸ m.2.2 T t p⟩
        exact notMem_erase _ _ (s (essential N k))
      obtain ⟨r,hr⟩ := m.1.even
      obtain ⟨t,ht⟩ := n.even
      obtain ⟨D,z,d,g,b,o⟩ := extend (v := v) (U := U) (by grind) (erase_subset _ _) c f
      exact ⟨M,D,z,m.1,m.2.1,d,g,by omega⟩

/-- A simultaneous transversal and integer packing certificate, for arbitrary degrees. -/
theorem certificate (valid : ∀ i ∈ U, ∃ v, i ∈ B v) :
    ∃ C w, Hits B U C ∧ Fits B U w ∧ 7*C.card ≤ 2*(U.card + ∑ i ∈ U, w i) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases deg : ∀ v, (U ∩ B v).card ≤ 3
    · obtain ⟨M,C,w,m,s,c,f,h⟩ := lowDegree valid deg
      obtain ⟨D,d,b⟩ := m.cover
      rcases U.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · exact ⟨∅,w,by simp [Hits],f,by simp⟩
      have : Nonempty V := ⟨(valid i hi).choose⟩
      choose! v hv using valid
      let T := D ∪ (U \ M).image v
      have tc : Hits B U T := by
        intro i hi
        by_cases a : i ∈ M
        · obtain ⟨u,hu,iu⟩ := d i a
          exact ⟨u,mem_union_left _ hu,iu⟩
        exact ⟨v i,mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,a⟩)),hv i hi⟩
      have tsize := (card_union_le D ((U \ M).image v)).trans (Nat.add_le_add_left card_image_le _)
      rw [card_sdiff_of_subset s] at tsize
      have := card_le_card s
      by_cases le : C.card ≤ T.card
      · exact ⟨C,w,c,f,by unfold T at *; omega⟩
      · exact ⟨T,w,tc,f,by unfold T at *; omega⟩
    · push Not at deg
      obtain ⟨v,hv⟩ := deg
      have size := card_sdiff_add_card_inter U (B v)
      have lt : U \ B v ⊂ U :=
        ⟨sdiff_subset,fun s => by have := card_le_card s; omega⟩
      obtain ⟨C,w,c,f,h⟩ := ih _ lt (fun i hi => valid i (mem_sdiff.mp hi).1)
      obtain ⟨D,z,d,g,b,o⟩ := extend (v := v) (U := U) (by grind) sdiff_subset c f
      exact ⟨D,z,d,g,by omega⟩



variable (B U) in
noncomputable def tau : ℕ := sInf {j | ∃ C, Hits B U C ∧ C.card = j}

variable (B U) in
noncomputable def nu3 : ℕ := sSup {j | ∃ w, Fits B U w ∧ (∑ i ∈ U, w i) = j}

/-- Sharp capacity-three bound for any finite indexed family of nonempty edges. -/
theorem seven_mul_tau_le (valid : ∀ i ∈ U, ∃ v, i ∈ B v) :
    7 * tau B U ≤ 2 * (U.card + nu3 B U) := by
  obtain ⟨C,w,c,f,h⟩ := certificate valid
  have t : tau B U ≤ C.card := Nat.sInf_le ⟨C,c,rfl⟩
  have n : (∑ i ∈ U, w i) ≤ nu3 B U := by
    refine le_csSup ?_ ⟨w,f,rfl⟩
    refine ⟨U.card * 3,?_⟩
    rintro _ ⟨z,g,rfl⟩
    change (∑ i ∈ U, z i) ≤ U.card * 3
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨v,hv⟩ := valid i hi
    exact (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hi,hv⟩)).trans (g v)
  omega

end Vizing.Rung

