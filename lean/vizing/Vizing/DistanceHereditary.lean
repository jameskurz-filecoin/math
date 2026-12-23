module

public import Vizing.CactusAndKneser3

@[expose] public section

/-! Integral fair reception for distance-hereditary graphs, by a six-state
induction on splits. The target set is arbitrary throughout. -/
open Finset
namespace Vizing.FairCert.DH
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {H : SimpleGraph W} [DecidableRel H.Adj] {X : Finset W}

structure Part (W : Type*) where
  a : Finset W
  p : Finset W
  sub : p ⊆ a
  ne : p.Nonempty

variable {L R M : Part W} {b k : Prop} {n m : ℕ} {i j u v : Prop}

def Hit (D S : Finset W) := (D ∩ S).Nonempty

/-- Cross edges are the complete join of the two ports when b holds.
The right port is retained exactly when k holds. -/
structure Link (H : SimpleGraph W) [DecidableRel H.Adj] (L R M : Part W) (b k : Prop) : Prop where
  apart : Disjoint L.a R.a
  area : M.a = L.a ∪ R.a
  port : ∀ x, x ∈ M.p ↔ x ∈ L.p ∨ k ∧ x ∈ R.p
  cross : ∀ x ∈ L.a, ∀ y ∈ R.a, y ∈ closedNbhd H x ↔ b ∧ x ∈ L.p ∧ y ∈ R.p

lemma Link.flip (t : Link H L R M b True) : Link H R L M b True where
  apart := t.apart.symm
  area := t.area.trans (union_comm ..)
  port x := by rw [t.port]; tauto
  cross x hx y hy := by rw [mem_closedNbhd_comm, t.cross y hy x hx]; tauto

/-- Upper bound. i requires a port center, j requires port coverage. -/
def Can (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (L : Part W)
    (n : ℕ) (i j : Prop) :=
  ∃ D ⊆ L.a, D.card ≤ n ∧ (i → Hit D L.p) ∧
    ∀ x ∈ L.a, x ∈ X → (x ∈ L.p → j) → x ∈ closedNbhdSet H D

lemma Can.weaken (h : Can H X L n i j) (hi : u → i := by tauto)
    (hj : v → j := by tauto) : Can H X L n u v := by
  obtain ⟨D,d,c,r,s⟩ := h
  exact ⟨D,d,c,r ∘ hi,fun x hx hy f => s x hx hy (hj ∘ f)⟩

lemma Can.buy (h : Can H X L n i j) : Can H X L (n+1) True j := by
  obtain ⟨D,d,c,_,s⟩ := h
  obtain ⟨x,hx⟩ := L.ne
  exact ⟨insert x D, insert_subset (L.sub hx) d, (card_insert_le ..).trans (by omega),
    fun _ => ⟨x,mem_inter.mpr ⟨mem_insert_self ..,hx⟩⟩,
    fun y hy h f => nbhd_mono (subset_insert ..) (s y hy h f)⟩

lemma Link.pay {l r : Prop} (t : Link H L R M b k)
    (f : Can H X L n i j) (g : Can H X R m u v)
    (c₁ : l → i ∨ k ∧ u := by tauto)
    (c₂ : r → j ∨ b ∧ u := by tauto)
    (c₃ : (k → r) → v ∨ b ∧ i := by tauto) : Can H X M (n+m) l r := by
  obtain ⟨D,d,h,p,s⟩ := f
  obtain ⟨E,e,h',q,s'⟩ := g
  refine ⟨D ∪ E, by rw [t.area]; exact union_subset_union d e,
    (card_union_le ..).trans (Nat.add_le_add h h'), ?_, ?_⟩
  · intro hl
    rcases c₁ hl with a | ⟨hk,a⟩
    · obtain ⟨x,hx⟩ := p a
      obtain ⟨xD,xP⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨mem_union_left _ xD,(t.port x).mpr (.inl xP)⟩⟩
    · obtain ⟨x,hx⟩ := q a
      obtain ⟨xD,xP⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨mem_union_right _ xD,(t.port x).mpr (.inr ⟨hk,xP⟩)⟩⟩
  intro x hx hX hr
  rw [t.area,mem_union] at hx
  rcases hx with hx|hx
  · by_cases a : x ∈ L.p → j
    · exact nbhd_mono subset_union_left (s x hx hX a)
    push Not at a
    obtain ⟨hb,hu⟩ := (c₂ (hr ((t.port _).mpr (.inl a.1)))).resolve_left a.2
    obtain ⟨y,hy⟩ := q hu
    obtain ⟨yE,yp⟩ := mem_inter.mp hy
    exact mem_closedNbhdSet.mpr ⟨y,mem_union_right _ yE,mem_closedNbhd_comm.mp
      ((t.cross x hx y (e yE)).mpr ⟨hb,a.1,yp⟩)⟩
  · by_cases a : x ∈ R.p → v
    · exact nbhd_mono subset_union_right (s' x hx hX a)
    push Not at a
    obtain ⟨hb,hi⟩ := (c₃ fun hk => hr ((t.port _).mpr (.inr ⟨hk,a.1⟩))).resolve_left a.2
    obtain ⟨y,hy⟩ := p hi
    obtain ⟨yD,yp⟩ := mem_inter.mp hy
    exact mem_closedNbhdSet.mpr ⟨y,mem_union_left _ yD,
      (t.cross y (d yD) x hx).mpr ⟨hb,yp,a.1⟩⟩

/-- C is the observed coverage. Outside help e is allowed only at the port. -/
def Obs (H : SimpleGraph W) [DecidableRel H.Adj] (L : Part W) (D C : Finset W) (e : Prop) :=
  ∀ x ∈ L.a, x ∈ C → x ∈ closedNbhdSet H (D ∩ L.a) ∨ e ∧ x ∈ L.p

variable {D C : Finset W} {e : Prop}
lemma Link.split (t : Link H L R M b k) (h : Obs H M D C e) :
    Obs H L D C (e ∨ b ∧ Hit D R.p) ∧
    Obs H R D C (k ∧ e ∨ b ∧ Hit D L.p) ∧
    (D ∩ M.a).card = (D ∩ L.a).card + (D ∩ R.a).card ∧
    (Hit D M.p ↔ Hit D L.p ∨ k ∧ Hit D R.p) := by
  have sep := disjoint_left.mp t.apart
  rw [Obs,t.area] at h
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx hc
    rcases h x (mem_union_left _ hx) hc with hc|⟨he,hp⟩
    · obtain ⟨y,hy,hyx⟩ := mem_closedNbhdSet.mp hc
      obtain ⟨hd,ha⟩ := mem_inter.mp hy
      rcases mem_union.mp ha with hl|hr
      · exact .inl (mem_closedNbhdSet.mpr ⟨y,mem_inter.mpr ⟨hd,hl⟩,hyx⟩)
      obtain ⟨hb,hx',hy'⟩ := (t.cross x hx y hr).mp (mem_closedNbhd_comm.mp hyx)
      exact .inr ⟨.inr ⟨hb,y,mem_inter.mpr ⟨hd,hy'⟩⟩,hx'⟩
    exact .inr ⟨.inl he, ((t.port _).mp hp).resolve_right fun a => sep hx (R.sub a.2)⟩
  · intro x hx hc
    rcases h x (mem_union_right _ hx) hc with hc|⟨he,hp⟩
    · obtain ⟨y,hy,hyx⟩ := mem_closedNbhdSet.mp hc
      obtain ⟨hd,ha⟩ := mem_inter.mp hy
      rcases mem_union.mp ha with hl|hr
      · obtain ⟨hb,hy',hx'⟩ := (t.cross y hl x hx).mp hyx
        exact .inr ⟨.inr ⟨hb,y,mem_inter.mpr ⟨hd,hy'⟩⟩,hx'⟩
      exact .inl (mem_closedNbhdSet.mpr ⟨y,mem_inter.mpr ⟨hd,hr⟩,hyx⟩)
    obtain ⟨hk,hp'⟩ := ((t.port _).mp hp).resolve_left fun a => sep (L.sub a) hx
    exact .inr ⟨.inl ⟨hk,he⟩,hp'⟩
  · rw [t.area,inter_union_distrib_left,card_union_of_disjoint
      (t.apart.mono inter_subset_right inter_subset_right)]
  · simp only [Hit,Finset.Nonempty,mem_inter,t.port]
    grind


abbrev Rule (W : Type*) := Finset W → Finset W → Prop → Prop → ℕ → ℕ → Prop
def ok (D C Z : Finset W) := Hit D Z ∨ Z ⊆ C
noncomputable def score (D C : Finset W) (F : List (Finset W)) : ℕ := by
  classical
  exact (F.filter fun S => decide (ok D C S)).length

def Has (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W)
    (L : Part W) (n : ℕ) (r : Rule W) :=
  ∃ F : List (Finset W), F.length = n ∧ (∀ S ∈ F, S ⊆ X) ∧
    ∀ D C e, Obs H L D C e → r D C (Hit D L.p) e (score D C F) (D ∩ L.a).card

def plain : Rule W := fun _ _ _ _ s d => s ≤ d
def lock : Rule W := fun _ _ i _ s d => s ≤ d ∧ (s = d → ¬i)
def extra : Rule W := fun _ _ _ e s d => s ≤ d+1 ∧ (¬e → s ≤ d)
def guardR (Z : Finset W) : Rule W := fun D C i e s d =>
  s ≤ d ∧ (s = d → ¬i ∧ ¬Hit D Z ∧ (¬e → ¬ok D C Z))
def flex (Z : Finset W) : Rule W := fun D C i e s d =>
  s ≤ d ∧ (s = d → ¬e → ¬Hit D Z ∧ (i → ¬ok D C Z))
def two (Z Y : Finset W) : Rule W := fun D C i e s d =>
  guardR Z D C i e s d ∧ guardR Y D C i e s d ∧
    (¬e → d = s+1 → i ∨ Hit D Z ∨ Hit D Y → ok D C Z → ¬ok D C Y)

variable {r₁ r₂ r₃ : Rule W} {Z Y U V : Finset W}
lemma Has.imp (f : Has H X L n r₁)
    (h : ∀ D C i e s d, r₁ D C i e s d → r₂ D C i e s d) : Has H X L n r₂ := by
  obtain ⟨F,l,q,w⟩ := f
  exact ⟨F,l,q,fun D C e a => h _ _ _ _ _ _ (w D C e a)⟩

lemma Link.sum (t : Link H L R M b k) (f : Has H X L n r₁) (g : Has H X R m r₂)
    (h : ∀ D C i j e s d u v, r₁ D C i (e ∨ b ∧ j) s d →
      r₂ D C j (k ∧ e ∨ b ∧ i) u v → r₃ D C (i ∨ k ∧ j) e (s+u) (d+v)) :
    Has H X M (n+m) r₃ := by
  obtain ⟨F,l,q,w⟩ := f
  obtain ⟨G,l',q',w'⟩ := g
  refine ⟨F ++ G,by simp [l,l'],fun S a => (List.mem_append.mp a).elim (q S) (q' S),?_⟩
  intro D C e a
  obtain ⟨a₁,a₂,c,p⟩ := t.split a
  rw [c,propext p,show score D C (F ++ G) = score D C F + score D C G by simp [score]]
  exact h _ _ _ _ _ _ _ _ _ (w D C _ a₁) (w' D C _ a₂)

lemma Has.more (f : Has H X L n r₁) (z : Z ⊆ X)
    (h : ∀ D C i e s d, r₁ D C i e s d →
      (ok D C Z → r₂ D C i e (s+1) d) ∧ (¬ok D C Z → r₂ D C i e s d)) :
    Has H X L (n+1) r₂ := by
  classical
  obtain ⟨F,l,q,w⟩ := f
  refine ⟨Z :: F,by simp [l],by simpa only [List.forall_mem_cons] using And.intro z q,?_⟩
  intro D C e a
  have hh := h _ _ _ _ _ _ (w D C e a)
  by_cases hz : ok D C Z
  · simpa [score,hz] using hh.1 hz
  · simpa [score,hz] using hh.2 hz

omit [Fintype W] in
lemma hit_union : Hit D (Z ∪ Y) ↔ Hit D Z ∨ Hit D Y := by
  simp [Hit,inter_union_distrib_left]
omit [Fintype W] in
lemma ok_union : ok D C (Z ∪ Y) ↔ Hit D Z ∨ Hit D Y ∨ Z ⊆ C ∧ Y ⊆ C := by
  simp [ok,hit_union,union_subset_iff,or_assoc]

def N (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (L : Part W) (n : ℕ) :=
  ∃ Z ⊆ X, Has H X L n (guardR Z)
def E (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (L : Part W) (n : ℕ) :=
  ∃ Z ⊆ X, Has H X L n (flex Z)
def T (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (L : Part W) (n : ℕ) :=
  ∃ Z ⊆ X, ∃ Y ⊆ X, Has H X L n (two Z Y)

macro "rates" : tactic => `(tactic| (intros; simp only [two,guardR,flex,plain,extra,lock,
  ok_union,hit_union,ok,union_subset_iff] at *; grind only))

lemma T.one (f : T H X L n) : N H X L n := by
  obtain ⟨z,a,y,_,h⟩ := f
  exact ⟨z,a,h.imp fun _ _ _ _ _ _ r => r.1⟩
lemma N.locked (f : N H X L n) : Has H X L n lock := by
  obtain ⟨z,_,h⟩ := f
  exact h.imp fun _ _ _ _ _ _ r => ⟨r.1,fun a => (r.2 a).1⟩
lemma N.bonus (f : N H X L n) : Has H X L (n+1) extra := by
  obtain ⟨z,a,h⟩ := f
  exact h.more a (by rates)
lemma E.base (f : E H X L n) : Has H X L n plain := by
  obtain ⟨z,_,h⟩ := f
  exact h.imp fun _ _ _ _ _ _ r => r.1
lemma base (f : Has H X L n lock) : Has H X L n plain :=
  f.imp fun _ _ _ _ _ _ r => r.1

lemma Link.basic (t : Link H L R M b k) (f : Has H X L n plain)
    (g : Has H X R m plain) : Has H X M (n+m) plain := t.sum f g (by rates)
lemma Link.save (t : Link H L R M b k) (f : Has H X L n lock)
    (g : Has H X R m plain) (ho : ¬ k) : Has H X M (n+m) lock := t.sum f g (by rates)
lemma Link.locks (t : Link H L R M b k) (f : Has H X L n lock)
    (g : Has H X R m lock) : Has H X M (n+m) lock := t.sum f g (by rates)

lemma Link.leftBonus (t : Link H L R M b k) (f : Has H X L (n+1) extra)
    (g : Has H X R m lock) : Has H X M (n+m+1) extra := by
  rw [Nat.add_right_comm]
  exact t.sum f g (by rates)
lemma Link.freeBonus (t : Link H L R M False True) (f : Has H X L (n+1) extra)
    (g : Has H X R m plain) : Has H X M (n+m+1) extra := by
  rw [Nat.add_right_comm]
  exact t.sum f g (by rates)
lemma Link.rightBonus (t : Link H L R M b False) (f : Has H X L n lock)
    (g : Has H X R (m+1) extra) : Has H X M (n+m+1) plain := by
  rw [Nat.add_assoc]
  exact t.sum f g (by rates)


lemma Link.keepN (t : Link H L R M b k) (f : N H X L n) (g : Has H X R m lock) :
    N H X M (n+m) := by
  obtain ⟨z,a,h⟩ := f
  exact ⟨z,a,t.sum h g (by rates)⟩
lemma Link.keepT (t : Link H L R M b k) (f : T H X L n) (g : Has H X R m lock)
    (c : ¬b ∨ ¬k) : T H X M (n+m) := by
  obtain ⟨z,a,y,d,h⟩ := f
  exact ⟨z,a,y,d,t.sum h g (by rates)⟩
lemma Link.keepE (t : Link H L R M b k) (f : E H X L n) (g : Has H X R m lock) :
    E H X M (n+m) := by
  obtain ⟨z,a,h⟩ := f
  exact ⟨z,a,t.sum h g (by rates)⟩
lemma Link.parallelE (t : Link H L R M False True) (f : E H X L n) (g : E H X R m) :
    E H X M (n+m) := by
  obtain ⟨z,a,h⟩ := f
  obtain ⟨y,d,h'⟩ := g
  exact ⟨z ∪ y,union_subset a d,t.sum h h' (by rates)⟩
lemma Link.parallelN (t : Link H L R M False True) (f : N H X L n) (g : N H X R m) :
    T H X M (n+m) := by
  obtain ⟨z,a,h⟩ := f
  obtain ⟨y,d,h'⟩ := g
  exact ⟨z,a,y,d,t.sum h h' (by rates)⟩
lemma Link.seriesT (t : Link H L R M True True) (f : T H X L n) (g : T H X R m) :
    T H X M (n+m) := by
  obtain ⟨z,a,y,d,h⟩ := f
  obtain ⟨w,c,u,l,h'⟩ := g
  exact ⟨z ∪ w,union_subset a c,y ∪ u,union_subset d l,t.sum h h' (by rates)⟩
lemma Link.hangE (t : Link H L R M True False) (f : N H X L n) (g : E H X R m) :
    N H X M (n+m) := by
  obtain ⟨z,a,h⟩ := f
  obtain ⟨y,d,h'⟩ := g
  exact ⟨z ∪ y,union_subset a d,t.sum h h' (by rates)⟩

lemma Link.add (t : Link H L R M b k) (f : Has H X L n r₁) (g : Has H X R m r₂)
    (z : Z ⊆ X)
    (h : ∀ D C i j e s d u v, r₁ D C i (e ∨ b ∧ j) s d →
      r₂ D C j (k ∧ e ∨ b ∧ i) u v →
      (ok D C Z → r₃ D C (i ∨ k ∧ j) e (s+u+1) (d+v)) ∧
      (¬ok D C Z → r₃ D C (i ∨ k ∧ j) e (s+u) (d+v))) :
    Has H X M (n+m+1) r₃ := by
  apply Has.more (r₁ := fun D C i e s d => (ok D C Z → r₃ D C i e (s+1) d) ∧
      (¬ok D C Z → r₃ D C i e s d)) (t.sum f g h) z
  exact fun _ _ _ _ _ _ a => a

lemma Link.matchE (t : Link H L R M True k) (f : E H X L n) (g : N H X R m) :
    Has H X M (n+m+1) extra := by
  obtain ⟨z,a,h⟩ := f
  obtain ⟨y,d,h'⟩ := g
  exact t.add h h' (union_subset a d) (by rates)

lemma Link.makeE (t : Link H L R M True False) (f : T H X L n) (g : N H X R m) :
    E H X M (n+m+1) := by
  obtain ⟨z,a,y,d,h⟩ := f
  obtain ⟨w,c,h'⟩ := g
  exact ⟨y,d,t.add h h' (union_subset a c) (by rates)⟩

lemma Link.double (t : Link H L R M True False) (f : T H X L n) (g : T H X R m) :
    Has H X M (n+m+1+1) extra := by
  obtain ⟨z,a,y,d,h⟩ := f
  obtain ⟨w,c,u,l,h'⟩ := g
  apply Has.more (r₁ := fun D C i e s d => (ok D C (y ∪ u) → extra D C i e (s+1) d) ∧
      (¬ok D C (y ∪ u) → extra D C i e s d)) _ (union_subset d l) (fun _ _ _ _ _ _ a => a)
  exact t.add h h' (union_subset a c) (by rates)


/-- B can emit and receive coverage together. I can emit, J can cover,
E can do either. N can do both at unit cost. T carries two spare sets. -/
inductive Win (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W)
    (L : Part W) (n : ℕ) : Prop where
  | both : Can H X L n True True → Has H X L n plain → Win H X L n
  | emit : Can H X L n True False → Has H X L n plain →
      Has H X L (n+1) extra → Win H X L n
  | cover : Can H X L n False True → Has H X L n lock → Win H X L n
  | either : Can H X L n True False → Can H X L n False True → E H X L n → Win H X L n
  | single : Can H X L n False False → Can H X L (n+1) True True → N H X L n → Win H X L n
  | pair : Can H X L n False False → T H X L n → Win H X L n

lemma Link.payL {l r : Prop} (t : Link H L R M b k)
    (f : Can H X L (n+1) i j) (g : Can H X R m u v)
    (c₁ : l → i ∨ k ∧ u := by tauto)
    (c₂ : r → j ∨ b ∧ u := by tauto)
    (c₃ : (k → r) → v ∨ b ∧ i := by tauto) : Can H X M (n+m+1) l r := by
  rw [Nat.add_right_comm]
  exact t.pay f g c₁ c₂ c₃

lemma Link.payR {l r : Prop} (t : Link H L R M b k)
    (f : Can H X L n i j) (g : Can H X R (m+1) u v)
    (c₁ : l → i ∨ k ∧ u := by tauto)
    (c₂ : r → j ∨ b ∧ u := by tauto)
    (c₃ : (k → r) → v ∨ b ∧ i := by tauto) : Can H X M (n+m+1) l r := by
  rw [Nat.add_assoc]
  exact t.pay f g c₁ c₂ c₃

set_option maxHeartbeats 1600000 in
lemma Link.stepF (t : Link H L R M False True) (f : Win H X L n) (g : Win H X R m) :
    ∃ o, Win H X M o := by
  cases f with
  | both x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic xf yf) (Nat.add_comm m n ▸ t.flip.freeBonus yp xf)⟩
    | cover y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf))⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x yj) (t.basic xf yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.locked)) (Nat.add_comm m n ▸ t.flip.freeBonus yf.bonus xf)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.one.locked)) (Nat.add_comm m n ▸ t.flip.freeBonus yf.one.bonus xf)⟩
  | emit x xf xp =>
    cases g with
    | both y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf yf) (t.freeBonus xp yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic xf yf) (t.freeBonus xp yf)⟩
    | cover y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf)) (t.freeBonus xp (base yf))⟩
    | either y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf yf.base) (t.freeBonus xp yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.locked)) (t.freeBonus xp (base yf.locked))⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.one.locked)) (t.freeBonus xp (base yf.one.locked))⟩
  | cover x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic (base xf) yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf) yf) (Nat.add_comm m n ▸ t.flip.freeBonus yp (base xf))⟩
    | cover y yf => exact ⟨n+m, .cover (t.pay x y) (t.locks xf yf)⟩
    | either y yj yf => exact ⟨n+m, .either (t.pay x y) (t.pay x yj) (Nat.add_comm m n ▸ t.flip.keepE yf xf)⟩
    | single y yj yf => exact ⟨n+m, .single (t.pay x y) (t.payR x yj) (Nat.add_comm m n ▸ t.flip.keepN yf xf)⟩
    | pair y yf => exact ⟨n+m, .pair (t.pay x y) (Nat.add_comm m n ▸ t.flip.keepT yf xf (by simp))⟩
  | either x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay xj y) (t.basic xf.base yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base yf) (Nat.add_comm m n ▸ t.flip.freeBonus yp xf.base)⟩
    | cover y yf => exact ⟨n+m, .either (t.pay x y) (t.pay xj y) (t.keepE xf yf)⟩
    | either y yj yf => exact ⟨n+m, .either (t.pay x y) (t.pay xj yj) (t.parallelE xf yf)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.locked)) (Nat.add_comm m n ▸ t.flip.freeBonus yf.bonus xf.base)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.one.locked)) (Nat.add_comm m n ▸ t.flip.freeBonus yf.one.bonus xf.base)⟩
  | single x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.locked) yf) (t.freeBonus xf.bonus yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.locked) yf) (t.freeBonus xf.bonus yf)⟩
    | cover y yf => exact ⟨n+m, .single (t.pay x y) (t.payL xj y) (t.keepN xf yf)⟩
    | either y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.locked) yf.base) (t.freeBonus xf.bonus yf.base)⟩
    | single y yj yf => exact ⟨n+m, .pair (t.pay x y) (t.parallelN xf yf)⟩
    | pair y yf => exact ⟨n+m, .pair (t.pay x y) (t.parallelN xf yf.one)⟩
  | pair x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.one.locked) yf) (t.freeBonus xf.one.bonus yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.one.locked) yf) (t.freeBonus xf.one.bonus yf)⟩
    | cover y yf => exact ⟨n+m, .pair (t.pay x y) (t.keepT xf yf (by simp))⟩
    | either y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.one.locked) yf.base) (t.freeBonus xf.one.bonus yf.base)⟩
    | single y yj yf => exact ⟨n+m, .pair (t.pay x y) (t.parallelN xf.one yf)⟩
    | pair y yf => exact ⟨n+m, .pair (t.pay x y) (t.parallelN xf.one yf.one)⟩

set_option maxHeartbeats 1600000 in
lemma Link.stepT (t : Link H L R M True True) (f : Win H X L n) (g : Win H X R m) :
    ∃ o, Win H X M o := by
  cases f with
  | both x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | cover y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf))⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf.base)⟩
    | single y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf.locked))⟩
    | pair y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf.one.locked))⟩
  | emit x xf xp =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | cover y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf)) (t.leftBonus xp yf)⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.locked)) (t.leftBonus xp yf.locked)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.one.locked)) (t.leftBonus xp yf.one.locked)⟩
  | cover x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic (base xf) yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf) yf) (Nat.add_comm m n ▸ t.flip.leftBonus yp xf)⟩
    | cover y yf => exact ⟨n+m, .cover (t.pay x y) (t.locks xf yf)⟩
    | either y yj yf => exact ⟨n+m, .either (t.pay x y) (t.pay x yj) (Nat.add_comm m n ▸ t.flip.keepE yf xf)⟩
    | single y yj yf => exact ⟨n+m, .single (t.pay x y) (t.payR x yj) (Nat.add_comm m n ▸ t.flip.keepN yf xf)⟩
    | pair y yf => exact ⟨n+m, .single (t.pay x y) (t.payL x.buy y) (Nat.add_comm m n ▸ t.flip.keepN yf.one xf)⟩
  | either x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf)⟩
    | cover y yf => exact ⟨n+m, .either (t.pay x y) (t.pay xj y) (t.keepE xf yf)⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.locked)) (t.matchE xf yf)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.one.locked)) (t.matchE xf yf.one)⟩
  | single x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic (base xf.locked) yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.locked) yf) (Nat.add_comm m n ▸ t.flip.leftBonus yp xf.locked)⟩
    | cover y yf => exact ⟨n+m, .single (t.pay x y) (t.payR x y.buy) (t.keepN xf yf)⟩
    | either y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.locked) yf.base) (Nat.add_comm m n ▸ t.flip.matchE yf xf)⟩
    | single y yj yf => exact ⟨n+m, .single (t.pay x y) (t.payR x yj) (t.keepN xf yf.locked)⟩
    | pair y yf => exact ⟨n+m, .single (t.pay x y) (t.payL xj y) (t.keepN xf yf.one.locked)⟩
  | pair x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic (base xf.one.locked) yf)⟩
    | emit y yf yp => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.one.locked) yf) (Nat.add_comm m n ▸ t.flip.leftBonus yp xf.one.locked)⟩
    | cover y yf => exact ⟨n+m, .single (t.pay x y) (t.payR x y.buy) (t.keepN xf.one yf)⟩
    | either y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic (base xf.one.locked) yf.base) (Nat.add_comm m n ▸ t.flip.matchE yf xf.one)⟩
    | single y yj yf => exact ⟨n+m, .single (t.pay x y) (t.payR x yj) (t.keepN xf.one yf.locked)⟩
    | pair y yf => exact ⟨n+m, .pair (t.pay x y) (t.seriesT xf yf)⟩

set_option maxHeartbeats 1600000 in
lemma Link.stepP (t : Link H L R M True False) (f : Win H X L n) (g : Win H X R m) :
    ∃ o, Win H X M o := by
  cases f with
  | both x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | cover y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf))⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf.base)⟩
    | single y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf.locked))⟩
    | pair y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf (base yf.one.locked))⟩
  | emit x xf xp =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf)⟩
    | cover y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf)) (t.leftBonus xp yf)⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.locked)) (t.leftBonus xp yf.locked)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf (base yf.one.locked)) (t.leftBonus xp yf.one.locked)⟩
  | cover x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .cover (t.pay x y) (t.save xf yf id)⟩
    | emit y yf yp => exact ⟨n+m+1, .both (t.payL x.buy y) (t.rightBonus xf yp)⟩
    | cover y yf => exact ⟨n+m, .cover (t.pay x y) (t.save xf (base yf) id)⟩
    | either y yj yf => exact ⟨n+m, .cover (t.pay x yj) (t.save xf yf.base id)⟩
    | single y yj yf => exact ⟨n+m+1, .both (t.payL x.buy y) (t.rightBonus xf yf.bonus)⟩
    | pair y yf => exact ⟨n+m+1, .both (t.payL x.buy y) (t.rightBonus xf yf.one.bonus)⟩
  | either x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf)⟩
    | emit y yf yp => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf)⟩
    | cover y yf => exact ⟨n+m, .either (t.pay x y) (t.pay xj y) (t.keepE xf yf)⟩
    | either y yj yf => exact ⟨n+m, .both (t.pay x y) (t.basic xf.base yf.base)⟩
    | single y yj yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.locked)) (t.matchE xf yf)⟩
    | pair y yf => exact ⟨n+m, .emit (t.pay x y) (t.basic xf.base (base yf.one.locked)) (t.matchE xf yf.one)⟩
  | single x xj xf =>
    cases g with
    | both y yf => exact ⟨n+m, .cover (t.pay x y) (t.save xf.locked yf id)⟩
    | emit y yf yp => exact ⟨n+m+1, .both (t.payL xj y) (t.rightBonus xf.locked yp)⟩
    | cover y yf => exact ⟨n+m, .single (t.pay x y) (t.payL xj y) (t.keepN xf yf)⟩
    | either y yj yf => exact ⟨n+m, .single (t.pay x yj) (t.payL xj y) (t.hangE xf yf)⟩
    | single y yj yf => exact ⟨n+m+1, .both (t.payL xj y) (t.rightBonus xf.locked yf.bonus)⟩
    | pair y yf => exact ⟨n+m+1, .both (t.payL xj y) (t.rightBonus xf.locked yf.one.bonus)⟩
  | pair x xf =>
    cases g with
    | both y yf => exact ⟨n+m, .cover (t.pay x y) (t.save xf.one.locked yf id)⟩
    | emit y yf yp => exact ⟨n+m+1, .both (t.payL x.buy y) (t.rightBonus xf.one.locked yp)⟩
    | cover y yf => exact ⟨n+m, .pair (t.pay x y) (t.keepT xf yf (by simp))⟩
    | either y yj yf => exact ⟨n+m, .single (t.pay x yj) (t.payL x.buy y) (t.hangE xf.one yf)⟩
    | single y yj yf => exact ⟨n+m+1, .either (t.payL x.buy y) (t.payR x yj) (t.makeE xf yf)⟩
    | pair y yf => exact ⟨n+m+1, .emit (t.payL x.buy y) (t.rightBonus xf.one.locked yf.one.bonus) (t.double xf yf)⟩


def atom (x : W) : Part W := ⟨{x},{x},Subset.rfl,singleton_nonempty _⟩

lemma atom_win (x : W) : Win H X (atom x) 0 := by
  have z : Has H X (atom x) 0 lock := by
    refine ⟨[],rfl,by simp,fun D C e _ => ?_⟩
    simp [score,lock,Hit,atom]
    exact fun a => card_eq_zero.mp a.symm
  by_cases hx : x ∈ X
  · refine .single ⟨∅,by simp,by simp,by simp,by simp [atom]⟩
      ⟨{x},by simp [atom],by simp,by simp [Hit,atom],?_⟩
      ⟨{x},by simpa using hx,[],rfl,by simp,?_⟩
    · intro y hy _ _
      exact subset_closedNbhdSet H _ hy
    intro D C e h
    simp only [guardR,score,List.filter_nil,List.length_nil,Nat.zero_le,true_and]
    intro eq
    have hd : D ∩ (atom x).a = ∅ := card_eq_zero.mp eq.symm
    have nh : ¬Hit D {x} := by unfold Hit; change ¬(D ∩ (atom x).a).Nonempty; simp [hd]
    refine ⟨nh,nh,fun he sat => ?_⟩
    have hc := (h x (by simp [atom]) ((sat.resolve_left nh) (mem_singleton_self _))).resolve_right
      (fun a => he a.1)
    rw [hd] at hc
    obtain ⟨_,ha,_⟩ := mem_closedNbhdSet.mp hc
    simp at ha
  · exact .cover ⟨∅,by simp,by simp,by simp,by simp [atom,hx]⟩ z

inductive Built (H : SimpleGraph W) [DecidableRel H.Adj] : Part W → Prop
  | leaf (x) : Built H (atom x)
  | twins {L R M : Part W} {b : Prop} : Built H L → Built H R → Link H L R M b True → Built H M
  | pendant {L R M : Part W} : Built H L → Built H R → Link H L R M True False → Built H M

lemma Built.win (p : Built H L) (X : Finset W) : ∃ n, Win H X L n := by
  induction p with
  | leaf x => exact ⟨0,atom_win x⟩
  | @twins L R M b _ _ t h g =>
    obtain ⟨n,f⟩ := h
    obtain ⟨m,q⟩ := g
    by_cases hb : b
    · rw [eq_true hb] at t
      exact t.stepT f q
    · rw [eq_false hb] at t
      exact t.stepF f q
  | pendant _ _ t h g =>
    obtain ⟨n,f⟩ := h
    obtain ⟨m,q⟩ := g
    exact t.stepP f q

/-- At the root there is no external help. A list with this budget
has no empty or repeated entries, so gives a FairIn family. -/
lemma finish (hX : X ⊆ L.a) (c : Can H X L n i True) (f : Has H X L n r₁)
    (cost : ∀ D C j s d, r₁ D C j False s d → s ≤ d) :
    ∃ F, FairIn H L.a X F ∧ Cov H L.a F.card X := by
  classical
  obtain ⟨F,l,q,w⟩ := f
  obtain ⟨A,hA,hc,_,ha⟩ := c
  have bound (D : Finset W) (hd : D ⊆ L.a) :
      (F.filter fun S => decide (Sat H D S)).length ≤ D.card := by
    have obs : Obs H L D (closedNbhdSet H D) False := by
      intro x _ h
      exact .inl (by rwa [inter_eq_left.mpr hd])
    have eq : (fun S => decide (Sat H D S)) = (fun S => decide (ok D (closedNbhdSet H D) S)) := by
      funext S
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rfl
    rw [eq]
    simpa only [score,inter_eq_left.mpr hd] using cost _ _ _ _ _ (w _ _ _ obs)
  have ne (S) (hs : S ∈ F) : S.Nonempty := by
    by_contra! h
    have a := bound ∅ (empty_subset _)
    have b : S ∈ F.filter fun T => decide (Sat H ∅ T) :=
      List.mem_filter.mpr ⟨hs,decide_eq_true (Or.inr (by simp [h]))⟩
    have a := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)
    rw [a] at b
    simp at b
  have nodup : F.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro S
    by_cases hs : S ∈ F
    · obtain ⟨x,hx⟩ := ne S hs
      have b := bound {x} (singleton_subset_iff.mpr (hX (q S hs hx)))
      have ht : Sat H {x} S := .inl ⟨x,by simp [hx]⟩
      have a := List.count_le_length (l := F.filter fun T => decide (Sat H {x} T)) (a := S)
      rw [List.count_filter (p := fun T => decide (Sat H {x} T)) (a := S) (decide_eq_true ht)] at a
      simpa [ht] using a.trans b
    · simp [List.count_eq_zero_of_not_mem hs]
  refine ⟨F.toFinset,⟨fun S hs => ⟨ne S (List.mem_toFinset.mp hs),
    q S (List.mem_toFinset.mp hs)⟩,fun D hd => ?_⟩, A,hA,?_,fun x hx => ha x (hX hx) hx (by simp)⟩
  · have eq : F.toFinset.filter (Sat H D) = (F.filter fun T => decide (Sat H D T)).toFinset := by
      ext; simp
    rw [eq]
    exact (List.toFinset_card_le _).trans (bound D hd)
  · rwa [List.toFinset_card_of_nodup nodup,l]

lemma Link.top (t : Link H L R M True k) (p : Built H L) (q : Built H R) : Good H M.a := by
  let B : Part W := ⟨M.a,L.p,by rw [t.area]; exact L.sub.trans subset_union_left,L.ne⟩
  have link : Link H L R B True False :=
    ⟨t.apart,t.area,by simp [B],t.cross⟩
  obtain ⟨y,hy⟩ := R.ne
  have buy {X : Finset W} {n i j} (c : Can H X B n i j) : Can H X B (n+1) False True := by
    obtain ⟨D,d,h,_,s⟩ := c
    have ym : y ∈ B.a := by rw [link.area]; exact mem_union_right _ (R.sub hy)
    refine ⟨insert y D,insert_subset ym d,(card_insert_le ..).trans (by omega),by simp,?_⟩
    intro x hx hX _
    by_cases a : x ∈ B.p
    · exact mem_closedNbhdSet.mpr ⟨y,mem_insert_self ..,mem_closedNbhd_comm.mp
        ((t.cross x (L.sub a) y (R.sub hy)).mpr ⟨trivial,a,hy⟩)⟩
    exact nbhd_mono (subset_insert ..) (s x hx hX (by tauto))
  intro X hX
  obtain ⟨_,f⟩ := p.win X
  obtain ⟨_,g⟩ := q.win X
  obtain ⟨n,h⟩ := link.stepP f g
  cases h with
  | both a b => exact finish (L := B) hX a b (by rates)
  | emit a _ b => exact finish (L := B) hX (buy a) b (by rates)
  | cover a b => exact finish (L := B) hX a b (by rates)
  | either _ a b => exact finish (L := B) hX a b.base (by rates)
  | single a _ b => exact finish (L := B) hX (buy a) b.bonus (by rates)
  | pair a b => exact finish (L := B) hX (buy a) b.one.bonus (by rates)

theorem Built.good (p : Built H L) : Good H L.a := by
  induction p with
  | leaf x =>
    exact good_of_two ⟨{x},Subset.rfl,by simp,subset_closedNbhdSet H _⟩
  | pendant l r t _ _ => exact t.top l r
  | @twins L R M b l r t h g =>
    by_cases hb : b
    · rw [eq_true hb] at t
      exact t.top l r
    rw [t.area]
    exact h.disj g fun x hx y hy a => hb
      (((t.cross x hx y hy).mp (mem_closedNbhd_comm.mp a)).1)


/-- A pruning sequence read from bottom to top. In extend, k = True
means twins (either choice of the edge vw), k = False means pendant. -/
inductive Sequence (H : SimpleGraph W) : Finset W → Prop
  | empty : Sequence H ∅
  | start (x : W) : Sequence H {x}
  | disj {A B : Finset W} : Sequence H A → Sequence H B → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, ¬H.Adj x y) → Sequence H (A ∪ B)
  | extend {A : Finset W} {v w : W} (k : Prop) : Sequence H A → v ∈ A → w ∉ A →
      (¬k → H.Adj v w) → (∀ y ∈ A, y ≠ v → (H.Adj w y ↔ k ∧ H.Adj v y)) →
      Sequence H (insert w A)

variable {A B : Finset W} {f : W → Part W}

structure Bags (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W)
    (f : W → Part W) : Prop where
  built : ∀ x ∈ A, Built H (f x)
  apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (f x).a (f y).a
  cross : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ a ∈ (f x).a, ∀ b ∈ (f y).a,
    b ∈ closedNbhd H a ↔ H.Adj x y ∧ a ∈ (f x).p ∧ b ∈ (f y).p

def area (A : Finset W) (f : W → Part W) := A.biUnion fun x => (f x).a

lemma Bags.restrict (h : Bags H A f) (s : B ⊆ A) : Bags H B f :=
  ⟨fun x hx => h.built x (s hx),fun x hx y hy => h.apart x (s hx) y (s hy),
   fun x hx y hy => h.cross x (s hx) y (s hy)⟩

lemma Bags.contract {v w : W} (h : Bags H (insert w A) f) (hv : v ∈ A) (hw : w ∉ A)
    (edge : ¬k → H.Adj v w)
    (ext : ∀ y ∈ A, y ≠ v → (H.Adj w y ↔ k ∧ H.Adj v y)) :
    ∃ g, Bags H A g ∧ area A g = area (insert w A) f := by
  classical
  have vw : v ≠ w := by rintro rfl; contradiction
  have vi := mem_insert_of_mem (b := w) hv
  have wi := mem_insert_self w A
  let U : Part W := ⟨(f v).a ∪ (f w).a,
    (f v).p ∪ (if k then (f w).p else ∅),
    union_subset_union (f v).sub (by split; exact (f w).sub; exact empty_subset _),
    (f v).ne.mono subset_union_left⟩
  have port (x) : x ∈ U.p ↔ x ∈ (f v).p ∨ k ∧ x ∈ (f w).p := by
    by_cases hk : k <;> simp [U,hk]
  have t : Link H (f v) (f w) U (H.Adj v w) k :=
    ⟨h.apart v vi w wi vw,rfl,port,h.cross v vi w wi vw⟩
  have bu : Built H U := by
    by_cases hk : k
    · rw [eq_true hk] at t
      exact .twins (h.built v vi) (h.built w wi) t
    rw [eq_false hk,eq_true (edge hk)] at t
    exact .pendant (h.built v vi) (h.built w wi) t
  let g := Function.update f v U
  have gv : g v = U := Function.update_self ..
  have go {x} (hx : x ≠ v) : g x = f x := Function.update_of_ne hx ..
  have apart (y) (hy : y ∈ A) (yv : y ≠ v) : Disjoint U.a (f y).a := by
    have yi := mem_insert_of_mem (b := w) hy
    exact disjoint_union_left.mpr ⟨h.apart v vi y yi yv.symm,
      h.apart w wi y yi (by rintro rfl; contradiction)⟩
  have cross (y) (hy : y ∈ A) (yv : y ≠ v) (a) (ha : a ∈ U.a) (b) (hb : b ∈ (f y).a) :
      b ∈ closedNbhd H a ↔ H.Adj v y ∧ a ∈ U.p ∧ b ∈ (f y).p := by
    have yi := mem_insert_of_mem (b := w) hy
    rw [port]
    rcases mem_union.mp ha with l|r
    · have hn : a ∉ (f w).p := fun p => disjoint_left.mp t.apart l ((f w).sub p)
      rw [h.cross v vi y yi yv.symm a l b hb]
      tauto
    · have hn : a ∉ (f v).p := fun p => disjoint_left.mp t.apart ((f v).sub p) r
      rw [h.cross w wi y yi (by rintro rfl; contradiction) a r b hb,ext y hy yv]
      tauto
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    by_cases e : x = v
    · rw [e,gv]; exact bu
    rw [go e]; exact h.built _ (mem_insert_of_mem hx)
  · intro x hx y hy xy
    by_cases e : x = v
    · subst x; rw [gv,go xy.symm]; exact apart _ hy xy.symm
    rw [go e]
    by_cases d : y = v
    · rw [d,gv]; exact (apart _ hx e).symm
    rw [go d]; exact h.apart _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy) xy
  · intro x hx y hy xy
    by_cases e : x = v
    · subst x; rw [gv,go xy.symm]; exact cross _ hy xy.symm
    rw [go e]
    by_cases d : y = v
    · rw [d,gv]
      intro a ha b hb
      rw [mem_closedNbhd_comm,cross x hx e b hb a ha,H.adj_comm v x]
      tauto
    rw [go d]; exact h.cross _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy) xy
  · ext x
    simp only [area,mem_biUnion,mem_insert]
    constructor
    · rintro ⟨y,hy,a⟩
      by_cases e : y = v
      · rw [e,gv] at a
        exact (mem_union.mp a).elim (fun p => ⟨v,.inr hv,p⟩) (fun p => ⟨w,.inl rfl,p⟩)
      exact ⟨y,.inr hy,go e ▸ a⟩
    · rintro ⟨y,rfl|hy,a⟩
      · exact ⟨v,hv,by rw [gv]; exact mem_union_right _ a⟩
      by_cases e : y = v
      · subst y; exact ⟨v,hv,by rw [gv]; exact mem_union_left _ a⟩
      exact ⟨y,hy,by rw [go e]; exact a⟩

theorem Sequence.expand (s : Sequence H A) (h : Bags H A f) : Good H (area A f) := by
  induction s generalizing f with
  | empty => exact good_of_two ⟨∅,empty_subset _,by simp,by simp [area]⟩
  | start x => simpa [area] using (h.built x (mem_singleton_self _)).good
  | disj _ _ d sep l r =>
    rw [area,union_biUnion]
    apply (l (h.restrict subset_union_left)).disj (r (h.restrict subset_union_right))
    intro a ha b hb ab
    obtain ⟨x,hx,ax⟩ := mem_biUnion.mp ha
    obtain ⟨y,hy,by'⟩ := mem_biUnion.mp hb
    have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp d hx hy
    exact sep x hx y hy ((h.cross x (mem_union_left _ hx) y (mem_union_right _ hy)
      ne a ax b by').mp (mem_closedNbhd_comm.mp ab)).1
  | extend k _ hv hw edge ext ih =>
    obtain ⟨g,hg,eq⟩ := h.contract hv hw edge ext
    rw [← eq]
    exact ih hg

theorem Sequence.good (s : Sequence H A) : Good H A := by
  have h : Bags H A atom := by
    refine ⟨fun x _ => .leaf x,?_,?_⟩
    · intro x _ y _ ne
      simp [atom,ne]
    · intro x _ y _ ne
      simp [atom,mem_closedNbhd,Ne.symm ne]
  simpa [area,atom] using s.expand h

end Vizing.FairCert.DH

namespace Vizing
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pendant, true-twin, false-twin and disjoint-union characterization. -/
def IsDistanceHereditary (H : SimpleGraph W) : Prop :=
  FairCert.DH.Sequence H univ

theorem IsDistanceHereditary.good {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsDistanceHereditary H) : FairCert.Good H univ :=
  FairCert.DH.Sequence.good h

theorem vizing_distanceHereditary (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (h : IsDistanceHereditary H) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) :=
  FairCert.vizing_of_good G H h.good

#print axioms IsDistanceHereditary.good
#print axioms vizing_distanceHereditary
end Vizing

namespace Vizing.FairCert.DH.Sequence
variable {W : Type*} [DecidableEq W] {H : SimpleGraph W} {A : Finset W} {v w : W}

lemma pendant (h : Sequence H A) (hv : v ∈ A) (hw : w ∉ A)
    (p : ∀ y ∈ A, H.Adj w y ↔ y = v) : Sequence H (insert w A) :=
  .extend False h hv hw (fun _ => ((p v hv).mpr rfl).symm)
    (fun y hy ne => by simp [p y hy,ne])

lemma trueTwin (h : Sequence H A) (hv : v ∈ A) (hw : w ∉ A)
    (p : ∀ y ∈ A, H.Adj w y ↔ y = v ∨ H.Adj v y) : Sequence H (insert w A) :=
  .extend True h hv hw (by simp) (fun y hy ne => by simp [p y hy,ne])

lemma falseTwin (h : Sequence H A) (hv : v ∈ A) (hw : w ∉ A)
    (p : ∀ y ∈ A, H.Adj w y ↔ H.Adj v y) : Sequence H (insert w A) :=
  .extend True h hv hw (by simp) (fun y hy _ => by simp [p y hy])

end Vizing.FairCert.DH.Sequence

namespace Vizing
theorem IsDistanceHereditary.tight {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h : IsDistanceHereditary H) :
    FairCert.Tight H univ (gamma H) := by
  obtain ⟨n,t⟩ := h.good.tight
  rw [t.gamma_eq]
  exact t
#print axioms IsDistanceHereditary.tight
end Vizing

namespace Vizing.FairCert
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] {A : Finset W} {n : ℕ} {v w : W}

/-- Old weighted certificates survive an added center simulated on the old
targets by one old vertex, provided there is a matching upper bound. -/
lemma Tight.add_simulated (h : Tight H A n) (hv : v ∈ A) (hw : w ∉ A)
    (sim : ∀ x ∈ A, x ∈ closedNbhd H w → x ∈ closedNbhd H v)
    (c : Cov H (insert w A) n (insert w A)) : Tight H (insert w A) n := by
  obtain ⟨_,ι,inst,k,S,r,hk,⟨sub,f⟩,tot⟩ := h
  refine ⟨c,ι,inst,k,S,r,hk,⟨fun i => (sub i).trans (subset_insert ..),?_⟩,tot⟩
  intro D hd
  let p := fun x => if x = w then v else x
  have pa : D.image p ⊆ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    unfold p
    split
    · exact hv
    · exact (mem_insert.mp (hd hy)).resolve_left (by assumption)
  have imp (i) : Sat H D (S i) → Sat H (D.image p) (S i) := by
    rintro (⟨x,hx⟩|a)
    · obtain ⟨d,s⟩ := mem_inter.mp hx
      have ne : x ≠ w := by rintro rfl; exact hw (sub i s)
      exact .inl ⟨x,mem_inter.mpr ⟨mem_image.mpr ⟨x,d,by simp [p,ne]⟩,s⟩⟩
    · refine .inr fun x hx => ?_
      obtain ⟨y,hy,z⟩ := mem_closedNbhdSet.mp (a hx)
      refine mem_closedNbhdSet.mpr ⟨p y,mem_image_of_mem p hy,?_⟩
      by_cases e : y = w
      · subst y; simpa [p] using sim x (sub i hx) z
      simpa [p,e] using z
  refine le_trans (sum_le_sum fun i _ => ?_) ((f _ pa).trans (Nat.mul_le_mul_left k card_image_le))
  by_cases a : Sat H D (S i)
  · simp [a,imp i a]
  simp [a]

/-- True twins preserve tightness for every graph. -/
theorem Tight.trueTwin (h : Tight H A n) (hv : v ∈ A) (hw : w ∉ A)
    (tw : ∀ x ∈ A, x ∈ closedNbhd H w ↔ x ∈ closedNbhd H v) :
    Tight H (insert w A) n := by
  apply h.add_simulated hv hw (fun x hx => (tw x hx).mp)
  obtain ⟨D,d,hc,q⟩ := h.1
  refine ⟨D,d.trans (subset_insert ..),hc,insert_subset ?_ q⟩
  obtain ⟨x,hx,a⟩ := mem_closedNbhdSet.mp (q hv)
  exact mem_closedNbhdSet.mpr ⟨x,hx,mem_closedNbhd_comm.mp
    ((tw x (d hx)).mpr (mem_closedNbhd_comm.mp a))⟩

#print axioms Tight.trueTwin
end Vizing.FairCert
