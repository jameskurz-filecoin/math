module
public import TSP.Moonshot

@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph
open Routing

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {M : Finset E}

/-- Name the three incident edges at each cubic vertex. -/
structure Ports (G : Graph V E) (M : Finset E) where
  m : V → E
  l : V → E
  r : V → E
  star : ∀ v, G.starAt v = {m v,l v,r v}
  mem : ∀ v, m v ∈ M
  left : ∀ v, l v ∉ M
  right : ∀ v, r v ∉ M
  diff : ∀ v, l v ≠ r v

namespace Ports
variable (P : Ports G M)

def ends (e : E) (v : V) := P.l v = e ∨ P.r v = e

omit [Fintype V] in
theorem ports (e : E) (v : V) :
    (G.a e = v ∨ G.b e = v) ↔ P.m v = e ∨ P.ends e v := by
  rw [← G.mem_star,P.star]
  simp only [mem_insert,mem_singleton,ends]
  grind

omit [Fintype V] in
theorem matchAt (e : E) (he : e ∈ M) (v : V) :
    (G.a e = v ∨ G.b e = v) ↔ P.m v = e := by
  rw [P.ports]; unfold ends
  have := P.left v
  have := P.right v
  grind

omit [Fintype V] in
theorem otherAt (e : E) (he : e ∉ M) (v : V) :
    (G.a e = v ∨ G.b e = v) ↔ P.ends e v := by
  rw [P.ports]
  have := P.mem v
  grind

omit [Fintype V] in
theorem sum3 (f : E → Bit2) (v : V) :
    G.bd f v = f (P.m v) + (f (P.l v) + f (P.r v)) := by
  have := P.mem v
  have := P.left v
  have := P.right v
  have := P.diff v
  rw [bd,P.star,sum_insert (by simp; grind),sum_insert (by simp; grind),sum_singleton]

/-- A 2-factor cannot have exactly one transition across a cut of its edges. -/
theorem noSingle (S : E → Prop)
    (h : ∀ u v, ¬ (S (P.l u) ↔ S (P.r u)) →
      ¬ (S (P.l v) ↔ S (P.r v)) → u = v) :
    ∀ v, S (P.l v) ↔ S (P.r v) := by
  classical
  let f := fun e => if e ∉ M ∧ S e then (1 : Bit2) else 0
  have zero : ∑ v, G.bd f v = 0 := by
    simp only [bd,starAt,cut,sum_filter]
    rw [sum_comm]
    apply sum_eq_zero
    intro e _
    have eq (v) :
        (if ¬(G.a e ∈ ({v} : Finset V) ↔ G.b e ∈ ({v} : Finset V)) then f e else 0) =
        (if G.a e = v then f e else 0) + (if G.b e = v then f e else 0) := by
      have := G.loopless e
      simp only [mem_singleton]
      split_ifs <;> grind
    simp_rw [eq,sum_add_distrib]
    simp only [sum_ite_eq,mem_univ,ite_true]
    exact (show ∀ x : Bit2, x + x = 0 by decide) _
  have eq (v) : G.bd f v = 0 ↔ (S (P.l v) ↔ S (P.r v)) := by
    rw [P.sum3]
    by_cases hl : S (P.l v) <;> by_cases hr : S (P.r v) <;>
      simp [f,P.mem,P.left,P.right,hl,hr]; decide
  intro v
  by_contra hn
  rw [sum_eq_single v] at zero
  · exact hn ((eq _).mp zero)
  · intro u _ hu; exact (eq _).mpr (by by_contra hh; exact hu (h u v hh hn))
  · simp

def bitAt (f : E → Bit2) (e : E) := decide (f e = 1)

def frame (f : E → Bit2) (t : V → Bool) : Frame E V Unit Empty where
  l := P.l
  r := P.r
  h := P.m
  part _ := ()
  core _ _ := True
  hub w := nomatch w
  left _ := trivial
  right _ := trivial
  diff := P.diff
  x v := detour (bitAt f (P.l v)) (bitAt f (P.r v)) (t v)
  z v := detour (bitAt f (P.r v)) (bitAt f (P.l v)) (t v)
  y v := direct (bitAt f (P.l v)) (bitAt f (P.r v)) (t v)
  s w := nomatch w
  xy _ := (tables _ _ _).2.2.1
  zy _ := (tables _ _ _).2.2.2.1

omit [Fintype V] in
theorem rule {f : E → Bit2} (hf : ∀ v, G.bd f v = 0) (v : V) :
    f (P.m v) = 0 ↔ bitAt f (P.l v) = bitAt f (P.r v) := by
  have hv := hf v
  rw [P.sum3] at hv
  exact (show ∀ x y z : Bit2, x + (y+z) = 0 →
    (x = 0 ↔ decide (y=1) = decide (z=1)) by decide) _ _ _ hv

def Oriented (t : V → Bool) := ∀ e ∈ M, t (G.b e) = !(t (G.a e))

/-- Each zero matching edge has different colours at its ends, and the
direct corners differ too. A live matching edge is rainbow at both ends. -/
def Local (Q : Frame E V Unit Empty) (f : E → Bit2) (e : E) :=
  (f e = 0 ∧ Q.x (G.a e) = Q.z (G.a e) ∧ Q.x (G.b e) = Q.z (G.b e) ∧
    Q.x (G.a e) ≠ Q.x (G.b e) ∧ Q.y (G.a e) ≠ Q.y (G.b e)) ∨
  (f e = 1 ∧ unordered (Q.x (G.a e)) (Q.z (G.a e)) 1 2 ∧
    unordered (Q.x (G.b e)) (Q.z (G.b e)) 1 2)

omit [Fintype V] in
theorem localRule {f : E → Bit2} (hf : ∀ v, G.bd f v = 0)
    {t : V → Bool} (ht : Oriented (G := G) (M := M) t) (e : E) (he : e ∈ M) :
    Local (G := G) (P.frame f t) f e := by
  have ha := P.rule hf (G.a e)
  have hb := P.rule hf (G.b e)
  rw [(P.matchAt e he _).mp (.inl rfl)] at ha
  rw [(P.matchAt e he _).mp (.inr rfl)] at hb
  unfold Local
  dsimp only [frame]
  by_cases h : f e = 0
  · rw [← ha.mp h,← hb.mp h,ht e he]
    exact .inl ⟨h,rfl,rfl,straight _ _ _⟩
  exact .inr ⟨(show ∀ x : Bit2, x ≠ 0 → x = 1 by decide) _ h,
    (tables _ _ _).2.2.2.2 (mt ha.mpr h),(tables _ _ _).2.2.2.2 (mt hb.mpr h)⟩

/-- Spanning flow support and two reserved stubs suffice. -/
theorem route (root : E) (f : E → Bit2) (t : V → Bool)
    (hf : ∀ v, G.bd f v = 0) (ht : Oriented (G := G) (M := M) t)
    (hr : ∀ v, G.a root = v ∨ G.b root = v → f (P.m v) = 0)
    (hc : ∀ U, Proper U → G.cut U ⊆ M → ∃ e ∈ G.cut U, f e = 1) :
    Connected (P.frame f t) root := by
  classical
  intro i S h
  let Q := P.frame f t
  have localM := P.localRule hf ht
  -- Give the missing root an artificial value agreeing with its first end.
  let B := if P.l (G.a root) = root then S (P.r (G.a root)) else S (P.l (G.a root))
  let A := fun e => if e = root then B else S e
  have orig (e) (he : e ≠ root) : A e = S e := ite_eq_right he
  have ok (v) (hl : P.l v ≠ root) (hr' : P.r v ≠ root)
      (hn : P.m v ≠ root ∨ Q.y v ≠ i) : A (P.l v) ↔ A (P.r v) := by
    rw [orig _ hl,orig _ hr']
    by_cases hy : Q.y v = i
    · have hm := hn.resolve_right (not_not.mpr hy)
      exact (h.left v hl hm (hy ▸ Q.xy v)).trans (h.right v hr' hm (hy ▸ Q.zy v)).symm
    exact h.direct v hl hr' hy
  have fixed : ∀ v, A (P.l v) ↔ A (P.r v) := by
    apply P.noSingle
    intro u v hu hv
    by_cases hm : root ∈ M
    · have fail (w) (hw : ¬ (A (P.l w) ↔ A (P.r w))) :
          (G.a root = w ∨ G.b root = w) ∧ Q.y w = i := by
        have hl : P.l w ≠ root := by have := P.left w; grind
        have hr' : P.r w ≠ root := by have := P.right w; grind
        have he : P.m w = root := by by_contra he; exact hw (ok w hl hr' (.inl he))
        exact ⟨(P.matchAt _ hm _).mpr he,by by_contra hn; exact hw (ok w hl hr' (.inr hn))⟩
      have hz := hr (G.a root) (.inl rfl)
      rw [(P.matchAt root hm _).mp (.inl rfl)] at hz
      have ne : Q.y (G.a root) ≠ Q.y (G.b root) := by
        rcases localM root hm with h₀|h₁
        · exact h₀.2.2.2.2
        · rw [hz] at h₁; exact absurd h₁.1 (by decide)
      have := fail u hu
      have := fail v hv
      grind
    have fail (w) (hw : ¬ (A (P.l w) ↔ A (P.r w))) : G.b root = w := by
      have he : P.ends root w := by
        have hne : P.m w ≠ root := by have := P.mem w; grind
        unfold ends
        by_contra! hn
        exact hw (ok w hn.1 hn.2 (.inl hne))
      rcases (P.otherAt root hm w).mpr he with ha|hb
      · subst w
        have := P.diff (G.a root)
        unfold ends at he
        unfold A B at hw
        split_ifs at hw <;> grind
      exact hb
    exact (fail u hu).symm.trans (fail v hv)
  let mark := fun v => A (P.l v)
  have onF (v e) (he : P.ends e v) : A e ↔ mark v := by
    unfold ends at he
    unfold mark
    have := fixed v
    grind
  have attach (v) (hlive : Live Q root i v) : S (P.m v) ↔ mark v := by
    rcases hlive with ⟨hm,⟨hl,hx⟩|⟨hr',hz⟩⟩
    · exact (h.left v hl hm hx).symm.trans (iff_of_eq (orig _ hl).symm)
    exact (h.right v hr' hm hz).symm.trans ((iff_of_eq (orig _ hr').symm).trans (fixed v).symm)
  have rainbow (e) (he : e ∈ M) (hf' : f e = 1) (v)
      (hv : G.a e = v ∨ G.b e = v) : Live Q root i v := by
    have hem := (P.matchAt e he v).mp hv
    have hn : ¬ (G.a root = v ∨ G.b root = v) := by
      intro h'
      have heq := hr v h'
      rw [hem,hf'] at heq
      exact absurd heq (by decide)
    have hno := mt (P.ports root v).mpr hn
    have hx : Q.x v ≠ Q.z v := by
      rcases localM e he with h₀|h₁
      · rw [hf'] at h₀; exact absurd h₀.1 (by decide)
      have hu : unordered (Q.x v) (Q.z v) 1 2 := by
        rcases hv with rfl|rfl
        · exact h₁.2.1
        exact h₁.2.2
      unfold unordered at hu; grind
    unfold ends at hno
    change P.m v ≠ root ∧ ((P.l v ≠ root ∧ Q.x v ≠ i) ∨ (P.r v ≠ root ∧ Q.z v ≠ i))
    grind
  have equal (v w) : mark v ↔ mark w := by
    suffices h' : ∀ a b, mark a → mark b from ⟨h' v w,h' w v⟩
    intro a b ha
    by_contra hb
    let U := univ.filter mark
    have mem (z) : z ∈ U ↔ mark z := by simp [U]
    have proper : Proper U := ⟨⟨a,(mem a).mpr ha⟩,fun h' => hb ((mem b).mp (by simp [h']))⟩
    have sub : G.cut U ⊆ M := by
      intro e he
      by_contra hn
      apply (mem_filter.mp he).2
      rw [mem,mem]
      exact (onF _ e ((P.otherAt e hn _).mp (.inl rfl))).symm.trans
        (onF _ e ((P.otherAt e hn _).mp (.inr rfl)))
    obtain ⟨e,he,heq⟩ := hc U proper sub
    have aux (z) (hz : G.a e = z ∨ G.b e = z) : S e ↔ mark z := by
      have ht' := attach z (rainbow e (sub he) heq z hz)
      rwa [(P.matchAt e (sub he) z).mp hz] at ht'
    apply (mem_filter.mp he).2
    rw [mem,mem]
    exact (aux _ (.inl rfl)).symm.trans (aux _ (.inr rfl))
  have reach (e) (he : e ≠ root) : ∃ v, S e ↔ mark v := by
    by_cases hm : e ∈ M
    · have a := (P.matchAt e hm _).mp (.inl rfl)
      have b := (P.matchAt e hm _).mp (.inr rfl)
      have live : Live Q root i (G.a e) ∨ Live Q root i (G.b e) := by
        rcases localM e hm with h₀|h₁
        · obtain ⟨_,hx,hz,hne,_⟩ := h₀
          change Q.x _ = Q.z _ at hx hz
          change Q.x _ ≠ Q.x _ at hne
          by_cases hu : Q.x (G.a e) = i
          · exact .inr (livePair Q root i _ (show P.m (G.b e) ≠ root by rwa [b]) (by grind) (by grind))
          exact .inl (livePair Q root i _ (show P.m (G.a e) ≠ root by rwa [a]) hu (by grind))
        exact .inl (rainbow e hm h₁.1 _ (.inl rfl))
      rcases live with h'|h'
      · exact ⟨_,by simpa only [a] using attach _ h'⟩
      exact ⟨_,by simpa only [b] using attach _ h'⟩
    rw [← orig _ he]
    exact ⟨_,onF _ e ((P.otherAt e hm _).mp (.inl rfl))⟩
  intro e j he hj
  obtain ⟨v,hv⟩ := reach _ he
  obtain ⟨w,hw⟩ := reach _ hj
  exact hv.trans ((equal v w).trans hw.symm)

def orient (flip : E → Bool) (v : V) :=
  xor (flip (P.m v)) (decide (G.a (P.m v) = v))

omit [Fintype V] in
theorem oriented (flip : E → Bool) : Oriented (G := G) (M := M) (P.orient flip) := by
  intro e he
  unfold orient
  rw [(P.matchAt e he _).mp (.inl rfl),(P.matchAt e he _).mp (.inr rfl)]
  simp [G.loopless e]

/-- On a factor edge, either choice of direction gives the same unordered
pair of stub colours. Thus each line vertex has two stubs of each of two
distinct colors, including the live matching edges by Local. -/
def Factor (Q : Frame E V Unit Empty) (f : E → Bit2) (e : E) :=
  ∀ v, (Q.l v = e → unordered (Q.x v) (Q.y v) 0 (other (bitAt f e))) ∧
       (Q.r v = e → unordered (Q.z v) (Q.y v) 0 (other (bitAt f e)))

omit [Fintype V] in
theorem factor (f : E → Bit2) (t : V → Bool) (e : E) : Factor (P.frame f t) f e := by
  intro v
  constructor
  · rintro rfl; exact (tables _ _ _).1
  · rintro rfl; exact (tables _ _ _).2.1

/-- none is straight. For a crossing, true means the two corners
leading to matching edges are paired with each other. -/
def Request (root : E) (mode : Option Bool) (Q : Frame E V Unit Empty) :=
  match mode with
  | none => root ∈ M ∧ Q.x (G.a root) = Q.z (G.a root) ∧ Q.x (G.b root) = Q.z (G.b root)
  | some k => root ∉ M ∧ Q.x (G.a root) = Q.z (G.a root) ∧
      Q.x (G.b root) = Q.z (G.b root) ∧ (Q.x (G.a root) = Q.x (G.b root) ↔ k = true)

end Ports

open Ports

/-- The graph is simple at the chosen root. -/
def Single (G : Graph V E) (root : E) := ∀ e,
  e ∈ G.starAt (G.a root) → e ∈ G.starAt (G.b root) → e = root

theorem Cubic.allPairings (C : G.Cubic) (I : G.Edmonds) (K : G.Packing)
    (root : E) (simple : G.Single root) (mode : Option Bool) :
    ∃ (M : Finset E) (P : Ports G M) (f : E → Bit2) (t : V → Bool),
      G.Good M ∧ (∀ e ∈ M, Local (G := G) (P.frame f t) f e) ∧
      (∀ e ∉ M, Factor (P.frame f t) f e) ∧
      Request (G := G) (M := M) root mode (P.frame f t) ∧
      Connected (P.frame f t) root := by
  obtain ⟨M,hm,hroot⟩ : ∃ M, G.Good M ∧ (root ∈ M ↔ mode = none) := by
    obtain ⟨⟨A,ha,ha'⟩,⟨B,hb,hb'⟩⟩ := C.rootChoice I root
    cases mode with
    | none => exact ⟨A,ha,by simp [ha']⟩
    | some k => exact ⟨B,hb,by simp [hb']⟩
  choose m l r _ _ diff star mem left right using C.triple hm
  let P : Ports G M := ⟨m,l,r,star,mem,left,right,diff⟩
  let a := G.a root
  let b := G.b root
  let R : Finset E := {P.m a,P.m b}
  have sub : R ⊆ M := by simp [R,insert_subset_iff,P.mem]
  have small : R.card ≤ 2 := by
    have := card_insert_le (P.m a) ({P.m b} : Finset E)
    simpa [R] using this
  obtain ⟨f,hf,hR,hc⟩ := C.reserved K hm R sub small
  have hz (v) (hv : G.a root = v ∨ G.b root = v) : f (P.m v) = 0 := by
    apply hR
    rcases hv with rfl|rfl <;> simp [R,a,b]
  let flip := fun e => if e = P.m b then
    xor (decide (G.a (P.m a) = a)) (xor (decide (G.a (P.m b) = b)) (!(mode.getD true)))
    else false
  let t := P.orient flip
  have ht : Oriented (G := G) (M := M) t := P.oriented flip
  refine ⟨M,P,f,t,hm,P.localRule hf ht,fun e _ => P.factor f t e,?_,
    P.route root f t hf ht hz hc⟩
  have ha := (P.rule hf a).mp (hz a (.inl rfl))
  have hb := (P.rule hf b).mp (hz b (.inr rfl))
  have pa : (P.frame f t).x a = (P.frame f t).z a := by simp [frame,ha]
  have pb : (P.frame f t).x b = (P.frame f t).z b := by simp [frame,hb]
  cases hmode : mode with
  | none => exact ⟨hroot.mpr hmode,pa,pb⟩
  | some k =>
    have hn : root ∉ M := fun he => by have := hroot.mp he; grind
    have hne : P.m a ≠ P.m b := by
      intro he
      have heq := simple (P.m a) (by rw [P.star]; simp [a]) (by rw [he,P.star]; simp [b])
      exact hn (heq ▸ P.mem a)
    have eq : bitAt f (P.r a) = bitAt f (P.r b) := by
      have h1 : P.ends root a := (P.otherAt _ hn a).mp (.inl rfl)
      have h2 : P.ends root b := (P.otherAt _ hn b).mp (.inr rfl)
      unfold Ports.ends at h1 h2
      grind
    refine ⟨hn,pa,pb,?_⟩
    change (P.frame f t).x a = (P.frame f t).x b ↔ k = true
    dsimp only [frame]
    rw [ha,hb,eq,(crossing _ _ _).1]
    dsimp only [t,orient,flip]
    simp only [hne,ite_false,ite_true,hmode,Option.getD_some]
    cases k <;> cases decide (G.a (P.m a) = a) <;>
      cases decide (G.a (P.m b) = b) <;> decide

end TSP.Graph
