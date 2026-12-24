module
public import TSP.FaceOrder
public import TSP.CubicSevenSixths

@[expose] public section
noncomputable section
open Finset
namespace TSP.Planar
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Graph V E}

def binary (p : E → Bool) (e : E) : ℕ := if p e then 1 else 0

/-- U1. No full-support or quarticity assumption. -/
theorem xorThirds (a b : E → Bool)
    (ha : G.Tour (binary a)) (hb : G.Tour (binary b))
    (hab : G.Tour (binary fun e => xor (a e) (b e))) :
    Nonempty (CPC G (1/3)) := by
  let p : Law Unit := ⟨{()},fun _ => 1,fun _ => by norm_num,by simp⟩
  let Y : Fin 3 → E → ℕ := ![binary a, binary b, binary fun e => xor (a e) (b e)]
  refine ⟨⟨3,by decide,fun _ => Unit,fun _ => p,fun i _ => Y i,?_,?_,?_⟩⟩
  · intro i _; fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · intro i _ e; fin_cases i <;> simp [Y,binary] <;> split <;> decide
  intro e
  simp only [Law.const,Fin.sum_univ_three]
  cases h : a e <;> cases k : b e <;> norm_num [Y,binary,h,k]

theorem xorBound (a b : E → Bool)
    (ha : G.Tour (binary a)) (hb : G.Tour (binary b))
    (hab : G.Tour (binary fun e => xor (a e) (b e)))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost w (fun e => ↑(H e)) ≤ 4/3 * cost w half := by
  obtain ⟨p⟩ := xorThirds a b ha hb hab
  convert p.bound w hw using 1; norm_num

/- Pair-specific orders may peel either shore. Each active incidence
must lose one endpoint before it could belong to a minimum-degree-two core. -/
variable {A B : Type} {D : Medial G A B}
theorem pairPeel (c : A → Fin 4) (d : B → Fin 4)
    (rank : Fin 3 → Bool → A → B → ℕ)
    (h : ∀ i t a b a' b', D.inc a b → D.inc a' b → D.inc a b' →
      a' ≠ a → b' ≠ b → MixedFaces.side i (c a) = t → MixedFaces.side i (d b) = t →
      MixedFaces.side i (c a') = t → MixedFaces.side i (d b') = t →
      rank i t a' b < rank i t a b ∨ rank i t a b' < rank i t a b) :
    Tetra D c d := by
  intro i t S hs hd a b hab
  let Q := fun n => ∃ x y, S x y ∧ rank i t x y = n
  have ex : ∃ n, Q n := ⟨_,a,b,hab,rfl⟩
  classical
  obtain ⟨x,y,hxy,he⟩ := Nat.find_spec ex
  obtain ⟨⟨u,hu,huy⟩,⟨v,hv,hxv⟩⟩ := hd x y hxy
  obtain ⟨h1,h2,h3⟩ := hs x y hxy
  obtain ⟨h4,h5,_⟩ := hs u y huy
  obtain ⟨h6,_,h7⟩ := hs x v hxv
  rcases h i t x y u v h1 h4 h6 hu hv h2 h3 h5 h7 with hl|hl
  · exact (Nat.find_min' ex ⟨u,y,huy,rfl⟩).not_gt (he ▸ hl)
  · exact (Nat.find_min' ex ⟨x,v,hxv,rfl⟩).not_gt (he ▸ hl)

end TSP.Planar

namespace TSP.Routing

/- E indexes line vertices, V the cubic vertices on the chosen circuits,
K the circuits and W the remaining independent cubic vertices.
At v the three line edges lr, lh, rh have colors y, x, z. -/
abbrev Color := Fin 3
structure Frame (E V K W : Type) where
  l : V → E
  r : V → E
  h : V → E
  part : V → K
  core : E → K → Prop
  hub : W → E → Prop
  left : ∀ v, core (l v) (part v)
  right : ∀ v, core (r v) (part v)
  diff : ∀ v, l v ≠ r v
  x : V → Color
  y : V → Color
  z : V → Color
  s : W → Color
  xy : ∀ v, x v ≠ y v
  zy : ∀ v, z v ≠ y v

variable {E V K W : Type} (P : Frame E V K W)
def Along (root : E) (i : Color) (S : E → Prop) (a b : E) (j : Color) :=
  a ≠ root → b ≠ root → j ≠ i → (S a ↔ S b)

/-- S is a union of components in one retained column after deleting root. -/
structure Closed (root : E) (i : Color) (S : E → Prop) : Prop where
  direct : ∀ v, Along root i S (P.l v) (P.r v) (P.y v)
  left : ∀ v, Along root i S (P.l v) (P.h v) (P.x v)
  right : ∀ v, Along root i S (P.r v) (P.h v) (P.z v)
  hub : ∀ w a b, P.hub w a → P.hub w b → Along root i S a b (P.s w)

def Connected (root : E) := ∀ i S, Closed P root i S →
  ∀ a b, a ≠ root → b ≠ root → (S a ↔ S b)

/-- The only cycle input. A circuit stays in one piece after the deletion
of a vertex OR one transition. The second alternative applies when h=root. -/
def Paths (root : E) := ∀ (i : Color) (S : E → Prop),
  (∀ v, P.l v ≠ root → P.r v ≠ root → (P.h v ≠ root ∨ P.y v ≠ i) →
    (S (P.l v) ↔ S (P.r v))) →
  ∃ mark : K → Prop, ∀ e k, P.core e k → e ≠ root → (S e ↔ mark k)

def Live (root : E) (i : Color) (v : V) :=
  P.h v ≠ root ∧ ((P.l v ≠ root ∧ P.x v ≠ i) ∨ (P.r v ≠ root ∧ P.z v ≠ i))

/-- Edges of a tree in the circuit quotient for column i. -/
def Spans (root : E) := ∀ i (mark : K → Prop),
  (∀ v u, P.h v = P.h u → Live P root i v → Live P root i u →
    (mark (P.part v) ↔ mark (P.part u))) → ∀ k k', mark k ↔ mark k'

def Attached (root : E) := ∀ i e, e ≠ root →
  (∃ k, P.core e k) ∨ (∃ v, P.h v = e ∧ Live P root i v) ∨
  ∃ w v, P.hub w e ∧ P.hub w (P.h v) ∧ P.s w ≠ i ∧ Live P root i v

theorem lift (root : E) (hp : Paths P root) (hs : Spans P root)
    (ha : Attached P root) : Connected P root := by
  intro i S h
  obtain ⟨mark,hm⟩ := hp i S (by
    intro v hl hr hok
    by_cases he : P.y v = i
    · have hh := hok.resolve_right (not_not.mpr he)
      exact (h.left v hl hh (he ▸ P.xy v)).trans (h.right v hr hh (he ▸ P.zy v)).symm
    exact h.direct v hl hr he)
  have aux (v) (hv : Live P root i v) : S (P.h v) ↔ mark (P.part v) := by
    rcases hv with ⟨hh,⟨hl,hx⟩|⟨hr,hz⟩⟩
    · exact (h.left v hl hh hx).symm.trans (hm _ _ (P.left v) hl)
    · exact (h.right v hr hh hz).symm.trans (hm _ _ (P.right v) hr)
  have eq := hs i mark (by
    intro v u e hv hu
    exact (aux v hv).symm.trans (e.symm ▸ aux u hu : S (P.h v) ↔ mark (P.part u)))
  have all (a) (h₁ : a ≠ root) : ∃ k, S a ↔ mark k := by
    rcases ha i a h₁ with ⟨k,hk⟩|⟨v,rfl,hv⟩|⟨w,v,hw,hw',hi,hv⟩
    · exact ⟨k,hm a k hk h₁⟩
    · exact ⟨_,aux v hv⟩
    · exact ⟨_,(h.hub w _ _ hw hw' h₁ hv.1 hi).trans (aux v hv)⟩
  intro a b ha' hb'
  obtain ⟨k,hk⟩ := all a ha'
  obtain ⟨j,hj⟩ := all b hb'
  exact hk.trans ((eq k j).trans hj.symm)

theorem livePair (root : E) (i : Color) (v : V) (he : P.h v ≠ root)
    (hx : P.x v ≠ i) (hz : P.z v ≠ i) : Live P root i v := by
  have := P.diff v
  unfold Live
  grind

/-- Dominating circuit. The two different visible spoke colours at each
hub must still be available off the root. -/
theorem dominating (root : E) [Subsingleton K] (hp : Paths P root)
    (pairs : ∀ v, P.x v = P.z v)
    (outs : ∀ e, (∃ k, P.core e k) ∨ ∃ v, P.h v = e ∧
      ((∃ u, P.h u = e ∧ P.x u ≠ P.x v) ∨ ∃ w, P.hub w e ∧ P.s w ≠ P.x v))
    (spokes : ∀ w, ∃ u v, P.hub w (P.h u) ∧ P.hub w (P.h v) ∧
      P.h u ≠ root ∧ P.h v ≠ root ∧ P.x u ≠ P.x v) :
    Connected P root := by
  refine lift P root hp (fun _ _ _ k j => by rw [Subsingleton.elim k j]) ?_
  intro i e he
  rcases outs e with hk|⟨v,hv,ht⟩
  · exact .inl hk
  right
  by_cases h : P.x v = i
  · rcases ht with ⟨u,hu,hx⟩|⟨w,hw,hs⟩
    · exact .inl ⟨u,hu,livePair P root i u (hu ▸ he) (h ▸ hx) (by rw [← pairs,h.symm]; exact hx)⟩
    obtain ⟨a,b,ha,hb,ha',hb',hne⟩ := spokes w
    right
    by_cases h' : P.x a = i
    · exact ⟨w,b,hw,hb,h ▸ hs,livePair P root i b hb' (by grind) (by rw [← pairs]; grind)⟩
    exact ⟨w,a,hw,ha,h ▸ hs,livePair P root i a ha' h' (by rwa [← pairs])⟩
  exact .inl ⟨v,hv,livePair P root i v (hv ▸ he) h (by rwa [← pairs])⟩

/-- The quotient may use rainbow connectors in all three trees.
For a pair connector, both end colours must survive in that tree. -/
theorem factorTrees (root : E) (hp : Paths P root)
    (outs : ∀ e, (∃ k, P.core e k) ∨ ∃ u v, P.h u = e ∧ P.h v = e ∧
      (P.x u ≠ P.x v ∧ P.z u = P.x u ∧ P.z v = P.x v ∨
       P.x u ≠ P.z u ∧ P.l u ≠ root ∧ P.r u ≠ root))
    (tree : Color → V → V → Prop)
    (spanning : ∀ i (mark : K → Prop),
      (∀ u v, tree i u v → (mark (P.part u) ↔ mark (P.part v))) →
      ∀ k j, mark k ↔ mark j)
    (ends : ∀ i u v, tree i u v → P.h u = P.h v ∧ P.h u ≠ root ∧
      ∀ a, a = u ∨ a = v → P.l a ≠ root ∧ P.r a ≠ root ∧ (P.x a ≠ i ∨ P.z a ≠ i)) :
    Connected P root := by
  refine lift P root hp ?_ ?_
  · intro i mark h
    apply spanning i
    intro u v huv
    obtain ⟨he,hr,hs⟩ := ends i u v huv
    apply h u v he
    · have := hs u (.inl rfl); unfold Live; tauto
    · have := hs v (.inr rfl); unfold Live; rw [← he]; tauto
  intro i e he
  rcases outs e with hk|⟨u,v,hu,hv,⟨hne,hz,hz'⟩|⟨hne,hl,hr⟩⟩
  · exact .inl hk
  · by_cases h : P.x u = i
    · exact .inr (.inl ⟨v,hv,livePair P root i v (hv ▸ he) (by grind) (by grind)⟩)
    exact .inr (.inl ⟨u,hu,livePair P root i u (hu ▸ he) h (by grind)⟩)
  · exact .inr (.inl ⟨u,hu,by unfold Live; grind⟩)

end TSP.Routing

namespace TSP.Graph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E}

/-- Nash-Williams–Tutte, two trees in the quotient by E−M, allowing
the deletion of R. We only need the sufficient partition inequality
charging every deleted edge twice, even when internal. -/
def Packing (G : Graph V E) : Prop := ∀ M R : Finset E, R ⊆ M →
    (∀ P : Finset (Finset V), 2 ≤ P.card → (∀ v, ∃! S ∈ P, v ∈ S) →
      (∀ S ∈ P, S.Nonempty ∧ G.cut S ⊆ M) →
      4*(P.card-1) + 2*R.card ≤ ∑ S ∈ P, (G.cut S).card) →
    ∃ T : Finset E, Disjoint T R ∧ G.Removable M (T ∪ R) ∧
      ∀ S, Proper S → G.cut S ⊆ M → (G.cut S ∩ T).Nonempty

abbrev Bit2 := ZMod 2
def bd (G : Graph V E) (f : E → Bit2) (v : V) := ∑ e ∈ G.starAt v, f e
def atom {A : Type} [DecidableEq A] (x y : A) : Bit2 := if y = x then 1 else 0

omit [Fintype V] in
theorem bd_atom (e : E) (v : V) :
    G.bd (atom e) v = atom (G.a e) v + atom (G.b e) v := by
  have := G.loopless e
  simp [bd,atom,G.mem_star]
  split_ifs <;> grind

omit [Fintype V] [DecidableEq E] in
theorem bd_add (f g : E → Bit2) (v : V) :
    G.bd (fun e => f e + g e) v = G.bd f v + G.bd g v := by
  simp [bd,sum_add_distrib]

theorem prescribed (D : Finset E)
    (hc : ∀ S, Proper S → ∃ e ∈ G.cut S, e ∉ D)
    (T : Finset E) :
    ∃ f : E → Bit2, (∀ v, G.bd f v = 0) ∧ ∀ e ∈ D, f e = if e ∈ T then 1 else 0 := by
  have two : ∀ x : Bit2, x+x = 0 := by decide
  have path (a b : V) : ∃ f : E → Bit2, (∀ e ∈ D, f e = 0) ∧
      ∀ v, G.bd f v = atom a v + atom b v := by
    classical
    let P := fun b : V => ∃ f : E → Bit2, (∀ e ∈ D, f e = 0) ∧
      ∀ v, G.bd f v = atom a v + atom b v
    have start : P a := ⟨fun _ => 0,by simp,by intro v; simp [bd,two]⟩
    have step (x y : V) (e : E) (he : e ∉ D)
        (h : (G.a e = x ∧ G.b e = y) ∨ (G.b e = x ∧ G.a e = y)) (hx : P x) :
        P y := by
      obtain ⟨f,hf,hg⟩ := hx
      refine ⟨fun j => f j + atom e j,?_,?_⟩
      · intro j hj
        have hn : j ≠ e := by grind
        simp [hf _ hj,atom,hn]
      intro v
      rw [bd_add,bd_atom,hg]
      have hh : atom (G.a e) v + atom (G.b e) v = atom x v + atom y v := by
        rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,add_comm]
      rw [hh,← add_assoc,add_assoc (atom a v),two,add_zero]
    change P b
    by_contra hn
    let S := univ.filter P
    have mem (v) : v ∈ S ↔ P v := by simp [S]
    have proper : Proper S := ⟨⟨a,(mem a).mpr start⟩,fun h =>
      hn ((mem b).mp (by simp [h]))⟩
    obtain ⟨e,he,hd⟩ := hc S proper
    apply (mem_filter.mp he).2
    rw [mem,mem]
    exact ⟨step _ _ e hd (.inl ⟨rfl,rfl⟩),step _ _ e hd (.inr ⟨rfl,rfl⟩)⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [bd],by simp⟩
  | @insert e T hn ih =>
    obtain ⟨f,hf,hg⟩ := ih
    obtain ⟨g,hg',hp⟩ := path (G.a e) (G.b e)
    refine ⟨fun j => f j + (g j + atom e j),?_,?_⟩
    · intro v; rw [bd_add,bd_add,bd_atom,hf,hp,two,zero_add]
    intro j hj
    dsimp only
    rw [hg j hj,hg' j hj]
    by_cases h : j = e
    · subst j; simp [atom,hn]
    simp [atom,h]

/-- A binary flow whose union with the 2-factor is connected,
with up to two arbitrary matching edges forced to zero. -/
theorem Cubic.reserved (C : G.Cubic) (pack : G.Packing)
    {M : Finset E} (hm : G.Good M) (R : Finset E) (hr : R ⊆ M) (hs : R.card ≤ 2) :
    ∃ f : E → Bit2, (∀ v, G.bd f v = 0) ∧ (∀ e ∈ R, f e = 0) ∧
      ∀ S, Proper S → G.cut S ⊆ M → ∃ e ∈ G.cut S, f e = 1 := by
  obtain ⟨T,hd,ht,hc⟩ := pack M R hr (by
    intro P hP part sides
    have aux (S) (h : S ∈ P) : 4 ≤ (G.cut S).card := by
      apply C.fourCut hm S ⟨(sides S h).1,?_⟩ (sides S h).2
      intro he
      obtain ⟨U,hu,hne⟩ := exists_mem_ne (s := P) (a := S) (by omega)
      obtain ⟨v,hv⟩ := (sides U hu).1
      exact hne ((part v).unique ⟨hu,hv⟩ ⟨h,by simp [he]⟩)
    have := sum_le_sum aux
    simp at this
    omega)
  obtain ⟨f,hf,hg⟩ := prescribed (T ∪ R) ht.2 T
  refine ⟨f,hf,?_,?_⟩
  · intro e he
    rw [hg e (mem_union_right _ he),ite_eq_right (disjoint_right.mp hd he)]
  intro S h h'
  obtain ⟨e,he⟩ := hc S h h'
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  exact ⟨e,ha,(hg e (mem_union_left _ hb)).trans (ite_eq_left hb)⟩

theorem Cubic.rootChoice (C : G.Cubic) (I : G.Edmonds) (r : E) :
    (∃ M, G.Good M ∧ r ∈ M) ∧ (∃ M, G.Good M ∧ r ∉ M) := by
  obtain ⟨p,hp⟩ := C.matchingLaw I
  constructor
  · by_contra! hn
    have hz (M : {M // G.Good M}) : bit M.val r = 0 := ite_eq_right (hn M M.property)
    have hh := hp r
    simp only [hz,Law.const] at hh
    norm_num at hh
  by_contra! hn
  have ho (M : {M // G.Good M}) : bit M.val r = 1 := ite_eq_left (hn M M.property)
  have hh := hp r
  simp only [ho,Law.const] at hh
  norm_num at hh

end TSP.Graph

namespace TSP.Routing
/- The first bit is 1 on the 2-factor. The second bits on the two
successive edges are a,b. The matching bit is their sum mod two.
At a zero matching edge t is true at exactly one endpoint. -/
def other (a : Bool) : Color := if a then 1 else 2
def detour (a b t : Bool) : Color := if a != b || !t then other a else 0
def direct (a b t : Bool) : Color := if a == b && t then other a else 0

def unordered (a b x y : Color) := (a = x ∧ b = y) ∨ (a = y ∧ b = x)
instance (a b x y : Color) : Decidable (unordered a b x y) := by
  unfold unordered; infer_instance

theorem tables : ∀ a b t : Bool,
    unordered (detour a b t) (direct a b t) 0 (other a) ∧
    unordered (detour b a t) (direct a b t) 0 (other b) ∧
    detour a b t ≠ direct a b t ∧ detour b a t ≠ direct a b t ∧
    (a ≠ b → unordered (detour a b t) (detour b a t) 1 2) := by decide

theorem straight : ∀ a b t,
    detour a a t ≠ detour b b (!t) ∧ direct a a t ≠ direct b b (!t) := by decide

theorem crossing : ∀ a t u,
    (detour a a t = detour a a u ↔ t = u) ∧
    (detour a a t = direct a a u ↔ t ≠ u) := by decide

theorem treeLabels : ∀ i m n : Color, (m = n → m = i) →
    ∃ a b : Color, a ≠ m ∧ b ≠ n ∧ a ≠ b ∧ a ≠ i ∧ b ≠ i := by decide

end TSP.Routing

namespace TSP.Planar
open MixedFaces
variable {A B V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {G : Graph V E} {D : Medial G A B}

/-- A marked corner on each residual face. In any two-colour
restriction a surviving transition must start at the mark and move
up its pair-specific topological order. Distinct faces use distinct marks. -/
structure Pivot (D : Medial G A B) (c : A → Fin 4) (d : B → Fin 4) where
  core : B → Prop
  peel : B → ℕ
  front : ∀ f g, core f → ¬core g → peel g < peel f
  early : ∀ i a b f u v, ¬core f → a ≠ b → f ≠ u → f ≠ v →
    D.inc a f → D.inc b f → D.inc a u → D.inc b v →
    peel f ≤ peel u → peel f ≤ peel v →
    side i (c a) = side i (d f) → side i (c b) ≠ side i (d f)
  mark : A → B → Prop
  unique : ∀ a f g, mark a f → mark a g → f = g
  rank : Fin 3 → A → ℕ
  step : ∀ i a b f, core f → a ≠ b → D.inc a f → D.inc b f →
    side i (c a) = side i (d f) → side i (c b) = side i (d f) →
    (mark a f ∧ rank i a < rank i b) ∨ (mark b f ∧ rank i b < rank i a)

variable {c : A → Fin 4} {d : B → Fin 4}
theorem Pivot.tetra (P : Pivot D c d) : Tetra D c d := by
  intro i t S hs hd a b hab
  classical
  have minimum (f : A → B → ℕ) : ∃ x y, S x y ∧ ∀ u v, S u v → f x y ≤ f u v := by
    let Q := fun n => ∃ x y, S x y ∧ f x y = n
    have ex : ∃ n, Q n := ⟨_,a,b,hab,rfl⟩
    obtain ⟨x,y,hxy,he⟩ := Nat.find_spec ex
    exact ⟨x,y,hxy,fun u v huv => he.symm ▸ Nat.find_min' ex ⟨u,v,huv,rfl⟩⟩
  have same (x y) (h : S x y) : side i (c x) = side i (d y) :=
    (hs x y h).2.1.trans (hs x y h).2.2.symm
  obtain ⟨x,y,hxy,hmin⟩ := minimum (fun _ f => P.peel f)
  have hy : P.core y := by
    by_contra hn
    obtain ⟨⟨z,hz,hzy⟩,⟨u,hu,hxu⟩⟩ := hd x y hxy
    obtain ⟨v,hv,hzv⟩ := (hd z y hzy).2
    exact P.early i x z y u v hn hz.symm hu.symm hv.symm (hs _ _ hxy).1
      (hs _ _ hzy).1 (hs _ _ hxu).1 (hs _ _ hzv).1 (hmin _ _ hxu) (hmin _ _ hzv)
      (same _ _ hxy) (same _ _ hzy)
  obtain ⟨w,f,hwf,hw⟩ := minimum (fun z _ => P.rank i z)
  have marked (g) (h : S w g) : P.mark w g := by
    have hg : P.core g := by
      by_contra hn
      exact (hmin w g h).not_gt (P.front y g hy hn)
    obtain ⟨z,hz,hzg⟩ := (hd w g h).1
    rcases P.step i w z g hg hz.symm (hs _ _ h).1 (hs _ _ hzg).1
      (same _ _ h) (same _ _ hzg) with h'|h'
    · exact h'.1
    exact False.elim ((hw _ _ hzg).not_gt h'.2)
  obtain ⟨g,hg,hwg⟩ := (hd w f hwf).2
  exact hg (P.unique w g f (marked _ hwg) (marked _ hwf))

theorem Pivot.fourThirds [DecidableEq A] [DecidableEq B] (P : Pivot D c d)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost w (fun e => ↑(H e)) ≤ 4/3 * cost w half :=
  P.tetra.fourThirds w hw

end TSP.Planar
