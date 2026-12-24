module
public import TSP.FaceOrder
public import TSP.Triangulation
public import TSP.Theta

@[expose] public section
noncomputable section
namespace TSP.Planar
open Finset MixedFaces
variable {A B W E : Type} [Fintype E] [Fintype W] [DecidableEq W]
  {G : Graph W E} {D : Medial G A B}

/-- Four-coloured triangles give exact thirds without a forest polytope input. -/
def Tri.order43 (T : Tri D 4) : FaceOrder D where
  rank := fun _ => 0
  shared := T.vertices
  later := fun a b _ h _ _ _ => (T.corners a b).mp h
  small := fun b => (T.three b).le
  color := T.color
  rainbow := T.proper

theorem Tri.proper43 (T : Tri D 4) :
    ∃ d, Tetra D T.color d ∧ ∀ a b, D.inc a b → T.color a ≠ d b := by
  let P := T.order43
  exact ⟨_, P.tetra, fun a b h => (P.missing b).choose_spec a ((T.corners a b).mp h)⟩

theorem Tri.fourThirds [DecidableEq A] [DecidableEq B] (T : Tri D 4)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 4/3 * cost c half :=
  T.order43.fourThirds c hc

/-- A candidate incidence must be able to reach a second face of the
same side. Only faces at least as late need be considered at a minimum. -/
def viable (D : Medial G A B) (c : A → Fin 4) (d : B → Fin 4)
    (r : B → ℕ) (i : Fin 3) (t : Bool) (f : B) (x : A) :=
  D.inc x f ∧ side i (c x) = t ∧ side i (d f) = t ∧
    ∃ g, g ≠ f ∧ r f ≤ r g ∧ D.inc x g ∧ side i (d g) = t

def passes (D : Medial G A B) (c : A → Fin 4) (d : B → Fin 4)
    (r : B → ℕ) (i : Fin 3) (t : Bool) (f : B) (x : A) :=
  viable D c d r i t f x ∧ ∃ y, y ≠ x ∧ viable D c d r i t f y

/-- The marked corner can be absent on peeled faces. The one-step test
allows two equally coloured unmarked corners on a repaired ring face. -/
structure ExitOrder (D : Medial G A B) (c : A → Fin 4) (d : B → Fin 4) where
  peel : B → ℕ
  mark : B → A → Prop
  sameLevel : ∀ f g x, mark f x → D.inc x f → D.inc x g → peel f ≤ peel g → peel f = peel g
  distinct : ∀ i t f x y, viable D c d peel i t f x → viable D c d peel i t f y →
    ¬mark f x → ¬mark f y → c x = c y → x = y
  avoids : ∀ i t f x, viable D c d peel i t f x → ¬mark f x → c x ≠ d f
  height : Fin 3 → Bool → B → ℕ
  descend : ∀ i t f g x, g ≠ f → peel f = peel g → mark f x →
    passes D c d peel i t f x → passes D c d peel i t g x →
    height i t g < height i t f

namespace ExitOrder
variable {c : A → Fin 4} {d : B → Fin 4} (P : ExitOrder D c d)
include P

theorem forced {i t f x y} (h : viable D c d P.peel i t f x)
    (k : viable D c d P.peel i t f y) (hne : y ≠ x) : P.mark f x ∨ P.mark f y := by
  by_contra! hn
  apply hne
  apply P.distinct i t f y x k h hn.2 hn.1
  exact uniquePartner i _ _ _ (P.avoids i t f y k hn.2) (P.avoids i t f x h hn.1)
    (k.2.1.trans k.2.2.1.symm) (h.2.1.trans h.2.2.1.symm)

theorem tetra : Tetra D c d := by
  intro i t S hs hd a b hab
  classical
  have minimum (Q : B → Prop) (h : ∃ f, Q f) (r : B → ℕ) :
      ∃ f, Q f ∧ ∀ g, Q g → r f ≤ r g := by
    let L := fun n => ∃ f, Q f ∧ r f = n
    obtain ⟨f,hf⟩ := h
    have ex : ∃ n, L n := ⟨_,f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := Nat.find_spec ex
    exact ⟨g,hg,fun u hu => he.symm ▸ Nat.find_min' ex ⟨u,hu,rfl⟩⟩
  obtain ⟨w,hw,lo⟩ := minimum (fun f => ∃ x, S x f) ⟨b,a,hab⟩ P.peel
  obtain ⟨f,⟨⟨x,hx⟩,ef⟩,low⟩ := minimum
    (fun g => (∃ z, S z g) ∧ P.peel g = P.peel w) ⟨w,hw,rfl⟩ (P.height i t)
  have live (g z) (eg : P.peel g = P.peel w) (hz : S z g) :
      viable D c d P.peel i t g z := by
    obtain ⟨u,hu,hzu⟩ := (hd z g hz).2
    exact ⟨(hs _ _ hz).1,(hs _ _ hz).2.1,(hs _ _ hz).2.2,u,hu,
      eg.trans_le (lo u ⟨z,hzu⟩),(hs _ _ hzu).1,(hs _ _ hzu).2.2⟩
  have cross (g z) (eg : P.peel g = P.peel w) (hz : S z g) :
      passes D c d P.peel i t g z := by
    obtain ⟨y,hy,hyg⟩ := (hd z g hz).1
    exact ⟨live g z eg hz,y,hy,live g y eg hyg⟩
  obtain ⟨y,hy,hyf⟩ := (hd x f hx).1
  have finish (z) (hz : S z f) (hm : P.mark f z) : False := by
    obtain ⟨g,hg,hzg⟩ := (hd z f hz).2
    have hfg : P.peel f ≤ P.peel g := ef.trans_le (lo g ⟨z,hzg⟩)
    have h := P.sameLevel f g z hm (hs _ _ hz).1 (hs _ _ hzg).1 hfg
    have eg := h.symm.trans ef
    exact (low g ⟨⟨z,hzg⟩,eg⟩).not_gt
      (P.descend i t f g z hg h hm (cross f z ef hz) (cross g z eg hzg))
  exact (P.forced (live f x ef hx) (live f y ef hyf) hy).elim (finish x hx) (finish y hyf)

theorem fourThirds [DecidableEq A] [DecidableEq B]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost w (fun e => ↑(H e)) ≤ 4/3 * cost w half :=
  P.tetra.fourThirds w hw
end ExitOrder

/-- Extension by peeling new edges from the interior. Boundary vertices
are never needed as leaves. The base may contain isolated vertices. -/
theorem Forest.attach {R S : A → B → Prop} (h : Forest R)
    (rank : A → B → ℕ)
    (leaf : ∀ a b, S a b → ¬ R a b →
      (∀ a', a' ≠ a → S a' b → ¬ R a' b ∧ rank a' b < rank a b) ∨
      (∀ b', b' ≠ b → S a b' → ¬ R a b' ∧ rank a b' < rank a b)) :
    Forest S := by
  intro T ht hd a b hab
  classical
  refine h T ?_ hd a b hab
  intro x y hxy
  by_contra bad
  let Q := fun n => ∃ u v, T u v ∧ ¬ R u v ∧ rank u v = n
  have ex : ∃ n, Q n := ⟨_,x,y,hxy,bad,rfl⟩
  obtain ⟨u,v,huv,hnew,he⟩ := Nat.find_spec ex
  obtain ⟨⟨w,hw,hwv⟩,⟨z,hz,huz⟩⟩ := hd u v huv
  rcases leaf u v (ht u v huv) hnew with hx|hy
  · obtain ⟨hn,hl⟩ := hx w hw (ht w v hwv)
    exact (Nat.find_min' ex ⟨w,v,hwv,hn,rfl⟩).not_gt (hl.trans_eq he)
  · obtain ⟨hn,hl⟩ := hy z hz (ht u z huz)
    exact (Nat.find_min' ex ⟨u,z,huz,hn,rfl⟩).not_gt (hl.trans_eq he)

/-- A disk can be applied with any fixed colours on the skeleton for
which these six interior-only leaf orders have been supplied. -/
def restriction (R : A → B → Prop) (c : A → Fin 4) (d : B → Fin 4)
    (i : Fin 3) (t : Bool) (a : A) (b : B) :=
  R a b ∧ side i (c a) = t ∧ side i (d b) = t

theorem attachTetra {c : A → Fin 4} {d : B → Fin 4} (R : A → B → Prop)
    (base : ∀ i t, Forest (restriction R c d i t))
    (rank : Fin 3 → Bool → A → B → ℕ)
    (leaf : ∀ i t a b, restriction D.inc c d i t a b → ¬ R a b →
      (∀ a', a' ≠ a → restriction D.inc c d i t a' b →
        ¬ R a' b ∧ rank i t a' b < rank i t a b) ∨
      (∀ b', b' ≠ b → restriction D.inc c d i t a b' →
        ¬ R a b' ∧ rank i t a b' < rank i t a b)) :
    Tetra D c d := by
  intro i t
  change Forest (restriction D.inc c d i t)
  apply (base i t).attach (rank i t)
  intro a b hab hn
  have h := leaf i t a b hab (fun h => hn ⟨h,hab.2⟩)
  exact h.imp (fun p u hu hv => ⟨fun k => (p u hu hv).1 k.1,(p u hu hv).2⟩)
    (fun p v hv hu => ⟨fun k => (p v hv hu).1 k.1,(p v hv hu).2⟩)

end TSP.Planar

namespace TSP.Planar43.Square

abbrev Color := Fin 3

/-- Clockwise corners ld, dh, hk, kl. Ports l,d belong to the factor.
When the matching path is live, its two segments need to communicate
even in the column separating them from the factor. -/
def sigma (x : Bool) : Color := if x then 2 else 1
def bar (x : Bool) : Color := sigma (!x)
def front (x live sign : Bool) : Color :=
  if live || !sign then 0 else bar x
def lateral (x live sign : Bool) : Color :=
  if live || !sign then bar x else 0
def back (x live sign : Bool) : Color :=
  if live then sigma x else lateral x live sign

def palette (a b missing : Color) : Prop := a ≠ b ∧ a ≠ missing ∧ b ≠ missing

theorem localTable (x live sign : Bool) :
    palette (front x live sign) (lateral x live sign) (sigma x) ∧
    (live = true → palette (back x live sign) (lateral x live sign) 0) ∧
    (live = false → back x live sign = lateral x live sign) := by
  unfold palette
  revert x live sign
  decide +kernel

theorem zeroOpposite (x y sign : Bool) :
    front x false sign ≠ front y false (!sign) ∧
    lateral x false sign ≠ lateral y false (!sign) := by
  revert x y sign
  decide +kernel

theorem opposite (x live sign : Bool) :
    back x live sign ≠ front x live sign := by
  revert x live sign
  decide +kernel

theorem route (x live sign : Bool) (i : Color) (l d h k : Bool)
    (ld : front x live sign ≠ i → l = d)
    (dh : lateral x live sign ≠ i → d = h)
    (hk : back x live sign ≠ i → h = k)
    (kl : lateral x live sign ≠ i → k = l) :
    l = d ∧ (live = true → h = k) := by
  have sep := (localTable x live sign).1.1
  constructor
  · by_cases he : front x live sign = i
    · have ne : lateral x live sign ≠ i := he ▸ Ne.symm sep
      have hb : back x live sign ≠ i := he ▸ opposite x live sign
      exact (kl ne).symm.trans ((hk hb).symm.trans (dh ne).symm)
    · exact ld he
  · intro ht
    by_cases he : back x live sign = i
    · have ne : lateral x live sign ≠ i := he ▸ Ne.symm ((localTable x live sign).2.1 ht).1
      have hf : front x live sign ≠ i := he ▸ Ne.symm (opposite x live sign)
      exact (dh ne).symm.trans ((ld hf).symm.trans (kl ne).symm)
    · exact hk he

/-- When a factor port l has been deleted, both zero-path ports
still reach d if the detour survives. -/
theorem oneFactorGone (x sign : Bool) (i : Color) (d h k : Bool)
    (kept : lateral x false sign ≠ i)
    (dh : lateral x false sign ≠ i → d = h)
    (hk : back x false sign ≠ i → h = k) :
    d = h ∧ d = k :=
  ⟨dh kept,(dh kept).trans (hk kept)⟩

end TSP.Planar43.Square

namespace TSP.Planar43.Paths
open Finset
abbrev V (n : ℕ) := Fin 3 × Fin (n+1)
abbrev E (n : ℕ) := Fin 3 × Option (Fin n) × Bool

/-- A segment has two copies. None indexes the left and right triangles. -/
def graph (n : ℕ) : Graph (V n) (E n) where
  a e := (e.1, match e.2.1 with
    | some j => j.castSucc
    | none => if e.2.2 then Fin.last n else 0)
  b e := match e.2.1 with
    | some j => (e.1,j.succ)
    | none => (e.1+1, if e.2.2 then Fin.last n else 0)
  loopless := by
    rintro ⟨i, _ | j, t⟩
    · have hd : ∀ k : Fin 3, k ≠ k+1 := by decide
      exact fun h => hd i (congrArg Prod.fst h)
    · intro h
      have h' : j.castSucc = j.succ := congrArg Prod.snd h
      have hv : j.val = j.val + 1 := congrArg Fin.val h'
      omega

variable {n : ℕ}

def seg (i : Fin 3) (j : Fin n) : Finset (E n) :=
  {(i,some j,false),(i,some j,true)}

def between (i : Fin 3) (j k : Fin n) : Finset (V n) :=
  univ.filter fun v => v.1 = i ∧ (decide (j.val < v.2.val) ≠ decide (k.val < v.2.val))

theorem boundary (i : Fin 3) (j k : Fin n) (h : j ≠ k) :
    (graph n).cut (between i j k) = seg i j ∪ seg i k := by
  ext e
  rcases e with ⟨u, _ | x,t⟩
  · cases t <;> simp [Graph.cut,graph,between,seg,j.isLt,k.isLt]
  · by_cases he : u = i
    · subst u
      cases t <;> simp [Graph.cut,graph,between,seg] <;> omega
    · simp [Graph.cut,graph,between,seg,he]

def left (n : ℕ) : Finset (V n) := univ.filter fun v => v.2 = 0

theorem leftCut (j : Fin n) (hj : j.val = 0) :
    (graph n).cut (left n) = seg 0 j ∪ seg 1 j ∪ seg 2 j := by
  ext e
  rcases e with ⟨u, _ | x,t⟩
  · simp [Graph.cut,graph,left,seg]
  · have hz : x.castSucc = 0 ↔ x = j := by
      rw [Fin.ext_iff, @Fin.ext_iff n x j]
      change x.val = 0 ↔ x.val = j.val
      rw [hj]
    fin_cases u <;> cases t <;> simp [Graph.cut,graph,left,seg,hz]

theorem properOfEdge {S : Finset (V n)} (h : ((graph n).cut S).Nonempty) : Proper S := by
  obtain ⟨e,he⟩ := h
  have hh := (mem_filter.mp he).2
  constructor
  · by_contra! hn
    simp [hn] at hh
  · intro eq
    simp [eq] at hh

/-- The lower bound needed to exclude every constant below 4/3.
Here unit edge costs also charge both end triangles. -/
theorem lower (hn : 2 ≤ n) {H : E n → ℕ} (h : (graph n).Tour H) :
    4*n ≤ (∑ e, H e) + 2 := by
  let x := fun i j => ∑ e ∈ seg i j, H e
  have ha (i) : Theta.Arm (x i) := by
    intro j k hjk
    have dis : Disjoint (seg i j) (seg i k) := by
      simp [seg,Ne.symm hjk]
    have hp : Proper (between i j k) := by
      apply properOfEdge
      rw [boundary i j k hjk]
      exact ⟨(i,some j,false),by simp [seg]⟩
    have hc := h _ hp
    rw [boundary i j k hjk,sum_union dis] at hc
    exact hc
  let a : Fin n := ⟨0,by omega⟩
  have hp : Proper (left n) := by
    apply properOfEdge
    rw [leftCut a rfl]
    exact ⟨(0,some a,false),by simp [seg]⟩
  have hh : Even (∑ i, x i a) := by
    have hc := (h _ hp).2
    rw [leftCut a rfl,sum_union (by simp [seg]),sum_union (by simp [seg])] at hc
    rw [Fin.sum_univ_three]
    exact hc
  apply (Theta.price hn x ha a hh).trans
  apply Nat.add_le_add_right
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  apply Nat.le_add_left_of_le
  apply sum_le_sum
  intro j _
  simp [x,seg,add_comm]

theorem unitHalf (n : ℕ) :
    cost (fun _ : E n => 1) half = 3 * ((n : ℝ) + 1) := by
  simp [cost,half,E]
  ring

/-- No smaller universal constant works for connected Eulerian multisets
on these labelled supports, even when every edge has cost one. -/
theorem obstruction (c : ℝ) (hc : c < 4/3) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ H : E n → ℕ, (graph n).Tour H →
      c * cost (fun _ : E n => 1) half < cost (fun _ => 1) (fun e => ↑(H e)) := by
  have hp : 0 < 4 - 3*c := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((3*c+2)/(4-3*c))
  have hmul := (div_lt_iff₀ hp).mp hm
  refine ⟨m+4,by omega,?_⟩
  intro H h
  have hl : 4*((m+4 : ℕ) : ℝ) ≤ (∑ e, (H e : ℝ)) + 2 := by
    exact_mod_cast lower (by omega) h
  rw [unitHalf]
  simp only [cost,one_mul]
  push_cast at hl ⊢
  linarith

end TSP.Planar43.Paths
