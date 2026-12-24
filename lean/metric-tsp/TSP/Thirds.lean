module
public import TSP.PortLift

@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph.Split
namespace Thirds
variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq F]
  {G : Graph V E} {H : Graph W F} {s : Split G} {t : Split H} {α : Type}

/-- The two complementary pairs of each orientation, and no deletion. -/
abbrev State := Option (Bool × Bool)
def mode : State → Bool → Bool × Fin 3
  | none,b => (b,2)
  | some (k,i),_ => (k,if i then 1 else 0)

structure Trace (p : Law α) where
  state : α → State
  mass : Bool → ℝ
  nn : ∀ i, 0 ≤ mass i
  total : mass false + mass true = 1/3
  empty : p.avg (fun a => if state a = none then 1 else 0) = 1/3
  pair : ∀ k i, p.avg (fun a => if state a = some (k,i) then 1 else 0) = mass k

variable {p : Law α} (R : Trace p)
def Trace.coin : Law Bool where
  support := univ
  w b := 3 * R.mass b
  nn b := mul_nonneg (by norm_num) (R.nn b)
  total := by rw [Fintype.sum_bool]; linarith [R.total]

theorem Trace.expand (f : State → ℝ) :
    p.avg (fun a => f (R.state a)) =
    f none * (1/3) + R.mass false * (f (some (false,false)) + f (some (false,true))) +
    R.mass true * (f (some (true,false)) + f (some (true,true))) := by
  have id (x : State) : f x =
      f none * (if x = none then 1 else 0) +
      f (some (false,false)) * (if x = some (false,false) then 1 else 0) +
      f (some (false,true)) * (if x = some (false,true) then 1 else 0) +
      f (some (true,false)) * (if x = some (true,false) then 1 else 0) +
      f (some (true,true)) * (if x = some (true,true) then 1 else 0) := by
    rcases x with _|⟨i,j⟩
    · simp
    cases i <;> cases j <;> simp
  conv_lhs => arg 2; ext a; rw [id]
  simp only [Law.add,Law.mul,R.pair,R.empty]
  ring

/-- The third colour of either local triple receives exactly the missing mass. -/
theorem Trace.uniform (f : Bool × Fin 3 → ℝ) (hf : ∀ b, ∑ j, f (b,j) = 1) :
    p.avg (fun a => R.coin.avg (fun b => f (mode (R.state a) b))) = 1/3 := by
  rw [R.expand (fun x => R.coin.avg (fun b => f (mode x b)))]
  have hn : R.coin.avg (fun b => f (mode none b)) =
      3 * R.mass true * f (true,2) + 3 * R.mass false * f (false,2) := by
    simp [Law.avg,Trace.coin,mode]
  have hs (k i) : R.coin.avg (fun b => f (mode (some (k,i)) b)) =
      f (k,if i then 1 else 0) := by simp [mode]
  rw [hn,hs,hs,hs,hs]
  have h0 := hf false
  have h1 := hf true
  rw [Fin.sum_univ_three] at h0 h1
  simp only [Bool.false_eq_true,ite_false,ite_true]
  linear_combination R.mass false * h0 + R.mass true * h1 + R.total

/-- A single substitution. The two triples are encoded by the local edge
tables. Their paths are checked only on cuts splitting a fibre. -/
structure Patch (s : Split G) (t : Split H) (m : α → Finset (E ⊕ V)) (R : Trace p) where
  base : W → V
  newM : α → Bool → Finset (F ⊕ W)
  localMatching : ∀ a b, t.Perfect (newM a b)
  external : ∀ e, ∃ f, base (H.a f) = G.a e ∧ base (H.b f) = G.b e ∧
    ∀ a b, f ∈ removed (newM a b) ↔ e ∈ removed (m a)
  internal : ∀ (S : Finset W) w z, base w = base z → w ∈ S → z ∉ S →
    ∀ a b, ∃ f ∈ H.cut S, f ∉ removed (newM a b)
  table : ∀ f, (∃ e, ∀ a b, f ∈ removed (newM a b) ↔ e ∈ removed (m a)) ∨
    ∃ color : Bool → Fin 3, ∀ a b, f ∈ removed (newM a b) ↔
      (mode (R.state a) b).2 = color (mode (R.state a) b).1

variable {R} {m : α → Finset (E ⊕ V)} (P : Patch s t m R)

theorem Patch.avoids (a b) (hm : s.Perfect (m a)) (ha : s.Avoids (m a)) :
    t.Avoids (P.newM a b) := by
  intro S hs _ sub
  have same (w z) (he : P.base w = P.base z) (hw : w ∈ S) : z ∈ S := by
    by_contra hz
    obtain ⟨f,hf,hf'⟩ := P.internal S w z he hw hz a b
    exact hf' (sub hf)
  let U := S.image P.base
  have eq (w) : P.base w ∈ U ↔ w ∈ S := by
    constructor
    · intro h; obtain ⟨z,hz,he⟩ := mem_image.mp h; exact same z w he hz
    · exact fun h => mem_image_of_mem _ h
  have hu : Proper U := by
    refine ⟨hs.1.image _,fun h => hs.2 (eq_univ_of_forall fun w => (eq w).mp ?_)⟩
    simp [h]
  have hsub : G.cut U ⊆ removed (m a) := by
    intro e he
    obtain ⟨f,ha',hb',hf⟩ := P.external e
    apply (hf a b).mp
    apply sub
    simp only [cut,mem_filter,mem_univ,true_and] at he ⊢
    rwa [← eq,← eq (H.b f),ha',hb']
  exact ha U hu (transversal_of_subset hm U hsub) hsub

omit [Fintype V] in
theorem Patch.marginal (he : ∀ e, p.avg (fun a => bit (removed (m a)) e) = 1/3)
    (f : F) :
    (p.joint (β := fun _ => Bool) (fun _ => R.coin)).avg
      (fun x => bit (removed (P.newM x.1 x.2)) f) = 1/3 := by
  rw [Law.joint_avg]
  rcases P.table f with ⟨e,h⟩|⟨c,h⟩
  · simp only [bit,h,Law.const]
    exact he e
  simp only [bit,h]
  exact R.uniform (fun x => if x.2 = c x.1 then 1 else 0) (by intro k; simp)

include P in
theorem Patch.lift (hm : ∀ a, s.Perfect (m a)) (ha : ∀ a, s.Avoids (m a))
    (he : ∀ e, p.avg (fun a => bit (removed (m a)) e) = 1/3) :
    PortLift.Witness t (1/3) :=
  ⟨_,p.joint (β := fun _ => Bool) (fun _ => R.coin),fun x => P.newM x.1 x.2,
    fun x => P.localMatching x.1 x.2,fun x => P.avoids _ _ (hm x.1) (ha x.1),
    fun f => (P.marginal he f).ge⟩

end Thirds
end TSP.Graph.Split
