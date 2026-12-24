module
public import TSP.SplitEdmonds

@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph.Split
variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq F]
  {G : Graph V E} {H : Graph W F} {s : Split G} {t : Split H}

/-- Local path certificate for simultaneous vertex substitution. A new pair
copies either old pair bijectively. On every nontrivial cut within a fibre,
each cross pair of retained port labels must provide a crossing. -/
structure PortLift (s : Split G) (t : Split H) where
  base : W → V
  label : F → E
  exterior : ∀ e, ∃ f, label f = e ∧ base (H.a f) = G.a e ∧ base (H.b f) = G.b e
  pairs : ∀ w k, ∃ b, (t.pair w k).image label = s.pair (base w) b
  paths : ∀ (S : Finset W) w z, base w = base z → w ∈ S → z ∉ S →
    ∀ x ∈ s.pair (base w) false, ∀ y ∈ s.pair (base w) true,
    ∃ f ∈ H.cut S, base (H.a f) = base w ∧ base (H.b f) = base w ∧
      (label f = x ∨ label f = y)

namespace PortLift
variable (L : PortLift s t) {M : Finset (E ⊕ V)}
def pull (M : Finset (E ⊕ V)) :=
  (univ : Finset (F ⊕ W)).filter fun i => Sum.map L.label L.base i ∈ M

omit [Fintype V] in
@[simp] theorem copies (M : Finset (E ⊕ V)) (f : F) :
    f ∈ removed (L.pull M) ↔ L.label f ∈ removed M := by
  simp [pull]

theorem perfect (hm : s.Perfect M) : t.Perfect (L.pull M) := by
  rintro ⟨w,k⟩
  obtain ⟨b,hb⟩ := L.pairs w k
  have hi : Set.InjOn L.label ↑(t.pair w k) := by
    apply card_image_iff.mp
    rw [hb]; exact (s.two _ _).trans (t.two _ _).symm
  have eq : (t.pair w k ∩ removed (L.pull M)).image L.label =
      s.pair (L.base w) b ∩ removed M := by
    rw [← hb]; ext e; simp only [mem_image,mem_inter,copies]
    constructor
    · rintro ⟨f,⟨hf,hm'⟩,rfl⟩; exact ⟨⟨f,hf,rfl⟩,hm'⟩
    · rintro ⟨⟨f,hf,rfl⟩,hm'⟩; exact ⟨f,⟨hf,hm'⟩,rfl⟩
  have cnt := pairCount hm (L.base w) b
  rw [← eq,card_image_of_injOn (hi.mono (show
      ↑(t.pair w k ∩ removed (L.pull M)) ⊆ ↑(t.pair w k) from
        fun _ h => (mem_inter.mp h).1))] at cnt
  rw [star]
  have hmap : (t.pair w k).map liftE ∩ L.pull M =
      (t.pair w k ∩ removed (L.pull M)).map liftE := by
    ext x; cases x <;> simp [liftE]
  by_cases h : Sum.inr w ∈ L.pull M
  · rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [liftE]),hmap,card_map]
    simp [pull] at h; simpa [h] using cnt
  rw [insert_inter_of_notMem h,hmap,card_map]
  simp [pull] at h
  simpa [h] using cnt

private theorem kept (hm : s.Perfect M) (v : V) (k : Bool) :
    ∃ e ∈ s.pair v k, e ∉ removed M := by
  apply not_subset.mp
  intro h
  have hh := pairCount hm v k
  rw [inter_eq_left.mpr h,show (s.pair v k).card = 2 from s.two _ _] at hh
  omega

theorem avoids (hm : s.Perfect M) (ha : s.Avoids M) : t.Avoids (L.pull M) := by
  intro S hs _ sub
  have same (w z) (he : L.base w = L.base z) (hw : w ∈ S) : z ∈ S := by
    by_contra hz
    obtain ⟨x,hx,hx'⟩ := kept hm (L.base w) false
    obtain ⟨y,hy,hy'⟩ := kept hm (L.base w) true
    obtain ⟨f,hf,_,_,h⟩ := L.paths S w z he hw hz x hx y hy
    have h' := (L.copies M f).mp (sub hf)
    rcases h with h|h
    · exact hx' (h ▸ h')
    · exact hy' (h ▸ h')
  let U := S.image L.base
  have eq (w) : L.base w ∈ U ↔ w ∈ S := by
    constructor
    · intro h; obtain ⟨z,hz,he⟩ := mem_image.mp h; exact same z w he hz
    · exact fun h => mem_image_of_mem _ h
  have hu : Proper U := by
    refine ⟨hs.1.image _,fun h => hs.2 (eq_univ_of_forall fun w => (eq w).mp ?_)⟩
    simp [h]
  have hsub : G.cut U ⊆ removed M := by
    intro e he
    obtain ⟨f,hf,ha',hb'⟩ := L.exterior e
    rw [← hf,← L.copies]
    apply sub
    simp only [cut,mem_filter,mem_univ,true_and] at he ⊢
    rwa [← eq,← eq (H.b f),ha',hb']
  exact ha U hu (transversal_of_subset hm U hsub) hsub

/-- A structured certificate with arbitrary lower bound and arbitrary atoms. -/
def Witness (s : Split G) (β : ℝ) := ∃ (α : Type) (p : Law α) (m : α → Finset (E ⊕ V)),
  (∀ a, s.Perfect (m a)) ∧ (∀ a, s.Avoids (m a)) ∧
  ∀ e, β ≤ p.avg (fun a => bit (removed (m a)) e)

include L in
theorem lift {β : ℝ} (h : Witness s β) : Witness t β := by
  obtain ⟨α,p,m,hp,ha,he⟩ := h
  refine ⟨α,p,fun a => L.pull (m a),fun a => L.perfect (hp a),
    fun a => L.avoids (hp a) (ha a),fun f => ?_⟩
  simpa [bit,pull] using he (L.label f)

theorem conclude (h : Witness t (1/3)) : Conclusion H := by
  obtain ⟨α,p,m,hp,ha,he⟩ := h
  have h' : Nonempty (Planar.CPC H (1/3)) := by
    refine ⟨⟨1,by decide,fun _ => α,fun _ => p,fun _ a => keep (m a),
      fun _ a => tour (hp a) (ha a),?_,?_⟩⟩
    · intro i a f; unfold keep; split <;> decide
    intro f
    have hk (a) : (keep (m a) f : ℝ) = 1 - bit (removed (m a)) f := by
      unfold keep bit; split_ifs <;> norm_num
    simp only [Fin.sum_univ_one,hk,Law.sub,Law.const,Nat.cast_one,one_mul]
    exact sub_le_sub_left (he f) _
  refine ⟨h',fun c hc => ?_⟩
  obtain ⟨q⟩ := h'
  convert q.bound c hc using 1; norm_num

include L in
theorem fromT (hc : G.FourConnected) (I : s.hat.Edmonds)
    (ht : s.NoTransversal) : Conclusion H := by
  obtain ⟨p,hm,_⟩ := s.lemmaS hc I
  exact conclude (L.lift ⟨_,p,Subtype.val,fun a => a.property,
    fun _ U h h' => (ht U h h').elim,fun e => (hm e).ge⟩)

end PortLift
end TSP.Graph.Split
