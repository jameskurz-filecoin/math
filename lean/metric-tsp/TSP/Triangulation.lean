module
public import TSP.Flip

@[expose] public section
noncomputable section
open Finset
namespace TSP.Planar
variable {A B W E : Type} [Fintype E] [Fintype W] [DecidableEq W]
  [Fintype B] [DecidableEq A] [DecidableEq B]
  {G : Graph W E} {D : Medial G A B} {k : ℕ}

/-- A supplied proper colouring (four colours in general, three in the
Eulerian case). Face labels are retained even for parallel opposite sides. -/
structure Tri (D : Medial G A B) (k : ℕ) where
  vertices : B → Finset A
  corners : ∀ a b, D.inc a b ↔ a ∈ vertices b
  three : ∀ b, (vertices b).card = 3
  color : A → Fin k
  proper : ∀ b, Set.InjOn color (vertices b)

namespace Tri
variable (T : Tri D k)

def colors (b : B) := (T.vertices b).image T.color
def opp (i : Fin k) (b : B) := (T.vertices b).filter fun a => T.color a ≠ i
def edges (i : Fin k) (S : Finset A) :=
  univ.filter fun b => i ∈ T.colors b ∧ T.opp i b ⊆ S
def sides (i : Fin k) (S : Finset A) := (T.edges i S).image (T.opp i)

omit [Fintype B] [DecidableEq B] [DecidableEq A] in
theorem colors_card (b : B) : (T.colors b).card = 3 :=
  (card_image_of_injOn (T.proper b)).trans (T.three b)

omit [Fintype B] [DecidableEq B] in
theorem pair (i : Fin k) (b : B) (h : i ∈ T.colors b) : (T.opp i b).card = 2 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have he : T.opp (T.color a) b = (T.vertices b).erase a := by
    ext u
    simp only [opp,mem_filter,mem_erase]
    have hh : u ∈ T.vertices b → T.color u = T.color a → u = a :=
      fun hu => T.proper b hu ha
    grind
  rw [he,card_erase_of_mem ha,T.three]

/-- Standard simple planar edge estimates for the opposite-side graphs.
For three colours these graphs are bipartite. -/
structure PlaneBounds (d : ℕ) : Prop where
  twice : ∀ i S, (T.edges i S).card ≤ 2*(T.sides i S).card
  planar : ∀ i S, 3 ≤ S.card → (T.sides i S).card ≤ (d/2)*(S.card-2)

omit [DecidableEq B] in
theorem density {d : ℕ} (hd : d = 6 ∨ d = 4) (P : T.PlaneBounds d)
    (i : Fin k) (S : Finset A) :
    (T.edges i S).card ≤ d*(S.card-1) := by
  have h := P.twice i S
  by_cases hs : 3 ≤ S.card
  · have hp := P.planar i S hs
    rcases hd with rfl | rfl <;> norm_num at hp ⊢ <;> omega
  have hsub : T.sides i S ⊆ {S} := by
    intro U hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hb⟩ := (mem_filter.mp hb).2
    exact mem_singleton.mpr (eq_of_subset_of_card_le hb (by rw [T.pair i b hi]; omega))
  have h1 := card_le_card hsub
  rw [card_singleton] at h1
  by_cases he : (T.edges i S).Nonempty
  · obtain ⟨b,hb⟩ := he
    obtain ⟨hi,hb⟩ := (mem_filter.mp hb).2
    have hh := card_le_card hb
    rw [T.pair i b hi] at hh
    rcases hd with rfl | rfl <;> omega
  simp [not_nonempty_iff_eq_empty.mp he]

def X (i : Fin k) (a : A) := decide (T.color a = i)
def Y (s : Finset B) (b : B) := decide (b ∈ s)

/-- The incidence graph of the sampled labelled opposite sides. -/
def Sample (i : Fin k) (s : Finset B) :=
  (∀ b ∈ s, i ∈ T.colors b) ∧ Forest (fun a b => a ∈ T.opp i b ∧ b ∈ s)

/-- The graphic forest polytope theorem at a uniform rational point. -/
def ForestTheorem : Prop := ∀ (i : Fin k) (d : ℕ), 0 < d →
  (∀ S, (T.edges i S).card ≤ d*(S.card-1)) →
  ∃ p : Law {s // T.Sample i s}, ∀ b, p.avg (fun t => bit t.val b) =
    if i ∈ T.colors b then 1/(d:ℝ) else 0

omit [Fintype B] [DecidableEq A] in
theorem valid (i : Fin k) (s : Finset B) (hs : T.Sample i s) :
    Forest (flip D.inc (T.X i) (Y s)) := by
  rw [flip_lemma]
  constructor
  · intro R hr hd a b hab
    obtain ⟨u,hne,hu⟩ := (hd a b hab).1
    have h₁ := hr a b hab
    have h₂ := hr u b hu
    simp [H1,X,T.corners] at h₁ h₂
    exact hne (T.proper b h₂.1 h₁.1 (h₂.2.1.trans h₁.2.1.symm))
  · apply hs.2.mono
    simp [H2,opp,X,Y,T.corners]
    grind

omit [Fintype B] [DecidableEq A] in
private theorem keep_avg (i : Fin k) (p : Law {s // T.Sample i s}) (e : E)
    (q : ℝ) (hp : ∀ b, p.avg (fun t => bit t.val b) = if i ∈ T.colors b then q else 0) :
    p.avg (fun t => (D.keep (T.X i) (Y t.val) e : ℝ)) =
      1 - (if i ∈ T.colors (D.f e) then q else 0) -
        (if T.color (D.v e) = i then 1-2*q else 0) := by
  by_cases h : T.color (D.v e) = i
  · have hi : i ∈ T.colors (D.f e) :=
      mem_image.mpr ⟨_, (T.corners _ _).mp ⟨e,rfl,rfl⟩,h⟩
    have he (t : {s // T.Sample i s}) :
        (D.keep (T.X i) (Y t.val) e : ℝ) = bit t.val (D.f e) := by
      by_cases hb : D.f e ∈ t.val <;> simp [Medial.keep,bit,X,Y,h,hb]
    simp_rw [he,hp,ite_eq_left hi,ite_eq_left h]; ring
  · have he (t : {s // T.Sample i s}) :
        (D.keep (T.X i) (Y t.val) e : ℝ) = 1-bit t.val (D.f e) := by
      by_cases hb : D.f e ∈ t.val <;> simp [Medial.keep,bit,X,Y,h,hb]
    simp_rw [he,Law.sub,Law.const,hp,ite_eq_right h,sub_zero]

theorem cpc (F : T.ForestTheorem) {d : ℕ} (P : T.PlaneBounds d)
    (hd : d = 6 ∨ d = 4) (hk : 0 < k) (β : ℝ)
    (hβ : (k:ℝ)*β = 1+1/(d:ℝ)) : Nonempty (CPC G β) := by
  choose p hp using fun i => F i d (by omega) (T.density hd P i)
  refine ⟨⟨k,hk,fun i => {s // T.Sample i s},p,
    fun i s => D.keep (T.X i) (Y s.val),
    fun i s => D.tour _ _ (T.valid i _ s.property),?_,?_⟩⟩
  · intro _ _ _; unfold Medial.keep; split <;> decide
  intro e
  simp_rw [fun i => T.keep_avg i (p i) e _ (hp i), sum_sub_distrib]
  rw [sum_ite_eq,ite_eq_left (mem_univ _), ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,T.colors_card]
  push_cast
  linarith

theorem seventeenTwelfths (U : Tri D 4) (F : U.ForestTheorem) (P : U.PlaneBounds 6)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 17/12 * cost c half := by
  obtain ⟨p⟩ := U.cpc F P (.inl rfl) (by decide) (7/24) (by norm_num)
  convert p.bound c hc using 1; norm_num

theorem sevenSixths (U : Tri D 3) (F : U.ForestTheorem) (P : U.PlaneBounds 4)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 7/6 * cost c half := by
  obtain ⟨p⟩ := U.cpc F P (.inr rfl) (by decide) (5/12) (by norm_num)
  convert p.bound c hc using 1; norm_num

end Tri
end TSP.Planar
