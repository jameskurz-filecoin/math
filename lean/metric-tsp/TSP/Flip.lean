module
public import TSP.Graph

@[expose] public section
noncomputable section
namespace TSP.Planar
open Finset
variable {A B W E : Type}

/-- Leaf characterization of a finite incidence forest. A Berge cycle is
equivalently witnessed by a nonempty subrelation of minimum degree two. -/
def Forest (R : A → B → Prop) :=
  ∀ S : A → B → Prop, (∀ a b, S a b → R a b) →
    (∀ a b, S a b → (∃ a', a' ≠ a ∧ S a' b) ∧ (∃ b', b' ≠ b ∧ S a b')) →
    ∀ a b, ¬ S a b

def flip (R : A → B → Prop) (X : A → Bool) (Y : B → Bool) (a : A) (b : B) :=
  R a b ∧ X a ≠ Y b
def H1 (R : A → B → Prop) (X : A → Bool) (Y : B → Bool) (a : A) (b : B) :=
  R a b ∧ X a = true ∧ Y b = false
def H2 (R : A → B → Prop) (X : A → Bool) (Y : B → Bool) (a : A) (b : B) :=
  R a b ∧ X a = false ∧ Y b = true

theorem Forest.mono {R S : A → B → Prop} (h : Forest R) (hs : ∀ a b, S a b → R a b) :
    Forest S := fun T ht => h T fun a b hab => hs a b (ht a b hab)

/-- Splitting a core by vertex colour preserves both minimum degree conditions. -/
theorem flip_lemma (R : A → B → Prop) (X : A → Bool) (Y : B → Bool) :
    Forest (flip R X Y) ↔ Forest (H1 R X Y) ∧ Forest (H2 R X Y) := by
  constructor
  · intro h
    exact ⟨h.mono (by unfold H1 flip; grind), h.mono (by unfold H2 flip; grind)⟩
  rintro ⟨h₁,h₂⟩ S hs hd a b hab
  unfold flip at hs
  have core (t : Bool) : ∀ u v, S u v ∧ X u = t →
      (∃ w, w ≠ u ∧ S w v ∧ X w = t) ∧ (∃ f, f ≠ v ∧ S u f ∧ X u = t) := by
    rintro u v ⟨hu,ht⟩
    obtain ⟨⟨w,hw,hw'⟩,⟨f,hf,hf'⟩⟩ := hd u v hu
    have h₃ := (hs u v hu).2
    have h₄ := (hs w v hw').2
    exact ⟨⟨w,hw,hw',by cases h : Y v <;> simp [h] at h₃ h₄ <;> simp [← ht,h₃,h₄]⟩,⟨f,hf,hf',ht⟩⟩
  cases h : X a with
  | true =>
    apply h₁ (fun u v => S u v ∧ X u = true) _ (core true) a b ⟨hab,h⟩
    intro u v h
    have hh := hs u v h.1
    exact ⟨hh.1,h.2,by simp [h.2] at hh; tauto⟩
  | false =>
    apply h₂ (fun u v => S u v ∧ X u = false) _ (core false) a b ⟨hab,h⟩
    intro u v h
    have hh := hs u v h.1
    exact ⟨hh.1,h.2,by simp [h.2] at hh; tauto⟩

variable [Fintype E] [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq B]

/-- A simple radial dual, represented by the endpoints of each corner.
Orthogonality of primal and dual cuts is the plane-duality input. -/
structure Medial (G : Graph W E) (A B : Type) where
  v : E → A
  f : E → B
  unique : ∀ e e', v e = v e' → f e = f e' → e = e'
  connected : ∀ S, Proper S → (G.cut S).Nonempty
  orthogonal : ∀ S, Proper S → ∀ (X : A → Bool) (Y : B → Bool),
    Even (((G.cut S).filter fun e => X (v e) ≠ Y (f e)).card)

variable {G : Graph W E} (D : Medial G A B)
def Medial.inc (a : A) (b : B) := ∃ e, D.v e = a ∧ D.f e = b

def Medial.keep (X : A → Bool) (Y : B → Bool) (e : E) : ℕ :=
  if X (D.v e) = Y (D.f e) then 1 else 0

omit [Fintype E] in
private theorem another {s : Finset E} {e : E} (he : e ∈ s) (h : Even s.card) :
    ∃ e' ∈ s, e' ≠ e := by
  by_contra! hn
  have hs : s = {e} := by ext i; simp; grind
  rw [hs,card_singleton] at h
  norm_num at h

theorem Medial.tour (X : A → Bool) (Y : B → Bool) (h : Forest (flip D.inc X Y)) :
    G.Tour (D.keep X Y) := by
  intro S hs
  unfold keep
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  constructor
  · by_contra! hn
    have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    let R : A → B → Prop := fun a b => ∃ e ∈ G.cut S, D.v e = a ∧ D.f e = b
    have hr : ∀ a b, R a b → flip D.inc X Y a b := by
      rintro a b ⟨e,he,rfl,rfl⟩
      refine ⟨⟨e,rfl,rfl⟩,fun heq => ?_⟩
      have hh : e ∈ (G.cut S).filter (fun i => X (D.v i) = Y (D.f i)) := mem_filter.mpr ⟨he,heq⟩
      rw [hempty] at hh; exact notMem_empty _ hh
    have hd : ∀ a b, R a b → (∃ a', a' ≠ a ∧ R a' b) ∧ (∃ b', b' ≠ b ∧ R a b') := by
      rintro a b ⟨e,he,rfl,rfl⟩
      constructor
      · have hh := D.orthogonal S hs (fun _ => false) (fun b => decide (b = D.f e))
        simp at hh
        obtain ⟨i,hi,hi'⟩ := another (s := (G.cut S).filter fun i => D.f i = D.f e) (e := e) (mem_filter.mpr ⟨he,rfl⟩) hh
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        exact ⟨D.v i, fun hv => hi' (D.unique _ _ hv hf), i, hi, rfl, hf⟩
      · have hh := D.orthogonal S hs (fun a => decide (a = D.v e)) (fun _ => false)
        simp at hh
        obtain ⟨i,hi,hi'⟩ := another (s := (G.cut S).filter fun i => D.v i = D.v e) (e := e) (mem_filter.mpr ⟨he,rfl⟩) hh
        obtain ⟨hi,hv⟩ := mem_filter.mp hi
        exact ⟨D.f i, fun hf => hi' (D.unique _ _ hv hf), i, hi, hv, rfl⟩
    obtain ⟨e,he⟩ := D.connected S hs
    exact h R hr hd _ _ ⟨e,he,rfl,rfl⟩
  · simpa using D.orthogonal S hs X (fun b => !(Y b))

/-- Uniform outer choice followed by a finite conditional law. -/
structure CPC (G : Graph W E) (β : ℝ) where
  k : ℕ
  pos : 0 < k
  Ω : Fin k → Type
  law : (i : Fin k) → Law (Ω i)
  col : (i : Fin k) → Ω i → E → ℕ
  valid : ∀ i a, G.Tour (col i a)
  simple : ∀ i a e, col i a e ≤ 1
  cover : ∀ e, (∑ i, (law i).avg (fun a => ↑(col i a e))) ≤ k*(1-β)

omit [DecidableEq A] [DecidableEq B] in
theorem CPC.bound {β : ℝ} (p : CPC G β) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 2*(1-β)*cost c half := by
  let C := fun i a => cost c (fun e => ↑(p.col i a e))
  have h : (∑ i, (p.law i).avg (C i)) ≤ ∑ _ : Fin p.k, 2*(1-β)*cost c half := by
    simp only [C,Law.sum, Law.mul, cost, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_comm,← mul_assoc,mul_sum]
    apply sum_le_sum
    intro e _
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (p.cover e) (hc e)).trans
    unfold half; exact le_of_eq (by ring)
  have hex : ∃ i, (p.law i).avg (C i) ≤ 2*(1-β)*cost c half := by
    by_contra! hh
    exact (not_lt_of_ge h) (sum_lt_sum_of_nonempty ⟨⟨0,p.pos⟩,mem_univ _⟩ fun i _ => hh i)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨a,ha⟩ := (p.law i).some_le (C i)
  exact ⟨_,p.valid i a,p.simple i a,ha.trans hi⟩
end TSP.Planar
