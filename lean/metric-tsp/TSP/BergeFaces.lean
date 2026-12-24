module
public import TSP.Flip

@[expose] public section
noncomputable section
namespace TSP.Planar
open Finset
variable {A B W E : Type} [Fintype E] [Fintype W] [DecidableEq W]
  {G : Graph W E} {D : Medial G A B}

/-- B1. The face type is given by quad. Only the restriction of a proper
four-colouring to triangles is needed. The fourth colour is the missing one. -/
structure MixedFaces (D : Medial G A B) where
  quad : B → Bool
  vertices : B → Finset A
  corners : ∀ a b, D.inc a b ↔ a ∈ vertices b
  size : ∀ b, (vertices b).card = if quad b then 4 else 3
  acyclic : Forest (fun a b => D.inc a b ∧ quad b = true)
  color : A → Fin 4
  proper : ∀ b, quad b = false → Set.InjOn color (vertices b)

namespace MixedFaces
variable (T : MixedFaces D)

/-- The three pairings, labelled by the partner of colour zero. -/
def side (i : Fin 3) (c : Fin 4) : Bool := decide (c.val = 0 ∨ c.val = i.val+1)

theorem uniquePartner :
    ∀ (i : Fin 3) (a b d : Fin 4), a ≠ d → b ≠ d →
      side i a = side i d → side i b = side i d → a = b := by decide

theorem missing (b : B) : ∃ d : Fin 4, T.quad b = false →
    ∀ a, D.inc a b → T.color a ≠ d := by
  by_cases h : T.quad b = false
  · have hc : (T.vertices b).image T.color ≠ univ := by
      intro he
      have H := card_image_le (s := T.vertices b) (f := T.color)
      rw [he,card_univ,Fintype.card_fin,T.size,ite_eq_right (by simp [h])] at H
      omega
    have hn : ∃ d, d ∉ (T.vertices b).image T.color := by
      by_contra! hall
      exact hc (eq_univ_of_forall hall)
    obtain ⟨d,hd⟩ := hn
    exact ⟨d, fun _ a ha he => hd (mem_image.mpr ⟨a,(T.corners _ _).mp ha,he⟩)⟩
  exact ⟨0,fun hf => (h hf).elim⟩

def X (i : Fin 3) (a : A) := side i (T.color a)

/-- On every quad use the same side. Each colour has a nonzero three-bit
code. Even cutting all four corners is safe by Berge acyclicity. -/
def Y (i : Fin 3) (b : B) :=
  if T.quad b then false else !(side i (T.missing b).choose)

theorem forest (i : Fin 3) : Forest (flip D.inc (T.X i) (T.Y i)) := by
  intro S hs hd
  apply T.acyclic S _ hd
  intro a b ha
  refine ⟨(hs a b ha).1,?_⟩
  by_contra! hn
  have hb : T.quad b = false := by simpa using hn
  obtain ⟨u,hu,hu'⟩ := (hd a b ha).1
  have hh (v) (hv : S v b) : side i (T.color v) = side i (T.missing b).choose := by
    simpa [X,Y,hb] using (hs v b hv).2
  have hm := (T.missing b).choose_spec hb
  have hi := (hs a b ha).1
  have hj := (hs u b hu').1
  exact hu (T.proper b hb ((T.corners _ _).mp hj) ((T.corners _ _).mp hi)
    (uniquePartner i _ _ _ (hm _ hj) (hm _ hi) (hh _ hu') (hh _ ha)))

theorem covered : ∀ (a d : Fin 4) (q : Bool), (q = false → a ≠ d) →
    (∑ i : Fin 3, if side i a = (if q then false else !(side i d)) then 1 else 0 : ℕ) ≤ 2 := by
  decide +kernel

variable [DecidableEq A] [DecidableEq B]
include T
theorem cpc : Nonempty (CPC G (1/3)) := by
  let p : Law Unit := ⟨{()},fun _ => 1,fun _ => by norm_num,by simp⟩
  refine ⟨⟨3,by decide,fun _ => Unit,fun _ => p,
    fun i _ => D.keep (T.X i) (T.Y i),fun i _ => D.tour _ _ (T.forest i),?_,?_⟩⟩
  · intro _ _ _; unfold Medial.keep; split <;> decide
  intro e
  have h : (∑ i, D.keep (T.X i) (T.Y i) e) ≤ 2 :=
    covered _ _ _ (fun hf => (T.missing (D.f e)).choose_spec hf _ ⟨e,rfl,rfl⟩)
  simp only [Law.const,← Nat.cast_sum]
  have he : (3:ℝ)*(1-1/3) = 2 := by norm_num
  norm_num only [Nat.cast_ofNat,he]
  exact_mod_cast h

theorem fourThirds (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 4/3 * cost c half := by
  obtain ⟨p⟩ := T.cpc
  convert p.bound c hc using 1; norm_num

end MixedFaces
end TSP.Planar
