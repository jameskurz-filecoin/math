module
public import TSP.BergeFaces

@[expose] public section
noncomputable section
open Finset
namespace TSP.Planar
open MixedFaces
variable {A B W E : Type} [Fintype E] [Fintype W] [DecidableEq W]
  {G : Graph W E} {D : Medial G A B}

/-- All six two-colour restrictions are forests. The two colour functions
are allowed to agree on incidences. -/
def Tetra (D : Medial G A B) (c : A → Fin 4) (d : B → Fin 4) :=
  ∀ (i : Fin 3) (t : Bool), Forest fun a b =>
    D.inc a b ∧ side i (c a) = t ∧ side i (d b) = t

variable {c : A → Fin 4} {d : B → Fin 4}
theorem Tetra.flips (h : Tetra D c d) (i : Fin 3) :
    Forest (flip D.inc (fun a => side i (c a)) (fun b => !(side i (d b)))) := by
  rw [flip_lemma]
  exact ⟨(h i true).mono (by simp [H1]),(h i false).mono (by simp [H2])⟩

variable [DecidableEq A] [DecidableEq B]
theorem Tetra.cpc (h : Tetra D c d) : Nonempty (CPC G (1/3)) := by
  let p : Law Unit := ⟨{()},fun _ => 1,fun _ => by norm_num,by simp⟩
  refine ⟨⟨3,by decide,fun _ => Unit,fun _ => p,
    fun i _ => D.keep (fun a => side i (c a)) (fun b => !(side i (d b))),
    fun i _ => D.tour _ _ (h.flips i),?_,?_⟩⟩
  · intro _ _ _; unfold Medial.keep; split <;> decide
  intro e
  have bound : ∀ x y : Fin 4,
      (∑ i : Fin 3, if side i x = !(side i y) then 1 else 0 : ℕ) ≤ 2 := by decide +kernel
  simp only [Law.const,← Nat.cast_sum, Medial.keep]
  have he : (3:ℝ)*(1-1/3) = 2 := by norm_num
  norm_num only [Nat.cast_ofNat,he]
  exact_mod_cast bound (c (D.v e)) (d (D.f e))

theorem Tetra.fourThirds (h : Tetra D c d) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost w (fun e => ↑(H e)) ≤ 4/3 * cost w half := by
  obtain ⟨p⟩ := h.cpc
  convert p.bound w hw using 1; norm_num

/-- External planar input is just a four-colouring of the graph obtained
by completing each later shared set to a clique inside its face. -/
structure FaceOrder (D : Medial G A B) where
  rank : B → ℕ
  shared : B → Finset A
  later : ∀ a b b', D.inc a b → D.inc a b' → b' ≠ b → rank b ≤ rank b' → a ∈ shared b
  small : ∀ b, (shared b).card ≤ 3
  color : A → Fin 4
  rainbow : ∀ b, Set.InjOn color (shared b)

namespace FaceOrder
variable (P : FaceOrder D)

omit [DecidableEq A] [DecidableEq B] in
theorem missing (b : B) : ∃ y, ∀ a ∈ P.shared b, P.color a ≠ y := by
  by_contra! h
  have he : (P.shared b).image P.color = univ := eq_univ_of_forall fun y =>
    mem_image.mpr (h y)
  have hle := card_image_le (s := P.shared b) (f := P.color)
  rw [he,card_univ,Fintype.card_fin] at hle
  have := P.small b
  omega

omit [DecidableEq A] [DecidableEq B] in
theorem tetra : Tetra D P.color (fun b => (P.missing b).choose) := by
  intro i t S hs hd a b hab
  let Q := fun n => ∃ u f, S u f ∧ P.rank f = n
  have ex : ∃ n, Q n := ⟨_,a,b,hab,rfl⟩
  classical
  obtain ⟨u,f,huf,hmin⟩ := Nat.find_spec ex
  have live (v) (hv : S v f) : v ∈ P.shared f := by
    obtain ⟨g,hg,hg'⟩ := (hd v f hv).2
    apply P.later v f g (hs v f hv).1 (hs v g hg').1 hg
    rw [hmin]
    exact Nat.find_min' ex ⟨v,g,hg',rfl⟩
  obtain ⟨v,hvu,hvf⟩ := (hd u f huf).1
  have eq (w) (hw : S w f) : side i (P.color w) = side i (P.missing f).choose :=
    (hs w f hw).2.1.trans (hs w f hw).2.2.symm
  have hm := (P.missing f).choose_spec
  exact hvu (P.rainbow f (live v hvf) (live u huf)
    (uniquePartner i _ _ _ (hm v (live v hvf)) (hm u (live u huf)) (eq v hvf) (eq u huf)))

include P in
theorem fourThirds (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost w (fun e => ↑(H e)) ≤ 4/3 * cost w half :=
  P.tetra.fourThirds w hw

end FaceOrder
end TSP.Planar
