module
public import TSP.Flip

@[expose] public section
noncomputable section
open Finset
namespace TSP.Planar
variable {A B W E : Type} [Fintype E] [Fintype W] [DecidableEq W]
  [Fintype B] [DecidableEq A] [DecidableEq B]
  {G : Graph W E} {D : Medial G A B}

def diagonalForest (D : Medial G A B) (side : A → Bool) (t : Bool) (T : Finset B) :=
  Forest fun a b => D.inc a b ∧ side a = t ∧ b ∈ T

/-- A radial description of a quadrangulation, with its two plane diagonal
matroids. Density and duality are the external planar graph inputs. -/
structure Quad (D : Medial G A B) where
  side : A → Bool
  diagonals : ∀ b t, ∃ a a', a ≠ a' ∧ ∀ u, (D.inc u b ∧ side u = t) ↔ u = a ∨ u = a'
  rank : Bool → Finset B → ℝ
  density : ∀ t S, (S.card : ℝ) ≤ 3 * rank t S
  dual : ∀ S, rank false S = S.card + rank true Sᶜ - rank true univ
  independent : ∀ t S, rank t S = S.card → diagonalForest D side t S

namespace Quad
variable (Q : Quad D)
def Base (T : Finset B) :=
  Q.rank true T = T.card ∧ Q.rank true T = Q.rank true univ

/-- Standard base-in-a-box theorem, specialized to the primal diagonal matroid. -/
def BoxTheorem : Prop := ∀ l u : ℝ, 0 ≤ l → l ≤ u →
  (∀ S : Finset B, S.card*l ≤ Q.rank true S) →
  (∀ S : Finset B, Q.rank true univ - Q.rank true Sᶜ ≤ S.card*u) →
  ∃ P : Law {T // Q.Base T}, ∀ f,
    l ≤ P.avg (fun t => bit t.val f) ∧ P.avg (fun t => bit t.val f) ≤ u

def chosen (T : Finset B) (f : B) := decide (f ∉ T)

omit [DecidableEq A] in
theorem valid {T} (h : Q.Base T) :
    Forest (flip D.inc Q.side (chosen T)) := by
  have ht := Q.independent true T h.1
  have hd := Q.independent false Tᶜ (by rw [Q.dual,compl_compl,h.2]; ring)
  rw [flip_lemma]
  constructor
  · exact ht.mono (by simp [H1,chosen])
  · exact hd.mono (by simp [H2,chosen])

theorem cpc (box : Q.BoxTheorem) : Nonempty (CPC G (1/3)) := by
  obtain ⟨P,hP⟩ := box (1/3) (2/3) (by norm_num) (by norm_num)
    (fun S => by linarith [Q.density true S])
    (fun S => by have h := Q.density false S; rw [Q.dual] at h; linarith)
  refine ⟨⟨1, by decide, fun _ => {T // Q.Base T}, fun _ => P,
    fun _ t => D.keep Q.side (chosen t.val),
    fun _ t => D.tour _ _ (Q.valid t.property), ?_, ?_⟩⟩
  · intro _ _ _; unfold Medial.keep; split <;> decide
  intro e
  rw [Fin.sum_univ_one]
  have h := hP (D.f e)
  cases hs : Q.side (D.v e) with
  | false =>
    have he (t : {T // Q.Base T}) : (D.keep Q.side (chosen t.val) e : ℝ) =
        bit t.val (D.f e) := by
      by_cases hb : D.f e ∈ t.val <;> simp [Medial.keep,bit,chosen,hs,hb]
    simp_rw [he]
    norm_num; linarith
  | true =>
    have he (t : {T // Q.Base T}) : (D.keep Q.side (chosen t.val) e : ℝ) =
        1-bit t.val (D.f e) := by
      by_cases hb : D.f e ∈ t.val <;> simp [Medial.keep,bit,chosen,hs,hb]
    simp_rw [he,Law.sub,Law.const]
    norm_num; linarith

theorem fourThirds (box : Q.BoxTheorem) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 4/3 * cost c half := by
  obtain ⟨p⟩ := Q.cpc box
  convert p.bound c hc using 1
  norm_num

end Quad

/-- Dualization exchanges the two radial shores, with identical medial edges. -/
def Medial.swap (D : Medial G A B) : Medial G B A where
  v := D.f
  f := D.v
  unique := fun e i hf hv => D.unique e i hv hf
  connected := D.connected
  orthogonal := by
    intro S hs X Y
    simpa [ne_comm] using D.orthogonal S hs Y X

omit [Fintype B] in
theorem regularFourThirds [Fintype A] (Q : Quad D.swap) (box : Q.BoxTheorem)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ (∀ e, H e ≤ 1) ∧
      cost c (fun e => ↑(H e)) ≤ 4/3 * cost c half :=
  Q.fourThirds box c hc

end TSP.Planar
