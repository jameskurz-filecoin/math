module
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Finset
namespace TSP

/-- Finite probability law, with the type of outcomes encoding support constraints. -/
structure Law (α : Type) where
  support : Finset α
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a ∈ support, w a = 1

namespace Law
variable {α β : Type} (p : Law α)
def avg (f : α → ℝ) := ∑ a ∈ p.support, p.w a * f a

@[simp] theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : p.avg f ≤ p.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nn a)

theorem add (f g : α → ℝ) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by simp [avg,mul_add,sum_add_distrib]
theorem sub (f g : α → ℝ) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by simp [avg,mul_sub,sum_sub_distrib]
theorem mul (c : ℝ) (f : α → ℝ) :
    p.avg (fun a => c * f a) = c * p.avg f := by
  simp only [avg,mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem sum (s : Finset β) (f : α → β → ℝ) :
    p.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, p.avg (fun a => f a i) := by
  simp only [avg, mul_sum]; rw [sum_comm]

theorem some_le (f : α → ℝ) : ∃ a, f a ≤ p.avg f := by
  by_contra! h
  have hex : ∃ a ∈ p.support, 0 < p.w a := by
    by_contra! hn
    have := sum_nonpos hn
    linarith [p.total]
  obtain ⟨i,hi,hp⟩ := hex
  have : p.avg (fun _ => p.avg f) < p.avg f :=
    sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (h a).le (p.nn a))
      ⟨i,hi,mul_lt_mul_of_pos_left (h i) hp⟩
  rw [p.const] at this
  exact lt_irrefl _ this
end Law

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Distinct labels may have identical endpoints. Orientation is bookkeeping only. -/
structure Graph (V E : Type) where
  a : E → V
  b : E → V
  loopless : ∀ e, a e ≠ b e

def cost (c x : E → ℝ) := ∑ e, c e * x e
def half (_ : E) : ℝ := 1/2
def bit (M : Finset E) (e : E) : ℝ := if e ∈ M then 1 else 0
def Proper (S : Finset V) := S.Nonempty ∧ S ≠ univ

omit [DecidableEq E] in
theorem avg_cost {α : Type} (p : Law α) (c : E → ℝ) (f : α → E → ℝ) :
    p.avg (fun a => cost c (f a)) = cost c (fun e => p.avg (fun a => f a e)) := by
  simp only [cost, Law.sum, Law.mul]

omit [DecidableEq E] in
theorem cost_le {c x y : E → ℝ} (hc : ∀ e, 0 ≤ c e) (h : ∀ e, x e ≤ y e) :
    cost c x ≤ cost c y := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hc e)

omit [DecidableEq E] in
theorem gap {c x : E → ℝ} (hc : ∀ e, 0 ≤ c e) (r : ℝ) (h : ∀ e, x e ≤ r/2) :
    cost c x ≤ r * cost c half := by
  apply (cost_le (y := fun _ => r/2) hc h).trans
  unfold cost half
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun e _ => by ring)

namespace Graph
variable (G : Graph V E)
def cut (S : Finset V) := univ.filter fun e => ¬(G.a e ∈ S ↔ G.b e ∈ S)
def inside (S : Finset V) := univ.filter fun e => G.a e ∈ S ∧ G.b e ∈ S
def starAt (v : V) := G.cut {v}
def deg (x : E → ℝ) (v : V) := ∑ e ∈ G.starAt v, x e
def Quartic := ∀ v, (G.starAt v).card = 4
def FourConnected := ∀ S, Proper S → 4 ≤ (G.cut S).card
structure DegreeCut : Prop where
  regular : G.Quartic
  connected : G.FourConnected
  large : ∀ S, Proper S → (∀ v, S ≠ {v}) → (∀ v, S ≠ {v}ᶜ) → 6 ≤ (G.cut S).card

def DegreeCutPoint (x : E → ℝ) := G.DegreeCut ∧ x = half

/-- The cut characterization of connected spanning Eulerian multisets. -/
def Tour (H : E → ℕ) := ∀ S, Proper S →
  0 < ∑ e ∈ G.cut S, H e ∧ Even (∑ e ∈ G.cut S, H e)

def Tree (T : Finset E) := T.card + 1 = Fintype.card V ∧
  ∀ S, Proper S → (G.cut S ∩ T).Nonempty

/-- An O(T)-cut is equivalently a cut crossed oddly by T. -/
def JoinDominant (T : Finset E) (y : E → ℝ) :=
  (∀ e, 0 ≤ y e) ∧ ∀ S, Proper S → Odd (G.cut S ∩ T).card → 1 ≤ ∑ e ∈ G.cut S, y e

def Join (T : Finset E) (J : E → ℕ) := ∀ S, Proper S →
  Even ((G.cut S ∩ T).card + ∑ e ∈ G.cut S, J e)

omit [Fintype V] [DecidableEq E] in
theorem mem_star (v : V) (e : E) :
    e ∈ G.starAt v ↔ G.a e = v ∨ G.b e = v := by
  simp [starAt,cut]
  grind [loopless]

omit [DecidableEq E] in
theorem cut_compl (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext e; simp [cut]; tauto

omit [Fintype V] [DecidableEq E] in
theorem handshake (S : Finset V) (x : E → ℝ) :
    ∑ v ∈ S, G.deg x v = 2 * (∑ e ∈ G.inside S, x e) + ∑ e ∈ G.cut S, x e := by
  unfold deg starAt inside cut
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have hl := G.loopless e
  have h (v : V) : (if ¬(G.a e ∈ ({v} : Finset V) ↔ G.b e ∈ ({v} : Finset V))
      then x e else 0) = (if G.a e = v then x e else 0) + (if G.b e = v then x e else 0) := by
    simp only [mem_singleton]; split_ifs <;> grind
  simp_rw [h, sum_add_distrib]
  simp only [sum_ite_eq]
  split_ifs <;> grind

omit [DecidableEq E] in
theorem total_deg (x : E → ℝ) : ∑ v, G.deg x v = 2 * ∑ e, x e := by
  simpa [inside, cut] using G.handshake univ x

omit [DecidableEq E] in
theorem edge_count (hg : G.Quartic) : (Fintype.card E : ℝ) = 2 * Fintype.card V := by
  have h := G.total_deg (fun _ => 1)
  unfold Quartic at hg; simp [deg, hg] at h
  linarith

end Graph
end TSP
