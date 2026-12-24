module
public import TSP.Marginals
public import TSP.Coordinates
@[expose] public section
noncomputable section
open Finset
namespace TSP.Law
variable {α : Type} (p : Law α)

/-- Equality in expectation forces equality at each atom of positive mass. -/
theorem tight {f g : α → ℝ} (h : ∀ a ∈ p.support, 0 < p.w a → f a ≤ g a)
    (he : p.avg f = p.avg g) {a : α} (ha : a ∈ p.support) (hp : 0 < p.w a) :
    f a = g a :=
  mul_left_cancel₀ hp.ne' ((sum_eq_sum_iff_of_le (fun i hi =>
    show p.w i * f i ≤ p.w i * g i from by
      rcases (p.nn i).eq_or_lt with hz | hw
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (h i hi hw) hw.le)).mp he a ha)

/-- Remove null atoms and transport a law to a constrained outcome type. -/
theorem restrictTo (P : α → Prop) (h : ∀ a ∈ p.support, 0 < p.w a → P a) :
    ∃ q : Law {a // P a}, ∀ f, q.avg (fun a => f a.val) = p.avg f := by
  classical
  refine ⟨⟨p.support.subtype P,fun a => p.w a.val,fun a => p.nn _,?_⟩,?_⟩
  · rw [sum_subtype_eq_sum_filter p.w, sum_filter_of_ne, p.total]
    exact fun a ha hw => h a ha (lt_of_le_of_ne (p.nn _) (Ne.symm hw))
  intro f
  unfold avg
  dsimp only
  rw [sum_subtype_eq_sum_filter (fun a => p.w a * f a), sum_filter_of_ne]
  exact fun a ha hw => h a ha (lt_of_le_of_ne (p.nn _) (Ne.symm (left_ne_zero_of_mul hw)))

def joint {β : α → Type} (q : ∀ a, Law (β a)) : Law (Sigma β) where
  support := p.support.sigma fun a => (q a).support
  w x := p.w x.1 * (q x.1).w x.2
  nn x := mul_nonneg (p.nn _) ((q _).nn _)
  total := by simp only [sum_sigma, ← mul_sum, Law.total, mul_one]

theorem joint_avg {β : α → Type} (q : ∀ a, Law (β a)) (f : Sigma β → ℝ) :
    (p.joint q).avg f = p.avg (fun a => (q a).avg (fun b => f ⟨a,b⟩)) := by
  simp only [avg,joint,sum_sigma,mul_sum,mul_assoc]
end TSP.Law

namespace TSP.Graph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E)

/-- The sign of the outside count at an endpoint of a forced edge. -/
def sign (T : Finset E) (v : V) : ℝ :=
  if Odd (G.starAt v ∩ T).card then 1 else -1

abbrev Trees := {T // G.Tree T}
abbrev Matches (z : Rates (Fintype.card V)) := {M // G.Matching z M}

/-- Transfer-current identities on the two outside stars in edge coordinates. -/
def Current (P : Law G.Trees) (e : E) (d : ℝ) :=
  ∃ K : Matrix Six Six ℝ, K.PosSemidef ∧ (∀ i, K i i = (1-d)/3) ∧
    (1-K).det = P.avg (fun t => if (G.cut {G.a e,G.b e} ∩ t.val).Nonempty then 0 else 1) ∧
    P.avg (fun t => G.sign t.val (G.a e)) = (signed (block K left)).det ∧
    P.avg (fun t => G.sign t.val (G.b e)) = (signed (block K right)).det ∧
    P.avg (fun t => G.sign t.val (G.a e) * G.sign t.val (G.b e)) = (signed K).det

def paritySign (S T : Finset E) : ℝ := if Odd (S ∩ T).card then -1 else 1

/-- Transfer-current theorem restricted to arbitrary disjoint triples with a
common marginal. No matching, degree cuts or parity estimates enter this API. -/
def Transfer (x : E → ℝ) (P : Law G.Trees) :=
  ∀ (A B : Finset E) (s : ℝ), A.card = 3 → B.card = 3 → Disjoint A B →
  (∀ i ∈ A ∪ B, x i = s) →
  ∃ K : Matrix Six Six ℝ, K.PosSemidef ∧ (∀ i, K i i = s) ∧
    (1-K).det = P.avg (fun t => if ((A ∪ B) ∩ t.val).Nonempty then 0 else 1) ∧
    P.avg (fun t => paritySign A t.val) = (signed (block K left)).det ∧
    P.avg (fun t => paritySign B t.val) = (signed (block K right)).det ∧
    P.avg (fun t => paritySign A t.val * paritySign B t.val) = (signed K).det

/-- Edmonds' ordinary matching polytope. No cardinality or perfection
condition is required of the decomposition. -/
def Edmonds : Prop := ∀ x, G.MatchingFeasible x →
  ∃ p : Law (Finset E), (∀ M ∈ p.support, ∀ v, G.deg (bit M) v ≤ 1) ∧
    ∀ e, p.avg (fun M => bit M e) = x e

/-- Delete only edges of M, keeping the whole graph connected. -/
def Removable (M D : Finset E) := D ⊆ M ∧
  ∀ S, Proper S → ∃ e ∈ G.cut S, e ∉ D

/-- Uniform cographic independence polytope after contracting all edges
outside M. The partition inequality counts each crossing edge twice.
Parts must respect the contraction. Loops impose no extra constraint. -/
def Cographic : Prop := ∀ (M : Finset E) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
  (∀ P : Finset (Finset V), 2 ≤ P.card → (∀ v, ∃! S ∈ P, v ∈ S) →
    (∀ S ∈ P, S.Nonempty ∧ G.cut S ⊆ M) →
    2*((P.card : ℝ)-1) ≤ ∑ S ∈ P, (1-φ)*(G.cut S).card) →
  ∃ p : Law {D // G.Removable M D}, ∀ e ∈ M, p.avg (fun D => bit D.val e) = φ

/-- External inputs. All conclusions below are hypotheses of the reduction.
The tree law supplies marginal, avoidance and signed generating-function identities. -/
structure PolytopeFacts : Prop where
  edmonds : G.Edmonds
  tree : ∀ x, G.TreeFeasible x →
    ∃ P : Law G.Trees, (∀ e, P.avg (fun T => bit T.val e) = x e) ∧ G.Transfer x P
  join : ∀ (T : Finset E) (y c : E → ℝ), (∀ e, 0 ≤ c e) → G.JoinDominant T y →
    ∃ J : E → ℕ, G.Join T J ∧ cost c (fun e => ↑(J e)) ≤ cost c y

omit [Fintype V] [Fintype E] in
theorem sum_bit (S M : Finset E) : (∑ e ∈ S, bit M e) = ((S ∩ M).card : ℝ) := by
  simp [bit]

/-- Maximum size follows from the degree constraints, integrality and
saturation of the expectation. -/
theorem PolytopeFacts.matching {G : Graph V E} (I : G.PolytopeFacts)
    (z : Rates (Fintype.card V)) (hz : z.m = ↑(Fintype.card V / 2))
    (x) (hx : G.MatchingFeasible x) (hs : (∑ e, x e) = z.m) :
    ∃ P : Law (G.Matches z), ∀ e, P.avg (fun M => bit M.val e) = x e := by
  obtain ⟨p,hd,hm⟩ := I.edmonds x hx
  have bound (M) (hM : M ∈ p.support) : (∑ e, bit M e) ≤ z.m := by
    have h := sum_le_sum (s := univ) (fun v _ => hd M hM v)
    rw [G.total_deg,sum_bit,univ_inter] at h
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    norm_cast at h
    rw [hz,sum_bit,univ_inter]
    exact_mod_cast (show M.card ≤ Fintype.card V / 2 by omega)
  obtain ⟨q,hq⟩ := p.restrictTo (G.Matching z) fun M hM hw =>
    ⟨p.tight (g := fun _ => z.m) (fun i hi _ => bound i hi) (by rw [Law.sum, Law.const]; simp_rw [hm]; exact hs)
      hM hw,hd M hM⟩
  exact ⟨q, fun e => (hq (fun M => bit M e)).trans (hm e)⟩

end TSP.Graph
