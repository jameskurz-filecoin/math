module
public import TSP.Repair
@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (z : Rates (Fintype.card V))

def budget (M : Finset E) (e : E) :=
  mix z.s M e + (1/6 + z.charge * bit M e +
    1/12 * (G.miss M (G.a e) + G.miss M (G.b e)))

theorem conditional {M : Finset E} {P : Law G.Trees}
    (ht : ∀ e, P.avg (fun T => bit T.val e) = mix z.s M e)
    (hk : ∀ e ∈ M, G.Current P e z.d) (e : E) :
    P.avg (fun T => bit T.val e + G.repair M T.val e) ≤ G.budget z M e := by
  have hi : P.avg (fun T => (1/3*(1-G.both T.val e))*bit M e) ≤ z.charge * bit M e := by
    by_cases h : e ∈ M
    · simp only [bit, ite_eq_left h, mul_one, Law.mul, Law.sub, Law.const, Rates.charge]
      linarith [G.parity z (hk e h)]
    · simp [bit,h]
  unfold budget repair
  rw [P.add,ht,P.add,P.add,P.const,P.const]
  linarith

theorem expected (g : G.Quartic) {Q : Law (G.Matches z)}
    (hq : ∀ e, Q.avg (fun M => bit M.val e) = z.p) (e : E) :
    Q.avg (fun M => G.budget z M.val e) ≤ (187/128)/2 := by
  have hm (v) : Q.avg (fun M => G.miss M.val v) = 1-4*z.p := by
    simp only [miss,deg,Law.sub,Law.const,Law.sum,hq,sum_const,nsmul_eq_mul,g v]
    norm_num
  unfold budget mix
  rw [Q.add,Q.add,Q.const,Q.mul,hq,Q.add,Q.add,Q.const,Q.mul,hq,Q.mul,Q.add,hm,hm]
  exact z.ledger

/-- A spanning connected even multiset for every nonnegative cost vector.
The only external mathematical inputs are the three fields of PolytopeFacts. -/
theorem degreeCut187 (I : G.PolytopeFacts) (n : 5 ≤ Fintype.card V)
    {x : E → ℝ} (hx : G.DegreeCutPoint x) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ cost c (fun e => ↑(H e)) ≤ 187/128 * cost c x := by
  obtain ⟨g,rfl⟩ := hx
  let t := Rates.ofNat _ n
  obtain ⟨hf,hs⟩ := G.matching_feasible t g rfl
  obtain ⟨Q,hq⟩ := I.matching t rfl _ hf hs
  obtain ⟨M,hm⟩ := Q.some_le (fun M => cost c (G.budget t M.val))
  rw [avg_cost] at hm
  have hM := hm.trans (gap hc (187/128) (G.expected t g.regular hq))
  obtain ⟨P,ht,hk⟩ := I.tree _
    (G.tree_feasible t g M.property)
  obtain ⟨T,ht'⟩ := P.some_le (fun T => cost c (fun e => bit T.val e + G.repair M.val T.val e))
  rw [avg_cost] at ht'
  obtain ⟨H,hH,hcost⟩ := G.augment I T.property hc (G.feasible t g M.property T.val)
  have hcurrent := G.current_of_transfer t g M.property ht hk
  have hbudget := cost_le hc (G.conditional t ht hcurrent)
  exact ⟨H,hH,hcost.trans (ht'.trans (hbudget.trans hM))⟩

end TSP.Graph
