module
public import TSP.Stars
@[expose] public section
noncomputable section
namespace TSP.Graph
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (z : Rates (Fintype.card V))

def both (T : Finset E) (e : E) : ℝ :=
  1/4 * (1 - G.sign T (G.a e) - G.sign T (G.b e) +
    G.sign T (G.a e) * G.sign T (G.b e))

omit [Fintype V] in
theorem both_indicator (T : Finset E) (e : E) :
    G.both T e = if Odd (G.starAt (G.a e) ∩ T).card ∨ Odd (G.starAt (G.b e) ∩ T).card
      then 0 else 1 := by
  unfold both sign
  split_ifs <;> first | norm_num; done | grind

theorem parity_strong {P : Law G.Trees} {e : E} (h : G.Current P e z.d) :
    15/64 - z.d ≤ P.avg (fun T => G.both T.val e) := by
  obtain ⟨K,hp,hdiag,hcut,ha,hb,hab⟩ := h
  have hs : Proper ({G.a e, G.b e} : Finset V) := by
    refine ⟨by simp, fun he => ?_⟩
    have hc := congrArg Finset.card he
    rw [card_insert_of_notMem (by simp [G.loopless e]),card_singleton,card_univ] at hc
    have hn : 5 ≤ Fintype.card V := by exact_mod_cast z.size
    omega
  have hz : (1-K).det = 0 := by
    rw [hcut]
    simp [fun t : G.Trees => t.property.2 _ hs]
  have ht (i : Three → Six) : (block K i).trace = 1-z.d := by
    simp [Matrix.trace,hdiag]
    ring
  have hk := determinantBound hp hz (ht left) (ht right) z.deficit.1
  simp only [both, Law.mul, Law.add, Law.sub, Law.const, ha,hb,hab]
  linarith

theorem parity {P : Law G.Trees} {e : E} (h : G.Current P e z.d) :
    15/64 - 2*z.d ≤ P.avg (fun T => G.both T.val e) := by
  linarith [G.parity_strong z h, z.deficit.1]

def miss (M : Finset E) (v : V) := 1-G.deg (bit M) v
def repair (M T : Finset E) (e : E) :=
  1/6 + (1/3 * (1-G.both T e)) * bit M e +
    1/12 * (G.miss M (G.a e) + G.miss M (G.b e))

theorem feasible (g : G.DegreeCut) {M} (hm : G.Matching z M) (T : Finset E) :
    G.JoinDominant T (G.repair M T) := by
  have h0 (v) : 0 ≤ G.miss M v := sub_nonneg.mpr (hm.2 v)
  have hb (e) : 1/6 ≤ G.repair M T e := by
    rw [repair, G.both_indicator]
    have := h0 (G.a e)
    have := h0 (G.b e)
    unfold bit; split_ifs <;> linarith
  have single (v) (ho : Odd (G.starAt v ∩ T).card) :
      1 ≤ ∑ e ∈ G.starAt v, G.repair M T e := by
    apply le_trans (b := ∑ e ∈ G.starAt v, (1/6 + 1/3*bit M e + 1/12*G.miss M v))
    · simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, g.regular v]
      unfold miss deg
      norm_num; linarith
    apply sum_le_sum
    intro e he
    rw [repair,G.both_indicator]
    rcases (G.mem_star v e).mp he with rfl | rfl
    · rw [ite_eq_left (.inl ho)]; linarith [h0 (G.b e)]
    · rw [ite_eq_left (.inr ho)]; linarith [h0 (G.a e)]
  refine ⟨fun e => by linarith [hb e], ?_⟩
  intro S hS ho
  by_cases h : ∃ v, S = {v}
  · obtain ⟨v,rfl⟩ := h; exact single v ho
  by_cases hc : ∃ v, S = {v}ᶜ
  · obtain ⟨v,rfl⟩ := hc; rw [G.cut_compl] at ho ⊢; exact single v ho
  push Not at h hc
  have hh : (6:ℝ) ≤ (G.cut S).card := by exact_mod_cast g.large S hS h hc
  apply le_trans _ (sum_le_sum (s := G.cut S) fun e _ => hb e)
  simp; linarith

theorem augment (I : G.PolytopeFacts) {T : Finset E} (ht : G.Tree T)
    {y c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (hy : G.JoinDominant T y) :
    ∃ H : E → ℕ, G.Tour H ∧ cost c (fun e => ↑(H e)) ≤ cost c (fun e => bit T e + y e) := by
  obtain ⟨J,hj,hcost⟩ := I.join T y c hc hy
  refine ⟨fun e => (if e ∈ T then 1 else 0) + J e, ?_, ?_⟩
  · intro S hs
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter]
    exact ⟨by have := card_pos.mpr (ht.2 S hs); omega, hj S hs⟩
  · simp only [cost, Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, bit,
      mul_add, sum_add_distrib]
    exact add_le_add_right hcost _

end TSP.Graph
